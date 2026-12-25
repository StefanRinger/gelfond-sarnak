#!/usr/bin/env python3
"""Build the complete paper before its summary, including external references.

Uses the installed TeX distribution. On a minimal Debian TeX installation,
missing formats/maps are generated in a local temporary build directory.
No system configuration is changed.
"""
from pathlib import Path
import os
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def located(name, env):
    p = subprocess.run(['kpsewhich', name], env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return p.returncode == 0 and bool(p.stdout.strip())

def environment():
    env = os.environ.copy()
    if located('pdflatex.fmt', env) and located('pdftex.map', env):
        return env
    trees = []
    for variable in ('TEXMFDIST', 'TEXMFMAIN', 'TEXMFDEBIAN', 'TEXMFSYSCONFIG'):
        result = subprocess.run(['kpsewhich', '-var-value=' + variable],
                                env=env, text=True, capture_output=True)
        value = result.stdout.strip()
        if result.returncode == 0 and value:
            tree = Path(value)
            if tree.is_dir() and tree not in trees:
                trees.append(tree)
    if not trees:
        raise SystemExit('Install a TeX distribution with pdflatex and latexmk.')
    cache = ROOT / '.paper_build'
    cache.mkdir(exist_ok=True)
    env['TEXMF'] = '{' + ','.join(map(str, trees)) + '}'
    env['TEXFORMATS'] = str(cache) + ':'
    env['TEXFONTMAPS'] = str(cache) + ':'
    maps = []
    for tree in trees:
        maps.extend(tree.glob('fonts/map/dvips/lm/lm.map'))
        maps.extend(tree.glob('fonts/map/dvips/amsfonts/*.map'))
    lines = dict.fromkeys(line for p in maps for line in p.read_text().splitlines())
    if not lines:
        raise SystemExit('Latin Modern and AMS Type 1 font maps are required.')
    (cache / 'pdftex.map').write_text('\n'.join(lines) + '\n')
    if not (cache / 'pdflatex.fmt').exists():
        subprocess.run(['pdftex', '-ini', '-etex', '-interaction=nonstopmode',
            '-halt-on-error', '-jobname=pdflatex', '-output-directory=' + str(cache),
            'pdflatex.ini'], cwd=ROOT, env=env, check=True)
    return env

def main():
    for program in ('pdflatex', 'latexmk', 'kpsewhich'):
        if shutil.which(program) is None:
            raise SystemExit(program + ' is not installed.')
    env = environment()
    for document in ('gelfond_sarnak_morphic.tex', 'overview.tex'):
        subprocess.run(['latexmk', '-cd', '-pdf', '-interaction=nonstopmode',
                        '-halt-on-error', document], cwd=ROOT, env=env, check=True)
    print('Both documents completed with exit code 0.')

if __name__ == '__main__':
    main()
