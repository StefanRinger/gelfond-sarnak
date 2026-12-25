import GelfondSarnak.PisotNumeration.CFCmSPath
import GelfondSarnak.PisotNumeration.CXFcmNWord

/-!
# The ordinary path expansion of the negative word

Paper, proof of Theorem `c:full-automata` ("expand paths over triples at the window cuts" on
the negative side, as in the proof of c:negative-window): for a row `Φ` on triples, the value of
`Φ` at the triple of the complete negative word `e_{−j(v)} ⋯ e_{−1}` (low first) is the sum over
the ordinary paths through the deep word below `−J W`, the windows `[−(r+1)W, −rW)`,
`A ≤ r < J` (deepest first) and the central band `[−AW, 0)`:

* `cxfbxNInd`: the step indicator of the negative window `r` (from the triple `tr (r+1)` to
  `tr r`);
* `cxfbxNSeq`: the triple sequence of a negative path, indexed by the window number;
* `cxfbx_neg_paths`: the expansion.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

open Classical in
/-- The step indicator of the negative window `r` along the triple sequence `tr`: from
`tr (r + 1)` through `w` to `tr r`. -/
def cxfbxNInd (Nm : Automaton (⌊β⌋₊ + 1) Q) (tr : ℕ → CMatTriple Q) (r : ℕ)
    (w : List (Dig β)) : ℂ :=
  if cfcmpStep Nm (tr (r + 1)) w = tr r then 1 else 0

omit [Fintype Q] in
theorem cxfbx_nInd_norm (tr : ℕ → CMatTriple Q) (r : ℕ) (w : List (Dig β)) :
    ‖cxfbxNInd Nm tr r w‖ ≤ 1 := by
  unfold cxfbxNInd; split_ifs <;> simp

/-- The triple sequence of a negative path: `t` at `J`, `π i` at `J − 1 − i`. -/
def cxfbxNSeq (J : ℕ) {n : ℕ} (t : CMatTriple Q) (π : Fin n → CMatTriple Q) (r : ℕ) :
    CMatTriple Q :=
  (Fin.cons t π : Fin (n + 1) → CMatTriple Q) ⟨min (J - r) n, by omega⟩

omit [Fintype Q] [DecidableEq Q] in
theorem cxfbx_nSeq_top (J : ℕ) {n : ℕ} (t : CMatTriple Q) (π : Fin n → CMatTriple Q) :
    cxfbxNSeq J t π J = t := by
  unfold cxfbxNSeq
  have : (⟨min (J - J) n, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
  rw [this, Fin.cons_zero]

omit [Fintype Q] [DecidableEq Q] in
theorem cxfbx_nSeq_succ (J : ℕ) {n : ℕ} (hn : n ≤ J) (t : CMatTriple Q)
    (π : Fin n → CMatTriple Q) (i : Fin n) : cxfbxNSeq J t π (J - 1 - i) = π i := by
  unfold cxfbxNSeq
  have : (⟨min (J - (J - 1 - i)) n, by omega⟩ : Fin (n + 1)) = i.succ :=
    Fin.ext (by simp only [Fin.val_succ]; have := i.2; omega)
  rw [this, Fin.cons_succ]

omit [Fintype Q] [DecidableEq Q] in
theorem cxfbx_nSeq_cast (J : ℕ) {n : ℕ} (hn : n ≤ J) (t : CMatTriple Q)
    (π : Fin n → CMatTriple Q) (i : Fin n) :
    (Fin.cons t π : Fin (n + 1) → CMatTriple Q) i.castSucc = cxfbxNSeq J t π (J - i) := by
  unfold cxfbxNSeq
  congr 1
  exact Fin.ext (by simp only [Fin.val_castSucc]; have := i.2; omega)

omit [Fintype Q] in
/-- The chain weight of a negative path factors over the windows `A ≤ r < J`. -/
theorem cxfbx_nChain_eq (A J : ℕ) (hAJ : A ≤ J) (t : CMatTriple Q)
    (π : Fin (J - A) → CMatTriple Q) (G : ℕ → List (Dig β)) :
    cfcmpChain Nm t (fun i : Fin (J - A) => G (J - 1 - i)) π =
      ∏ r ∈ Ico A J, cxfbxNInd Nm (cxfbxNSeq J t π) r (G r) := by
  classical
  unfold cfcmpChain
  have hterm : ∀ i : Fin (J - A),
      (if cfcmpStep Nm ((Fin.cons t π : Fin (J - A + 1) → CMatTriple Q) i.castSucc)
          (G (J - 1 - i)) = π i then (1 : ℂ) else 0) =
        cxfbxNInd Nm (cxfbxNSeq J t π) (A + (J - A - 1 - i)) (G (A + (J - A - 1 - i))) := by
    intro i
    have hi := i.2
    have e1 : A + (J - A - 1 - i) = J - 1 - i := by omega
    rw [e1, cxfbx_nSeq_cast J (by omega) t π i, ← cxfbx_nSeq_succ J (by omega) t π i]
    unfold cxfbxNInd
    rw [show J - 1 - (i : ℕ) + 1 = J - i by omega]
  rw [Finset.prod_congr rfl fun i _ => hterm i,
    Fin.prod_univ_eq_prod_range (fun i => cxfbxNInd Nm (cxfbxNSeq J t π) (A + (J - A - 1 - i))
      (G (A + (J - A - 1 - i)))),
    Finset.prod_range_reflect (fun j => cxfbxNInd Nm (cxfbxNSeq J t π) (A + j) (G (A + j))),
    Finset.prod_Ico_eq_prod_range]

omit [Fintype Q] [DecidableEq Q] in
theorem cxfbx_nLast_eq (A J : ℕ) (hAJ : A ≤ J) (t : CMatTriple Q)
    (π : Fin (J - A) → CMatTriple Q) : cfcmpLast t π = cxfbxNSeq J t π A := by
  unfold cfcmpLast cxfbxNSeq
  congr 1
  exact Fin.ext (by simp)

theorem cxfbx_start_append (wc w : List (Dig β)) (s : Q) :
    cfcmpStart Nm (wc ++ w) s = cfcmpStep Nm (cfcmpStart Nm wc s) w := by
  simp only [cfcmpStart, cfcmpStep, List.map_append, cmatK_typeAfter_append, Nm.image_append,
    Nm.run_append]

variable (Q) in
/-- The negative ordinary paths: the deep triple, the triples after the windows and the triple
after the central band. -/
abbrev CXFbxNPath (hfin : (caps β).Finite) (n : ℕ) : Type :=
  (cfcmpTriples (Q := Q) hfin) × (Fin n → (cfcmpTriples (Q := Q) hfin)) ×
    (cfcmpTriples (Q := Q) hfin)

/-- The triple sequence of a negative path. -/
def cxfbxNTr {hfin : (caps β).Finite} {n : ℕ} (J : ℕ) (p : CXFbxNPath Q hfin n) :
    ℕ → CMatTriple Q :=
  cxfbxNSeq J (p.1 : CMatTriple Q) fun i => (p.2.1 i : CMatTriple Q)

open Classical in
/-- Paper: proof of c:full-automata, the ordinary path expansion on the negative word: a row
`Φ` at the triple of the complete negative word is the sum over the negative ordinary paths of
the deep indicator, the window indicators `A ≤ r < J`, the central indicator and `Φ` at the
triple after the central band. -/
theorem cxfbx_neg_paths (hfin : (caps β).Finite) (Φ : CMatTriple Q → ℂ) (s : Q) (v : ℕ)
    (A J W : ℕ) (hAJ : A ≤ J) (hJ : J * W ≤ ccharEntryIndex β (v : ℝ)) :
    Φ (cfcmpStart Nm (cxfcmNegLF β v) s) =
      ∑ p : CXFbxNPath Q hfin (J - A),
        (if cfcmpStart Nm (cxfcmNegLFAt β v (J * W) (ccharEntryIndex β (v : ℝ) - J * W)) s =
          (p.1 : CMatTriple Q) then (1 : ℂ) else 0) *
        (∏ r ∈ Ico A J, cxfbxNInd Nm (cxfbxNTr J p) r (cxfcmNegLFAt β v (r * W) W)) *
        (if cfcmpStep Nm (cxfbxNTr J p A) (cxfcmNegLFAt β v 0 (A * W)) =
          (p.2.2 : CMatTriple Q) then (1 : ℂ) else 0) *
        Φ p.2.2 := by
  classical
  set wd := cxfcmNegLFAt β v (J * W) (ccharEntryIndex β (v : ℝ) - J * W) with hwd
  set wb := cxfcmNegLFAt β v 0 (A * W) with hwb
  set g : Fin (J - A) → List (Dig β) := fun i => cxfcmNegLFAt β v ((J - 1 - i) * W) W with hg
  set Φ₁ : CMatTriple Q → ℂ := fun t => ∑ tc : (cfcmpTriples (Q := Q) hfin),
    (if cfcmpStep Nm t wb = (tc : CMatTriple Q) then (1 : ℂ) else 0) * Φ tc with hΦ₁
  have hsplit := cxfcm_negLF_split β v hAJ hJ
  have hst := cfcmp_start_mem (Nm := Nm) hfin wd s
  have hΦ₁eq : ∀ t ∈ cfcmpTriples (Q := Q) hfin, Φ₁ t = Φ (cfcmpStep Nm t wb) := by
    intro t ht
    simp only [hΦ₁]
    rw [Finset.sum_coe_sort (cfcmpTriples hfin)
      (fun tc => (if cfcmpStep Nm t wb = tc then (1 : ℂ) else 0) * Φ tc)]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (cfcmp_step_mem hfin ht wb)]
  have hwin : ((List.range (J - A)).map fun i => cxfcmNegLFAt β v ((J - 1 - i) * W) W) =
      List.ofFn g := cfcmS_range_map _ _
  rw [hsplit, ← hwd, ← hwb, hwin, cxfbx_start_append, cxfbx_start_append,
    ← hΦ₁eq _ (cfcmp_step_mem hfin hst (List.ofFn g).flatten),
    ← cfcmp_pathSum_eq (Nm := Nm) hfin (List.ofFn g) Φ₁ hst,
    cfcmp_pathSum_flat hfin, cfcmS_insert_flat _ _ hst]
  simp only [hΦ₁, Finset.mul_sum, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun td => Fintype.sum_congr _ _ fun π =>
    Fintype.sum_congr _ _ fun tc => ?_
  rw [cxfbx_nChain_eq A J hAJ (td : CMatTriple Q) (fun i => (π i : CMatTriple Q))
    (fun r => cxfcmNegLFAt β v (r * W) W), cxfbx_nLast_eq A J hAJ]
  unfold cxfbxNTr
  ring

end GelfondSarnak.PisotNumeration
