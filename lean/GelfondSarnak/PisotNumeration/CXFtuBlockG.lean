import GelfondSarnak.PisotNumeration.CXFtuBlock

/-!
# One dyadic block, the deep pieces and the positive partition

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables":
"apply the glue once per deep piece, each time with the positive partition of
`c:marker-failure` part 3". The block estimate of `cfOrb_block_glue`, as a
hypothesis `hglue` for every sub-block `[lb', hb')` and every deep datum, is applied on each
deep piece with the positive partition restricted to the piece; the exceptional inputs of the
positive partition are part of the failure set.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets Finset

open Classical in
/-- Paper: c:full-automata (quantitative evaluation), one block: the glue on every deep piece
with the positive partition. -/
theorem cxftu_block_glue {d : ℕ} {Δ ι : Type} (cS : ℝ) (hcS : 1 ≤ cS) {N : ℕ}
    (cut : ProgressionCut) (wt : ℕ → ℂ) (Pr : ℕ → ℂ) (hPr : ∀ n, ‖Pr n‖ ≤ 1) (img : ℕ → ι)
    (x : ℕ → Fin d → ℝ) (δ : ℕ → Δ) (tbl : Δ → ι → (Fin d → ℝ) → ℂ)
    (htbl : ∀ D V y, ‖tbl D V y‖ ≤ 1) (lb hb : ℕ) (hlb : 1 ≤ lb) (Fail E : Finset ℕ)
    (hE : ∀ n ∈ Ico lb hb, n ∈ E → n ∈ Fail) (Esm Emain : ℝ) (mP : ℕ) (aP : ℕ → ℕ)
    (hglue : ∀ (D : Δ) (Fb : ℕ → ℂ) (lb' hb' : ℕ) (E' Fl : Finset ℕ), 1 ≤ lb' → aP 0 ≤ lb' →
      hb' ≤ aP mP → hb' ≤ hb →
      (∀ j < mP, ∀ n ∈ cfOrbPiece aP lb' hb' j, ∀ n' ∈ cfOrbPiece aP lb' hb' j, n ∉ E' →
        n' ∉ E' → img n = img n') →
      (∀ n, ‖Fb n‖ ≤ 1) → (∀ n ∈ cut.indices N, n ∉ Fl → Fb n = tbl D (img n) (x n)) →
      ‖∑ n ∈ Ico lb' hb', (if n ∈ cut.indices N then wt n * Fb n else 0)‖ ≤
        2 * ((Fl.card : ℝ) + E'.card) + Esm * ((Ico lb' hb').card : ℝ) + mP * Emain)
    (haP0 : aP 0 ≤ lb) (haPm : hb ≤ aP mP)
    (hU : ∀ j < mP, ∀ n ∈ cfOrbPiece aP lb hb j, ∀ n' ∈ cfOrbPiece aP lb hb j, n ∉ E →
      n' ∉ E → img n = img n')
    (mℓ : ℕ) (aℓ : ℕ → ℕ) (haℓ : Monotone aℓ) (haℓ0 : aℓ 0 ≤ lb) (haℓm : hb ≤ aℓ mℓ)
    (hconst : ∀ j < mℓ, ∀ n ∈ cfOrbPiece aℓ lb hb j, ∀ n' ∈ cfOrbPiece aℓ lb hb j,
      n ∉ Fail → n' ∉ Fail → δ n = δ n')
    (hgood : ∀ n ∈ Ico lb hb, n ∈ cut.indices N → n ∉ Fail →
      cS⁻¹ * Pr n = tbl (δ n) (img n) (x n)) :
    ‖∑ n ∈ Ico lb hb, (if n ∈ cut.indices N then wt n * Pr n else 0)‖ ≤
      cS * (4 * (((Fail.filter fun n => n ∈ Ico lb hb).card : ℝ)) +
        Esm * ((Ico lb hb).card : ℝ) + mℓ * (mP * Emain)) := by
  refine cxftu_block_deep cS hcS cut wt Pr hPr img x δ tbl htbl lb hb hlb Fail Esm (mP * Emain)
    (fun _ lb' hb' Fl => lb ≤ lb' ∧ hb' ≤ hb ∧
      ∀ n ∈ Ico lb' hb', n ∈ E → n ∈ Fl) ?_ mℓ aℓ haℓ haℓ0 haℓm ?_ hconst hgood
  · intro D Fb lb' hb' Fl hlb' hhb' hFb hgd hPD
    obtain ⟨-, -, hEF⟩ := hPD
    set E' := E.filter fun n => n ∈ Ico lb' hb' with hE'
    have hU' : ∀ j < mP, ∀ n ∈ cfOrbPiece aP lb' hb' j, ∀ n' ∈ cfOrbPiece aP lb' hb' j,
        n ∉ E' → n' ∉ E' → img n = img n' := by
      intro j hj n hn n' hn' hnE hn'E
      rw [cfOrb_mem_piece (hlb.trans hlb')] at hn hn'
      have hmem : ∀ m, (aP j ≤ m ∧ m < aP (j + 1)) ∧ (lb' ≤ m ∧ m < hb') →
          m ∈ cfOrbPiece aP lb hb j := fun m hm => by
        rw [cfOrb_mem_piece hlb]; exact ⟨hm.1, by omega, by omega⟩
      have hnot : ∀ m, (lb' ≤ m ∧ m < hb') → m ∉ E' → m ∉ E := fun m hm hmE h =>
        hmE (mem_filter.2 ⟨h, mem_Ico.2 hm⟩)
      exact hU j hj n (hmem n hn) n' (hmem n' hn') (hnot n hn.2 hnE) (hnot n' hn'.2 hn'E)
    have hg := hglue D Fb lb' hb' E' Fl (hlb.trans hlb') (haP0.trans hlb') (hhb'.trans haPm)
      hhb' hU' hFb hgd
    have hcard : (E'.card : ℝ) ≤ Fl.card := by
      exact_mod_cast card_le_card fun n hn => by
        rw [hE', mem_filter] at hn; exact hEF n hn.2 hn.1
    linarith
  · intro D j hj
    refine ⟨le_max_right _ _, min_le_right _ _, fun n hn hnE => ?_⟩
    rw [mem_Ico] at hn
    exact mem_filter.2 ⟨hE n (mem_Ico.2 ⟨le_of_max_le_right hn.1, lt_of_lt_of_le hn.2
      (min_le_right _ _)⟩) hnE, mem_Ico.2 hn⟩

end GelfondSarnak.PisotNumeration
