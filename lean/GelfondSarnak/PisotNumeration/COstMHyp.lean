import GelfondSarnak.PisotNumeration.COstMOff

/-!
# Ostrowski local estimate (assembly): the hypotheses of the lower elimination

Paper, c:ostrowski-local (proof): "Test 1 is its root test. The original offsets are test 4,
and its nonzero-copy Fourier estimates through `Q^6` give arc errors `O(Q^{-3})` by Fejér
approximation. All lower arguments remain in test 2's rectangle. Pay the bad slope mass
without conditioning these offset marginals."

For a selection `p` of data of positive mass outside the slope-failure set of test 3, each with
a history of `A` directions satisfying the conclusions of `c:upper-tree`, the data measure on
`costmΩ` satisfies `COstLLowerHyp` (`costm_tree_lowerHyp`), with the arc constant
`|C₁| + 1 + 32 max(M, 0)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset

section Hyp

variable (a : ℕ → ℕ) (sh : COstLShape) (ε N : ℝ) (data : COstLData sh) {A : ℕ}
  (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι)) (p : Fin data.count → Prop)
  [DecidablePred p]

/-- Paper, c:ostrowski-local (proof): the data produced by the upper tree satisfy the
hypotheses of the lower elimination. -/
theorem costm_tree_lowerHyp (hyp : OstrowskiLocalHypotheses a sh ε N data)
    (bad : Finset (Fin data.count))
    (hbad : ∀ ι, 0 < data.mass ι → ι ∉ bad →
      DirTests a (costlQ ε N) (costlH ε) (data.datum ι).vel sh.g₀)
    (hp : ∀ ι, p ι → 0 < data.mass ι ∧ ι ∉ bad)
    {CU : ℝ} (hCU : 0 ≤ CU) (hQ2 : 2 ≤ costlQ ε N)
    (hMQ : max sh.massBound 0 * CU ≤ costlQ ε N)
    (h2 : ∀ ι, p ι → ∀ E : Set ℤ, |(hist ι).base.real (fun b => E.indicator 1 ((hist ι).X b)) -
        cupRealMean ⌊N ^ 2⌋₊ (E.indicator 1)| ≤ CU * costlQ ε N ^ (-5 : ℝ))
    (h4 : ∀ ι, p ι → (hist ι).AlmostSurely
      (fun b pairs => ∀ σ, |((hist ι).point b pairs σ : ℝ)| ≤ 2 * N ^ 2))
    (h6 : ∀ ι, p ι → ∀ b, (hist ι).base.weight b ≠ 0 → ∀ k : Fin A,
      ∀ pre : List (Fin (B ι) × Fin (B ι)),
      pre.length = k.val → ∀ a' : Fin 1 → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ costlQ ε N ^ 6) →
      ∀ H : Polynomial ℝ, H.natDegree ≤ sh.s →
        H.coeff sh.s = cupRow a' (fun _ : Fin 1 => (data.datum ι).lead sh.g₀ * alpha a) *
          ((hist ι).D b k : ℝ) ^ sh.s →
        ‖((hist ι).law b pre).complex (fun p => GelfondSarnak.e (H.eval (p.val : ℝ)))‖ ≤
          CU * costlQ ε N ^ (-20 : ℝ)) :
    COstLLowerHyp a sh.g₀ (fun κ : costmCp A sh => κ.2.1) (costmκ₀ A sh) sh.massBound
      (|sh.C₁| + 1 + 32 * max sh.massBound 0) ε N
      (costmMass data B hist p) (costmVel data B hist) (costmArg data B hist) := by
  classical
  have hsum_le : ∑ ω, costmMass data B hist p ω ≤ sh.massBound := by
    rw [costm_mass_sum]
    refine le_trans (Finset.sum_le_sum fun ι _ => ?_) hyp.mass_le
    split_ifs
    · exact le_rfl
    · exact data.mass_nonneg ι
  have hQ0 : 0 < costlQ ε N := by linarith
  have hQ3 : 0 ≤ costlQ ε N ^ (-3 : ℝ) := Real.rpow_nonneg hQ0.le _
  refine ⟨costm_mass_nonneg data B hist p, hsum_le, ?_, ?_, ?_⟩
  · -- test 3 on the selected data
    intro ω hω
    obtain ⟨hpω, _⟩ := costm_mass_pos data B hist p hω
    obtain ⟨hm, hnb⟩ := hp ω.1 hpω
    exact hbad ω.1 hm hnb
  · -- test 2 at the vertices
    intro ω hω κ t ht
    obtain ⟨hpω, hw⟩ := costm_mass_pos data B hist p hω
    obtain ⟨hm, _⟩ := hp ω.1 hpω
    have hz := (hist ω.1).cloc_of_almostSurely (h4 ω.1 hpω) ω.2.1 ω.2.2 hw κ.1
    have hT := hyp.affine ω.1 hm κ.2.1 κ.2.2 ((hist ω.1).point ω.2.1 (List.ofFn ω.2.2) κ.1) t
      hz ht
    simpa [costmArg, costmVel] using hT
  · -- the offsets
    rintro ⟨σ, i, j⟩ hi hκ bo ℓ hℓ0 hℓ1
    simp only at hi
    subst hi
    have hC0 : 0 ≤ |sh.C₁| := abs_nonneg _
    have hℓQ : 0 ≤ ℓ + costlQ ε N ^ (-3 : ℝ) := by positivity
    by_cases hσ : ∃ k, σ k = true
    · have h := costm_offset_vertex a sh data B hist p hCU hQ2
        (hsum_le.trans (le_max_left _ _)) hMQ h6 σ hσ j bo ℓ hℓ0
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hℓQ)
      linarith
    · push Not at hσ
      have hσ0 : σ = fun _ => false := funext fun k => by simpa using hσ k
      subst hσ0
      have hj : j ≠ sh.jstar := fun h => hκ (by subst h; rfl)
      have h := costm_offset_zero a sh ε N data B hist p hyp hCU hQ2 hMQ h2 j hj bo ℓ hℓ0 hℓ1
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hℓQ)
      have : 0 ≤ 32 * max sh.massBound 0 := by positivity
      linarith

end Hyp

end GelfondSarnak.PisotNumeration.COst
