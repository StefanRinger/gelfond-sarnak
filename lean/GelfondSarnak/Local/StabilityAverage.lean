module

public import GelfondSarnak.Stability.WindowStability
public import GelfondSarnak.Differencing.Interval

@[expose] public section

/-! # Original-interval expectations of the digit-window stability error -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Reindex the original interval, preserving both endpoints exactly. -/
theorem sum_fin_eq_sum_int_Ico (L : ℕ) (f : ℤ → ℝ) :
    (∑ t : Fin L, f t.val) = ∑ t ∈ Finset.Ico 0 (L : ℤ), f t := by
  apply Finset.sum_bij (fun t _ => (t.val : ℤ))
  · intro t _
    exact Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast t.isLt⟩
  · intro t ht u hu h
    apply Fin.ext
    exact_mod_cast h
  · intro t ht
    have ht' := Finset.mem_Ico.mp ht
    refine ⟨⟨t.toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Int.toNat_of_nonneg ht'.1
  · intro t _
    rfl

/-- The exact proportion of a finite event in the original integer interval. -/
theorem interval_indicator_sum (L : ℕ) (P : ℤ → Prop) [DecidablePred P] :
    (∑ t : Fin L, if P t.val then (1 : ℝ) else 0) =
      (((Finset.Ico 0 (L : ℤ)).filter P).card : ℝ) := by
  rw [sum_fin_eq_sum_int_Ico L (fun t => if P t then 1 else 0)]
  simp

/-- Paper: upper and lower elimination in b:local-window.
Only changed readouts contribute to the difference of two unit digit factors. -/
theorem norm_digitWindow_sub_le_indicator (q Q : ℕ) (w : ℕ → ℝ) (x y : ℝ) :
    ‖digitWindow q Q w x - digitWindow q Q w y‖ ≤
      2 * (if windowReadout Q x ≠ windowReadout Q y then 1 else 0) := by
  by_cases h : windowReadout Q x = windowReadout Q y
  · simp [digitWindow, h]
  · simp only [h, ne_eq, not_false_eq_true, ite_true, mul_one]
    exact (norm_sub_le _ _).trans_eq (by norm_num [norm_digitWindow])

/-- Paper: a:grid-stability, upper and lower elimination in b:local-window.
The actual signed digit factor has uniform L1 pair error at most
160(s+1)sigma on the original translated interval. -/
theorem window_stability_average {q Q L B s : ℕ} (hQ : 4 ≤ Q) (hB : 0 < B)
    (hL : Q ^ 6 * B ≤ L) (hs : 1 ≤ s)
    (w : ℕ → ℝ) (c v r : ℝ) (g : Polynomial ℝ) (hgdeg : g.natDegree ≤ s)
    {σ : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (b : ℤ) (hb : |(b : ℝ)| ≤ B) (hreturn : circleNorm ((b : ℝ) * v) ≤ σ / Q)
    (hg : ∀ y ∈ Set.Icc (-(B : ℝ) + r) ((L : ℝ) + B + r), |g.eval y| ≤ 1 / (Q : ℝ) ^ 10) :
    (L : ℝ)⁻¹ * ∑ t : Fin L,
      ‖digitWindow q Q w ((Stability.perturbedAffine c v g).eval ((t.val : ℝ) + r)) -
        digitWindow q Q w ((Stability.perturbedAffine c v g).eval ((t.val : ℝ) + b + r))‖ ≤
          160 * ((s : ℝ) + 1) * σ := by
  let P (t : ℤ) := windowReadout Q ((Stability.perturbedAffine c v g).eval ((t : ℝ) + r)) ≠
    windowReadout Q ((Stability.perturbedAffine c v g).eval (((t + b : ℤ) : ℝ) + r))
  have hcount := Stability.window_stability_translated hQ hB hL hs c v r g hgdeg hσ hσone b hb hreturn hg
  have hsum : (∑ t : Fin L,
      ‖digitWindow q Q w ((Stability.perturbedAffine c v g).eval ((t.val : ℝ) + r)) -
        digitWindow q Q w ((Stability.perturbedAffine c v g).eval ((t.val : ℝ) + b + r))‖) ≤
      2 * (((Finset.Ico 0 (L : ℤ)).filter P).card : ℝ) := by
    rw [← interval_indicator_sum L P, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    simpa only [P, Int.cast_add, Int.cast_natCast] using
      norm_digitWindow_sub_le_indicator q Q w
        ((Stability.perturbedAffine c v g).eval ((t.val : ℝ) + r))
        ((Stability.perturbedAffine c v g).eval ((t.val : ℝ) + b + r))
  have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg L))
  change (((Finset.Ico 0 (L : ℤ)).filter P).card : ℝ) / L ≤ _ at hcount
  rw [div_eq_mul_inv] at hcount
  nlinarith

end GelfondSarnak.Local
