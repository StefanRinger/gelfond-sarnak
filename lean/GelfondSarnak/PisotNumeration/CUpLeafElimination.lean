import GelfondSarnak.PisotNumeration.CUpGridStability
import GelfondSarnak.Local.BoundedRetainedCancellation
import GelfondSarnak.Local.UpperElimination
import GelfondSarnak.Local.StabilityAverage

/-!
# One leaf of shifted Cauchy–Schwarz cancellation for vector grid factors

Paper: c:upper-tree, "Cancellation and marginal laws", at one leaf: shifted Cauchy–Schwarz
pairs each assigned unit-modulus upper factor with its conjugate across its own direction, and
grid stability (a:grid-stability, `cup_grid_stability`) cancels it. The factors are vector
grid functions `f_i` of denominator `R` on `ℝ^d/ℤ^d` read at a phase which, modulo `ℤ^d`, is
affine plus a real polynomial error of size at most `R^{-10}` on `|y| ≤ 3L`
(c:leaf-linearization), and the draws displace every slope coordinate by at most `σ/R`
(c:tent-draw). An arbitrary bounded retained rest (the lower factors and the remaining upper
factors) stays inside the future expectation.

This is the vector-coordinate analogue of `Local.upper_cellValue_elimination`, built on the
generic `Local.future_vanDerCorput_remove_factors_of_retained_bound` (a:vd).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Stability GelfondSarnak.Local
open scoped BigOperators
open Classical

/-- A grid function is invariant under integer translations. -/
theorem CUpGridFunction.add_int {d R : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : CUpGridFunction d R f)
    (y : Fin d → ℝ) (n : Fin d → ℤ) : f (fun m => y m + n m) = f y := by
  apply hf
  intro m
  have : (R : ℝ) * (y m + n m) = (R : ℝ) * y m + (((R : ℤ) * n m : ℤ) : ℝ) := by
    push_cast; ring
  rw [this, Int.floor_add_intCast]
  exact Int.add_mul_emod_self_left _ _ _

/-- Paper: c:upper-tree, averaged stability of one vector grid factor along an interval. -/
theorem cup_grid_value_stability_average {d R L B s : ℕ} (hR : 4 ≤ R) (hB : 0 < B)
    (hL : R ^ 6 * B ≤ L) (hs : 1 ≤ s) {f : (Fin d → ℝ) → ℂ} (hf : CUpGridFunction d R f)
    (hbound : ∀ y, ‖f y‖ ≤ 1) (phase : ℤ → Fin d → ℝ) (c v : Fin d → ℝ)
    (g : Fin d → Polynomial ℝ) (hgdeg : ∀ m, (g m).natDegree ≤ s)
    (hform : ∀ y : ℤ, |(y : ℝ)| ≤ 3 * L →
      ∃ n : Fin d → ℤ, ∀ m, phase y m = c m + v m * (y : ℝ) + (g m).eval (y : ℝ) + n m)
    (hg : ∀ m, ∀ y : ℝ, |y| ≤ 3 * L → |(g m).eval y| ≤ 1 / (R : ℝ) ^ 10)
    (r b : ℤ) (hmargin : |(r : ℝ)| + B ≤ L) (hb : |(b : ℝ)| ≤ B)
    {σ : ℝ} (hσ : 1 / (R : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (hreturn : ∀ m, circleNorm ((b : ℝ) * v m) ≤ σ / R) :
    (L : ℝ)⁻¹ * ∑ t : Fin L, ‖f (phase ((t.val : ℤ) + r)) - f (phase ((t.val : ℤ) + b + r))‖ ≤
      2 * (d * (80 * ((s : ℝ) + 1) * σ)) := by
  have hLpos : (0 : ℝ) < L := by
    have : 0 < L := (Nat.mul_pos (pow_pos (by omega : 0 < R) 6) hB).trans_le hL
    exact_mod_cast this
  let pert : ℝ → Fin d → ℝ := fun x m => (perturbedAffine (c m) (v m) (g m)).eval x
  have hpoint (t : Fin L) (e : ℤ) (he : |(e : ℝ)| ≤ B) :
      |(((t.val : ℤ) + e + r : ℤ) : ℝ)| ≤ 3 * L := by
    have ht : (t.val : ℝ) ≤ L := by exact_mod_cast t.isLt.le
    have ht0 : (0 : ℝ) ≤ t.val := Nat.cast_nonneg _
    simp only [Int.cast_add, Int.cast_natCast]
    have h1 := abs_add_le ((t.val : ℝ) + e) (r : ℝ)
    have h2 := abs_add_le (t.val : ℝ) (e : ℝ)
    rw [abs_of_nonneg ht0] at h2
    nlinarith [show (0 : ℝ) ≤ L by positivity, abs_nonneg (r : ℝ)]
  have hphase (y : ℤ) (hy : |(y : ℝ)| ≤ 3 * L) : f (phase y) = f (pert (y : ℝ)) := by
    obtain ⟨n, hn⟩ := hform y hy
    have : phase y = fun m => pert (y : ℝ) m + n m := by
      funext m; rw [hn m]; simp only [pert, eval_perturbedAffine]
    rw [this, hf.add_int]
  let P (t : ℤ) : Prop := f (pert ((t : ℝ) + r)) ≠ f (pert (((t + b : ℤ) : ℝ) + r))
  have hgr : ∀ m, ∀ y ∈ Set.Icc (-(B : ℝ) + (r : ℝ)) ((L : ℝ) + B + r),
      |(g m).eval y| ≤ 1 / (R : ℝ) ^ 10 := by
    intro m y hy
    obtain ⟨hylo, hyhi⟩ := hy
    apply hg m
    rw [abs_le]
    constructor <;> nlinarith [neg_abs_le (r : ℝ), le_abs_self (r : ℝ),
      show (0 : ℝ) ≤ L by positivity]
  have hcount := cup_grid_stability hR hB hL hs hf c v (r : ℝ) g hgdeg hσ hσone b hb hreturn hgr
  have hsum : (∑ t : Fin L, ‖f (phase ((t.val : ℤ) + r)) - f (phase ((t.val : ℤ) + b + r))‖) ≤
      2 * (((Finset.Ico 0 (L : ℤ)).filter P).card : ℝ) := by
    rw [← interval_indicator_sum L P, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have h0 := hpoint t 0 (by simpa using show (0 : ℝ) ≤ B by positivity)
    simp only [add_zero] at h0
    rw [hphase _ h0, hphase _ (hpoint t b hb)]
    by_cases hP : P t.val
    · simp only [hP, ite_true, mul_one]
      calc ‖f (pert (((t.val : ℤ) + r : ℤ) : ℝ)) - f (pert (((t.val : ℤ) + b + r : ℤ) : ℝ))‖
          ≤ ‖f (pert (((t.val : ℤ) + r : ℤ) : ℝ))‖ + ‖f (pert (((t.val : ℤ) + b + r : ℤ) : ℝ))‖ :=
            norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hbound _) (hbound _)
        _ = 2 := by norm_num
    · simp only [hP, ite_false, mul_zero]
      simp only [P, not_not] at hP
      have : f (pert (((t.val : ℤ) + r : ℤ) : ℝ)) = f (pert (((t.val : ℤ) + b + r : ℤ) : ℝ)) := by
        convert hP using 3 <;> push_cast <;> ring
      rw [this, sub_self, norm_zero]
  have hcount' : (((Finset.Ico 0 (L : ℤ)).filter P).card : ℝ) / L ≤
      d * (80 * ((s : ℝ) + 1) * σ) := by
    convert hcount using 4
  rw [div_le_iff₀ hLpos] at hcount'
  calc (L : ℝ)⁻¹ * ∑ t : Fin L, ‖f (phase ((t.val : ℤ) + r)) - f (phase ((t.val : ℤ) + b + r))‖
      ≤ (L : ℝ)⁻¹ * (2 * (((Finset.Ico 0 (L : ℤ)).filter P).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (L : ℝ)⁻¹ * (2 * (d * (80 * ((s : ℝ) + 1) * σ) * L)) := by gcongr
    _ = 2 * (d * (80 * ((s : ℝ) + 1) * σ)) := by field_simp

/-- Paper: c:upper-tree, cancellation at one leaf: the assigned unit-modulus vector grid
factors are removed by `(p :: ps).length` shifted Cauchy–Schwarz steps; the retained bounded
rest stays inside the future expectation. -/
theorem cup_upper_leaf_elimination {Ω : Type*} [Fintype Ω] {ι : Type*}
    {d B L R s : ℕ} (hLpos : 0 < L) (hB : 0 < B) (hR : 4 ≤ R) (hL : R ^ 6 * B ≤ L)
    (hs : 1 ≤ s) (future : FiniteLaw Ω) (p : FiniteLaw (Fin B)) (ps : List (FiniteLaw (Fin B)))
    (A : ℤ) (hmargin : |(A : ℝ)| + (((p :: ps).length : ℝ) + 1) * B ≤ L)
    (assigned : Finset ι) (Rt : Ω → ℤ → ℂ) (hRt : ∀ ω y, ‖Rt ω y‖ ≤ 1)
    (f : ι → (Fin d → ℝ) → ℂ) (hgrid : ∀ i ∈ assigned, CUpGridFunction d R (f i))
    (hunit : ∀ i ∈ assigned, ∀ y, ‖f i y‖ = 1)
    (phase : ι → Ω → ℤ → Fin d → ℝ) (c v : ι → Ω → Fin d → ℝ)
    (g : ι → Ω → Fin d → Polynomial ℝ) (hgdeg : ∀ i ∈ assigned, ∀ ω m, (g i ω m).natDegree ≤ s)
    (hform : ∀ i ∈ assigned, ∀ ω (y : ℤ), |(y : ℝ)| ≤ 3 * L →
      ∃ n : Fin d → ℤ, ∀ m, phase i ω y m = c i ω m + v i ω m * (y : ℝ) +
        (g i ω m).eval (y : ℝ) + n m)
    (hg : ∀ i ∈ assigned, ∀ ω m (y : ℝ), |y| ≤ 3 * L → |(g i ω m).eval y| ≤ 1 / (R : ℝ) ^ 10)
    {σ : ℝ} (hσ : 1 / (R : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (direction : ι → Fin (p :: ps).length)
    (hreturn : ∀ t : DrawSamples B (p :: ps).length,
      (drawProductLaw (p :: ps)).weight t ≠ 0 → ∀ i ∈ assigned, ∀ ω m,
      circleNorm ((drawVector t (direction i) : ℝ) * v i ω m) ≤ σ / R) :
    letI : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
    ‖future.complex (fun ω => intervalMean A L (fun y => Rt ω y *
      ∏ i ∈ assigned, f i (phase i ω y)))‖ ^ (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun t => (FiniteLaw.uniform (Fin L)).real (fun n =>
        ‖future.complex (fun ω => complexCube (Rt ω) (drawVector t) (A + n.val))‖)) +
      (∑ i ∈ assigned, (2 : ℝ) ^ ((p :: ps).length - 1) *
        (2 * (d * (80 * ((s : ℝ) + 1) * σ)))) + vdError (p :: ps).length B L := by
  letI : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
  apply future_vanDerCorput_remove_factors_of_retained_bound hLpos future p ps A
    assigned Rt hRt (fun i ω y => f i (phase i ω y)) (fun i hi ω y => hunit i hi _) direction
  intro t ht ω i hi face hface
  let r : ℤ := A + ∑ j ∈ face, drawVector t j
  have hp := cup_grid_value_stability_average hR hB hL hs (hgrid i hi)
    (fun y => (hunit i hi y).le) (phase i ω) (c i ω) (v i ω) (g i ω) (hgdeg i hi ω)
    (hform i hi ω) (hg i hi ω) r (drawVector t (direction i))
    (upper_cube_translation_margin A hmargin t face) (drawVector_abs_le t (direction i))
    hσ hσone (hreturn t ht i hi ω)
  convert hp using 1
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [r, add_assoc, add_left_comm, add_comm]

end GelfondSarnak.PisotNumeration
