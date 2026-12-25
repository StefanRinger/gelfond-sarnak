module

public import GelfondSarnak.Geometry.UpperWeyl

@[expose] public section

/-! # Original finite counts of failed upper tests -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.TestGeometry

open MeasureTheory Metric Classical
open scoped BigOperators

/-- Paper: b:mb-upper. Uniform sampling on an integer interval is exactly the normalized interval
mean. -/
theorem uniform_interval_complex {L : ℕ} (hL : 0 < L) (A : ℤ) (f : ℤ → ℂ) :
    letI : NeZero L := ⟨hL.ne'⟩
    (FiniteLaw.uniform (Fin L)).complex (fun p => f (A + (p.val : ℤ))) = intervalMean A L f := by
  letI : NeZero L := ⟨hL.ne'⟩
  rw [FiniteLaw.uniform_complex]
  simp only [Fintype.card_fin, intervalMean, intervalSum, Finset.sum_range]

/-- Paper: b:mb-upper. A finite uniform event retains its exact original cardinality. -/
theorem uniform_event_card {ι : Type*} [Fintype ι] [Nonempty ι] (event : ι → Prop)
    [DecidablePred event] :
    (FiniteLaw.uniform ι).real (fun i => if event i then 1 else 0) =
      ((Finset.univ.filter event).card : ℝ) / Fintype.card ι := by
  rw [FiniteLaw.uniform_real]
  simp only [Finset.sum_boole, div_eq_mul_inv, mul_comm]

/-- Paper: b:mb-upper. Fourier control bounds the actual finite count of points close to zero,
including any boundary atoms. -/
theorem finite_small_arc_mass {ι : Type*} [Fintype ι] (law : FiniteLaw ι)
    (x : ι → ℝ) {F : ℕ} (hF : 0 < F) {delta E : ℝ} (hdelta : 0 ≤ delta) (hE : 0 ≤ E)
    (hmode : ∀ n : ℤ, n ≠ 0 → |n| < (F : ℤ) →
      ‖law.complex (fun i => e ((n : ℝ) * x i))‖ ≤ E) :
    law.real (fun i => if circleNorm (x i) < delta then 1 else 0) ≤
      2 * delta + 2 / Real.sqrt F + (F : ℝ) * E := by
  classical
  let X : ι → UnitAddCircle := fun i => (x i : UnitAddCircle)
  have h := Fourier.measure_closedBall_fourier_sqrt (law.imageMeasure X) hF 0 hdelta hE
    (fun n hn hnF => by
      rw [law.imageMeasure_fourier]
      simpa only [X, fourier_real_argument] using hmode n hn hnF)
  rw [law.imageMeasure_real X (closedBall 0 delta) measurableSet_closedBall] at h
  apply le_trans (law.real_mono (fun i => ?_)) h
  by_cases hi : circleNorm (x i) < delta
  · have himem : X i ∈ closedBall 0 delta := by
      simpa only [X, mem_closedBall, dist_zero_right, circleNorm] using hi.le
    simp only [hi, himem, ite_true, le_refl]
  · simp only [hi, ite_false]
    split_ifs <;> norm_num

/-- Paper: b:mb-upper. Explicit finite counting bound, uniform in the interval origin and constant
phase. -/
theorem monomial_small_arc_count {s B L F : ℕ} (hs : 2 ≤ s) (hB : 0 < B) (hL : 0 < L)
    (hF : 0 < F) (A : ℤ) (c : ℝ) {a gap upper E delta : ℝ}
    (hgap : 0 < gap) (hE : 0 ≤ E) (hdelta : 0 ≤ delta)
    (hlower : gap ≤ |a|) (hupper : |a| ≤ upper)
    (hbudget : (s.factorial : ℝ) * (F : ℝ) * (B : ℝ) ^ (s - 1) * upper ≤ 1 / 2)
    (herror : (s - 1 : ℕ) / (B : ℝ) + vdError (s - 1) B L + 1 / (2 * L * gap) ≤
      E ^ (2 ^ (s - 1))) :
    ((Finset.univ.filter (fun p : Fin L =>
      circleNorm (a * (((A + (p.val : ℤ) : ℤ) : ℝ)) ^ s + c) < delta)).card : ℝ) / L ≤
        2 * delta + 2 / Real.sqrt F + (F : ℝ) * E := by
  classical
  letI : NeZero L := ⟨hL.ne'⟩
  have hmode (n : ℤ) (hn : n ≠ 0) (hnF : |n| < (F : ℤ)) :
      ‖(FiniteLaw.uniform (Fin L)).complex (fun p =>
        e ((n : ℝ) * (a * (((A + (p.val : ℤ) : ℤ) : ℝ)) ^ s + c)))‖ ≤ E := by
    rw [uniform_interval_complex hL A (fun y => e ((n : ℝ) * (a * (y : ℝ) ^ s + c)))]
    apply interval_monomial_weyl_le hs hB hL A c hgap hE hlower hupper hbudget herror hn
    exact_mod_cast hnF.le
  have h := finite_small_arc_mass (FiniteLaw.uniform (Fin L))
    (fun p => a * (((A + (p.val : ℤ) : ℤ) : ℝ)) ^ s + c) hF hdelta hE hmode
  rwa [uniform_event_card, Fintype.card_fin] at h

/-- Paper: b:mb-upper. A finite union of tests costs only the sum of their original failure
probabilities. -/
theorem finite_event_union_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (law : FiniteLaw ι) (event : κ → ι → Prop) (bounds : κ → ℝ)
    (hevent : ∀ j, law.real (fun i => if event j i then 1 else 0) ≤ bounds j) :
    law.real (fun i => if ∃ j, event j i then 1 else 0) ≤ ∑ j, bounds j := by
  classical
  have hpoint (i : ι) : (if ∃ j, event j i then (1 : ℝ) else 0) ≤
      ∑ j, if event j i then (1 : ℝ) else 0 := by
    by_cases hi : ∃ j, event j i
    · obtain ⟨j, hj⟩ := hi
      have h := Finset.single_le_sum (f := fun j => if event j i then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
      simpa only [hj, ite_true, show (∃ j, event j i) from ⟨j, hj⟩] using h
    · simp only [hi, ite_false]
      exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  apply (law.real_mono hpoint).trans
  rw [FiniteLaw.real_sum]
  exact Finset.sum_le_sum (fun j _ => hevent j)

end GelfondSarnak.TestGeometry
