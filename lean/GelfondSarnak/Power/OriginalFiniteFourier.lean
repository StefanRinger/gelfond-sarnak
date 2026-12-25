import GelfondSarnak.Drawing.GeometricSamples
import GelfondSarnak.Drawing.ArcTranslation
import GelfondSarnak.Selection.ClosedMultiplicationGeometry
import GelfondSarnak.Differencing.Interval

/-! # Finite Fourier counting with the unchanged ambient-scale mass

The original piece has `L` samples and is measured with denominator `Y`.
The nonempty piece is normalized to a probability law exactly once, then
multiplied by its actual mass `L/Y`. Empty pieces are treated separately.
Closed arcs retain all endpoint atoms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

private theorem original_mass_absolute_difference {length ambient : ℝ}
    (hlength : 0 < length) (hambient : 0 < ambient) (count arcLength : ℝ) :
    |count / ambient - (length / ambient) * arcLength| =
      (length / ambient) * |count / length - arcLength| := by
  have hidentity : count / ambient - (length / ambient) * arcLength =
      (length / ambient) * (count / length - arcLength) := by
    field_simp [hlength.ne', hambient.ne']
    <;> ring
  rw [hidentity, abs_mul, abs_of_nonneg (div_nonneg hlength.le hambient.le)]

/-- Paper: a:fejer, b:sp-analytic. Bounds for the actual finite
Fourier sums imply arc discrepancy with the unchanged ambient denominator.
The constant mode is exactly the original mass `L/Y`, even on arbitrarily
short pieces. The empty piece is included, with no uniform law on `Fin 0`. -/
theorem original_finite_arc_discrepancy {L H : ℕ} (phase : Fin L → ℝ)
    {Y E : ℝ} (hY : 0 < Y) (hH : 0 < H) (hE : 0 ≤ E)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < (H : ℤ) →
      ‖∑ p : Fin L, e ((k : ℝ) * phase p)‖ ≤ Y * E) (I : ArcSet) :
    |((Finset.univ.filter (fun p : Fin L =>
        (phase p : UnitAddCircle) ∈ I.carrier)).card : ℝ) / Y -
      ((L : ℝ) / Y) * I.length| ≤
      ((L : ℝ) / Y) * (2 / Real.sqrt (H : ℝ)) + (H : ℝ) * E := by
  by_cases hL : L = 0
  · subst L
    simpa using (mul_nonneg (Nat.cast_nonneg H) hE)
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hLpos
  letI : NeZero L := ⟨hL⟩
  have hmodeLaw (k : ℤ) (hk : k ≠ 0) (hkH : |k| < (H : ℤ)) :
      ‖(FiniteLaw.uniform (Fin L)).complex
        (fun p => fourier k (phase p : UnitAddCircle))‖ ≤
        (Y / (L : ℝ)) * E := by
    rw [FiniteLaw.uniform_complex]
    simp only [Fintype.card_fin, Drawing.fourier_real_eq_e]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (L : ℝ)⁻¹ * (Y * E) :=
        mul_le_mul_of_nonneg_left (hmode k hk hkH) (inv_nonneg.mpr hLreal.le)
      _ = _ := by ring
  have hdisc := Drawing.finiteLaw_arc_discrepancy (FiniteLaw.uniform (Fin L))
    (fun p => (phase p : UnitAddCircle)) hH I
    (mul_nonneg (div_nonneg hY.le hLreal.le) hE) hmodeLaw
  have hprobability : (FiniteLaw.uniform (Fin L)).real
      (fun p => if (phase p : UnitAddCircle) ∈ I.carrier then 1 else 0) =
      ((Finset.univ.filter (fun p : Fin L =>
        (phase p : UnitAddCircle) ∈ I.carrier)).card : ℝ) / (L : ℝ) := by
    rw [FiniteLaw.uniform_real]
    simp only [Fintype.card_fin, Finset.sum_boole, div_eq_mul_inv, mul_comm]
  rw [hprobability] at hdisc
  rw [original_mass_absolute_difference hLreal hY]
  calc
    _ ≤ ((L : ℝ) / Y) *
        (2 / Real.sqrt (H : ℝ) + (H : ℝ) * ((Y / (L : ℝ)) * E)) :=
      mul_le_mul_of_nonneg_left hdisc (div_nonneg hLreal.le hY.le)
    _ = _ := by
      rw [mul_add]
      congr 1
      field_simp [hLreal.ne', hY.ne']
      <;> ring

/-- Paper: a:fejer, b:sp-analytic. Actual circle-norm failures
have the original mass bound. The comparison uses the genuine closed arc
hull, hence also counts atoms exactly at distance `radius`; no endpoint
or short-piece mass is discarded. -/
theorem original_finite_small_circle_count {L H : ℕ} (phase : Fin L → ℝ)
    {Y E radius : ℝ} (hY : 0 < Y) (hH : 0 < H) (hE : 0 ≤ E)
    (hradius : 0 ≤ radius)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < (H : ℤ) →
      ‖∑ p : Fin L, e ((k : ℝ) * phase p)‖ ≤ Y * E) :
    ((Finset.univ.filter (fun p : Fin L =>
      circleNorm (phase p) ≤ radius)).card : ℝ) / Y ≤
      ((L : ℝ) / Y) * (2 * radius + 2 / Real.sqrt (H : ℝ)) + (H : ℝ) * E := by
  have hmass : 0 ≤ (L : ℝ) / Y := div_nonneg (Nat.cast_nonneg L) hY.le
  by_cases hhalf : radius ≤ 1 / 2
  · let I : ArcSet := (CircleArc.mk (-radius) (2 * radius)
      (by positivity) (by linarith)).closedHull
    have hdisc := original_finite_arc_discrepancy phase hY hH hE hmode I
    have hsubset : Finset.univ.filter (fun p : Fin L => circleNorm (phase p) ≤ radius) ⊆
        Finset.univ.filter (fun p : Fin L => (phase p : UnitAddCircle) ∈ I.carrier) := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
      have hp' := (Finset.mem_filter.mp hp).2
      change (phase p : UnitAddCircle) ∈ closedArcHull (-radius) (2 * radius)
      simpa only [sub_zero, zero_sub] using
        circleNorm_sub_mem_closedArcHull (phase p) 0 radius
          (by simpa only [sub_zero] using hp')
    have hcard : ((Finset.univ.filter
        (fun p : Fin L => circleNorm (phase p) ≤ radius)).card : ℝ) ≤
        ((Finset.univ.filter (fun p : Fin L =>
          (phase p : UnitAddCircle) ∈ I.carrier)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    have hupper := (abs_le.mp hdisc).2
    change _ - ((L : ℝ) / Y) * (2 * radius) ≤ _ at hupper
    have hcompare := div_le_div_of_nonneg_right hcard hY.le
    nlinarith
  · have hcard : ((Finset.univ.filter
        (fun p : Fin L => circleNorm (phase p) ≤ radius)).card : ℝ) ≤ L := by
      exact_mod_cast (show (Finset.univ.filter
        (fun p : Fin L => circleNorm (phase p) ≤ radius)).card ≤ L by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_le_card (Finset.filter_subset
            (fun p : Fin L => circleNorm (phase p) ≤ radius) Finset.univ))
    have hradiusLarge : 1 ≤ 2 * radius := by linarith
    have hfactor : 1 ≤ 2 * radius + 2 / Real.sqrt (H : ℝ) :=
      hradiusLarge.trans (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ (L : ℝ) / Y := div_le_div_of_nonneg_right hcard hY.le
      _ ≤ ((L : ℝ) / Y) * (2 * radius + 2 / Real.sqrt (H : ℝ)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hfactor hmass
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg H) hE)

/-- Paper: a:fejer, b:sp-analytic. The original integer-interval
Fourier sums give the same closed-circle count on their literal sample set.
The ambient denominator is retained for every interval length, including zero. -/
theorem original_interval_small_circle_count {L H : ℕ} (A : ℤ) (phase : ℝ → ℝ)
    {Y E radius : ℝ} (hY : 0 < Y) (hH : 0 < H) (hE : 0 ≤ E)
    (hradius : 0 ≤ radius)
    (hmode : ∀ k : ℤ, k ≠ 0 → |k| < (H : ℤ) →
      ‖intervalSum A L (fun y => e ((k : ℝ) * phase (y : ℝ)))‖ ≤ Y * E) :
    ((Finset.univ.filter (fun p : Fin L =>
      circleNorm (phase ((A + (p.val : ℤ) : ℤ) : ℝ)) ≤ radius)).card : ℝ) / Y ≤
      ((L : ℝ) / Y) * (2 * radius + 2 / Real.sqrt (H : ℝ)) + (H : ℝ) * E := by
  apply original_finite_small_circle_count
    (fun p : Fin L => phase ((A + (p.val : ℤ) : ℤ) : ℝ)) hY hH hE hradius
  intro k hk hkH
  simpa only [intervalSum, Finset.sum_range] using hmode k hk hkH

end GelfondSarnak.PowerTransfer
