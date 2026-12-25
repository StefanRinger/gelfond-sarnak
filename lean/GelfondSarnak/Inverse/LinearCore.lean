module

public import GelfondSarnak.Inverse.Counting

@[expose] public section

/-! # The finite linear core of the simultaneous inverse estimate -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

/-- Paper: a:weyl-inverse. Explicit linear inverse bounds before the numerical power budget is
substituted. -/
theorem linear_inverse_core (A : Finset ℤ) (delta Y eta alpha beta : ℝ)
    (hdelta : 0 < delta) (hY : 0 < Y) (heta : 0 ≤ eta)
    (hdense : delta * Y ≤ A.card) (hlarge : 2 < delta * Y)
    (hsmall : 3 / Y + 4 * eta + 16 * eta / delta ≤ delta / 2)
    (hnoise : 4 * eta / delta ≤ 1)
    (hA : ∀ n ∈ A, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (hnear : ∀ n ∈ A, circleNorm (alpha * n + beta) ≤ eta) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 4 / delta ∧
      Y * circleNorm ((r : ℝ) * alpha) ≤ 12 * r * eta / delta ∧
      circleNorm ((r : ℝ) * beta) ≤ r * eta + 24 * r * eta / delta := by
  obtain ⟨n, hn, m, hm, hnm, hdiff⟩ :=
    exists_short_difference A delta Y hdelta hY.le hdense hlarge hA
  let r := (m - n).toNat
  have hrpos : 0 < r := by dsimp [r]; omega
  have hrz : (r : ℤ) = m - n := Int.toNat_of_nonneg (by omega)
  have hrr : (r : ℝ) = (m : ℝ) - n := by exact_mod_cast hrz
  have hr : (r : ℝ) ≤ 4 / delta := by simpa only [← hrz, Int.cast_natCast] using hdiff
  have hrep : (r : ℝ) * alpha = (alpha * m + beta) - (alpha * n + beta) := by rw [hrr]; ring
  have hab : circleNorm ((r : ℝ) * alpha) ≤ 2 * eta := by
    rw [hrep]
    exact (circleNorm_sub_le _ _).trans (by linarith [hnear n hn, hnear m hm])
  let theta := (r : ℝ) * alpha - round ((r : ℝ) * alpha)
  have habs : |theta| = circleNorm ((r : ℝ) * alpha) :=
    (circleNorm_eq_abs_sub_round _).symm
  have htheta : |theta| ≤ 2 * eta := habs.trans_le hab
  have heps : 0 ≤ (r : ℝ) * eta := mul_nonneg (Nat.cast_nonneg _) heta
  have hepsBound : (r : ℝ) * eta ≤ 4 * eta / delta := by
    convert mul_le_mul_of_nonneg_right hr heta using 1 <;> ring
  have heps1 : (r : ℝ) * eta ≤ 1 := hepsBound.trans hnoise
  have hshift (j : ℤ) (hj : j ∈ A) : circleNorm (theta * j + (r : ℝ) * beta) ≤ r * eta := by
    have he : theta * j + (r : ℝ) * beta =
        (r : ℝ) * (alpha * j + beta) - ((round ((r : ℝ) * alpha) * j : ℤ) : ℝ) := by
      dsimp [theta]
      push_cast
      ring
    rw [he, circleNorm_sub_int]
    exact (circleNorm_nat_mul_le r _).trans (mul_le_mul_of_nonneg_left (hnear j hj) (Nat.cast_nonneg _))
  have hxbound : Y * |theta| ≤ 12 * r * eta / delta := by
    by_cases hz : theta = 0
    · simp only [hz, abs_zero, mul_zero]
      positivity
    have hc := card_nearInteger_linear_le A Y theta ((r : ℝ) * beta) (r * eta)
      hY.le hz heps heps1 hA hshift
    have hmul := mul_le_mul_of_nonneg_right (hdense.trans hc) (abs_nonneg theta)
    have he : (3 + 2 * Y * |theta|) * (1 + 2 * ((r : ℝ) * eta) / |theta|) * |theta| =
        3 * |theta| + 2 * |theta| * (Y * |theta|) + 6 * r * eta + 4 * r * eta * (Y * |theta|) := by
      field_simp [abs_ne_zero.2 hz]
      ring
    rw [he] at hmul
    have hthree : 3 / Y * (Y * |theta|) = 3 * |theta| := by field_simp [hY.ne']
    have htwo := mul_le_mul_of_nonneg_right htheta (by positivity : 0 ≤ 2 * (Y * |theta|))
    have hlocal : 3 / Y + 4 * eta + 4 * (r : ℝ) * eta ≤ delta / 2 := by
      have he : 16 * eta / delta = 4 * (4 * eta / delta) := by ring
      rw [he] at hsmall
      nlinarith [hepsBound]
    have hlocalMul := mul_le_mul_of_nonneg_right hlocal (by positivity : 0 ≤ Y * |theta|)
    apply (le_div_iff₀ hdelta).2
    nlinarith
  have hnB := hA n hn
  have hterm : circleNorm (theta * n) ≤ 2 * Y * |theta| := by
    calc
      circleNorm (theta * n) ≤ |theta * n| := circleNorm_le_abs _
      _ = |theta| * (n : ℝ) := by rw [abs_mul, abs_of_nonneg hnB.1]
      _ ≤ |theta| * (2 * Y) := mul_le_mul_of_nonneg_left hnB.2 (abs_nonneg theta)
      _ = _ := by ring
  have hbeta : circleNorm ((r : ℝ) * beta) ≤ r * eta + 2 * Y * |theta| := by
    have hh := circleNorm_sub_le (theta * n + (r : ℝ) * beta) (theta * n)
    have he : theta * n + (r : ℝ) * beta - theta * n = (r : ℝ) * beta := by ring
    rw [he] at hh
    exact hh.trans (add_le_add (hshift n hn) hterm)
  refine ⟨r, hrpos, hr, ?_, ?_⟩
  · rwa [habs] at hxbound
  · have he : 24 * (r : ℝ) * eta / delta = 2 * (12 * r * eta / delta) := by ring
    rw [he]
    nlinarith

end GelfondSarnak
