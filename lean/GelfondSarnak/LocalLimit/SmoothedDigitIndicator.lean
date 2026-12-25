import GelfondSarnak.Fourier.TentTail
import GelfondSarnak.Foundation.CharactersCore

/-!
# Trapezoid smoothing for single base-`q` digit indicators

For `q ≥ 2`, a digit `b : Fin q`, and `0 < Δ < 1 / (4q)`, the smooth periodic
trapezoid `smoothDigit q b Δ` is an explicit difference of two `circleTent`
functions of radii `r_+ = 1/(2q) + Δ` and `r_- = 1/(2q) - Δ`:

- `0 ≤ smoothDigit q b Δ x ≤ 1`;
- it differs from the indicator of `{⌊q x⌋ mod q = b}` only within distance
  `Δ` of the endpoints `b/q` and `(b+1)/q`, hence is bounded pointwise by the
  sum of two scaled `circleTent (2Δ)` majorants;
- its Fourier coefficients vanish at every nonzero multiple of `q`, equal `1/q`
  at `k = 0`, and satisfy `|c_k| ≤ min(1/(π|k|), 1/(2π²Δk²))` for `k ≠ 0`;
- its truncated Fourier sum on `[-H, H]` approximates it uniformly within
  `2 / (Δ H)` and has `ℓ¹` coefficient sum `O(1 + log (1/Δ))`.

This implements the smoothing in the paper `b:local-limit-selected-digits`
(`appendices/integer-laws.tex`) reusing `GelfondSarnak.Fourier.TentTail`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLimit

open scoped BigOperators
open GelfondSarnak.Fourier

noncomputable section

/-- Center of the digit arc `[b/q, (b+1)/q)` on `ℝ/ℤ`. -/
def digitArcCenter (q : ℕ) (b : Fin q) : ℝ :=
  ((2 * b.val + 1 : ℕ) : ℝ) / (2 * (q : ℝ))

/-- Outer tent radius `1/(2q) + Δ`. -/
def smoothDigitRPlus (q : ℕ) (Δ : ℝ) : ℝ := 1 / (2 * (q : ℝ)) + Δ

/-- Inner tent radius `1/(2q) - Δ`. -/
def smoothDigitRMinus (q : ℕ) (Δ : ℝ) : ℝ := 1 / (2 * (q : ℝ)) - Δ

/-- Smooth trapezoid indicator of the base-`q` digit `b` with slope width `2Δ`. -/
def smoothDigit (q : ℕ) (b : Fin q) (Δ : ℝ) (x : UnitAddCircle) : ℝ :=
  let rP := smoothDigitRPlus q Δ
  let rM := smoothDigitRMinus q Δ
  let c : UnitAddCircle := (digitArcCenter q b : UnitAddCircle)
  (rP * circleTent rP (x - c) - rM * circleTent rM (x - c)) / (2 * Δ)

/-- Indicator of the digit condition `⌊q x⌋ mod q = b` on `ℝ`. -/
def digitArcIndicator (q : ℕ) (b : Fin q) (x : ℝ) : ℝ :=
  if Int.floor ((q : ℝ) * x) % (q : ℤ) = (b.val : ℤ) then 1 else 0

/-- Exact Fourier coefficient of `smoothDigit q b Δ` at frequency `k : ℤ`. -/
def smoothDigitCoeff (q : ℕ) (b : Fin q) (Δ : ℝ) (k : ℤ) : ℂ :=
  let rP := smoothDigitRPlus q Δ
  let rM := smoothDigitRMinus q Δ
  e (-(k : ℝ) * digitArcCenter q b) *
    (((rP * tentCoefficient rP k - rM * tentCoefficient rM k) / (2 * Δ) : ℝ) : ℂ)

/-- Symmetric Fourier truncation of `smoothDigit q b Δ` at cutoff `H`. -/
def smoothDigitPoly (q : ℕ) (b : Fin q) (Δ : ℝ) (H : ℕ) (x : UnitAddCircle) : ℂ :=
  ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), smoothDigitCoeff q b Δ k * fourier k x

theorem smoothDigit_radii_bounds {q : ℕ} (hq : 2 ≤ q) {Δ : ℝ}
    (hΔ : 0 < Δ) (hΔsmall : Δ < 1 / (4 * (q : ℝ))) :
    0 < smoothDigitRMinus q Δ ∧
      smoothDigitRMinus q Δ < smoothDigitRPlus q Δ ∧
      smoothDigitRPlus q Δ ≤ 1 / 2 := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < q := by linarith
  have h1 : 1 / (4 * (q : ℝ)) < 1 / (2 * (q : ℝ)) := by
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h2 : 3 / (4 * (q : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  unfold smoothDigitRMinus smoothDigitRPlus
  refine ⟨by linarith, by linarith, ?_⟩
  have hsum : 1 / (2 * (q : ℝ)) + 1 / (4 * (q : ℝ)) = 3 / (4 * (q : ℝ)) := by ring
  linarith

private theorem r_mul_circleTent {r : ℝ} (hr : 0 < r) (x : UnitAddCircle) :
    r * circleTent r x = max 0 (r - ‖x‖) := by
  unfold circleTent
  by_cases h : ‖x‖ ≤ r
  · have h1 : 0 ≤ 1 - ‖x‖ / r := by
      have := (div_le_iff₀ hr).mpr (by linarith : ‖x‖ ≤ 1 * r)
      linarith
    rw [max_eq_right h1, max_eq_right (by linarith : 0 ≤ r - ‖x‖)]
    field_simp [hr.ne']
  · push_neg at h
    have h1 : 1 - ‖x‖ / r ≤ 0 := by
      have := (le_div_iff₀ hr).mpr (by linarith : 1 * r ≤ ‖x‖)
      linarith
    rw [max_eq_left h1, max_eq_left (by linarith : r - ‖x‖ ≤ 0), mul_zero]

private theorem circleNorm_le_abs (y : ℝ) : circleNorm y ≤ |y| := by
  rw [circleNorm_eq_abs_sub_round]
  have hhalf : |y - round y| ≤ 1 / 2 := abs_sub_round y
  rcases lt_trichotomy (round y) 0 with hneg | hzero | hpos
  · have h1 : (round y : ℝ) ≤ -1 := by exact_mod_cast (show round y ≤ -1 by omega)
    have h2 : y ≤ -1 / 2 := by linarith [(abs_le.mp hhalf).2]
    rw [abs_of_neg (by linarith : y < 0)]; linarith
  · simp [hzero]
  · have h1 : (1 : ℝ) ≤ (round y : ℝ) := by exact_mod_cast (show 1 ≤ round y by omega)
    have h2 : 1 / 2 ≤ y := by linarith [(abs_le.mp hhalf).1]
    rw [abs_of_pos (by linarith : 0 < y)]; linarith

theorem smoothDigit_bounds {q : ℕ} (hq : 2 ≤ q) (b : Fin q) {Δ : ℝ}
    (hΔ : 0 < Δ) (hΔsmall : Δ < 1 / (4 * (q : ℝ))) (x : UnitAddCircle) :
    0 ≤ smoothDigit q b Δ x ∧ smoothDigit q b Δ x ≤ 1 := by
  obtain ⟨hrM, hrMP, hrPhalf⟩ := smoothDigit_radii_bounds hq hΔ hΔsmall
  have hrP : 0 < smoothDigitRPlus q Δ := hrM.trans hrMP
  have hdiff : smoothDigitRPlus q Δ - smoothDigitRMinus q Δ = 2 * Δ := by
    unfold smoothDigitRPlus smoothDigitRMinus; ring
  unfold smoothDigit; dsimp only
  rw [r_mul_circleTent hrP, r_mul_circleTent hrM]
  set u := ‖x - (digitArcCenter q b : UnitAddCircle)‖
  by_cases h1 : u ≤ smoothDigitRMinus q Δ
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    have heq : (smoothDigitRPlus q Δ - u - (smoothDigitRMinus q Δ - u)) / (2 * Δ) = 1 := by
      field_simp [hΔ.ne']; linarith
    rw [heq]; norm_num
  · push_neg at h1
    rw [max_eq_left (by linarith : smoothDigitRMinus q Δ - u ≤ 0), sub_zero]
    by_cases h2 : u ≤ smoothDigitRPlus q Δ
    · rw [max_eq_right (by linarith)]
      constructor
      · exact div_nonneg (by linarith) (by positivity)
      · exact (div_le_one (by positivity)).mpr (by linarith)
    · push_neg at h2
      rw [max_eq_left (by linarith : smoothDigitRPlus q Δ - u ≤ 0), zero_div]
      norm_num

theorem smoothDigit_eq_one_of_norm_le {q : ℕ} (hq : 2 ≤ q) (b : Fin q) {Δ : ℝ}
    (hΔ : 0 < Δ) (hΔsmall : Δ < 1 / (4 * (q : ℝ))) (x : UnitAddCircle)
    (hx : ‖x - (digitArcCenter q b : UnitAddCircle)‖ ≤ smoothDigitRMinus q Δ) :
    smoothDigit q b Δ x = 1 := by
  obtain ⟨hrM, hrMP, _⟩ := smoothDigit_radii_bounds hq hΔ hΔsmall
  have hrP : 0 < smoothDigitRPlus q Δ := hrM.trans hrMP
  have hdiff : smoothDigitRPlus q Δ - smoothDigitRMinus q Δ = 2 * Δ := by
    unfold smoothDigitRPlus smoothDigitRMinus; ring
  unfold smoothDigit; dsimp only
  rw [r_mul_circleTent hrP, r_mul_circleTent hrM,
    max_eq_right (by linarith), max_eq_right (by linarith)]
  field_simp [hΔ.ne']
  linarith

theorem smoothDigit_eq_zero_of_norm_ge {q : ℕ} (hq : 2 ≤ q) (b : Fin q) {Δ : ℝ}
    (hΔ : 0 < Δ) (hΔsmall : Δ < 1 / (4 * (q : ℝ))) (x : UnitAddCircle)
    (hx : smoothDigitRPlus q Δ ≤ ‖x - (digitArcCenter q b : UnitAddCircle)‖) :
    smoothDigit q b Δ x = 0 := by
  obtain ⟨hrM, hrMP, _⟩ := smoothDigit_radii_bounds hq hΔ hΔsmall
  have hrP : 0 < smoothDigitRPlus q Δ := hrM.trans hrMP
  unfold smoothDigit; dsimp only
  rw [r_mul_circleTent hrP, r_mul_circleTent hrM,
    max_eq_left (by linarith), max_eq_left (by linarith), sub_zero, zero_div]

theorem digitArcIndicator_eq_of_fract {q : ℕ} (hq : 2 ≤ q) (b : Fin q) (x : ℝ) :
    digitArcIndicator q b x =
      if (b.val : ℝ) / (q : ℝ) ≤ Int.fract x ∧
         Int.fract x < ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)
      then 1 else 0 := by
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqZ : (q : ℤ) ≠ 0 := by omega
  have hfloor : Int.floor ((q : ℝ) * x) =
      (q : ℤ) * Int.floor x + Int.floor ((q : ℝ) * Int.fract x) := by
    have hx : (q : ℝ) * x = (q : ℝ) * Int.fract x + (((q : ℤ) * Int.floor x : ℤ) : ℝ) := by
      unfold Int.fract
      push_cast
      ring
    rw [hx, Int.floor_add_intCast]
    ring
  have h0 : 0 ≤ Int.floor ((q : ℝ) * Int.fract x) :=
    Int.floor_nonneg.mpr (mul_nonneg hqPos.le (Int.fract_nonneg x))
  have hlt : Int.floor ((q : ℝ) * Int.fract x) < (q : ℤ) := by
    apply Int.floor_lt.mpr
    simp only [Int.cast_natCast]
    nlinarith [Int.fract_lt_one x]
  have hmod : Int.floor ((q : ℝ) * x) % (q : ℤ) = Int.floor ((q : ℝ) * Int.fract x) := by
    rw [hfloor, Int.mul_add_emod_self_left, Int.emod_eq_of_lt h0 hlt]
  have hiff : Int.floor ((q : ℝ) * Int.fract x) = (b.val : ℤ) ↔
      (b.val : ℝ) / (q : ℝ) ≤ Int.fract x ∧
      Int.fract x < ((b.val + 1 : ℕ) : ℝ) / (q : ℝ) := by
    rw [Int.floor_eq_iff, div_le_iff₀ hqPos, lt_div_iff₀ hqPos]
    push_cast
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  unfold digitArcIndicator
  rw [hmod]
  simp only [hiff]

theorem digitArcIndicator_nat_div {q : ℕ} (hq : 2 ≤ q) (b : Fin q) (y j : ℕ) :
    digitArcIndicator q b ((y : ℝ) / (q : ℝ) ^ (j + 1)) =
      if (y / q ^ j) % q = b.val then 1 else 0 := by
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqPowPos : 0 < q ^ j := pow_pos (by omega) j
  have harg : (q : ℝ) * ((y : ℝ) / (q : ℝ) ^ (j + 1)) = (y : ℝ) / ((q ^ j : ℕ) : ℝ) := by
    rw [pow_succ, Nat.cast_pow]
    field_simp [hqPos.ne']
  have hfloor : Int.floor ((y : ℝ) / ((q ^ j : ℕ) : ℝ)) = ((y / q ^ j : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by exact_mod_cast hqPowPos)]
      exact_mod_cast Nat.div_mul_le_self y (q ^ j)
    · rw [div_lt_iff₀ (by exact_mod_cast hqPowPos)]
      have hnat : y < (y / q ^ j + 1) * q ^ j := by
        simpa [mul_comm] using Nat.lt_mul_div_succ y hqPowPos
      exact_mod_cast hnat
  unfold digitArcIndicator
  rw [harg, hfloor]
  have hmod : (((y / q ^ j : ℕ) : ℤ) % (q : ℤ) = (b.val : ℤ)) ↔ (y / q ^ j) % q = b.val := by
    exact_mod_cast Iff.rfl
  simp only [hmod]

theorem two_circleTent_ge_indicator {Δ : ℝ} (hΔ : 0 < Δ) (hΔhalf : 2 * Δ ≤ 1 / 2)
    (x : ℝ) :
    (if circleNorm x ≤ Δ then (1 : ℝ) else 0) ≤ 2 * circleTent (2 * Δ) (x : UnitAddCircle) := by
  split_ifs with hx
  · have hnorm : ‖(x : UnitAddCircle)‖ ≤ Δ := hx
    have hdiv : ‖(x : UnitAddCircle)‖ / (2 * Δ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have htent : 1 / 2 ≤ circleTent (2 * Δ) (x : UnitAddCircle) := by
      unfold circleTent
      exact le_max_of_le_right (by linarith)
    linarith
  · exact mul_nonneg (by norm_num) (circleTent_nonneg _ _)

/-- Pointwise comparison between `smoothDigit` and the exact digit indicator:
they agree whenever `x` stays strictly beyond distance `Δ` from both arc endpoints. -/
theorem abs_smoothDigit_sub_indicator_le {q : ℕ} (hq : 2 ≤ q) (b : Fin q) {Δ : ℝ}
    (hΔ : 0 < Δ) (hΔsmall : Δ < 1 / (4 * (q : ℝ))) (x : ℝ) :
    |smoothDigit q b Δ (x : UnitAddCircle) - digitArcIndicator q b x| ≤
      2 * circleTent (2 * Δ) (((x - (b.val : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle) +
      2 * circleTent (2 * Δ) (((x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < q := by linarith
  have h2Δhalf : 2 * Δ ≤ 1 / 2 := by
    have : 1 / (4 * (q : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hleft := two_circleTent_ge_indicator hΔ h2Δhalf (x - (b.val : ℝ) / (q : ℝ))
  have hright := two_circleTent_ge_indicator hΔ h2Δhalf (x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ))
  suffices h : |smoothDigit q b Δ (x : UnitAddCircle) - digitArcIndicator q b x| ≤
      (if circleNorm (x - (b.val : ℝ) / (q : ℝ)) ≤ Δ then 1 else 0) +
      (if circleNorm (x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) ≤ Δ then 1 else 0) by
    exact h.trans (add_le_add hleft hright)
  have hs := smoothDigit_bounds hq b hΔ hΔsmall (x : UnitAddCircle)
  have hind : 0 ≤ digitArcIndicator q b x ∧ digitArcIndicator q b x ≤ 1 := by
    unfold digitArcIndicator; split_ifs <;> norm_num
  have htriv : |smoothDigit q b Δ (x : UnitAddCircle) - digitArcIndicator q b x| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  by_cases hL : circleNorm (x - (b.val : ℝ) / (q : ℝ)) ≤ Δ
  · rw [if_pos hL]
    have hnonneg : (0 : ℝ) ≤ if circleNorm (x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) ≤ Δ then 1 else 0 := by
      split_ifs <;> norm_num
    linarith
  by_cases hR : circleNorm (x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) ≤ Δ
  · rw [if_neg hL, if_pos hR]; linarith
  rw [if_neg hL, if_neg hR, add_zero]
  push_neg at hL hR
  have hcenter_def : digitArcCenter q b = (b.val : ℝ) / (q : ℝ) + 1 / (2 * (q : ℝ)) := by
    unfold digitArcCenter; push_cast; field_simp [hqPos.ne']
  have hcenter_def2 : digitArcCenter q b = ((b.val + 1 : ℕ) : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) := by
    unfold digitArcCenter; push_cast; field_simp [hqPos.ne']; ring
  have hfrac0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfrac1 : Int.fract x < 1 := Int.fract_lt_one x
  rw [digitArcIndicator_eq_of_fract hq b x]
  split_ifs with hin
  · have hdistL : Δ < Int.fract x - (b.val : ℝ) / (q : ℝ) := by
      by_contra hle; push_neg at hle
      have h1 : circleNorm (Int.fract x - (b.val : ℝ) / (q : ℝ)) ≤ Δ := by
        calc circleNorm (Int.fract x - (b.val : ℝ) / (q : ℝ))
            ≤ |Int.fract x - (b.val : ℝ) / (q : ℝ)| := circleNorm_le_abs _
          _ = Int.fract x - (b.val : ℝ) / (q : ℝ) := abs_of_nonneg (by linarith [hin.1])
          _ ≤ Δ := hle
      have h2 : circleNorm (Int.fract x - (b.val : ℝ) / (q : ℝ)) =
          circleNorm (x - (b.val : ℝ) / (q : ℝ)) := by
        rw [show Int.fract x - (b.val : ℝ) / (q : ℝ) = (x - (b.val : ℝ) / (q : ℝ)) - Int.floor x by
          unfold Int.fract; ring, circleNorm_sub_int]
      linarith
    have hdistR : Δ < ((b.val + 1 : ℕ) : ℝ) / (q : ℝ) - Int.fract x := by
      by_contra hle; push_neg at hle
      have h1 : circleNorm (Int.fract x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) ≤ Δ := by
        calc circleNorm (Int.fract x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ))
            ≤ |Int.fract x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)| := circleNorm_le_abs _
          _ = ((b.val + 1 : ℕ) : ℝ) / (q : ℝ) - Int.fract x := by
              rw [abs_of_neg (by linarith [hin.2])]; ring
          _ ≤ Δ := hle
      have h2 : circleNorm (Int.fract x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) =
          circleNorm (x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) := by
        rw [show Int.fract x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ) =
          (x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) - Int.floor x by
          unfold Int.fract; ring, circleNorm_sub_int]
      linarith
    have hnormC : ‖(x : UnitAddCircle) - (digitArcCenter q b : UnitAddCircle)‖ ≤
        smoothDigitRMinus q Δ := by
      rw [← AddCircle.coe_sub]
      change circleNorm (x - digitArcCenter q b) ≤ _
      have heq : circleNorm (x - digitArcCenter q b) =
          circleNorm (Int.fract x - digitArcCenter q b) := by
        rw [show Int.fract x - digitArcCenter q b = (x - digitArcCenter q b) - Int.floor x by
          unfold Int.fract; ring, circleNorm_sub_int]
      rw [heq]
      calc circleNorm (Int.fract x - digitArcCenter q b)
          ≤ |Int.fract x - digitArcCenter q b| := circleNorm_le_abs _
        _ ≤ smoothDigitRMinus q Δ := by
            rw [abs_le]; unfold smoothDigitRMinus; constructor <;> linarith
    rw [smoothDigit_eq_one_of_norm_le hq b hΔ hΔsmall _ hnormC]
    norm_num
  · have hnormC : smoothDigitRPlus q Δ ≤
        ‖(x : UnitAddCircle) - (digitArcCenter q b : UnitAddCircle)‖ := by
      rw [← AddCircle.coe_sub]
      change _ ≤ circleNorm (x - digitArcCenter q b)
      have heq : circleNorm (x - digitArcCenter q b) =
          circleNorm (Int.fract x - digitArcCenter q b) := by
        rw [show Int.fract x - digitArcCenter q b = (x - digitArcCenter q b) - Int.floor x by
          unfold Int.fract; ring, circleNorm_sub_int]
      rw [heq, circleNorm_eq_abs_sub_round]
      set z : ℤ := round (Int.fract x - digitArcCenter q b)
      by_contra hlt; push_neg at hlt
      have hb0 : (0 : ℝ) ≤ (b.val : ℝ) / (q : ℝ) := by positivity
      have hb1 : ((b.val + 1 : ℕ) : ℝ) / (q : ℝ) ≤ 1 := by
        rw [div_le_one hqPos]; exact_mod_cast b.isLt
      have hc0 : 0 < digitArcCenter q b := by rw [hcenter_def]; positivity
      have hc1 : digitArcCenter q b < 1 := by
        have hpos : 0 < 1 / (2 * (q : ℝ)) := by positivity
        linarith [hcenter_def2, hb1, hpos]
      have hrP : smoothDigitRPlus q Δ ≤ 1 / 2 := (smoothDigit_radii_bounds hq hΔ hΔsmall).2.2
      have habs : |(Int.fract x - digitArcCenter q b) - (z : ℝ)| < smoothDigitRPlus q Δ := hlt
      rw [abs_lt] at habs
      have hz_range : -1 ≤ z ∧ z ≤ 1 := by
        have h1 : (-2 : ℝ) < (z : ℝ) := by linarith
        have h2 : (z : ℝ) < (2 : ℝ) := by linarith
        constructor
        · by_contra hc; push_neg at hc
          have : (z : ℝ) ≤ -2 := by exact_mod_cast (show z ≤ -2 by omega)
          linarith
        · by_contra hc; push_neg at hc
          have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 2 ≤ z by omega)
          linarith
      rcases (by omega : z = -1 ∨ z = 0 ∨ z = 1) with hz | hz | hz
      · rw [hz, Int.cast_neg, Int.cast_one] at habs
        have hnear : circleNorm (x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) ≤ Δ := by
          have hsh : circleNorm (x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) =
              circleNorm (Int.fract x - (((b.val + 1 : ℕ) : ℝ) / (q : ℝ) - 1)) := by
            rw [show Int.fract x - (((b.val + 1 : ℕ) : ℝ) / (q : ℝ) - 1) =
              (x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) - ((Int.floor x - 1 : ℤ) : ℝ) by
              unfold Int.fract; push_cast; ring, circleNorm_sub_int]
          rw [hsh]
          calc circleNorm (Int.fract x - (((b.val + 1 : ℕ) : ℝ) / (q : ℝ) - 1))
              ≤ |Int.fract x - (((b.val + 1 : ℕ) : ℝ) / (q : ℝ) - 1)| := circleNorm_le_abs _
            _ ≤ Δ := by
                rw [abs_le]; unfold smoothDigitRPlus at habs
                constructor <;> linarith
        linarith
      · rw [hz, Int.cast_zero] at habs
        unfold smoothDigitRPlus at habs
        by_cases hleftCase : Int.fract x < (b.val : ℝ) / (q : ℝ)
        · have hnear : circleNorm (x - (b.val : ℝ) / (q : ℝ)) ≤ Δ := by
            have hsh : circleNorm (x - (b.val : ℝ) / (q : ℝ)) =
                circleNorm (Int.fract x - (b.val : ℝ) / (q : ℝ)) := by
              rw [show Int.fract x - (b.val : ℝ) / (q : ℝ) =
                (x - (b.val : ℝ) / (q : ℝ)) - Int.floor x by unfold Int.fract; ring,
                circleNorm_sub_int]
            rw [hsh]
            calc circleNorm (Int.fract x - (b.val : ℝ) / (q : ℝ))
                ≤ |Int.fract x - (b.val : ℝ) / (q : ℝ)| := circleNorm_le_abs _
              _ ≤ Δ := by rw [abs_le]; constructor <;> linarith
          linarith
        · push_neg at hleftCase
          have hrightCase : ((b.val + 1 : ℕ) : ℝ) / (q : ℝ) ≤ Int.fract x := by
            by_contra hlt'; exact hin ⟨hleftCase, lt_of_not_ge hlt'⟩
          have hnear : circleNorm (x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) ≤ Δ := by
            have hsh : circleNorm (x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) =
                circleNorm (Int.fract x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) := by
              rw [show Int.fract x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ) =
                (x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)) - Int.floor x by unfold Int.fract; ring,
                circleNorm_sub_int]
            rw [hsh]
            calc circleNorm (Int.fract x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ))
                ≤ |Int.fract x - ((b.val + 1 : ℕ) : ℝ) / (q : ℝ)| := circleNorm_le_abs _
              _ ≤ Δ := by rw [abs_le]; constructor <;> linarith
          linarith
      · rw [hz, Int.cast_one] at habs
        have hnear : circleNorm (x - (b.val : ℝ) / (q : ℝ)) ≤ Δ := by
          have hsh : circleNorm (x - (b.val : ℝ) / (q : ℝ)) =
              circleNorm (Int.fract x - ((b.val : ℝ) / (q : ℝ) + 1)) := by
            rw [show Int.fract x - ((b.val : ℝ) / (q : ℝ) + 1) =
              (x - (b.val : ℝ) / (q : ℝ)) - ((Int.floor x + 1 : ℤ) : ℝ) by
              unfold Int.fract; push_cast; ring, circleNorm_sub_int]
          rw [hsh]
          calc circleNorm (Int.fract x - ((b.val : ℝ) / (q : ℝ) + 1))
              ≤ |Int.fract x - ((b.val : ℝ) / (q : ℝ) + 1)| := circleNorm_le_abs _
            _ ≤ Δ := by rw [abs_le]; unfold smoothDigitRPlus at habs; constructor <;> linarith
        linarith
    rw [smoothDigit_eq_zero_of_norm_ge hq b hΔ hΔsmall _ hnormC]
    norm_num

theorem smoothDigitCoeff_zero {q : ℕ} (hq : 2 ≤ q) (b : Fin q) {Δ : ℝ} (hΔ : 0 < Δ) :
    smoothDigitCoeff q b Δ 0 = ((1 / (q : ℝ) : ℝ) : ℂ) := by
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold smoothDigitCoeff
  simp only [Int.cast_zero, neg_zero, zero_mul, e_zero, one_mul, tentCoefficient_zero]
  congr 1
  unfold smoothDigitRPlus smoothDigitRMinus
  field_simp [hΔ.ne', hqPos.ne']
  ring

theorem smoothDigitCoeff_ne_zero_formula {q : ℕ} (b : Fin q) {Δ : ℝ}
    (hΔ : 0 < Δ) {k : ℤ} (hk : k ≠ 0) :
    smoothDigitCoeff q b Δ k =
      e (-(k : ℝ) * digitArcCenter q b) *
        ((Real.sin (Real.pi * (k : ℝ) / (q : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) * Δ) /
          (2 * Δ * Real.pi ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
  have hrP_ne : smoothDigitRPlus q Δ ≠ 0 := by
    have : 0 ≤ 1 / (2 * (q : ℝ)) := by positivity
    unfold smoothDigitRPlus; linarith
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have htrig (α β : ℝ) : Real.sin (α + β) ^ 2 - Real.sin (α - β) ^ 2 =
      Real.sin (2 * α) * Real.sin (2 * β) := by
    rw [Real.sin_add, Real.sin_sub, Real.sin_two_mul, Real.sin_two_mul]
    ring
  unfold smoothDigitCoeff; dsimp only
  congr 1
  congr 1
  have hP : smoothDigitRPlus q Δ * tentCoefficient (smoothDigitRPlus q Δ) k =
      Real.sin (Real.pi * (k : ℝ) * smoothDigitRPlus q Δ) ^ 2 /
        (Real.pi ^ 2 * (k : ℝ) ^ 2) := by
    rw [tentCoefficient, if_neg hk]
    field_simp [hrP_ne, Real.pi_ne_zero, hkR]
  by_cases hrM_zero : smoothDigitRMinus q Δ = 0
  · rw [hP, hrM_zero, zero_mul, sub_zero]
    have hq_eq : 1 / (2 * (q : ℝ)) = Δ := by unfold smoothDigitRMinus at hrM_zero; linarith
    have heq1 : Real.pi * (k : ℝ) * smoothDigitRPlus q Δ = 2 * Real.pi * (k : ℝ) * Δ := by
      unfold smoothDigitRPlus; rw [hq_eq]; ring
    have heq2 : Real.pi * (k : ℝ) / (q : ℝ) = 2 * Real.pi * (k : ℝ) * Δ := by
      have : 1 / (q : ℝ) = 2 * Δ := by rw [← hq_eq]; ring
      rw [show Real.pi * (k : ℝ) / (q : ℝ) = Real.pi * (k : ℝ) * (1 / (q : ℝ)) by ring, this]
      ring
    rw [heq1, heq2, pow_two]
    field_simp [hΔ.ne', Real.pi_ne_zero, hkR]
  · have hM : smoothDigitRMinus q Δ * tentCoefficient (smoothDigitRMinus q Δ) k =
        Real.sin (Real.pi * (k : ℝ) * smoothDigitRMinus q Δ) ^ 2 /
          (Real.pi ^ 2 * (k : ℝ) ^ 2) := by
      rw [tentCoefficient, if_neg hk]
      field_simp [hrM_zero, Real.pi_ne_zero, hkR]
    rw [hP, hM, ← sub_div]
    have ha : Real.pi * (k : ℝ) * smoothDigitRPlus q Δ =
        Real.pi * (k : ℝ) / (2 * (q : ℝ)) + Real.pi * (k : ℝ) * Δ := by
      unfold smoothDigitRPlus; ring
    have hb : Real.pi * (k : ℝ) * smoothDigitRMinus q Δ =
        Real.pi * (k : ℝ) / (2 * (q : ℝ)) - Real.pi * (k : ℝ) * Δ := by
      unfold smoothDigitRMinus; ring
    rw [ha, hb, htrig]
    rw [show 2 * (Real.pi * (k : ℝ) / (2 * (q : ℝ))) = Real.pi * (k : ℝ) / (q : ℝ) by ring,
      show 2 * (Real.pi * (k : ℝ) * Δ) = 2 * Real.pi * (k : ℝ) * Δ by ring]
    field_simp [hΔ.ne', Real.pi_ne_zero, hkR]

/-- Key vanishing property: every nonzero multiple of `q` has zero coefficient. -/
theorem smoothDigitCoeff_eq_zero_of_dvd {q : ℕ} (hq : 2 ≤ q) (b : Fin q) {Δ : ℝ}
    (hΔ : 0 < Δ) {k : ℤ} (hk : k ≠ 0) (hdvd : (q : ℤ) ∣ k) :
    smoothDigitCoeff q b Δ k = 0 := by
  obtain ⟨m, rfl⟩ := hdvd
  rw [smoothDigitCoeff_ne_zero_formula b hΔ hk]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have harg : Real.pi * ((q * m : ℤ) : ℝ) / (q : ℝ) = (m : ℝ) * Real.pi := by
    push_cast; field_simp [hqR]
  rw [harg, Real.sin_int_mul_pi]
  simp

theorem norm_smoothDigitCoeff_le {q : ℕ} (b : Fin q) {Δ : ℝ} (hΔ : 0 < Δ)
    {k : ℤ} (hk : k ≠ 0) :
    ‖smoothDigitCoeff q b Δ k‖ ≤ 1 / (Real.pi * |(k : ℝ)|) ∧
    ‖smoothDigitCoeff q b Δ k‖ ≤ 1 / (2 * Real.pi ^ 2 * Δ * (k : ℝ) ^ 2) := by
  rw [smoothDigitCoeff_ne_zero_formula b hΔ hk, norm_mul, norm_e, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (show 0 < 2 * Δ * Real.pi ^ 2 * (k : ℝ) ^ 2 by
      have : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hk)
      positivity)]
  have hsin1 : |Real.sin (Real.pi * (k : ℝ) / (q : ℝ))| ≤ 1 := Real.abs_sin_le_one _
  have hsin2_1 : |Real.sin (2 * Real.pi * (k : ℝ) * Δ)| ≤ 1 := Real.abs_sin_le_one _
  have hsin2_lin : |Real.sin (2 * Real.pi * (k : ℝ) * Δ)| ≤ 2 * Real.pi * |(k : ℝ)| * Δ := by
    calc |Real.sin (2 * Real.pi * (k : ℝ) * Δ)|
        ≤ |2 * Real.pi * (k : ℝ) * Δ| := Real.abs_sin_le_abs
      _ = 2 * Real.pi * |(k : ℝ)| * Δ := by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos, abs_of_pos hΔ]
  have hkAbs : 0 < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  constructor
  · calc |Real.sin (Real.pi * (k : ℝ) / (q : ℝ))| * |Real.sin (2 * Real.pi * (k : ℝ) * Δ)| /
          (2 * Δ * Real.pi ^ 2 * (k : ℝ) ^ 2)
        ≤ 1 * (2 * Real.pi * |(k : ℝ)| * Δ) / (2 * Δ * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hsin1 hsin2_lin (abs_nonneg _) zero_le_one
      _ = 1 / (Real.pi * |(k : ℝ)|) := by
          have hk2 : (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
          rw [hk2]
          field_simp [hΔ.ne', Real.pi_ne_zero, hkAbs.ne']
  · calc |Real.sin (Real.pi * (k : ℝ) / (q : ℝ))| * |Real.sin (2 * Real.pi * (k : ℝ) * Δ)| /
          (2 * Δ * Real.pi ^ 2 * (k : ℝ) ^ 2)
        ≤ 1 * 1 / (2 * Δ * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hsin1 hsin2_1 (abs_nonneg _) zero_le_one
      _ = 1 / (2 * Real.pi ^ 2 * Δ * (k : ℝ) ^ 2) := by ring

private theorem harmonic_sum_le (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ≤ 1 + Real.log (max 1 M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hmPos : 1 ≤ m := by omega
      have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp)]
      have hstep : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmR : (0 : ℝ) < m := by exact_mod_cast hmPos
        have hm1R : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos hmR hm1R)
        rw [Real.log_div hmR.ne' hm1R.ne'] at h
        have hrhs : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((m + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hm1R.ne']; ring
        rw [hrhs] at h
        linarith
      have hmax1 : max (1 : ℝ) (m : ℝ) = (m : ℝ) := max_eq_right (by exact_mod_cast hmPos)
      have hmax2 : max (1 : ℝ) ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ m + 1))
      rw [hmax1] at ih
      rw [hmax2]
      linarith

/-- Uniform `ℓ¹` bound on the Fourier coefficients of `smoothDigit q b Δ`. -/
theorem sum_norm_smoothDigitCoeff_le {q : ℕ} (hq : 2 ≤ q) (b : Fin q) {Δ : ℝ}
    (hΔ : 0 < Δ) (hΔsmall : Δ < 1 / (4 * (q : ℝ))) (H : ℕ) :
    (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ‖smoothDigitCoeff q b Δ k‖) ≤
      3 + Real.log (1 / Δ) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hΔ8 : Δ < 1 / 8 := hΔsmall.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hinvΔ : 8 < 1 / Δ := by
    rw [lt_div_iff₀ hΔ]; linarith
  let M : ℕ := ⌊1 / Δ⌋₊
  have hMge8 : 8 ≤ M := Nat.le_floor (by exact_mod_cast hinvΔ.le)
  have hMle : (M : ℝ) ≤ 1 / Δ := Nat.floor_le (by positivity)
  have hMgt : 1 / Δ - 1 < (M : ℝ) := by
    have := Nat.lt_floor_add_one (1 / Δ); linarith
  have hMhalf : 1 / (2 * Δ) ≤ (M : ℝ) := by
    rw [show 1 / (2 * Δ) = (1 / Δ) / 2 by ring]; linarith
  have hpos_bound : (∑ n ∈ Finset.Icc 1 H, ‖smoothDigitCoeff q b Δ (n : ℤ)‖) ≤
      (1 + Real.log (1 / Δ)) / Real.pi + 1 / Real.pi ^ 2 := by
    have hsplit : ∑ n ∈ Finset.Icc 1 H, ‖smoothDigitCoeff q b Δ (n : ℤ)‖ ≤
        (∑ n ∈ Finset.Icc 1 M, 1 / (Real.pi * (n : ℝ))) +
        (∑ n ∈ Finset.Ioc M H, 1 / (2 * Real.pi ^ 2 * Δ * (n : ℝ) ^ 2)) := by
      have hsub : Finset.Icc 1 H ⊆ Finset.Icc 1 M ∪ Finset.Ioc M H := by
        intro n hn
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hn ⊢
        omega
      calc ∑ n ∈ Finset.Icc 1 H, ‖smoothDigitCoeff q b Δ (n : ℤ)‖
          ≤ ∑ n ∈ Finset.Icc 1 M ∪ Finset.Ioc M H, ‖smoothDigitCoeff q b Δ (n : ℤ)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
        _ ≤ (∑ n ∈ Finset.Icc 1 M, ‖smoothDigitCoeff q b Δ (n : ℤ)‖) +
            (∑ n ∈ Finset.Ioc M H, ‖smoothDigitCoeff q b Δ (n : ℤ)‖) := by
            rw [Finset.sum_union]
            apply Finset.disjoint_left.mpr
            intro n h1 h2
            simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        _ ≤ _ := by
            apply add_le_add
            · apply Finset.sum_le_sum; intro n hn
              have hnPos : 0 < n := (Finset.mem_Icc.mp hn).1
              have h := (norm_smoothDigitCoeff_le b hΔ (show (n : ℤ) ≠ 0 by omega)).1
              simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast hnPos)] using h
            · apply Finset.sum_le_sum; intro n hn
              have hnPos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
              have h := (norm_smoothDigitCoeff_le b hΔ (show (n : ℤ) ≠ 0 by omega)).2
              simpa using h
    have hlow : (∑ n ∈ Finset.Icc 1 M, 1 / (Real.pi * (n : ℝ))) ≤
        (1 + Real.log (1 / Δ)) / Real.pi := by
      have heq : ∑ n ∈ Finset.Icc 1 M, 1 / (Real.pi * (n : ℝ)) =
          (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) / Real.pi := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro n _; ring
      rw [heq]
      apply div_le_div_of_nonneg_right _ Real.pi_pos.le
      calc ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹
          ≤ 1 + Real.log (max (1 : ℝ) (M : ℝ)) := harmonic_sum_le M
        _ = 1 + Real.log (M : ℝ) := by rw [max_eq_right (by exact_mod_cast (show 1 ≤ M by omega))]
        _ ≤ 1 + Real.log (1 / Δ) := by
            linarith [Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hMle]
    have hhigh : (∑ n ∈ Finset.Ioc M H, 1 / (2 * Real.pi ^ 2 * Δ * (n : ℝ) ^ 2)) ≤
        1 / Real.pi ^ 2 := by
      by_cases hMH : M ≤ H
      · calc ∑ n ∈ Finset.Ioc M H, 1 / (2 * Real.pi ^ 2 * Δ * (n : ℝ) ^ 2)
            = (1 / (2 * Real.pi ^ 2 * Δ)) * ∑ n ∈ Finset.Ioc M H, ((n : ℝ) ^ 2)⁻¹ := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
          _ ≤ (1 / (2 * Real.pi ^ 2 * Δ)) * ((M : ℝ)⁻¹ - (H : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left
                (sum_Ioc_inv_sq_le_sub (by omega : M ≠ 0) hMH) (by positivity)
          _ ≤ (1 / (2 * Real.pi ^ 2 * Δ)) * (M : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg H)))
                (by positivity)
          _ ≤ (1 / (2 * Real.pi ^ 2 * Δ)) * (1 / (2 * Δ))⁻¹ := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact inv_anti₀ (by positivity) hMhalf
          _ = 1 / Real.pi ^ 2 := by field_simp [hΔ.ne', Real.pi_ne_zero]
      · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
    exact hsplit.trans (add_le_add hlow hhigh)
  have heven (n : ℕ) (hn : n ≠ 0) :
      ‖smoothDigitCoeff q b Δ (-(n : ℤ))‖ = ‖smoothDigitCoeff q b Δ (n : ℤ)‖ := by
    rw [smoothDigitCoeff_ne_zero_formula b hΔ (by omega : -(n : ℤ) ≠ 0),
      smoothDigitCoeff_ne_zero_formula b hΔ (by omega : (n : ℤ) ≠ 0)]
    simp only [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs, Int.cast_neg,
      Int.cast_natCast, mul_neg, neg_div, neg_mul, Real.sin_neg, neg_sq, abs_div, abs_mul, abs_neg]
  let P := (Finset.Icc 1 H).image (fun n : ℕ => (n : ℤ))
  let N := (Finset.Icc 1 H).image (fun n : ℕ => -(n : ℤ))
  have hcov : Finset.Icc (-(H : ℤ)) (H : ℤ) ⊆ {0} ∪ (P ∪ N) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [Finset.mem_union, Finset.mem_singleton, hk0, false_or]
      by_cases hpos : 0 < k
      · left; exact Finset.mem_image.mpr ⟨k.toNat,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · right; exact Finset.mem_image.mpr ⟨(-k).toNat,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsumP : ∑ k ∈ P, ‖smoothDigitCoeff q b Δ k‖ =
      ∑ n ∈ Finset.Icc 1 H, ‖smoothDigitCoeff q b Δ (n : ℤ)‖ := by
    rw [Finset.sum_image (fun a _ c _ h => by exact_mod_cast h)]
  have hsumN : ∑ k ∈ N, ‖smoothDigitCoeff q b Δ k‖ =
      ∑ n ∈ Finset.Icc 1 H, ‖smoothDigitCoeff q b Δ (n : ℤ)‖ := by
    rw [Finset.sum_image (fun a _ c _ h => by have := neg_injective h; exact_mod_cast this)]
    apply Finset.sum_congr rfl; intro n hn
    exact heven n (by have := (Finset.mem_Icc.mp hn).1; omega)
  have h0norm : ‖smoothDigitCoeff q b Δ 0‖ ≤ 1 := by
    rw [smoothDigitCoeff_zero hq b hΔ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hlogPos : 0 ≤ Real.log (1 / Δ) := Real.log_nonneg (by linarith)
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hdisjPN : Disjoint P N := by
    refine Finset.disjoint_left.mpr fun k hkP hkN => ?_
    have hpos : 0 < k := by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hkP
      have := (Finset.mem_Icc.mp hn).1; omega
    have hneg : k < 0 := by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hkN
      have := (Finset.mem_Icc.mp hn).1; omega
    omega
  have h0not : (0 : ℤ) ∉ P ∪ N := by
    simp only [Finset.mem_union, not_or]
    constructor
    · intro h; obtain ⟨n, hn, heq⟩ := Finset.mem_image.mp h
      have := (Finset.mem_Icc.mp hn).1; omega
    · intro h; obtain ⟨n, hn, heq⟩ := Finset.mem_image.mp h
      have := (Finset.mem_Icc.mp hn).1; omega
  calc ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ‖smoothDigitCoeff q b Δ k‖
      ≤ ∑ k ∈ {0} ∪ (P ∪ N), ‖smoothDigitCoeff q b Δ k‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => norm_nonneg _)
    _ = ‖smoothDigitCoeff q b Δ 0‖ +
        (∑ k ∈ P, ‖smoothDigitCoeff q b Δ k‖ + ∑ k ∈ N, ‖smoothDigitCoeff q b Δ k‖) := by
        rw [Finset.sum_union (Finset.disjoint_singleton_left.mpr h0not),
          Finset.sum_singleton, Finset.sum_union hdisjPN]
    _ ≤ 1 + 2 * ((1 + Real.log (1 / Δ)) / Real.pi + 1 / Real.pi ^ 2) := by
        rw [hsumP, hsumN]; linarith
    _ ≤ 3 + Real.log (1 / Δ) := by
        have h1 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith)
        have h2 : 2 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
        have h3 : 2 * ((1 + Real.log (1 / Δ)) / Real.pi + 1 / Real.pi ^ 2) =
            (2 / Real.pi) * (1 + Real.log (1 / Δ)) + 2 / Real.pi ^ 2 := by ring
        rw [h3]
        nlinarith

/-- Uniform approximation of `smoothDigit q b Δ` by its Fourier polynomial on `[-H, H]`. -/
theorem norm_smoothDigit_sub_poly_le {q : ℕ} (hq : 2 ≤ q) (b : Fin q) {Δ : ℝ}
    (hΔ : 0 < Δ) (hΔsmall : Δ < 1 / (4 * (q : ℝ))) (H : ℕ) (hH : 1 ≤ H)
    (x : UnitAddCircle) :
    ‖(smoothDigit q b Δ x : ℂ) - smoothDigitPoly q b Δ H x‖ ≤ 2 / (Δ * (H : ℝ)) := by
  obtain ⟨hrM, hrMP, hrPhalf⟩ := smoothDigit_radii_bounds hq hΔ hΔsmall
  have hrP : 0 < smoothDigitRPlus q Δ := hrM.trans hrMP
  have hrMhalf : smoothDigitRMinus q Δ ≤ 1 / 2 := hrMP.le.trans hrPhalf
  set c : ℝ := digitArcCenter q b
  have hshift (k : ℤ) : e (-(k : ℝ) * c) * fourier k x = fourier k (x - (c : UnitAddCircle)) := by
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      change e (-(k : ℝ) * c) * fourier k (r : UnitAddCircle) =
        fourier k (((r - c : ℝ)) : UnitAddCircle)
      rw [fourier_real_argument, fourier_real_argument, ← e_add]
      congr 1; ring
  have hpoly : smoothDigitPoly q b Δ H x =
      (((smoothDigitRPlus q Δ : ℂ) * tentPolynomial (smoothDigitRPlus q Δ) H
          (x - (c : UnitAddCircle)) -
        (smoothDigitRMinus q Δ : ℂ) * tentPolynomial (smoothDigitRMinus q Δ) H
          (x - (c : UnitAddCircle))) / ((2 * Δ : ℝ) : ℂ)) := by
    unfold smoothDigitPoly smoothDigitCoeff tentPolynomial; dsimp only
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hshift k]
    push_cast
    ring
  have hdiff : (smoothDigit q b Δ x : ℂ) - smoothDigitPoly q b Δ H x =
      ((smoothDigitRPlus q Δ : ℂ) *
          ((circleTent (smoothDigitRPlus q Δ) (x - (c : UnitAddCircle)) : ℂ) -
            tentPolynomial (smoothDigitRPlus q Δ) H (x - (c : UnitAddCircle))) -
       (smoothDigitRMinus q Δ : ℂ) *
          ((circleTent (smoothDigitRMinus q Δ) (x - (c : UnitAddCircle)) : ℂ) -
            tentPolynomial (smoothDigitRMinus q Δ) H (x - (c : UnitAddCircle)))) /
        ((2 * Δ : ℝ) : ℂ) := by
    rw [hpoly]
    unfold smoothDigit
    push_cast
    ring
  rw [hdiff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Δ)]
  have hbP := norm_circleTent_sub_polynomial hrP hrPhalf H hH (x - (c : UnitAddCircle))
  have hbM := norm_circleTent_sub_polynomial hrM hrMhalf H hH (x - (c : UnitAddCircle))
  have hnum : ‖(smoothDigitRPlus q Δ : ℂ) *
          ((circleTent (smoothDigitRPlus q Δ) (x - (c : UnitAddCircle)) : ℂ) -
            tentPolynomial (smoothDigitRPlus q Δ) H (x - (c : UnitAddCircle))) -
       (smoothDigitRMinus q Δ : ℂ) *
          ((circleTent (smoothDigitRMinus q Δ) (x - (c : UnitAddCircle)) : ℂ) -
            tentPolynomial (smoothDigitRMinus q Δ) H (x - (c : UnitAddCircle)))‖ ≤
      4 / (H : ℝ) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hrP, abs_of_pos hrM]
    calc _ ≤ smoothDigitRPlus q Δ * (2 / (smoothDigitRPlus q Δ * (H : ℝ))) +
             smoothDigitRMinus q Δ * (2 / (smoothDigitRMinus q Δ * (H : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hbP hrP.le)
            (mul_le_mul_of_nonneg_left hbM hrM.le)
      _ = 4 / (H : ℝ) := by
          have hHpos : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
          field_simp [hrP.ne', hrM.ne', hHpos]; ring
  calc _ ≤ (4 / (H : ℝ)) / (2 * Δ) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 2 / (Δ * (H : ℝ)) := by ring

end

end GelfondSarnak.LocalLimit
