import GelfondSarnak.Power.HigherDerivative

/-! # Exact signed derivative profiles of a nonintegral power phase -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open Set

/-- Paper: b:power-phase-single. The complete actual jet of the original shifted power phase. -/
def powerJet (c amplitude shift : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  amplitude * fallingCoefficient c k * (x + shift) ^ (c - k)

/-- Paper: b:power-phase-single. The zeroth jet entry is the original phase, including its fixed
shift. -/
theorem powerJet_zero (c amplitude shift x : ℝ) :
    powerJet c amplitude shift 0 x = amplitude * (x + shift) ^ c := by
  simp [powerJet, fallingCoefficient]

/-- Paper: b:sp-analytic. The exact falling coefficients satisfy the derivative recursion. -/
theorem fallingCoefficient_succ (c : ℝ) (k : ℕ) :
    fallingCoefficient c (k + 1) = fallingCoefficient c k * (c - k) := by
  exact descPochhammer_succ_eval k c

/-- Paper: b:power-phase-single. Every finite power jet is a verified derivative chain on its
original positive domain. -/
theorem powerJet_chain (c amplitude shift : ℝ) (r : ℕ) {a b : ℝ}
    (hpositive : 0 < a + shift) : DerivativeChainOn (powerJet c amplitude shift) r a b := by
  have hderiv (k : ℕ) (x : ℝ) (hx : 0 < x + shift) :
      HasDerivAt (powerJet c amplitude shift k) (powerJet c amplitude shift (k + 1) x) x := by
    have hd := ((Real.hasDerivAt_rpow_const (p := c - k) (Or.inl hx.ne')).comp_add_const x shift).const_mul
      (amplitude * fallingCoefficient c k)
    have he : c - (k : ℝ) - 1 = c - (k + 1 : ℕ) := by push_cast; ring
    change HasDerivAt (fun y : ℝ => amplitude * fallingCoefficient c k * (y + shift) ^ (c - k))
      (amplitude * fallingCoefficient c (k + 1) * (x + shift) ^ (c - (k + 1 : ℕ))) x
    simpa only [fallingCoefficient_succ, he, mul_assoc] using hd
  constructor
  · intro k hk x hx
    exact (hderiv k x (by linarith [hx.1])).continuousAt.continuousWithinAt
  · intro k hk x hx
    exact hderiv k x (by linarith [hx.1])

/-- Paper: b:sp-analytic. A real power on the fixed multiplicative box is bounded below by the
smaller endpoint power. -/
theorem rpow_in_box_lower {Y x : ℝ} (hY : 0 < Y) (hxlow : Y / 2 ≤ x) (hxhigh : x ≤ 4 * Y)
    (a : ℝ) :
    min ((1 / 2 : ℝ) ^ a) ((4 : ℝ) ^ a) * Y ^ a ≤ x ^ a := by
  by_cases ha : 0 ≤ a
  · have h := Real.rpow_le_rpow (by positivity : 0 ≤ Y / 2) hxlow ha
    have heq : Y / 2 = (1 / 2 : ℝ) * Y := by ring
    rw [heq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hY.le] at h
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hY.le a)).trans h
  · have h := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < x) hxhigh (le_of_not_ge ha)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hY.le] at h
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hY.le a)).trans h

/-- Paper: b:power-phase-single. The fixed positive lower derivative constant. -/
def powerDerivativeLower (c : ℝ) (k : ℕ) : ℝ :=
  |fallingCoefficient c k| * min ((1 / 2 : ℝ) ^ (c - k)) ((4 : ℝ) ^ (c - k))

/-- Paper: b:power-phase-single. The fixed upper derivative constant. -/
def powerDerivativeUpper (c : ℝ) (k : ℕ) : ℝ :=
  |fallingCoefficient c k| * max ((1 / 2 : ℝ) ^ (c - k)) ((4 : ℝ) ^ (c - k))

/-- Paper: b:power-phase-single. The lower derivative constant is positive for every nonintegral
exponent. -/
theorem powerDerivativeLower_pos {c : ℝ} (hc : c ∉ Set.range (Int.cast : ℤ → ℝ)) (k : ℕ) :
    0 < powerDerivativeLower c k := by
  unfold powerDerivativeLower
  exact mul_pos (abs_pos.mpr (fallingCoefficient_ne_zero hc k))
    (lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _))

/-- Paper: b:power-phase-single. The upper derivative constant is nonnegative. -/
theorem powerDerivativeUpper_nonneg (c : ℝ) (k : ℕ) : 0 ≤ powerDerivativeUpper c k := by
  unfold powerDerivativeUpper
  exact mul_nonneg (abs_nonneg _) (le_max_of_le_left (Real.rpow_nonneg (by norm_num) _))

/-- Paper: b:power-phase-single. The actual derivative has the prescribed two-sided magnitude
throughout the entire box. -/
theorem powerJet_abs_bounds {c amplitude shift Y x : ℝ} (k : ℕ) (hY : 0 < Y)
    (hxlow : Y / 2 ≤ x + shift) (hxhigh : x + shift ≤ 4 * Y) :
    |amplitude| * powerDerivativeLower c k * Y ^ (c - k) ≤ |powerJet c amplitude shift k x| ∧
      |powerJet c amplitude shift k x| ≤ |amplitude| * powerDerivativeUpper c k * Y ^ (c - k) := by
  have hxpos : 0 < x + shift := by linarith
  rw [powerJet, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hxpos.le _)]
  constructor
  · have h := mul_le_mul_of_nonneg_left (rpow_in_box_lower hY hxlow hxhigh (c - k))
      (mul_nonneg (abs_nonneg amplitude) (abs_nonneg (fallingCoefficient c k)))
    simpa only [powerDerivativeLower, mul_assoc] using h
  · have h := mul_le_mul_of_nonneg_left (rpow_in_box_bound hY hxlow hxhigh (c - k))
      (mul_nonneg (abs_nonneg amplitude) (abs_nonneg (fallingCoefficient c k)))
    simpa only [powerDerivativeUpper, mul_assoc] using h

/-- Paper: b:power-phase-single. Signed bounds remain global on the original real domain. -/
theorem powerJet_signedBounds {c amplitude shift Y : ℝ} (k : ℕ) (hY : 0 < Y)
    (s : Set ℝ) (hbox : ∀ x ∈ s, Y / 2 ≤ x + shift ∧ x + shift ≤ 4 * Y) :
    SignedBoundsOn (powerJet c amplitude shift k) s
      (|amplitude| * powerDerivativeLower c k * Y ^ (c - k))
      (|amplitude| * powerDerivativeUpper c k * Y ^ (c - k)) := by
  by_cases hcoef : 0 ≤ amplitude * fallingCoefficient c k
  · left
    intro x hx
    have hb := powerJet_abs_bounds (c := c) (amplitude := amplitude) k hY (hbox x hx).1 (hbox x hx).2
    have hnonneg : 0 ≤ powerJet c amplitude shift k x :=
      mul_nonneg hcoef (Real.rpow_nonneg (by linarith [(hbox x hx).1]) _)
    simpa only [abs_of_nonneg hnonneg] using hb
  · right
    intro x hx
    have hb := powerJet_abs_bounds (c := c) (amplitude := amplitude) k hY (hbox x hx).1 (hbox x hx).2
    have hnonpos : powerJet c amplitude shift k x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hcoef) (Real.rpow_nonneg (by linarith [(hbox x hx).1]) _)
    rw [abs_of_nonpos hnonpos] at hb
    constructor <;> linarith [hb.1, hb.2]

/-- Paper: b:power-phase-single. Every actual power derivative is monotone in one direction on its
entire positive domain. -/
theorem powerJet_monotone_or_antitone (c amplitude shift : ℝ) (k : ℕ) (s : Set ℝ)
    (hpos : ∀ x ∈ s, 0 < x + shift) :
    MonotoneOn (powerJet c amplitude shift k) s ∨ AntitoneOn (powerJet c amplitude shift k) s := by
  by_cases hexp : 0 ≤ c - k <;> by_cases hcoef : 0 ≤ amplitude * fallingCoefficient c k
  · left
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos x hx).le (by linarith) hexp) hcoef
  · right
    intro x hx y hy hxy
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow (hpos x hx).le (by linarith) hexp) (le_of_not_ge hcoef)
  · right
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hpos x hx) (by linarith) (le_of_not_ge hexp)) hcoef
  · left
    intro x hx y hy hxy
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos (hpos x hx) (by linarith) (le_of_not_ge hexp)) (le_of_not_ge hcoef)

end GelfondSarnak.PowerTransfer
