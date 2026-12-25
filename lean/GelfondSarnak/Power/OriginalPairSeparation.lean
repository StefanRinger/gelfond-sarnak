import GelfondSarnak.Power.FixedPositivePowerBounds
import GelfondSarnak.Power.LevelCounting

/-! # Actual two-multiplier power level counts on the original rectangle

The frequency vector is an original integer pair. A nonzero coordinate
is varied on its actual integer set, and the other original coordinate
is counted at its full mass. The event is closeness to the single real
level zero, not a modular-circle event. Every analytic constant depends
only on the fixed positive exponent.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical Set
open scoped BigOperators

namespace GelfondSarnak.PowerTransfer

/-- Paper: b:sp-sep. The fixed derivative lower constant on
the actual normalized quarter-to-four multiplier box. -/
def originalPairDerivativeConstant (exponent : ℝ) : ℝ :=
  exponent * quarterPowerLower (exponent - 1)

/-- Paper: b:sp-sep. The derivative constant is positive
before the original integer frequency and growing scale are supplied. -/
theorem originalPairDerivativeConstant_pos {exponent : ℝ} (he : 0 < exponent) :
    0 < originalPairDerivativeConstant exponent :=
  mul_pos he (quarterPowerLower_pos (exponent - 1))

/-- Paper: b:sp-sep. The actual normalized power has its
true derivative in the original multiplier variable. -/
theorem originalNormalizedPower_hasDerivAt (exponent : ℝ) {M x : ℝ}
    (hM : 0 < M) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y / M) ^ exponent)
      (exponent * (x / M) ^ (exponent - 1) / M) x := by
  have hd := (Real.hasDerivAt_rpow_const (p := exponent)
    (Or.inl (div_pos hx hM).ne')).comp x ((hasDerivAt_id x).div_const M)
  have hd' : HasDerivAt (fun y : ℝ => (y / M) ^ exponent)
      (exponent * (x / M) ^ (exponent - 1) * (1 / M)) x := hd
  convert hd' using 1
  ring

/-- Paper: b:sp-sep. The actual positive derivative has
the fixed lower bound throughout the closed original multiplier box. -/
theorem originalNormalizedPower_deriv_lower {exponent M x : ℝ}
    (he : 0 < exponent) (hM : 0 < M) (hx : x ∈ Icc (M / 4) (4 * M)) :
    originalPairDerivativeConstant exponent / M ≤
      deriv (fun y : ℝ => (y / M) ^ exponent) x := by
  have hxpos : 0 < x := (div_pos hM (by norm_num)).trans_le hx.1
  have hbox : (1 / 4 : ℝ) ≤ x / M ∧ x / M ≤ 4 := by
    constructor
    · apply (le_div_iff₀ hM).mpr
      nlinarith [hx.1]
    · exact (div_le_iff₀ hM).mpr hx.2
  rw [(originalNormalizedPower_hasDerivAt exponent hM hxpos).deriv]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_quarter_box hbox.1 hbox.2 (exponent - 1)).1 he.le)
    hM.le

/-- Paper: b:sp-sep. Adding the actual fixed contribution
of the other multiplier preserves the true one-coordinate derivative. -/
theorem originalPowerLevel_hasDerivAt (exponent : ℝ) {M x : ℝ}
    (hM : 0 < M) (hx : 0 < x) (frequency : ℤ) (offset : ℝ) :
    HasDerivAt (fun y : ℝ => (frequency : ℝ) * (y / M) ^ exponent + offset)
      ((frequency : ℝ) * exponent * (x / M) ^ (exponent - 1) / M) x := by
  have hd := ((originalNormalizedPower_hasDerivAt exponent hM hx).const_mul
    (frequency : ℝ)).add_const offset
  convert hd using 1 <;> ring

/-- Paper: b:sp-sep. The absolute derivative of the actual
one-coordinate phase is bounded below by the original integer magnitude
times the fixed constant divided by the unchanged scale. -/
theorem originalPowerLevel_abs_deriv_lower {exponent M x : ℝ}
    (he : 0 < exponent) (hM : 0 < M) (hx : x ∈ Icc (M / 4) (4 * M))
    (frequency : ℤ) (offset : ℝ) :
    |(frequency : ℝ)| * originalPairDerivativeConstant exponent / M ≤
      |deriv (fun y : ℝ => (frequency : ℝ) * (y / M) ^ exponent + offset) x| := by
  have hxpos : 0 < x := (div_pos hM (by norm_num)).trans_le hx.1
  have hbox : (1 / 4 : ℝ) ≤ x / M ∧ x / M ≤ 4 := by
    constructor
    · apply (le_div_iff₀ hM).mpr
      nlinarith [hx.1]
    · exact (div_le_iff₀ hM).mpr hx.2
  rw [(originalPowerLevel_hasDerivAt exponent hM hxpos frequency offset).deriv]
  simp only [abs_div, abs_mul, abs_of_pos he, abs_of_pos hM,
    abs_of_nonneg (Real.rpow_nonneg (div_nonneg hxpos.le hM.le) (exponent - 1))]
  have hlower := mul_le_mul_of_nonneg_left
    (rpow_quarter_box hbox.1 hbox.2 (exponent - 1)).1
    (mul_nonneg (abs_nonneg (frequency : ℝ)) he.le)
  simpa only [originalPairDerivativeConstant, mul_assoc] using
    div_le_div_of_nonneg_right hlower hM.le

/-- Paper: b:sp-sep. Distinct original integers have
separated actual one-coordinate phase values for either frequency sign.
The unchanged contribution of the other coordinate cancels exactly. -/
theorem originalPowerLevel_values_separated {exponent M : ℝ}
    (he : 0 < exponent) (hM : 0 < M) (frequency : ℤ) (offset : ℝ)
    {first second : ℤ}
    (hfirst : (first : ℝ) ∈ Icc (M / 4) (4 * M))
    (hsecond : (second : ℝ) ∈ Icc (M / 4) (4 * M))
    (hne : first ≠ second) :
    |(frequency : ℝ)| * originalPairDerivativeConstant exponent / M ≤
      |((frequency : ℝ) * ((first : ℝ) / M) ^ exponent + offset) -
        ((frequency : ℝ) * ((second : ℝ) / M) ^ exponent + offset)| := by
  have hconstant := originalPairDerivativeConstant_pos he
  have hsep := integer_values_separated_of_deriv
    (f := fun y : ℝ => (y / M) ^ exponent)
    (gap := originalPairDerivativeConstant exponent / M)
    (div_nonneg hconstant.le hM.le)
    (by
      intro x hx
      exact (originalNormalizedPower_hasDerivAt exponent hM
        ((div_pos hM (by norm_num)).trans_le hx.1)).continuousAt.continuousWithinAt)
    (by
      intro x hx
      exact (originalNormalizedPower_hasDerivAt exponent hM
        ((div_pos hM (by norm_num)).trans hx.1)).differentiableAt.differentiableWithinAt)
    (fun x hx => originalNormalizedPower_deriv_lower he hM ⟨hx.1.le, hx.2.le⟩)
    hfirst hsecond hne
  calc
    _ = |(frequency : ℝ)| * (originalPairDerivativeConstant exponent / M) := by ring
    _ ≤ |(frequency : ℝ)| *
        |((first : ℝ) / M) ^ exponent - ((second : ℝ) / M) ^ exponent| :=
      mul_le_mul_of_nonneg_left hsep (abs_nonneg _)
    _ = _ := by
      rw [← abs_mul]
      congr 1
      ring

/-- Paper: b:sp-sep. The true one-coordinate zero-level
population has a fixed bound uniform in every nonzero integer frequency,
every constant contribution of the other coordinate and every original set. -/
theorem card_originalPowerLevel_le (exponent : ℝ) (he : 0 < exponent)
    {M : ℝ} (hM : 0 < M) (frequency : ℤ) (hfrequency : frequency ≠ 0)
    (offset : ℝ) (sample : Finset ℤ) {eta : ℝ} (heta : 0 ≤ eta)
    (hbox : ∀ n ∈ sample, (n : ℝ) ∈ Icc (M / 4) (4 * M)) :
    ((sample.filter (fun n : ℤ =>
      |(frequency : ℝ) * ((n : ℝ) / M) ^ exponent + offset| ≤ eta)).card : ℝ) ≤
        2 * eta * M / originalPairDerivativeConstant exponent + 1 := by
  have hconstant := originalPairDerivativeConstant_pos he
  have hfrequencyAbs : (1 : ℝ) ≤ |(frequency : ℝ)| := by
    exact_mod_cast Int.one_le_abs hfrequency
  have hsep (first : ℤ) (hfirst : first ∈ sample)
      (second : ℤ) (hsecond : second ∈ sample) (hne : first ≠ second) :
      originalPairDerivativeConstant exponent / M ≤
        |((frequency : ℝ) * ((first : ℝ) / M) ^ exponent + offset) -
          ((frequency : ℝ) * ((second : ℝ) / M) ^ exponent + offset)| := by
    have h := originalPowerLevel_values_separated he hM frequency offset
      (hbox first hfirst) (hbox second hsecond) hne
    apply le_trans _ h
    have hmul := mul_le_mul_of_nonneg_right hfrequencyAbs hconstant.le
    simpa only [one_mul] using div_le_div_of_nonneg_right hmul hM.le
  have hcount := card_near_level_le sample
    (fun n : ℤ => (frequency : ℝ) * ((n : ℝ) / M) ^ exponent + offset)
    (div_pos hconstant hM) heta hsep (0 : ℤ)
  simp only [Int.cast_zero, sub_zero] at hcount
  convert hcount using 1 <;> field_simp [hconstant.ne', hM.ne'] <;> ring

/-- Paper: b:sp-sep. The actual two-coordinate original
power phase retains both signed integer frequencies and both multipliers. -/
def originalPowerPairPhase (exponent M : ℝ) (firstFrequency secondFrequency : ℤ)
    (first second : ℤ) : ℝ :=
  (firstFrequency : ℝ) * ((first : ℝ) / M) ^ exponent +
    (secondFrequency : ℝ) * ((second : ℝ) / M) ^ exponent

private theorem card_original_product_filter_eq_sum_second
    (first second : Finset ℤ) (event : ℤ × ℤ → Prop) :
    (((first ×ˢ second).filter event).card : ℝ) =
      ∑ y ∈ second, ((first.filter (fun x => event (x, y))).card : ℝ) := by
  calc
    _ = ∑ pair ∈ first ×ˢ second, if event pair then (1 : ℝ) else 0 := by
      simp only [Finset.sum_boole]
    _ = ∑ x ∈ first, ∑ y ∈ second, if event (x, y) then (1 : ℝ) else 0 :=
      Finset.sum_product _ _ _
    _ = ∑ y ∈ second, ∑ x ∈ first, if event (x, y) then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ = _ := by simp only [Finset.sum_boole]

private theorem card_original_product_filter_eq_sum_first
    (first second : Finset ℤ) (event : ℤ × ℤ → Prop) :
    (((first ×ˢ second).filter event).card : ℝ) =
      ∑ x ∈ first, ((second.filter (fun y => event (x, y))).card : ℝ) := by
  calc
    _ = ∑ pair ∈ first ×ˢ second, if event pair then (1 : ℝ) else 0 := by
      simp only [Finset.sum_boole]
    _ = ∑ x ∈ first, ∑ y ∈ second, if event (x, y) then (1 : ℝ) else 0 :=
      Finset.sum_product _ _ _
    _ = _ := by simp only [Finset.sum_boole]

/-- Paper: b:sp-sep. A nonzero first frequency bounds the
actual failed original rectangle by the full mass of its second coordinate. -/
theorem card_originalPowerPair_le_of_first (exponent : ℝ) (he : 0 < exponent)
    {M : ℝ} (hM : 0 < M) (firstFrequency secondFrequency : ℤ)
    (hfirstFrequency : firstFrequency ≠ 0) (first second : Finset ℤ)
    {eta : ℝ} (heta : 0 ≤ eta)
    (hfirst : ∀ n ∈ first, (n : ℝ) ∈ Icc (M / 4) (4 * M)) :
    (((first ×ˢ second).filter (fun pair =>
      |originalPowerPairPhase exponent M firstFrequency secondFrequency pair.1 pair.2| ≤ eta)).card : ℝ) ≤
        (second.card : ℝ) * (2 * eta * M / originalPairDerivativeConstant exponent + 1) := by
  rw [card_original_product_filter_eq_sum_second]
  calc
    _ ≤ ∑ _y ∈ second, (2 * eta * M / originalPairDerivativeConstant exponent + 1) := by
      apply Finset.sum_le_sum
      intro y _hy
      exact card_originalPowerLevel_le exponent he hM firstFrequency hfirstFrequency
        ((secondFrequency : ℝ) * ((y : ℝ) / M) ^ exponent) first heta hfirst
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- Paper: b:sp-sep. A nonzero second frequency bounds the
same original failed rectangle by the full mass of its first coordinate. -/
theorem card_originalPowerPair_le_of_second (exponent : ℝ) (he : 0 < exponent)
    {M : ℝ} (hM : 0 < M) (firstFrequency secondFrequency : ℤ)
    (hsecondFrequency : secondFrequency ≠ 0) (first second : Finset ℤ)
    {eta : ℝ} (heta : 0 ≤ eta)
    (hsecond : ∀ n ∈ second, (n : ℝ) ∈ Icc (M / 4) (4 * M)) :
    (((first ×ˢ second).filter (fun pair =>
      |originalPowerPairPhase exponent M firstFrequency secondFrequency pair.1 pair.2| ≤ eta)).card : ℝ) ≤
        (first.card : ℝ) * (2 * eta * M / originalPairDerivativeConstant exponent + 1) := by
  rw [card_original_product_filter_eq_sum_first]
  calc
    _ ≤ ∑ _x ∈ first, (2 * eta * M / originalPairDerivativeConstant exponent + 1) := by
      apply Finset.sum_le_sum
      intro x _hx
      simpa only [originalPowerPairPhase, add_comm] using
        card_originalPowerLevel_le exponent he hM secondFrequency hsecondFrequency
          ((firstFrequency : ℝ) * ((x : ℝ) / M) ^ exponent) second heta hsecond
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- Paper: b:sp-sep. When both actual frequencies are
nonzero, either original coordinate may be varied, giving the smaller
remaining original cardinality. -/
theorem card_originalPowerPair_le_min (exponent : ℝ) (he : 0 < exponent)
    {M : ℝ} (hM : 0 < M) (firstFrequency secondFrequency : ℤ)
    (hfirstFrequency : firstFrequency ≠ 0) (hsecondFrequency : secondFrequency ≠ 0)
    (first second : Finset ℤ) {eta : ℝ} (heta : 0 ≤ eta)
    (hfirst : ∀ n ∈ first, (n : ℝ) ∈ Icc (M / 4) (4 * M))
    (hsecond : ∀ n ∈ second, (n : ℝ) ∈ Icc (M / 4) (4 * M)) :
    (((first ×ˢ second).filter (fun pair =>
      |originalPowerPairPhase exponent M firstFrequency secondFrequency pair.1 pair.2| ≤ eta)).card : ℝ) ≤
        min (first.card : ℝ) (second.card : ℝ) *
          (2 * eta * M / originalPairDerivativeConstant exponent + 1) := by
  rcases le_total (first.card : ℝ) (second.card : ℝ) with hle | hle
  · rw [min_eq_left hle]
    exact card_originalPowerPair_le_of_second exponent he hM firstFrequency secondFrequency
      hsecondFrequency first second heta hsecond
  · rw [min_eq_right hle]
    exact card_originalPowerPair_le_of_first exponent he hM firstFrequency secondFrequency
      hfirstFrequency first second heta hfirst

/-- Paper: b:sp-sep. Every genuine nonzero original
frequency pair has a bound using only the larger original outer mass.
No restriction or renormalization of either multiplier set is made. -/
theorem card_originalPowerPair_le_max (exponent : ℝ) (he : 0 < exponent)
    {M : ℝ} (hM : 0 < M) (firstFrequency secondFrequency : ℤ)
    (hfrequency : (firstFrequency, secondFrequency) ≠ (0, 0))
    (first second : Finset ℤ) {eta : ℝ} (heta : 0 ≤ eta)
    (hfirst : ∀ n ∈ first, (n : ℝ) ∈ Icc (M / 4) (4 * M))
    (hsecond : ∀ n ∈ second, (n : ℝ) ∈ Icc (M / 4) (4 * M)) :
    (((first ×ˢ second).filter (fun pair =>
      |originalPowerPairPhase exponent M firstFrequency secondFrequency pair.1 pair.2| ≤ eta)).card : ℝ) ≤
        max (first.card : ℝ) (second.card : ℝ) *
          (2 * eta * M / originalPairDerivativeConstant exponent + 1) := by
  have hbudget : 0 ≤ 2 * eta * M / originalPairDerivativeConstant exponent + 1 := by
    have hconstant := originalPairDerivativeConstant_pos he
    positivity
  by_cases hfirstFrequency : firstFrequency ≠ 0
  · exact (card_originalPowerPair_le_of_first exponent he hM firstFrequency secondFrequency
      hfirstFrequency first second heta hfirst).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hbudget)
  · have hfirstZero : firstFrequency = 0 := not_ne_iff.mp hfirstFrequency
    have hsecondFrequency : secondFrequency ≠ 0 := by
      intro hsecondZero
      exact hfrequency (by simp only [hfirstZero, hsecondZero])
    exact (card_originalPowerPair_le_of_second exponent he hM firstFrequency secondFrequency
      hsecondFrequency first second heta hsecond).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hbudget)

/-- Paper: b:sp-sep. A common original cardinality cap
can be inserted after the actual failed rectangle has been counted. -/
theorem card_originalPowerPair_le_outer_cap (exponent : ℝ) (he : 0 < exponent)
    {M : ℝ} (hM : 0 < M) (firstFrequency secondFrequency : ℤ)
    (hfrequency : (firstFrequency, secondFrequency) ≠ (0, 0))
    (first second : Finset ℤ) {eta outer : ℝ} (heta : 0 ≤ eta)
    (hfirst : ∀ n ∈ first, (n : ℝ) ∈ Icc (M / 4) (4 * M))
    (hsecond : ∀ n ∈ second, (n : ℝ) ∈ Icc (M / 4) (4 * M))
    (hfirstCard : (first.card : ℝ) ≤ outer) (hsecondCard : (second.card : ℝ) ≤ outer) :
    (((first ×ˢ second).filter (fun pair =>
      |originalPowerPairPhase exponent M firstFrequency secondFrequency pair.1 pair.2| ≤ eta)).card : ℝ) ≤
        outer * (2 * eta * M / originalPairDerivativeConstant exponent + 1) := by
  have hbudget : 0 ≤ 2 * eta * M / originalPairDerivativeConstant exponent + 1 := by
    have hconstant := originalPairDerivativeConstant_pos he
    positivity
  exact (card_originalPowerPair_le_max exponent he hM firstFrequency secondFrequency
    hfrequency first second heta hfirst hsecond).trans
    (mul_le_mul_of_nonneg_right (max_le hfirstCard hsecondCard) hbudget)

end GelfondSarnak.PowerTransfer
