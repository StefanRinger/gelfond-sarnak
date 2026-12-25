module

public import GelfondSarnak.Foundation.Digits
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Order.Floor.Ring
public import GelfondSarnak.Foundation.Tactics

@[expose] public section

/-!
# Circle characters and digit windows

The circle is `AddCircle (1 : ℝ)`. The real-valued `circleNorm` is the
distance to the nearest integer, and `e` is the standard complex character.
All floors in digit windows are integer floors before conversion to naturals.
-/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace GelfondSarnak

/-- Paper: Section 3, notation preceding `def:digit-weights`.
Distance to the nearest integer. -/
def circleNorm (x : ℝ) : ℝ := ‖(x : AddCircle (1 : ℝ))‖

/-- Paper: Section 3, notation preceding `def:digit-weights`.
The standard additive character `exp (2 π i x)`. -/
def e (x : ℝ) : ℂ := Real.fourierChar x

theorem e_eq_exp (x : ℝ) :
    e x = Complex.exp (↑(2 * Real.pi * x) * Complex.I) := rfl

theorem circleNorm_nonneg (x : ℝ) : 0 ≤ circleNorm x := norm_nonneg _

theorem circleNorm_le_half (x : ℝ) : circleNorm x ≤ 1 / 2 := by
  simpa only [circleNorm, abs_one] using
    (AddCircle.norm_le_half_period (1 : ℝ) (x := (x : AddCircle (1 : ℝ))) one_ne_zero)

@[simp] theorem circleNorm_zero : circleNorm 0 = 0 := by
  simp [circleNorm]

@[simp] theorem circleNorm_neg (x : ℝ) : circleNorm (-x) = circleNorm x := by
  simp [circleNorm, AddCircle.coe_neg]

theorem circleNorm_add_le (x y : ℝ) : circleNorm (x + y) ≤ circleNorm x + circleNorm y := by
  exact norm_add_le (x : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ))

theorem circleNorm_sub_le (x y : ℝ) : circleNorm (x - y) ≤ circleNorm x + circleNorm y := by
  simpa only [sub_eq_add_neg, circleNorm_neg] using circleNorm_add_le x (-y)

theorem circleNorm_eq_zero_iff (x : ℝ) :
    circleNorm x = 0 ↔ ∃ z : ℤ, x = (z : ℝ) := by
  rw [circleNorm, norm_eq_zero, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

theorem circleNorm_eq_abs_sub_round (x : ℝ) : circleNorm x = |x - round x| :=
  UnitAddCircle.norm_eq

@[simp] theorem circleNorm_intCast (z : ℤ) : circleNorm (z : ℝ) = 0 :=
  (circleNorm_eq_zero_iff _).2 ⟨z, rfl⟩

theorem circleNorm_nat_mul_le (n : ℕ) (x : ℝ) :
    circleNorm ((n : ℝ) * x) ≤ (n : ℝ) * circleNorm x := by
  simpa only [circleNorm, ← nsmul_eq_mul, AddCircle.coe_nsmul] using
    (norm_nsmul_le (n := n) (a := (x : AddCircle (1 : ℝ))))

theorem circleNorm_add_int (x : ℝ) (z : ℤ) : circleNorm (x + z) = circleNorm x := by
  have hz : ((z : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).2
    exact ⟨z, by simp⟩
  simp only [circleNorm, AddCircle.coe_add, hz, add_zero]

theorem circleNorm_sub_int (x : ℝ) (z : ℤ) : circleNorm (x - z) = circleNorm x := by
  simpa only [Int.cast_neg, sub_eq_add_neg] using circleNorm_add_int x (-z)

@[simp] theorem e_zero : e 0 = 1 := by
  simp [e]

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  simp only [e, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, Circle.coe_pow]

theorem e_sub (x y : ℝ) : e (x - y) = e x / e y := by
  simp only [e, AddChar.map_sub_eq_div, Circle.coe_div]

theorem e_neg (x : ℝ) : e (-x) = conj (e x) := by
  simpa only [e] using (Circle.starRingEnd_addChar (e := Real.fourierChar) x).symm

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Circle.norm_coe _

theorem e_ne_zero (x : ℝ) : e x ≠ 0 := Circle.coe_ne_zero _

theorem e_eq_toCircle (x : ℝ) :
    e x = (AddCircle.toCircle (x : AddCircle (1 : ℝ)) : ℂ) := by
  simp only [e, Real.fourierChar_apply', AddCircle.toCircle_apply_mk, div_one]

theorem e_eq_one_iff_circleNorm_eq_zero (x : ℝ) : e x = 1 ↔ circleNorm x = 0 := by
  rw [e_eq_toCircle, Circle.coe_eq_one, ← AddCircle.toCircle_zero (T := (1 : ℝ))]
  rw [(AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero).eq_iff]
  exact norm_eq_zero.symm

theorem e_eq_one_iff (x : ℝ) : e x = 1 ↔ ∃ z : ℤ, x = (z : ℝ) := by
  rw [e_eq_one_iff_circleNorm_eq_zero, circleNorm_eq_zero_iff]

@[simp] theorem e_intCast (z : ℤ) : e (z : ℝ) = 1 :=
  (e_eq_one_iff _).2 ⟨z, rfl⟩

theorem e_add_int (x : ℝ) (z : ℤ) : e (x + z) = e x := by
  rw [e_add, e_intCast, mul_one]

theorem e_sub_int (x : ℝ) (z : ℤ) : e (x - z) = e x := by
  rw [e_sub, e_intCast, div_one]

theorem e_eq_iff (x y : ℝ) : e x = e y ↔ circleNorm (x - y) = 0 := by
  rw [← e_eq_one_iff_circleNorm_eq_zero, e_sub, div_eq_one_iff_eq (e_ne_zero y)]

theorem e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha, Finset.prod_insert ha, e_add, ih]

/-- Paper: `def:digit-weights`. -/
def digitCharacter (q : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℂ := e (weightedDigitSum q w n)

/-- Paper: `def:digit-weights`.
The natural readout of one real digit window. -/
def windowReadout (Q : ℕ) (x : ℝ) : ℕ := ⌊(Q : ℝ) * Int.fract x⌋.toNat

/-- Paper: `def:digit-weights`. Here `Q` is normally a positive power of `q`. -/
def digitWindow (q Q : ℕ) (w : ℕ → ℝ) (x : ℝ) : ℂ :=
  digitCharacter q w (windowReadout Q x)

/-- Paper: `def:window-product`, one real readout is an integer remainder. -/
theorem floor_mul_fract_div_natCast {Q : ℕ} (hQ : 0 < Q) (x : ℝ) :
    ⌊(Q : ℝ) * Int.fract (x / Q)⌋ = ⌊x⌋ % (Q : ℤ) := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hcast : (Q : ℝ) * (⌊x / Q⌋ : ℝ) = ((Q : ℤ) * ⌊x / Q⌋ : ℤ) := by
    push_cast
    rfl
  rw [Int.fract, mul_sub, mul_div_cancel₀ _ hQr, hcast, Int.floor_sub_intCast,
    Int.floor_div_natCast, Int.emod_def]

/-- Paper: `def:window-product`, digit height is counted from zero in `integerBlock`. -/
theorem windowReadout_div_pow {Q : ℕ} (hQ : 0 < Q) (h : ℕ) (y : ℝ) :
    windowReadout Q (y / (Q : ℝ) ^ (h + 1)) = integerBlock Q h ⌊y⌋ := by
  have hdiv : y / (Q : ℝ) ^ (h + 1) = (y / (Q : ℝ) ^ h) / (Q : ℝ) := by
    rw [div_div, pow_succ]
  unfold windowReadout integerBlock
  rw [hdiv, floor_mul_fract_div_natCast hQ]
  rw [← Nat.cast_pow, Int.floor_div_natCast]
  simp only [Nat.cast_pow]

/-- Paper: `def:window-product`.
Exact real-window identity, including negative values of the integer floor. -/
theorem digitWindow_product {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (w : ℕ → ℝ) (hw : w 0 = 0) (m : ℕ) (y : ℝ) :
    (∏ h ∈ Finset.range m, digitWindow q (q ^ b) w
      (y / ((q ^ b : ℕ) : ℝ) ^ (h + 1))) =
      digitCharacter q w (integerRemainder (q ^ b) m ⌊y⌋) := by
  have hQ : 0 < q ^ b := pow_pos (by omega) _
  calc
    (∏ h ∈ Finset.range m, digitWindow q (q ^ b) w
        (y / ((q ^ b : ℕ) : ℝ) ^ (h + 1))) =
        ∏ h ∈ Finset.range m, e (weightedDigitSum q w (integerBlock (q ^ b) h ⌊y⌋)) := by
      apply Finset.prod_congr rfl
      intro h _
      simp only [digitWindow, digitCharacter, windowReadout_div_pow hQ]
    _ = e (∑ h ∈ Finset.range m, weightedDigitSum q w (integerBlock (q ^ b) h ⌊y⌋)) :=
      (e_sum _ _).symm
    _ = digitCharacter q w (integerRemainder (q ^ b) m ⌊y⌋) := by
      rw [← weightedDigitSum_integerRemainder_blocks hq hb w hw m ⌊y⌋]
      rfl

theorem windowReadout_add_int (Q : ℕ) (x : ℝ) (z : ℤ) :
    windowReadout Q (x + z) = windowReadout Q x := by
  simp only [windowReadout, Int.fract_add_intCast]

theorem digitWindow_add_int (q Q : ℕ) (w : ℕ → ℝ) (x : ℝ) (z : ℤ) :
    digitWindow q Q w (x + z) = digitWindow q Q w x := by
  simp only [digitWindow, windowReadout_add_int]

theorem digitCharacter_neg (q n : ℕ) (w : ℕ → ℝ) :
    digitCharacter q (fun d => -w d) n = conj (digitCharacter q w n) := by
  simp only [digitCharacter, weightedDigitSum_neg, e_neg]

theorem digitWindow_neg (q Q : ℕ) (w : ℕ → ℝ) (x : ℝ) :
    digitWindow q Q (fun d => -w d) x = conj (digitWindow q Q w x) := by
  exact digitCharacter_neg _ _ _

@[simp] theorem norm_digitCharacter (q : ℕ) (w : ℕ → ℝ) (n : ℕ) :
    ‖digitCharacter q w n‖ = 1 := norm_e _

@[simp] theorem norm_digitWindow (q Q : ℕ) (w : ℕ → ℝ) (x : ℝ) :
    ‖digitWindow q Q w x‖ = 1 := norm_e _

/-- Paper: Section 3, circle-arc convention.
The initial endpoint is included and the terminal endpoint excluded.
Lengths zero and one represent the empty and full circle, respectively. -/
structure CircleArc where
  start : ℝ
  length : ℝ
  length_nonneg : 0 ≤ length
  length_le_one : length ≤ 1

def CircleArc.contains (I : CircleArc) (x : ℝ) : Prop := Int.fract (x - I.start) < I.length

theorem CircleArc.contains_add_int (I : CircleArc) (x : ℝ) (z : ℤ) :
    I.contains (x + z) ↔ I.contains x := by
  unfold CircleArc.contains
  rw [show x + (z : ℝ) - I.start = x - I.start + z by ring, Int.fract_add_intCast]

theorem CircleArc.contains_of_length_one (I : CircleArc) (hI : I.length = 1) (x : ℝ) :
    I.contains x := by
  simpa only [CircleArc.contains, hI] using Int.fract_lt_one (x - I.start)

theorem CircleArc.not_contains_of_length_zero (I : CircleArc) (hI : I.length = 0) (x : ℝ) :
    ¬ I.contains x := by
  simpa only [CircleArc.contains, hI, not_lt] using Int.fract_nonneg (x - I.start)

end GelfondSarnak
