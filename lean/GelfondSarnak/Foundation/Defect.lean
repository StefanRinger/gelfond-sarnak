module

public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Carry defects of strongly additive digit weights

The endpoint convention is `w q = w 1`. The supremum over an empty digit
range is zero, so the definitions are total; the paper uses `2 ≤ q`.
-/

noncomputable section

open scoped NNReal

namespace GelfondSarnak

/-- Paper: `b:mb-defect`, the endpoint convention. -/
def extendedWeight (q : ℕ) (w : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v = q then w 1 else w v

/-- Paper: `b:mb-defect`, one additive carry increment. -/
def defectIncrement (q : ℕ) (w : ℕ → ℝ) (v : ℕ) : ℝ :=
  extendedWeight q w (v + 1) - w v - w 1

/-- Paper: `b:mb-defect`, the maximal circle distance of a carry increment. -/
def digitDefect (q : ℕ) (w : ℕ → ℝ) : ℝ :=
  (((Finset.Ico 1 q).sup fun v =>
    ‖(defectIncrement q w v : AddCircle (1 : ℝ))‖₊ : ℝ≥0) : ℝ)

/-- Paper: `b:mb-defect`, the contraction parameter `Γ`. -/
def carryDefect (q : ℕ) (w : ℕ → ℝ) : ℝ :=
  2 - 2 * Real.cos (Real.pi * digitDefect q w)

@[simp] theorem extendedWeight_at_base (q : ℕ) (w : ℕ → ℝ) :
    extendedWeight q w q = w 1 := by
  simp [extendedWeight]

theorem extendedWeight_of_lt {q v : ℕ} (w : ℕ → ℝ) (hv : v < q) :
    extendedWeight q w v = w v := by
  simp [extendedWeight, Nat.ne_of_lt hv]

/-- Paper: `b:mb-defect`, reading one digit or the endpoint carry. -/
theorem weightedDigitSum_eq_extendedWeight {q : ℕ} (hq : 2 ≤ q)
    (w : ℕ → ℝ) (hw : w 0 = 0) {v : ℕ} (hv : v ≤ q) :
    weightedDigitSum q w v = extendedWeight q w v := by
  rcases hv.eq_or_lt with heq | hv
  · subst v
    rw [extendedWeight_at_base, weightedDigitSum_mod_div hq w hw]
    simp only [Nat.mod_self, hw, zero_add, Nat.div_self (by omega : 0 < q),
      weightedDigitSum_of_lt w hw (by omega : 1 < q)]
  · rw [weightedDigitSum_of_lt w hw hv, extendedWeight_of_lt w hv]

theorem digitDefect_nonneg (q : ℕ) (w : ℕ → ℝ) : 0 ≤ digitDefect q w :=
  NNReal.coe_nonneg _

theorem circleNorm_defectIncrement_le {q v : ℕ} (w : ℕ → ℝ)
    (hv₀ : 1 ≤ v) (hv : v < q) :
    circleNorm (defectIncrement q w v) ≤ digitDefect q w := by
  exact_mod_cast (Finset.le_sup (f := fun v =>
    ‖(defectIncrement q w v : AddCircle (1 : ℝ))‖₊) (Finset.mem_Ico.2 ⟨hv₀, hv⟩))

theorem digitDefect_le {q : ℕ} {w : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, 1 ≤ v → v < q → circleNorm (defectIncrement q w v) ≤ C) :
    digitDefect q w ≤ C := by
  have hsup : (Finset.Ico 1 q).sup
      (fun v => ‖(defectIncrement q w v : AddCircle (1 : ℝ))‖₊) ≤ (⟨C, hC⟩ : ℝ≥0) := by
    apply Finset.sup_le
    intro v hv
    exact_mod_cast h v (Finset.mem_Ico.1 hv).1 (Finset.mem_Ico.1 hv).2
  exact_mod_cast hsup

/-- Paper: `b:mb-defect`, the defect lies in `[0, 1/2]`. -/
theorem digitDefect_le_half (q : ℕ) (w : ℕ → ℝ) : digitDefect q w ≤ 1 / 2 := by
  apply digitDefect_le (by norm_num)
  intro v _ _
  exact circleNorm_le_half _

theorem digitDefect_eq_zero_iff (q : ℕ) (w : ℕ → ℝ) :
    digitDefect q w = 0 ↔
      ∀ v, 1 ≤ v → v < q → circleNorm (defectIncrement q w v) = 0 := by
  constructor
  · intro h v hv₀ hv
    exact le_antisymm (h ▸ circleNorm_defectIncrement_le w hv₀ hv) (circleNorm_nonneg _)
  · intro h
    exact le_antisymm
      (digitDefect_le (le_refl 0) fun v hv₀ hv => (h v hv₀ hv).le)
      (digitDefect_nonneg q w)

theorem defectIncrement_neg (q : ℕ) (w : ℕ → ℝ) (v : ℕ) :
    defectIncrement q (fun n => -w n) v = -defectIncrement q w v := by
  unfold defectIncrement extendedWeight
  split_ifs <;> ring

/-- Paper: `b:mb-defect`, negating the digit weights preserves the defect. -/
theorem digitDefect_neg (q : ℕ) (w : ℕ → ℝ) :
    digitDefect q (fun n => -w n) = digitDefect q w := by
  simp only [digitDefect, defectIncrement_neg, AddCircle.coe_neg, nnnorm_neg]

/-- Paper: `b:mb-defect`, conjugation preserves the contraction parameter. -/
theorem carryDefect_neg (q : ℕ) (w : ℕ → ℝ) :
    carryDefect q (fun n => -w n) = carryDefect q w := by
  simp only [carryDefect, digitDefect_neg]

/-- Paper: `b:mb-defect`, nonnegativity of the contraction parameter. -/
theorem carryDefect_nonneg (q : ℕ) (w : ℕ → ℝ) : 0 ≤ carryDefect q w := by
  unfold carryDefect
  linarith [Real.cos_le_one (Real.pi * digitDefect q w)]

/-- Paper: `b:mb-defect`, the contraction parameter is at most two. -/
theorem carryDefect_le_two (q : ℕ) (w : ℕ → ℝ) : carryDefect q w ≤ 2 := by
  have hD₀ := digitDefect_nonneg q w
  have hD₁ := digitDefect_le_half q w
  have hcos : 0 ≤ Real.cos (Real.pi * digitDefect q w) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos]
  unfold carryDefect
  linarith

/-- Paper: `b:mb-defect`, the uniform quadratic lower bound. -/
theorem four_mul_sq_digitDefect_le_carryDefect (q : ℕ) (w : ℕ → ℝ) :
    4 * (digitDefect q w) ^ 2 ≤ carryDefect q w := by
  have hD₀ := digitDefect_nonneg q w
  have hD₁ := digitDefect_le_half q w
  have hx : |Real.pi * digitDefect q w| ≤ Real.pi := by
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hD₀)]
    nlinarith [Real.pi_pos]
  have hcos := Real.cos_le_one_sub_mul_cos_sq hx
  have hcancel : 2 / Real.pi ^ 2 * (Real.pi * digitDefect q w) ^ 2 =
      2 * (digitDefect q w) ^ 2 := by
    field_simp
    <;> ring
  rw [hcancel] at hcos
  unfold carryDefect
  linarith

/-- Paper: `b:mb-defect`, zero contraction is equivalent to zero additive defect. -/
theorem carryDefect_eq_zero_iff (q : ℕ) (w : ℕ → ℝ) :
    carryDefect q w = 0 ↔ digitDefect q w = 0 := by
  constructor
  · intro h
    have hD₀ := digitDefect_nonneg q w
    have hquad := four_mul_sq_digitDefect_le_carryDefect q w
    rw [h] at hquad
    nlinarith [sq_nonneg (digitDefect q w)]
  · intro h
    simp [carryDefect, h]

/-- Paper: `b:mb-defect`, the scalar-weight specialization. -/
theorem digitDefect_scalar {q : ℕ} (hq : 2 ≤ q) (θ : ℝ) :
    digitDefect q (fun n => (n : ℝ) * θ) = circleNorm ((q - 1 : ℕ) * θ) := by
  have hinc (v : ℕ) (hv : v < q) :
      circleNorm (defectIncrement q (fun n => (n : ℝ) * θ) v) =
        if v + 1 = q then circleNorm ((q - 1 : ℕ) * θ) else 0 := by
    by_cases hlast : v + 1 = q
    · have hvq : v = q - 1 := by omega
      simp only [defectIncrement, extendedWeight, hlast, if_true, Nat.cast_one, one_mul]
      rw [show θ - (v : ℝ) * θ - θ = -((v : ℝ) * θ) by ring]
      rw [circleNorm_neg, hvq]
    · simp only [defectIncrement, extendedWeight, hlast, if_false, Nat.cast_add,
        Nat.cast_one, one_mul]
      rw [show ((v : ℝ) + 1) * θ - (v : ℝ) * θ - θ = 0 by ring, circleNorm_zero]
  apply le_antisymm
  · apply digitDefect_le (circleNorm_nonneg _)
    intro v _ hv
    rw [hinc v hv]
    split_ifs
    · exact le_rfl
    · exact circleNorm_nonneg _
  · have hlast := circleNorm_defectIncrement_le (q := q) (fun n => (n : ℝ) * θ)
      (v := q - 1) (by omega) (by omega)
    simpa only [hinc (q - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ q),
      if_true] using hlast

/-- Paper: `b:mb-class`, quantitative successive addition, for positive indices. -/
theorem circleNorm_extendedWeight_sub_mul_le_pos {q : ℕ} (hq : 2 ≤ q)
    (w : ℕ → ℝ) (v : ℕ) (hv₀ : 1 ≤ v) (hv : v ≤ q) :
    circleNorm (extendedWeight q w v - (v : ℝ) * w 1) ≤ (v : ℝ) * digitDefect q w := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases hvz : v = 0
    · subst v
      simp only [Nat.succ_eq_add_one, zero_add, Nat.cast_one, one_mul,
        extendedWeight_of_lt w (by omega : 1 < q), sub_self, circleNorm_zero]
      exact digitDefect_nonneg q w
    · have hvpos : 1 ≤ v := by omega
      have hvq : v < q := by omega
      have hprev := ih hvpos hvq.le
      rw [extendedWeight_of_lt w hvq] at hprev
      have hsplit : extendedWeight q w (v + 1) - ((v + 1 : ℕ) : ℝ) * w 1 =
          defectIncrement q w v + (w v - (v : ℝ) * w 1) := by
        simp only [defectIncrement, Nat.cast_add, Nat.cast_one]
        ring
      rw [hsplit]
      calc
        circleNorm (defectIncrement q w v + (w v - (v : ℝ) * w 1)) ≤
            circleNorm (defectIncrement q w v) + circleNorm (w v - (v : ℝ) * w 1) :=
          circleNorm_add_le _ _
        _ ≤ digitDefect q w + (v : ℝ) * digitDefect q w :=
          add_le_add (circleNorm_defectIncrement_le w hvpos hvq) hprev
        _ = ((v + 1 : ℕ) : ℝ) * digitDefect q w := by push_cast; ring

/-- Paper: `b:mb-class`, quantitative successive addition including zero. -/
theorem circleNorm_extendedWeight_sub_mul_le {q : ℕ} (hq : 2 ≤ q)
    (w : ℕ → ℝ) (hw : w 0 = 0) (v : ℕ) (hv : v ≤ q) :
    circleNorm (extendedWeight q w v - (v : ℝ) * w 1) ≤ (v : ℝ) * digitDefect q w := by
  by_cases hvz : v = 0
  · subst v
    simp [extendedWeight_of_lt w (by omega : 0 < q), hw]
  · exact circleNorm_extendedWeight_sub_mul_le_pos hq w v (by omega) hv

theorem e_extendedWeight_of_digitDefect_zero {q : ℕ} (hq : 2 ≤ q)
    (w : ℕ → ℝ) (hw : w 0 = 0) (hD : digitDefect q w = 0) (v : ℕ) (hv : v ≤ q) :
    e (extendedWeight q w v) = e ((v : ℝ) * w 1) := by
  apply (e_eq_iff _ _).2
  apply le_antisymm
  · simpa only [hD, mul_zero] using circleNorm_extendedWeight_sub_mul_le hq w hw v hv
  · exact circleNorm_nonneg _

/-- Paper: `b:mb-defect`, a zero-defect weight induces a linear character. -/
theorem digitCharacter_eq_linear_of_digitDefect_zero {q : ℕ} (hq : 2 ≤ q)
    (w : ℕ → ℝ) (hw : w 0 = 0) (hD : digitDefect q w = 0) (n : ℕ) :
    digitCharacter q w n = e (w 1 * (n : ℝ)) := by
  have hlinear := e_extendedWeight_of_digitDefect_zero hq w hw hD
  have hdigit (v : ℕ) (hv : v < q) : e (w v) = e (w 1 * (v : ℝ)) := by
    simpa only [extendedWeight_of_lt w hv, mul_comm] using hlinear v hv.le
  have hbase : e (w 1 * (q : ℝ)) = e (w 1) := by
    simpa only [extendedWeight_at_base, mul_comm] using (hlinear q le_rfl).symm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, digitCharacter]
    have hdiv : n / q < n := Nat.div_lt_self (by omega) (by omega)
    have hi : e (weightedDigitSum q w (n / q)) = e (w 1 * (n / q : ℕ)) := ih _ hdiv
    rw [digitCharacter, weightedDigitSum_mod_div hq w hw, e_add,
      hdigit _ (Nat.mod_lt n (by omega)), hi]
    have hscale : e (w 1 * ((q : ℝ) * (n / q : ℕ))) = e (w 1 * (n / q : ℕ)) := by
      calc
        e (w 1 * ((q : ℝ) * (n / q : ℕ))) = e ((n / q : ℕ) * (w 1 * (q : ℝ))) := by
          congr 1
          ring
        _ = e (w 1 * (q : ℝ)) ^ (n / q) := e_nat_mul _ _
        _ = e (w 1) ^ (n / q) := by rw [hbase]
        _ = e (w 1 * (n / q : ℕ)) := by rw [← e_nat_mul]; congr 1; ring
    rw [← hscale, ← e_add, ← mul_add]
    have hn' : (n % q : ℕ) + (q : ℝ) * (n / q : ℕ) = (n : ℝ) := by
      exact_mod_cast Nat.mod_add_div n q
    rw [hn']

/-- Paper: `b:mb-defect`, the period obstruction follows from zero defect. -/
theorem period_integral_of_digitDefect_zero {q : ℕ} (hq : 2 ≤ q)
    (w : ℕ → ℝ) (hw : w 0 = 0) (hD : digitDefect q w = 0) :
    ∃ z : ℤ, ((q - 1 : ℕ) : ℝ) * w 1 = (z : ℝ) := by
  apply (circleNorm_eq_zero_iff _).1
  have hlinear := e_extendedWeight_of_digitDefect_zero hq w hw hD q le_rfl
  rw [extendedWeight_at_base] at hlinear
  have heq : ((q - 1 : ℕ) : ℝ) * w 1 = (q : ℝ) * w 1 - w 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    ring
  rw [heq]
  exact (e_eq_iff _ _).1 hlinear.symm

/-- Paper: `b:mb-defect`, the converse to the linear-character characterization. -/
theorem digitDefect_zero_of_linear_character {q : ℕ} (hq : 2 ≤ q)
    (w : ℕ → ℝ) (hw : w 0 = 0)
    (hlinear : ∀ n : ℕ, digitCharacter q w n = e (w 1 * (n : ℝ))) :
    digitDefect q w = 0 := by
  have hdigit (v : ℕ) (hv : v < q) : e (w v) = e (w 1 * (v : ℝ)) := by
    simpa only [digitCharacter, weightedDigitSum_of_lt w hw hv] using hlinear v
  have hsum : weightedDigitSum q w q = w 1 := by
    rw [weightedDigitSum_eq_extendedWeight hq w hw le_rfl, extendedWeight_at_base]
  have hbase : e (w 1) = e (w 1 * (q : ℝ)) := by
    simpa only [digitCharacter, hsum] using hlinear q
  apply (digitDefect_eq_zero_iff q w).2
  intro v hv₀ hv
  rw [defectIncrement, ← sub_add_eq_sub_sub]
  apply (e_eq_iff _ _).1
  have hnext : e (extendedWeight q w (v + 1)) = e (w 1 * ((v + 1 : ℕ) : ℝ)) := by
    by_cases hlast : v + 1 = q
    · rw [hlast, extendedWeight_at_base]
      exact hbase
    · have hvnext : v + 1 < q := by omega
      rw [extendedWeight_of_lt w hvnext]
      exact hdigit _ hvnext
  rw [hnext, e_add, hdigit v hv, Nat.cast_add, Nat.cast_one, mul_add, mul_one, e_add]

/-- Paper: `b:mb-defect`, the full zero-defect characterization. -/
theorem carryDefect_eq_zero_iff_linear_character {q : ℕ} (hq : 2 ≤ q)
    (w : ℕ → ℝ) (hw : w 0 = 0) :
    carryDefect q w = 0 ↔
      (∀ n : ℕ, digitCharacter q w n = e (w 1 * (n : ℝ))) ∧
      ∃ z : ℤ, ((q - 1 : ℕ) : ℝ) * w 1 = (z : ℝ) := by
  rw [carryDefect_eq_zero_iff]
  constructor
  · intro hD
    exact ⟨digitCharacter_eq_linear_of_digitDefect_zero hq w hw hD,
      period_integral_of_digitDefect_zero hq w hw hD⟩
  · intro h
    exact digitDefect_zero_of_linear_character hq w hw h.1

/-- Paper: `b:mb-class`, an inactive scalar character is a linear phase. -/
theorem scalar_character_linear_of_inactive {q : ℕ} (hq : 2 ≤ q) (θ : ℝ)
    (h : circleNorm (((q : ℝ) - 1) * θ) = 0) (n : ℕ) :
    e (θ * (digitSum q n : ℝ)) = e (θ * (n : ℝ)) := by
  have hD : digitDefect q (fun d => θ * (d : ℝ)) = 0 := by
    rw [show (fun d : ℕ => θ * (d : ℝ)) = (fun d : ℕ => (d : ℝ) * θ) by
      funext d; ring]
    rw [digitDefect_scalar hq]
    simpa only [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] using h
  simpa only [digitCharacter, weightedDigitSum_scalar, Nat.cast_one, mul_one] using
    digitCharacter_eq_linear_of_digitDefect_zero hq (fun d => θ * (d : ℝ))
      (by simp) hD n

end GelfondSarnak
