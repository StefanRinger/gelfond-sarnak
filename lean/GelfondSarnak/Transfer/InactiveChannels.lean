module

public import GelfondSarnak.Foundation.CombinedDefects
public import GelfondSarnak.Local.SignedWeights

@[expose] public section

/-!
# Exact absorption of inactive digital channels

Inactive characters are linear on nonnegative integer inputs. Their finite
products, including every conjugated cube copy, are absorbed into an explicit
polynomial twist. The original common nonnegativity test is retained.
For real polynomial floors the fractional-part character is retained exactly.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexConjugate

noncomputable section

namespace GelfondSarnak.Transfer

open Classical Polynomial

/-- Paper: b:mb-defect, b:sp-trans. Zero carry defect gives the actual linear character. -/
theorem digitCharacter_eq_linear_of_carryDefect_zero {q : ℕ} (hq : 2 ≤ q)
    (w : ℕ → ℝ) (hw : w 0 = 0) (hD : carryDefect q w = 0) (n : ℕ) :
    digitCharacter q w n = e (w 1 * (n : ℝ)) :=
  ((carryDefect_eq_zero_iff_linear_character hq w hw).mp hD).1 n

/-- Paper: b:sp-trans. The same identity uses the original nonnegative integer argument. -/
theorem digitCharacter_int_of_inactive {q : ℕ} (hq : 2 ≤ q)
    (w : ℕ → ℝ) (hw : w 0 = 0) (hD : carryDefect q w = 0)
    (z : ℤ) (hz : 0 ≤ z) :
    digitCharacter q w z.toNat = e (w 1 * (z : ℝ)) := by
  rw [digitCharacter_eq_linear_of_carryDefect_zero hq w hw hD]
  have hcast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
  rw [hcast]

/-- Paper: b:sp-iteration, b:sp-trans. Every actual conjugation count multiplies the phase by its
sign. -/
theorem conjugatePow_e (parity : ℕ) (x : ℝ) :
    conjugatePow parity (e x) = e ((-1 : ℝ) ^ parity * x) := by
  induction parity with
  | zero => simp [conjugatePow]
  | succ parity ih =>
    rw [conjugatePow, ih, ← e_neg, pow_succ]
    congr 1
    ring

/-- Paper: b:sp-iteration, b:sp-trans. Signed original digit characters equal their actual
signed-weight characters. -/
theorem conjugatePow_digitCharacter (parity q n : ℕ) (w : ℕ → ℝ) :
    conjugatePow parity (digitCharacter q w n) =
      digitCharacter q (Local.signedDigitWeight parity w) n := by
  induction parity with
  | zero => rw [conjugatePow, Local.signedDigitWeight_zero]
  | succ parity ih =>
    rw [conjugatePow, ih, Local.signedDigitWeight_succ, digitCharacter_neg]

/-- Paper: b:sp-trans. Inactive channels retain their exact signs on every integer cube copy. -/
theorem signed_digitCharacter_int_of_inactive {q : ℕ} (hq : 2 ≤ q)
    (w : ℕ → ℝ) (hw : w 0 = 0) (hD : carryDefect q w = 0)
    (parity : ℕ) (z : ℤ) (hz : 0 ≤ z) :
    conjugatePow parity (digitCharacter q w z.toNat) =
      e (((-1 : ℝ) ^ parity * w 1) * (z : ℝ)) := by
  rw [digitCharacter_int_of_inactive hq w hw hD z hz, conjugatePow_e]
  congr 1
  ring

/-- Paper: b:sp-trans. Exact finite absorption into a phase leaves all other factors unchanged. -/
theorem phase_product_absorb {ι : Type*} (S I : Finset ι) (hIS : I ⊆ S)
    (phase : ℝ) (f : ι → ℂ) (a : ι → ℝ)
    (hlinear : ∀ i ∈ I, f i = e (a i)) :
    e phase * ∏ i ∈ S, f i =
      e (phase + ∑ i ∈ I, a i) * ∏ i ∈ S \ I, f i := by
  have hprod : (∏ i ∈ I, f i) = e (∑ i ∈ I, a i) := by
    rw [e_sum]
    exact Finset.prod_congr rfl hlinear
  rw [← Finset.prod_sdiff hIS, mul_comm (∏ i ∈ S \ I, f i), hprod,
    ← mul_assoc, ← e_add]

/-- Paper: b:sp-trans. The genuine zero-defect channels are absorbed without changing the active
product. -/
theorem digitProduct_absorb_inactive {ι : Type*} (S I : Finset ι) (hIS : I ⊆ S)
    (q : ι → ℕ) (w : ι → ℕ → ℝ) (input : ι → ℕ) (phase : ℝ)
    (hq : ∀ i ∈ I, 2 ≤ q i) (hw : ∀ i ∈ I, w i 0 = 0)
    (hD : ∀ i ∈ I, carryDefect (q i) (w i) = 0) :
    e phase * ∏ i ∈ S, digitCharacter (q i) (w i) (input i) =
      e (phase + ∑ i ∈ I, w i 1 * (input i : ℝ)) *
        ∏ i ∈ S \ I, digitCharacter (q i) (w i) (input i) := by
  apply phase_product_absorb S I hIS
  intro i hi
  exact digitCharacter_eq_linear_of_carryDefect_zero (hq i hi) (w i) (hw i hi) (hD i hi) _

/-- The actual new twist after absorbing a specified finite set of channels. -/
def absorbInactiveTwist {ι : Type*} (I : Finset ι) (twist : ℝ[X])
    (slope : ι → ℝ) (polynomial : ι → ℝ[X]) : ℝ[X] :=
  twist + ∑ i ∈ I, C (slope i) * polynomial i

/-- Paper: b:sp-trans, b:sp-pol. The absorbed polynomial has exactly the required evaluated phase.
-/
theorem absorbInactiveTwist_eval {ι : Type*} (I : Finset ι) (twist : ℝ[X])
    (slope : ι → ℝ) (polynomial : ι → ℝ[X]) (x : ℝ) :
    (absorbInactiveTwist I twist slope polynomial).eval x =
      twist.eval x + ∑ i ∈ I, slope i * (polynomial i).eval x := by
  simp [absorbInactiveTwist, Polynomial.eval_finsetSum]

/-- Paper: b:sp-trans, b:sp-pol. Absorption increases the allowed twist degree only to the original
input degree. -/
theorem absorbInactiveTwist_natDegree_le {ι : Type*} (I : Finset ι) (twist : ℝ[X])
    (slope : ι → ℝ) (polynomial : ι → ℝ[X]) (degree : ℕ)
    (hdegree : ∀ i ∈ I, (polynomial i).natDegree ≤ degree) :
    (absorbInactiveTwist I twist slope polynomial).natDegree ≤ max twist.natDegree degree := by
  apply Polynomial.natDegree_add_le_of_le le_rfl
  exact Polynomial.natDegree_sum_le_of_forall_le I _
    (fun i hi => (Polynomial.natDegree_C_mul_le _ _).trans (hdegree i hi))

/-- Paper: b:sp-trans, b:sp-pol. The degree bound is uniform in every inactive frequency and sign.
-/
theorem absorbInactiveTwist_natDegree_le_max {ι : Type*} (I : Finset ι)
    (twist : ℝ[X]) (slope : ι → ℝ) (polynomial : ι → ℝ[X])
    (twistDegree inputDegree : ℕ) (htwist : twist.natDegree ≤ twistDegree)
    (hdegree : ∀ i ∈ I, (polynomial i).natDegree ≤ inputDegree) :
    (absorbInactiveTwist I twist slope polynomial).natDegree ≤ max twistDegree inputDegree :=
  (absorbInactiveTwist_natDegree_le I twist slope polynomial inputDegree hdegree).trans
    (max_le_max htwist le_rfl)

/-- Paper: b:sp-trans. Real evaluation of the coefficient-cast integer polynomial is its original
integer value. -/
theorem real_eval_integerPolynomial (P : ℤ[X]) (n : ℤ) :
    (P.map (Int.castRingHom ℝ)).eval (n : ℝ) = ((P.eval n : ℤ) : ℝ) := by
  simpa only [Int.coe_castRingHom] using Polynomial.eval_map_apply (p := P) (Int.castRingHom ℝ) n

/-- Paper: b:sp-trans, b:sp-pol. The original signed integer-polynomial product has an explicit
absorbed twist on its original domain. -/
theorem signed_integerPolynomial_absorb_inactive {ι : Type*}
    (S I : Finset ι) (hIS : I ⊆ S) (q : ι → ℕ) (w : ι → ℕ → ℝ)
    (parity : ι → ℕ) (P : ι → ℤ[X]) (twist : ℝ[X]) (n : ℤ)
    (hq : ∀ i ∈ I, 2 ≤ q i) (hw : ∀ i ∈ I, w i 0 = 0)
    (hD : ∀ i ∈ I, carryDefect (q i) (w i) = 0)
    (hnonneg : ∀ i ∈ S, 0 ≤ (P i).eval n) :
    e (twist.eval (n : ℝ)) *
        ∏ i ∈ S, conjugatePow (parity i)
          (digitCharacter (q i) (w i) ((P i).eval n).toNat) =
      e ((absorbInactiveTwist I twist (fun i => (-1 : ℝ) ^ parity i * w i 1)
          (fun i => (P i).map (Int.castRingHom ℝ))).eval (n : ℝ)) *
        ∏ i ∈ S \ I, conjugatePow (parity i)
          (digitCharacter (q i) (w i) ((P i).eval n).toNat) := by
  rw [absorbInactiveTwist_eval]
  apply phase_product_absorb S I hIS
  intro i hi
  rw [real_eval_integerPolynomial]
  exact signed_digitCharacter_int_of_inactive (hq i hi) (w i) (hw i hi)
    (hD i hi) (parity i) _ (hnonneg i (hIS hi))

/-- Paper: b:sp-trans, b:sp-pol. Absorption preserves the common zero extension, including negative
inputs in inactive channels. -/
theorem guarded_signed_integerPolynomial_absorb_inactive {ι : Type*}
    (S I : Finset ι) (hIS : I ⊆ S) (q : ι → ℕ) (w : ι → ℕ → ℝ)
    (parity : ι → ℕ) (P : ι → ℤ[X]) (twist : ℝ[X]) (n : ℤ)
    (hq : ∀ i ∈ I, 2 ≤ q i) (hw : ∀ i ∈ I, w i 0 = 0)
    (hD : ∀ i ∈ I, carryDefect (q i) (w i) = 0) :
    (if ∀ i ∈ S, 0 ≤ (P i).eval n then
      e (twist.eval (n : ℝ)) *
        ∏ i ∈ S, conjugatePow (parity i)
          (digitCharacter (q i) (w i) ((P i).eval n).toNat)
     else 0) =
    (if ∀ i ∈ S, 0 ≤ (P i).eval n then
      e ((absorbInactiveTwist I twist (fun i => (-1 : ℝ) ^ parity i * w i 1)
          (fun i => (P i).map (Int.castRingHom ℝ))).eval (n : ℝ)) *
        ∏ i ∈ S \ I, conjugatePow (parity i)
          (digitCharacter (q i) (w i) ((P i).eval n).toNat)
     else 0) := by
  split_ifs with h
  · exact signed_integerPolynomial_absorb_inactive S I hIS q w parity P twist n hq hw hD h
  · rfl

/-- Paper: b:sp-trans, b:sp-pol. Integer coefficient casting and arbitrary copy signs leave the
twist degree bound uniform. -/
theorem signed_integerPolynomial_absorbed_degree {ι : Type*}
    (I : Finset ι) (w : ι → ℕ → ℝ) (parity : ι → ℕ)
    (P : ι → ℤ[X]) (twist : ℝ[X]) (twistDegree inputDegree : ℕ)
    (htwist : twist.natDegree ≤ twistDegree)
    (hdegree : ∀ i ∈ I, (P i).natDegree ≤ inputDegree) :
    (absorbInactiveTwist I twist (fun i => (-1 : ℝ) ^ parity i * w i 1)
      (fun i => (P i).map (Int.castRingHom ℝ))).natDegree ≤
        max twistDegree inputDegree := by
  apply absorbInactiveTwist_natDegree_le_max I twist _ _ twistDegree inputDegree htwist
  intro i hi
  exact Polynomial.natDegree_map_le.trans (hdegree i hi)

/-- Paper: b:sp-trans. On a real floor, the exact fractional-part correction remains present. -/
theorem signed_floor_character_of_inactive {q : ℕ} (hq : 2 ≤ q)
    (w : ℕ → ℝ) (hw : w 0 = 0) (hD : carryDefect q w = 0)
    (parity : ℕ) (x : ℝ) (hx : 0 ≤ Int.floor x) :
    conjugatePow parity (digitCharacter q w (Int.floor x).toNat) =
      e (((-1 : ℝ) ^ parity * w 1) * x -
        ((-1 : ℝ) ^ parity * w 1) * Int.fract x) := by
  rw [signed_digitCharacter_int_of_inactive hq w hw hD parity _ hx]
  congr 1
  rw [Int.fract]
  ring

/-- The actual floor correction after the polynomial part of inactive channels has been absorbed. -/
def inactiveFloorCorrection {ι : Type*} (I : Finset ι)
    (slope : ι → ℝ) (input : ι → ℝ) : ℂ :=
  e (-∑ i ∈ I, slope i * Int.fract (input i))

/-- Paper: b:sp-trans. The retained floor correction has norm one for every frequency. -/
@[simp] theorem norm_inactiveFloorCorrection {ι : Type*} (I : Finset ι)
    (slope : ι → ℝ) (input : ι → ℝ) :
    ‖inactiveFloorCorrection I slope input‖ = 1 := norm_e _

/-- Paper: b:sp-trans, b:sp-pol. Real-polynomial absorption retains the full exact fractional-part
factor. -/
theorem signed_realPolynomial_absorb_inactive {ι : Type*}
    (S I : Finset ι) (hIS : I ⊆ S) (q : ι → ℕ) (w : ι → ℕ → ℝ)
    (parity : ι → ℕ) (P : ι → ℝ[X]) (twist : ℝ[X]) (x : ℝ)
    (hq : ∀ i ∈ I, 2 ≤ q i) (hw : ∀ i ∈ I, w i 0 = 0)
    (hD : ∀ i ∈ I, carryDefect (q i) (w i) = 0)
    (hnonneg : ∀ i ∈ S, 0 ≤ Int.floor ((P i).eval x)) :
    e (twist.eval x) *
        ∏ i ∈ S, conjugatePow (parity i)
          (digitCharacter (q i) (w i) (Int.floor ((P i).eval x)).toNat) =
      e ((absorbInactiveTwist I twist (fun i => (-1 : ℝ) ^ parity i * w i 1) P).eval x) *
        inactiveFloorCorrection I (fun i => (-1 : ℝ) ^ parity i * w i 1)
          (fun i => (P i).eval x) *
        ∏ i ∈ S \ I, conjugatePow (parity i)
          (digitCharacter (q i) (w i) (Int.floor ((P i).eval x)).toNat) := by
  have h := phase_product_absorb S I hIS (twist.eval x)
    (fun i => conjugatePow (parity i)
      (digitCharacter (q i) (w i) (Int.floor ((P i).eval x)).toNat))
    (fun i => ((-1 : ℝ) ^ parity i * w i 1) * (P i).eval x -
      ((-1 : ℝ) ^ parity i * w i 1) * Int.fract ((P i).eval x))
    (fun i hi => signed_floor_character_of_inactive (hq i hi) (w i) (hw i hi)
      (hD i hi) (parity i) _ (hnonneg i (hIS hi)))
  rw [h, absorbInactiveTwist_eval, inactiveFloorCorrection, ← e_add]
  congr 2
  rw [Finset.sum_sub_distrib]
  ring

/-- Paper: b:sp-trans, b:sp-pol. The real-floor identity retains the original common nonnegativity
test on both sides. -/
theorem guarded_signed_realPolynomial_absorb_inactive {ι : Type*}
    (S I : Finset ι) (hIS : I ⊆ S) (q : ι → ℕ) (w : ι → ℕ → ℝ)
    (parity : ι → ℕ) (P : ι → ℝ[X]) (twist : ℝ[X]) (x : ℝ)
    (hq : ∀ i ∈ I, 2 ≤ q i) (hw : ∀ i ∈ I, w i 0 = 0)
    (hD : ∀ i ∈ I, carryDefect (q i) (w i) = 0) :
    (if ∀ i ∈ S, 0 ≤ Int.floor ((P i).eval x) then
      e (twist.eval x) *
        ∏ i ∈ S, conjugatePow (parity i)
          (digitCharacter (q i) (w i) (Int.floor ((P i).eval x)).toNat)
     else 0) =
    (if ∀ i ∈ S, 0 ≤ Int.floor ((P i).eval x) then
      e ((absorbInactiveTwist I twist (fun i => (-1 : ℝ) ^ parity i * w i 1) P).eval x) *
        inactiveFloorCorrection I (fun i => (-1 : ℝ) ^ parity i * w i 1)
          (fun i => (P i).eval x) *
        ∏ i ∈ S \ I, conjugatePow (parity i)
          (digitCharacter (q i) (w i) (Int.floor ((P i).eval x)).toNat)
     else 0) := by
  split_ifs with h
  · exact signed_realPolynomial_absorb_inactive S I hIS q w parity P twist x hq hw hD h
  · rfl

end GelfondSarnak.Transfer
