import GelfondSarnak.Automata.PositiveCylinderProgressions
import GelfondSarnak.Automata.ProgressionMeanForcing
import GelfondSarnak.Automata.AutomaticProgressions

/-!
# Every original arithmetic test law has the genuine progression mean

Literal high cylinders realize all minimum images and all surviving
length classes. Their explicit positive progression segments, combined
with the proved automatic progression saving and the assumed original
progression mean, force the exact test-law expectation. The target image and the
length class need not be independent.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata.ResetFrame

noncomputable section
open Classical Filter
open scoped BigOperators Topology

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: thm:automatic-prime, b:aut-test-data. Every actual arithmetic
test law has the original progression mean in its low residue class.
The genuine final image and surviving length class are arbitrary; their
irrelevance follows from real positive cylinders and b:aut-progressions. -/
theorem arithmeticTestLaw_expectation_eq_progressionMean (hq : 2 ≤ q)
    (output : S → A) (test : A → ℂ) (htest : ∀ a, ‖test a‖ ≤ 1)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (low : List (Fin q)) (hlow : M.MinimalImage (M.image Finset.univ low))
    (target : Image (M := M)) (lengthClass valueClass : ℕ) (mean : ℂ)
    (hmean : Tendsto
      (progressionMean (fun n => test (M.lsdOutput hq output n))
        (F.incrementOrder hq * q ^ low.length)
        ((lsdWordValue low + q ^ low.length * valueClass : ℕ) :
          ZMod (F.incrementOrder hq * q ^ low.length))) atTop (nhds mean)) :
    (F.arithmeticTestLaw hq output low hlow target lengthClass valueClass).expectation test = mean := by
  obtain ⟨high, hhighImage⟩ := target.property.1
  obtain ⟨saving, constant, hsaving, hconstant, hprogression⟩ :=
    F.automatic_progressions hq output test htest hzero
  let modulus := F.incrementOrder hq * q ^ low.length
  have hmodulus : 0 < modulus := mul_pos (F.incrementOrder_pos hq) (pow_pos (by omega) _)
  letI : NeZero modulus := ⟨ne_of_gt hmodulus⟩
  let residue : ZMod modulus := ((lsdWordValue low + q ^ low.length * valueClass : ℕ) : ZMod modulus)
  let density : ℝ := (2 * (modulus : ℝ) * (q : ℝ) ^ high.length)⁻¹
  have hdensity : 0 < density := by dsimp [density]; positivity
  apply progression_mean_eq_of_positive_segments
    (fun n => test (M.lsdOutput hq output n)) modulus residue mean
    ((F.arithmeticTestLaw hq output low hlow target lengthClass valueClass).expectation test)
    hmean density saving constant hdensity hsaving
  intro threshold
  let extra := high.length + threshold + 6 * modulus
  let W := low.length + lengthClass + F.zeroOrder hq * extra
  let base := q ^ (W - high.length)
  let start := cylinderProgressionStart modulus residue.val base (lsdWordValue high)
  let length := cylinderProgressionLength modulus base
  have hperiod : 1 ≤ F.zeroOrder hq := F.zeroOrder_pos hq
  have hextra : extra ≤ F.zeroOrder hq * extra := by nlinarith
  have hWlarge : low.length + high.length ≤ W ∧
      threshold ≤ W ∧ 6 * modulus ≤ W - high.length := by
    dsimp [W, extra] at *
    omega
  have hqPositive : 0 < q := by omega
  have hbase : 6 * modulus ≤ base := by
    exact hWlarge.2.2.trans (Nat.lt_pow_self (n := W - high.length) (by omega : 1 < q)).le
  have hthreshold : threshold ≤ q ^ W :=
    hWlarge.2.1.trans (Nat.lt_pow_self (n := W) (by omega : 1 < q)).le
  have hresidue : residue.val < modulus := ZMod.val_lt residue
  have hQeq : q ^ W = base * q ^ high.length := by
    dsimp only [base]
    rw [← pow_add, Nat.sub_add_cancel (show high.length ≤ W by omega)]
  obtain ⟨hstartLower, hend, hlength⟩ :=
    cylinderProgression_bounds modulus residue.val base (lsdWordValue high) hmodulus hresidue hbase
  have hhigh : lsdWordValue high + 1 ≤ q ^ high.length := Nat.succ_le_of_lt (lsdWordValue_lt hq high)
  have hendQ : start + modulus * length ≤ q ^ W := by
    change cylinderProgressionStart modulus residue.val base (lsdWordValue high) +
      modulus * cylinderProgressionLength modulus base ≤ q ^ W
    calc
      _ ≤ (lsdWordValue high + 1) * base := hend
      _ ≤ q ^ high.length * base := Nat.mul_le_mul_right base hhigh
      _ = q ^ W := by rw [hQeq]; ring
  have hinitial : (start : ZMod modulus) = residue := by
    have h := cylinderProgression_residue modulus residue.val base (lsdWordValue high) 0
    simpa only [Nat.mul_zero, Nat.add_zero, ZMod.natCast_zmod_val] using h
  have hlengthDensity : density * ((q ^ W : ℕ) : ℝ) ≤ length := by
    have hnatural : q ^ W ≤ (2 * modulus * q ^ high.length) * length := by
      have h := Nat.mul_le_mul_right (q ^ high.length) hlength
      rw [hQeq]
      nlinarith
    have hreal : ((q ^ W : ℕ) : ℝ) ≤ (2 * (modulus : ℝ) * (q : ℝ) ^ high.length) * length := by
      exact_mod_cast hnatural
    change (2 * (modulus : ℝ) * (q : ℝ) ^ high.length)⁻¹ * ((q ^ W : ℕ) : ℝ) ≤ length
    have hden : 0 < 2 * (modulus : ℝ) * (q : ℝ) ^ high.length := by positivity
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hden).mpr (by nlinarith)
  have hlengthClass : Nat.ModEq (F.zeroOrder hq) (W - low.length) lengthClass := by
    have heq : W - low.length = lengthClass + F.zeroOrder hq * extra := by dsimp [W]; omega
    rw [heq]
    simp [Nat.ModEq]
  have hinside (i : ℕ) (hi : i < length) : start + modulus * i < q ^ W := by
    have hmul := Nat.mul_lt_mul_of_pos_left hi hmodulus
    omega
  have hlaw (i : ℕ) (hi : i < length) :
      F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq (start + modulus * i)) =
        F.arithmeticTestLaw hq output low hlow target lengthClass valueClass := by
    apply F.naturalLaw_eq_arithmeticTest_of_cylinder hq output hzero low hlow target high
      hhighImage lengthClass valueClass W (start + modulus * i) hWlarge.1 (hinside i hi)
    · have h := cylinderProgression_residue modulus residue.val base (lsdWordValue high) i
      exact h.trans (ZMod.natCast_zmod_val residue)
    · exact hlengthClass
    · exact cylinderProgression_high_readout modulus residue.val base (lsdWordValue high) i
        hmodulus hresidue hbase hi
  have hbound := hprogression W start modulus length hmodulus hinside
  have hsum :
      (∑ i ∈ Finset.range length,
        (test (M.lsdOutput hq output (start + modulus * i)) -
          (F.paddedWordLaw hq ⟨0, by omega⟩ output
            (lsdDigits hq (start + modulus * i))).expectation test)) =
      ∑ i ∈ Finset.range length,
        (test (M.lsdOutput hq output (start + modulus * i)) -
          (F.arithmeticTestLaw hq output low hlow target lengthClass valueClass).expectation test) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hlaw i (Finset.mem_range.mp hi)]
  rw [hsum] at hbound
  refine ⟨q ^ W, start, length, hthreshold, hinitial, hendQ, hlengthDensity, ?_⟩
  simpa only [Nat.cast_pow] using hbound

end
end GelfondSarnak.Automata.ResetFrame

