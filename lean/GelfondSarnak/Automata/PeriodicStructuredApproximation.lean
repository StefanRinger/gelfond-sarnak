import GelfondSarnak.Automata.ArithmeticTestMeans
import GelfondSarnak.Automata.ProgressionMeanBounds
import GelfondSarnak.Automata.TwoEndsCoefficients

/-!
# The original periodic approximation outside the actual low reset failure

The table is precisely the original progression mean on good low
residues and zero on bad ones. Its equality with the real structured
output uses the proved arithmetic test means, without a high reset
exception or a length-class assumption.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open scoped BigOperators Topology

/-- Paper: thm:automatic-prime. Reduction from the original full low
modulus to its base-power factor preserves the actual natural residue. -/
theorem natural_low_residue_of_full_modulus (factor base n : ℕ)
    (hfactor : 0 < factor) (hbase : 0 < base) :
    (((n : ZMod (factor * base)).val : ℕ) : ZMod base) = (n : ZMod base) := by
  letI : NeZero (factor * base) := ⟨ne_of_gt (mul_pos hfactor hbase)⟩
  rw [ZMod.val_natCast]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
  exact Nat.mod_mod_of_dvd n (dvd_mul_left base factor)

namespace ResetFrame

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: thm:automatic-prime. Outside the original low-reset failure,
the actual padded natural law has exactly the original progression mean.
There is no high-reset exception and no surviving length-class input. -/
theorem structuredNatural_eq_progressionMean_of_good (hq : 2 ≤ q)
    (output : S → A) (test : A → ℂ) (htest : ∀ a, ‖test a‖ ≤ 1)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (L : ℕ) (mean : ZMod (F.incrementOrder hq * q ^ L) → ℂ)
    (hmeans : ∀ residue, Tendsto
      (progressionMean (fun n => test (M.lsdOutput hq output n))
        (F.incrementOrder hq * q ^ L) residue) atTop (nhds (mean residue)))
    (n : ℕ) (hgood : ¬ lowResetResidue (by omega : 0 < q) F.resetDigits L (n : ZMod (q ^ L))) :
    F.structuredNaturalOutput hq output test n = mean (n : ZMod (F.incrementOrder hq * q ^ L)) := by
  let W := L + n + 1
  let low := fixedLSDWord (q := q) (by omega : 0 < q) L n
  let tail := fixedLSDWord (q := q) (by omega : 0 < q) (W - L) (n / q ^ L)
  have hWL : L ≤ W := by dsimp [W]; omega
  have hn : n < q ^ W := by
    exact (show n ≤ W by dsimp [W]; omega).trans_lt (Nat.lt_pow_self (by omega : 1 < q))
  have hlow : M.MinimalImage (M.image Finset.univ low) :=
    F.fixed_lowWord_minimal_of_good hq L n hgood
  have hlowLength : low.length = L := fixedLSDWord_length _ _ _
  have htailLength : tail.length = W - L := fixedLSDWord_length _ _ _
  have hwhole : fixedLSDWord (q := q) (by omega : 0 < q) W n = low ++ tail := by
    have h := fixedLSDWord_split hq L (W - L) n
    rwa [Nat.add_sub_of_le hWL] at h
  have htailValue : lsdWordValue tail = n / q ^ L := by
    exact fixedLSDWord_value_of_lt _ _ _ (fixed_upper_quotient_lt (by omega) W L n hWL hn)
  have hresidue : lsdWordValue low + q ^ low.length * (n / q ^ L) = n := by
    rw [hlowLength]
    change lsdWordValue (fixedLSDWord _ L n) + q ^ L * (n / q ^ L) = n
    rw [fixedLSDWord_value]
    exact Nat.mod_add_div n (q ^ L)
  let target := F.act ⟨M.image Finset.univ low, hlow⟩ tail
  have hlaw := F.paddedWordLaw_eq_arithmeticTestLaw hq ⟨0, by omega⟩ output hzero low hlow
    tail target (W - L) (n / q ^ L) rfl
    (by rw [htailLength]) (by rw [htailValue])
  have hmean := F.arithmeticTestLaw_expectation_eq_progressionMean hq output test htest hzero
    low hlow target (W - L) (n / q ^ L) (mean (n : ZMod (F.incrementOrder hq * q ^ L)))
    (by
      rw [hlowLength]
      rw [show lsdWordValue low + q ^ L * (n / q ^ L) = n by
        simpa only [hlowLength] using hresidue]
      exact hmeans (n : ZMod (F.incrementOrder hq * q ^ L)))
  unfold structuredNaturalOutput
  rw [← F.paddedWordLaw_fixedLSDWord hq output hzero W n hn, hwhole, hlaw]
  exact hmean

/-- The original finite table of progression means on good low residues. -/
def periodicStructuredTable (hq : 2 ≤ q) (L : ℕ)
    (mean : ZMod (F.incrementOrder hq * q ^ L) → ℂ)
    (residue : ZMod (F.incrementOrder hq * q ^ L)) : ℂ :=
  if lowResetResidue (by omega : 0 < q) F.resetDigits L (residue.val : ZMod (q ^ L))
    then 0 else mean residue

/-- The original periodic approximation on natural inputs. -/
def periodicStructuredOutput (hq : 2 ≤ q) (L : ℕ)
    (mean : ZMod (F.incrementOrder hq * q ^ L) → ℂ) (n : ℕ) : ℂ :=
  F.periodicStructuredTable hq L mean (n : ZMod (F.incrementOrder hq * q ^ L))

/-- Paper: thm:automatic-prime. The original table has the original unit
bound; this is inherited from the actual progression means. -/
theorem norm_periodicStructuredTable_le_one (hq : 2 ≤ q)
    (output : S → A) (test : A → ℂ) (htest : ∀ a, ‖test a‖ ≤ 1)
    (L : ℕ) (mean : ZMod (F.incrementOrder hq * q ^ L) → ℂ)
    (hmeans : ∀ residue, Tendsto
      (progressionMean (fun n => test (M.lsdOutput hq output n))
        (F.incrementOrder hq * q ^ L) residue) atTop (nhds (mean residue)))
    (residue : ZMod (F.incrementOrder hq * q ^ L)) :
    ‖F.periodicStructuredTable hq L mean residue‖ ≤ 1 := by
  unfold periodicStructuredTable
  split_ifs
  · norm_num
  · exact norm_progressionLimit_le_one _ (fun n => htest _) _ residue _ (hmeans residue)

/-- Paper: thm:automatic-prime. The original natural approximation is
periodic with exactly the full arithmetic low modulus. -/
theorem periodicStructuredOutput_periodic (hq : 2 ≤ q) (L : ℕ)
    (mean : ZMod (F.incrementOrder hq * q ^ L) → ℂ) :
    Function.Periodic (F.periodicStructuredOutput hq L mean) (F.incrementOrder hq * q ^ L) := by
  intro n
  simp only [periodicStructuredOutput, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Paper: thm:automatic-prime. The original periodic table agrees
exactly with the actual structured output at every good low residue. -/
theorem structuredNatural_eq_periodic_of_good (hq : 2 ≤ q)
    (output : S → A) (test : A → ℂ) (htest : ∀ a, ‖test a‖ ≤ 1)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (L : ℕ) (mean : ZMod (F.incrementOrder hq * q ^ L) → ℂ)
    (hmeans : ∀ residue, Tendsto
      (progressionMean (fun n => test (M.lsdOutput hq output n))
        (F.incrementOrder hq * q ^ L) residue) atTop (nhds (mean residue)))
    (n : ℕ) (hgood : ¬ lowResetResidue (by omega : 0 < q) F.resetDigits L (n : ZMod (q ^ L))) :
    F.structuredNaturalOutput hq output test n = F.periodicStructuredOutput hq L mean n := by
  rw [periodicStructuredOutput, periodicStructuredTable,
    natural_low_residue_of_full_modulus (F.incrementOrder hq) (q ^ L) n
      (F.incrementOrder_pos hq) (pow_pos (by omega) L), if_neg hgood]
  exact F.structuredNatural_eq_progressionMean_of_good hq output test htest hzero L mean hmeans n hgood

end ResetFrame
end
end GelfondSarnak.Automata

