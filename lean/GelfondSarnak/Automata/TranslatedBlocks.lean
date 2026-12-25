import GelfondSarnak.Carry.GoodBlocks
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Uniform digit segments after an actual translation

The identities concern the quotient and remainder of the original integer
input. Every one-offset test therefore has the uniform law used in the
window proof, independently of any overlap between different tests.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open scoped Classical BigOperators

/-- Translation of a complete finite interval, with the actual reduced value. -/
def translatedResidue {R : ℕ} (hR : 0 < R) (B : ℕ) (d : Fin R) : Fin R :=
  ⟨(d.val + B) % R, Nat.mod_lt _ hR⟩

/-- Paper: b:finite-window. Translation modulo a full block permutes
all original residues exactly. -/
def translatedResidueEquiv {R : ℕ} (hR : 0 < R) (B : ℕ) : Fin R ≃ Fin R := by
  letI : NeZero R := ⟨hR.ne'⟩
  exact Equiv.addRight (⟨B % R, Nat.mod_lt _ hR⟩ : Fin R)

/-- Paper: b:finite-window. The translation equivalence reads the
actual integer sum, including all wraparound. -/
theorem translatedResidueEquiv_apply {R : ℕ} (hR : 0 < R) (B : ℕ) (d : Fin R) :
    translatedResidueEquiv hR B d = translatedResidue hR B d := by
  apply Fin.ext
  change (d.val + B % R) % R = (d.val + B) % R
  exact Nat.add_mod_mod _ _ _

/-- Paper: b:finite-window. The uniform sum is unchanged by any
fixed original offset translation. -/
theorem sum_translatedResidue {R : ℕ} (hR : 0 < R) (B : ℕ)
    {α : Type*} [AddCommMonoid α] (f : Fin R → α) :
    (∑ d : Fin R, f (translatedResidue hR B d)) = ∑ d : Fin R, f d := by
  simpa only [translatedResidueEquiv_apply] using (translatedResidueEquiv hR B).sum_comp f

/-- The actual middle segment, with an arbitrary positive lower cut. -/
def integerSegment (cut radix : ℕ) (hradix : 0 < radix) (n : ℕ) : Fin radix :=
  ⟨(n / cut) % radix, Nat.mod_lt _ hradix⟩

/-- Paper: b:finite-window. Inside one complete low-plus-middle
block, every middle segment occurs once for each lower residue. -/
theorem sum_integerSegment {cut radix : ℕ} (hcut : 0 < cut) (hradix : 0 < radix)
    {α : Type*} [AddCommMonoid α] (f : Fin radix → α) :
    (∑ d : Fin (radix * cut), f (integerSegment cut radix hradix d.val)) =
      cut • ∑ v : Fin radix, f v := by
  rw [← (finProdFinEquiv (m := radix) (n := cut)).sum_comp
    (fun d => f (integerSegment cut radix hradix d.val))]
  have heq (p : Fin radix × Fin cut) :
      integerSegment cut radix hradix (finProdFinEquiv p).val = p.1 := by
    apply Fin.ext
    change ((p.2.val + cut * p.1.val) / cut) % radix = p.1.val
    rw [Nat.add_mul_div_left _ _ hcut, Nat.div_eq_of_lt p.2.isLt,
      Nat.zero_add, Nat.mod_eq_of_lt p.1.isLt]
  simp_rw [heq]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_nsmul]

/-- Paper: b:finite-window. Reducing the full low-plus-middle
block leaves its middle segment unchanged. -/
theorem integerSegment_mod (cut radix : ℕ) (hradix : 0 < radix) (n : ℕ) :
    integerSegment cut radix hradix (n % (radix * cut)) =
      integerSegment cut radix hradix n := by
  apply Fin.ext
  change ((n % (radix * cut)) / cut) % radix = (n / cut) % radix
  rw [Nat.mul_comm radix cut, Nat.mod_mul_right_div_self, Nat.mod_mod]

/-- Paper: b:finite-window. Every translated middle segment in a
larger divisible block has the exact uniform one-offset distribution. -/
theorem sum_translated_integerSegment {R cut radix : ℕ}
    (hR : 0 < R) (hcut : 0 < cut) (hradix : 0 < radix)
    (hdiv : radix * cut ∣ R) (B : ℕ)
    {α : Type*} [AddCommMonoid α] (f : Fin radix → α) :
    (∑ d : Fin R, f (integerSegment cut radix hradix (d.val + B))) =
      (R / (radix * cut) * cut) • ∑ v : Fin radix, f v := by
  have hmod (n : ℕ) : integerSegment cut radix hradix (n % R) =
      integerSegment cut radix hradix n := by
    rw [← integerSegment_mod cut radix hradix (n % R),
      Nat.mod_mod_of_dvd _ hdiv, integerSegment_mod]
  calc
    _ = ∑ d : Fin R, f (integerSegment cut radix hradix (translatedResidue hR B d).val) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [translatedResidue, hmod]
    _ = ∑ d : Fin R, f (integerSegment cut radix hradix d.val) :=
      sum_translatedResidue hR B (fun d => f (integerSegment cut radix hradix d.val))
    _ = (R / (radix * cut)) • ∑ d : Fin (radix * cut),
        f (integerSegment cut radix hradix d.val) := by
      simpa only [residuePrefix, integerSegment_mod] using
        sum_residuePrefix_of_dvd (mul_pos hradix hcut) hdiv
          (fun d : Fin (radix * cut) => f (integerSegment cut radix hradix d.val))
    _ = _ := by
      rw [sum_integerSegment hcut hradix]
      simpa only [Nat.mul_comm] using
        (mul_nsmul (∑ v : Fin radix, f v) cut (R / (radix * cut))).symm

/-- Paper: b:finite-window. The actual translated middle segment
has normalized uniform law, without assumptions on other segments. -/
theorem uniform_translated_integerSegment {R cut radix : ℕ}
    (hR : 0 < R) (hcut : 0 < cut) (hradix : 0 < radix)
    (hdiv : radix * cut ∣ R) (B : ℕ) (f : Fin radix → ℝ) :
    (∑ d : Fin R, f (integerSegment cut radix hradix (d.val + B))) / (R : ℝ) =
      (∑ v : Fin radix, f v) / (radix : ℝ) := by
  rw [sum_translated_integerSegment hR hcut hradix hdiv B]
  have hfactor : R / (radix * cut) * cut * radix = R := by
    rw [Nat.mul_assoc, Nat.mul_comm cut radix, Nat.div_mul_cancel hdiv]
  have hfactorR : ((R / (radix * cut) * cut : ℕ) : ℝ) * (radix : ℝ) = R := by
    exact_mod_cast hfactor
  have hRR : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hrR : (radix : ℝ) ≠ 0 := by exact_mod_cast hradix.ne'
  simp only [nsmul_eq_mul]
  apply (div_eq_div_iff hRR hrR).mpr
  rw [mul_assoc, mul_comm (∑ v : Fin radix, f v) (radix : ℝ), ← mul_assoc, hfactorR]
  ring

end
end GelfondSarnak.Automata
