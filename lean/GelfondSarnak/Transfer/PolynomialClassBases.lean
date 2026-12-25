import GelfondSarnak.Foundation.BasePartition
import GelfondSarnak.Foundation.CombinedWeights
import GelfondSarnak.Targets.Global
import Mathlib.Data.Fintype.EquivFin

/-! # Fixed common radices for the actual dependence classes

The finite class labels enumerate the genuine dependence quotient. Each
class period is the least common multiple of its own original exponents.
All radices and block lengths are fixed before positions or frequencies.
-/

set_option autoImplicit false
noncomputable section
open Classical

namespace GelfondSarnak.Transfer
open Targets

/-- Paper: b:mb-class, b:glob-coefficient-uniformity. The actual finite dependence quotient admits a
surjective Fin enumeration with independent integer roots and the exact
original positive exponents. -/
theorem exists_enumerated_independent_class_roots (bases : DistinctBases) :
    ∃ classCount : ℕ, 1 ≤ classCount ∧
      ∃ (classOf : Fin bases.count → Fin classCount)
        (root : Fin classCount → ℕ) (exponent : Fin bases.count → ℕ),
        Function.Surjective classOf ∧
        (∀ a b, classOf a = classOf b ↔
          MultiplicativelyDependent (bases.base a) (bases.base b)) ∧
        (∀ c, 2 ≤ root c) ∧ (∀ a, 1 ≤ exponent a) ∧
        (∀ a, bases.base a = root (classOf a) ^ exponent a) ∧
        (∀ c d, c ≠ d → ¬ MultiplicativelyDependent (root c) (root d)) := by
  classical
  letI : Fintype (BaseClass bases.base) := Fintype.ofSurjective
    (baseClass bases.base) (exists_baseClass_representative bases.base)
  let a0 : Fin bases.count := ⟨0, by have := bases.count_pos; omega⟩
  letI : Nonempty (BaseClass bases.base) := ⟨baseClass bases.base a0⟩
  let classCount := Fintype.card (BaseClass bases.base)
  let enumeration := Fintype.equivFin (BaseClass bases.base)
  let classOf (a : Fin bases.count) : Fin classCount := enumeration (baseClass bases.base a)
  obtain ⟨u, exponent, hu, hexponent, hbase, hindependent⟩ :=
    exists_independent_class_roots bases.base bases.base_ge_two
  let root (c : Fin classCount) := u (enumeration.symm c)
  have hcount : 1 ≤ classCount := Fintype.card_pos
  have hclass : Function.Surjective classOf := by
    intro c
    obtain ⟨a, ha⟩ := exists_baseClass_representative bases.base (enumeration.symm c)
    refine ⟨a, ?_⟩
    dsimp only [classOf]
    rw [ha]
    exact enumeration.apply_symm_apply c
  refine ⟨classCount, hcount, classOf, root, exponent, hclass, ?_, ?_,
    hexponent, ?_, ?_⟩
  · intro a b
    constructor
    · intro hab
      exact (baseClass_eq_iff bases.base a b).mp (enumeration.injective hab)
    · intro hab
      exact congrArg enumeration ((baseClass_eq_iff bases.base a b).mpr hab)
  · intro c
    exact hu (enumeration.symm c)
  · intro a
    simpa only [root, classOf, Equiv.symm_apply_apply] using hbase a
  · intro c d hcd
    exact hindependent (enumeration.symm c) (enumeration.symm d)
      (fun heq => hcd (enumeration.symm.injective heq))

/-- Paper: b:mb-class, b:mb-blockidentity, b:glob-coefficient-uniformity. The original bases
determine fixed independent class radices, their genuine classwise least common periods, and
positive block lengths giving every required radix identity. The construction has no position,
coefficient, frequency, or analytic input. -/
theorem exists_polynomial_class_bases (bases : DistinctBases) :
    ∃ (classBases : DistinctBases)
      (classOf : Fin bases.count → Fin classBases.count)
      (root period : Fin classBases.count → ℕ)
      (exponent blockLength : Fin bases.count → ℕ),
      Function.Surjective classOf ∧
      (∀ a b, classOf a = classOf b ↔
        MultiplicativelyDependent (bases.base a) (bases.base b)) ∧
      (∀ c, 2 ≤ root c) ∧ (∀ a, 1 ≤ exponent a) ∧
      (∀ c, 0 < period c) ∧
      (∀ c, period c = commonExponent
        (fun a : {a : Fin bases.count // classOf a = c} => exponent a.val)) ∧
      (∀ a, exponent a ∣ period (classOf a)) ∧
      (∀ a, exponent a ∈ (period (classOf a)).divisors) ∧
      (∀ a, bases.base a = root (classOf a) ^ exponent a) ∧
      (∀ c, classBases.base c = root c ^ period c) ∧
      (∀ a, 1 ≤ blockLength a) ∧
      (∀ a, classBases.base (classOf a) = bases.base a ^ blockLength a) ∧
      (∀ c d, c ≠ d →
        ¬ MultiplicativelyDependent (classBases.base c) (classBases.base d)) := by
  classical
  obtain ⟨classCount, hcount, classOf, root, exponent,
    hclass, hclassEq, hroot, hexponent, hbase, hindependent⟩ :=
    exists_enumerated_independent_class_roots bases
  let period (c : Fin classCount) := commonExponent
    (fun a : {a : Fin bases.count // classOf a = c} => exponent a.val)
  have hperiod (c : Fin classCount) : 0 < period c :=
    commonExponent_pos _ (fun a => hexponent a.val)
  have hdivisor (a : Fin bases.count) : exponent a ∣ period (classOf a) :=
    dvd_commonExponent
      (fun i : {i : Fin bases.count // classOf i = classOf a} => exponent i.val) ⟨a, rfl⟩
  let blockLength (a : Fin bases.count) := period (classOf a) / exponent a
  have hblock (a : Fin bases.count) : 1 ≤ blockLength a :=
    (Nat.one_le_div_iff (by have := hexponent a; omega)).2
      (Nat.le_of_dvd (hperiod (classOf a)) (hdivisor a))
  let radix (c : Fin classCount) := root c ^ period c
  have hradix (c : Fin classCount) : 2 ≤ radix c :=
    (hroot c).trans (Nat.le_pow (hperiod c))
  have hradixIndependent (c d : Fin classCount) (hcd : c ≠ d) :
      ¬ MultiplicativelyDependent (radix c) (radix d) := by
    intro hdep
    exact hindependent c d hcd
      ((dependent_powers_iff (hperiod c) (hperiod d)).mp hdep)
  have hradixInjective : Function.Injective radix := by
    intro c d heq
    by_contra hcd
    apply hradixIndependent c d hcd
    rw [heq]
    exact MultiplicativelyDependent.refl _
  let classBases : DistinctBases := {
    count := classCount
    count_pos := hcount
    base := radix
    base_ge_two := hradix
    distinct := hradixInjective }
  refine ⟨classBases, classOf, root, period, exponent, blockLength,
    hclass, hclassEq, hroot, hexponent, hperiod, fun _ => rfl, hdivisor,
    ?_, hbase, fun _ => rfl, hblock, ?_, hradixIndependent⟩
  · intro a
    exact Nat.mem_divisors.mpr ⟨hdivisor a, (hperiod (classOf a)).ne'⟩
  · intro a
    dsimp only [classBases, radix, blockLength]
    rw [hbase a]
    exact common_radix_eq_power (root (classOf a))
      (fun i : {i : Fin bases.count // classOf i = classOf a} => exponent i.val) ⟨a, rfl⟩

end GelfondSarnak.Transfer
