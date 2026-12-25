import GelfondSarnak.Foundation.MultiplicativeBases

/-!
# The canonical finite partition into dependence classes

The quotient is the actual equivalence relation of equal positive powers.
Each class has a common root, and the roots chosen for different classes
are multiplicatively independent.
-/

set_option autoImplicit false

namespace GelfondSarnak

/-- Paper: b:mb-class. The dependence equivalence relation on a family. -/
def baseFamilySetoid {ι : Type*} (q : ι → ℕ) : Setoid ι where
  r i j := MultiplicativelyDependent (q i) (q j)
  iseqv := ⟨fun i => MultiplicativelyDependent.refl (q i),
    fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Paper: b:mb-class. A genuine equivalence class of bases. -/
abbrev BaseClass {ι : Type*} (q : ι → ℕ) := Quotient (baseFamilySetoid q)

/-- Paper: b:mb-class. The class containing a base label. -/
def baseClass {ι : Type*} (q : ι → ℕ) (i : ι) : BaseClass q :=
  Quotient.mk (baseFamilySetoid q) i

/-- Paper: b:mb-class. Class equality has exactly the intended meaning. -/
theorem baseClass_eq_iff {ι : Type*} (q : ι → ℕ) (i j : ι) :
    baseClass q i = baseClass q j ↔ MultiplicativelyDependent (q i) (q j) := by
  exact Quotient.eq

/-- Paper: b:mb-class. Every quotient class has a representative in the family. -/
theorem exists_baseClass_representative {ι : Type*} (q : ι → ℕ) (c : BaseClass q) :
    ∃ i : ι, baseClass q i = c := by
  exact Quotient.exists_rep c

/-- Paper: b:mb-class. A finite quotient class has a common integer root. -/
theorem exists_root_for_class {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : ∀ i, 2 ≤ q i) (c : BaseClass q) :
    ∃ u : ℕ, 2 ≤ u ∧
      ∃ k : {i : ι // baseClass q i = c} → ℕ,
        (∀ i, 0 < k i) ∧ (∀ i, q i.val = u ^ k i) := by
  classical
  obtain ⟨i, hi⟩ := exists_baseClass_representative q c
  letI : Nonempty {i : ι // baseClass q i = c} := ⟨⟨i, hi⟩⟩
  apply exists_common_base_family (fun i : {i : ι // baseClass q i = c} => q i.val)
    (fun i => hq i.val)
  intro i j
  exact (baseClass_eq_iff q i.val j.val).mp (i.property.trans j.property.symm)

/-- Paper: b:mb-class. A finite family is partitioned into powers of independent roots. -/
theorem exists_independent_class_roots {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : ∀ i, 2 ≤ q i) :
    ∃ (u : BaseClass q → ℕ) (k : ι → ℕ),
      (∀ c, 2 ≤ u c) ∧ (∀ i, 0 < k i) ∧
      (∀ i, q i = u (baseClass q i) ^ k i) ∧
      (∀ c d : BaseClass q, c ≠ d → ¬ MultiplicativelyDependent (u c) (u d)) := by
  classical
  choose u hu k hk hqk using exists_root_for_class q hq
  let exponent (i : ι) : ℕ := k (baseClass q i) ⟨i, rfl⟩
  refine ⟨u, exponent, hu, fun i => hk (baseClass q i) ⟨i, rfl⟩,
    fun i => hqk (baseClass q i) ⟨i, rfl⟩, ?_⟩
  intro c d hcd hdep
  obtain ⟨i, hi⟩ := exists_baseClass_representative q c
  obtain ⟨j, hj⟩ := exists_baseClass_representative q d
  let i' : {i : ι // baseClass q i = c} := ⟨i, hi⟩
  let j' : {j : ι // baseClass q j = d} := ⟨j, hj⟩
  have hpow : MultiplicativelyDependent (u c ^ k c i') (u d ^ k d j') :=
    (dependent_powers_iff (hk c i') (hk d j')).mpr hdep
  have hbase : MultiplicativelyDependent (q i) (q j) := by
    simpa only [← hqk c i', ← hqk d j'] using hpow
  have heq : baseClass q i = baseClass q j := (baseClass_eq_iff q i j).mpr hbase
  exact hcd (hi.symm.trans (heq.trans hj))

end GelfondSarnak
