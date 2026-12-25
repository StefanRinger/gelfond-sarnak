import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Analysis.Complex.Basic

/-!
# The field `ℚ(β)` of a Pisot number (Appendix C)

Paper, Section `sec:pisot` (before Theorem `c:trace-address`): `𝒪 = ℤ[β]`,
`d = [ℚ(β) : ℚ]` and `Tr` the field trace from `ℚ(β)`. Here `ℚ(β)` is the intermediate field
`ℚ⟮β⟯ ⊆ ℝ` (`Fld β`), `gen β` is `β` in it, and the conjugates of `β` are the images of
`gen β` under the `ℚ`-embeddings `ℚ(β) → ℂ`. The real embedding is `realEmb`; for a Pisot
number every other embedding maps `β` into the open unit disk (`norm_emb_gen_lt_one`).
The trace is the sum over the embeddings (`trace_eq_sum`), and algebraic integers of `ℚ(β)`
with bounded conjugates form a finite set (`finite_integral_bounded`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Polynomial IntermediateField

/-- A Pisot number: a real algebraic integer `β > 1` whose other conjugates lie strictly
inside the unit disk (integers `≥ 2` included). Same definition as
`GelfondSarnak.Morphic.IsPisot`. -/
def IsPisot (β : ℝ) : Prop :=
  IsIntegral ℤ β ∧ 1 < β ∧
    ∀ z : ℂ, Polynomial.aeval z (minpoly ℤ β) = 0 → z ≠ (β : ℂ) → ‖z‖ < 1

/-- The field `ℚ(β) ⊆ ℝ`. -/
abbrev Fld (β : ℝ) : Type := ↥(IntermediateField.adjoin ℚ ({β} : Set ℝ))

/-- `β` as an element of `ℚ(β)`. -/
noncomputable def gen (β : ℝ) : Fld β := IntermediateField.AdjoinSimple.gen ℚ β

@[simp] theorem coe_gen (β : ℝ) : ((gen β : Fld β) : ℝ) = β := rfl

/-- The `ℚ`-embeddings of `ℚ(β)` into `ℂ`. -/
abbrev Emb (β : ℝ) : Type := Fld β →ₐ[ℚ] ℂ

/-- The real embedding `ℚ(β) ⊆ ℝ ⊆ ℂ`. -/
noncomputable def realEmb (β : ℝ) : Emb β :=
  ((Complex.ofRealAm).restrictScalars ℚ).comp (IntermediateField.val _)

@[simp] theorem realEmb_apply (β : ℝ) (x : Fld β) : realEmb β x = ((x : ℝ) : ℂ) := rfl

section Integral

variable {β : ℝ} [hβ : Fact (IsIntegral ℤ β)]

theorem isIntegral_rat : IsIntegral ℚ β := hβ.out.tower_top

instance : FiniteDimensional ℚ (Fld β) := IntermediateField.adjoin.finiteDimensional isIntegral_rat

instance : NumberField (Fld β) := ⟨⟩

theorem isIntegral_gen : IsIntegral ℤ (gen β) := by
  have h := hβ.out
  rw [← coe_gen β] at h
  exact (isIntegral_algHom_iff ((IntermediateField.val _).restrictScalars ℤ)
    Subtype.val_injective).mp h

omit hβ in
/-- `β` is a root of its minimal polynomial over `ℤ` inside `ℚ(β)`. -/
theorem aeval_gen_minpoly : Polynomial.aeval (gen β) (minpoly ℤ β) = 0 := by
  apply Subtype.val_injective
  have h1 := Polynomial.aeval_algHom_apply ((IntermediateField.val
    (IntermediateField.adjoin ℚ ({β} : Set ℝ))).restrictScalars ℤ) (gen β) (minpoly ℤ β)
  simp only [AlgHom.coe_restrictScalars', IntermediateField.coe_val] at h1
  rw [coe_gen, minpoly.aeval] at h1
  simpa using h1.symm

omit hβ in
/-- Every conjugate `ψ(β)` is a root of the minimal polynomial. -/
theorem aeval_emb_gen (ψ : Emb β) : Polynomial.aeval (ψ (gen β)) (minpoly ℤ β) = 0 := by
  have h1 := Polynomial.aeval_algHom_apply (ψ.restrictScalars ℤ) (gen β) (minpoly ℤ β)
  rw [AlgHom.coe_restrictScalars', aeval_gen_minpoly, map_zero] at h1
  exact h1

omit hβ in
/-- An embedding with `ψ(β) = β` is the real embedding. -/
theorem eq_realEmb_of_gen (ψ : Emb β) (h : ψ (gen β) = (β : ℂ)) : ψ = realEmb β := by
  apply IntermediateField.adjoin_algHom_ext
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact h

omit hβ in
/-- For a Pisot number, every embedding other than the real one maps `β` into the open unit
disk. -/
theorem norm_emb_gen_lt_one (hP : IsPisot β) (ψ : Emb β) (hψ : ψ ≠ realEmb β) :
    ‖ψ (gen β)‖ < 1 :=
  hP.2.2 _ (aeval_emb_gen ψ) fun h => hψ (eq_realEmb_of_gen ψ h)

/-- The trace is the sum of the conjugates. -/
theorem trace_eq_sum (x : Fld β) :
    ((Algebra.trace ℚ (Fld β) x : ℚ) : ℂ) = ∑ ψ : Emb β, ψ x := by
  rw [← trace_eq_sum_embeddings (E := ℂ) (K := ℚ) (L := Fld β) (x := x)]
  simp

open Classical in
/-- The trace, split into the real conjugate and the others. -/
theorem trace_eq_real_add (x : Fld β) :
    ((Algebra.trace ℚ (Fld β) x : ℚ) : ℂ) =
      ((x : ℝ) : ℂ) + ∑ ψ ∈ Finset.univ.erase (realEmb β), ψ x := by
  rw [trace_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (realEmb β)), realEmb_apply]

/-- Algebraic integers of `ℚ(β)` with bounded conjugates form a finite set. -/
theorem finite_integral_bounded (R : ℝ) :
    {x : Fld β | IsIntegral ℤ x ∧ ∀ ψ : Emb β, ‖ψ x‖ ≤ R}.Finite := by
  refine (NumberField.Embeddings.finite_of_norm_le (Fld β) ℂ R).subset ?_
  rintro x ⟨hx, hb⟩
  exact ⟨hx, fun φ => by simpa using hb φ.toRatAlgHom⟩

/-- Every element of `ℚ(β)` has a nonzero integer multiple that is an algebraic integer. -/
theorem exists_integral_multiple (x : Fld β) : ∃ D : ℤ, D ≠ 0 ∧ IsIntegral ℤ ((D : Fld β) * x) := by
  have hx : IsAlgebraic ℚ x := (Algebra.IsIntegral.isIntegral (R := ℚ) x).isAlgebraic
  have hxZ : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ (Fld β)).mpr hx
  obtain ⟨D, hD, hint⟩ := hxZ.exists_integral_multiple
  exact ⟨D, hD, by simpa [zsmul_eq_mul] using hint⟩

end Integral

end GelfondSarnak.Pisot
