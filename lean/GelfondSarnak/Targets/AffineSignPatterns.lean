module

public import GelfondSarnak.Foundation.Tactics
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic

@[expose] public section

/-! # Actual ternary sign patterns of real affine forms

All signs, including exact zero signs, are retained. Patterns are the
literal finite family attained by a point of the real coordinate space.
Their sign cells are convex.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Targets

/-- A real affine form with its actual constant and coordinate coefficients. -/
structure RealAffineForm (ι : Type*) where
  constant : ℝ
  coefficient : ι → ℝ

/-- Evaluation in the actual finite real coordinate space. -/
def RealAffineForm.eval {ι : Type*} [Fintype ι] (form : RealAffineForm ι)
    (x : ι → ℝ) : ℝ := form.constant + ∑ i, form.coefficient i * x i

/-- Paper: b:cons-few-words.
An actual affine form preserves the literal affine combination of points. -/
theorem RealAffineForm.eval_combination {ι : Type*} [Fintype ι]
    (form : RealAffineForm ι) (x y : ι → ℝ) (t : ℝ) :
    form.eval (fun i => (1 - t) * x i + t * y i) =
      (1 - t) * form.eval x + t * form.eval y := by
  have hsum : (∑ i, form.coefficient i * ((1 - t) * x i + t * y i)) =
      (1 - t) * (∑ i, form.coefficient i * x i) + t * (∑ i, form.coefficient i * y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold RealAffineForm.eval
  rw [hsum]
  ring

/-- The three actual signs, with exact zeros separate from strict inequalities. -/
inductive AffineSign where
  | negative
  | zero
  | positive
  deriving DecidableEq

instance : Fintype AffineSign where
  elems := {.negative, .zero, .positive}
  complete := by intro sign; cases sign <;> simp

/-- The actual ternary sign of a real value. -/
def affineSign (value : ℝ) : AffineSign :=
  if value < 0 then .negative else if value = 0 then .zero else .positive

/-- Paper: b:cons-few-words.
The actual sign alphabet has exactly three members. -/
theorem affineSign_card : Fintype.card AffineSign = 3 := by decide

/-- Paper: b:cons-few-words.
The negative sign records the actual strict negative half-space. -/
@[simp] theorem affineSign_eq_negative_iff (value : ℝ) :
    affineSign value = .negative ↔ value < 0 := by
  unfold affineSign
  split_ifs <;> simp_all <;> linarith

/-- Paper: b:cons-few-words.
The zero sign records the actual hyperplane, including all its points. -/
@[simp] theorem affineSign_eq_zero_iff (value : ℝ) :
    affineSign value = .zero ↔ value = 0 := by
  unfold affineSign
  split_ifs <;> simp_all <;> linarith

/-- Paper: b:cons-few-words.
The positive sign records the actual strict positive half-space. -/
@[simp] theorem affineSign_eq_positive_iff (value : ℝ) :
    affineSign value = .positive ↔ 0 < value := by
  unfold affineSign
  split_ifs with h1 h2
  · simp; linarith
  · simp; linarith
  · simp [lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)]

/-- Paper: b:cons-few-words.
Two values with the same actual sign retain it throughout their segment. -/
theorem affineSign_combination {a b t : ℝ} {sign : AffineSign}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : affineSign a = sign) (hb : affineSign b = sign) :
    affineSign ((1 - t) * a + t * b) = sign := by
  cases sign with
  | negative =>
      apply (affineSign_eq_negative_iff _).mpr
      have ha' := (affineSign_eq_negative_iff a).mp ha
      have hb' := (affineSign_eq_negative_iff b).mp hb
      by_cases ht : t = 1
      · simpa only [ht, sub_self, zero_mul, one_mul, zero_add] using hb'
      · exact add_neg_of_neg_of_nonpos
          (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne ht1 ht)) ha')
          (mul_nonpos_of_nonneg_of_nonpos ht0 hb'.le)
  | zero =>
      have ha' := (affineSign_eq_zero_iff a).mp ha
      have hb' := (affineSign_eq_zero_iff b).mp hb
      apply (affineSign_eq_zero_iff _).mpr
      simp only [ha', hb', mul_zero, add_zero]
  | positive =>
      apply (affineSign_eq_positive_iff _).mpr
      have ha' := (affineSign_eq_positive_iff a).mp ha
      have hb' := (affineSign_eq_positive_iff b).mp hb
      by_cases ht : t = 1
      · simpa only [ht, sub_self, zero_mul, one_mul, zero_add] using hb'
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ht)) ha') (mul_nonneg ht0 hb'.le)

/-- The actual real cell attaining a prescribed complete sign pattern. -/
def affineSignCell {ι Row : Type*} [Fintype ι]
    (forms : Row → RealAffineForm ι) (pattern : Row → AffineSign) : Set (ι → ℝ) :=
  {x | ∀ row, affineSign ((forms row).eval x) = pattern row}

/-- Paper: b:cons-few-words.
Every actual sign cell is closed under its literal convex combinations. -/
theorem affineSignCell_combination {ι Row : Type*} [Fintype ι]
    (forms : Row → RealAffineForm ι) (pattern : Row → AffineSign)
    {x y : ι → ℝ} (hx : x ∈ affineSignCell forms pattern) (hy : y ∈ affineSignCell forms pattern)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun i => (1 - t) * x i + t * y i) ∈ affineSignCell forms pattern := by
  intro row
  rw [RealAffineForm.eval_combination]
  exact affineSign_combination ht0 ht1 (hx row) (hy row)

/-- Paper: b:cons-few-words.
Actual ternary sign cells are convex, including lower-dimensional zero faces. -/
theorem affineSignCell_convex {ι Row : Type*} [Fintype ι]
    (forms : Row → RealAffineForm ι) (pattern : Row → AffineSign) :
    Convex ℝ (affineSignCell forms pattern) := by
  intro x hx y hy a b ha hb hab
  have ha' : a = 1 - b := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hpoint := affineSignCell_combination forms pattern hx hy hb hb1
  change (fun i => a * x i + b * y i) ∈ affineSignCell forms pattern
  simpa only [ha'] using hpoint

/-- The finite family of sign patterns actually attained by a real point. -/
def affineSignPatterns {ι Row : Type*} [Fintype ι] [Fintype Row]
    (forms : Row → RealAffineForm ι) : Finset (Row → AffineSign) :=
  Finset.univ.filter (fun pattern => ∃ x : ι → ℝ, x ∈ affineSignCell forms pattern)

/-- The actual prefix patterns attained on the last form's zero hyperplane. -/
def affineSignPatternsOnZero {ι Row : Type*} [Fintype ι] [Fintype Row]
    (forms : Row → RealAffineForm ι) (last : RealAffineForm ι) : Finset (Row → AffineSign) :=
  Finset.univ.filter (fun pattern => ∃ x : ι → ℝ,
    last.eval x = 0 ∧ x ∈ affineSignCell forms pattern)

/-- Paper: b:cons-few-words.
Membership is exactly realization by an actual point, with no genericity condition. -/
@[simp] theorem mem_affineSignPatterns {ι Row : Type*} [Fintype ι] [Fintype Row]
    (forms : Row → RealAffineForm ι) (pattern : Row → AffineSign) :
    pattern ∈ affineSignPatterns forms ↔ ∃ x : ι → ℝ, x ∈ affineSignCell forms pattern := by
  simp only [affineSignPatterns, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Paper: b:cons-few-words.
Restricted patterns have an actual witness on the exact zero hyperplane. -/
@[simp] theorem mem_affineSignPatternsOnZero {ι Row : Type*} [Fintype ι] [Fintype Row]
    (forms : Row → RealAffineForm ι) (last : RealAffineForm ι) (pattern : Row → AffineSign) :
    pattern ∈ affineSignPatternsOnZero forms last ↔
      ∃ x : ι → ℝ, last.eval x = 0 ∧ x ∈ affineSignCell forms pattern := by
  simp only [affineSignPatternsOnZero, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Paper: b:cons-few-words.
Restriction to the zero hyperplane introduces no new prefix sign pattern. -/
theorem affineSignPatternsOnZero_subset {ι Row : Type*} [Fintype ι] [Fintype Row]
    (forms : Row → RealAffineForm ι) (last : RealAffineForm ι) :
    affineSignPatternsOnZero forms last ⊆ affineSignPatterns forms := by
  intro pattern hpattern
  obtain ⟨x, _, hx⟩ := (mem_affineSignPatternsOnZero forms last pattern).mp hpattern
  exact (mem_affineSignPatterns forms pattern).mpr ⟨x, hx⟩

/-- Adding the actual last affine form, without changing any prefix form. -/
def affineAppendForms {ι Row : Type*} (forms : Row → RealAffineForm ι)
    (last : RealAffineForm ι) : Option Row → RealAffineForm ι
  | none => last
  | some row => forms row

end GelfondSarnak.Targets
