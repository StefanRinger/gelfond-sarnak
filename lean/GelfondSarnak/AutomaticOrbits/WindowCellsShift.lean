import GelfondSarnak.Targets.Local
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Additive per-base constants preserve the four local tests

Paper, §`b:rational-models`, table row "(ii) Lower form": "The additive `b_a` cancels in the
increment." The same observation covers the other tests: the root tests read only the leading
coefficients and the return modulus, the slope tests only the slopes and the data masses, and the
offset tests only differences between labels of the reference base (all retained labels share the
reference base by `LocalFixed.retained_group_base`).

`cmpShiftData data shift` adds the real constant `shift index a` to every model polynomial of a
label in base `a` at data point `index`. `localHypotheses_cmpShiftData` shows that the four local
hypotheses of `Targets.LocalHypotheses` survive unchanged, with the same slopes.

This file belongs to the shared multi-base cell files `AutomaticOrbits/WindowCells*.lean`.
-/

set_option autoImplicit false

noncomputable section
open Classical Polynomial
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Targets

/-- Adding a constant to a polynomial of positive degree keeps its leading coefficient. -/
theorem cmp_leadingCoeff_add_C {p : Polynomial ℝ} (hp : 1 ≤ p.natDegree) (c : ℝ) :
    (p + C c).leadingCoeff = p.leadingCoeff := by
  apply leadingCoeff_add_of_degree_lt'
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hp
    omega
  rw [degree_eq_natDegree hp0]
  exact (degree_C_lt).trans_le (by exact_mod_cast hp)

/-- The model datum with the constant `shift a` added to every polynomial of a label in base `a`.
Leading coefficients, step, return modulus and twist are unchanged. -/
def cmpShiftDatum {shape : LocalShape} (datum : LocalDatum shape)
    (shift : Fin shape.baseCount → ℝ) : LocalDatum shape where
  polynomial label := datum.polynomial label + C (shift label.2.1)
  exactDegree label := by
    rw [natDegree_add_C]
    exact datum.exactDegree label
  leading := datum.leading
  leading_eq label := by
    rw [cmp_leadingCoeff_add_C ((shape.degree_pos).trans_eq (datum.exactDegree label).symm)]
    exact datum.leading_eq label
  step := datum.step
  step_pos := datum.step_pos
  returnModulus := datum.returnModulus
  returnModulus_pos := datum.returnModulus_pos
  twist := datum.twist
  twistDegree_le := datum.twistDegree_le

@[simp] theorem cmpShiftDatum_eval {shape : LocalShape} (datum : LocalDatum shape)
    (shift : Fin shape.baseCount → ℝ) (label : LocalLabel shape) (z : ℝ) :
    ((cmpShiftDatum datum shift).polynomial label).eval z =
      (datum.polynomial label).eval z + shift label.2.1 := by
  simp only [cmpShiftDatum, eval_add, eval_C]

/-- The data measure with per-point, per-base additive constants. The masses are unchanged. -/
def cmpShiftData {shape : LocalShape} {count : ℕ} (data : LocalData shape count)
    (shift : Fin count → Fin shape.baseCount → ℝ) : LocalData shape count where
  mass := data.mass
  mass_nonneg := data.mass_nonneg
  datum index := cmpShiftDatum (data.datum index) (shift index)

/-- Paper: §`b:rational-models`, test table. Per-base additive constants preserve the root
tests, the affine form with the same slopes and remainders, the slope tests and the offset tests.
-/
theorem localHypotheses_cmpShiftData {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon N : ℝ} (grid : LocalGrid fixed epsilon N) {count : ℕ}
    (data : LocalData shape count) (shift : Fin count → Fin shape.baseCount → ℝ)
    (h : LocalHypotheses grid data) : LocalHypotheses grid (cmpShiftData data shift) := by
  obtain ⟨hmass, hroot, ⟨slopes, haffine, hslope⟩, hoffset⟩ := h
  refine ⟨hmass, hroot, ⟨slopes, ?_, hslope⟩, ?_⟩
  · intro index hpos x
    obtain ⟨hret, hform⟩ := haffine index hpos x
    refine ⟨hret, ?_⟩
    intro z hz hmod label
    obtain ⟨remainder, hdeg, hid, hsmall⟩ := hform z hz hmod label
    refine ⟨remainder, hdeg, ?_, hsmall⟩
    intro t ht
    obtain ⟨multiple, hmult⟩ := hid t ht
    refine ⟨multiple, ?_⟩
    change ((cmpShiftDatum (data.datum index) (shift index)).polynomial label).eval
        ((z : ℝ) + ((data.datum index).step : ℝ) * (t : ℝ)) =
      ((cmpShiftDatum (data.datum index) (shift index)).polynomial label).eval (z : ℝ) +
        slopes index x label * (t : ℝ) + remainder.eval (t : ℝ) +
        (multiple : ℝ) * (grid.commonModulus : ℝ)
    rw [cmpShiftDatum_eval, cmpShiftDatum_eval, hmult]
    ring
  · intro label hlabel hne arc
    have hbase : label.2.1 = fixed.reference.2.1 := (fixed.retained_group_base label hlabel).2
    have heq : localOffsetMass grid (cmpShiftData data shift) label arc =
        localOffsetMass grid data label arc := by
      simp only [localOffsetMass, cmpShiftData, cmpShiftDatum_eval, hbase,
        add_sub_add_right_eq_sub]
    rw [heq]
    exact hoffset label hlabel hne arc

end GelfondSarnak.AutomaticOrbits
