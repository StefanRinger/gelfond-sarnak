import GelfondSarnak.AutomaticOrbits.DilationTwoCells
import GelfondSarnak.AutomaticOrbits.DilationTwoBound

/-!
# Two-readout local models and their substitutions

Paper, `appendices/integer-fixed.tex`, "A pure power plus a constant" and "For `s = 1`": one
model `U` common to the two dilations; at each window the two actual readouts have arguments
`c U(z)/Q_a^h + (C+b_a)/Q_a^h` and `d U(z)/Q_a^h + (C+b_a)/Q_a^h`; the reference at the selected
height is the `c` factor. "We verify first the tests for the model".

* `DilTwoLocalModel`: a verified two-readout configuration with its integer sample points, the
  model equation `U`, the constants of the two readouts, the twist, and a translation estimate
  for every sequence bounded by one (the two-readout analogue of `CmpModel`).
* `dilTwoPeriodicValue`: the periodically extended twisted product of the `c`-rows and the
  `d`-rows of all labels.
* `dilTwoAutomaticSubstitution`: the substitution of a model, by the boundary-state expansions of
  `DilationTwoCells` (the `c`-factor with the centred entry at the selected height, the
  `d`-factor with ordinary cells and its terminal rows of any kind), and
  `dilTwoSubstitutionMean_automatic`, its mean.
* `dilTwo_eventually_retained_terms`: the retained two-readout test of every term from the
  `b:two-slopes` (`dilTwoRetained_automaton`).
* The scalar analogue: `dilTwoScalarPeriodicValue`, `dilTwoScalarSubstitution`,
  `dilTwoSubstitutionMean_scalar`.
-/

set_option autoImplicit false

noncomputable section
open Classical Filter
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata Targets Local Parameters Transfer

/-- A verified two-readout configuration with integer sample points, the common model `U`, the
constants added before the digit extraction, the twist phase, and a translation estimate for the
source functional, valid for every sequence bounded by one. -/
structure DilTwoLocalModel (template : DilTwoTemplate) (X scalePower : ℝ) (model : ℤ → ℝ)
    (shiftC shiftD : LocalLabel template.shape → ℝ) (phase : ℤ → ℝ)
    (source : (ℤ → ℂ) → ℂ) (error : ℝ) where
  configuration : DilTwoConfiguration template X scalePower
  shiftC_eq : ∀ index, configuration.shiftC index = shiftC
  shiftD_eq : ∀ index, configuration.shiftD index = shiftD
  point : Fin configuration.count → Fin (localOuterLength configuration.scale) →
    Fin (localInnerLength template.fixed template.epsilon configuration.scale) → ℤ
  model_eq : ∀ index x t label,
    ((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ)) =
      model (point index x t)
  twist_eq : ∀ index x t,
    (configuration.data.datum index).twist.eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ)) =
      phase (point index x t)
  translation : ∀ G : ℤ → ℂ, (∀ n, ‖G n‖ ≤ 1) →
    ‖source G - ∑ index, (configuration.data.mass index : ℂ) *
      ((∑ x : Fin (localOuterLength configuration.scale),
        ∑ t : Fin (localInnerLength template.fixed template.epsilon configuration.scale),
          G (point index x t)) /
        ((localOuterLength configuration.scale : ℂ) *
          (localInnerLength template.fixed template.epsilon configuration.scale : ℂ)))‖ ≤ error

/-- A two-readout retained test transports along an equality of the base. -/
theorem dilTwoRetainedTest_congr_base {q q' ℓ c d : ℕ} (h : q = q') (hq : 2 ≤ q) (hq' : 2 ≤ q')
    {cellC cellD : ℕ → ℂ} {cubeCap copyCap : ℕ} {zeta constant : ℝ}
    (htest : DilTwoRetainedTest q ℓ c d hq cellC cellD cubeCap copyCap zeta constant) :
    DilTwoRetainedTest q' ℓ c d hq' cellC cellD cubeCap copyCap zeta constant := by
  subst h
  exact htest

variable {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
  {S : Fin t → Type} [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
  {M : ∀ a, Automaton (q a) (S a)} (F : ∀ a, ResetFrame (M a))

/-- The periodically extended twisted two-readout product at an integer point: the twist phase,
the product over all labels of the `c`-rows at `c U + shiftC` and of the `d`-rows at
`d U + shiftD`, each reduced modulo the full window range of its base. -/
def dilTwoPeriodicValue {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
    (mach : Fin shape.baseCount → Fin t) (o : ∀ a, S a → ℂ)
    (kindC kindD : LocalLabel shape → ComparisonRowKind) (parityC parityD : LocalLabel shape → ℕ)
    (c d : ℕ) (model : ℤ → ℝ) (shiftC shiftD : LocalLabel shape → ℝ) (phase : ℤ → ℝ) (w : ℤ) :
    ℂ :=
  e (phase w) *
    ((∏ label : LocalLabel shape, conjugatePow (parityC label)
      (cmpRow hq F o (mach label.2.1) (kindC label)
        (cmpPeriodicNat (localBaseRadix fixed epsilon N label.2.1)
          (localUpperHeight fixed epsilon N label.2.1) ((c : ℝ) * model w + shiftC label)))) *
    (∏ label : LocalLabel shape, conjugatePow (parityD label)
      (cmpRow hq F o (mach label.2.1) (kindD label)
        (cmpPeriodicNat (localBaseRadix fixed epsilon N label.2.1)
          (localUpperHeight fixed epsilon N label.2.1) ((d : ℝ) * model w + shiftD label)))))

theorem norm_dilTwoPeriodicValue_le {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (mach : Fin shape.baseCount → Fin t) (o : ∀ a, S a → ℂ)
    (ho : ∀ a s, ‖o a s‖ ≤ 1) (kindC kindD : LocalLabel shape → ComparisonRowKind)
    (parityC parityD : LocalLabel shape → ℕ) (c d : ℕ) (model : ℤ → ℝ)
    (shiftC shiftD : LocalLabel shape → ℝ) (phase : ℤ → ℝ) (w : ℤ) :
    ‖dilTwoPeriodicValue hq F fixed epsilon N mach o kindC kindD parityC parityD c d model
      shiftC shiftD phase w‖ ≤ 1 := by
  rw [dilTwoPeriodicValue, norm_mul, norm_e, one_mul, norm_mul, norm_prod, norm_prod]
  have h1 : (∏ label : LocalLabel shape, ‖conjugatePow (parityC label)
      (cmpRow hq F o (mach label.2.1) (kindC label)
        (cmpPeriodicNat (localBaseRadix fixed epsilon N label.2.1)
          (localUpperHeight fixed epsilon N label.2.1) ((c : ℝ) * model w + shiftC label)))‖) ≤
      1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun label _ => by
      rw [norm_conjugatePow]; exact norm_cmpRow_le hq F o ho _ _ _)
  have h2 : (∏ label : LocalLabel shape, ‖conjugatePow (parityD label)
      (cmpRow hq F o (mach label.2.1) (kindD label)
        (cmpPeriodicNat (localBaseRadix fixed epsilon N label.2.1)
          (localUpperHeight fixed epsilon N label.2.1) ((d : ℝ) * model w + shiftD label)))‖) ≤
      1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun label _ => by
      rw [norm_conjugatePow]; exact norm_cmpRow_le hq F o ho _ _ _)
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- A two-readout substitution from an exact finite expansion indexed by an arbitrary finite
type of terms with coefficients of modulus at most one. -/
def dilTwoSubstitutionOfExpansion {template : DilTwoTemplate} {X scalePower : ℝ}
    (configuration : DilTwoConfiguration template X scalePower) (c d : ℕ)
    (Term : Type) [Fintype Term] (termCap : ℕ) (hcap : Fintype.card Term ≤ termCap)
    (coefficientBound : ℝ) (hcoefficient : (termCap : ℝ) ≤ coefficientBound) (zeta constant : ℝ)
    (tableC tableD : Term → OriginalWindowIndex template.shape → ℕ → ℂ)
    (hbounded : ∀ term j v, ‖tableC term j v‖ ≤ 1 ∧ ‖tableD term j v‖ ≤ 1)
    (coefficient : Term → Fin configuration.count → ℂ)
    (hcoeff : ∀ term index, ‖coefficient term index‖ ≤ 1)
    (translated : Fin configuration.count → Fin (localOuterLength configuration.scale) →
      Fin (localInnerLength template.fixed template.epsilon configuration.scale) → ℂ)
    (hexpansion : ∀ index x t, translated index x t =
      ∑ term, coefficient term index *
        (e ((configuration.data.datum index).twist.eval
          ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ))) *
        dilTwoWindowProduct template.fixed template.epsilon configuration.scale c d
          (tableC term) (tableD term) (configuration.data.datum index)
          (configuration.shiftC index) (configuration.shiftD index) x.val t.val))
    (hretained : ∀ term,
      DilTwoRetainedTest (template.shape.base template.fixed.reference.2.1)
        (dilTwoRadixExponent template.fixed template.epsilon configuration.scale) c d
        (template.shape.base_ge_two template.fixed.reference.2.1)
        (tableC term ⟨template.fixed.reference, configuration.grid.retainedHeight⟩)
        (tableD term ⟨template.fixed.reference, configuration.grid.retainedHeight⟩)
        template.cubeCap template.copyCap zeta constant) :
    DilTwoSubstitution configuration c d termCap coefficientBound zeta constant where
  termCount := Fintype.card Term
  termCount_le := hcap
  tableC term := tableC ((Fintype.equivFin Term).symm term)
  tableD term := tableD ((Fintype.equivFin Term).symm term)
  table_bounded term j v _ := hbounded _ j v
  coefficient term := coefficient ((Fintype.equivFin Term).symm term)
  coefficient_mass index := by
    calc
      _ ≤ ∑ _term : Fin (Fintype.card Term), (1 : ℝ) :=
        Finset.sum_le_sum fun term _ => hcoeff _ index
      _ = (Fintype.card Term : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ (termCap : ℝ) := by exact_mod_cast hcap
      _ ≤ coefficientBound := hcoefficient
  translated := translated
  exact_expansion index x t := by
    rw [hexpansion index x t, ← Equiv.sum_comp (Fintype.equivFin Term).symm]
  retained term := hretained _

/-- Paper: "Thus the full product is exact, since the fixed constant is added before the digit
extraction. The reference at the selected height is the `c` factor." At every sample point of a
two-readout model, the periodically extended product is the finite sum over pairs of boundary
arrays of the products of the terminal coefficients times the two-readout window product of the
cell tables. -/
theorem dilTwoPeriodicValue_expansion {template : DilTwoTemplate} {X scalePower : ℝ}
    {model : ℤ → ℝ} {shiftC shiftD : LocalLabel template.shape → ℝ} {phase : ℤ → ℝ}
    {source : (ℤ → ℂ) → ℂ} {error : ℝ}
    (lm : DilTwoLocalModel template X scalePower model shiftC shiftD phase source error)
    (mach : Fin template.shape.baseCount → Fin t)
    (hbase : ∀ a, template.shape.base a = q (mach a)) (o : ∀ a, S a → ℂ)
    (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s)
    (kindC kindD : LocalLabel template.shape → ComparisonRowKind)
    (hkind : kindC template.fixed.reference = .balanced)
    (parityC parityD : LocalLabel template.shape → ℕ) (c d : ℕ) (lowerCount higherCount : ℕ)
    (hsel : localUpperHeight template.fixed template.epsilon lm.configuration.scale
      template.fixed.reference.2.1 = lowerCount + (higherCount + 1))
    (index : Fin lm.configuration.count) (x : Fin (localOuterLength lm.configuration.scale))
    (t : Fin (localInnerLength template.fixed template.epsilon lm.configuration.scale)) :
    dilTwoPeriodicValue hq F template.fixed template.epsilon lm.configuration.scale mach o kindC
        kindD parityC parityD c d model shiftC shiftD phase (lm.point index x t) =
      ∑ term : DilCTerm (M := M) template.fixed template.epsilon lm.configuration.scale mach
          lowerCount higherCount × DilDTerm (M := M) template.fixed template.epsilon
            lm.configuration.scale mach,
        (dilCCoefficient hq F template.fixed template.epsilon lm.configuration.scale mach o kindC
            parityC term.1 *
          dilDCoefficient hq F template.fixed template.epsilon lm.configuration.scale mach o
            kindD parityD term.2) *
        (e ((lm.configuration.data.datum index).twist.eval
          ((x.val : ℝ) + ((lm.configuration.data.datum index).step : ℝ) * (t.val : ℝ))) *
        dilTwoWindowProduct template.fixed template.epsilon lm.configuration.scale c d
          (fun j => dilCTable hq F template.fixed template.epsilon lm.configuration.scale mach
            term.1 j.1 j.2)
          (fun j => dilDTable hq F template.fixed template.epsilon lm.configuration.scale mach
            term.2 j.1 j.2)
          (lm.configuration.data.datum index) (lm.configuration.shiftC index)
          (lm.configuration.shiftD index) x.val t.val) := by
  unfold dilTwoPeriodicValue
  rw [dil_c_periodic_rowProduct_eq_expansion hq F template.fixed template.epsilon
    lm.configuration.scale mach o hzero hbase kindC hkind parityC lowerCount higherCount hsel
    (fun label => (c : ℝ) * model (lm.point index x t) + shiftC label),
    dil_d_periodic_rowProduct_eq_expansion hq F template.fixed template.epsilon
    lm.configuration.scale mach o hzero hbase kindD parityD
    (fun label => (d : ℝ) * model (lm.point index x t) + shiftD label),
    ← lm.twist_eq index x t, Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro term _
  have hwin : dilTwoWindowProduct template.fixed template.epsilon lm.configuration.scale c d
      (fun j => dilCTable hq F template.fixed template.epsilon lm.configuration.scale mach
        term.1 j.1 j.2)
      (fun j => dilDTable hq F template.fixed template.epsilon lm.configuration.scale mach
        term.2 j.1 j.2)
      (lm.configuration.data.datum index) (lm.configuration.shiftC index)
      (lm.configuration.shiftD index) x.val t.val =
    (∏ label : LocalLabel template.shape,
      ∏ height ∈ Finset.Icc 1 (localUpperHeight template.fixed template.epsilon
        lm.configuration.scale label.2.1),
        windowCellValue (localBaseRadix template.fixed template.epsilon lm.configuration.scale
          label.2.1)
          (dilCTable hq F template.fixed template.epsilon lm.configuration.scale mach
            term.1 label height)
          (((c : ℝ) * model (lm.point index x t) + shiftC label) /
            (localBaseRadix template.fixed template.epsilon lm.configuration.scale
              label.2.1 : ℝ) ^ height)) *
    (∏ label : LocalLabel template.shape,
      ∏ height ∈ Finset.Icc 1 (localUpperHeight template.fixed template.epsilon
        lm.configuration.scale label.2.1),
        windowCellValue (localBaseRadix template.fixed template.epsilon lm.configuration.scale
          label.2.1)
          (dilDTable hq F template.fixed template.epsilon lm.configuration.scale mach
            term.2 label height)
          (((d : ℝ) * model (lm.point index x t) + shiftD label) /
            (localBaseRadix template.fixed template.epsilon lm.configuration.scale
              label.2.1 : ℝ) ^ height)) := by
    unfold dilTwoWindowProduct
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro label _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro height _
    rw [lm.model_eq index x t label, lm.shiftC_eq index, lm.shiftD_eq index]
  rw [hwin]
  ring

/-- The automatic substitution of a two-readout model: one term per pair of boundary arrays, the
products of the terminal coefficients, the periodically extended product as the translated
value. The retained test of every term is an input (supplied by
`dilTwo_eventually_retained_terms`). -/
def dilTwoAutomaticSubstitution {template : DilTwoTemplate} {X scalePower : ℝ}
    {model : ℤ → ℝ} {shiftC shiftD : LocalLabel template.shape → ℝ} {phase : ℤ → ℝ}
    {source : (ℤ → ℂ) → ℂ} {error : ℝ}
    (lm : DilTwoLocalModel template X scalePower model shiftC shiftD phase source error)
    (mach : Fin template.shape.baseCount → Fin t)
    (hbase : ∀ a, template.shape.base a = q (mach a)) (o : ∀ a, S a → ℂ)
    (ho : ∀ a s, ‖o a s‖ ≤ 1) (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s)
    (kindC kindD : LocalLabel template.shape → ComparisonRowKind)
    (hkind : kindC template.fixed.reference = .balanced)
    (parityC parityD : LocalLabel template.shape → ℕ) (c d : ℕ) (lowerCount higherCount : ℕ)
    (hsel : localUpperHeight template.fixed template.epsilon lm.configuration.scale
      template.fixed.reference.2.1 = lowerCount + (higherCount + 1))
    (termCap : ℕ)
    (hcap : Fintype.card (DilCTerm (M := M) template.fixed template.epsilon
      lm.configuration.scale mach lowerCount higherCount × DilDTerm (M := M) template.fixed
        template.epsilon lm.configuration.scale mach) ≤ termCap)
    (coefficientBound : ℝ) (hcoefficient : (termCap : ℝ) ≤ coefficientBound)
    (zeta constant : ℝ)
    (hretained : ∀ term : DilCTerm (M := M) template.fixed template.epsilon
        lm.configuration.scale mach lowerCount higherCount × DilDTerm (M := M) template.fixed
          template.epsilon lm.configuration.scale mach,
      DilTwoRetainedTest (template.shape.base template.fixed.reference.2.1)
        (dilTwoRadixExponent template.fixed template.epsilon lm.configuration.scale) c d
        (template.shape.base_ge_two template.fixed.reference.2.1)
        (dilCTable hq F template.fixed template.epsilon lm.configuration.scale mach term.1
          template.fixed.reference lm.configuration.grid.retainedHeight)
        (dilDTable hq F template.fixed template.epsilon lm.configuration.scale mach term.2
          template.fixed.reference lm.configuration.grid.retainedHeight)
        template.cubeCap template.copyCap zeta constant) :
    DilTwoSubstitution lm.configuration c d termCap coefficientBound zeta constant :=
  dilTwoSubstitutionOfExpansion lm.configuration c d
    (DilCTerm (M := M) template.fixed template.epsilon lm.configuration.scale mach lowerCount
      higherCount × DilDTerm (M := M) template.fixed template.epsilon lm.configuration.scale mach)
    termCap hcap coefficientBound hcoefficient zeta constant
    (fun term j => dilCTable hq F template.fixed template.epsilon lm.configuration.scale mach
      term.1 j.1 j.2)
    (fun term j => dilDTable hq F template.fixed template.epsilon lm.configuration.scale mach
      term.2 j.1 j.2)
    (fun term j v => ⟨norm_dilCTable_le hq F template.fixed template.epsilon _ mach _ j.1 j.2 v,
      norm_dilDTable_le hq F template.fixed template.epsilon _ mach _ j.1 j.2 v⟩)
    (fun term _ => dilCCoefficient hq F template.fixed template.epsilon lm.configuration.scale
        mach o kindC parityC term.1 *
      dilDCoefficient hq F template.fixed template.epsilon lm.configuration.scale mach o kindD
        parityD term.2)
    (fun term _ => by
      rw [norm_mul]
      exact (mul_le_mul (norm_dilCCoefficient_le hq F template.fixed template.epsilon _ mach o
        ho kindC parityC _) (norm_dilDCoefficient_le hq F template.fixed template.epsilon _
          mach o ho kindD parityD _) (norm_nonneg _) zero_le_one).trans (by norm_num))
    (fun index x t => dilTwoPeriodicValue hq F template.fixed template.epsilon
      lm.configuration.scale mach o kindC kindD parityC parityD c d model shiftC shiftD phase
      (lm.point index x t))
    (fun index x t => dilTwoPeriodicValue_expansion hq F lm mach hbase o hzero kindC kindD hkind
      parityC parityD c d lowerCount higherCount hsel index x t)
    hretained

/-- The mean of the automatic two-readout substitution is the model's pair mean of the
periodically extended product. -/
theorem dilTwoSubstitutionMean_automatic {template : DilTwoTemplate} {X scalePower : ℝ}
    {model : ℤ → ℝ} {shiftC shiftD : LocalLabel template.shape → ℝ} {phase : ℤ → ℝ}
    {source : (ℤ → ℂ) → ℂ} {error : ℝ}
    (lm : DilTwoLocalModel template X scalePower model shiftC shiftD phase source error)
    (mach : Fin template.shape.baseCount → Fin t)
    (hbase : ∀ a, template.shape.base a = q (mach a)) (o : ∀ a, S a → ℂ)
    (ho : ∀ a s, ‖o a s‖ ≤ 1) (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s)
    (kindC kindD : LocalLabel template.shape → ComparisonRowKind)
    (hkind : kindC template.fixed.reference = .balanced)
    (parityC parityD : LocalLabel template.shape → ℕ) (c d : ℕ) (lowerCount higherCount : ℕ)
    (hsel : localUpperHeight template.fixed template.epsilon lm.configuration.scale
      template.fixed.reference.2.1 = lowerCount + (higherCount + 1))
    (termCap : ℕ)
    (hcap : Fintype.card (DilCTerm (M := M) template.fixed template.epsilon
      lm.configuration.scale mach lowerCount higherCount × DilDTerm (M := M) template.fixed
        template.epsilon lm.configuration.scale mach) ≤ termCap)
    (coefficientBound : ℝ) (hcoefficient : (termCap : ℝ) ≤ coefficientBound)
    (zeta constant : ℝ)
    (hretained : ∀ term : DilCTerm (M := M) template.fixed template.epsilon
        lm.configuration.scale mach lowerCount higherCount × DilDTerm (M := M) template.fixed
          template.epsilon lm.configuration.scale mach,
      DilTwoRetainedTest (template.shape.base template.fixed.reference.2.1)
        (dilTwoRadixExponent template.fixed template.epsilon lm.configuration.scale) c d
        (template.shape.base_ge_two template.fixed.reference.2.1)
        (dilCTable hq F template.fixed template.epsilon lm.configuration.scale mach term.1
          template.fixed.reference lm.configuration.grid.retainedHeight)
        (dilDTable hq F template.fixed template.epsilon lm.configuration.scale mach term.2
          template.fixed.reference lm.configuration.grid.retainedHeight)
        template.cubeCap template.copyCap zeta constant) :
    ‖source (dilTwoPeriodicValue hq F template.fixed template.epsilon lm.configuration.scale mach
        o kindC kindD parityC parityD c d model shiftC shiftD phase) -
      dilTwoSubstitutionMean (dilTwoAutomaticSubstitution hq F lm mach hbase o ho hzero kindC
        kindD hkind parityC parityD c d lowerCount higherCount hsel termCap hcap
        coefficientBound hcoefficient zeta constant hretained)‖ ≤ error :=
  lm.translation _ (norm_dilTwoPeriodicValue_le hq F template.fixed template.epsilon _ mach o ho
    kindC kindD parityC parityD c d model shiftC shiftD phase)

/-- The reference radix exponent of the base radix at the reference base is the exponent of the
reference radix. -/
theorem dilBaseExponent_reference {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) :
    dilBaseExponent fixed epsilon N fixed.reference.2.1 = dilTwoRadixExponent fixed epsilon N := by
  apply Nat.pow_right_injective (shape.base_ge_two fixed.reference.2.1)
  have h := dil_localBaseRadix_reference fixed epsilon N
  unfold localBaseRadix localRadix at h
  exact h

/-- Paper: "In Lemma `b:z1-cells`, the condition (two-slopes) is satisfied by Lemma
`b:two-slopes`": for a fixed model type, its caps and the automaton of the reference base, there
is a prime threshold, and for admissible `c, d` one exponent and one constant, such that at every
`ε`, every scale and every choice of the selected height the retained `c`- and `d`-tables of
every term pass the retained two-readout test. -/
theorem dilTwo_eventually_retained_terms (hA : ArithmeticTools.TwoSlopesAutomatonStatement.{0, 0})
    {shape : LocalShape} (fixed : LocalFixed shape) (mach : Fin shape.baseCount → Fin t)
    (hbase : ∀ a, shape.base a = q (mach a)) (cubeCap copyCap : ℕ) :
    ∃ p₀ : ℕ, ∀ c d : ℕ,
      ArithmeticTools.TwoSlopesAdmissible (q (mach fixed.reference.2.1)) p₀ c d →
      ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧
        ∀ (epsilon N : ℝ) (lowerCount higherCount : ℕ),
          localUpperHeight fixed epsilon N fixed.reference.2.1 = lowerCount + (higherCount + 1) →
          ∀ term : DilCTerm (M := M) fixed epsilon N mach lowerCount higherCount ×
              DilDTerm (M := M) fixed epsilon N mach,
            DilTwoRetainedTest (shape.base fixed.reference.2.1)
              (dilTwoRadixExponent fixed epsilon N) c d (shape.base_ge_two _)
              (dilCTable hq F fixed epsilon N mach term.1 fixed.reference (lowerCount + 1))
              (dilDTable hq F fixed epsilon N mach term.2 fixed.reference (lowerCount + 1))
              cubeCap copyCap ζ K := by
  obtain ⟨p₀, hp⟩ := dilTwoRetained_automaton hA (hq (mach fixed.reference.2.1))
    (F (mach fixed.reference.2.1)) (F (mach fixed.reference.2.1)) cubeCap copyCap
  refine ⟨p₀, fun c d hcd => ?_⟩
  obtain ⟨ζ, K, hζ, hK, hb⟩ := hp c d hcd
  refine ⟨ζ, K, hζ, hK, fun epsilon N lowerCount higherCount hsel term => ?_⟩
  obtain ⟨eC, xC, hhC, htabC⟩ := dilCTable_reference_entry hq F fixed epsilon N mach hbase term.1
  obtain ⟨eD, xD, hhD, htabD⟩ := dilDTable_entry hq F fixed epsilon N mach hbase term.2
    fixed.reference (lowerCount + 1) ⟨by omega, by omega⟩
  have hT := hb (dilTwoRadixExponent fixed epsilon N) 0 eC xC hhC false 0 eD xD hhD
  have hfunC : dilCTable hq F fixed epsilon N mach term.1 fixed.reference (lowerCount + 1) =
      (F (mach fixed.reference.2.1)).windowEntryTable (hq _) true 0 eC xC
        (dilTwoRadixExponent fixed epsilon N) := funext htabC
  have hfunD : dilDTable hq F fixed epsilon N mach term.2 fixed.reference (lowerCount + 1) =
      (F (mach fixed.reference.2.1)).windowEntryTable (hq _) false 0 eD xD
        (dilTwoRadixExponent fixed epsilon N) := by
    funext v
    rw [htabD v, dilBaseExponent_reference]
  rw [hfunC, hfunD]
  exact dilTwoRetainedTest_congr_base (hbase _).symm _ _ hT

/-! ## The scalar two-readout substitution -/

/-- The twisted two-readout product of the digit characters `χ_w` (`c`-readouts) and `χ_{-w}`
(`d`-readouts, the conjugate) over all labels and all windows, at the model inputs of an integer
point. -/
def dilTwoScalarValue {shape : LocalShape} (fixed : LocalFixed shape) (epsilon N : ℝ)
    (q₀ : ℕ) (wt : ℕ → ℝ) (c d : ℕ) (model : ℤ → ℝ) (shiftC shiftD : LocalLabel shape → ℝ)
    (phase : ℤ → ℝ) (w : ℤ) : ℂ :=
  e (phase w) * ∏ label : LocalLabel shape,
    ∏ height ∈ Finset.Icc 1 (localUpperHeight fixed epsilon N label.2.1),
      windowCellValue (localBaseRadix fixed epsilon N label.2.1) (digitCharacter q₀ wt)
          (((c : ℝ) * model w + shiftC label) / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^
            height) *
        windowCellValue (localBaseRadix fixed epsilon N label.2.1)
          (digitCharacter q₀ (fun digit => -wt digit))
          (((d : ℝ) * model w + shiftD label) / (localBaseRadix fixed epsilon N label.2.1 : ℝ) ^
            height)

theorem norm_dilTwoScalarValue_le {shape : LocalShape} (fixed : LocalFixed shape)
    (epsilon N : ℝ) (q₀ : ℕ) (wt : ℕ → ℝ) (c d : ℕ) (model : ℤ → ℝ)
    (shiftC shiftD : LocalLabel shape → ℝ) (phase : ℤ → ℝ) (w : ℤ) :
    ‖dilTwoScalarValue fixed epsilon N q₀ wt c d model shiftC shiftD phase w‖ ≤ 1 := by
  unfold dilTwoScalarValue windowCellValue
  rw [norm_mul, norm_e, one_mul, norm_prod]
  refine le_of_eq (Finset.prod_eq_one fun label _ => ?_)
  rw [norm_prod]
  exact Finset.prod_eq_one fun height _ => by
    rw [norm_mul, norm_digitCharacter, norm_digitCharacter, one_mul]

/-- The scalar substitution of a two-readout model: one term with coefficient one, the
`c`-tables `χ_w` and the `d`-tables `χ_{-w}`. The retained test is an input (supplied by
`dilTwoRetained_scalar`). -/
def dilTwoScalarSubstitution {template : DilTwoTemplate} {X scalePower : ℝ}
    {model : ℤ → ℝ} {shiftC shiftD : LocalLabel template.shape → ℝ} {phase : ℤ → ℝ}
    {source : (ℤ → ℂ) → ℂ} {error : ℝ}
    (lm : DilTwoLocalModel template X scalePower model shiftC shiftD phase source error)
    (q₀ : ℕ) (wt : ℕ → ℝ) (c d : ℕ) (termCap : ℕ) (hcap : 1 ≤ termCap)
    (coefficientBound : ℝ) (hcoefficient : (termCap : ℝ) ≤ coefficientBound) (zeta constant : ℝ)
    (hretained : DilTwoRetainedTest (template.shape.base template.fixed.reference.2.1)
        (dilTwoRadixExponent template.fixed template.epsilon lm.configuration.scale) c d
        (template.shape.base_ge_two template.fixed.reference.2.1)
        (digitCharacter q₀ wt) (digitCharacter q₀ (fun digit => -wt digit))
        template.cubeCap template.copyCap zeta constant) :
    DilTwoSubstitution lm.configuration c d termCap coefficientBound zeta constant :=
  dilTwoSubstitutionOfExpansion lm.configuration c d Unit termCap (by simpa using hcap)
    coefficientBound hcoefficient zeta constant
    (fun _ _ => digitCharacter q₀ wt) (fun _ _ => digitCharacter q₀ (fun digit => -wt digit))
    (fun _ _ v => ⟨(norm_digitCharacter _ _ _).le, (norm_digitCharacter _ _ _).le⟩)
    (fun _ _ => 1) (fun _ _ => by simp)
    (fun index x t => dilTwoScalarValue template.fixed template.epsilon lm.configuration.scale q₀
      wt c d model shiftC shiftD phase (lm.point index x t))
    (fun index x t => by
      rw [Fintype.sum_unique, one_mul]
      unfold dilTwoScalarValue dilTwoWindowProduct
      rw [lm.twist_eq index x t, lm.shiftC_eq index, lm.shiftD_eq index]
      congr 1
      apply Finset.prod_congr rfl
      intro label _
      apply Finset.prod_congr rfl
      intro height _
      rw [lm.model_eq index x t label])
    (fun _ => hretained)

/-- The mean of the scalar two-readout substitution is the model's pair mean of the scalar
value. -/
theorem dilTwoSubstitutionMean_scalar {template : DilTwoTemplate} {X scalePower : ℝ}
    {model : ℤ → ℝ} {shiftC shiftD : LocalLabel template.shape → ℝ} {phase : ℤ → ℝ}
    {source : (ℤ → ℂ) → ℂ} {error : ℝ}
    (lm : DilTwoLocalModel template X scalePower model shiftC shiftD phase source error)
    (q₀ : ℕ) (wt : ℕ → ℝ) (c d : ℕ) (termCap : ℕ) (hcap : 1 ≤ termCap)
    (coefficientBound : ℝ) (hcoefficient : (termCap : ℝ) ≤ coefficientBound) (zeta constant : ℝ)
    (hretained : DilTwoRetainedTest (template.shape.base template.fixed.reference.2.1)
        (dilTwoRadixExponent template.fixed template.epsilon lm.configuration.scale) c d
        (template.shape.base_ge_two template.fixed.reference.2.1)
        (digitCharacter q₀ wt) (digitCharacter q₀ (fun digit => -wt digit))
        template.cubeCap template.copyCap zeta constant) :
    ‖source (dilTwoScalarValue template.fixed template.epsilon lm.configuration.scale q₀ wt c d
        model shiftC shiftD phase) -
      dilTwoSubstitutionMean (dilTwoScalarSubstitution lm q₀ wt c d termCap hcap
        coefficientBound hcoefficient zeta constant hretained)‖ ≤ error :=
  lm.translation _ (norm_dilTwoScalarValue_le template.fixed template.epsilon _ q₀ wt c d model
    shiftC shiftD phase)

end GelfondSarnak.AutomaticOrbits
