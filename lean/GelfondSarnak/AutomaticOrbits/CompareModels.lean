import GelfondSarnak.AutomaticOrbits.WindowMulti
import GelfondSarnak.AutomaticOrbits.WindowCellsExpansion

/-!
# Local models and their automatic substitutions

Paper, §`b:comparison-reduction`. A local model (`CmpModel`) is a verified local configuration
together with the integer point attached to every data point and pair of inner variables, the
exact model equations for the label inputs and the twist, and a translation estimate valid for
every sequence bounded by one ("The twist is composed with the same translation"; the positive
weighted translation `(b:sp-trans)` in degree at least two, the unweighted translation of
§`b:affine-models` in degree one). The arithmetic preparation produces models; this file turns a
model into a `CmpSubstitution` for the periodically extended automatic product, by the exact
multi-base boundary-state expansion of `WindowCellsExpansion`.
-/

set_option autoImplicit false

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata Targets Local Parameters

/-- A verified local configuration with its integer sample points, the model equations for the
label inputs `input` and the twist phase `phase`, and a translation estimate for the source
functional `source`, valid for every sequence bounded by one. -/
structure CmpModel (template : CmpTemplate) (X scalePower : ℝ)
    (input : LocalLabel template.shape → ℤ → ℝ) (phase : ℤ → ℝ)
    (source : (ℤ → ℂ) → ℂ) (error : ℝ) where
  configuration : CmpConfiguration template X scalePower
  point : Fin configuration.count → Fin (localOuterLength configuration.scale) →
    Fin (localInnerLength template.fixed (localEpsilon template.fixed) configuration.scale) → ℤ
  model_eq : ∀ index x t label,
    ((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ)) =
      input label (point index x t)
  twist_eq : ∀ index x t,
    (configuration.data.datum index).twist.eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ)) =
      phase (point index x t)
  translation : ∀ G : ℤ → ℂ, (∀ n, ‖G n‖ ≤ 1) →
    ‖source G - ∑ index, (configuration.data.mass index : ℂ) *
      ((∑ x : Fin (localOuterLength configuration.scale),
        ∑ t : Fin (localInnerLength template.fixed (localEpsilon template.fixed)
          configuration.scale), G (point index x t)) /
        ((localOuterLength configuration.scale : ℂ) *
          (localInnerLength template.fixed (localEpsilon template.fixed)
            configuration.scale : ℂ)))‖ ≤ error

variable {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
  {S : Fin t → Type} [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)]
  {M : ∀ a, Automaton (q a) (S a)} (F : ∀ a, ResetFrame (M a))

/-- The periodically extended twisted automatic product at an integer point, at window scale
`N`: the twist phase times the product over all labels of the (conjugated) rows of the label's
base at the label input reduced modulo the full window range. -/
def cmpPeriodicValue {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (mach : Fin shape.baseCount → Fin t) (o : ∀ a, S a → ℂ)
    (kind : LocalLabel shape → ComparisonRowKind) (parity : LocalLabel shape → ℕ)
    (input : LocalLabel shape → ℤ → ℝ) (phase : ℤ → ℝ) (n : ℤ) : ℂ :=
  e (phase n) * ∏ label : LocalLabel shape, conjugatePow (parity label)
    (cmpRow hq F o (mach label.2.1) (kind label)
      (cmpPeriodicNat (localBaseRadix fixed (localEpsilon fixed) N label.2.1)
        (localUpperHeight fixed (localEpsilon fixed) N label.2.1) (input label n)))

theorem norm_cmpPeriodicValue_le {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (mach : Fin shape.baseCount → Fin t) (o : ∀ a, S a → ℂ) (ho : ∀ a s, ‖o a s‖ ≤ 1)
    (kind : LocalLabel shape → ComparisonRowKind) (parity : LocalLabel shape → ℕ)
    (input : LocalLabel shape → ℤ → ℝ) (phase : ℤ → ℝ) (n : ℤ) :
    ‖cmpPeriodicValue hq F fixed N mach o kind parity input phase n‖ ≤ 1 := by
  rw [cmpPeriodicValue, norm_mul, norm_e, one_mul, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun label _ => by
    rw [norm_conjugatePow]
    exact norm_cmpRow_le hq F o ho _ _ _)

/-- Paper: §`b:comparison-reduction`. The automatic substitution of a local model: one term
per boundary array, the terminal coefficients, and the periodically extended product as the
translated value. The retained test of every term is an input (supplied by
`cmp_eventually_retained_terms`). -/
def cmpAutomaticSubstitution {template : CmpTemplate} {X scalePower : ℝ}
    {input : LocalLabel template.shape → ℤ → ℝ} {phase : ℤ → ℝ} {source : (ℤ → ℂ) → ℂ}
    {error : ℝ} (model : CmpModel template X scalePower input phase source error)
    (mach : Fin template.shape.baseCount → Fin t)
    (hbase : ∀ a, template.shape.base a = q (mach a)) (o : ∀ a, S a → ℂ)
    (ho : ∀ a s, ‖o a s‖ ≤ 1) (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s)
    (kind : LocalLabel template.shape → ComparisonRowKind)
    (hkind : kind template.fixed.reference = .balanced)
    (parity : LocalLabel template.shape → ℕ) (lowerCount higherCount : ℕ)
    (hsel : localUpperHeight template.fixed (localEpsilon template.fixed)
      model.configuration.scale template.fixed.reference.2.1 = lowerCount + (higherCount + 1))
    (termCap : ℕ)
    (hcap : Fintype.card (CmpTerm (M := M) template.fixed model.configuration.scale mach
      lowerCount higherCount) ≤ termCap)
    (coefficientBound : ℝ) (hcoefficient : (termCap : ℝ) ≤ coefficientBound)
    (saving constant : ℝ)
    (hretained : ∀ term : CmpTerm (M := M) template.fixed model.configuration.scale mach
        lowerCount higherCount,
      WindowRetainedTest model.configuration.grid
        (cmpTermTable hq F template.fixed model.configuration.scale mach term) saving constant) :
    CmpSubstitution model.configuration termCap coefficientBound saving constant where
  termCount := Fintype.card (CmpTerm (M := M) template.fixed model.configuration.scale mach
    lowerCount higherCount)
  termCount_le := hcap
  table term j := cmpTermTable hq F template.fixed model.configuration.scale mach
    ((Fintype.equivFin _).symm term) j.1 j.2
  table_bounded term j v _ := norm_cmpTermTable_le hq F template.fixed _ mach _ j.1 j.2 v
  coefficient term _ := cmpTermCoefficient hq F template.fixed model.configuration.scale mach o
    kind parity ((Fintype.equivFin _).symm term)
  coefficient_mass _ := by
    calc
      _ ≤ ∑ _term : Fin (Fintype.card (CmpTerm (M := M) template.fixed
          model.configuration.scale mach lowerCount higherCount)), (1 : ℝ) :=
        Finset.sum_le_sum fun term _ => norm_cmpTermCoefficient_le hq F template.fixed _ mach o
          ho kind parity _
      _ = (Fintype.card (CmpTerm (M := M) template.fixed model.configuration.scale mach
          lowerCount higherCount) : ℝ) := by simp
      _ ≤ (termCap : ℝ) := by exact_mod_cast hcap
      _ ≤ coefficientBound := hcoefficient
  translated index x t := cmpPeriodicValue hq F template.fixed model.configuration.scale mach o
    kind parity input phase (model.point index x t)
  exact_expansion index x t := by
    unfold cmpPeriodicValue
    rw [cmp_periodic_rowProduct_eq_expansion hq F template.fixed model.configuration.scale mach
      o hzero hbase kind hkind parity lowerCount higherCount hsel
      (fun label => input label (model.point index x t)), ← model.twist_eq index x t,
      Finset.mul_sum]
    rw [← Equiv.sum_comp (Fintype.equivFin _).symm]
    apply Finset.sum_congr rfl
    intro term _
    dsimp only
    have hprod : ∀ term' : CmpTerm (M := M) template.fixed model.configuration.scale mach
        lowerCount higherCount,
        (∏ label : LocalLabel template.shape,
          ∏ height ∈ Finset.Icc 1 (localUpperHeight template.fixed (localEpsilon template.fixed)
            model.configuration.scale label.2.1),
            windowCellValue (localBaseRadix template.fixed (localEpsilon template.fixed)
              model.configuration.scale label.2.1)
              (cmpTermTable hq F template.fixed model.configuration.scale mach term' label height)
              (input label (model.point index x t) /
                (localBaseRadix template.fixed (localEpsilon template.fixed)
                  model.configuration.scale label.2.1 : ℝ) ^ height)) =
          windowSubstitutedProduct template.fixed (localEpsilon template.fixed)
            model.configuration.scale
            (fun label height => cmpTermTable hq F template.fixed model.configuration.scale mach
              term' label height)
            (model.configuration.data.datum index) x.val t.val := by
      intro term'
      unfold windowSubstitutedProduct
      apply Finset.prod_congr rfl
      intro label _
      apply Finset.prod_congr rfl
      intro height _
      rw [model.model_eq index x t label]
    rw [hprod]
    ring
  retained term := hretained ((Fintype.equivFin _).symm term)

/-- The mean of the automatic substitution is the model's pair mean of the periodically
extended product. -/
theorem cmpSubstitutionMean_cmpAutomaticSubstitution {template : CmpTemplate} {X scalePower : ℝ}
    {input : LocalLabel template.shape → ℤ → ℝ} {phase : ℤ → ℝ} {source : (ℤ → ℂ) → ℂ}
    {error : ℝ} (model : CmpModel template X scalePower input phase source error)
    (mach : Fin template.shape.baseCount → Fin t)
    (hbase : ∀ a, template.shape.base a = q (mach a)) (o : ∀ a, S a → ℂ)
    (ho : ∀ a s, ‖o a s‖ ≤ 1) (hzero : ∀ a s, o a ((M a).step (cmpZero hq a) s) = o a s)
    (kind : LocalLabel template.shape → ComparisonRowKind)
    (hkind : kind template.fixed.reference = .balanced)
    (parity : LocalLabel template.shape → ℕ) (lowerCount higherCount : ℕ)
    (hsel : localUpperHeight template.fixed (localEpsilon template.fixed)
      model.configuration.scale template.fixed.reference.2.1 = lowerCount + (higherCount + 1))
    (termCap : ℕ)
    (hcap : Fintype.card (CmpTerm (M := M) template.fixed model.configuration.scale mach
      lowerCount higherCount) ≤ termCap)
    (coefficientBound : ℝ) (hcoefficient : (termCap : ℝ) ≤ coefficientBound)
    (saving constant : ℝ)
    (hretained : ∀ term : CmpTerm (M := M) template.fixed model.configuration.scale mach
        lowerCount higherCount,
      WindowRetainedTest model.configuration.grid
        (cmpTermTable hq F template.fixed model.configuration.scale mach term) saving constant) :
    ‖source (cmpPeriodicValue hq F template.fixed model.configuration.scale mach o kind parity
        input phase) -
      cmpSubstitutionMean (cmpAutomaticSubstitution hq F model mach hbase o ho hzero kind hkind
        parity lowerCount higherCount hsel termCap hcap coefficientBound hcoefficient saving
        constant hretained)‖ ≤ error :=
  model.translation _ (norm_cmpPeriodicValue_le hq F template.fixed _ mach o ho kind parity
    input phase)

end GelfondSarnak.AutomaticOrbits
