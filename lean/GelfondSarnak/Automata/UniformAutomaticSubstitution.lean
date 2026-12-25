import GelfondSarnak.Automata.WindowSubstitutionConstruction
import GelfondSarnak.Automata.WindowSubstitutionBounds

/-!
# One fixed budget for actual automatic local substitutions

For each original template and fixed machine assignment, one exponent, constant and term cap work
before all scales and original configurations. The only numerical sample conditions are the
unchanged nonnegative-floor and top-modulus bounds from the original preparation.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open Targets Local Parameters

local instance uniformSubstitutionLabelDecidableEq (shape : LocalShape) : DecidableEq (LocalLabel shape) :=
  Classical.typeDecidableEq _

/-- The original floor and truncation conditions on the true local samples. -/
def originalAutomaticFloorBounds {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree : ℕ}
    {template : WindowTemplate q input positions twistDegree}
    {X scalePower : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ}
    (configuration : WindowConfiguration template X scalePower groups first second twist) : Prop :=
  ∀ (index : Fin configuration.count) (x : Fin (localOuterLength configuration.scale))
    (t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) configuration.scale))
    (label : LocalLabel template.shape),
    0 ≤ Int.floor (((configuration.data.datum index).polynomial label).eval
      ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ))) ∧
    Int.floor (((configuration.data.datum index).polynomial label).eval
      ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ))) <
        (localBaseRadix template.fixed (localEpsilon template.fixed)
          configuration.scale label.2.1 : ℤ) ^
        localUpperHeight template.fixed (localEpsilon template.fixed) configuration.scale label.2.1

private def enlargeWindowSubstitution {q : ℕ} {input : AdmissibleInput}
    {positions : Finset ℕ} {twistDegree familyCount : ℕ}
    {template : WindowTemplate q input positions twistDegree}
    {X scalePower : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ}
    {configuration : WindowConfiguration template X scalePower groups first second twist}
    {family : WindowCellFamily familyCount} {oldCap newCap : ℕ}
    {oldCoefficient saving oldRetained constant : ℝ}
    (substitution : WindowSubstitution configuration family oldCap oldCoefficient saving oldRetained)
    (hcap : oldCap ≤ newCap) (hcoefficient : oldCoefficient ≤ constant)
    (hretained : oldRetained ≤ constant) (hretained0 : 0 ≤ oldRetained) :
    WindowSubstitution configuration family newCap constant saving constant where
  termCount := substitution.termCount
  termCount_le := substitution.termCount_le.trans hcap
  assignment := substitution.assignment
  coefficient := substitution.coefficient
  coefficient_mass index := (substitution.coefficient_mass index).trans hcoefficient
  translated := substitution.translated
  exact_expansion := substitution.exact_expansion
  retained term := windowRetainedTest_mono_constants configuration.grid _ le_rfl
    hretained hretained0 (substitution.retained term)

variable {q : ℕ} {Index : Type*} [Fintype Index]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))
  {A : Index → Type*} [∀ j, Fintype (A j)]

/-- Paper: b:aut-comparison, b:thm-window-transfer. The actual
automatic local product has a genuine original `WindowSubstitution`,
with a fixed term cap, coefficient constant and positive retained saving
chosen before the scale and every original configuration. Its translated
values are the true twisted outputs, including the original Type-II
static conjugations. -/
theorem exists_eventual_automaticWindowSubstitution (hq : 2 ≤ q)
    (output : ∀ j, S j → A j) (test : ∀ j, A j → ℂ)
    (htest : ∀ j a, ‖test j a‖ ≤ 1)
    (hzero : ∀ j s, output j ((M j).step ⟨0, by omega⟩ s) = output j s)
    {input : AdmissibleInput} {positions : Finset ℕ} {twistDegree : ℕ}
    (template : WindowTemplate q input positions twistDegree)
    (machine : LocalLabel template.shape → Index)
    (kind : LocalLabel template.shape → ComparisonRowKind)
    (parity : LocalLabel template.shape → ℕ)
    (hkind : kind template.fixed.reference = .balanced) :
    ∃ (saving constant : ℝ) (termCap : ℕ), 0 < saving ∧ 0 < constant ∧
      ∀ᶠ N : ℝ in atTop, ∀ (X scalePower : ℝ) (groups first second : ℕ)
        (twist : Polynomial ℝ)
        (configuration : WindowConfiguration template X scalePower groups first second twist),
        configuration.scale = N → originalAutomaticFloorBounds configuration →
        ∃ substitution : WindowSubstitution configuration (comparisonCellFamily frames hq)
            termCap constant saving constant,
          substitution.translated = fun index x t =>
            automaticLocalProduct frames hq output test machine kind parity
              (configuration.data.datum index) x.val t.val := by
  obtain ⟨saving, retainedConstant, hsaving, hretainedConstant, hretained⟩ :=
    exists_eventual_comparisonFamily_retained_test frames hq template.fixed template.base_eq
  let termCap := comparisonBoundaryTermCap (S := S) template.fixed machine
  let constant := max retainedConstant (termCap : ℝ)
  refine ⟨saving, constant, termCap, hsaving,
    hretainedConstant.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hretained,
    eventually_comparison_window_counts hq template.fixed template.base_eq] with N hret hcounts
  intro X scalePower groups first second twist configuration hscale hfloor
  subst N
  let lowerCount := comparisonLowerCount configuration.grid
  let higherCount := comparisonHigherCount configuration.grid
  have hheight := (hcounts configuration.grid).1
  have hcap := card_comparisonFamilyTerm_le_fixed_cap (M := M) template.fixed machine
    lowerCount higherCount (hcounts configuration.grid).2
  let original := comparisonWindowSubstitution frames hq output test htest hzero configuration
    machine kind parity hkind lowerCount higherCount hheight hfloor saving retainedConstant
    (hret configuration.grid machine lowerCount higherCount
      (comparisonLowerCount_succ configuration.grid))
  have hcoefficient : (Fintype.card (ComparisonFamilyTerm (M := M) machine template.fixed.reference
      lowerCount higherCount) : ℝ) ≤ constant := by
    exact (by exact_mod_cast hcap :
      (Fintype.card (ComparisonFamilyTerm (M := M) machine template.fixed.reference
        lowerCount higherCount) : ℝ) ≤ (termCap : ℝ)).trans (le_max_right _ _)
  let substitution := enlargeWindowSubstitution original hcap hcoefficient
    (le_max_left _ _) hretainedConstant.le
  exact ⟨substitution, rfl⟩

end
end GelfondSarnak.Automata
