import GelfondSarnak.Automata.OriginalComparisonProducts
import GelfondSarnak.Automata.ComparisonFamilyParity

/-!
# Actual automatic products in the original window substitution structure

The translated value is the original polynomial twist multiplied by
the actual finite-state output product. Its finite expansion is proved
pointwise, before either local average. Every coefficient is independent
of the inner variables and every assignment uses the original labels.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open Targets Local Parameters
open scoped BigOperators

local instance substitutionLabelDecidableEq (shape : LocalShape) : DecidableEq (LocalLabel shape) :=
  Classical.typeDecidableEq _

variable {q : ℕ} {Index : Type*} [Fintype Index]
  {S : Index → Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {M : ∀ j, Automaton q (S j)} (frames : ∀ j, ResetFrame (M j))
  {A : Index → Type*} [∀ j, Fintype (A j)]

/-- The true twisted output product at one original local sample. -/
def automaticLocalProduct (hq : 2 ≤ q) (output : ∀ j, S j → A j)
    (test : ∀ j, A j → ℂ) {shape : LocalShape} (machine : LocalLabel shape → Index)
    (kind : LocalLabel shape → ComparisonRowKind) (parity : LocalLabel shape → ℕ)
    (datum : LocalDatum shape) (x t : ℕ) : ℂ :=
  e (datum.twist.eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) *
    ∏ label : LocalLabel shape, conjugatePow (parity label) ((M (machine label)).tracked.lsdOutput hq
      ((frames (machine label)).comparisonOutputRow hq ⟨0, by omega⟩
        (output (machine label)) (test (machine label)) (kind label))
      (Int.floor ((datum.polynomial label).eval
        ((x : ℝ) + (datum.step : ℝ) * (t : ℝ)))).toNat)

set_option maxHeartbeats 400000 in
/-- Paper: b:aut-comparison, window:substitution. The literal
twisted output product equals its original-label boundary expansion at
every true local sample. The hypotheses are just the original floor
and window-height bounds, not an assumed complex-sum representation. -/
theorem automaticLocalProduct_eq_expansion (hq : 2 ≤ q)
    (output : ∀ j, S j → A j) (test : ∀ j, A j → ℂ)
    (hzero : ∀ j s, output j ((M j).step ⟨0, by omega⟩ s) = output j s)
    {shape : LocalShape} (fixed : LocalFixed shape) (hbase : ∀ a, shape.base a = q)
    (N : ℝ) (machine : LocalLabel shape → Index)
    (kind : LocalLabel shape → ComparisonRowKind) (parity : LocalLabel shape → ℕ)
    (hkind : kind fixed.reference = .balanced)
    (lowerCount higherCount : ℕ)
    (hheight : ∀ a, localUpperHeight fixed (localEpsilon fixed) N a =
      lowerCount + (higherCount + 1)) (datum : LocalDatum shape) (x t : ℕ)
    (hfloor : ∀ label : LocalLabel shape,
      0 ≤ Int.floor ((datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) ∧
      Int.floor ((datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) <
        (localBaseRadix fixed (localEpsilon fixed) N label.2.1 : ℤ) ^
          localUpperHeight fixed (localEpsilon fixed) N label.2.1) :
    automaticLocalProduct frames hq output test machine kind parity datum x t =
      ∑ term : ComparisonFamilyTerm (M := M) machine fixed.reference lowerCount higherCount,
        comparisonFamilyParityCoefficient frames hq output test machine fixed.reference kind parity term *
          e (datum.twist.eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) *
          windowSubstitutedProduct fixed (localEpsilon fixed) N
            (comparisonAssignedCells frames hq fixed N
              (comparisonFamilyAssignment machine fixed.reference term)) datum x t := by
  let y : LocalLabel shape → ℝ := fun label =>
    (datum.polynomial label).eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))
  have hrange : ∀ label, (Int.floor (y label)).toNat <
      q ^ (automaticWindowLength fixed q N * (lowerCount + (higherCount + 1))) := by
    intro label
    have hf := (hfloor label).2
    rw [hheight, localBaseRadix_eq_automatic_radix fixed hq hbase,
      localRadix_automaticWindowLength fixed hbase] at hf
    have hcast : ((Int.floor (y label)).toNat : ℤ) = Int.floor (y label) :=
      Int.toNat_of_nonneg (hfloor label).1
    have hp : ((q ^ automaticWindowLength fixed q N : ℕ) : ℤ) ^
        (lowerCount + (higherCount + 1)) =
        ((q ^ (automaticWindowLength fixed q N * (lowerCount + (higherCount + 1))) : ℕ) : ℤ) := by
      simp only [pow_mul, Nat.cast_pow]
    rw [hp, ← hcast] at hf
    exact_mod_cast hf
  have hexpansion := comparisonNaturalProductParity_eq_familyExpansion frames hq output test hzero
    machine fixed.reference kind parity hkind (automaticWindowLength fixed q N) lowerCount higherCount
    y (fun label => (hfloor label).1) hrange
  calc
    _ = e (datum.twist.eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) *
        ∑ term : ComparisonFamilyTerm (M := M) machine fixed.reference lowerCount higherCount,
          comparisonFamilyParityCoefficient frames hq output test machine fixed.reference kind parity term *
            comparisonFamilyCellProduct frames hq machine fixed.reference term
              (automaticWindowLength fixed q N) y := by
      dsimp only [automaticLocalProduct]
      exact congrArg (fun z : ℂ => e (datum.twist.eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) * z)
        hexpansion
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro term _
      have hcell := comparisonFamilyCellProduct_eq_originalProduct frames hq fixed hbase N machine
        lowerCount higherCount hheight term datum x t
      calc
        _ = e (datum.twist.eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) *
            (comparisonFamilyParityCoefficient frames hq output test machine fixed.reference kind parity term *
              windowSubstitutedProduct fixed (localEpsilon fixed) N
                (comparisonAssignedCells frames hq fixed N
                  (comparisonFamilyAssignment machine fixed.reference term)) datum x t) :=
          congrArg (fun z : ℂ => e (datum.twist.eval ((x : ℝ) + (datum.step : ℝ) * (t : ℝ))) *
            (comparisonFamilyParityCoefficient frames hq output test machine fixed.reference kind parity term * z)) hcell
        _ = _ := by ring

/-- The actual finite-state expansion in the shared substitution record. Its retained
estimate is the uniform retained-window theorem (`Automata/UniformRetainedWindows.lean`). -/
def comparisonWindowSubstitution (hq : 2 ≤ q)
    (output : ∀ j, S j → A j) (test : ∀ j, A j → ℂ)
    (htest : ∀ j a, ‖test j a‖ ≤ 1)
    (hzero : ∀ j s, output j ((M j).step ⟨0, by omega⟩ s) = output j s)
    {input : AdmissibleInput} {positions : Finset ℕ} {twistDegree : ℕ}
    {template : WindowTemplate q input positions twistDegree}
    {X scalePower : ℝ} {groups first second : ℕ} {twist : Polynomial ℝ}
    (configuration : WindowConfiguration template X scalePower groups first second twist)
    (machine : LocalLabel template.shape → Index)
    (kind : LocalLabel template.shape → ComparisonRowKind)
    (parity : LocalLabel template.shape → ℕ)
    (hkind : kind template.fixed.reference = .balanced)
    (lowerCount higherCount : ℕ)
    (hheight : ∀ a, localUpperHeight template.fixed (localEpsilon template.fixed)
      configuration.scale a = lowerCount + (higherCount + 1))
    (hfloor : ∀ (index : Fin configuration.count)
      (x : Fin (localOuterLength configuration.scale))
      (t : Fin (localInnerLength template.fixed (localEpsilon template.fixed) configuration.scale))
      (label : LocalLabel template.shape),
      0 ≤ Int.floor (((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ))) ∧
      Int.floor (((configuration.data.datum index).polynomial label).eval
        ((x.val : ℝ) + ((configuration.data.datum index).step : ℝ) * (t.val : ℝ))) <
          (localBaseRadix template.fixed (localEpsilon template.fixed)
            configuration.scale label.2.1 : ℤ) ^
          localUpperHeight template.fixed (localEpsilon template.fixed) configuration.scale label.2.1)
    (saving constant : ℝ)
    (hretained : ∀ term : ComparisonFamilyTerm (M := M) machine template.fixed.reference
        lowerCount higherCount,
      WindowRetainedTest configuration.grid
        (comparisonAssignedCells frames hq template.fixed configuration.scale
          (comparisonFamilyAssignment machine template.fixed.reference term)) saving constant) :
    WindowSubstitution configuration (comparisonCellFamily frames hq)
      (Fintype.card (ComparisonFamilyTerm (M := M) machine template.fixed.reference lowerCount higherCount))
      (Fintype.card (ComparisonFamilyTerm (M := M) machine template.fixed.reference lowerCount higherCount))
      saving constant where
  termCount := Fintype.card (ComparisonFamilyTerm (M := M) machine template.fixed.reference
    lowerCount higherCount)
  termCount_le := le_rfl
  assignment term := comparisonFamilyAssignment machine template.fixed.reference
    ((Fintype.equivFin _).symm term)
  coefficient term _ := comparisonFamilyParityCoefficient frames hq output test machine
    template.fixed.reference kind parity ((Fintype.equivFin _).symm term)
  coefficient_mass _ := by
    calc
      _ ≤ ∑ _term, (1 : ℝ) := Finset.sum_le_sum fun term _ => by
        rw [norm_comparisonFamilyParityCoefficient]
        exact norm_comparisonFamilyCoefficient_le_one frames hq output test htest machine
          template.fixed.reference kind _
      _ = _ := by simp
  translated index x t := automaticLocalProduct frames hq output test machine kind parity
    (configuration.data.datum index) x.val t.val
  exact_expansion index x t := by
    rw [automaticLocalProduct_eq_expansion frames hq output test hzero template.fixed
      template.base_eq configuration.scale machine kind parity hkind lowerCount higherCount hheight
      (configuration.data.datum index) x.val t.val (hfloor index x t)]
    exact (Equiv.sum_comp (Fintype.equivFin _).symm _).symm
  retained term := hretained ((Fintype.equivFin _).symm term)

end
end GelfondSarnak.Automata
