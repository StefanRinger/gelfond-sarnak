import GelfondSarnak.Automata.CellCubes
import GelfondSarnak.Carry.HaarBound

/-!
# The exact finite-carry to Haar bridge for actual entry tables

This reduction applies to the circle and to the finite grid. It uses
arbitrary bounded complex cell tables and retains every fractional carry.
It requires an estimate for the actual finite cube average, which is the
remaining input from the automaton block contraction.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate

local instance measurableAdd_prod {A B : Type*} [Add A] [Add B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableAdd A] [MeasurableAdd B] :
    MeasurableAdd (A × B) where
  measurable_const_add c := (measurable_fst.const_add c.1).prodMk (measurable_snd.const_add c.2)
  measurable_add_const c := (measurable_fst.add_const c.1).prodMk (measurable_snd.add_const c.2)

/-- The actual cell-table product on either Haar input group. -/
def haarCellProduct {G : Type*} [AddCommGroup G] {s : ℕ}
    (ι : G →+ UnitAddCircle) (Q : ℕ) (table : Fin s → ℕ → ℂ)
    (c : Fin s → ℝ) (x : G) : ℂ :=
  cellWindowProduct Q table c (circleRepresentative (ι x))

/-- Actual Haar cell-table products are measurable. -/
theorem measurable_haarCellProduct {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    {s : ℕ} (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (Q : ℕ) (table : Fin s → ℕ → ℂ) (c : Fin s → ℝ) :
    Measurable (haarCellProduct ι Q table c) :=
  (measurable_cellWindowProduct Q table c).comp (measurable_circleRepresentative.comp hι)

/-- Paper: b:finite-window. Every real lift of the inputs gives the
same literal Haar cell-table cube, including boundary values. -/
theorem haarCellCube_eq_real {G : Type*} [AddCommGroup G] {a s : ℕ}
    (ι : G →+ UnitAddCircle) (Q : ℕ) (table : Fin s → ℕ → ℂ) (c : Fin s → ℝ)
    (x₀ : G) (x : Fin a → G) (y₀ : ℝ) (y : Fin a → ℝ)
    (h₀ : ι x₀ = (y₀ : UnitAddCircle))
    (h : ∀ i, ι (x i) = (y i : UnitAddCircle)) :
    functionCube (haarCellProduct ι Q table c) x x₀ = realCellCube Q table c y₀ y := by
  have hsum (ω : CubeVertex a) : ι (∑ i ∈ ω, x i) = ((∑ i ∈ ω, y i : ℝ) : UnitAddCircle) := by
    induction ω using Finset.induction_on with
    | empty => simp [AddCircle.coe_zero]
    | @insert i ω hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add, h i, ih, AddCircle.coe_add]
  unfold realCellCube functionCube
  apply Finset.prod_congr rfl
  intro ω _
  apply congrArg (conjugatePow ω.card)
  change cellWindowProduct Q table c (circleRepresentative (ι (x₀ + ∑ i ∈ ω, x i))) = _
  rw [map_add, h₀, hsum, ← AddCircle.coe_add, circleRepresentative_coe, cellWindowProduct_fract]

/-- Paper: b:finite-window. Finite grid translations of an arbitrary
Haar input give the exact original finite carry average. -/
theorem finite_haarCellCube_translates {G : Type*} [AddCommGroup G] {a s Q : ℕ}
    (hQ : 0 < Q) (ι : G →+ UnitAddCircle) (table : Fin s → ℕ → ℂ)
    (c : Fin s → ℝ) (shift : Fin Q → G)
    (hshift : ∀ u, ι (shift u) = (((u.val : ℝ) / Q : ℝ) : UnitAddCircle))
    (x₀ : G) (x : Fin a → G) :
    ((Q ^ (a + 1) : ℕ) : ℂ)⁻¹ * ∑ u : CarryInput a Q,
      functionCube (haarCellProduct ι Q table c) (fun i => shift (u.2 i) + x i)
        (shift u.1 + x₀) =
      finiteCellAverage Q table (windowOffsetResidues hQ c)
        (fractionalCarryState Q c
          (Int.fract ((Q : ℝ) * circleRepresentative (ι x₀)))
          (fun i => Int.fract ((Q : ℝ) * circleRepresentative (ι (x i))))
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          (fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)) := by
  have heq (u : CarryInput a Q) :
      functionCube (haarCellProduct ι Q table c) (fun i => shift (u.2 i) + x i)
        (shift u.1 + x₀) =
      realCellCube Q table c (circleRepresentative (ι x₀) + (u.1.val : ℝ) / Q)
        (fun i => circleRepresentative (ι (x i)) + ((u.2 i).val : ℝ) / Q) := by
    apply haarCellCube_eq_real
    · rw [map_add, hshift, AddCircle.coe_add, coe_circleRepresentative]
      exact add_comm _ _
    · intro i
      rw [map_add, hshift, AddCircle.coe_add, coe_circleRepresentative]
      exact add_comm _ _
  simp_rw [heq]
  exact finite_realCellCube_translates hQ table c _ _

/-- Paper: b:finite-window. A uniform bound for all actual finite
initial-carry cubes controls the complete circle or grid correlation.
The reduction introduces no conditioned offset law and no phase assumption
on the ordinary or centered entry tables. -/
theorem haarCellCorrelation_le_of_finiteBound {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] [MeasurableAdd₂ G] {n s Q : ℕ}
    (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]
    (hQ : 0 < Q) (ι : G →+ UnitAddCircle) (hι : Measurable ι)
    (table : Fin s → ℕ → ℂ) (hbound : ∀ j k, ‖table j k‖ ≤ 1) (c : Fin s → ℝ)
    (shift : Fin Q → G)
    (hshift : ∀ u, ι (shift u) = (((u.val : ℝ) / Q : ℝ) : UnitAddCircle))
    (B : ℝ) (hB : 0 ≤ B)
    (hfinite : ∀ r : CarryState (n + 1) s,
      Real.sqrt ‖finiteCellAverage Q table (windowOffsetResidues hQ c) r‖ ≤ B) :
    functionWindowCorrelation μ (haarCellProduct ι Q table c) n ≤ B := by
  let ν := (Measure.pi fun _ : Fin n => μ).prod (μ.prod μ)
  let f := haarCellProduct ι Q table c
  have hfm : Measurable f := measurable_haarCellProduct ι hι Q table c
  have hfn (x : G) : ‖f x‖ ≤ 1 := norm_cellWindowProduct_le_one Q table hbound c _
  let F := doubledFunctionCube (n := n) f
  have hFm : Measurable F := measurable_doubledFunctionCube f hfm
  have hFi : Integrable F ν := Integrable.of_bound hFm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => norm_functionCube_le_one f hfn _ _)
  letI : Nonempty (CarryInput (n + 1) Q) := ⟨(⟨0, hQ⟩, fun _ => ⟨0, hQ⟩)⟩
  have htranslate (p : (Fin n → G) × (G × G)) :
      ‖(Fintype.card (CarryInput (n + 1) Q) : ℂ)⁻¹ *
        ∑ u : CarryInput (n + 1) Q, F (doubledCubeGridShift shift u + p)‖ ≤ B ^ 2 := by
    have heq (u : CarryInput (n + 1) Q) :
        F (doubledCubeGridShift shift u + p) =
          functionCube f
            (fun i => shift (u.2 i) + (Fin.cons p.2.2 p.1 : Fin (n + 1) → G) i)
            (shift u.1 + p.2.1) := by
      dsimp [F, doubledFunctionCube, doubledCubeGridShift]
      congr 2
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp_rw [heq]
    rw [card_carryInput, finite_haarCellCube_translates hQ ι table c shift hshift]
    exact (Real.sqrt_le_iff.mp (hfinite _)).2
  have hnorm := norm_haar_integral_le_of_uniform_translate ν F hFi
    (doubledCubeGridShift shift) (B ^ 2) htranslate
  have hcs := functionWindowCorrelation_sq_le (n := n) μ f hfm hfn
  have hsq : functionWindowCorrelation μ f n ^ 2 ≤ B ^ 2 :=
    (hcs.trans (Complex.re_le_norm _)).trans hnorm
  nlinarith [functionWindowCorrelation_nonneg μ f n]

end
end GelfondSarnak.Automata
