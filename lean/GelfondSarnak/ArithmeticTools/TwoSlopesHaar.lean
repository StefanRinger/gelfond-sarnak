import GelfondSarnak.ArithmeticTools.TwoSlopesOne
import GelfondSarnak.Automata.SlopeStates
import GelfondSarnak.Automata.HaarCellBound

/-!
# The Haar bridge for two slopes

Paper, proof of Lemma `b:two-slopes`, paragraph "Cells and carries": "Write `B` as an average
over cells of side `1/Q`: shift each of `x, h_1, …, h_a` by a uniform multiple of `1/Q`. On each
cell the readouts are digits of `c(x + ∑_{i∈I} h_i) + β_j` and `d(…) + β'_j`, with initial
fractional carries `r_{I,j} ≤ (a+2)c`."

For arbitrary bounded tables the complete Haar window correlation of `twoSlopeProduct` (circle or
grid, any probability Haar model) is bounded by `B` as soon as every finite two-slope cell average
with arbitrary initial carries `≤ (a+2)c` has square root at most `B`. Nothing is conditioned and
no phase assumption is made on the tables; the scalar and the automaton case both use this file.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate
open GelfondSarnak.Automata

/-- Copied from `Carry/HaarBound.lean` (local instance `measurableAdd_prod`). -/
local instance tsMeasurableAdd_prod {A B : Type*} [Add A] [Add B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableAdd A] [MeasurableAdd B] :
    MeasurableAdd (A × B) where
  measurable_const_add c := (measurable_fst.const_add c.1).prodMk (measurable_snd.const_add c.2)
  measurable_add_const c := (measurable_fst.add_const c.1).prodMk (measurable_snd.add_const c.2)

/-! ### Real readouts on one cell -/

/-- The initial fractional carry of a label of slope `e` at the vertex `ω`:
`⌊e(ρ₀ + ∑_{i∈ω} ρ_i) + ρ'⌋`. -/
def tsFractionalCarry {a : ℕ} (e : ℕ) (ρ₀ : ℝ) (ρ : Fin a → ℝ) (ρ' : ℝ) (ω : CubeVertex a) : ℕ :=
  ⌊(e : ℝ) * (ρ₀ + ∑ i ∈ ω, ρ i) + ρ'⌋.toNat

/-- Paper, proof of `b:two-slopes`: the initial fractional carries satisfy `r_{I,j} ≤ (a+2)c`. -/
theorem tsFractionalCarry_le {a : ℕ} {c e : ℕ} (hec : e ≤ c) {ρ₀ ρ' : ℝ} {ρ : Fin a → ℝ}
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ < 1) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i < 1) (hρ' : 0 ≤ ρ' ∧ ρ' < 1)
    (ω : CubeVertex a) : tsFractionalCarry e ρ₀ ρ ρ' ω ≤ slopeCarryBound a c := by
  unfold tsFractionalCarry slopeCarryBound
  have hsum : ∑ i ∈ ω, ρ i ≤ a := by
    calc ∑ i ∈ ω, ρ i ≤ ∑ _i ∈ ω, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hρ i).2.le
      _ = ω.card := by simp
      _ ≤ a := by
        have := Finset.card_le_univ ω
        simp only [Fintype.card_fin] at this
        exact_mod_cast this
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hlt : (e : ℝ) * (ρ₀ + ∑ i ∈ ω, ρ i) + ρ' < ((e * (a + 1) : ℕ) : ℤ) + 1 := by
    push_cast
    nlinarith [hρ₀.2, hρ'.2]
  have hfloor := Int.floor_le_iff.mpr hlt
  have hfin : e * (a + 1) ≤ (a + 2) * c := by nlinarith
  omega

theorem tsFractionalCarry_lt {a : ℕ} {c e : ℕ} (hec : e ≤ c) {ρ₀ ρ' : ℝ} {ρ : Fin a → ℝ}
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ < 1) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i < 1) (hρ' : 0 ≤ ρ' ∧ ρ' < 1)
    (ω : CubeVertex a) : tsFractionalCarry e ρ₀ ρ ρ' ω < slopeCarryBound a c + 1 :=
  Nat.lt_succ_of_le (tsFractionalCarry_le hec hρ₀ hρ hρ' ω)

/-- An exact readout of `(N + t)/Q` for a natural number `N` and a real `t ≥ 0`. -/
theorem windowReadout_natCast_add_div {Q : ℕ} (hQ : 0 < Q) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    windowReadout Q (((N : ℝ) + t) / Q) = (N + ⌊t⌋.toNat) % Q := by
  have hfloor : ⌊(N : ℝ) + t⌋ = ((N + ⌊t⌋.toNat : ℕ) : ℤ) := by
    rw [Int.floor_natCast_add]
    push_cast
    rw [Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht)]
  rw [windowReadout, floor_mul_fract_div_natCast hQ, hfloor]
  simp only [← Int.natCast_emod, Int.toNat_natCast]

/-- Paper, proof of `b:two-slopes`, "Cells and carries": on a cell the readout of a label of
slope `e` and offset `β` is the digit block `e(x₀ + ∑_{i∈ω} x_i) + D + r` of the translated cell
inputs, with the offset residue `D = ⌊Q{β}⌋` and the fractional carry `r`. -/
theorem windowReadout_slope_cell {a Q : ℕ} (hQ : 0 < Q) (e : ℕ) (v₀ : ℝ) (v : Fin a → ℝ)
    (u : CarryInput a Q) (β : ℝ) (ω : CubeVertex a) :
    windowReadout Q ((e : ℝ) * ((v₀ + (u.1.val : ℝ) / Q) +
        ∑ i ∈ ω, (v i + ((u.2 i).val : ℝ) / Q)) + β) =
      slopeTotal e (u.1 + (⟨windowReadout Q v₀, windowReadout_lt hQ v₀⟩ : Fin Q)).val
          (fun i => (u.2 i + (⟨windowReadout Q (v i), windowReadout_lt hQ (v i)⟩ : Fin Q)).val)
          (windowReadout Q β)
          (tsFractionalCarry e (Int.fract ((Q : ℝ) * v₀)) (fun i => Int.fract ((Q : ℝ) * v i))
            (Int.fract ((Q : ℝ) * β)) ω) ω % Q := by
  set ũ₀ : Fin Q := u.1 + (⟨windowReadout Q v₀, windowReadout_lt hQ v₀⟩ : Fin Q)
  set ũ : Fin a → Fin Q :=
    fun i => u.2 i + (⟨windowReadout Q (v i), windowReadout_lt hQ (v i)⟩ : Fin Q)
  set ρ₀ := Int.fract ((Q : ℝ) * v₀)
  set ρ : Fin a → ℝ := fun i => Int.fract ((Q : ℝ) * v i)
  set ρ' := Int.fract ((Q : ℝ) * β)
  set k₀ : ℤ := ⌊v₀⌋ + (((u.1.val + windowReadout Q v₀) / Q : ℕ) : ℤ)
  set k : Fin a → ℤ := fun i => ⌊v i⌋ + ((((u.2 i).val + windowReadout Q (v i)) / Q : ℕ) : ℤ)
  have h₀ : v₀ + (u.1.val : ℝ) / Q = ((ũ₀.val : ℝ) + ρ₀) / Q + (k₀ : ℝ) :=
    translate_cell_decomposition hQ v₀ u.1
  have hi (i : Fin a) : v i + ((u.2 i).val : ℝ) / Q = (((ũ i).val : ℝ) + ρ i) / Q + (k i : ℝ) :=
    translate_cell_decomposition hQ (v i) (u.2 i)
  have hβ := real_offset_decomposition hQ β
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have ht : 0 ≤ (e : ℝ) * (ρ₀ + ∑ i ∈ ω, ρ i) + ρ' :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg e)
      (add_nonneg (Int.fract_nonneg _) (Finset.sum_nonneg fun i _ => Int.fract_nonneg _)))
      (Int.fract_nonneg _)
  have heq : (e : ℝ) * ((v₀ + (u.1.val : ℝ) / Q) + ∑ i ∈ ω, (v i + ((u.2 i).val : ℝ) / Q)) + β =
      (((e * (ũ₀.val + ∑ i ∈ ω, (ũ i).val) + windowReadout Q β : ℕ) : ℝ) +
          ((e : ℝ) * (ρ₀ + ∑ i ∈ ω, ρ i) + ρ')) / Q +
        ((e * (k₀ + ∑ i ∈ ω, k i) + ⌊β⌋ : ℤ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun i _ => hi i), h₀]
    conv_lhs => rw [← hβ]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    push_cast
    field_simp
    ring
  rw [heq, windowReadout_add_int, windowReadout_natCast_add_div hQ _ _ ht]
  rfl

/-! ### The finite two-slope cell cube -/

/-- The finite two-slope cell cube for arbitrary tables, offset residues and initial carries. -/
def tsCellCube {a J J' : ℕ} (Q c d : ℕ) (table : Fin J → ℕ → ℂ) (table' : Fin J' → ℕ → ℂ)
    (u : CarryInput a Q) (D : Fin J → Fin Q) (D' : Fin J' → Fin Q)
    (r : Fin J → CubeVertex a → ℕ) (r' : Fin J' → CubeVertex a → ℕ) : ℂ :=
  ∏ ω : CubeVertex a, conjugatePow ω.card
    ((∏ j, table j (slopeTotal c u.1.val (fun i => (u.2 i).val) (D j).val (r j ω) ω % Q)) *
      ∏ j, table' j (slopeTotal d u.1.val (fun i => (u.2 i).val) (D' j).val (r' j ω) ω % Q))

/-- The normalized complete finite two-slope cell average. -/
def tsCellAverage {a J J' : ℕ} (Q c d : ℕ) (table : Fin J → ℕ → ℂ) (table' : Fin J' → ℕ → ℂ)
    (D : Fin J → Fin Q) (D' : Fin J' → Fin Q)
    (r : Fin J → CubeVertex a → ℕ) (r' : Fin J' → CubeVertex a → ℕ) : ℂ :=
  ((Q ^ (a + 1) : ℕ) : ℂ)⁻¹ * ∑ u : CarryInput a Q, tsCellCube Q c d table table' u D D' r r'

theorem measurable_twoSlopeProduct {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (ι : G →+ UnitAddCircle) (hι : Measurable ι) (Q c d : ℕ) {J J' : ℕ}
    (table : Fin J → ℕ → ℂ) (table' : Fin J' → ℕ → ℂ) (β : Fin J → ℝ) (β' : Fin J' → ℝ) :
    Measurable (twoSlopeProduct ι Q c d table table' β β') := by
  have hrep : Measurable (fun x : G => circleRepresentative (ι x)) :=
    measurable_circleRepresentative.comp hι
  unfold twoSlopeProduct
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro j _
    exact (measurable_of_countable (table j)).comp
      ((measurable_windowReadout Q).comp ((hrep.const_mul _).add_const _))
  · apply Finset.measurable_prod
    intro j _
    exact (measurable_of_countable (table' j)).comp
      ((measurable_windowReadout Q).comp ((hrep.const_mul _).add_const _))

theorem norm_twoSlopeProduct_le_one {G : Type*} [AddCommGroup G]
    (ι : G →+ UnitAddCircle) (Q c d : ℕ) {J J' : ℕ}
    (table : Fin J → ℕ → ℂ) (table' : Fin J' → ℕ → ℂ)
    (hbound : ∀ j k, ‖table j k‖ ≤ 1) (hbound' : ∀ j k, ‖table' j k‖ ≤ 1)
    (β : Fin J → ℝ) (β' : Fin J' → ℝ) (x : G) :
    ‖twoSlopeProduct ι Q c d table table' β β' x‖ ≤ 1 := by
  unfold twoSlopeProduct
  rw [norm_mul, norm_prod, norm_prod]
  have h₁ := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j (_ : j ∈ Finset.univ) =>
    hbound j (windowReadout Q ((c : ℝ) * circleRepresentative (ι x) + β j)))
  have h₂ := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j (_ : j ∈ Finset.univ) =>
    hbound' j (windowReadout Q ((d : ℝ) * circleRepresentative (ι x) + β' j)))
  calc _ ≤ 1 * 1 := mul_le_mul h₁ h₂ (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The readout of a slope at a point whose circle image has a real lift. -/
theorem windowReadout_slope_rep {G : Type*} [AddCommGroup G] (ι : G →+ UnitAddCircle)
    (Q e : ℕ) (x : G) (y : ℝ) (hy : ι x = (y : UnitAddCircle)) (β : ℝ) :
    windowReadout Q ((e : ℝ) * circleRepresentative (ι x) + β) =
      windowReadout Q ((e : ℝ) * y + β) := by
  rw [hy, circleRepresentative_coe, Int.fract]
  have h : (e : ℝ) * (y - ⌊y⌋) + β = ((e : ℝ) * y + β) + ((-(e * ⌊y⌋) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, windowReadout_add_int]

/-- Paper, proof of `b:two-slopes`, "Cells and carries": the cube of `twoSlopeProduct` at a
grid translate of an arbitrary Haar input is the finite two-slope cell cube of the translated
inputs, with the offset residues and the fractional carries of the input. -/
theorem twoSlopeCube_translate {G : Type*} [AddCommGroup G] {a J J' Q : ℕ} (hQ : 0 < Q)
    (ι : G →+ UnitAddCircle) (c d : ℕ) (table : Fin J → ℕ → ℂ) (table' : Fin J' → ℕ → ℂ)
    (β : Fin J → ℝ) (β' : Fin J' → ℝ) (shift : Fin Q → G)
    (hshift : ∀ u, ι (shift u) = (((u.val : ℝ) / Q : ℝ) : UnitAddCircle))
    (x₀ : G) (x : Fin a → G) (u : CarryInput a Q) :
    functionCube (twoSlopeProduct ι Q c d table table' β β') (fun i => shift (u.2 i) + x i)
        (shift u.1 + x₀) =
      tsCellCube Q c d table table'
        (carryInputTranslateEquiv hQ
          ((⟨windowReadout Q (circleRepresentative (ι x₀)), windowReadout_lt hQ _⟩ : Fin Q),
            fun i => (⟨windowReadout Q (circleRepresentative (ι (x i))),
              windowReadout_lt hQ _⟩ : Fin Q)) u)
        (windowOffsetResidues hQ β) (windowOffsetResidues hQ β')
        (fun j => tsFractionalCarry c (Int.fract ((Q : ℝ) * circleRepresentative (ι x₀)))
          (fun i => Int.fract ((Q : ℝ) * circleRepresentative (ι (x i))))
          (Int.fract ((Q : ℝ) * β j)))
        (fun j => tsFractionalCarry d (Int.fract ((Q : ℝ) * circleRepresentative (ι x₀)))
          (fun i => Int.fract ((Q : ℝ) * circleRepresentative (ι (x i))))
          (Int.fract ((Q : ℝ) * β' j))) := by
  set v₀ := circleRepresentative (ι x₀)
  set v : Fin a → ℝ := fun i => circleRepresentative (ι (x i))
  unfold functionCube tsCellCube
  apply Finset.prod_congr rfl
  intro ω _
  apply congrArg (conjugatePow ω.card)
  have hlift : ι ((shift u.1 + x₀) + ∑ i ∈ ω, (shift (u.2 i) + x i)) =
      ((((v₀ + (u.1.val : ℝ) / Q) + ∑ i ∈ ω, (v i + ((u.2 i).val : ℝ) / Q) : ℝ)) :
        UnitAddCircle) := by
    rw [map_add, _root_.map_sum, AddCircle.coe_add]
    congr 1
    · rw [map_add, hshift, AddCircle.coe_add, add_comm, coe_circleRepresentative]
    · rw [unitAddCircle_coe_sum ω]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_add, hshift, AddCircle.coe_add, add_comm, coe_circleRepresentative]
  unfold twoSlopeProduct
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    rw [windowReadout_slope_rep ι Q c _ _ hlift, windowReadout_slope_cell hQ c v₀ v u (β j) ω]
    rfl
  · apply Finset.prod_congr rfl
    intro j _
    rw [windowReadout_slope_rep ι Q d _ _ hlift, windowReadout_slope_cell hQ d v₀ v u (β' j) ω]
    rfl

/-- The grid average of the cube of `twoSlopeProduct` at an arbitrary Haar input is the finite
two-slope cell average with the offset residues and the fractional carries of the input. -/
theorem twoSlopeCube_average {G : Type*} [AddCommGroup G] {a J J' Q : ℕ} (hQ : 0 < Q)
    (ι : G →+ UnitAddCircle) (c d : ℕ) (table : Fin J → ℕ → ℂ) (table' : Fin J' → ℕ → ℂ)
    (β : Fin J → ℝ) (β' : Fin J' → ℝ) (shift : Fin Q → G)
    (hshift : ∀ u, ι (shift u) = (((u.val : ℝ) / Q : ℝ) : UnitAddCircle))
    (x₀ : G) (x : Fin a → G) :
    ((Q ^ (a + 1) : ℕ) : ℂ)⁻¹ * ∑ u : CarryInput a Q,
      functionCube (twoSlopeProduct ι Q c d table table' β β') (fun i => shift (u.2 i) + x i)
        (shift u.1 + x₀) =
      tsCellAverage Q c d table table' (windowOffsetResidues hQ β) (windowOffsetResidues hQ β')
        (fun j => tsFractionalCarry c (Int.fract ((Q : ℝ) * circleRepresentative (ι x₀)))
          (fun i => Int.fract ((Q : ℝ) * circleRepresentative (ι (x i))))
          (Int.fract ((Q : ℝ) * β j)))
        (fun j => tsFractionalCarry d (Int.fract ((Q : ℝ) * circleRepresentative (ι x₀)))
          (fun i => Int.fract ((Q : ℝ) * circleRepresentative (ι (x i))))
          (Int.fract ((Q : ℝ) * β' j))) := by
  unfold tsCellAverage
  simp_rw [twoSlopeCube_translate hQ ι c d table table' β β' shift hshift x₀ x]
  rw [(carryInputTranslateEquiv hQ _).sum_comp
    (fun u => tsCellCube Q c d table table' u _ _ _ _)]

/-- Paper, proof of `b:two-slopes`, "Cells and carries": a uniform bound for all finite
two-slope cell averages with initial carries `≤ (a+2)c` controls the complete circle or grid
correlation of `twoSlopeProduct`, for arbitrary bounded tables. -/
theorem twoSlopeCorrelation_le_of_cellBound {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] [MeasurableAdd₂ G] {n J J' Q : ℕ}
    (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]
    (hQ : 0 < Q) (ι : G →+ UnitAddCircle) (hι : Measurable ι) (c d : ℕ) (hdc : d ≤ c)
    (table : Fin J → ℕ → ℂ) (table' : Fin J' → ℕ → ℂ)
    (hbound : ∀ j k, ‖table j k‖ ≤ 1) (hbound' : ∀ j k, ‖table' j k‖ ≤ 1)
    (β : Fin J → ℝ) (β' : Fin J' → ℝ) (shift : Fin Q → G)
    (hshift : ∀ u, ι (shift u) = (((u.val : ℝ) / Q : ℝ) : UnitAddCircle))
    (B : ℝ) (hB : 0 ≤ B)
    (hfinite : ∀ (r : Fin J → CubeVertex (n + 1) → ℕ) (r' : Fin J' → CubeVertex (n + 1) → ℕ),
      (∀ j ω, r j ω ≤ slopeCarryBound (n + 1) c) → (∀ j ω, r' j ω ≤ slopeCarryBound (n + 1) c) →
      Real.sqrt ‖tsCellAverage Q c d table table' (windowOffsetResidues hQ β)
        (windowOffsetResidues hQ β') r r'‖ ≤ B) :
    functionWindowCorrelation μ (twoSlopeProduct ι Q c d table table' β β') n ≤ B := by
  let ν := (Measure.pi fun _ : Fin n => μ).prod (μ.prod μ)
  let f := twoSlopeProduct ι Q c d table table' β β'
  have hfm : Measurable f := measurable_twoSlopeProduct ι hι Q c d table table' β β'
  have hfn (x : G) : ‖f x‖ ≤ 1 :=
    norm_twoSlopeProduct_le_one ι Q c d table table' hbound hbound' β β' x
  let F := doubledFunctionCube (n := n) f
  have hFm : Measurable F := measurable_doubledFunctionCube f hfm
  have hFi : Integrable F ν := Integrable.of_bound hFm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => norm_functionCube_le_one f hfn _ _)
  have _ : Nonempty (CarryInput (n + 1) Q) := ⟨(⟨0, hQ⟩, fun _ => ⟨0, hQ⟩)⟩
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
    rw [card_carryInput, twoSlopeCube_average hQ ι c d table table' β β' shift hshift]
    have hρ₀ : 0 ≤ Int.fract ((Q : ℝ) * circleRepresentative (ι p.2.1)) ∧
        Int.fract ((Q : ℝ) * circleRepresentative (ι p.2.1)) < 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hρ : ∀ i : Fin (n + 1), 0 ≤ Int.fract ((Q : ℝ) *
        circleRepresentative (ι ((Fin.cons p.2.2 p.1 : Fin (n + 1) → G) i))) ∧
        Int.fract ((Q : ℝ) * circleRepresentative
          (ι ((Fin.cons p.2.2 p.1 : Fin (n + 1) → G) i))) < 1 :=
      fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    exact (Real.sqrt_le_iff.mp (hfinite _ _
      (fun j ω => tsFractionalCarry_le le_rfl hρ₀ hρ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ω)
      (fun j ω => tsFractionalCarry_le hdc hρ₀ hρ
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ω))).2
  have hnorm := norm_haar_integral_le_of_uniform_translate ν F hFi
    (doubledCubeGridShift shift) (B ^ 2) htranslate
  have hcs := functionWindowCorrelation_sq_le (n := n) μ f hfm hfn
  have hsq : functionWindowCorrelation μ f n ^ 2 ≤ B ^ 2 :=
    (hcs.trans (Complex.re_le_norm _)).trans hnorm
  nlinarith [functionWindowCorrelation_nonneg μ f n]

end GelfondSarnak.ArithmeticTools
