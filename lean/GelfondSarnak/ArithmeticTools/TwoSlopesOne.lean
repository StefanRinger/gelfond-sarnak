import GelfondSarnak.ArithmeticTools.Statements

/-!
# Lemma `b:two-slopes` with one slope

Paper, Lemma `b:two-slopes` (`appendices/integer-window.tex`), case `c = d = 1`, `J' = 0`:
"Apply Lemma `b:two-slopes` with `c = 1`, `J = s` and `J' = 0`" is the content of
`b:finite-window`; conversely, the one-slope case of `b:two-slopes` is exactly the
finite-state window contraction (`b:finite-window`,
`Automata.finite_state_window_contraction`) for automaton entries and the random-offset power
saving (`b:lem-randomoffsets`, `randomOffsetPowerSaving`) for scalar digit characters.
This file identifies the product `B` of `TwoSlopesTableBound` with the products used there.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open scoped BigOperators ComplexConjugate
open MeasureTheory MeasureTheory.Measure
open GelfondSarnak.Automata

universe u v

/-- The readout `⌊Q{y}⌋` depends only on `y` modulo one. -/
theorem windowReadout_eq_of_coe_eq (Q : ℕ) {y y' : ℝ}
    (h : (y : UnitAddCircle) = (y' : UnitAddCircle)) :
    windowReadout Q y = windowReadout Q y' := by
  have key : ∀ t : ℝ, windowReadout Q t = windowReadout Q (circleRepresentative (t : UnitAddCircle)) := by
    intro t
    rw [circleRepresentative_coe]
    simp only [windowReadout, Int.fract_fract]
  rw [key y, key y', h]

/-- The coercion to the circle commutes with finite sums. -/
theorem unitAddCircle_coe_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : UnitAddCircle) = ∑ i ∈ s, ((r i : ℝ) : UnitAddCircle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddCircle.coe_add, ih]

/-- Iterated conjugation of a pure phase changes its sign `n` times. -/
theorem conjugatePow_e (n : ℕ) (θ : ℝ) : conjugatePow n (e θ) = e ((-1 : ℝ) ^ n * θ) := by
  induction n with
  | zero => simp [conjugatePow]
  | succ n ih =>
    rw [conjugatePow, ih, ← e_neg, pow_succ]
    congr 1
    ring

/-- With `c = d = 1` and no labels of the second slope, the product of `b:two-slopes` is the
Haar cell product of `Automata.finite_state_window_contraction`. -/
theorem twoSlopeProduct_one_eq_haarCellProduct {G : Type*} [AddCommGroup G]
    (ι : G →+ UnitAddCircle) (Q : ℕ) {J : ℕ} (table : Fin J → ℕ → ℂ)
    (table' : Fin 0 → ℕ → ℂ) (β : Fin J → ℝ) (β' : Fin 0 → ℝ) :
    twoSlopeProduct ι Q 1 1 table table' β β' = haarCellProduct ι Q table β := by
  funext x
  simp [twoSlopeProduct, haarCellProduct, cellWindowProduct]

/-- The cube of a product of scalar digit windows with one slope is the exponential of the real
cube phase of `lem:randomoffsets`. -/
theorem functionCube_scalar_eq_e_haarCubePhase {G : Type*} [AddCommGroup G]
    (ι : G →+ UnitAddCircle) (q Q : ℕ) {J a : ℕ} (w : Fin J → ℕ → ℝ)
    (table' : Fin 0 → ℕ → ℂ) (β : Fin J → ℝ) (β' : Fin 0 → ℝ) (z : Fin a → G) (x : G) :
    functionCube (twoSlopeProduct ι Q 1 1 (fun j => digitCharacter q (w j)) table' β β') z x =
      e (haarCubePhase ι q Q w β x z) := by
  classical
  have hreadout : ∀ (ω : CubeVertex a) (j : Fin J),
      windowReadout Q (((1 : ℕ) : ℝ) * circleRepresentative (ι (x + ∑ i ∈ ω, z i)) + β j) =
        windowReadout Q (circleRepresentative (ι x) +
          ∑ i ∈ ω, circleRepresentative (ι (z i)) + β j) := by
    intro ω j
    apply windowReadout_eq_of_coe_eq
    rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_add, unitAddCircle_coe_sum]
    simp only [Nat.cast_one, one_mul, coe_circleRepresentative, map_add, _root_.map_sum]
  unfold functionCube haarCubePhase realCubePhase cubeSignedSum
  simp only [twoSlopeProduct, Finset.univ_eq_empty, Finset.prod_empty, mul_one, hreadout,
    digitCharacter, ← e_sum, conjugatePow_e]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.mul_sum]

/-- `haarWindowCorrelation` of `lem:randomoffsets` is the cube correlation `𝒜(B)` of the scalar
one-slope product. -/
theorem haarWindowCorrelation_eq_functionWindowCorrelation {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] (μ : Measure G) (ι : G →+ UnitAddCircle) (q Q : ℕ) {J : ℕ}
    (w : Fin J → ℕ → ℝ) (table' : Fin 0 → ℕ → ℂ) (β : Fin J → ℝ) (β' : Fin 0 → ℝ) (n : ℕ) :
    haarWindowCorrelation μ ι q Q w β n =
      functionWindowCorrelation μ
        (twoSlopeProduct ι Q 1 1 (fun j => digitCharacter q (w j)) table' β β') n := by
  unfold haarWindowCorrelation functionWindowCorrelation
  simp_rw [functionCube_scalar_eq_e_haarCubePhase]

/-- With `Q₀ = Q` the residues of `lem:randomoffsets` are the cell offsets. -/
theorem windowResiduesModulo_self {s Q : ℕ} (hQ : 0 < Q) (c : Fin s → ℝ) :
    windowResiduesModulo hQ Q c = windowOffsetResidues hQ c := by
  funext j
  apply Fin.ext
  simp only [windowResiduesModulo, windowOffsetResidues]
  exact Nat.mod_eq_of_lt (windowReadout_lt hQ (c j))

/-- The cell offsets of measurable real offsets are measurable. -/
theorem measurable_windowOffsetResidues_of {Ω : Type*} [MeasurableSpace Ω] {s Q : ℕ}
    (hQ : 0 < Q) (β : Ω → Fin s → ℝ) (j : Fin s) (hβ : Measurable fun ω => β ω j) :
    Measurable (fun ω => windowOffsetResidues hQ (β ω) j) := by
  have heq : (fun ω => windowOffsetResidues hQ (β ω) j) =
      (fun r : ℕ => if h : r < Q then (⟨r, h⟩ : Fin Q) else ⟨0, hQ⟩) ∘
        windowReadout Q ∘ (fun ω => β ω j) := by
    funext ω
    simp only [Function.comp_apply, windowOffsetResidues, windowReadout_lt hQ (β ω j), dite_true]
  rw [heq]
  exact (measurable_of_countable _).comp ((measurable_windowReadout Q).comp hβ)

/-- Paper: `b:two-slopes`, one slope (`c = d = 1`, `J' = 0`), automaton entries. This is
`Automata.finite_state_window_contraction` (`b:finite-window`). -/
theorem twoSlopes_automaton_oneSlope (n q : ℕ) (hq : 2 ≤ q) (J : ℕ)
    (S : Fin J → Type) [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    (M : ∀ j, Automaton q (S j)) (F : ∀ j, ResetFrame (M j))
    (S' : Fin 0 → Type) [∀ j, Fintype (S' j)] [∀ j, DecidableEq (S' j)]
    (M' : ∀ j, Automaton q (S' j)) (F' : ∀ j, ResetFrame (M' j)) (selected : Fin J) :
    ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧
      AutomatonTwoSlopesBound.{u, v} hq F F' selected n 1 1 ζ K := by
  obtain ⟨saving, constant, hsaving, hconstant, hbound⟩ :=
    finite_state_window_contraction.{u, v} F hq selected n
  refine ⟨saving, constant, hsaving, hconstant, ?_⟩
  intro ℓ centered hcentered parity incoming outgoing history centered' parity' incoming'
    outgoing' history' Group _ _ _ _ measure _ _ embedding hembedding shift hshift
    Ω _ P _ E β β' hβ hβmeasurable C hC
  simp only [twoSlopeProduct_one_eq_haarCellProduct]
  exact hbound Group Ω measure P E centered hcentered parity incoming outgoing history ℓ
    embedding hembedding β hβ shift hshift
    (fun j _ => measurable_windowOffsetResidues_of (pow_pos (by omega : 0 < q) ℓ) β j
      (hβmeasurable j))
    C hC

/-- Paper: `b:two-slopes`, last sentence, one slope (`c = d = 1`, `J' = 0`): scalar digit
characters with an active reference character. This is `randomOffsetPowerSaving`
(`b:lem-randomoffsets`) with `Q₀ = Q = q^ℓ`. -/
theorem twoSlopes_scalar_oneSlope (n q : ℕ) (hq : 2 ≤ q) (J : ℕ) (selected : Fin J)
    (w : Fin J → ℕ → ℝ) (w' : Fin 0 → ℕ → ℝ) (hw : ∀ j, w j 0 = 0)
    (hactive : 0 < carryDefect q (w selected)) :
    ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧ ScalarTwoSlopesBound.{u, v} q hq w w' selected n 1 1 ζ K := by
  have hJ : 0 < J := Nat.zero_lt_of_lt selected.isLt
  refine ⟨carrySavingExponent (n + 1) J q (w selected),
    Real.exp (3 * carryRate (n + 1) J q (w selected) / 8),
    carrySavingExponent_pos hJ hq (w selected) hactive, Real.exp_pos _, ?_⟩
  intro ℓ Group _ _ _ _ measure _ _ embedding hembedding shift hshift
    Ω _ P _ E β β' hβ hβmeasurable C hC
  have hQ : 0 < q ^ ℓ := pow_pos (by omega) ℓ
  have hmarginal : ∀ j, j ≠ selected → OriginalMarginalBound P E
      (fun ω => windowResiduesModulo hQ (q ^ ℓ) (β ω) j) (max 1 C) := by
    intro j hj
    have heq : (fun ω => windowResiduesModulo hQ (q ^ ℓ) (β ω) j) =
        (fun ω => windowOffsetResidues hQ (β ω) j) := by
      funext ω
      rw [windowResiduesModulo_self]
    rw [heq]
    exact originalMarginalBound_mono_constant P E _ (le_max_right 1 C) (hC j hj)
  have h := (randomOffsetPowerSaving (n := n) P E measure hq hQ ℓ dvd_rfl embedding hembedding
    shift hshift w hw selected hactive β hβmeasurable hβ (max 1 C) (le_max_left 1 C)
    hmarginal).2
  have hcorrelation : ∀ ω, functionWindowCorrelation measure
      (twoSlopeProduct embedding (q ^ ℓ) 1 1 (fun j => digitCharacter q (w j))
        (fun j => digitCharacter q (w' j)) (β ω) (β' ω)) n =
      haarWindowCorrelation measure embedding q (q ^ ℓ) w (β ω) n := fun ω =>
    (haarWindowCorrelation_eq_functionWindowCorrelation measure embedding q (q ^ ℓ) w
      (fun j => digitCharacter q (w' j)) (β ω) (β' ω) n).symm
  simp only [hcorrelation]
  simpa only [mul_assoc] using h

end GelfondSarnak.ArithmeticTools
