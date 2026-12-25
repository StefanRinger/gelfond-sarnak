import GelfondSarnak.ArithmeticTools.TwoSlopesDecay
import GelfondSarnak.ArithmeticTools.TwoSlopesHaar
import GelfondSarnak.ArithmeticTools.TwoSlopesGapStep
import Mathlib.Analysis.Complex.Isometry

/-!
# The scalar pipeline for two slopes

Paper, proof of Lemma `b:two-slopes` (`appendices/integer-window.tex`), last paragraph of
"Isolating the reference vertex" and "Iteration": "For scalar characters the proof needs only the
carry family. […] In the scalar case omit the entry term."

For scalar digit characters the configurations are the carries alone: there are no images and the
transition of one block input is the scalar phase `e(θ_ν)`, the alternating sum over the cube
vertices of the weights of all digit words read in the block. The backward block operator acts
on complex rows by `(L_t)_t ↦ q^{-(a+1)b} ∑_ν e(θ_ν) L_{t_ν}`. This file builds the scalar
configurations, their composition through low and high blocks, the identification of the finite
two-slope cell average of `twoSlopeProduct` with the operator at the incoming carries, the uniform
decay from a strict scalar block gap (two block inputs with common outgoing carries and different
phases), and the moment majorant over the original marginals of the offsets of the reference
slope.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators ComplexConjugate
open GelfondSarnak.Automata

/-! ### Weights of digit words -/

/-- The weight `∑ w(x_i)` of a digit word. -/
def tsWordWeight {q : ℕ} (w : ℕ → ℝ) (z : List (Fin q)) : ℝ := (z.map fun x => w x.val).sum

@[simp] theorem tsWordWeight_append {q : ℕ} (w : ℕ → ℝ) (z z' : List (Fin q)) :
    tsWordWeight w (z ++ z') = tsWordWeight w z + tsWordWeight w z' := by
  simp [tsWordWeight]

theorem tsWordWeight_eq {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (hw : w 0 = 0) (z : List (Fin q)) :
    tsWordWeight w z = weightedDigitSum q w (lsdWordValue z) := by
  unfold lsdWordValue
  rw [weightedDigitSum_ofDigits hq w hw]
  · simp only [tsWordWeight, List.map_map]
    rfl
  · intro d hd
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
    exact x.isLt

/-- The weight of the fixed-length word of `n` is the weighted digit sum of `n mod q^L`. -/
theorem tsWordWeight_fixedLSDWord {q : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (hw : w 0 = 0) (L n : ℕ) :
    tsWordWeight w (fixedLSDWord (by omega : 0 < q) L n) = weightedDigitSum q w (n % q ^ L) := by
  rw [tsWordWeight_eq hq w hw, fixedLSDWord_value]

/-- Sums over the inputs of a product radix split into low and high inputs. -/
theorem sum_carryInput_join {a M T : ℕ} (hM : 0 < M) (f : CarryInput a (M * T) → ℂ) :
    ∑ x, f x = ∑ u : CarryInput a M, ∑ v : CarryInput a T, f (joinCarryInput hM u v) := by
  rw [← (carryInputLowHighEquiv a M T hM).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

/-! ### Scalar configurations -/

section Pipeline

variable {q : ℕ} {O : Type*} [Fintype O] (σ : SlopeProfile O)

/-- The scalar configuration: the carries of the reference label and of all foreign labels at
every vertex. -/
abbrev TSScalarConfig (σ : SlopeProfile O) (a : ℕ) :=
  (CubeVertex a → SlopeCarry a σ.main) × (O → CubeVertex a → SlopeCarry a σ.main)

/-- The outgoing carries of one block input. -/
def tsScalarStep {a R : ℕ} (hR : 0 < R) (state : TSScalarConfig σ a) (D : O → Fin R)
    (u : CarryInput a R) : TSScalarConfig σ a :=
  (fun ω => tsCarry hR σ.main σ.main le_rfl u ⟨0, hR⟩ (state.1 ω) ω,
    fun o ω => tsCarry hR σ.main (σ.foreign o) (σ.foreign_le o) u (D o) (state.2 o ω) ω)

/-- The scalar phase of one block input: the alternating sum over the vertices of the weights of
the words read by all labels. -/
def tsScalarPhase {a R : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ) (length : ℕ)
    (state : TSScalarConfig σ a) (D : O → Fin R) (u : CarryInput a R) : ℝ :=
  ∑ ω : CubeVertex a, (-1 : ℝ) ^ ω.card *
    (tsWordWeight w (tsWord hq length σ.main u 0 (state.1 ω).val ω) +
      ∑ o, tsWordWeight (wf o) (tsWord hq length (σ.foreign o) u (D o).val (state.2 o ω).val ω))

/-- The unitary of one block input: multiplication by `e(-θ_ν)` (its inverse multiplies by
`e(θ_ν)`). -/
def tsScalarUnitary {a R : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ) (length : ℕ)
    (D : O → Fin R) (state : TSScalarConfig σ a) (u : CarryInput a R) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  rotation (Real.fourierChar (-tsScalarPhase σ hq w wf length state D u))

theorem tsScalarUnitary_apply {a R : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ)
    (length : ℕ) (D : O → Fin R) (state : TSScalarConfig σ a) (u : CarryInput a R) (z : ℂ) :
    tsScalarUnitary σ hq w wf length D state u z =
      e (-tsScalarPhase σ hq w wf length state D u) * z := by
  simp only [tsScalarUnitary, rotation_apply, e]

theorem tsScalarUnitary_symm_apply {a R : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ)
    (length : ℕ) (D : O → Fin R) (state : TSScalarConfig σ a) (u : CarryInput a R) (z : ℂ) :
    (tsScalarUnitary σ hq w wf length D state u).symm z =
      e (tsScalarPhase σ hq w wf length state D u) * z := by
  simp only [tsScalarUnitary, rotation_symm, rotation_apply, e, AddChar.map_neg_eq_inv, inv_inv]

/-- The normalized backward average of a word window on complex rows. -/
def tsScalarOperator {a R : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ) (length : ℕ)
    (hR : 0 < R) (D : O → Fin R) (row : TSScalarConfig σ a → ℂ) (state : TSScalarConfig σ a) :
    ℂ :=
  blockRowAverage (fun u => tsScalarUnitary σ hq w wf length D state u)
    (tsScalarStep σ hR state D) row

theorem tsScalarOperator_eq {a R : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ) (length : ℕ)
    (hR : 0 < R) (D : O → Fin R) (row : TSScalarConfig σ a → ℂ) (state : TSScalarConfig σ a) :
    tsScalarOperator σ hq w wf length hR D row state =
      ((Fintype.card (CarryInput a R) : ℂ))⁻¹ *
        ∑ u, e (tsScalarPhase σ hq w wf length state D u) * row (tsScalarStep σ hR state D u) := by
  simp only [tsScalarOperator, blockRowAverage, tsScalarUnitary_symm_apply, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast]

theorem tsScalarOperator_cast_modulus {a R T : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ)
    (length : ℕ) (hRT : R = T) (hR : 0 < R) (hT : 0 < T) (D : O → Fin R)
    (row : TSScalarConfig σ a → ℂ) (state : TSScalarConfig σ a) :
    tsScalarOperator σ hq w wf length hT (fun o => Fin.cast hRT (D o)) row state =
      tsScalarOperator σ hq w wf length hR D row state := by
  subst T
  rfl

/-! ### Composition through a low and a high block -/

omit [Fintype O] in
/-- Paper, proof of `b:two-slopes`: the carries compose through a low block and its upper
block. -/
theorem tsScalarStep_join {a : ℕ} (hq : 2 ≤ q) (l k : ℕ) (state : TSScalarConfig σ a)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k)) :
    tsScalarStep σ (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k))
        state (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
        (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) =
      tsScalarStep σ (pow_pos (by omega : 0 < q) k)
        (tsScalarStep σ (pow_pos (by omega : 0 < q) l) state d u) D v := by
  have hq0 : 0 < q := by omega
  refine Prod.ext ?_ ?_
  · funext ω
    apply Fin.ext
    change slopeQuotient (q ^ l * q ^ k) σ.main _ _ 0 _ ω =
      slopeQuotient (q ^ k) σ.main _ _ 0 (slopeQuotient (q ^ l) σ.main _ _ 0 _ ω) ω
    have h := slopeQuotient_join (pow_pos hq0 l) σ.main u v ⟨0, pow_pos hq0 l⟩
      ⟨0, pow_pos hq0 k⟩ (state.1 ω).val ω
    rw [joinFramedOffsets_zero hq0] at h
    exact h
  · funext o ω
    apply Fin.ext
    exact slopeQuotient_join (pow_pos hq0 l) (σ.foreign o) u v (d o) (D o) (state.2 o ω).val ω

/-- Paper, proof of `b:two-slopes`: the phase of a joined input is the low phase plus the upper
phase at the outgoing carries of the low block. -/
theorem tsScalarPhase_join {a : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ) (l k : ℕ)
    (state : TSScalarConfig σ a) (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k)) :
    tsScalarPhase σ hq w wf (l + k) state (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
        (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) =
      tsScalarPhase σ hq w wf l state d u +
        tsScalarPhase σ hq w wf k (tsScalarStep σ (pow_pos (by omega : 0 < q) l) state d u) D v := by
  have hq0 : 0 < q := by omega
  have hmain (r : ℕ) (ω : CubeVertex a) := tsWord_join hq l k σ.main u v
    ⟨0, pow_pos hq0 l⟩ ⟨0, pow_pos hq0 k⟩ r ω
  rw [joinFramedOffsets_zero hq0] at hmain
  unfold tsScalarPhase
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rw [hmain]
  simp only [joinFramedOffsets, tsWord_join, tsWordWeight_append, tsScalarStep, tsCarry_val,
    Finset.sum_add_distrib]
  ring

/-- Paper, proof of `b:two-slopes`: the backward operator of a joined window is the low operator
applied to the upper operator. -/
theorem tsScalarOperator_join {a : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ) (l k : ℕ)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (row : TSScalarConfig σ a → ℂ) (state : TSScalarConfig σ a) :
    tsScalarOperator σ hq w wf (l + k)
        (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k))
        (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) row state =
      tsScalarOperator σ hq w wf l (pow_pos (by omega : 0 < q) l) d
        (tsScalarOperator σ hq w wf k (pow_pos (by omega : 0 < q) k) D row) state := by
  have hl : 0 < q ^ l := pow_pos (by omega) l
  simp only [tsScalarOperator_eq]
  rw [sum_carryInput_join hl]
  simp_rw [tsScalarPhase_join, tsScalarStep_join σ hq, e_add]
  simp only [card_carryInput, mul_pow, Nat.cast_mul, mul_inv_rev]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem tsScalarOperator_join_of_power {a T : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ)
    (l k : ℕ) (hT : T = q ^ k) (hTpos : 0 < T) (d : O → Fin (q ^ l)) (D : O → Fin T)
    (row : TSScalarConfig σ a → ℂ) (state : TSScalarConfig σ a) :
    tsScalarOperator σ hq w wf (l + k) (Nat.mul_pos (pow_pos (by omega : 0 < q) l) hTpos)
        (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) row state =
      tsScalarOperator σ hq w wf l (pow_pos (by omega : 0 < q) l) d
        (tsScalarOperator σ hq w wf k hTpos D row) state := by
  subst T
  exact tsScalarOperator_join σ hq w wf l k d D row state

/-- Paper, proof of `b:two-slopes`, "Iteration": the backward operator of `m` complete blocks of
`b` digits followed by an upper remainder of `k` digits is the backward block iteration with the
remainder operator as continuation. -/
theorem tsScalarOperator_eq_backwardRowIterate {a : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ)
    (wf : O → ℕ → ℝ) (b k m : ℕ) (D : O → Fin (carryTreeModulus (q ^ b) (q ^ k) m))
    (row : TSScalarConfig σ a → ℂ) (state : TSScalarConfig σ a) :
    tsScalarOperator σ hq w wf (b * m + k)
        (carryTreeModulus_pos (pow_pos (by omega : 0 < q) b) (pow_pos (by omega : 0 < q) k) m)
        D row state =
      backwardRowIterate (fun D' state' => tsScalarUnitary σ hq w wf b D' state')
        (fun D' state' => tsScalarStep σ (pow_pos (by omega : 0 < q) b) state' D')
        (framedOffsetBlocks (pow_pos (by omega : 0 < q) b) (q ^ k) m D)
        (tsScalarOperator σ hq w wf k (pow_pos (by omega : 0 < q) k)
          (framedUpperOffsets (pow_pos (by omega : 0 < q) b) (q ^ k) m D) row) state := by
  induction m generalizing state with
  | zero => simp only [Nat.mul_zero, Nat.zero_add, framedOffsetBlocks, framedUpperOffsets,
      backwardRowIterate, carryTreeModulus]
  | succ m ih =>
      have hR : 0 < q ^ b := pow_pos (by omega) b
      obtain ⟨d, hd⟩ : ∃ d : O → Fin (q ^ b), d = fun o =>
          (finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) (q ^ k) m) hR (D o)).1 := ⟨_, rfl⟩
      obtain ⟨D', hD'⟩ : ∃ D' : O → Fin (carryTreeModulus (q ^ b) (q ^ k) m), D' = fun o =>
          (finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) (q ^ k) m) hR (D o)).2 := ⟨_, rfl⟩
      have hD : D = joinFramedOffsets hR d D' := by
        funext o
        rw [hd, hD']
        exact ((finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) (q ^ k) m) hR).symm_apply_apply
          (D o)).symm
      have hblocks : framedOffsetBlocks hR (q ^ k) (m + 1) D =
          d :: framedOffsetBlocks hR (q ^ k) m D' := by
        rw [hd, hD']; rfl
      have hupper : framedUpperOffsets hR (q ^ k) (m + 1) D =
          framedUpperOffsets hR (q ^ k) m D' := by
        rw [hD']; rfl
      have hlength : b * (m + 1) + k = b + (b * m + k) := by ring
      have hfun := funext fun st => ih D' st
      rw [hblocks, hupper, backwardRowIterate, ← hfun]
      have hgoal : ∀ (n : ℕ) (hn : n = b + (b * m + k))
          (hpos : 0 < carryTreeModulus (q ^ b) (q ^ k) (m + 1)),
          tsScalarOperator σ hq w wf n hpos D row state =
            backwardRowStep (fun D' state' => tsScalarUnitary σ hq w wf b D' state')
              (fun D' state' => tsScalarStep σ (pow_pos (by omega : 0 < q) b) state' D') d
              (tsScalarOperator σ hq w wf (b * m + k)
                (carryTreeModulus_pos (pow_pos (by omega : 0 < q) b)
                  (pow_pos (by omega : 0 < q) k) m) D' row) state := by
        intro n hn hpos
        subst hn
        have h := tsScalarOperator_join_of_power σ hq w wf b (b * m + k)
          (carryTreeModulus_base_power b k m)
          (carryTreeModulus_pos (pow_pos (by omega : 0 < q) b) (pow_pos (by omega : 0 < q) k) m)
          d D' row state
        rw [← hD] at h
        exact h
      exact hgoal _ hlength _

theorem norm_tsScalarOperator_le {a R : ℕ} (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ)
    (length : ℕ) (hR : 0 < R) (D : O → Fin R) (row : TSScalarConfig σ a → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hrow : ∀ t, ‖row t‖ ≤ B) (state : TSScalarConfig σ a) :
    ‖tsScalarOperator σ hq w wf length hR D row state‖ ≤ B :=
  blockRowAverage_norm_le _ _ _ B hB hrow

/-! ### The strict scalar block gap and the uniform decay -/

/-- Paper, proof of `b:two-slopes`, scalar case (strict gap): for every good block of
offsets and every incoming carry configuration there are two block inputs with the same outgoing
carries and different phases. -/
def TSScalarBlockGap (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ) (a b : ℕ)
    (good : (O → Fin (q ^ b)) → Prop) : Prop :=
  ∀ D, good D → ∀ state : TSScalarConfig σ a, ∃ ν ν' : CarryInput a (q ^ b),
    tsScalarStep σ (pow_pos (by omega : 0 < q) b) state D ν =
        tsScalarStep σ (pow_pos (by omega : 0 < q) b) state D ν' ∧
      e (tsScalarPhase σ hq w wf b state D ν) ≠ e (tsScalarPhase σ hq w wf b state D ν')

/-- Paper, proof of `b:two-slopes`, "Iteration": the strict scalar block gap gives one positive
capped loss for every good block, uniformly in the incoming carries and the block lists. -/
theorem ts_scalar_uniform_backward_decay (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ) (a b : ℕ)
    (good : (O → Fin (q ^ b)) → Prop) (hgap : TSScalarBlockGap σ hq w wf a b good) (cap : ℝ)
    (hcap : 0 < cap) :
    ∃ g : ℝ, 0 < g ∧ g ≤ cap ∧ g ≤ 1 ∧
      ∀ (ds : List (O → Fin (q ^ b))) (row : TSScalarConfig σ a → ℂ),
        (∀ t, ‖row t‖ ≤ 1) → ∀ t,
          ‖backwardRowIterate (fun D t => tsScalarUnitary σ hq w wf b D t)
            (fun D t => tsScalarStep σ (pow_pos (by omega : 0 < q) b) t D) ds row t‖ ≤
          Real.exp (-g * (backwardGoodBlockCount good ds : ℝ)) := by
  apply exists_uniform_backward_decay (fun D t => tsScalarUnitary σ hq w wf b D t)
    (fun D t => tsScalarStep σ (pow_pos (by omega : 0 < q) b) t D) good cap hcap
  intro D hD state
  obtain ⟨ν, ν', hstep, hne⟩ := hgap D hD state
  refine ⟨{ν, ν'}, ⟨ν, by simp⟩, tsScalarStep σ (pow_pos (by omega : 0 < q) b) state D ν, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rfl
    · rw [Finset.mem_singleton.mp hx]
      exact hstep.symm
  · intro x hfix
    have h := hfix ⟨ν, by simp⟩ ⟨ν', by simp⟩
    simp only [tsScalarUnitary_apply, tsScalarUnitary_symm_apply] at h
    by_contra hx
    apply hne
    have key : e (tsScalarPhase σ hq w wf b state D ν') * x =
        e (tsScalarPhase σ hq w wf b state D ν) * x := by
      calc e (tsScalarPhase σ hq w wf b state D ν') * x
          = e (tsScalarPhase σ hq w wf b state D ν) *
              (e (-tsScalarPhase σ hq w wf b state D ν) *
                (e (tsScalarPhase σ hq w wf b state D ν') * x)) := by
            rw [← mul_assoc, ← e_add, add_neg_cancel, e_zero, one_mul]
        _ = e (tsScalarPhase σ hq w wf b state D ν) * x := by rw [h]
    exact (mul_right_cancel₀ hx key).symm

/-- Paper, proof of `b:two-slopes`, "Iteration": the scalar operator of `m` complete blocks and
a remainder of `k` digits applied to a row bounded by one is at most `exp(-g·#good)`. -/
theorem norm_tsScalarOperator_le_exp (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : O → ℕ → ℝ) (a b : ℕ)
    (good : (O → Fin (q ^ b)) → Prop) (g : ℝ)
    (hdecay : ∀ (ds : List (O → Fin (q ^ b))) (row : TSScalarConfig σ a → ℂ),
        (∀ t, ‖row t‖ ≤ 1) → ∀ t,
          ‖backwardRowIterate (fun D t => tsScalarUnitary σ hq w wf b D t)
            (fun D t => tsScalarStep σ (pow_pos (by omega : 0 < q) b) t D) ds row t‖ ≤
          Real.exp (-g * (backwardGoodBlockCount good ds : ℝ)))
    (k m : ℕ) (D : O → Fin (carryTreeModulus (q ^ b) (q ^ k) m))
    (row : TSScalarConfig σ a → ℂ) (hrow : ∀ t, ‖row t‖ ≤ 1) (state : TSScalarConfig σ a) :
    ‖tsScalarOperator σ hq w wf (b * m + k)
        (carryTreeModulus_pos (pow_pos (by omega : 0 < q) b) (pow_pos (by omega : 0 < q) k) m)
        D row state‖ ≤
      Real.exp (-g * (backwardGoodBlockCount good
        (framedOffsetBlocks (pow_pos (by omega : 0 < q) b) (q ^ k) m D) : ℝ)) := by
  rw [tsScalarOperator_eq_backwardRowIterate σ hq w wf b k m]
  apply hdecay
  intro t
  exact norm_tsScalarOperator_le σ hq w wf k _ _ _ 1 zero_le_one hrow t

end Pipeline

/-! ### Gap data and the moment majorant -/

section Moments

variable {q s : ℕ} {O' : Type*} [Fintype O'] (j₀ : Fin s)
  (σ : SlopeProfile ({j : Fin s // j ≠ j₀} ⊕ O'))

/-- The constructed data of a strict scalar block gap: one block length, the bad sets of the
foreign offsets of the reference slope with their single-offset budget, and the gap for all
blocks avoiding them. -/
structure TSScalarGapData (hq : 2 ≤ q) (w : ℕ → ℝ) (wf : ({j : Fin s // j ≠ j₀} ⊕ O') → ℕ → ℝ)
    (a : ℕ) where
  blockLength : ℕ
  blockLength_pos : 0 < blockLength
  bad : Fin s → Finset (Fin (q ^ blockLength))
  bad_fraction : ∀ j, j ≠ j₀ →
    ((bad j).card : ℝ) / (q ^ blockLength : ℕ) ≤ 1 / (8 * (s : ℝ))
  gap : TSScalarBlockGap σ hq w wf a blockLength (tsLabelGood j₀ bad)

/-- Paper, proof of `b:two-slopes`, "Iteration", scalar case: the square root of the scalar
operator at any length is bounded by the single-offset moment majorant of the upper offsets of
the reference slope. The low half of the digits is a continuation of norm at most one. -/
theorem TSScalarGapData.exists_moment_bound {hq : 2 ≤ q} {w : ℕ → ℝ}
    {wf : ({j : Fin s // j ≠ j₀} ⊕ O') → ℕ → ℝ} {a : ℕ} (data : TSScalarGapData j₀ σ hq w wf a) :
    ∃ g : ℝ, 0 < g ∧ (s : ℝ) * g ≤ 1 ∧ g ≤ 1 ∧
      ∀ (ell : ℕ) (D : Fin s → Fin (q ^ (ell / 2) * q ^ (ell - ell / 2)))
        (E : O' → Fin (q ^ (ell / 2) * q ^ (ell - ell / 2))) (state : TSScalarConfig σ a),
        Real.sqrt ‖tsScalarOperator σ hq w wf ell
          (Nat.mul_pos (pow_pos (by omega : 0 < q) (ell / 2))
            (pow_pos (by omega : 0 < q) (ell - ell / 2)))
          (tsOffsets j₀ D E) (fun _ => 1) state‖ ≤
          automataOffsetMomentMajorant (m := halfWindowBlockCount ell data.blockLength)
            (pow_pos (by omega : 0 < q) data.blockLength) j₀ data.bad
            (fun j => (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2))
              (pow_pos (by omega : 0 < q) (ell / 2)) (D j)).2) g := by
  have hs : (0 : ℝ) < s := by exact_mod_cast Nat.zero_lt_of_lt j₀.isLt
  obtain ⟨g, hg, hcap, hg1, hdecay⟩ := ts_scalar_uniform_backward_decay σ hq w wf a
    data.blockLength (tsLabelGood j₀ data.bad) data.gap (1 / (s : ℝ)) (one_div_pos.mpr hs)
  refine ⟨g, hg, ?_, hg1, ?_⟩
  · have h := (le_div_iff₀ hs).mp hcap
    simpa only [mul_comm] using h
  intro ell D E state
  let b := data.blockLength
  have hq0 : 0 < q := by omega
  have hR : 0 < q ^ b := pow_pos hq0 b
  have hlo : 0 < q ^ (ell / 2) := pow_pos hq0 _
  have hhi : 0 < q ^ (ell - ell / 2) := pow_pos hq0 _
  let low (j : Fin s) : Fin (q ^ (ell / 2)) :=
    (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo (D j)).1
  let high (j : Fin s) : Fin (q ^ (ell - ell / 2)) :=
    (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo (D j)).2
  let lowE (o : O') : Fin (q ^ (ell / 2)) :=
    (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo (E o)).1
  let highE (o : O') : Fin (q ^ (ell - ell / 2)) :=
    (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo (E o)).2
  -- the upper half: complete blocks and a remainder
  let hi := ell - ell / 2
  let k := hi % b
  let m := hi / b
  have hlength : b * m + k = hi := by
    simpa only [m, k, Nat.add_comm] using Nat.mod_add_div hi b
  have hmodulus : carryTreeModulus (q ^ b) (q ^ k) m = q ^ hi := by
    rw [carryTreeModulus_base_power, hlength]
  let high' (j : Fin s) : Fin (carryTreeModulus (q ^ b) (q ^ k) m) :=
    Fin.cast hmodulus.symm (high j)
  let highE' (o : O') : Fin (carryTreeModulus (q ^ b) (q ^ k) m) :=
    Fin.cast hmodulus.symm (highE o)
  have hupper (t : TSScalarConfig σ a) :
      ‖tsScalarOperator σ hq w wf hi hhi (tsOffsets j₀ high highE) (fun _ => 1) t‖ ≤
        Real.exp (-g * (backwardGoodBlockCount (automataGoodBlock j₀ data.bad)
          (List.ofFn (fun h j => radixPrefix hR m (high' j) h)) : ℝ)) := by
    have hbound := norm_tsScalarOperator_le_exp σ hq w wf a b (tsLabelGood j₀ data.bad) g hdecay
      k m (tsOffsets j₀ high' highE') (fun _ => 1) (fun _ => by simp) t
    have hblocks : framedOffsetBlocks hR (q ^ k) m (tsOffsets j₀ high' highE') =
        List.ofFn (fun h o => radixPrefix hR m (tsOffsets j₀ high' highE' o) h) := by
      rw [framedOffsetBlocks_eq_ofFn]
      apply congrArg List.ofFn
      funext h o
      apply Fin.ext
      exact (radixPrefix_apply_val hR m _ h).symm
    rw [hblocks, tsLabelGood_count_eq hR j₀ data.bad high' highE'] at hbound
    have hop : tsScalarOperator σ hq w wf (b * m + k)
        (carryTreeModulus_pos (pow_pos hq0 b) (pow_pos hq0 k) m)
        (tsOffsets j₀ high' highE') (fun _ => 1) t =
        tsScalarOperator σ hq w wf hi hhi (tsOffsets j₀ high highE) (fun _ => 1) t := by
      have hfun : tsOffsets j₀ high' highE' =
          fun o => Fin.cast hmodulus.symm (tsOffsets j₀ high highE o) := by
        funext o
        rcases o with j | o <;> rfl
      rw [hfun, tsScalarOperator_cast_modulus σ hq w wf (b * m + k) hmodulus.symm hhi]
      rw [hlength]
    rw [hop] at hbound
    exact hbound
  -- the low half is a continuation of norm at most one
  have hjoin : joinFramedOffsets hlo (tsOffsets j₀ low lowE) (tsOffsets j₀ high highE) =
      tsOffsets j₀ D E := by
    funext o
    rcases o with j | o
    · exact (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo).symm_apply_apply (D j.val)
    · exact (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo).symm_apply_apply (E o)
  have hsplit := tsScalarOperator_join σ hq w wf (ell / 2) (ell - ell / 2)
    (tsOffsets j₀ low lowE) (tsOffsets j₀ high highE) (fun _ => 1) state
  have hlen : ell / 2 + (ell - ell / 2) = ell := Nat.add_sub_of_le (Nat.div_le_self ell 2)
  rw [hjoin, hlen] at hsplit
  have hexp_nonneg : 0 ≤ Real.exp (-g * (backwardGoodBlockCount (automataGoodBlock j₀ data.bad)
      (List.ofFn (fun h j => radixPrefix hR m (high' j) h)) : ℝ)) := (Real.exp_pos _).le
  have hfull : ‖tsScalarOperator σ hq w wf ell (Nat.mul_pos hlo hhi) (tsOffsets j₀ D E)
      (fun _ => 1) state‖ ≤
      Real.exp (-g * (backwardGoodBlockCount (automataGoodBlock j₀ data.bad)
        (List.ofFn (fun h j => radixPrefix hR m (high' j) h)) : ℝ)) := by
    rw [hsplit]
    exact norm_tsScalarOperator_le σ hq w wf (ell / 2) hlo _ _ _ hexp_nonneg hupper state
  have hroot := Real.sqrt_le_sqrt hfull
  rw [← Real.exp_half] at hroot
  have hmajorant := exp_automataGoodBlockCount_half_le_majorant (m := m) hR j₀ data.bad high' g
    hg.le
  have hcastmaj : automataOffsetMomentMajorant (m := m) hR j₀ data.bad high' g =
      automataOffsetMomentMajorant (m := m) hR j₀ data.bad high g :=
    automataOffsetMomentMajorant_cast_modulus hR j₀ data.bad hmodulus.symm high g
  rw [hcastmaj] at hmajorant
  calc Real.sqrt ‖tsScalarOperator σ hq w wf ell (Nat.mul_pos hlo hhi) (tsOffsets j₀ D E)
        (fun _ => 1) state‖
      ≤ Real.exp (-g * (backwardGoodBlockCount (automataGoodBlock j₀ data.bad)
          (List.ofFn (fun h j => radixPrefix hR m (high' j) h)) : ℝ) / 2) := hroot
    _ ≤ _ := hmajorant

end Moments

end GelfondSarnak.ArithmeticTools
