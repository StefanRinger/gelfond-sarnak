import GelfondSarnak.Automata.SlopeFramed
import GelfondSarnak.Automata.EntryConfiguration

/-!
# Configurations and backward operators for labels of several slopes

Paper, proof of Lemma `b:two-slopes` (`appendices/integer-window.tex`), paragraph "Entry and
continuation": "the low word at a vertex `I` and a label of slope `e ∈ {c, d}` and integer offset
`D` is read from `e(u₀ + ∑_{i∈I}u_i) + D + r_I mod Q`, `0 ≤ r_I ≤ C₀`, `C₀ = (a+2)c` […] For one
block of `b` digits with incoming images and carries fixed, an input tuple `ν` yields a tensor
unitary `M_ν` and outgoing images and carries `t_ν`. The backward operator on continuation rows
acts by `(L_t)_t ↦ q^{-(a+1)b}∑_ν L_{t_ν}M_ν`."

This file generalizes the one-slope objects of `Automata/FramedWordComposition.lean`,
`Automata/FramedRadixComposition.lean`, `Automata/FramedRadixOperator.lean`,
`Automata/FramedTreeIteration.lean`, `Automata/FramedEntryCube.lean` and
`Automata/EntryConfiguration.lean` (one slope, carries `< a + 2`) and of
`Automata/SlopeFramed.lean` (two slopes, one foreign label) to a reference label of slope
`σ.main` and an arbitrary finite family of foreign labels with slopes `σ.foreign o ≤ σ.main`.
All carries are bounded by the common bound `C₀ = (a+2)·σ.main`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata

/-- The slopes of the reference label and of the foreign labels (Paper, `b:two-slopes`: the
reference has slope `c`, the foreign labels slope `c` or `d < c`). -/
structure SlopeProfile (O : Type*) where
  main : ℕ
  foreign : O → ℕ
  foreign_le : ∀ o, foreign o ≤ main

/-- Paper, proof of `b:two-slopes`: "It persists in every block of radix `R`". For a slope
`e ≤ c`, inputs and offset below `R` and an incoming carry at most `(a+2)c`, the outgoing carry is
again at most `(a+2)c`. -/
theorem slopeQuotient_le_of_le {a R : ℕ} (hR : 0 < R) {c e x₀ : ℕ} {x : Fin a → ℕ} {d r : ℕ}
    (hec : e ≤ c) (hx₀ : x₀ < R) (hx : ∀ i, x i < R) (hd : d < R)
    (hr : r ≤ slopeCarryBound a c) (ω : CubeVertex a) :
    slopeQuotient R e x₀ x d r ω ≤ slopeCarryBound a c := by
  have hsum : (∑ i, x i) + a ≤ a * R := by
    have hh : (∑ i : Fin a, (x i + 1)) ≤ ∑ _i : Fin a, R :=
      Finset.sum_le_sum fun i _ => Nat.succ_le_of_lt (hx i)
    simpa [Finset.sum_add_distrib] using hh
  have hsub : (∑ i ∈ ω, x i) ≤ ∑ i, x i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ω) (by intros; exact Nat.zero_le _)
  have hin : x₀ + ∑ i ∈ ω, x i + (a + 1) ≤ (a + 1) * R := by nlinarith
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hR).2
  unfold slopeTotal
  unfold slopeCarryBound at hr ⊢
  have h1 : e * (x₀ + ∑ i ∈ ω, x i) + e * (a + 1) ≤ e * ((a + 1) * R) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left e hin
  have h2 : e * (a + 1) ≤ (a + 2) * c := by nlinarith
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have h3 : R' * (e * (a + 1)) ≤ R' * ((a + 2) * c) := Nat.mul_le_mul_left _ h2
  nlinarith

/-- The word read by a label of slope `e` at one vertex. -/
def tsWord {q a R : ℕ} (hq : 2 ≤ q) (length e : ℕ) (u : CarryInput a R) (d r : ℕ)
    (ω : CubeVertex a) : List (Fin q) :=
  fixedLSDWord (by omega) length (slopeTotal e u.1.val (fun i => (u.2 i).val) d r ω)

/-- The outgoing carry of a label of slope `e ≤ c`, in the common carry type. -/
def tsCarry {a R : ℕ} (hR : 0 < R) (c e : ℕ) (hec : e ≤ c) (u : CarryInput a R) (d : Fin R)
    (r : SlopeCarry a c) (ω : CubeVertex a) : SlopeCarry a c :=
  ⟨slopeQuotient R e u.1.val (fun i => (u.2 i).val) d.val r.val ω,
    Nat.lt_succ_of_le (slopeQuotient_le_of_le hR hec u.1.isLt (fun i => (u.2 i).isLt) d.isLt
      (Nat.le_of_lt_succ r.isLt) ω)⟩

@[simp] theorem tsCarry_val {a R : ℕ} (hR : 0 < R) (c e : ℕ) (hec : e ≤ c)
    (u : CarryInput a R) (d : Fin R) (r : SlopeCarry a c) (ω : CubeVertex a) :
    (tsCarry hR c e hec u d r ω).val =
      slopeQuotient R e u.1.val (fun i => (u.2 i).val) d.val r.val ω := rfl

/-- Joining a low and a high block: the word splits and the carry of the low block enters the
high block. -/
theorem tsWord_join {q a : ℕ} (hq : 2 ≤ q) (l k e : ℕ)
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k)) (dl : Fin (q ^ l)) (dh : Fin (q ^ k))
    (r : ℕ) (ω : CubeVertex a) :
    tsWord hq (l + k) e (joinCarryInput (pow_pos (by omega : 0 < q) l) u v)
        ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (dl, dh)).val r ω =
      tsWord hq l e u dl.val r ω ++
        tsWord hq k e v dh.val (slopeQuotient (q ^ l) e u.1.val (fun i => (u.2 i).val) dl.val r ω)
          ω :=
  ResetFrame.fixedLSDWord_slopeJoin hq l k e u v dl dh r ω

theorem joinFramedOffsets_zero {q l k : ℕ} (hq : 0 < q) :
    ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos hq l)).symm
      (⟨0, pow_pos hq l⟩, ⟨0, pow_pos hq k⟩)).val = 0 := by
  change 0 + q ^ l * 0 = 0
  omega

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))
  (σ : SlopeProfile O)

/-! ### Block configurations at minimal images -/

/-- Minimal images of all labels at every vertex, with their carries. -/
abbrev TSConfig (_F : ResetFrame M) (_Ff : (o : O) → ResetFrame (Mf o)) (σ : SlopeProfile O)
    (a : ℕ) :=
  (CubeVertex a → ResetFrame.Image (M := M)) ×
    ((o : O) → CubeVertex a → ResetFrame.Image (M := Mf o)) ×
    (CubeVertex a → SlopeCarry a σ.main) × (O → CubeVertex a → SlopeCarry a σ.main)

/-- The configuration after a word window of arbitrary length and radix. -/
def tsConfigStep {a R : ℕ} (hq : 2 ≤ q) (length : ℕ) (hR : 0 < R) (state : TSConfig F Ff σ a)
    (D : O → Fin R) (u : CarryInput a R) : TSConfig F Ff σ a :=
  (fun ω => F.act (state.1 ω) (tsWord hq length σ.main u 0 (state.2.2.1 ω).val ω),
    fun o ω => (Ff o).act (state.2.1 o ω)
      (tsWord hq length (σ.foreign o) u (D o).val (state.2.2.2 o ω).val ω),
    fun ω => tsCarry hR σ.main σ.main le_rfl u ⟨0, hR⟩ (state.2.2.1 ω) ω,
    fun o ω => tsCarry hR σ.main (σ.foreign o) (σ.foreign_le o) u (D o) (state.2.2.2 o ω) ω)

/-- The transition arrays of a word window. -/
def tsAction {a R : ℕ} (hq : 2 ≤ q) (length : ℕ) (state : TSConfig F Ff σ a) (D : O → Fin R)
    (u : CarryInput a R) : F.FramedControlGroup Ff a :=
  (fun ω => F.groupTransition (state.1 ω) (tsWord hq length σ.main u 0 (state.2.2.1 ω).val ω),
    fun o ω => (Ff o).groupTransition (state.2.1 o ω)
      (tsWord hq length (σ.foreign o) u (D o).val (state.2.2.2 o ω).val ω))

/-- The centred unitary of one input. -/
def tsUnitary {a R : ℕ} (hq : 2 ≤ q) (length : ℕ) (D : O → Fin R) (state : TSConfig F Ff σ a)
    (u : CarryInput a R) : F.FramedCenteredSpace Ff hq a ≃ₗᵢ[ℝ] F.FramedCenteredSpace Ff hq a :=
  normalCenteredReal (F.framedControlL2 Ff a) (F.framedControlKernel Ff hq a)
    (tsAction F Ff σ hq length state D u)

/-- The normalized backward average of a word window. -/
def tsWordOperator {a R : ℕ} (hq : 2 ≤ q) (length : ℕ) (hR : 0 < R) (D : O → Fin R)
    (row : TSConfig F Ff σ a → F.FramedCenteredSpace Ff hq a) (state : TSConfig F Ff σ a) :
    F.FramedCenteredSpace Ff hq a :=
  blockRowAverage (fun u => tsUnitary F Ff σ hq length D state u)
    (tsConfigStep F Ff σ hq length hR state D) row

omit [Fintype O] in
/-- Paper, proof of `b:two-slopes`: images and carries compose through a low block and its
upper block. -/
theorem tsConfigStep_join {a : ℕ} (hq : 2 ≤ q) (l k : ℕ) (state : TSConfig F Ff σ a)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k)) :
    tsConfigStep F Ff σ hq (l + k)
        (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k)) state
        (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
        (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) =
      tsConfigStep F Ff σ hq k (pow_pos (by omega : 0 < q) k)
        (tsConfigStep F Ff σ hq l (pow_pos (by omega : 0 < q) l) state d u) D v := by
  have hq0 : 0 < q := by omega
  have hmain (r : ℕ) (ω : CubeVertex a) := tsWord_join hq l k σ.main u v
    ⟨0, pow_pos hq0 l⟩ ⟨0, pow_pos hq0 k⟩ r ω
  rw [joinFramedOffsets_zero hq0] at hmain
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext ω
    change F.act (state.1 ω) _ = F.act (F.act (state.1 ω) _) _
    rw [hmain, F.act_append]
    rfl
  · funext o ω
    change (Ff o).act (state.2.1 o ω) _ = (Ff o).act ((Ff o).act (state.2.1 o ω) _) _
    simp only [joinFramedOffsets]
    rw [tsWord_join, (Ff o).act_append]
    rfl
  · funext ω
    apply Fin.ext
    change slopeQuotient (q ^ l * q ^ k) σ.main _ _ 0 _ ω =
      slopeQuotient (q ^ k) σ.main _ _ 0 (slopeQuotient (q ^ l) σ.main _ _ 0 _ ω) ω
    have h := slopeQuotient_join (pow_pos hq0 l) σ.main u v ⟨0, pow_pos hq0 l⟩
      ⟨0, pow_pos hq0 k⟩ (state.2.2.1 ω).val ω
    rw [joinFramedOffsets_zero hq0] at h
    exact h
  · funext o ω
    apply Fin.ext
    exact slopeQuotient_join (pow_pos hq0 l) (σ.foreign o) u v (d o) (D o) (state.2.2.2 o ω).val ω

omit [Fintype O] in
/-- Paper, proof of `b:two-slopes`: the transition arrays compose in cocycle order. -/
theorem tsAction_join {a : ℕ} (hq : 2 ≤ q) (l k : ℕ) (state : TSConfig F Ff σ a)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k)) :
    tsAction F Ff σ hq (l + k) state (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
        (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) =
      tsAction F Ff σ hq k (tsConfigStep F Ff σ hq l (pow_pos (by omega : 0 < q) l) state d u)
          D v * tsAction F Ff σ hq l state d u := by
  have hq0 : 0 < q := by omega
  have hmain (r : ℕ) (ω : CubeVertex a) := tsWord_join hq l k σ.main u v
    ⟨0, pow_pos hq0 l⟩ ⟨0, pow_pos hq0 k⟩ r ω
  rw [joinFramedOffsets_zero hq0] at hmain
  refine Prod.ext ?_ ?_
  · funext ω
    change F.groupTransition (state.1 ω) _ =
      F.groupTransition (F.act (state.1 ω) _) _ * F.groupTransition (state.1 ω) _
    rw [hmain, F.groupTransition_append]
    rfl
  · funext o ω
    change (Ff o).groupTransition (state.2.1 o ω) _ =
      (Ff o).groupTransition ((Ff o).act (state.2.1 o ω) _) _ *
        (Ff o).groupTransition (state.2.1 o ω) _
    simp only [joinFramedOffsets]
    rw [tsWord_join, (Ff o).groupTransition_append]
    rfl

/-- Paper, proof of `b:two-slopes`: the backward operator of a joined window is the low operator
applied to the upper operator. -/
theorem tsWordOperator_join {a : ℕ} (hq : 2 ≤ q) (l k : ℕ)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (row : TSConfig F Ff σ a → F.FramedCenteredSpace Ff hq a) (state : TSConfig F Ff σ a) :
    tsWordOperator F Ff σ hq (l + k)
        (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k))
        (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) row state =
      tsWordOperator F Ff σ hq l (pow_pos (by omega : 0 < q) l) d
        (tsWordOperator F Ff σ hq k (pow_pos (by omega : 0 < q) k) D row) state := by
  unfold tsWordOperator blockRowAverage tsUnitary
  rw [← (carryInputLowHighEquiv a (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm.sum_comp
    (fun choice =>
      (normalCenteredReal (F.framedControlL2 Ff a) (F.framedControlKernel Ff hq a)
        (tsAction F Ff σ hq (l + k) state
          (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) choice)).symm
        (row (tsConfigStep F Ff σ hq (l + k)
          (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k)) state
          (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) choice)))]
  rw [Fintype.sum_prod_type]
  change _ • (∑ u : CarryInput a (q ^ l), ∑ v : CarryInput a (q ^ k),
    (normalCenteredReal (F.framedControlL2 Ff a) (F.framedControlKernel Ff hq a)
      (tsAction F Ff σ hq (l + k) state (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
        (joinCarryInput (pow_pos (by omega : 0 < q) l) u v))).symm
      (row (tsConfigStep F Ff σ hq (l + k)
        (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k)) state
        (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
        (joinCarryInput (pow_pos (by omega : 0 < q) l) u v)))) = _
  simp_rw [tsConfigStep_join, tsAction_join, normalCenteredReal_mul_symm]
  simp only [card_carryInput, mul_pow, Nat.cast_mul, mul_inv_rev]
  simp_rw [map_smul, map_sum, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_comm]

/-- A radix composition with an explicitly identified upper base power. -/
theorem tsWordOperator_join_of_power {a T : ℕ} (hq : 2 ≤ q) (l k : ℕ)
    (hT : T = q ^ k) (hTpos : 0 < T) (d : O → Fin (q ^ l)) (D : O → Fin T)
    (row : TSConfig F Ff σ a → F.FramedCenteredSpace Ff hq a) (state : TSConfig F Ff σ a) :
    tsWordOperator F Ff σ hq (l + k) (Nat.mul_pos (pow_pos (by omega : 0 < q) l) hTpos)
        (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) row state =
      tsWordOperator F Ff σ hq l (pow_pos (by omega : 0 < q) l) d
        (tsWordOperator F Ff σ hq k hTpos D row) state := by
  subst T
  exact tsWordOperator_join F Ff σ hq l k d D row state

/-- Paper, proof of `b:two-slopes`, paragraph "Iteration": the backward operator of `m` complete
blocks of `b` digits followed by an upper remainder of `k` digits is the backward block iteration
with the remainder operator as continuation. -/
theorem tsWordOperator_eq_backwardRowIterate {a : ℕ} (hq : 2 ≤ q) (b k m : ℕ)
    (D : O → Fin (carryTreeModulus (q ^ b) (q ^ k) m))
    (row : TSConfig F Ff σ a → F.FramedCenteredSpace Ff hq a) (state : TSConfig F Ff σ a) :
    tsWordOperator F Ff σ hq (b * m + k)
        (carryTreeModulus_pos (pow_pos (by omega : 0 < q) b) (pow_pos (by omega : 0 < q) k) m)
        D row state =
      backwardRowIterate (fun D' state' => tsUnitary F Ff σ hq b D' state')
        (fun D' state' => tsConfigStep F Ff σ hq b (pow_pos (by omega : 0 < q) b) state' D')
        (framedOffsetBlocks (pow_pos (by omega : 0 < q) b) (q ^ k) m D)
        (tsWordOperator F Ff σ hq k (pow_pos (by omega : 0 < q) k)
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
      have hupper : framedUpperOffsets hR (q ^ k) (m + 1) D = framedUpperOffsets hR (q ^ k) m D' := by
        rw [hD']; rfl
      have hlength : b * (m + 1) + k = b + (b * m + k) := by ring
      have hfun := funext fun st => ih D' st
      rw [hblocks, hupper, backwardRowIterate, ← hfun]
      have hgoal : ∀ (n : ℕ) (hn : n = b + (b * m + k)) (hpos : 0 < carryTreeModulus (q ^ b) (q ^ k) (m + 1)),
          tsWordOperator F Ff σ hq n hpos D row state =
            backwardRowStep (fun D' state' => tsUnitary F Ff σ hq b D' state')
              (fun D' state' => tsConfigStep F Ff σ hq b (pow_pos (by omega : 0 < q) b) state' D') d
              (tsWordOperator F Ff σ hq (b * m + k)
                (carryTreeModulus_pos (pow_pos (by omega : 0 < q) b) (pow_pos (by omega : 0 < q) k) m)
                D' row) state := by
        intro n hn hpos
        subst hn
        have h := tsWordOperator_join_of_power F Ff σ hq b (b * m + k)
          (carryTreeModulus_base_power b k m)
          (carryTreeModulus_pos (pow_pos (by omega : 0 < q) b) (pow_pos (by omega : 0 < q) k) m)
          d D' row state
        rw [← hD] at h
        exact h
      exact hgoal _ hlength _

/-! ### Framed entries -/

/-- The terminal rows: the centred reference rows and the foreign rows at the exit pairs. -/
def tsTerminalRow {a : ℕ} (hq : 2 ≤ q) (centered : O → Bool)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) (state : TSConfig F Ff σ a) :
    F.FramedCenteredSpace Ff hq a :=
  F.framedCenteredTerminalProduct Ff hq centered state.1 state.2.1 outgoing outgoingf

theorem norm_tsTerminalRow_le_one {a : ℕ} (hq : 2 ≤ q) (centered : O → Bool)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) (state : TSConfig F Ff σ a) :
    ‖tsTerminalRow F Ff σ hq centered outgoing outgoingf state‖ ≤ 1 :=
  F.norm_framedCenteredTerminalProduct_le_one Ff hq centered state.1 state.2.1 outgoing outgoingf

/-- The product of framed entries at all vertices and labels. -/
def tsFramedEntryCube {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : TSConfig F Ff σ a) (D : O → Fin R) (u : CarryInput a R)
    (x : F.FramedControlStates Ff a) (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) : ℂ :=
  (∏ ω, F.wordEntry hq true (F.framedImageState (state.1 ω) (x.1 ω)) outgoing
    (tsWord hq length σ.main u 0 (state.2.2.1 ω).val ω)) *
    ∏ o, ∏ ω, (Ff o).wordEntry hq (centered o)
      ((Ff o).framedImageState (state.2.1 o ω) (x.2 o ω)) (outgoingf o)
      (tsWord hq length (σ.foreign o) u (D o).val (state.2.2.2 o ω).val ω)

/-- The normalized average of the framed entry product. -/
def tsFramedEntryAverage {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : TSConfig F Ff σ a) (D : O → Fin R) (x : F.FramedControlStates Ff a)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) : ℂ :=
  (Fintype.card (CarryInput a R) : ℂ)⁻¹ *
    ∑ u, tsFramedEntryCube F Ff σ hq centered length state D u x outgoing outgoingf

/-- Paper, proof of `b:two-slopes`, "Entry and continuation": every framed entry product is the
coordinate of the inverse unitary applied to the terminal row. -/
theorem tsFramedEntryCube_eq_row_coordinate {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool)
    (length : ℕ) (hR : 0 < R) (state : TSConfig F Ff σ a) (D : O → Fin R) (u : CarryInput a R)
    (x : F.FramedControlStates Ff a) (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    tsFramedEntryCube F Ff σ hq centered length state D u x outgoing outgoingf =
      (((tsUnitary F Ff σ hq length D state u).symm
        (tsTerminalRow F Ff σ hq centered outgoing outgoingf
          (tsConfigStep F Ff σ hq length hR state D u)) : F.FramedCenteredSpace Ff hq a) :
            EuclideanSpace ℂ (F.FramedControlStates Ff a)) x := by
  unfold tsUnitary
  rw [normalCenteredReal_symm_apply_coe, F.framedControlL2_symm_apply]
  change _ = F.framedTerminalProduct Ff hq true centered _ _ outgoing outgoingf _
  simp only [ResetFrame.framedTerminalProduct, F.framedProductRow_apply, tsFramedEntryCube]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro ω _
    exact F.actual_entry_eq_framed_row hq true (state.1 ω) outgoing _ (x.1 ω)
  · apply Finset.prod_congr rfl
    intro o _
    apply Finset.prod_congr rfl
    intro ω _
    exact (Ff o).actual_entry_eq_framed_row hq (centered o) (state.2.1 o ω) (outgoingf o) _
      (x.2 o ω)

/-- Paper, proof of `b:two-slopes`, "Entry and continuation": the framed entry average is a
coordinate of the backward word operator applied to the terminal rows. -/
theorem tsFramedEntryAverage_eq_wordOperator {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool)
    (length : ℕ) (hR : 0 < R) (state : TSConfig F Ff σ a) (D : O → Fin R)
    (x : F.FramedControlStates Ff a) (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    tsFramedEntryAverage F Ff σ hq centered length state D x outgoing outgoingf =
      ((tsWordOperator F Ff σ hq length hR D
        (tsTerminalRow F Ff σ hq centered outgoing outgoingf) state :
          F.FramedCenteredSpace Ff hq a) : EuclideanSpace ℂ (F.FramedControlStates Ff a)) x := by
  simp only [tsFramedEntryAverage, tsFramedEntryCube_eq_row_coordinate F Ff σ hq centered length hR,
    tsWordOperator, blockRowAverage, Submodule.coe_smul_of_tower, Submodule.coe_sum,
    WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- A norm bound for the backward word operator bounds the framed entry average. -/
theorem norm_tsFramedEntryAverage_le_wordOperator {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool)
    (length : ℕ) (hR : 0 < R) (state : TSConfig F Ff σ a) (D : O → Fin R)
    (x : F.FramedControlStates Ff a) (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    ‖tsFramedEntryAverage F Ff σ hq centered length state D x outgoing outgoingf‖ ≤
      ‖tsWordOperator F Ff σ hq length hR D
        (tsTerminalRow F Ff σ hq centered outgoing outgoingf) state‖ := by
  rw [tsFramedEntryAverage_eq_wordOperator F Ff σ hq centered length hR]
  exact PiLp.norm_apply_le _ x

/-! ### Tracked configurations before the low reset -/

/-- All incoming tracked pairs and carries, before minimum rank. -/
abbrev TSEntryConfig (_F : ResetFrame M) (_Ff : (o : O) → ResetFrame (Mf o))
    (σ : SlopeProfile O) (a : ℕ) :=
  (CubeVertex a → Automaton.ImageState (S := S)) ×
    ((o : O) → CubeVertex a → Automaton.ImageState (S := Sf o)) ×
      (CubeVertex a → SlopeCarry a σ.main) × (O → CubeVertex a → SlopeCarry a σ.main)

/-- Minimum rank of every image of a tracked configuration. -/
def TSEntryConfig.Minimal {a : ℕ} (state : TSEntryConfig F Ff σ a) : Prop :=
  (∀ ω, M.MinimalImage (state.1 ω).val.1) ∧ ∀ o ω, (Mf o).MinimalImage (state.2.1 o ω).val.1

/-- Every entering image is the image of all states after a finite history. -/
def TSEntryConfig.Reachable {a : ℕ} (state : TSEntryConfig F Ff σ a) : Prop :=
  (∀ ω, ∃ history, M.image Finset.univ history = (state.1 ω).val.1) ∧
    ∀ o ω, ∃ history, (Mf o).image Finset.univ history = (state.2.1 o ω).val.1

/-- The tracked configuration after reading one word window. -/
def tsEntryStep {a R : ℕ} (hq : 2 ≤ q) (length : ℕ) (hR : 0 < R)
    (state : TSEntryConfig F Ff σ a) (D : O → Fin R) (u : CarryInput a R) :
    TSEntryConfig F Ff σ a :=
  (fun ω => M.tracked.run (tsWord hq length σ.main u 0 (state.2.2.1 ω).val ω) (state.1 ω),
    fun o ω => (Mf o).tracked.run
      (tsWord hq length (σ.foreign o) u (D o).val (state.2.2.2 o ω).val ω) (state.2.1 o ω),
    fun ω => tsCarry hR σ.main σ.main le_rfl u ⟨0, hR⟩ (state.2.2.1 ω) ω,
    fun o ω => tsCarry hR σ.main (σ.foreign o) (σ.foreign_le o) u (D o) (state.2.2.2 o ω) ω)

/-- A minimal tracked configuration as a block configuration. -/
def tsEntryFrameConfig {a : ℕ} (state : TSEntryConfig F Ff σ a)
    (hmin : TSEntryConfig.Minimal F Ff σ state) : TSConfig F Ff σ a :=
  ((fun ω => ⟨(state.1 ω).val.1, hmin.1 ω⟩), (fun o ω => ⟨(state.2.1 o ω).val.1, hmin.2 o ω⟩),
    state.2.2)

/-- The frame coordinates of the tracked states of a minimal configuration. -/
def tsEntryFrameCoordinates {a : ℕ} (state : TSEntryConfig F Ff σ a)
    (hmin : TSEntryConfig.Minimal F Ff σ state) : F.FramedControlStates Ff a :=
  ((fun ω => (F.frame ((tsEntryFrameConfig F Ff σ state hmin).1 ω)).symm
      ⟨(state.1 ω).val.2, (state.1 ω).property⟩),
    fun o ω => ((Ff o).frame ((tsEntryFrameConfig F Ff σ state hmin).2.1 o ω)).symm
      ⟨(state.2.1 o ω).val.2, (state.2.1 o ω).property⟩)

omit [Fintype O] in
theorem framedImageState_tsEntryFrame_main {a : ℕ} (state : TSEntryConfig F Ff σ a)
    (hmin : TSEntryConfig.Minimal F Ff σ state) (ω : CubeVertex a) :
    F.framedImageState ((tsEntryFrameConfig F Ff σ state hmin).1 ω)
      ((tsEntryFrameCoordinates F Ff σ state hmin).1 ω) = state.1 ω := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact congrArg Subtype.val
      ((F.frame ((tsEntryFrameConfig F Ff σ state hmin).1 ω)).apply_symm_apply
        ⟨(state.1 ω).val.2, (state.1 ω).property⟩)

omit [Fintype O] in
theorem framedImageState_tsEntryFrame_foreign {a : ℕ} (state : TSEntryConfig F Ff σ a)
    (hmin : TSEntryConfig.Minimal F Ff σ state) (o : O) (ω : CubeVertex a) :
    (Ff o).framedImageState ((tsEntryFrameConfig F Ff σ state hmin).2.1 o ω)
      ((tsEntryFrameCoordinates F Ff σ state hmin).2 o ω) = state.2.1 o ω := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact congrArg Subtype.val
      (((Ff o).frame ((tsEntryFrameConfig F Ff σ state hmin).2.1 o ω)).apply_symm_apply
        ⟨(state.2.1 o ω).val.2, (state.2.1 o ω).property⟩)

/-- The tracked-pair entry cube. -/
def tsEntryCube {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : TSEntryConfig F Ff σ a) (D : O → Fin R) (u : CarryInput a R)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) : ℂ :=
  (∏ ω, F.wordEntry hq true (state.1 ω) outgoing
    (tsWord hq length σ.main u 0 (state.2.2.1 ω).val ω)) *
    ∏ o, ∏ ω, (Ff o).wordEntry hq (centered o) (state.2.1 o ω) (outgoingf o)
      (tsWord hq length (σ.foreign o) u (D o).val (state.2.2.2 o ω).val ω)

/-- The complete finite tracked-pair entry average. -/
def tsEntryAverage {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : TSEntryConfig F Ff σ a) (D : O → Fin R)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) : ℂ :=
  (Fintype.card (CarryInput a R) : ℂ)⁻¹ *
    ∑ u, tsEntryCube F Ff σ hq centered length state D u outgoing outgoingf

/-- Paper, proof of `b:two-slopes`, "Entry and continuation": at a minimal tracked
configuration the entry cube is the framed entry cube at the frame coordinates. -/
theorem tsEntryCube_eq_framed {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : TSEntryConfig F Ff σ a) (hmin : TSEntryConfig.Minimal F Ff σ state)
    (D : O → Fin R) (u : CarryInput a R) (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    tsEntryCube F Ff σ hq centered length state D u outgoing outgoingf =
      tsFramedEntryCube F Ff σ hq centered length (tsEntryFrameConfig F Ff σ state hmin) D u
        (tsEntryFrameCoordinates F Ff σ state hmin) outgoing outgoingf := by
  simp only [tsEntryCube, tsFramedEntryCube, framedImageState_tsEntryFrame_main,
    framedImageState_tsEntryFrame_foreign]
  rfl

/-- At a minimal tracked configuration the entry average is the framed entry average. -/
theorem tsEntryAverage_eq_framed {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : TSEntryConfig F Ff σ a) (hmin : TSEntryConfig.Minimal F Ff σ state)
    (D : O → Fin R) (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    tsEntryAverage F Ff σ hq centered length state D outgoing outgoingf =
      tsFramedEntryAverage F Ff σ hq centered length (tsEntryFrameConfig F Ff σ state hmin) D
        (tsEntryFrameCoordinates F Ff σ state hmin) outgoing outgoingf := by
  simp only [tsEntryAverage, tsFramedEntryAverage,
    tsEntryCube_eq_framed F Ff σ hq centered length state hmin]

theorem norm_tsEntryCube_le_one {a R : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (length : ℕ)
    (state : TSEntryConfig F Ff σ a) (D : O → Fin R) (u : CarryInput a R)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    ‖tsEntryCube F Ff σ hq centered length state D u outgoing outgoingf‖ ≤ 1 := by
  simp only [tsEntryCube, norm_mul, norm_prod]
  have hmain : (∏ ω, ‖F.wordEntry hq true (state.1 ω) outgoing
      (tsWord hq length σ.main u 0 (state.2.2.1 ω).val ω)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun ω _ => F.norm_wordEntry_le_one hq true _ _ _)
  have hforeign : (∏ o, ∏ ω, ‖(Ff o).wordEntry hq (centered o) (state.2.1 o ω) (outgoingf o)
      (tsWord hq length (σ.foreign o) u (D o).val (state.2.2.2 o ω).val ω)‖) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro o _; exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    · intro o _
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun ω _ => (Ff o).norm_wordEntry_le_one hq (centered o) _ _ _)
  have hforeign0 : 0 ≤ ∏ o, ∏ ω, ‖(Ff o).wordEntry hq (centered o) (state.2.1 o ω)
      (outgoingf o) (tsWord hq length (σ.foreign o) u (D o).val (state.2.2.2 o ω).val ω)‖ :=
    Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  simpa only [one_mul] using mul_le_mul hmain hforeign hforeign0 zero_le_one

theorem norm_tsEntryAverage_le_one {a R : ℕ} (hq : 2 ≤ q) (hR : 0 < R) (centered : O → Bool)
    (length : ℕ) (state : TSEntryConfig F Ff σ a) (D : O → Fin R)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    ‖tsEntryAverage F Ff σ hq centered length state D outgoing outgoingf‖ ≤ 1 := by
  have : Nonempty (CarryInput a R) := ⟨(⟨0, hR⟩, fun _ => ⟨0, hR⟩)⟩
  have hc : (0 : ℝ) < Fintype.card (CarryInput a R) := by exact_mod_cast Fintype.card_pos
  unfold tsEntryAverage
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card (CarryInput a R) : ℝ)⁻¹ *
        ∑ u : CarryInput a R, ‖tsEntryCube F Ff σ hq centered length state D u outgoing outgoingf‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)
    _ ≤ (Fintype.card (CarryInput a R) : ℝ)⁻¹ * ∑ _u : CarryInput a R, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun u _ =>
          norm_tsEntryCube_le_one F Ff σ hq centered length state D u outgoing outgoingf)
        (inv_nonneg.mpr hc.le)
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hc.ne']

end GelfondSarnak.ArithmeticTools
