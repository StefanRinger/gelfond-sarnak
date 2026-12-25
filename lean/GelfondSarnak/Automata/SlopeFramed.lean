import GelfondSarnak.Automata.SlopeLowReset
import GelfondSarnak.Automata.SlopeBlockGap
import GelfondSarnak.Automata.FramedTreeIteration

/-!
# The framed backward operator for two slopes

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": "At
minimal images the actions on the frame spaces are unitary permutations. […] Take tensor products
over all labels and vertices. For one block of `b` digits with incoming images and carries fixed,
an input tuple `ν` yields a tensor unitary `M_ν` and outgoing images and carries `t_ν`. The
backward operator on continuation rows acts by `(L_t)_t ↦ q^{-(a+1)b}∑_ν L_{t_ν}M_ν`."

Slope versions of `FramedWordComposition.lean`, `FramedRadixComposition.lean`,
`FramedRadixOperator.lean`, `FramedTreeIteration.lean`, `FramedEntryCube.lean` and
`EntryConfiguration.lean` with one foreign label (`O := Unit`, foreign frame `F'`):

* `slopeWordConfiguration`, `slopeWordAction`, `slopeWordOperator`: next configuration, transition
  array and normalized backward average of a word window of arbitrary length and radix; at a
  block of `b` digits they are `slopeBlockStep`, `slopeBlockAction` (`rfl`);
* `slopeWordOperator_join`: radix composition of the backward operator;
* `slopeWordOperator_eq_backwardRowIterate`: the operator of `m` blocks followed by an
  upper remainder is the backward block iteration;
* `slopeFramedEntryAverage_eq_wordOperator`: the framed entry average is a coordinate of
  the backward operator applied to the terminal rows;
* `slopeEntryAverage_eq_framed`: at a minimal tracked configuration the entry average
  is the framed entry average at its frame coordinates.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Classical equality on `Unit`. The heterogeneous representation (`framedControlL2`) is built
for an arbitrary foreign index type with classical equality; with the foreign index `Unit` the same
instance must be used, otherwise the two `Fintype` structures on the product states differ. -/
@[reducible] def unitDecidableEqClassical : DecidableEq Unit :=
  fun a b => Classical.propDecidable (a = b)

attribute [local instance high] unitDecidableEqClassical

/-- Paper, proof of Lemma `b:two-slopes`: "It persists in every block of radix `R`". The
outgoing carry of a joined input is the upper carry started at the low carry. -/
theorem slopeQuotient_join {a R T : ℕ} (hR : 0 < R) (e : ℕ) (u : CarryInput a R)
    (v : CarryInput a T) (d : Fin R) (D : Fin T) (r : ℕ) (ω : CubeVertex a) :
    slopeQuotient (R * T) e (joinCarryInput hR u v).1.val
      (fun i => ((joinCarryInput hR u v).2 i).val) ((finLowHighEquiv R T hR).symm (d, D)).val
      r ω =
      slopeQuotient T e v.1.val (fun i => (v.2 i).val) D.val
        (slopeQuotient R e u.1.val (fun i => (u.2 i).val) d.val r ω) ω := by
  change slopeTotal e _ _ _ _ _ / (R * T) = _
  rw [slopeTotal_join hR, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hR,
    Nat.div_eq_of_lt (slopeRemainder_lt hR _ _ _ _ _ _), Nat.zero_add]
  rfl

/-- Low-to-high radix digits of one offset after `m` complete blocks. -/
def slopeOffsetBlocks {R : ℕ} (hR : 0 < R) (T : ℕ) :
    (m : ℕ) → Fin (carryTreeModulus R T m) → List (Fin R)
  | 0, _ => []
  | m + 1, D => (finLowHighEquiv R (carryTreeModulus R T m) hR D).1 ::
      slopeOffsetBlocks hR T m (finLowHighEquiv R (carryTreeModulus R T m) hR D).2

/-- The upper quotient of one offset after `m` complete blocks. -/
def slopeUpperOffset {R : ℕ} (hR : 0 < R) (T : ℕ) :
    (m : ℕ) → Fin (carryTreeModulus R T m) → Fin T
  | 0, D => D
  | m + 1, D => slopeUpperOffset hR T m (finLowHighEquiv R (carryTreeModulus R T m) hR D).2

theorem slopeOffsetBlocks_length {R : ℕ} (hR : 0 < R) (T m : ℕ)
    (D : Fin (carryTreeModulus R T m)) : (slopeOffsetBlocks hR T m D).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [slopeOffsetBlocks, List.length_cons, ih]

namespace ResetFrame

variable {q : ℕ} {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
  {M : Automaton q S} {M' : Automaton q S'} (F : ResetFrame M) (F' : ResetFrame M')

/-- The next block configuration after a word window of arbitrary length and radix. -/
def slopeWordConfiguration {a R : ℕ} (hq : 2 ≤ q) (c d length : ℕ) (hR : 0 < R)
    (state : F.SlopeBlockConfiguration F' a c d) (β : Fin R) (choice : CarryInput a R) :
    F.SlopeBlockConfiguration F' a c d :=
  (fun ω => F.act (state.1 ω) (fixedLSDWord (q := q) (by omega) length
      (slopeTotal c choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 ω).val ω)),
    fun ω => F'.act (state.2.1 ω) (fixedLSDWord (q := q) (by omega) length
      (slopeTotal d choice.1.val (fun i => (choice.2 i).val) β.val (state.2.2.2 ω).val ω)),
    fun ω => slopeStep hR c choice ⟨0, hR⟩ (state.2.2.1 ω) ω,
    fun ω => slopeStep hR d choice β (state.2.2.2 ω) ω)

theorem slopeWordConfiguration_block {a : ℕ} (hq : 2 ≤ q) (c d b : ℕ)
    (state : F.SlopeBlockConfiguration F' a c d) (β : Fin (q ^ b)) (ν : CarryInput a (q ^ b)) :
    F.slopeWordConfiguration F' hq c d b (pow_pos (by omega : 0 < q) b) state β ν =
      F.slopeBlockStep F' hq c d b state β ν := rfl

/-- The transition arrays of a word window of arbitrary length and radix. -/
def slopeWordAction {a R : ℕ} (hq : 2 ≤ q) (c d length : ℕ)
    (state : F.SlopeBlockConfiguration F' a c d) (β : Fin R) (choice : CarryInput a R) :
    F.FramedControlGroup (fun _ : Unit => F') a :=
  F.fullWordChoice (fun _ : Unit => F') state.1 (fun _ => state.2.1)
    (fun _ ω => fixedLSDWord (q := q) (by omega) length
      (slopeTotal c choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 ω).val ω))
    (fun _ _ ω => fixedLSDWord (q := q) (by omega) length
      (slopeTotal d choice.1.val (fun i => (choice.2 i).val) β.val (state.2.2.2 ω).val ω)) ()

theorem slopeWordAction_block {a : ℕ} (hq : 2 ≤ q) (c d b : ℕ)
    (state : F.SlopeBlockConfiguration F' a c d) (β : Fin (q ^ b)) (ν : CarryInput a (q ^ b)) :
    F.slopeWordAction F' hq c d b state β ν = F.slopeBlockAction F' hq c d b state β ν := rfl

/-- Paper, proof of Lemma `b:two-slopes`: images and carries compose through a low radix block
and its upper block. -/
theorem slopeWordConfiguration_join {a : ℕ} (hq : 2 ≤ q) (c d l k : ℕ)
    (state : F.SlopeBlockConfiguration F' a c d) (βl : Fin (q ^ l)) (βh : Fin (q ^ k))
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k)) :
    F.slopeWordConfiguration F' hq c d (l + k)
      (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k)) state
      ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (βl, βh))
      (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) =
      F.slopeWordConfiguration F' hq c d k (pow_pos (by omega : 0 < q) k)
        (F.slopeWordConfiguration F' hq c d l (pow_pos (by omega : 0 < q) l) state βl u) βh v := by
  let hR : 0 < q ^ l := pow_pos (by omega) l
  let hT : 0 < q ^ k := pow_pos (by omega) k
  have hmain (r : ℕ) (ω : CubeVertex a) :=
    fixedLSDWord_slopeJoin hq l k c u v ⟨0, hR⟩ ⟨0, hT⟩ r ω
  have hz : ((finLowHighEquiv (q ^ l) (q ^ k) hR).symm (⟨0, hR⟩, ⟨0, hT⟩)).val = 0 := by
    change 0 + q ^ l * 0 = 0
    omega
  simp only [hz] at hmain
  apply Prod.ext
  · funext ω
    change F.act (state.1 ω) _ = F.act (F.act (state.1 ω) _) _
    rw [hmain, F.act_append]
    rfl
  · apply Prod.ext
    · funext ω
      change F'.act (state.2.1 ω) _ = F'.act (F'.act (state.2.1 ω) _) _
      rw [fixedLSDWord_slopeJoin hq l k d u v βl βh, F'.act_append]
      rfl
    · apply Prod.ext
      · funext ω
        apply Fin.ext
        change slopeQuotient (q ^ l * q ^ k) c _ _ 0 _ ω =
          slopeQuotient (q ^ k) c _ _ 0 (slopeQuotient (q ^ l) c _ _ 0 _ ω) ω
        have h := slopeQuotient_join hR c u v ⟨0, hR⟩ ⟨0, hT⟩ (state.2.2.1 ω).val ω
        simpa only [hz] using h
      · funext ω
        apply Fin.ext
        exact slopeQuotient_join hR d u v βl βh (state.2.2.2 ω).val ω

/-- Paper, proof of Lemma `b:two-slopes`: the transition arrays compose in cocycle order
through the intermediate configuration. -/
theorem slopeWordAction_join {a : ℕ} (hq : 2 ≤ q) (c d l k : ℕ)
    (state : F.SlopeBlockConfiguration F' a c d) (βl : Fin (q ^ l)) (βh : Fin (q ^ k))
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k)) :
    F.slopeWordAction F' hq c d (l + k) state
      ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (βl, βh))
      (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) =
      F.slopeWordAction F' hq c d k
        (F.slopeWordConfiguration F' hq c d l (pow_pos (by omega : 0 < q) l) state βl u) βh v *
          F.slopeWordAction F' hq c d l state βl u := by
  let hR : 0 < q ^ l := pow_pos (by omega) l
  let hT : 0 < q ^ k := pow_pos (by omega) k
  have hmain (r : ℕ) (ω : CubeVertex a) :=
    fixedLSDWord_slopeJoin hq l k c u v ⟨0, hR⟩ ⟨0, hT⟩ r ω
  have hz : ((finLowHighEquiv (q ^ l) (q ^ k) hR).symm (⟨0, hR⟩, ⟨0, hT⟩)).val = 0 := by
    change 0 + q ^ l * 0 = 0
    omega
  simp only [hz] at hmain
  apply Prod.ext
  · funext ω
    change F.groupTransition (state.1 ω) _ =
      F.groupTransition (F.act (state.1 ω) _) _ * F.groupTransition (state.1 ω) _
    dsimp only
    rw [hmain, F.groupTransition_append]
    rfl
  · funext o ω
    change F'.groupTransition (state.2.1 ω) _ =
      F'.groupTransition (F'.act (state.2.1 ω) _) _ * F'.groupTransition (state.2.1 ω) _
    dsimp only
    rw [fixedLSDWord_slopeJoin hq l k d u v βl βh, F'.groupTransition_append]
    rfl

/-- The normalized backward average of a word window (radix `R`, word length `length`). -/
def slopeWordOperator {a R : ℕ} (hq : 2 ≤ q) (c d length : ℕ) (hR : 0 < R) (β : Fin R)
    (row : F.SlopeBlockConfiguration F' a c d → F.FramedCenteredSpace (fun _ : Unit => F') hq a)
    (state : F.SlopeBlockConfiguration F' a c d) :
    F.FramedCenteredSpace (fun _ : Unit => F') hq a :=
  blockRowAverage
    (fun choice => normalCenteredReal (F.framedControlL2 (fun _ : Unit => F') a)
      (F.framedControlKernel (fun _ : Unit => F') hq a)
      (F.slopeWordAction F' hq c d length state β choice))
    (F.slopeWordConfiguration F' hq c d length hR state β) row

/-- The centred unitary of one block input. -/
def slopeBlockUnitary {a : ℕ} (hq : 2 ≤ q) (c d b : ℕ) (β : Fin (q ^ b))
    (state : F.SlopeBlockConfiguration F' a c d) (ν : CarryInput a (q ^ b)) :
    F.FramedCenteredSpace (fun _ : Unit => F') hq a ≃ₗᵢ[ℝ]
      F.FramedCenteredSpace (fun _ : Unit => F') hq a :=
  normalCenteredReal (F.framedControlL2 (fun _ : Unit => F') a)
    (F.framedControlKernel (fun _ : Unit => F') hq a) (F.slopeBlockAction F' hq c d b state β ν)

/-- The word operator of one complete block is the backward block step. -/
theorem slopeWordOperator_block {a : ℕ} (hq : 2 ≤ q) (c d b : ℕ) (β : Fin (q ^ b))
    (row : F.SlopeBlockConfiguration F' a c d → F.FramedCenteredSpace (fun _ : Unit => F') hq a)
    (state : F.SlopeBlockConfiguration F' a c d) :
    F.slopeWordOperator F' hq c d b (pow_pos (by omega : 0 < q) b) β row state =
      backwardRowStep (F.slopeBlockUnitary F' hq c d b)
        (fun β state => F.slopeBlockStep F' hq c d b state β) β row state := rfl

/-- Paper, proof of Lemma `b:two-slopes`: the backward operator of a joined window is the low
operator applied to the upper operator. -/
theorem slopeWordOperator_join {a : ℕ} (hq : 2 ≤ q) (c d l k : ℕ) (βl : Fin (q ^ l))
    (βh : Fin (q ^ k))
    (row : F.SlopeBlockConfiguration F' a c d → F.FramedCenteredSpace (fun _ : Unit => F') hq a)
    (state : F.SlopeBlockConfiguration F' a c d) :
    F.slopeWordOperator F' hq c d (l + k)
      (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k))
      ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (βl, βh)) row state =
      F.slopeWordOperator F' hq c d l (pow_pos (by omega : 0 < q) l) βl
        (F.slopeWordOperator F' hq c d k (pow_pos (by omega : 0 < q) k) βh row) state := by
  unfold slopeWordOperator blockRowAverage
  rw [← (carryInputLowHighEquiv a (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm.sum_comp
    (fun choice =>
      (normalCenteredReal (F.framedControlL2 (fun _ : Unit => F') a)
        (F.framedControlKernel (fun _ : Unit => F') hq a)
        (F.slopeWordAction F' hq c d (l + k) state
          ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (βl, βh))
          choice)).symm
        (row (F.slopeWordConfiguration F' hq c d (l + k)
          (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k)) state
          ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (βl, βh))
          choice)))]
  rw [Fintype.sum_prod_type]
  change _ • (∑ u : CarryInput a (q ^ l), ∑ v : CarryInput a (q ^ k),
    (normalCenteredReal (F.framedControlL2 (fun _ : Unit => F') a)
      (F.framedControlKernel (fun _ : Unit => F') hq a)
      (F.slopeWordAction F' hq c d (l + k) state
        ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (βl, βh))
        (joinCarryInput (pow_pos (by omega : 0 < q) l) u v))).symm
      (row (F.slopeWordConfiguration F' hq c d (l + k)
        (Nat.mul_pos (pow_pos (by omega : 0 < q) l) (pow_pos (by omega : 0 < q) k)) state
        ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (βl, βh))
        (joinCarryInput (pow_pos (by omega : 0 < q) l) u v)))) = _
  simp_rw [F.slopeWordConfiguration_join, F.slopeWordAction_join, normalCenteredReal_mul_symm]
  simp only [card_carryInput, mul_pow, Nat.cast_mul, mul_inv_rev]
  simp_rw [map_smul, map_sum, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_comm]

/-- A radix composition with an explicitly identified upper base power. -/
theorem slopeWordOperator_join_of_power {a T : ℕ} (hq : 2 ≤ q) (c d l k : ℕ)
    (hT : T = q ^ k) (hTpos : 0 < T) (βl : Fin (q ^ l)) (βh : Fin T)
    (row : F.SlopeBlockConfiguration F' a c d → F.FramedCenteredSpace (fun _ : Unit => F') hq a)
    (state : F.SlopeBlockConfiguration F' a c d) :
    F.slopeWordOperator F' hq c d (l + k) (Nat.mul_pos (pow_pos (by omega : 0 < q) l) hTpos)
      ((finLowHighEquiv (q ^ l) T (pow_pos (by omega : 0 < q) l)).symm (βl, βh)) row state =
      F.slopeWordOperator F' hq c d l (pow_pos (by omega : 0 < q) l) βl
        (F.slopeWordOperator F' hq c d k hTpos βh row) state := by
  subst T
  exact F.slopeWordOperator_join F' hq c d l k βl βh row state

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Iteration": the backward operator of `m`
complete blocks of `b` digits followed by an upper remainder of `k` digits is the backward block
iteration, with the upper remainder operator as continuation. -/
theorem slopeWordOperator_eq_backwardRowIterate {a : ℕ} (hq : 2 ≤ q) (c d b k m : ℕ)
    (D : Fin (carryTreeModulus (q ^ b) (q ^ k) m))
    (row : F.SlopeBlockConfiguration F' a c d → F.FramedCenteredSpace (fun _ : Unit => F') hq a)
    (state : F.SlopeBlockConfiguration F' a c d) :
    F.slopeWordOperator F' hq c d (b * m + k)
      (carryTreeModulus_pos (pow_pos (by omega : 0 < q) b) (pow_pos (by omega : 0 < q) k) m)
      D row state =
      backwardRowIterate (F.slopeBlockUnitary F' hq c d b)
        (fun β state => F.slopeBlockStep F' hq c d b state β)
        (slopeOffsetBlocks (pow_pos (by omega : 0 < q) b) (q ^ k) m D)
        (F.slopeWordOperator F' hq c d k (pow_pos (by omega : 0 < q) k)
          (slopeUpperOffset (pow_pos (by omega : 0 < q) b) (q ^ k) m D) row) state := by
  induction m generalizing state with
  | zero => simp only [Nat.mul_zero, Nat.zero_add, slopeOffsetBlocks, slopeUpperOffset,
      backwardRowIterate, carryTreeModulus]
  | succ m ih =>
      let hR : 0 < q ^ b := pow_pos (by omega) b
      let dl := (finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) (q ^ k) m) hR D).1
      let D' := (finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) (q ^ k) m) hR D).2
      have hD : D = (finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) (q ^ k) m) hR).symm
          (dl, D') :=
        ((finLowHighEquiv (q ^ b) (carryTreeModulus (q ^ b) (q ^ k) m) hR).symm_apply_apply
          D).symm
      have hlength : b * (m + 1) + k = b + (b * m + k) := by ring
      rw [hlength]
      change F.slopeWordOperator F' hq c d (b + (b * m + k))
        (Nat.mul_pos hR (carryTreeModulus_pos hR (pow_pos (by omega : 0 < q) k) m)) D row
          state = _
      conv_lhs => rw [hD]
      rw [F.slopeWordOperator_join_of_power F' hq c d b (b * m + k)
        (carryTreeModulus_base_power b k m), F.slopeWordOperator_block F']
      change backwardRowStep _ _ dl
        (F.slopeWordOperator F' hq c d (b * m + k) _ D' row) state =
          backwardRowStep _ _ dl (backwardRowIterate _ _ (slopeOffsetBlocks hR (q ^ k) m D')
            (F.slopeWordOperator F' hq c d k (pow_pos (by omega : 0 < q) k)
              (slopeUpperOffset hR (q ^ k) m D') row)) state
      congr 1
      funext state'
      exact ih D' state'

/-- The terminal rows: the centred reference rows and the other rows at the exit pairs. -/
def slopeTerminalRow {a c d : ℕ} (hq : 2 ≤ q) (centered : Bool)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S'))
    (state : F.SlopeBlockConfiguration F' a c d) :
    F.FramedCenteredSpace (fun _ : Unit => F') hq a :=
  F.framedCenteredTerminalProduct (fun _ : Unit => F') hq (fun _ => centered) state.1
    (fun _ => state.2.1) outgoing (fun _ => outgoing')

theorem norm_slopeTerminalRow_le_one {a c d : ℕ} (hq : 2 ≤ q) (centered : Bool)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S'))
    (state : F.SlopeBlockConfiguration F' a c d) :
    ‖F.slopeTerminalRow F' hq centered outgoing outgoing' state‖ ≤ 1 :=
  F.norm_framedCenteredTerminalProduct_le_one (fun _ : Unit => F') hq (fun _ => centered)
    state.1 (fun _ => state.2.1) outgoing (fun _ => outgoing')

/-- The product of framed entries at all vertices for both labels. -/
def slopeFramedEntryCube {a R : ℕ} (hq : 2 ≤ q) (c d : ℕ) (centered : Bool) (length : ℕ)
    (state : F.SlopeBlockConfiguration F' a c d) (β : Fin R) (choice : CarryInput a R)
    (x : F.FramedControlStates (fun _ : Unit => F') a)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) : ℂ :=
  (∏ ω, F.wordEntry hq true (F.framedImageState (state.1 ω) (x.1 ω)) outgoing
    (fixedLSDWord (by omega) length
      (slopeTotal c choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 ω).val ω))) *
    ∏ ω, F'.wordEntry hq centered (F'.framedImageState (state.2.1 ω) (x.2 () ω)) outgoing'
      (fixedLSDWord (by omega) length
        (slopeTotal d choice.1.val (fun i => (choice.2 i).val) β.val (state.2.2.2 ω).val ω))

/-- The normalized average of the framed entry product. -/
def slopeFramedEntryAverage {a R : ℕ} (hq : 2 ≤ q) (c d : ℕ) (centered : Bool) (length : ℕ)
    (state : F.SlopeBlockConfiguration F' a c d) (β : Fin R)
    (x : F.FramedControlStates (fun _ : Unit => F') a)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) : ℂ :=
  (Fintype.card (CarryInput a R) : ℂ)⁻¹ *
    ∑ choice, F.slopeFramedEntryCube F' hq c d centered length state β choice x outgoing outgoing'

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": every entry
product is the coordinate of the inverse unitary applied to the terminal row. -/
theorem slopeFramedEntryCube_eq_row_coordinate {a R : ℕ} (hq : 2 ≤ q) (c d : ℕ)
    (centered : Bool) (length : ℕ) (hR : 0 < R) (state : F.SlopeBlockConfiguration F' a c d)
    (β : Fin R) (choice : CarryInput a R) (x : F.FramedControlStates (fun _ : Unit => F') a)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) :
    F.slopeFramedEntryCube F' hq c d centered length state β choice x outgoing outgoing' =
      (((normalCenteredReal (F.framedControlL2 (fun _ : Unit => F') a)
        (F.framedControlKernel (fun _ : Unit => F') hq a)
        (F.slopeWordAction F' hq c d length state β choice)).symm
        (F.slopeTerminalRow F' hq centered outgoing outgoing'
          (F.slopeWordConfiguration F' hq c d length hR state β choice)) :
            F.FramedCenteredSpace (fun _ : Unit => F') hq a) :
              EuclideanSpace ℂ (F.FramedControlStates (fun _ : Unit => F') a)) x := by
  rw [normalCenteredReal_symm_apply_coe, F.framedControlL2_symm_apply]
  change _ = F.framedTerminalProduct (fun _ : Unit => F') hq true (fun _ => centered) _ _
    outgoing (fun _ => outgoing') _
  simp only [framedTerminalProduct, F.framedProductRow_apply, slopeFramedEntryCube,
    Fintype.prod_unique]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro ω _
    exact F.actual_entry_eq_framed_row hq true (state.1 ω) outgoing _ (x.1 ω)
  · apply Finset.prod_congr rfl
    intro ω _
    exact F'.actual_entry_eq_framed_row hq centered (state.2.1 ω) outgoing' _ (x.2 () ω)

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": the framed entry
average is a coordinate of the backward word operator applied to the terminal rows. -/
theorem slopeFramedEntryAverage_eq_wordOperator {a R : ℕ} (hq : 2 ≤ q) (c d : ℕ)
    (centered : Bool) (length : ℕ) (hR : 0 < R) (state : F.SlopeBlockConfiguration F' a c d)
    (β : Fin R) (x : F.FramedControlStates (fun _ : Unit => F') a)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) :
    F.slopeFramedEntryAverage F' hq c d centered length state β x outgoing outgoing' =
      ((F.slopeWordOperator F' hq c d length hR β
        (F.slopeTerminalRow F' hq centered outgoing outgoing') state :
          F.FramedCenteredSpace (fun _ : Unit => F') hq a) :
            EuclideanSpace ℂ (F.FramedControlStates (fun _ : Unit => F') a)) x := by
  simp only [slopeFramedEntryAverage,
    F.slopeFramedEntryCube_eq_row_coordinate F' hq c d centered length hR,
    slopeWordOperator, blockRowAverage, Submodule.coe_smul_of_tower, Submodule.coe_sum,
    WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- A norm bound for the backward word operator bounds the framed entry average. -/
theorem norm_slopeFramedEntryAverage_le_wordOperator {a R : ℕ} (hq : 2 ≤ q) (c d : ℕ)
    (centered : Bool) (length : ℕ) (hR : 0 < R) (state : F.SlopeBlockConfiguration F' a c d)
    (β : Fin R) (x : F.FramedControlStates (fun _ : Unit => F') a)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) :
    ‖F.slopeFramedEntryAverage F' hq c d centered length state β x outgoing outgoing'‖ ≤
      ‖F.slopeWordOperator F' hq c d length hR β
        (F.slopeTerminalRow F' hq centered outgoing outgoing') state‖ := by
  rw [F.slopeFramedEntryAverage_eq_wordOperator F' hq c d centered length hR]
  exact PiLp.norm_apply_le _ x

/-- A minimal tracked configuration as a block configuration. -/
def slopeFrameConfiguration {a c d : ℕ} (state : F.SlopeConfiguration F' a c d)
    (hmin : F.slopeMinimal F' state) : F.SlopeBlockConfiguration F' a c d :=
  (fun ω => ⟨(state.1 ω).val.1, hmin.1 ω⟩, fun ω => ⟨(state.2.1 ω).val.1, hmin.2 ω⟩,
    state.2.2.1, state.2.2.2)

/-- The frame coordinates of the tracked states of a minimal configuration. -/
def slopeFrameCoordinates {a c d : ℕ} (state : F.SlopeConfiguration F' a c d)
    (hmin : F.slopeMinimal F' state) : F.FramedControlStates (fun _ : Unit => F') a :=
  (fun ω => (F.frame ((F.slopeFrameConfiguration F' state hmin).1 ω)).symm
      ⟨(state.1 ω).val.2, (state.1 ω).property⟩,
    fun _ ω => (F'.frame ((F.slopeFrameConfiguration F' state hmin).2.1 ω)).symm
      ⟨(state.2.1 ω).val.2, (state.2.1 ω).property⟩)

theorem framedImageState_slopeFrame_main {a c d : ℕ} (state : F.SlopeConfiguration F' a c d)
    (hmin : F.slopeMinimal F' state) (ω : CubeVertex a) :
    F.framedImageState ((F.slopeFrameConfiguration F' state hmin).1 ω)
      ((F.slopeFrameCoordinates F' state hmin).1 ω) = state.1 ω := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact congrArg Subtype.val
      ((F.frame ((F.slopeFrameConfiguration F' state hmin).1 ω)).apply_symm_apply
        ⟨(state.1 ω).val.2, (state.1 ω).property⟩)

theorem framedImageState_slopeFrame_other {a c d : ℕ} (state : F.SlopeConfiguration F' a c d)
    (hmin : F.slopeMinimal F' state) (ω : CubeVertex a) :
    F'.framedImageState ((F.slopeFrameConfiguration F' state hmin).2.1 ω)
      ((F.slopeFrameCoordinates F' state hmin).2 () ω) = state.2.1 ω := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact congrArg Subtype.val
      ((F'.frame ((F.slopeFrameConfiguration F' state hmin).2.1 ω)).apply_symm_apply
        ⟨(state.2.1 ω).val.2, (state.2.1 ω).property⟩)

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": at a minimal
tracked configuration the entry product is the framed entry product at the frame coordinates. -/
theorem slopeEntryCube_eq_framed {a R c d : ℕ} (hq : 2 ≤ q) (centered : Bool) (length : ℕ)
    (state : F.SlopeConfiguration F' a c d) (hmin : F.slopeMinimal F' state) (β : Fin R)
    (choice : CarryInput a R) (outgoing : Automaton.ImageState (S := S))
    (outgoing' : Automaton.ImageState (S := S')) :
    F.slopeEntryCube F' hq c d centered length state β choice outgoing outgoing' =
      F.slopeFramedEntryCube F' hq c d centered length (F.slopeFrameConfiguration F' state hmin)
        β choice (F.slopeFrameCoordinates F' state hmin) outgoing outgoing' := by
  simp only [slopeEntryCube, slopeFramedEntryCube, F.framedImageState_slopeFrame_main,
    F.framedImageState_slopeFrame_other]
  rfl

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": at a minimal
tracked configuration the entry average is the framed entry average. -/
theorem slopeEntryAverage_eq_framed {a R c d : ℕ} (hq : 2 ≤ q) (centered : Bool) (length : ℕ)
    (state : F.SlopeConfiguration F' a c d) (hmin : F.slopeMinimal F' state) (β : Fin R)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) :
    F.slopeEntryAverage F' hq c d centered length state β outgoing outgoing' =
      F.slopeFramedEntryAverage F' hq c d centered length
        (F.slopeFrameConfiguration F' state hmin) β (F.slopeFrameCoordinates F' state hmin)
        outgoing outgoing' := by
  simp only [slopeEntryAverage, slopeFramedEntryAverage,
    F.slopeEntryCube_eq_framed F' hq centered length state hmin]

end ResetFrame
end
end GelfondSarnak.Automata
