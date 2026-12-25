import GelfondSarnak.ArithmeticTools.TwoSlopesLowReset
import GelfondSarnak.Automata.WindowMomentPower
import GelfondSarnak.Automata.WindowResetDecay

/-!
# From a strict block gap to the moment bound (several slopes)

Paper, proof of Lemma `b:two-slopes`, paragraph "Iteration": "For a good block the loss is at
least `q^{-(a+1)b}(|𝒫| - ‖∑_{ν∈𝒫} M_ν‖_op)` […] Take a common lower bound `g > 0`, decreased to
`g ≤ 1/J`. Bad blocks have norm at most one. […] By iteration, including the entry error and the
leftover digits, `𝒜(B) ≪ Q^{-δ₀/2} + exp(-g(m - ∑_j V_j)/2)`."

The strict block gap is `TSBlockGap` (common outgoing data and the carry kernel at the full
reference vertex in the left-quotient group, for every good block of offsets and every incoming
configuration). It is proved for admissible slopes in the files `TwoSlopesGap*.lean`. This file
only performs the iteration, the low reset and the reindexing to the single-offset moment majorant
of `Automata/OffsetMoments.lean`; goodness depends only on the offsets of the foreign labels of
the reference slope (`Sum.inl`), never on the other slope (`Sum.inr`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata

section Generic

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))
  (σ : SlopeProfile O)

/-- Paper, proof of `b:two-slopes`, "Entry and continuation" to "Isolating the reference
vertex" (strict gap): for every good block of offsets and every incoming configuration
some nonempty set of block inputs has one common next configuration, and the left quotients of
their transition arrays generate a group containing the carry kernel at the full reference
vertex. -/
def TSBlockGap (hq : 2 ≤ q) (a b : ℕ) (good : (O → Fin (q ^ b)) → Prop) : Prop :=
  ∀ D, good D → ∀ state : TSConfig F Ff σ a,
    ∃ P : Finset (CarryInput a (q ^ b)), P.Nonempty ∧ ∃ target : TSConfig F Ff σ a,
      (∀ ν ∈ P, tsConfigStep F Ff σ hq b (pow_pos (by omega : 0 < q) b) state D ν = target) ∧
      F.framedControlKernel Ff hq a ≤
        choiceComparisonGroup (fun ν : P => tsAction F Ff σ hq b state D ν.val)

theorem norm_tsWordOperator_le {a R : ℕ} (hq : 2 ≤ q) (length : ℕ) (hR : 0 < R) (D : O → Fin R)
    (row : TSConfig F Ff σ a → F.FramedCenteredSpace Ff hq a) (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ t, ‖row t‖ ≤ B) (state : TSConfig F Ff σ a) :
    ‖tsWordOperator F Ff σ hq length hR D row state‖ ≤ B :=
  blockRowAverage_norm_le _ _ _ B hB hrow

/-- Paper, proof of `b:two-slopes`, "Iteration": the strict block gap gives one positive capped
loss for every good block, uniformly in all incoming configurations and block lists. -/
theorem ts_uniform_backward_decay (hq : 2 ≤ q) (a b : ℕ) (good : (O → Fin (q ^ b)) → Prop)
    (hgap : TSBlockGap F Ff σ hq a b good) (cap : ℝ) (hcap : 0 < cap) :
    ∃ g : ℝ, 0 < g ∧ g ≤ cap ∧ g ≤ 1 ∧
      ∀ (ds : List (O → Fin (q ^ b))) (row : TSConfig F Ff σ a → F.FramedCenteredSpace Ff hq a),
        (∀ t, ‖row t‖ ≤ 1) → ∀ t,
          ‖backwardRowIterate (fun D t => tsUnitary F Ff σ hq b D t)
            (fun D t => tsConfigStep F Ff σ hq b (pow_pos (by omega : 0 < q) b) t D) ds row t‖ ≤
          Real.exp (-g * (backwardGoodBlockCount good ds : ℝ)) := by
  let _ : InnerProductSpace ℝ (F.FramedCenteredSpace Ff hq a) :=
    InnerProductSpace.rclikeToReal ℂ _
  let _ : FiniteDimensional ℝ (F.FramedCenteredSpace Ff hq a) :=
    FiniteDimensional.trans ℝ ℂ _
  apply exists_uniform_backward_decay (fun D t => tsUnitary F Ff σ hq b D t)
    (fun D t => tsConfigStep F Ff σ hq b (pow_pos (by omega : 0 < q) b) t D) good cap hcap
  intro D hD state
  obtain ⟨P, hP, target, hout, hiso⟩ := hgap D hD state
  refine ⟨P, hP, target, hout, ?_⟩
  intro x hfixed
  apply normalCentered_eq_zero_of_leftQuotients (F.framedControlL2 Ff a)
    (F.framedControlKernel Ff hq a) (fun j : P => tsAction F Ff σ hq b state D j.val) hiso x
  intro r s
  have h := congrArg (fun y : F.FramedCenteredSpace Ff hq a =>
    (y : EuclideanSpace ℂ (F.FramedControlStates Ff a))) (hfixed r s)
  simpa only [tsUnitary, normalCenteredReal_apply_coe, normalCenteredReal_symm_apply_coe] using h

/-- Paper, proof of `b:two-slopes`, "Iteration": the framed entry average of `m` complete blocks
and a remainder of `k` digits has square root at most `exp(-g·#good/2)`. -/
theorem sqrt_norm_tsFramedEntryAverage_le_exp (hq : 2 ≤ q) (a b : ℕ)
    (good : (O → Fin (q ^ b)) → Prop) (g : ℝ)
    (hdecay : ∀ (ds : List (O → Fin (q ^ b)))
      (row : TSConfig F Ff σ a → F.FramedCenteredSpace Ff hq a),
        (∀ t, ‖row t‖ ≤ 1) → ∀ t,
          ‖backwardRowIterate (fun D t => tsUnitary F Ff σ hq b D t)
            (fun D t => tsConfigStep F Ff σ hq b (pow_pos (by omega : 0 < q) b) t D) ds row t‖ ≤
          Real.exp (-g * (backwardGoodBlockCount good ds : ℝ)))
    (k m : ℕ) (D : O → Fin (carryTreeModulus (q ^ b) (q ^ k) m)) (centered : O → Bool)
    (state : TSConfig F Ff σ a) (x : F.FramedControlStates Ff a)
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    Real.sqrt ‖tsFramedEntryAverage F Ff σ hq centered (b * m + k) state D x outgoing outgoingf‖ ≤
      Real.exp (-g * (backwardGoodBlockCount good
        (framedOffsetBlocks (pow_pos (by omega : 0 < q) b) (q ^ k) m D) : ℝ) / 2) := by
  have hcoord := norm_tsFramedEntryAverage_le_wordOperator F Ff σ hq centered (b * m + k)
    (carryTreeModulus_pos (pow_pos (by omega : 0 < q) b) (pow_pos (by omega : 0 < q) k) m)
    state D x outgoing outgoingf
  rw [tsWordOperator_eq_backwardRowIterate F Ff σ hq b k m] at hcoord
  have hrem : ∀ t, ‖tsWordOperator F Ff σ hq k (pow_pos (by omega : 0 < q) k)
      (framedUpperOffsets (pow_pos (by omega : 0 < q) b) (q ^ k) m D)
      (tsTerminalRow F Ff σ hq centered outgoing outgoingf) t‖ ≤ 1 := fun t =>
    norm_tsWordOperator_le (a := a) F Ff σ hq k _ _ _ 1 zero_le_one
      (norm_tsTerminalRow_le_one F Ff σ hq centered outgoing outgoingf) t
  have h := hcoord.trans (hdecay _ _ hrem state)
  have hroot := Real.sqrt_le_sqrt h
  rw [← Real.exp_half] at hroot
  simpa only [neg_mul, neg_div] using hroot

end Generic

section Labels

/-! ### Labels of the reference slope (`Sum.inl`) and of the other slope (`Sum.inr`) -/

/-- A block is good when every foreign label of the reference slope avoids its bad set. -/
def tsLabelGood {s R : ℕ} (j₀ : Fin s) {O' : Type*} (bad : Fin s → Finset (Fin R))
    (x : ({j : Fin s // j ≠ j₀} ⊕ O') → Fin R) : Prop :=
  ∀ j : {j : Fin s // j ≠ j₀}, x (Sum.inl j) ∉ bad j.val

/-- The offsets of all foreign labels: those of the reference slope from the original family,
those of the other slope arbitrary. -/
def tsOffsets {s Q : ℕ} (j₀ : Fin s) {O' : Type*} (D : Fin s → Fin Q) (E : O' → Fin Q) :
    ({j : Fin s // j ≠ j₀} ⊕ O') → Fin Q :=
  Sum.elim (fun j => D j.val) E

/-- The good-block count of the labels is the single-offset count of `Automata/OffsetMoments`; the
offsets of the other slope play no role. -/
theorem tsLabelGood_count_eq {s R Q m : ℕ} (hR : 0 < R) (j₀ : Fin s) {O' : Type*}
    (bad : Fin s → Finset (Fin R)) (D : Fin s → Fin Q) (E : O' → Fin Q) :
    backwardGoodBlockCount (tsLabelGood j₀ bad)
        (List.ofFn (fun h o => radixPrefix hR m (tsOffsets j₀ D E o) h)) =
      backwardGoodBlockCount (automataGoodBlock j₀ bad)
        (List.ofFn (fun h j => radixPrefix hR m (D j) h)) := by
  unfold backwardGoodBlockCount
  rw [length_filter_ofFn_eq_sum, length_filter_ofFn_eq_sum]
  apply Finset.sum_congr rfl
  intro h _
  have hiff : tsLabelGood j₀ bad (fun o => radixPrefix hR m (tsOffsets j₀ D E o) h) ↔
      automataGoodBlock j₀ bad (fun j => radixPrefix hR m (D j) h) := by
    constructor
    · intro hg j hj
      exact hg ⟨j, hj⟩
    · intro hg j
      exact hg j.val j.property
  simp only [hiff]

variable {q s : ℕ} {S O' : Type*} [Fintype S] [DecidableEq S] [Fintype O'] (j₀ : Fin s)
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : ({j : Fin s // j ≠ j₀} ⊕ O') → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : {j : Fin s // j ≠ j₀} ⊕ O') → Automaton q (Sf o)}
  (Ff : (o : {j : Fin s // j ≠ j₀} ⊕ O') → ResetFrame (Mf o))
  (σ : SlopeProfile ({j : Fin s // j ≠ j₀} ⊕ O'))

/-- The constructed data of a strict block gap: one block length, the bad sets of the foreign
offsets of the reference slope with their single-offset budget, and the gap for all blocks
avoiding them. -/
structure TSGapData (hq : 2 ≤ q) (a : ℕ) where
  blockLength : ℕ
  blockLength_pos : 0 < blockLength
  bad : Fin s → Finset (Fin (q ^ blockLength))
  bad_fraction : ∀ j, j ≠ j₀ →
    ((bad j).card : ℝ) / (q ^ blockLength : ℕ) ≤ 1 / (8 * (s : ℝ))
  gap : TSBlockGap F Ff σ hq a blockLength (tsLabelGood j₀ bad)

theorem tsFramedEntryAverage_cast_modulus {a R T : ℕ} (hq : 2 ≤ q)
    (centered : ({j : Fin s // j ≠ j₀} ⊕ O') → Bool) (length : ℕ) (hRT : R = T)
    (state : TSConfig F Ff σ a) (D : ({j : Fin s // j ≠ j₀} ⊕ O') → Fin R)
    (x : F.FramedControlStates Ff a) (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : {j : Fin s // j ≠ j₀} ⊕ O') → Automaton.ImageState (S := Sf o)) :
    tsFramedEntryAverage F Ff σ hq centered length state (fun o => Fin.cast hRT (D o)) x
        outgoing outgoingf =
      tsFramedEntryAverage F Ff σ hq centered length state D x outgoing outgoingf := by
  subst T
  rfl

/-- Paper, proof of `b:two-slopes`, "Iteration": the framed entry average at every length is
bounded by the single-offset moment majorant of the offsets of the reference slope, with
`length / b` complete blocks. -/
theorem TSGapData.exists_framedEntry_moment_bound {hq : 2 ≤ q} {a : ℕ}
    (data : TSGapData j₀ F Ff σ hq a) :
    ∃ g : ℝ, 0 < g ∧ (s : ℝ) * g ≤ 1 ∧ g ≤ 1 ∧
      ∀ (length : ℕ) (D : Fin s → Fin (q ^ length)) (E : O' → Fin (q ^ length))
        (centered : ({j : Fin s // j ≠ j₀} ⊕ O') → Bool) (state : TSConfig F Ff σ a)
        (x : F.FramedControlStates Ff a) (outgoing : Automaton.ImageState (S := S))
        (outgoingf : (o : {j : Fin s // j ≠ j₀} ⊕ O') → Automaton.ImageState (S := Sf o)),
        Real.sqrt ‖tsFramedEntryAverage F Ff σ hq centered length state
          (tsOffsets j₀ D E) x outgoing outgoingf‖ ≤
          automataOffsetMomentMajorant (m := length / data.blockLength)
            (pow_pos (by omega : 0 < q) data.blockLength) j₀ data.bad D g := by
  have hs : (0 : ℝ) < s := by exact_mod_cast Nat.zero_lt_of_lt j₀.isLt
  obtain ⟨g, hg, hcap, hg1, hdecay⟩ := ts_uniform_backward_decay F Ff σ hq a data.blockLength
    (tsLabelGood j₀ data.bad) data.gap (1 / (s : ℝ)) (one_div_pos.mpr hs)
  refine ⟨g, hg, ?_, hg1, ?_⟩
  · have h := (le_div_iff₀ hs).mp hcap
    simpa only [mul_comm] using h
  intro length D E centered state x outgoing outgoingf
  let b := data.blockLength
  have hR : 0 < q ^ b := pow_pos (by omega) b
  let k := length % b
  let m := length / b
  have hlength : b * m + k = length := by
    simpa only [m, k, Nat.add_comm] using Nat.mod_add_div length b
  have hmodulus : carryTreeModulus (q ^ b) (q ^ k) m = q ^ length := by
    rw [carryTreeModulus_base_power, hlength]
  let D' (j : Fin s) : Fin (carryTreeModulus (q ^ b) (q ^ k) m) := Fin.cast hmodulus.symm (D j)
  let E' (o : O') : Fin (carryTreeModulus (q ^ b) (q ^ k) m) := Fin.cast hmodulus.symm (E o)
  have hbound := sqrt_norm_tsFramedEntryAverage_le_exp F Ff σ hq a b (tsLabelGood j₀ data.bad)
    g hdecay k m (tsOffsets j₀ D' E') centered state x outgoing outgoingf
  have hblocks : framedOffsetBlocks hR (q ^ k) m (tsOffsets j₀ D' E') =
      List.ofFn (fun h o => radixPrefix hR m (tsOffsets j₀ D' E' o) h) := by
    rw [framedOffsetBlocks_eq_ofFn]
    apply congrArg List.ofFn
    funext h o
    apply Fin.ext
    exact (radixPrefix_apply_val hR m _ h).symm
  rw [hblocks, tsLabelGood_count_eq hR j₀ data.bad D' E'] at hbound
  have hmajorant := exp_automataGoodBlockCount_half_le_majorant (m := m) hR j₀ data.bad D' g hg.le
  have haverage : tsFramedEntryAverage F Ff σ hq centered (b * m + k) state
      (tsOffsets j₀ D' E') x outgoing outgoingf =
      tsFramedEntryAverage F Ff σ hq centered length state
        (tsOffsets j₀ D E) x outgoing outgoingf := by
    rw [hlength]
    have hfun : tsOffsets j₀ D' E' =
        fun o => Fin.cast hmodulus.symm (tsOffsets j₀ D E o) := by
      funext o
      rcases o with j | o <;> rfl
    rw [hfun]
    exact tsFramedEntryAverage_cast_modulus j₀ F Ff σ hq centered length hmodulus.symm state _ x
      outgoing outgoingf
  rw [haverage] at hbound
  have hcastmaj : automataOffsetMomentMajorant (m := m) hR j₀ data.bad D' g =
      automataOffsetMomentMajorant (m := m) hR j₀ data.bad D g :=
    automataOffsetMomentMajorant_cast_modulus hR j₀ data.bad hmodulus.symm D g
  rw [hcastmaj] at hmajorant
  exact hbound.trans hmajorant

/-- The reset error of all labels has a uniform square-root power saving at the low half. -/
theorem exists_tsEntryReset_sqrt_power_bound (hq : 2 ≤ q) (a : ℕ) :
    ∃ saving constant : ℝ, 0 < saving ∧ 0 < constant ∧ ∀ length : ℕ,
      Real.sqrt (F.entryResetError Ff a (length / 2)) ≤
        constant * ((q : ℝ) ^ length) ^ (-saving) := by
  let e := (Fintype.equivFin (Option ({j : Fin s // j ≠ j₀} ⊕ O'))).symm
  let wordLength' : Option ({j : Fin s // j ≠ j₀} ⊕ O') → ℕ := fun o =>
    match o with
    | none => F.word.length
    | some o => (Ff o).word.length
  let wordLength : Fin (Fintype.card (Option ({j : Fin s // j ≠ j₀} ⊕ O'))) → ℕ :=
    fun i => wordLength' (e i)
  have hpos : ∀ i, 0 < wordLength i := by
    intro i
    simp only [wordLength, wordLength']
    split
    · exact List.length_pos_iff.mpr F.word_nonempty
    · exact List.length_pos_iff.mpr (Ff _).word_nonempty
  have hcard : 0 < Fintype.card (Option ({j : Fin s // j ≠ j₀} ⊕ O')) := Fintype.card_pos
  obtain ⟨saving, constant, hsaving, hconstant, hreset⟩ :=
    exists_uniform_halfWindow_reset_bound hq ⟨0, hcard⟩ wordLength hpos
  have hfactor : 0 < (2 : ℝ) ^ a * constant := mul_pos (by positivity) hconstant
  refine ⟨saving / 2, Real.sqrt ((2 : ℝ) ^ a * constant), half_pos hsaving,
    Real.sqrt_pos.mpr hfactor, ?_⟩
  intro length
  have hsum : (∑ i, resetProbability q (wordLength i) (length / 2)) =
      resetProbability q F.word.length (length / 2) +
        ∑ o, resetProbability q (Ff o).word.length (length / 2) := by
    rw [Equiv.sum_comp e (fun o => resetProbability q (wordLength' o) (length / 2)),
      Fintype.sum_option]
  have hpower : F.entryResetError Ff a (length / 2) ≤
      ((2 : ℝ) ^ a * constant) * ((q : ℝ) ^ length) ^ (-saving) := by
    unfold ResetFrame.entryResetError
    rw [← hsum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hreset length) (by positivity)
  simpa only [neg_div] using sqrt_power_majorant hfactor.le
    (by exact_mod_cast (pow_pos (by omega : 0 < q) length)) hpower

/-- Paper, proof of `b:two-slopes`, "Iteration": the complete raw tracked-entry window obeys
the low reset error plus the single-offset moment majorant of the reference-slope offsets at the
upper half, uniformly in all lengths, reachable incoming configurations, offsets of the other
slope and terminal pairs. -/
theorem TSGapData.exists_rawEntry_moment_bound {hq : 2 ≤ q} {a : ℕ}
    (data : TSGapData j₀ F Ff σ hq a)
    (hcop : Nat.Coprime σ.main q) (hcopf : ∀ o, Nat.Coprime (σ.foreign o) q) :
    ∃ g kappa K : ℝ, 0 < g ∧ (s : ℝ) * g ≤ 1 ∧ g ≤ 1 ∧ 0 < kappa ∧ 0 < K ∧
      ∀ (ell : ℕ) (D : Fin s → Fin (q ^ (ell / 2) * q ^ (ell - ell / 2)))
        (E : O' → Fin (q ^ (ell / 2) * q ^ (ell - ell / 2)))
        (centered : ({j : Fin s // j ≠ j₀} ⊕ O') → Bool) (state : TSEntryConfig F Ff σ a),
        TSEntryConfig.Reachable F Ff σ state →
        ∀ (outgoing : Automaton.ImageState (S := S))
          (outgoingf : (o : {j : Fin s // j ≠ j₀} ⊕ O') → Automaton.ImageState (S := Sf o)),
          Real.sqrt ‖tsEntryAverage F Ff σ hq centered ell state
            (tsOffsets j₀ D E) outgoing outgoingf‖ ≤
            K * ((q : ℝ) ^ ell) ^ (-kappa) +
              automataOffsetMomentMajorant (m := halfWindowBlockCount ell data.blockLength)
                (pow_pos (by omega : 0 < q) data.blockLength) j₀ data.bad
                (fun j => (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2))
                  (pow_pos (by omega : 0 < q) (ell / 2)) (D j)).2) g := by
  obtain ⟨g, hg, hsg, hg1, hframed⟩ := data.exists_framedEntry_moment_bound
  obtain ⟨kappa, K, hkappa, hK, hreset⟩ := exists_tsEntryReset_sqrt_power_bound j₀ F Ff hq a
  refine ⟨g, kappa, K, hg, hsg, hg1, hkappa, hK, ?_⟩
  intro ell D E centered state hreach outgoing outgoingf
  have hlo : 0 < q ^ (ell / 2) := pow_pos (by omega) _
  let low (j : Fin s) : Fin (q ^ (ell / 2)) :=
    (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo (D j)).1
  let high (j : Fin s) : Fin (q ^ (ell - ell / 2)) :=
    (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo (D j)).2
  let lowE (o : O') : Fin (q ^ (ell / 2)) :=
    (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo (E o)).1
  let highE (o : O') : Fin (q ^ (ell - ell / 2)) :=
    (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo (E o)).2
  let B := automataOffsetMomentMajorant (m := halfWindowBlockCount ell data.blockLength)
    (pow_pos (by omega : 0 < q) data.blockLength) j₀ data.bad high g
  have hB : 0 ≤ B := automataOffsetMomentMajorant_nonneg _ _ _ _ _
  have hupper (upper : TSEntryConfig F Ff σ a) (hmin : TSEntryConfig.Minimal F Ff σ upper) :
      Real.sqrt ‖tsEntryAverage F Ff σ hq centered (ell - ell / 2) upper
        (tsOffsets j₀ high highE) outgoing outgoingf‖ ≤ B := by
    rw [tsEntryAverage_eq_framed F Ff σ hq centered (ell - ell / 2) upper hmin]
    exact hframed (ell - ell / 2) high highE centered (tsEntryFrameConfig F Ff σ upper hmin)
      (tsEntryFrameCoordinates F Ff σ upper hmin) outgoing outgoingf
  have hlow := sqrt_norm_tsEntryAverage_join_le_reset F Ff σ hq hcop hcopf centered
    (ell / 2) (ell - ell / 2) state hreach (tsOffsets j₀ low lowE)
    (tsOffsets j₀ high highE) outgoing outgoingf hB hupper
  have hlength : ell / 2 + (ell - ell / 2) = ell := Nat.add_sub_of_le (Nat.div_le_self ell 2)
  have hjoin : joinFramedOffsets hlo (tsOffsets j₀ low lowE)
      (tsOffsets j₀ high highE) = tsOffsets j₀ D E := by
    funext o
    rcases o with j | o
    · exact (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo).symm_apply_apply (D j.val)
    · exact (finLowHighEquiv (q ^ (ell / 2)) (q ^ (ell - ell / 2)) hlo).symm_apply_apply (E o)
  rw [hlength, hjoin] at hlow
  exact hlow.trans (add_le_add (hreset ell) le_rfl)

end Labels

end GelfondSarnak.ArithmeticTools
