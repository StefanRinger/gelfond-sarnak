import GelfondSarnak.ArithmeticTools.TwoSlopesFramed
import GelfondSarnak.Automata.EntryLowSeparation

/-!
# The low reset for labels of several slopes

Paper, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": "Read `⌊ℓ/2⌋` low
digits. At every vertex and label the input modulo this power of `q` is uniform because `e` is a
unit and `u₀` is uniform. Disjoint trials for a reset word and a union bound give probability
`O(Q^{-δ₀})` of any nonminimal incoming image after these digits."

Several-slope versions of `Automata/EntryRadixSeparation.lean`, `Automata/EntryLowReset.lean` and
`Automata/EntryLowSeparation.lean`; the reset error is the one-slope `entryResetError`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))
  (σ : SlopeProfile O)

/-- Paper, proof of `b:two-slopes` ("Read `⌊ℓ/2⌋` low digits"): every summand of the full entry
cube is the upper cube evaluated from the tracked low configuration, including nonminimal
entering images. -/
theorem tsEntryCube_join {a : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (l k : ℕ)
    (state : TSEntryConfig F Ff σ a) (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k))
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    tsEntryCube F Ff σ hq centered (l + k) state
        (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
        (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) outgoing outgoingf =
      tsEntryCube F Ff σ hq centered k
        (tsEntryStep F Ff σ hq l (pow_pos (by omega : 0 < q) l) state d u) D v outgoing
          outgoingf := by
  have hq0 : 0 < q := by omega
  have hmain (r : ℕ) (ω : CubeVertex a) := tsWord_join hq l k σ.main u v
    ⟨0, pow_pos hq0 l⟩ ⟨0, pow_pos hq0 k⟩ r ω
  rw [joinFramedOffsets_zero hq0] at hmain
  unfold tsEntryCube
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro ω _
    rw [hmain, F.wordEntry_append]
    rfl
  · apply Finset.prod_congr rfl
    intro o _
    apply Finset.prod_congr rfl
    intro ω _
    simp only [joinFramedOffsets]
    rw [tsWord_join, (Ff o).wordEntry_append]
    rfl

/-- Paper, proof of `b:two-slopes`: the full average is the complete average of the upper entry
averages over all low inputs. Neither side conditions on reset success. -/
theorem tsEntryAverage_join {a : ℕ} (hq : 2 ≤ q) (centered : O → Bool) (l k : ℕ)
    (state : TSEntryConfig F Ff σ a) (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o)) :
    tsEntryAverage F Ff σ hq centered (l + k) state
        (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) outgoing outgoingf =
      (Fintype.card (CarryInput a (q ^ l)) : ℂ)⁻¹ *
        ∑ u : CarryInput a (q ^ l), tsEntryAverage F Ff σ hq centered k
          (tsEntryStep F Ff σ hq l (pow_pos (by omega : 0 < q) l) state d u) D outgoing
            outgoingf := by
  unfold tsEntryAverage
  rw [← (carryInputLowHighEquiv a (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm.sum_comp
    (fun choice => tsEntryCube F Ff σ hq centered (l + k) state
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) choice outgoing outgoingf)]
  rw [Fintype.sum_prod_type]
  change _ * (∑ u : CarryInput a (q ^ l), ∑ v : CarryInput a (q ^ k),
    tsEntryCube F Ff σ hq centered (l + k) state
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D)
      (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) outgoing outgoingf) = _
  simp_rw [tsEntryCube_join]
  simp only [card_carryInput, mul_pow, Nat.cast_mul, mul_inv_rev]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- The reset exception over one shared base input and all labels and vertices. -/
def tsLowResetBadSet {a R : ℕ} (hq : 0 < q) (L : ℕ) (state : TSEntryConfig F Ff σ a)
    (D : O → Fin R) (increments : Fin a → Fin R) : Finset (Fin R) :=
  Finset.univ.filter fun base =>
    (∃ ω, AvoidsReset F.resetDigits
      (slopeLowDigitBlock hq L σ.main base increments 0 (state.2.2.1 ω).val ω)) ∨
    ∃ o ω, AvoidsReset (Ff o).resetDigits
      (slopeLowDigitBlock hq L (σ.foreign o) base increments (D o).val (state.2.2.2 o ω).val ω)

/-- Paper, proof of `b:two-slopes`: for slopes prime to `q` the shared base exception has the
reset-union bound, uniformly in all carries, increments and offsets. -/
theorem tsLowResetBadSet_fraction {a : ℕ} (hq : 0 < q) (L : ℕ)
    (hcop : Nat.Coprime σ.main q) (hcopf : ∀ o, Nat.Coprime (σ.foreign o) q)
    (state : TSEntryConfig F Ff σ a) (D : O → Fin (q ^ L)) (increments : Fin a → Fin (q ^ L)) :
    ((tsLowResetBadSet F Ff σ hq L state D increments).card : ℝ) / ((q ^ L : ℕ) : ℝ) ≤
      F.entryResetError Ff a L := by
  let bad : CubeVertex a ⊕ (O × CubeVertex a) → Finset (Fin (q ^ L)) := Sum.elim
    (fun ω => Finset.univ.filter fun base => AvoidsReset F.resetDigits
      (slopeLowDigitBlock hq L σ.main base increments 0 (state.2.2.1 ω).val ω))
    (fun ov => Finset.univ.filter fun base => AvoidsReset (Ff ov.1).resetDigits
      (slopeLowDigitBlock hq L (σ.foreign ov.1) base increments (D ov.1).val
        (state.2.2.2 ov.1 ov.2).val ov.2))
  let bound : CubeVertex a ⊕ (O × CubeVertex a) → ℝ := Sum.elim
    (fun _ => resetProbability q F.word.length L)
    (fun ov => resetProbability q (Ff ov.1).word.length L)
  have heq : tsLowResetBadSet F Ff σ hq L state D increments = Finset.univ.biUnion bad := by
    ext base
    simp only [tsLowResetBadSet, bad, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr, Prod.exists]
  have hone (i : CubeVertex a ⊕ (O × CubeVertex a)) :
      ((bad i).card : ℝ) / ((q ^ L : ℕ) : ℝ) ≤ bound i := by
    rcases i with ω | ⟨o, ω⟩
    · exact slopeLowDigitBlock_failure_fraction hq L σ.main hcop increments 0
        (state.2.2.1 ω).val ω F.resetDigits
    · exact slopeLowDigitBlock_failure_fraction hq L (σ.foreign o) (hcopf o) increments
        (D o).val (state.2.2.2 o ω).val ω (Ff o).resetDigits
  rw [heq]
  calc
    _ ≤ ∑ i, bound i := finite_failure_union_fraction (pow_pos hq L) bad bound hone
    _ = F.entryResetError Ff a L := by
      simp only [bound, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
        Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, ResetFrame.entryResetError]
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro o _
      change (∑ _ω : Finset (Fin a), resetProbability q (Ff o).word.length L) = _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Paper, proof of `b:two-slopes`: outside the reset exception every low-word image is minimal,
simultaneously for all reachable entering images and all vertices. -/
theorem tsLowReset_success_minimal {a : ℕ} (hq : 2 ≤ q) (L : ℕ)
    (state : TSEntryConfig F Ff σ a) (hreach : TSEntryConfig.Reachable F Ff σ state)
    (D : O → Fin (q ^ L)) (increments : Fin a → Fin (q ^ L)) (base : Fin (q ^ L))
    (hbase : base ∉ tsLowResetBadSet F Ff σ (by omega) L state D increments) :
    TSEntryConfig.Minimal F Ff σ
      (tsEntryStep F Ff σ hq L (pow_pos (by omega : 0 < q) L) state D (base, increments)) := by
  constructor
  · intro ω
    obtain ⟨history, hhistory⟩ := hreach.1 ω
    have hgood : ¬ AvoidsReset F.resetDigits
        (slopeLowDigitBlock (by omega) L σ.main base increments 0 (state.2.2.1 ω).val ω) := by
      intro hbad
      exact hbase (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ω, hbad⟩⟩)
    have h := F.minimal_image_of_not_avoidsReset _ history hgood
    rw [hhistory, slopeLowDigitBlock_word] at h
    change M.MinimalImage (M.tracked.run _ (state.1 ω)).val.1
    rw [M.tracked_run]
    exact h
  · intro o ω
    obtain ⟨history, hhistory⟩ := hreach.2 o ω
    have hgood : ¬ AvoidsReset (Ff o).resetDigits
        (slopeLowDigitBlock (by omega) L (σ.foreign o) base increments (D o).val
          (state.2.2.2 o ω).val ω) := by
      intro hbad
      exact hbase (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨o, ω, hbad⟩⟩)
    have h := (Ff o).minimal_image_of_not_avoidsReset _ history hgood
    rw [hhistory, slopeLowDigitBlock_word] at h
    change (Mf o).MinimalImage ((Mf o).tracked.run _ (state.2.1 o ω)).val.1
    rw [(Mf o).tracked_run]
    exact h

/-- Paper, proof of `b:two-slopes`: the complete window average loses only the counted low reset
error before an estimate valid at all minimal upper configurations applies. -/
theorem norm_tsEntryAverage_join_le_reset {a : ℕ} (hq : 2 ≤ q)
    (hcop : Nat.Coprime σ.main q) (hcopf : ∀ o, Nat.Coprime (σ.foreign o) q)
    (centered : O → Bool) (l k : ℕ) (state : TSEntryConfig F Ff σ a)
    (hreach : TSEntryConfig.Reachable F Ff σ state)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o))
    {B : ℝ} (hB : 0 ≤ B)
    (hupper : ∀ upper : TSEntryConfig F Ff σ a, TSEntryConfig.Minimal F Ff σ upper →
      ‖tsEntryAverage F Ff σ hq centered k upper D outgoing outgoingf‖ ≤ B) :
    ‖tsEntryAverage F Ff σ hq centered (l + k) state
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) outgoing outgoingf‖ ≤
      F.entryResetError Ff a l + B := by
  have hR : 0 < q ^ l := pow_pos (by omega) l
  have : Nonempty (Fin (q ^ l)) := ⟨⟨0, hR⟩⟩
  let bad : Finset (CarryInput a (q ^ l)) := Finset.univ.filter fun u =>
    u.1 ∈ tsLowResetBadSet F Ff σ (by omega) l state d u.2
  have hbad : (bad.card : ℝ) / (Fintype.card (CarryInput a (q ^ l)) : ℝ) ≤
      F.entryResetError Ff a l := by
    have hp := product_exception_fraction_le
      (B := Fin (q ^ l)) (I := Fin a → Fin (q ^ l))
      (fun increments => tsLowResetBadSet F Ff σ (by omega) l state d increments)
      (epsilon := F.entryResetError Ff a l) (by
        intro increments
        simpa only [Fintype.card_fin] using tsLowResetBadSet_fraction F Ff σ
          (by omega) l hcop hcopf state d increments)
    simp only [CarryInput, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hp ⊢
    convert hp using 1
    congr 2
    apply congrArg Finset.card
    ext u
    simp [bad]
  rw [tsEntryAverage_join F Ff σ hq centered l k]
  have hnorm := norm_finiteMean_le_exception
    (fun u : CarryInput a (q ^ l) => tsEntryAverage F Ff σ hq centered k
      (tsEntryStep F Ff σ hq l hR state d u) D outgoing outgoingf)
    bad hB
    (fun u => norm_tsEntryAverage_le_one F Ff σ hq (pow_pos (by omega : 0 < q) k)
      centered k _ D outgoing outgoingf)
    (by
      intro u hu
      apply hupper
      apply tsLowReset_success_minimal F Ff σ hq l state hreach d u.2 u.1
      intro hmem
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
  exact hnorm.trans (add_le_add hbad le_rfl)

/-- The square-root form: square-root reset error plus the square-root upper bound. -/
theorem sqrt_norm_tsEntryAverage_join_le_reset {a : ℕ} (hq : 2 ≤ q)
    (hcop : Nat.Coprime σ.main q) (hcopf : ∀ o, Nat.Coprime (σ.foreign o) q)
    (centered : O → Bool) (l k : ℕ) (state : TSEntryConfig F Ff σ a)
    (hreach : TSEntryConfig.Reachable F Ff σ state)
    (d : O → Fin (q ^ l)) (D : O → Fin (q ^ k))
    (outgoing : Automaton.ImageState (S := S))
    (outgoingf : (o : O) → Automaton.ImageState (S := Sf o))
    {B : ℝ} (hB : 0 ≤ B)
    (hupper : ∀ upper : TSEntryConfig F Ff σ a, TSEntryConfig.Minimal F Ff σ upper →
      Real.sqrt ‖tsEntryAverage F Ff σ hq centered k upper D outgoing outgoingf‖ ≤ B) :
    Real.sqrt ‖tsEntryAverage F Ff σ hq centered (l + k) state
      (joinFramedOffsets (pow_pos (by omega : 0 < q) l) d D) outgoing outgoingf‖ ≤
      Real.sqrt (F.entryResetError Ff a l) + B := by
  have hn := norm_tsEntryAverage_join_le_reset F Ff σ hq hcop hcopf centered l k state hreach
    d D outgoing outgoingf (sq_nonneg B) (by
      intro upper hmin
      have h := hupper upper hmin
      have hs := Real.sq_sqrt (norm_nonneg
        (tsEntryAverage F Ff σ hq centered k upper D outgoing outgoingf))
      have hs0 := Real.sqrt_nonneg
        ‖tsEntryAverage F Ff σ hq centered k upper D outgoing outgoingf‖
      nlinarith)
  have he : 0 ≤ F.entryResetError Ff a l := by
    unfold ResetFrame.entryResetError
    apply mul_nonneg (by positivity)
    exact add_nonneg (resetProbability_nonneg (by omega) _ _)
      (Finset.sum_nonneg fun o _ => resetProbability_nonneg (by omega) _ _)
  apply (Real.sqrt_le_sqrt hn).trans
  have hs := Real.sq_sqrt (add_nonneg he (sq_nonneg B))
  have hs0 := Real.sqrt_nonneg (F.entryResetError Ff a l + B ^ 2)
  have heq := Real.sq_sqrt he
  have he0 := Real.sqrt_nonneg (F.entryResetError Ff a l)
  nlinarith

end GelfondSarnak.ArithmeticTools
