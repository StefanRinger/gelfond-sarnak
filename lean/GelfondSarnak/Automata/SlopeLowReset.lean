import GelfondSarnak.Automata.SlopeEntry
import GelfondSarnak.Automata.EntryExceptionAverage
import GelfondSarnak.Automata.WindowOffsetDecay

/-!
# The low reset for two slopes

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": "Read
`⌊ℓ/2⌋` low digits. At every vertex and label the input modulo this power of `q` is uniform
because `e` is a unit and `u₀` is uniform. Disjoint trials for a reset word and a union bound give
probability `O(Q^{-δ₀})` of any nonminimal incoming image after these digits."

Slope-`e` counterparts of `EntryLowReset.lean`, `EntryRadixSeparation.lean` and
`EntryLowSeparation.lean` for the two-label configurations of `SlopeEntry.lean`:

* `slopeConfigurationStep`: the tracked pairs and carries after one low block;
* `slopeEntryAverage_join`: the full average is the average over the low inputs of the
  upper averages started at the low configuration;
* `slopeLowDigitBlock_failure_fraction`: for a slope prime to `q`, the low word at one
  vertex avoids a reset word with at most the disjoint-trial probability;
* `slopeLowResetBadSet_fraction`: the union bound over all vertices and both labels;
* `norm_slopeEntryAverage_join_le_reset`: the full average is at most the reset error
  plus any bound valid at all minimal upper configurations.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The low word of a label of slope `e` at one cube vertex, as a digit block. -/
def slopeLowDigitBlock {q a R : ℕ} (hq : 0 < q) (L e : ℕ) (base : Fin R)
    (increments : Fin a → Fin R) (offset carry : ℕ) (ω : CubeVertex a) : DigitBlock q L :=
  finFunctionFinEquiv.symm (integerSegment 1 (q ^ L) (pow_pos hq L)
    (slopeTotal e base.val (fun i => (increments i).val) offset carry ω))

/-- The counted digit block is the low word read by the tracked automaton. -/
theorem slopeLowDigitBlock_word {q a R : ℕ} (hq : 0 < q) (L e : ℕ) (base : Fin R)
    (increments : Fin a → Fin R) (offset carry : ℕ) (ω : CubeVertex a) :
    List.ofFn (slopeLowDigitBlock hq L e base increments offset carry ω) =
      fixedLSDWord hq L (slopeTotal e base.val (fun i => (increments i).val) offset carry ω) := by
  simp only [slopeLowDigitBlock, integerSegment, Nat.div_one, fixedLSDWord]

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": "the input modulo
this power of `q` is uniform because `e` is a unit". Multiplication by a slope prime to `q`
followed by a translation permutes the residues modulo `q^L`. -/
theorem slopeResidue_injective {q : ℕ} (hq : 0 < q) (L e : ℕ) (he : Nat.Coprime e q) (B : ℕ) :
    Function.Injective (fun base : Fin (q ^ L) =>
      (⟨(e * base.val + B) % q ^ L, Nat.mod_lt _ (pow_pos hq L)⟩ : Fin (q ^ L))) := by
  intro x y hxy
  have h : (e * x.val + B) % q ^ L = (e * y.val + B) % q ^ L := congrArg Fin.val hxy
  have h1 : e * x.val ≡ e * y.val [MOD q ^ L] := Nat.ModEq.add_right_cancel' B h
  have hg : Nat.gcd (q ^ L) e = 1 := Nat.Coprime.symm (Nat.Coprime.pow_right L he)
  have h2 : x.val % q ^ L = y.val % q ^ L := Nat.ModEq.cancel_left_of_coprime hg h1
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h2
  exact Fin.ext h2

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": for a slope `e`
prime to `q` the low word at a fixed vertex, with uniform base input `u₀ ∈ [0, q^L)`, avoids a
fixed reset word with at most the disjoint-trial probability. -/
theorem slopeLowDigitBlock_failure_fraction {q a r : ℕ} (hq : 0 < q) (L e : ℕ)
    (he : Nat.Coprime e q) (increments : Fin a → Fin (q ^ L)) (offset carry : ℕ)
    (ω : CubeVertex a) (reset : DigitBlock q r) :
    (((Finset.univ.filter fun base : Fin (q ^ L) => AvoidsReset reset
      (slopeLowDigitBlock hq L e base increments offset carry ω)).card : ℝ) /
        ((q ^ L : ℕ) : ℝ)) ≤ resetProbability q r L := by
  let B := e * (∑ i ∈ ω, (increments i).val) + offset + carry
  let φ : Fin (q ^ L) → Fin (q ^ L) := fun base =>
    ⟨(e * base.val + B) % q ^ L, Nat.mod_lt _ (pow_pos hq L)⟩
  have hφ : Function.Bijective φ :=
    Finite.injective_iff_bijective.mp (slopeResidue_injective hq L e he B)
  have hblock (base : Fin (q ^ L)) :
      slopeLowDigitBlock hq L e base increments offset carry ω =
        finFunctionFinEquiv.symm (φ base) := by
    unfold slopeLowDigitBlock
    congr 1
    apply Fin.ext
    simp only [integerSegment, Nat.div_one, slopeTotal, φ, B]
    congr 1
    ring
  let E : Fin (q ^ L) ≃ DigitBlock q L :=
    (Equiv.ofBijective φ hφ).trans finFunctionFinEquiv.symm
  have hcard : (Finset.univ.filter fun base : Fin (q ^ L) => AvoidsReset reset
      (slopeLowDigitBlock hq L e base increments offset carry ω)).card =
      Fintype.card {w : DigitBlock q L // AvoidsReset reset w} := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (E.subtypeEquiv (fun base => by rw [hblock]; rfl))
  rw [hcard, Nat.cast_pow]
  exact avoidsReset_fraction_le hq reset L

namespace ResetFrame

variable {q : ℕ} {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
  {M : Automaton q S} {M' : Automaton q S'} (F : ResetFrame M) (F' : ResetFrame M')

/-- The tracked pairs and carries after reading one low block of inputs (radix `R`, word length
`length`): slope `c` with offset `0`, slope `d` with offset `β`. -/
def slopeConfigurationStep {a R : ℕ} (hq : 2 ≤ q) (c d length : ℕ) (hR : 0 < R)
    (state : F.SlopeConfiguration F' a c d) (β : Fin R) (choice : CarryInput a R) :
    F.SlopeConfiguration F' a c d :=
  (fun ω => M.tracked.run (fixedLSDWord (by omega) length
      (slopeTotal c choice.1.val (fun i => (choice.2 i).val) 0 (state.2.2.1 ω).val ω))
        (state.1 ω),
    fun ω => M'.tracked.run (fixedLSDWord (by omega) length
      (slopeTotal d choice.1.val (fun i => (choice.2 i).val) β.val (state.2.2.2 ω).val ω))
        (state.2.1 ω),
    fun ω => slopeStep hR c choice ⟨0, hR⟩ (state.2.2.1 ω) ω,
    fun ω => slopeStep hR d choice β (state.2.2.2 ω) ω)

/-- The word of the joined input in the form used by the low/high split. -/
theorem fixedLSDWord_slopeJoin {a : ℕ} (hq : 2 ≤ q) (l k e : ℕ)
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k)) (dl : Fin (q ^ l)) (dh : Fin (q ^ k))
    (r : ℕ) (ω : CubeVertex a) :
    fixedLSDWord (q := q) (by omega) (l + k)
      (slopeTotal e (joinCarryInput (pow_pos (by omega : 0 < q) l) u v).1.val
        (fun i => ((joinCarryInput (pow_pos (by omega : 0 < q) l) u v).2 i).val)
        ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (dl, dh)).val
        r ω) =
      fixedLSDWord (q := q) (by omega) l
          (slopeTotal e u.1.val (fun i => (u.2 i).val) dl.val r ω) ++
        fixedLSDWord (q := q) (by omega) k
          (slopeTotal e v.1.val (fun i => (v.2 i).val) dh.val
            (slopeQuotient (q ^ l) e u.1.val (fun i => (u.2 i).val) dl.val r ω) ω) := by
  rw [fixedLSDWord_slopeTotal_join hq l k e u v dl dh r ω]
  congr 1
  apply fixedLSDWord_congr
  exact Nat.mod_mod _ _

/-- Paper, proof of Lemma `b:two-slopes` ("Read `⌊ℓ/2⌋` low digits"): every summand of the
full entry cube is the upper cube evaluated from the tracked low configuration, including
nonminimal entering images. -/
theorem slopeEntryCube_join {a : ℕ} (hq : 2 ≤ q) (c d : ℕ) (centered : Bool) (l k : ℕ)
    (state : F.SlopeConfiguration F' a c d) (βl : Fin (q ^ l)) (βh : Fin (q ^ k))
    (u : CarryInput a (q ^ l)) (v : CarryInput a (q ^ k))
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) :
    F.slopeEntryCube F' hq c d centered (l + k) state
      ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (βl, βh))
      (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) outgoing outgoing' =
      F.slopeEntryCube F' hq c d centered k
        (F.slopeConfigurationStep F' hq c d l (pow_pos (by omega : 0 < q) l) state βl u)
        βh v outgoing outgoing' := by
  let hR : 0 < q ^ l := pow_pos (by omega) l
  let hT : 0 < q ^ k := pow_pos (by omega) k
  have hmain (r : ℕ) (ω : CubeVertex a) :=
    fixedLSDWord_slopeJoin hq l k c u v ⟨0, hR⟩ ⟨0, hT⟩ r ω
  have hz : ((finLowHighEquiv (q ^ l) (q ^ k) hR).symm (⟨0, hR⟩, ⟨0, hT⟩)).val = 0 := by
    change 0 + q ^ l * 0 = 0
    omega
  simp only [hz] at hmain
  unfold slopeEntryCube
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro ω _
    rw [hmain, F.wordEntry_append]
    rfl
  · apply Finset.prod_congr rfl
    intro ω _
    rw [fixedLSDWord_slopeJoin hq l k d u v βl βh, F'.wordEntry_append]
    rfl

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": the full average
is the complete average, over all low inputs, of the upper averages started at the tracked low
configuration. Neither side is conditioned on a successful reset. -/
theorem slopeEntryAverage_join {a : ℕ} (hq : 2 ≤ q) (c d : ℕ) (centered : Bool) (l k : ℕ)
    (state : F.SlopeConfiguration F' a c d) (βl : Fin (q ^ l)) (βh : Fin (q ^ k))
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) :
    F.slopeEntryAverage F' hq c d centered (l + k) state
      ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (βl, βh))
      outgoing outgoing' =
      (Fintype.card (CarryInput a (q ^ l)) : ℂ)⁻¹ *
        ∑ u : CarryInput a (q ^ l), F.slopeEntryAverage F' hq c d centered k
          (F.slopeConfigurationStep F' hq c d l (pow_pos (by omega : 0 < q) l) state βl u)
          βh outgoing outgoing' := by
  unfold slopeEntryAverage
  rw [← (carryInputLowHighEquiv a (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm.sum_comp
    (fun choice => F.slopeEntryCube F' hq c d centered (l + k) state
      ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (βl, βh))
      choice outgoing outgoing')]
  rw [Fintype.sum_prod_type]
  change _ * (∑ u : CarryInput a (q ^ l), ∑ v : CarryInput a (q ^ k),
    F.slopeEntryCube F' hq c d centered (l + k) state
      ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (βl, βh))
      (joinCarryInput (pow_pos (by omega : 0 < q) l) u v) outgoing outgoing') = _
  simp_rw [F.slopeEntryCube_join F' hq c d centered l k]
  simp only [card_carryInput, mul_pow, Nat.cast_mul, mul_inv_rev]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- The entry average has modulus at most one, before any reset. -/
theorem norm_slopeEntryAverage_le_one {a R : ℕ} (hq : 2 ≤ q) (hR : 0 < R) (c d : ℕ)
    (centered : Bool) (length : ℕ) (state : F.SlopeConfiguration F' a c d) (β : Fin R)
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S')) :
    ‖F.slopeEntryAverage F' hq c d centered length state β outgoing outgoing'‖ ≤ 1 := by
  let _ : Nonempty (CarryInput a R) := ⟨(⟨0, hR⟩, fun _ => ⟨0, hR⟩)⟩
  have hc : (0 : ℝ) < Fintype.card (CarryInput a R) := by exact_mod_cast Fintype.card_pos
  unfold slopeEntryAverage
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card (CarryInput a R) : ℝ)⁻¹ * ∑ choice : CarryInput a R,
        ‖F.slopeEntryCube F' hq c d centered length state β choice outgoing outgoing'‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)
    _ ≤ (Fintype.card (CarryInput a R) : ℝ)⁻¹ * ∑ _choice : CarryInput a R, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun choice _ =>
          F.norm_slopeEntryCube_le_one F' hq c d centered length state β choice outgoing
            outgoing')
        (inv_nonneg.mpr hc.le)
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hc.ne']

/-- Every entering image is the image of all states after a finite history. -/
def slopeReachable {a c d : ℕ} (state : F.SlopeConfiguration F' a c d) : Prop :=
  (∀ ω, ∃ history, M.image Finset.univ history = (state.1 ω).val.1) ∧
    ∀ ω, ∃ history, M'.image Finset.univ history = (state.2.1 ω).val.1

/-- Minimum rank of every tracked image of both labels. -/
def slopeMinimal {a c d : ℕ} (state : F.SlopeConfiguration F' a c d) : Prop :=
  (∀ ω, M.MinimalImage (state.1 ω).val.1) ∧ ∀ ω, M'.MinimalImage (state.2.1 ω).val.1

/-- The reset exception over one shared base input: some low word of either label avoids the
reset word of its frame. -/
def slopeLowResetBadSet {a R : ℕ} (hq : 0 < q) (L c d : ℕ)
    (state : F.SlopeConfiguration F' a c d) (β : Fin R) (increments : Fin a → Fin R) :
    Finset (Fin R) :=
  Finset.univ.filter fun base =>
    (∃ ω, AvoidsReset F.resetDigits
      (slopeLowDigitBlock hq L c base increments 0 (state.2.2.1 ω).val ω)) ∨
    ∃ ω, AvoidsReset F'.resetDigits
      (slopeLowDigitBlock hq L d base increments β.val (state.2.2.2 ω).val ω)

/-- The reset-union error for both labels. -/
def slopeResetError (a L : ℕ) : ℝ :=
  (2 : ℝ) ^ a * (resetProbability q F.word.length L + resetProbability q F'.word.length L)

theorem slopeResetError_nonneg (hq : 1 ≤ q) (a L : ℕ) : 0 ≤ F.slopeResetError F' a L := by
  unfold slopeResetError
  exact mul_nonneg (by positivity)
    (add_nonneg (resetProbability_nonneg hq _ _) (resetProbability_nonneg hq _ _))

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": "Disjoint trials
for a reset word and a union bound give probability `O(Q^{-δ₀})`". The shared base exception has
the reset-union bound, uniformly in all carries, increments and offsets, for slopes prime to
`q`. -/
theorem slopeLowResetBadSet_fraction {a c d L : ℕ} (hq : 0 < q) (hc : Nat.Coprime c q)
    (hd : Nat.Coprime d q) (state : F.SlopeConfiguration F' a c d) (β : Fin (q ^ L))
    (increments : Fin a → Fin (q ^ L)) :
    ((F.slopeLowResetBadSet F' hq L c d state β increments).card : ℝ) / ((q ^ L : ℕ) : ℝ) ≤
      F.slopeResetError F' a L := by
  let bad : CubeVertex a ⊕ CubeVertex a → Finset (Fin (q ^ L)) := Sum.elim
    (fun ω => Finset.univ.filter fun base => AvoidsReset F.resetDigits
      (slopeLowDigitBlock hq L c base increments 0 (state.2.2.1 ω).val ω))
    (fun ω => Finset.univ.filter fun base => AvoidsReset F'.resetDigits
      (slopeLowDigitBlock hq L d base increments β.val (state.2.2.2 ω).val ω))
  let bound : CubeVertex a ⊕ CubeVertex a → ℝ := Sum.elim
    (fun _ => resetProbability q F.word.length L)
    (fun _ => resetProbability q F'.word.length L)
  have heq : F.slopeLowResetBadSet F' hq L c d state β increments =
      Finset.univ.biUnion bad := by
    ext base
    simp only [slopeLowResetBadSet, bad, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  have hone (i : CubeVertex a ⊕ CubeVertex a) :
      ((bad i).card : ℝ) / ((q ^ L : ℕ) : ℝ) ≤ bound i := by
    rcases i with ω | ω
    · exact slopeLowDigitBlock_failure_fraction hq L c hc increments 0
        (state.2.2.1 ω).val ω F.resetDigits
    · exact slopeLowDigitBlock_failure_fraction hq L d hd increments β.val
        (state.2.2.2 ω).val ω F'.resetDigits
  rw [heq]
  calc
    _ ≤ ∑ i, bound i := finite_failure_union_fraction (pow_pos hq L) bad bound hone
    _ = F.slopeResetError F' a L := by
      simp only [bound, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
        Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, slopeResetError]
      ring

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": outside the reset
exception every low-word image of both labels is minimal, simultaneously at all vertices. -/
theorem slopeLowReset_success_minimal {a c d : ℕ} (hq : 2 ≤ q) (L : ℕ)
    (state : F.SlopeConfiguration F' a c d) (hreach : F.slopeReachable F' state)
    (β : Fin (q ^ L)) (increments : Fin a → Fin (q ^ L)) (base : Fin (q ^ L))
    (hbase : base ∉ F.slopeLowResetBadSet F' (by omega) L c d state β increments) :
    F.slopeMinimal F' (F.slopeConfigurationStep F' hq c d L (pow_pos (by omega : 0 < q) L)
      state β (base, increments)) := by
  constructor
  · intro ω
    obtain ⟨history, hhistory⟩ := hreach.1 ω
    have hgood : ¬ AvoidsReset F.resetDigits
        (slopeLowDigitBlock (by omega) L c base increments 0 (state.2.2.1 ω).val ω) := by
      intro hbad
      exact hbase (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ω, hbad⟩⟩)
    have h := F.minimal_image_of_not_avoidsReset _ history hgood
    rw [hhistory, slopeLowDigitBlock_word] at h
    change M.MinimalImage (M.tracked.run _ (state.1 ω)).val.1
    rw [M.tracked_run]
    exact h
  · intro ω
    obtain ⟨history, hhistory⟩ := hreach.2 ω
    have hgood : ¬ AvoidsReset F'.resetDigits
        (slopeLowDigitBlock (by omega) L d base increments β.val (state.2.2.2 ω).val ω) := by
      intro hbad
      exact hbase (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ω, hbad⟩⟩)
    have h := F'.minimal_image_of_not_avoidsReset _ history hgood
    rw [hhistory, slopeLowDigitBlock_word] at h
    change M'.MinimalImage (M'.tracked.run _ (state.2.1 ω)).val.1
    rw [M'.tracked_run]
    exact h

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Entry and continuation": the full average
loses only the counted low-reset error before a bound valid at all minimal upper configurations
applies. -/
theorem norm_slopeEntryAverage_join_le_reset {a c d : ℕ} (hq : 2 ≤ q) (hc : Nat.Coprime c q)
    (hd : Nat.Coprime d q) (centered : Bool) (l k : ℕ) (state : F.SlopeConfiguration F' a c d)
    (hreach : F.slopeReachable F' state) (βl : Fin (q ^ l)) (βh : Fin (q ^ k))
    (outgoing : Automaton.ImageState (S := S)) (outgoing' : Automaton.ImageState (S := S'))
    {B : ℝ} (hB : 0 ≤ B)
    (hupper : ∀ upper : F.SlopeConfiguration F' a c d, F.slopeMinimal F' upper →
      ‖F.slopeEntryAverage F' hq c d centered k upper βh outgoing outgoing'‖ ≤ B) :
    ‖F.slopeEntryAverage F' hq c d centered (l + k) state
      ((finLowHighEquiv (q ^ l) (q ^ k) (pow_pos (by omega : 0 < q) l)).symm (βl, βh))
      outgoing outgoing'‖ ≤ F.slopeResetError F' a l + B := by
  let hR : 0 < q ^ l := pow_pos (by omega) l
  let _ : Nonempty (Fin (q ^ l)) := ⟨⟨0, hR⟩⟩
  let bad : Finset (CarryInput a (q ^ l)) := Finset.univ.filter fun u =>
    u.1 ∈ F.slopeLowResetBadSet F' (by omega) l c d state βl u.2
  have hbad : (bad.card : ℝ) / (Fintype.card (CarryInput a (q ^ l)) : ℝ) ≤
      F.slopeResetError F' a l := by
    have hp := product_exception_fraction_le
      (B := Fin (q ^ l)) (I := Fin a → Fin (q ^ l))
      (fun increments => F.slopeLowResetBadSet F' (by omega) l c d state βl increments)
      (epsilon := F.slopeResetError F' a l) (by
        intro increments
        simpa only [Fintype.card_fin] using F.slopeLowResetBadSet_fraction F'
          (by omega) hc hd state βl increments)
    simp only [CarryInput, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hp ⊢
    convert hp using 1
    congr 2
    apply congrArg Finset.card
    ext u
    simp [bad]
  rw [F.slopeEntryAverage_join F' hq c d centered l k]
  have hnorm := norm_finiteMean_le_exception
    (fun u : CarryInput a (q ^ l) => F.slopeEntryAverage F' hq c d centered k
      (F.slopeConfigurationStep F' hq c d l hR state βl u) βh outgoing outgoing')
    bad hB
    (fun u => F.norm_slopeEntryAverage_le_one F' hq (pow_pos (by omega : 0 < q) k) c d
      centered k _ βh outgoing outgoing')
    (by
      intro u hu
      apply hupper
      apply F.slopeLowReset_success_minimal F' hq l state hreach βl u.2 u.1
      intro hmem
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
  exact hnorm.trans (add_le_add hbad le_rfl)

end ResetFrame
end
end GelfondSarnak.Automata
