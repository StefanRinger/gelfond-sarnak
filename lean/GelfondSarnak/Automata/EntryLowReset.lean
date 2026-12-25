import GelfondSarnak.Automata.EntryRadixSeparation

/-!
# The original low reset for actual tracked configurations

The exceptional set is the literal reset-avoidance union over the same
low base input and all actual cube vertices. Reachability is stated as
the full-image history required by the automaton construction.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The literal low word at one actual cube coordinate. -/
def entryLowDigitBlock {q a R : ℕ} (hq : 0 < q) (L : ℕ)
    (base : Fin R) (increments : Fin a → Fin R) (offset carry : ℕ)
    (vertex : CubeVertex a) : DigitBlock q L :=
  finFunctionFinEquiv.symm (integerSegment 1 (q ^ L) (pow_pos hq L)
    (carryTotal base.val (fun i => (increments i).val) offset carry vertex))

/-- Paper: b:finite-window. The counted reset block is
the exact low word read by the tracked automaton. -/
theorem entryLowDigitBlock_word {q a R : ℕ} (hq : 0 < q) (L : ℕ)
    (base : Fin R) (increments : Fin a → Fin R) (offset carry : ℕ)
    (vertex : CubeVertex a) :
    List.ofFn (entryLowDigitBlock hq L base increments offset carry vertex) =
      fixedLSDWord hq L
        (carryTotal base.val (fun i => (increments i).val) offset carry vertex) := by
  simp only [entryLowDigitBlock, integerSegment, Nat.div_one, fixedLSDWord]

/-- Paper: b:finite-window. Every literal low coordinate
has the original reset-avoidance fraction under the complete base mean. -/
theorem entryLowDigitBlock_failure_fraction {q a R r : ℕ}
    (hq : 0 < q) (hR : 0 < R) (L : ℕ) (hdiv : q ^ L ∣ R)
    (increments : Fin a → Fin R) (offset carry : ℕ)
    (vertex : CubeVertex a) (reset : DigitBlock q r) :
    (((Finset.univ.filter fun base : Fin R => AvoidsReset reset
      (entryLowDigitBlock hq L base increments offset carry vertex)).card : ℝ) /
        (R : ℝ)) ≤ resetProbability q r L := by
  have h := translated_segment_reset_fraction hR (show 0 < (1 : ℕ) by decide) hq L
    (by simpa only [Nat.mul_one] using hdiv)
    ((∑ i ∈ vertex, (increments i).val) + offset + carry) reset
  convert h using 1
  congr 3
  ext base
  simp only [entryLowDigitBlock, carryTotal, Nat.add_assoc]

namespace ResetFrame

variable {q : ℕ} {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : O → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : O) → Automaton q (Sf o)} (Ff : (o : O) → ResetFrame (Mf o))

/-- Every entering image is the image of all states after a finite history. -/
def EntryConfiguration.Reachable {a : ℕ} (state : F.EntryConfiguration Ff a) : Prop :=
  (∀ vertex, ∃ history, M.image Finset.univ history = (state.1 vertex).val.1) ∧
    ∀ o vertex, ∃ history, (Mf o).image Finset.univ history = (state.2.1 o vertex).val.1

/-- The actual reset exception over one shared base and all real coordinates. -/
def entryLowResetBadSet {a R : ℕ} (hq : 0 < q) (L : ℕ)
    (state : F.EntryConfiguration Ff a) (offset : O → Fin R)
    (increments : Fin a → Fin R) : Finset (Fin R) :=
  Finset.univ.filter fun base =>
    (∃ vertex, AvoidsReset F.resetDigits
      (entryLowDigitBlock hq L base increments 0 (state.2.2.1 vertex).val vertex)) ∨
    ∃ o vertex, AvoidsReset (Ff o).resetDigits
      (entryLowDigitBlock hq L base increments (offset o).val
        (state.2.2.2 o vertex).val vertex)

/-- The literal reset-union error for the selected and foreign machines. -/
def entryResetError (a L : ℕ) : ℝ :=
  (2 : ℝ) ^ a * (resetProbability q F.word.length L +
    ∑ o, resetProbability q (Ff o).word.length L)

/-- Paper: b:finite-window. The original shared base
exception has the literal reset-union bound, uniformly in all carries,
increments and foreign offsets. -/
theorem entryLowResetBadSet_fraction {a R : ℕ} (hq : 0 < q) (hR : 0 < R)
    (L : ℕ) (hdiv : q ^ L ∣ R) (state : F.EntryConfiguration Ff a)
    (offset : O → Fin R) (increments : Fin a → Fin R) :
    ((F.entryLowResetBadSet Ff hq L state offset increments).card : ℝ) / (R : ℝ) ≤
      F.entryResetError Ff a L := by
  let bad : CubeVertex a ⊕ (O × CubeVertex a) → Finset (Fin R) := Sum.elim
    (fun vertex => Finset.univ.filter fun base => AvoidsReset F.resetDigits
      (entryLowDigitBlock hq L base increments 0 (state.2.2.1 vertex).val vertex))
    (fun ov => Finset.univ.filter fun base => AvoidsReset (Ff ov.1).resetDigits
      (entryLowDigitBlock hq L base increments (offset ov.1).val
        (state.2.2.2 ov.1 ov.2).val ov.2))
  let bound : CubeVertex a ⊕ (O × CubeVertex a) → ℝ := Sum.elim
    (fun _ => resetProbability q F.word.length L)
    (fun ov => resetProbability q (Ff ov.1).word.length L)
  have heq : F.entryLowResetBadSet Ff hq L state offset increments =
      Finset.univ.biUnion bad := by
    ext base
    simp only [entryLowResetBadSet, bad, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr, Prod.exists]
  have hone (i : CubeVertex a ⊕ (O × CubeVertex a)) :
      ((bad i).card : ℝ) / (R : ℝ) ≤ bound i := by
    rcases i with vertex | ⟨o, vertex⟩
    · exact entryLowDigitBlock_failure_fraction hq hR L hdiv increments
        0 (state.2.2.1 vertex).val vertex F.resetDigits
    · exact entryLowDigitBlock_failure_fraction hq hR L hdiv increments
        (offset o).val (state.2.2.2 o vertex).val vertex (Ff o).resetDigits
  rw [heq]
  calc
    _ ≤ ∑ i, bound i := finite_failure_union_fraction hR bad bound hone
    _ = F.entryResetError Ff a L := by
      simp only [bound, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
        Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, entryResetError]
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro o _
      change (∑ _vertex : Finset (Fin a), resetProbability q (Ff o).word.length L) = _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Paper: b:finite-window. Outside the original reset
exception, every actual low-word image is minimal, simultaneously
for all reachable entering images and all cube vertices. -/
theorem entryLowReset_success_minimal {a : ℕ} (hq : 2 ≤ q) (L : ℕ)
    (state : F.EntryConfiguration Ff a)
    (hreach : EntryConfiguration.Reachable F Ff state)
    (offset : O → Fin (q ^ L)) (increments : Fin a → Fin (q ^ L))
    (base : Fin (q ^ L))
    (hbase : base ∉ F.entryLowResetBadSet Ff (by omega) L state offset increments) :
    EntryConfiguration.Minimal F Ff
      (F.entryConfigurationStep Ff hq L (pow_pos (by omega : 0 < q) L)
        state offset (base, increments)) := by
  constructor
  · intro vertex
    obtain ⟨history, hhistory⟩ := hreach.1 vertex
    have hgood : ¬ AvoidsReset F.resetDigits
        (entryLowDigitBlock (by omega) L base increments 0
          (state.2.2.1 vertex).val vertex) := by
      intro hbad
      exact hbase (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨vertex, hbad⟩⟩)
    have h := F.minimal_image_of_not_avoidsReset _ history hgood
    rw [hhistory, entryLowDigitBlock_word] at h
    change M.MinimalImage (M.tracked.run _ (state.1 vertex)).val.1
    rw [M.tracked_run]
    exact h
  · intro o vertex
    obtain ⟨history, hhistory⟩ := hreach.2 o vertex
    have hgood : ¬ AvoidsReset (Ff o).resetDigits
        (entryLowDigitBlock (by omega) L base increments (offset o).val
          (state.2.2.2 o vertex).val vertex) := by
      intro hbad
      exact hbase (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr ⟨o, vertex, hbad⟩⟩)
    have h := (Ff o).minimal_image_of_not_avoidsReset _ history hgood
    rw [hhistory, entryLowDigitBlock_word] at h
    change (Mf o).MinimalImage ((Mf o).tracked.run _ (state.2.1 o vertex)).val.1
    rw [(Mf o).tracked_run]
    exact h

end ResetFrame
end
end GelfondSarnak.Automata
