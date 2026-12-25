import GelfondSarnak.Automata.ActualBlockChoices
import GelfondSarnak.Automata.CommonBlockGeometry

/-!
# Exact canonical data for a simultaneous control block

This structure records only explicit integers, words and their exact
length/value identities for every vertex and every allowed incoming carry.
It contains no outgoing-array identity, group isolation, operator norm or
window estimate. Those consequences are derived from the literal words.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S}

/-- Exact numerical input data for one common padded control block. -/
structure CanonicalBlockFamily (F : ResetFrame M) (hq : 2 ≤ q)
    (C : Type*) (a b m : ℕ) where
  base : C → ℕ
  increment : C → Fin a → ℕ
  loop : C → List (Fin q)
  loop_returns : ∀ c, F.act F.baseImage (loop c) = F.baseImage
  low : C → CubeVertex a → Fin (a + 2) → List (Fin q)
  tag : C → CubeVertex a → Fin (a + 2) → UpperControlTag q
  length : ∀ c vertex carry,
    (low c vertex carry).length + (F.upperControlWord hq (loop c) (tag c vertex carry)).length + m = b
  value : ∀ c vertex carry,
    carryTotal (base c) (increment c) 0 carry.val vertex =
      lsdWordValue (low c vertex carry) + q ^ (low c vertex carry).length *
        lsdWordValue (F.upperControlWord hq (loop c) (tag c vertex carry))

namespace CanonicalBlockFamily

variable {F : ResetFrame M} {hq : 2 ≤ q} {C : Type*} {a b m : ℕ}
  (data : CanonicalBlockFamily F hq C a b m)

/-- Paper: b:finite-window. The actual canonical integer word is
literally the lower word, upper control and common zero padding. -/
theorem canonical_word_eq (c : C) (vertex : CubeVertex a) (carry : Fin (a + 2)) :
    fixedLSDWord (by omega) b
      (carryTotal (data.base c) (data.increment c) 0 carry.val vertex) =
        data.low c vertex carry ++
          (F.upperControlWord hq (data.loop c) (data.tag c vertex carry) ++
            List.replicate m ⟨0, by omega⟩) := by
  apply fixedLSDWord_eq_of_exact_value hq
  · simpa only [List.length_append, List.length_replicate, Nat.add_assoc]
      using data.length c vertex carry
  · rw [data.value c vertex carry]
    exact padded_control_value ⟨0, by omega⟩ rfl (data.low c vertex carry)
      (F.upperControlWord hq (data.loop c) (data.tag c vertex carry)) m

/-- Paper: b:finite-window. Every actual full cube integer, including
all allowed incoming carries, lies below the bottom of the common high
zero padding. This follows from exact digit values and word lengths. -/
theorem total_lt_padding_cut (c : C) (vertex : CubeVertex a) (carry : Fin (a + 2)) :
    carryTotal (data.base c) (data.increment c) 0 carry.val vertex < q ^ (b - m) := by
  let low := data.low c vertex carry
  let upper := F.upperControlWord hq (data.loop c) (data.tag c vertex carry)
  have hlength : (low ++ upper).length = b - m := by
    have h := data.length c vertex carry
    simp only [List.length_append]
    change (data.low c vertex carry).length +
      (F.upperControlWord hq (data.loop c) (data.tag c vertex carry)).length = b - m
    omega
  rw [data.value c vertex carry]
  change lsdWordValue low + q ^ low.length * lsdWordValue upper < q ^ (b - m)
  rw [← lsdWordValue_append, ← hlength]
  exact lsdWordValue_lt hq (low ++ upper)

/-- Every actual base input belongs to the complete numerical block. -/
theorem base_lt (c : C) : data.base c < q ^ b := by
  have h := data.total_lt_padding_cut c ∅ ⟨0, by omega⟩
  have hpow : q ^ (b - m) ≤ q ^ b := Nat.pow_le_pow_right (by omega) (Nat.sub_le b m)
  simpa only [carryTotal, Finset.sum_empty, Nat.add_zero] using h.trans_le hpow

/-- Every actual increment belongs to the same complete numerical block. -/
theorem increment_lt (c : C) (i : Fin a) : data.increment c i < q ^ b := by
  have h := data.total_lt_padding_cut c {i} ⟨0, by omega⟩
  have hpow : q ^ (b - m) ≤ q ^ b := Nat.pow_le_pow_right (by omega) (Nat.sub_le b m)
  simp only [carryTotal, Finset.sum_singleton, Nat.add_zero] at h
  exact (Nat.le_add_left _ _).trans_lt (h.trans_le hpow)

/-- The actual uniform-block choice determined by the canonical family. -/
def choice (c : C) : CarryInput a (q ^ b) :=
  (⟨data.base c, data.base_lt c⟩, fun i => ⟨data.increment c i, data.increment_lt c i⟩)

@[simp] theorem choice_base (c : C) : (data.choice c).1.val = data.base c := rfl

@[simp] theorem choice_increment (c : C) (i : Fin a) :
    ((data.choice c).2 i).val = data.increment c i := rfl

/-- Paper: b:finite-window. Exact canonical data for all allowed incoming carries supply the
original high-test budget for every offset. -/
theorem full_high_budget (L : ℕ) (hLm : L ≤ m) (hmb : m ≤ b) (delta : ℝ)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ)) (c : C) :
    (((data.choice c).1.val + (∑ i, ((data.choice c).2 i).val) + (a + 1) : ℕ) : ℝ) <
      delta * (q ^ (b - L) : ℕ) := by
  have htotal := data.total_lt_padding_cut c Finset.univ ⟨a + 1, by omega⟩
  simp only [carryTotal, Nat.add_zero] at htotal
  have htotalR : (((data.choice c).1.val + (∑ i, ((data.choice c).2 i).val) +
      (a + 1) : ℕ) : ℝ) < (q ^ (b - m) : ℕ) := by
    simp only [choice_base, choice_increment]
    exact_mod_cast htotal
  have hhigh := common_high_padding_bound (by omega : 0 < q) hLm hmb delta hpadding
  have hcut : (0 : ℝ) ≤ (q ^ (b - m) : ℕ) := Nat.cast_nonneg _
  linarith

/-- Paper: b:finite-window. One original high test protects every
actual cube integer of the canonical family, including each incoming carry. -/
theorem original_high_margin {Sf : Type*} [Fintype Sf] [DecidableEq Sf]
    {Mf : Automaton q Sf} (Ff : ResetFrame Mf)
    (L : ℕ) (hLm : L ≤ m) (hmb : m ≤ b) (delta : ℝ)
    (hpadding : 4 < delta * (q ^ (m - L) : ℕ)) (offset : Fin (q ^ b))
    (hgood : (powerOriginalResetTest q b L (b - L) (by omega) (by omega) 0 delta).Good
      (by omega) Ff.resetDigits offset)
    (c : C) (vertex : CubeVertex a) (carry : Fin (a + 2)) :
    offset.val % q ^ (b - L) +
      carryTotal (data.base c) (data.increment c) 0 carry.val vertex < q ^ (b - L) := by
  have hle := carryTotal_zero_le_full_budget (data.choice c) carry vertex
  have hleR : (carryTotal (data.base c) (data.increment c) 0 carry.val vertex : ℝ) ≤
      (((data.choice c).1.val + (∑ i, ((data.choice c).2 i).val) + (a + 1) : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hsmall := hleR.trans_lt (data.full_high_budget L hLm hmb delta hpadding c)
  simpa only [Nat.add_zero] using powerOriginalResetTest_protects
    (by omega : 0 < q) (by omega : L + (b - L) ≤ b) 0 delta Ff.resetDigits offset hgood
    (carryTotal (data.base c) (data.increment c) 0 carry.val vertex) hsmall

/-- Paper: b:finite-window. Families with the same total length and
the same high padding combine literally, even when their lower and upper
word lengths differ. -/
def sigma {B : Type*} {Index : B → Type*}
    (families : (j : B) → CanonicalBlockFamily F hq (Index j) a b m) :
    CanonicalBlockFamily F hq (Sigma Index) a b m where
  base c := (families c.1).base c.2
  increment c := (families c.1).increment c.2
  loop c := (families c.1).loop c.2
  loop_returns c := (families c.1).loop_returns c.2
  low c := (families c.1).low c.2
  tag c := (families c.1).tag c.2
  length c := (families c.1).length c.2
  value c := (families c.1).value c.2

/-- Paper: b:finite-window. The image and carry collections combine
as their literal disjoint union with the same total block and padding. -/
def sum {D : Type*} (other : CanonicalBlockFamily F hq D a b m) :
    CanonicalBlockFamily F hq (C ⊕ D) a b m where
  base := Sum.elim data.base other.base
  increment := Sum.elim data.increment other.increment
  loop := Sum.elim data.loop other.loop
  loop_returns := by intro c; cases c with
    | inl c => exact data.loop_returns c
    | inr c => exact other.loop_returns c
  low := Sum.elim data.low other.low
  tag := Sum.elim data.tag other.tag
  length := by intro c; cases c with
    | inl c => exact data.length c
    | inr c => exact other.length c
  value := by intro c; cases c with
    | inl c => exact data.value c
    | inr c => exact other.value c

end CanonicalBlockFamily

/-- Paper: b:finite-window. A single canonical control family gives
one full outgoing image/carry array for every heterogeneous offset
machine. Its main numbers have zero original offset; every foreign machine
is constrained only by its original high reset test. The complete numerical
protection inequalities are derived from the same canonical family.
-/
theorem canonical_family_common_outgoing {a s : ℕ} {C : Type*}
    {S' : Fin s → Type*} [∀ j, Fintype (S' j)] [∀ j, DecidableEq (S' j)]
    {M' : (j : Fin s) → Automaton q (S' j)} (F' : (j : Fin s) → ResetFrame (M' j))
    (hq : 2 ≤ q) (b L m : ℕ) (hLm : L ≤ m) (hmb : m ≤ b)
    (j₀ : Fin s) (delta : ℝ) (hpadding : 4 < delta * (q ^ (m - L) : ℕ))
    (data : CanonicalBlockFamily (F' j₀) hq C a b m)
    (incoming : (j : Fin s) → CubeVertex a → ResetFrame.Image (M := M' j))
    (offset : Fin s → Fin (q ^ b)) (carry : CarryState a s)
    (hzero : (offset j₀).val = 0)
    (hgood : ∀ j, j ≠ j₀ →
      (powerOriginalResetTest q b L (b - L) (by omega) (by omega) 0 delta).Good
        (by omega) (F' j).resetDigits (offset j)) :
    ∃ target : (j : Fin s) → ResetFrame.Image (M := M' j), ∀ c,
      framedBlockOutgoing F' (by omega) b incoming offset carry (data.choice c) =
        (fun j _ => target j, fun _ _ => (⟨0, by omega⟩ : Fin (a + 2))) := by
  apply actual_control_choices_common_outgoing F' hq b L m (hLm.trans hmb) j₀ delta
    incoming offset carry data.choice data.loop data.loop_returns
    (fun c vertex => data.low c vertex (carry j₀ vertex))
    (fun c vertex => data.tag c vertex (carry j₀ vertex))
  · intro c vertex
    exact data.length c vertex (carry j₀ vertex)
  · intro c vertex
    simpa only [CanonicalBlockFamily.choice_base, CanonicalBlockFamily.choice_increment, hzero]
      using data.value c vertex (carry j₀ vertex)
  · exact hgood
  · exact data.full_high_budget L hLm hmb delta hpadding

end
end GelfondSarnak.Automata
