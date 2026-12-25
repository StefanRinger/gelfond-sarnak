import GelfondSarnak.Automata.Frames
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Actual real cylinders of least-significant-first words

The numerical interval is computed from the actual base value of the
word. Prefixing low digits refines the interval. This elementary geometry
connects dense minimal-image colours to the finite automaton itself.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Set

/-- The actual base value of a least-significant-first input word. -/
def lsdWordValue {q : ℕ} (w : List (Fin q)) : ℕ := Nat.ofDigits q (w.map Fin.val)

/-- The open real cylinder determined by all high digits of a word. -/
def lsdWordCylinder {q : ℕ} (w : List (Fin q)) : Set ℝ :=
  Ioo ((lsdWordValue w : ℝ) / (q : ℝ) ^ w.length)
    (((lsdWordValue w : ℝ) + 1) / (q : ℝ) ^ w.length)

theorem lsdWordValue_append {q : ℕ} (u v : List (Fin q)) :
    lsdWordValue (u ++ v) = lsdWordValue u + q ^ u.length * lsdWordValue v := by
  simp [lsdWordValue, Nat.ofDigits_append]

theorem lsdWordValue_lt {q : ℕ} (hq : 2 ≤ q) (w : List (Fin q)) :
    lsdWordValue w < q ^ w.length := by
  have h := Nat.ofDigits_lt_base_pow_length (show 1 < q by omega)
    (l := w.map Fin.val) (by
      intro d hd
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
      exact e.isLt)
  simpa only [lsdWordValue, List.length_map] using h

/-- Every fixed numerical cell is represented by an actual word of the
prescribed length, including leading zero digits. -/
theorem exists_lsdWord_length_value {q : ℕ} (hq : 2 ≤ q) (k n : ℕ) (hn : n < q ^ k) :
    ∃ w : List (Fin q), w.length = k ∧ lsdWordValue w = n := by
  let ds := Nat.digitsAppend q k n
  let w : List (Fin q) := ds.attach.map fun d =>
    ⟨d.val, Nat.lt_of_mem_digitsAppend (show 1 < q by omega) k d.val d.property⟩
  have hmap : w.map Fin.val = ds := by
    simp [w, List.map_map]
  refine ⟨w, ?_, ?_⟩
  · simpa only [w, List.length_map, List.length_attach] using
      Nat.length_digitsAppend (show 1 < q by omega) k hn
  · rw [lsdWordValue, hmap]
    exact (Nat.setInvOn_digitsAppend_ofDigits (show 1 < q by omega) k).2 hn

@[simp] theorem lsdWordCylinder_isOpen {q : ℕ} (w : List (Fin q)) :
    IsOpen (lsdWordCylinder w) := isOpen_Ioo

/-- Each actual cylinder has positive length. -/
theorem lsdWordCylinder_nonempty {q : ℕ} (hq : 2 ≤ q) (w : List (Fin q)) :
    (lsdWordCylinder w).Nonempty := by
  apply nonempty_Ioo.mpr
  exact (div_lt_div_iff_of_pos_right (pow_pos (by exact_mod_cast (show 0 < q by omega)) _)).mpr
    (by linarith)

/-- All cylinder interiors lie strictly between zero and one. -/
theorem lsdWordCylinder_subset_unit {q : ℕ} (hq : 2 ≤ q) (w : List (Fin q)) :
    lsdWordCylinder w ⊆ Ioo (0 : ℝ) 1 := by
  have hp : 0 < (q : ℝ) ^ w.length := pow_pos (by exact_mod_cast (show 0 < q by omega)) _
  have hv : (lsdWordValue w : ℝ) + 1 ≤ (q : ℝ) ^ w.length := by
    exact_mod_cast Nat.succ_le_of_lt (lsdWordValue_lt hq w)
  intro x hx
  constructor
  · exact lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hp.le) hx.1
  · exact lt_of_lt_of_le hx.2 ((div_le_one hp).mpr hv)

/-- Paper: b:finite-window. Prefixing arbitrary low digits refines the
actual real cylinder of the high word. The word order is exactly the
least-significant-first order used by the automaton. -/
theorem lsdWordCylinder_append_subset {q : ℕ} (hq : 2 ≤ q) (u v : List (Fin q)) :
    lsdWordCylinder (u ++ v) ⊆ lsdWordCylinder v := by
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hU : 0 < (q : ℝ) ^ u.length := pow_pos hqpos _
  have hV : 0 < (q : ℝ) ^ v.length := pow_pos hqpos _
  have hvalue : (lsdWordValue u : ℝ) + 1 ≤ (q : ℝ) ^ u.length := by
    exact_mod_cast Nat.succ_le_of_lt (lsdWordValue_lt hq u)
  have hnonneg : 0 ≤ (lsdWordValue u : ℝ) := Nat.cast_nonneg _
  intro x hx
  simp only [lsdWordCylinder, mem_Ioo, lsdWordValue_append, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, List.length_append, pow_add] at hx
  have hxlo := (div_lt_iff₀ (mul_pos hU hV)).mp hx.1
  have hxhi := (lt_div_iff₀ (mul_pos hU hV)).mp hx.2
  constructor
  · apply (div_lt_iff₀ hV).mpr
    nlinarith
  · apply (lt_div_iff₀ hV).mpr
    nlinarith

/-- Paper: b:finite-window. Every nonempty open subinterval of the
unit interval contains the entire cylinder of an actual finite word. -/
theorem exists_lsdWordCylinder_subset {q : ℕ} (hq : 2 ≤ q)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ w : List (Fin q), lsdWordCylinder w ⊆ Ioo a b := by
  have hqone : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / (b - a)) hqone
  let Q : ℝ := (q : ℝ) ^ k
  have hQ : 0 < Q := pow_pos (lt_trans zero_lt_one hqone) _
  have hgap : 2 < (b - a) * Q := by
    have h := (div_lt_iff₀ (sub_pos.mpr hab)).mp hk
    dsimp [Q]
    nlinarith
  let n : ℕ := ⌊a * Q⌋₊ + 1
  have hfloor : (⌊a * Q⌋₊ : ℝ) ≤ a * Q := Nat.floor_le (mul_nonneg ha hQ.le)
  have hfloor' : a * Q < (⌊a * Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnreal : (n : ℝ) = (⌊a * Q⌋₊ : ℝ) + 1 := by simp [n]
  have hnlo : a < (n : ℝ) / Q := (lt_div_iff₀ hQ).mpr (by linarith)
  have hnhi : ((n : ℝ) + 1) / Q < b := (div_lt_iff₀ hQ).mpr (by nlinarith)
  have hnQ : (n : ℝ) < Q := by
    have hh := (div_lt_iff₀ hQ).mp hnhi
    nlinarith
  have hn : n < q ^ k := by
    change (n : ℝ) < (q : ℝ) ^ k at hnQ
    exact_mod_cast hnQ
  obtain ⟨w, hwlen, hwval⟩ := exists_lsdWord_length_value hq k n hn
  refine ⟨w, ?_⟩
  intro x hx
  simp only [lsdWordCylinder, mem_Ioo, hwlen, hwval] at hx
  exact ⟨lt_trans hnlo hx.1, lt_trans hx.2 hnhi⟩

end
end GelfondSarnak.Automata
