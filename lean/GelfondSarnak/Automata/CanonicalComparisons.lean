import GelfondSarnak.Automata.ChoiceComparisons
import GelfondSarnak.Automata.FixedLSDWords
import GelfondSarnak.Automata.ProtectedOutgoing

/-!
# Actual numerical cube choices and their protected comparisons

Every digit word is decoded canonically from its actual integer input.
The original high test prevents reduction at the block boundary. The
original middle test then cancels the foreign flat comparison. Thus the
word lengths and exact numerical values are derived, not supplied.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open scoped BigOperators

/-- The selected lower cube sum, with its zero-increment flat choice. -/
def cubeLowerSum {J : Type*} (increments : J → ℕ) (flat : Bool) (I : Finset J) : ℕ :=
  if flat then 0 else ∑ i ∈ I, increments i

/-- Paper: b:aut-vertex-tuples. The actual selected coordinate
increments give precisely the intersection-cardinality term. -/
theorem cubeLowerSum_selected {J : Type*} [DecidableEq J]
    (T I : Finset J) (P : ℕ) :
    cubeLowerSum (fun i => if i ∈ T then P else 0) false I = (T ∩ I).card * P := by
  simp only [cubeLowerSum, Bool.false_eq_true, ↓reduceIte]
  rw [← Finset.sum_filter]
  have heq : I.filter (fun i => i ∈ T) = T ∩ I := by
    ext i
    simp [and_comm]
  rw [heq]
  simp

/-- The actual input base plus the selected increments and upper control. -/
def controlledCubeValue {J : Type*} (A Z control : ℕ)
    (increments : J → ℕ) (flat : Bool) (I : Finset J) : ℕ :=
  A + cubeLowerSum increments flat I + Z * control

/-- The actual word at a fixed offset and vertex, with its incoming carry. -/
def controlledCubeWord {q : ℕ} (hq : 0 < q) {J : Type*}
    (b offset A Z control : ℕ) (increments : J → ℕ)
    (carry : Finset J → ℕ) (flat : Bool) (I : Finset J) : List (Fin q) :=
  fixedLSDWord hq b (offset + (controlledCubeValue A Z control increments flat I + carry I))

/-- Paper: b:finite-window. The actual empty vertex equals its flat
choice, including the original offset and its fixed incoming carry. -/
theorem controlledCubeWord_empty_flat {q : ℕ} (hq : 0 < q) {J : Type*}
    (b offset A Z control : ℕ) (increments : J → ℕ) (carry : Finset J → ℕ) :
    controlledCubeWord hq b offset A Z control increments carry false ∅ =
      controlledCubeWord hq b offset A Z control increments carry true ∅ := by
  simp [controlledCubeWord, controlledCubeValue, cubeLowerSum]

/-- Paper: b:finite-window. The original high margin gives the exact
unreduced numerical value of each actual cube input word. -/
theorem controlledCubeWord_value {q : ℕ} (hq : 0 < q) {J : Type*}
    (b H offset A Z control : ℕ) (increments : J → ℕ)
    (carry : Finset J → ℕ) (flat : Bool) (I : Finset J)
    (hH : H ≤ b) (hoffset : offset < q ^ b)
    (hhigh : offset % q ^ H + (controlledCubeValue A Z control increments flat I + carry I) < q ^ H) :
    lsdWordValue (controlledCubeWord hq b offset A Z control increments carry flat I) =
      offset + (controlledCubeValue A Z control increments flat I + carry I) := by
  apply fixedLSDWord_value_of_lt
  apply protected_add_lt_block (q ^ H) (q ^ b) offset
    (controlledCubeValue A Z control increments flat I + carry I) (pow_pos hq H) _ hoffset hhigh
  exact ⟨q ^ (b - H), by rw [← pow_add, Nat.add_sub_of_le hH]⟩

/-- Paper: b:finite-window. The same actual value has the exact
original-offset plus protected perturbation plus upper-control form. -/
theorem controlledCubeWord_buffer_value {q : ℕ} (hq : 0 < q) {J : Type*}
    (b H offset A B L r control : ℕ) (increments : J → ℕ)
    (carry : Finset J → ℕ) (flat : Bool) (I : Finset J)
    (hH : H ≤ b) (hoffset : offset < q ^ b) (hBA : B ≤ A)
    (hhigh : offset % q ^ H +
      (controlledCubeValue A (q ^ (L + r)) control increments flat I + carry I) < q ^ H) :
    lsdWordValue (controlledCubeWord hq b offset A (q ^ (L + r)) control increments carry flat I) =
      (offset + B) + (A - B + cubeLowerSum increments flat I + carry I) +
        q ^ L * q ^ r * control := by
  rw [controlledCubeWord_value hq b H offset A (q ^ (L + r)) control
    increments carry flat I hH hoffset hhigh]
  unfold controlledCubeValue
  rw [pow_add]
  omega

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: b:finite-window. Actual canonical cube choices cancel at
an arbitrary foreign automaton under the original high and middle tests.
The theorem derives every word length, exact value, and buffer image;
only the actual arithmetic tests on the original offset are hypotheses. -/
theorem controlledCubeWord_flat_one {J : Type*} (hq : 2 ≤ q)
    (incoming : Finset J → Image (M := M))
    (b H offset A B L r : ℕ) (control : Bool → ℕ)
    (increments : J → ℕ) (carry : Finset J → ℕ)
    (hH : H ≤ b) (hsize : L + r ≤ b) (hoffset : offset < q ^ b) (hBA : B ≤ A)
    (hhigh : ∀ f c I, offset % q ^ H +
      (controlledCubeValue A (q ^ (L + r)) (control c) increments f I + carry I) < q ^ H)
    (hmiddle : ∀ f I, (offset + B) % q ^ L +
      (A - B + cubeLowerSum increments f I + carry I) < q ^ L)
    (hgood : ¬ AvoidsReset F.resetDigits (finFunctionFinEquiv.symm
      (integerSegment (q ^ L) (q ^ r) (Nat.pow_pos (by omega)) (offset + B)))) :
    (F.wordChoice incoming (controlledCubeWord (by omega) b offset A (q ^ (L + r))
        (control true) increments carry false) *
      (F.wordChoice incoming (controlledCubeWord (by omega) b offset A (q ^ (L + r))
        (control false) increments carry false))⁻¹) *
      (F.wordChoice incoming (controlledCubeWord (by omega) b offset A (q ^ (L + r))
        (control true) increments carry true) *
      (F.wordChoice incoming (controlledCubeWord (by omega) b offset A (q ^ (L + r))
        (control false) increments carry true))⁻¹)⁻¹ = 1 := by
  let words : (Bool × Bool) → Finset J → List (Fin q) := fun fc =>
    controlledCubeWord (by omega) b offset A (q ^ (L + r)) (control fc.2) increments carry fc.1
  apply F.protected_choices_flat_one hq (∅ : Finset J) incoming words
    (fun f c => (f, c)) L r b (offset + B)
    (fun f I => A - B + cubeLowerSum increments f I + carry I) control hsize
  · intro f c I
    exact fixedLSDWord_length (by omega) b _
  · intro f c I
    exact controlledCubeWord_buffer_value (by omega) b H offset A B L r (control c)
      increments carry f I hH hoffset hBA (hhigh f c I)
  · exact hmiddle
  · exact hgood

/-- Paper: b:finite-window. Canonical words from a whole family have
one common outgoing image and zero outgoing carry under the original
high reset and margin test. -/
theorem fixedLSDWords_common_outgoing {C : Type*} (hq : 2 ≤ q)
    (L r value : ℕ) (extra : C → ℕ) (hbase : value < q ^ (L + r))
    (hmargin : ∀ c, value % q ^ L + extra c < q ^ L)
    (hgood : ¬ AvoidsReset F.resetDigits (finFunctionFinEquiv.symm
      (integerSegment (q ^ L) (q ^ r) (Nat.pow_pos (by omega)) value))) :
    ∃ V : Image (M := M), ∀ c (U : Image (M := M)),
      F.act U (fixedLSDWord (by omega) (L + r) (value + extra c)) = V ∧
        (value + extra c) / q ^ (L + r) = 0 := by
  apply F.protected_choices_common_outgoing hq
    (fun c => fixedLSDWord (by omega) (L + r) (value + extra c)) L r value extra
  · intro c
    exact fixedLSDWord_length _ _ _
  · intro c
    exact (fixedLSDWord_protected_value (by omega) L r value (extra c) hbase (hmargin c)).1
  · exact hbase
  · exact hmargin
  · exact hgood

end ResetFrame
end
end GelfondSarnak.Automata
