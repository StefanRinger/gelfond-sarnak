import GelfondSarnak.Pisot.Digits
import GelfondSarnak.Pisot.Frames

/-!
# Terminal tables and the orbit table (Appendix E, before Lemma `d:low-boundary`)

"Fix a low cut `L`, two bounded terminal tables, and finitely many fixed nonnegative increments,
including zero, whose lower words may select these tables. Run the fixed machines above `L` from
the full type and the prescribed initial states, with a common padded terminal height. Let
`F_L, G_L` be the resulting outputs and `V_L` the reference orbit output."

The high-first machine `M` reads the genuine greedy digits; its low-first machine
`lowFirst M` (states: composed transition maps `S → S`) reads the upper word of the input `u`
from the cut `L` upwards to the padded terminal height `termHeight`, starting at the identity
(`upperMap`, image `upperImage` of all states). A terminal table (`TermTable`) is selected by the
lower words of the increments `u + I j` and evaluated at the terminal low-first state:

* `finalTable` is `F_L` (resp. `G_L`);
* `orbitTable` is `V_L`: the orbit expectation of Lemma `c:frame-projection` at the terminal
  image (`PisotFrame.orbitAvg`).

For a cylinder on `H` letters (`cylTable`): "record below a cut `L` the words of `mv + mj`,
`0 ≤ j < H`. From the common upper state run these lower words separately, then apply the
cylinder." On the common-upper-word event this is the actual cylinder readout
(`cyl_eq_finalTable`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

/-- The digit alphabet `{0, …, ⌊β⌋}`. -/
abbrev Dig (β : ℝ) := Fin (⌊β⌋₊ + 1)

/-- Digits as letters. -/
def toLetters (β : ℝ) (l : List ℕ) : List (Dig β) := l.map (digitLetter ⌊β⌋₊)

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S]

variable (β S) in
/-- The common padded terminal height for the input `u` at the cut `L`: at least `L`, the leading
place, `g₀` padding zeros and `|S → S|` further zeros (so that the zero map has reached its
cycles on the low-first states). -/
def termHeight (u L : ℕ) : ℕ := max L (topPlace β u) + g0 β + Fintype.card (S → S)

variable (β S) in
/-- The upper word of `u` at the cut `L`: digits at the places `termHeight, …, L`, high first. -/
def upperWord (u L : ℕ) : List (Dig β) := toLetters β (digitsFromTo β u (termHeight β S u L) L)

variable (β) in
/-- The lower word of `x` at the cut `L`: digits at the places `L − 1, …, 0`, high first. -/
def lowerWord (x L : ℕ) : List (Dig β) := toLetters β (lowerDigits β x L)

/-- The terminal low-first state: the composed transition map of the upper word, read low first
from the identity. -/
def upperMap (M : Automaton (⌊β⌋₊ + 1) S) (u L : ℕ) : S → S :=
  (lowFirst M).run (upperWord β S u L).reverse id

/-- The terminal image: all low-first states after the upper word. -/
def upperImage (M : Automaton (⌊β⌋₊ + 1) S) (u L : ℕ) : Finset (S → S) :=
  (lowFirst M).image Finset.univ (upperWord β S u L).reverse

theorem upperMap_apply (M : Automaton (⌊β⌋₊ + 1) S) (u L : ℕ) (s : S) :
    upperMap M u L s = M.run (upperWord β S u L) s := by
  rw [upperMap, lowFirst_run, List.reverse_reverse]; rfl

variable (β S) in
/-- A terminal table on `H` increments: the lower words select a table on the low-first
states. -/
abbrev TermTable (H : ℕ) := (Fin H → List (Dig β)) → (S → S) → ℂ

/-- Paper, Appendix E (before Lemma `d:low-boundary`): the output `F_L` of a terminal table. -/
def finalTable {H : ℕ} (M : Automaton (⌊β⌋₊ + 1) S) (tab : TermTable β S H) (I : Fin H → ℕ)
    (L u : ℕ) : ℂ :=
  tab (fun j => lowerWord β (u + I j) L) (upperMap M u L)

/-- Paper, Appendix E (before Lemma `d:low-boundary`): the reference orbit output `V_L`, the
orbit expectation (Lemma `c:frame-projection`) of the terminal table at the terminal image. -/
def orbitTable {H : ℕ} {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β)
    (tab : TermTable β S H) (I : Fin H → ℕ) (L u : ℕ) : ℂ :=
  Fr.orbitAvg (upperImage M u L) (tab (fun j => lowerWord β (u + I j) L)) (upperMap M u L)

/-- The terminal table of a cylinder on `H` letters with readout `Φ` and letter output `o`. -/
def cylTable {H : ℕ} (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (Φ : (Fin H → ℂ) → ℂ) :
    TermTable β S H :=
  fun lw T => Φ (fun j => o (M.run (lw j) (T M.initial)))

theorem norm_orbitTable_le {H : ℕ} {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β)
    (tab : TermTable β S H) {B : ℝ} (hB : ∀ lw T, ‖tab lw T‖ ≤ B) (I : Fin H → ℕ) (L u : ℕ) :
    ‖orbitTable Fr tab I L u‖ ≤ B :=
  Fr.norm_orbitAvg_le _ _ (fun x => hB _ x) _

theorem norm_finalTable_le {H : ℕ} (M : Automaton (⌊β⌋₊ + 1) S)
    (tab : TermTable β S H) {B : ℝ} (hB : ∀ lw T, ‖tab lw T‖ ≤ B) (I : Fin H → ℕ) (L u : ℕ) :
    ‖finalTable M tab I L u‖ ≤ B :=
  hB _ _

theorem le_termHeight (u L : ℕ) : L ≤ termHeight β S u L := by
  unfold termHeight; have := le_max_left L (topPlace β u); omega

theorem topPlace_le_termHeight (u L : ℕ) : topPlace β u ≤ termHeight β S u L := by
  unfold termHeight; have := le_max_right L (topPlace β u); omega

/-- The event that every increment `u + I j` has the same digits as `u` at all places `≥ L`. -/
def UpperAgree (β : ℝ) {H : ℕ} (I : Fin H → ℕ) (L u : ℕ) : Prop :=
  ∀ j : Fin H, ∀ i, L ≤ i → digitAt β ((u + I j : ℕ) : ℝ) i = digitAt β (u : ℝ) i

/-- On the common-upper-word event the cylinder table is the actual cylinder readout of a word
read by `M` from the greedy digits of `mv` (high first, ignoring high zeros). -/
theorem cyl_eq_finalTable (hβ : 1 < β) {H : ℕ} (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (Φ : (Fin H → ℂ) → ℂ) {m : ℕ} (word : ℕ → ℂ)
    (hw : ∀ v K : ℕ, ((m * v : ℕ) : ℝ) < β ^ (K + 1) →
      word v = o (M.run (toLetters β (greedyDigitsAt β (m * v : ℕ) K)) M.initial))
    (v L : ℕ) (hag : UpperAgree β (fun j : Fin H => m * (j : ℕ)) L (m * v)) :
    Φ (fun j => word (v + j)) = finalTable M (cylTable M o Φ) (fun j => m * (j : ℕ)) L (m * v) := by
  unfold finalTable cylTable
  congr 1
  funext j
  set K := termHeight β S (m * v) L with hK
  have hcast : (m * (v + j) : ℕ) = m * v + m * (j : ℕ) := by ring
  have hlt : ((m * (v + j) : ℕ) : ℝ) < β ^ (K + 1) := by
    rw [hcast]
    exact lt_pow_of_digits_agree hβ (Nat.cast_nonneg _) (L := L) (K := K)
      (le_termHeight (m * v) L) (topPlace_le_termHeight (m * v) L) (fun i hi => hag j i hi)
  rw [hw (v + j) K hlt, hcast, greedyDigitsAt_split (L := L) hβ (Nat.cast_nonneg _)
    (by have := le_termHeight (β := β) (S := S) (m * v) L; omega) (by rw [← hcast]; exact hlt)]
  have hup : digitsFromTo β ((m * v + m * (j : ℕ) : ℕ) : ℝ) K L =
      digitsFromTo β ((m * v : ℕ) : ℝ) K L := by
    unfold digitsFromTo
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    exact hag j (K - i) (by omega)
  rw [hup, toLetters, List.map_append, Automaton.run_append, upperMap_apply]
  rfl

end

end GelfondSarnak.Pisot
