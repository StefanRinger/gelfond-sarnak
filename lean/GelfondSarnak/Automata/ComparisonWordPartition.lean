import GelfondSarnak.Automata.ReachableBoundaryExpansion
import GelfondSarnak.Automata.FramedWordComposition
import GelfondSarnak.Foundation.Characters

/-!
# The literal word partition behind the comparison substitution

The original fixed LSD word is split into its actual successive radix
blocks. The same blocks are exactly those read by the original real
window readout at heights one through the window count. Thus the boundary
expansion uses the original word and cell positions, including high zeros.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The original fixed-length words at the successive radix windows. -/
def comparisonWindowWords {q : ℕ} (hq : 2 ≤ q) (b r n : ℕ) : Fin r → List (Fin q) :=
  fun h => fixedLSDWord (by omega) b (n / (q ^ b) ^ h.val)

/-- Paper: b:aut-comparison. The original long fixed LSD word
is exactly the concatenation of its original consecutive radix windows. -/
theorem fixedLSDWord_eq_comparisonWindowWords {q : ℕ} (hq : 2 ≤ q) (b r n : ℕ) :
    fixedLSDWord (q := q) (by omega) (b * r) n =
      (List.ofFn (comparisonWindowWords hq b r n)).flatten := by
  induction r generalizing n with
  | zero => simp [comparisonWindowWords, fixedLSDWord]
  | succ r ih =>
    have hlength : b * (r + 1) = b + b * r := by ring
    rw [hlength, fixedLSDWord_split hq, ih]
    simp only [comparisonWindowWords, List.ofFn_succ, List.flatten_cons,
      Fin.val_zero, pow_zero, Nat.div_one]
    congr 2
    apply congrArg List.ofFn
    funext h
    dsimp only [comparisonWindowWords]
    simp only [Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ]
    rw [Nat.mul_comm (q ^ b)]

/-- Paper: b:aut-comparison, def:window-product. On a natural
integer the original integer block is its literal quotient/remainder block. -/
theorem comparison_integerBlock_natCast (Q h n : ℕ) :
    integerBlock Q h (n : ℤ) = n / Q ^ h % Q := by
  simp only [integerBlock, ← Int.natCast_pow, ← Int.natCast_ediv,
    ← Int.natCast_emod, Int.toNat_natCast]

/-- Paper: b:aut-comparison, def:window-product. The original
real cell readout is exactly the corresponding natural block of its true floor. -/
theorem comparison_windowReadout_floor {Q : ℕ} (hQ : 0 < Q) (h : ℕ)
    (y : ℝ) (hy : 0 ≤ ⌊y⌋) :
    windowReadout Q (y / (Q : ℝ) ^ (h + 1)) = ⌊y⌋.toNat / Q ^ h % Q := by
  have hfloor : (⌊y⌋.toNat : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hy
  rw [windowReadout_div_pow hQ, ← hfloor, comparison_integerBlock_natCast]
  simp only [Int.toNat_natCast]

/-- Paper: b:aut-comparison. Decoding the original real cell
readout gives exactly the corresponding original word block. -/
theorem comparisonWindowWords_eq_readouts {q : ℕ} (hq : 2 ≤ q) (b r : ℕ)
    (y : ℝ) (hy : 0 ≤ ⌊y⌋) :
    comparisonWindowWords hq b r ⌊y⌋.toNat =
      fun h : Fin r => fixedLSDWord (q := q) (by omega) b
        (windowReadout (q ^ b) (y / (q ^ b : ℕ) ^ (h.val + 1))) := by
  funext h
  rw [comparison_windowReadout_floor (pow_pos (by omega : 0 < q) b) h.val y hy]
  unfold comparisonWindowWords
  apply fixedLSDWord_congr
  rw [Nat.mod_mod]

/-- Paper: b:aut-comparison. The actual full fixed word equals
the flattened words from the original real windows, with their true floor
and unchanged heights. -/
theorem fixedLSDWord_eq_realWindowWords {q : ℕ} (hq : 2 ≤ q) (b r : ℕ)
    (y : ℝ) (hy : 0 ≤ ⌊y⌋) :
    fixedLSDWord (q := q) (by omega) (b * r) ⌊y⌋.toNat =
      (List.ofFn (fun h : Fin r => fixedLSDWord (q := q) (by omega) b
        (windowReadout (q ^ b) (y / (q ^ b : ℕ) ^ (h.val + 1))))).flatten := by
  rw [fixedLSDWord_eq_comparisonWindowWords hq, comparisonWindowWords_eq_readouts hq b r y hy]

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- Paper: b:aut-comparison, window:substitution. The original
real-window cell values admit the exact full-word boundary expansion over
actual full-image histories. This is a pointwise identity, not a transfer
or local-estimate hypothesis. -/
theorem sum_reachableBoundaryWeight_realWindows (hq : 2 ≤ q)
    (incoming : ImageState (S := S)) (hincoming : M.HasImageHistory incoming)
    (b r : ℕ) (y : ℝ) (hy : 0 ≤ ⌊y⌋) (row : ImageState (S := S) → ℂ) :
    (∑ states : M.ReachableBoundaryAssignments r,
      M.ordinaryBoundaryWeight incoming
        (fun h : Fin r => fixedLSDWord (q := q) (by omega) b
          (windowReadout (q ^ b) (y / (q ^ b : ℕ) ^ (h.val + 1)))) states.val *
        row (ordinaryBoundaryExit incoming states.val)) =
      row (M.tracked.run (fixedLSDWord (q := q) (by omega) (b * r) ⌊y⌋.toNat) incoming) := by
  rw [M.sum_reachableBoundaryWeight_mul incoming hincoming]
  rw [fixedLSDWord_eq_realWindowWords hq b r y hy]

end Automaton
end
end GelfondSarnak.Automata
