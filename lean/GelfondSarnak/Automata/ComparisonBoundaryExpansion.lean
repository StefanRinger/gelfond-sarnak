import GelfondSarnak.Automata.ComparisonProducts
import GelfondSarnak.Automata.CenteredInsertion
import Mathlib.Data.List.OfFn

/-!
# Exact expansion over the original window boundaries

Each boundary index is one actual tracked image/state pair. The weight
has exactly one ordinary entry for every original window. In particular,
image and state guards are not expanded as separate window factors.
The original, structured and balanced output rows may all be substituted
into the same identity without changing these transitions.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

namespace Automaton

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (M : Automaton q S)

/-- The actual final tracked boundary state, with the incoming state
used when there are no windows. -/
def ordinaryBoundaryExit (incoming : ImageState (S := S)) {r : ℕ}
    (states : Fin r → ImageState (S := S)) : ImageState (S := S) :=
  (Fin.cons incoming states : Fin (r + 1) → ImageState (S := S)) (Fin.last r)

/-- One combined image/state entry for each original window label. -/
def ordinaryBoundaryWeight (incoming : ImageState (S := S)) {r : ℕ}
    (words : Fin r → List (Fin q)) (states : Fin r → ImageState (S := S)) : ℂ :=
  ∏ h, M.ordinaryWindowEntry
    ((Fin.cons incoming states : Fin (r + 1) → ImageState (S := S)) h.castSucc)
    (states h) (words h)

/-- Paper: b:aut-comparison. Splitting the first actual boundary
retains the same final boundary state. -/
theorem ordinaryBoundaryExit_cons (incoming first : ImageState (S := S)) {r : ℕ}
    (states : Fin r → ImageState (S := S)) :
    ordinaryBoundaryExit incoming (Fin.cons first states) =
      ordinaryBoundaryExit first states := by
  simp only [ordinaryBoundaryExit, ← Fin.succ_last, Fin.cons_succ]

/-- Paper: b:aut-comparison. Separating one original window
extracts exactly its single ordinary combined image/state entry. -/
theorem ordinaryBoundaryWeight_cons (incoming first : ImageState (S := S)) {r : ℕ}
    (words : Fin (r + 1) → List (Fin q)) (states : Fin r → ImageState (S := S)) :
    M.ordinaryBoundaryWeight incoming words (Fin.cons first states) =
      M.ordinaryWindowEntry incoming first (words 0) *
        M.ordinaryBoundaryWeight first (Fin.tail words) states := by
  simp [ordinaryBoundaryWeight, Fin.prod_univ_succ, Fin.castSucc_succ, Fin.tail]

/-- Paper: b:aut-comparison. Expanding all actual tracked
boundary indices gives the original full-word output exactly, with one
entry for each original window and its unchanged terminal output row. -/
theorem sum_ordinaryBoundaryWeight_mul (incoming : ImageState (S := S)) {r : ℕ}
    (words : Fin r → List (Fin q)) (row : ImageState (S := S) → ℂ) :
    (∑ states : Fin r → ImageState (S := S),
      M.ordinaryBoundaryWeight incoming words states *
        row (ordinaryBoundaryExit incoming states)) =
      row (M.tracked.run (List.ofFn words).flatten incoming) := by
  induction r generalizing incoming with
  | zero => simp [ordinaryBoundaryWeight, ordinaryBoundaryExit]
  | succ r ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => ImageState (S := S))).sum_comp
      (fun states => M.ordinaryBoundaryWeight incoming words states *
        row (ordinaryBoundaryExit incoming states)), Fintype.sum_prod_type]
    change (∑ first : ImageState (S := S), ∑ states : Fin r → ImageState (S := S),
      M.ordinaryBoundaryWeight incoming words (Fin.cons first states) *
        row (ordinaryBoundaryExit incoming (Fin.cons first states))) = _
    simp only [M.ordinaryBoundaryWeight_cons,
      ordinaryBoundaryExit_cons, mul_assoc]
    simp_rw [← Finset.mul_sum, ih]
    rw [M.sum_ordinaryWindowEntry_mul]
    simp only [List.ofFn_succ, List.flatten_cons, M.tracked.run_append]
    rfl

/-- Paper: b:aut-comparison. Every ordinary boundary weight
retains the unit bound independently of all original words. -/
theorem norm_ordinaryBoundaryWeight_le_one (incoming : ImageState (S := S)) {r : ℕ}
    (words : Fin r → List (Fin q)) (states : Fin r → ImageState (S := S)) :
    ‖M.ordinaryBoundaryWeight incoming words states‖ ≤ 1 := by
  rw [ordinaryBoundaryWeight, norm_prod]
  exact Finset.prod_le_one₀ (fun h _ => norm_nonneg _)
    (fun h _ => M.norm_ordinaryWindowEntry_le_one _ _ _)

/-- Paper: b:aut-comparison. The number of complete boundary
assignments is the stated fixed power of the actual tracked-state count. -/
theorem card_ordinaryBoundaryAssignments (r : ℕ) :
    Fintype.card (Fin r → ImageState (S := S)) =
      Fintype.card (ImageState (S := S)) ^ r := by
  simp

/-- Paper: b:aut-comparison. Bounded original terminal rows give
a fixed absolute coefficient budget before any windows are removed. -/
theorem sum_norm_ordinaryBoundaryCoefficients_le (incoming : ImageState (S := S)) {r : ℕ}
    (row : ImageState (S := S) → ℂ) (hrow : ∀ state, ‖row state‖ ≤ 1) :
    (∑ states : Fin r → ImageState (S := S),
      ‖row (ordinaryBoundaryExit incoming states)‖) ≤
      (Fintype.card (ImageState (S := S)) : ℝ) ^ r := by
  calc
    _ ≤ ∑ _states : Fin r → ImageState (S := S), (1 : ℝ) :=
      Finset.sum_le_sum fun states _ => hrow _
    _ = _ := by simp

end Automaton
end
end GelfondSarnak.Automata
