module

public import GelfondSarnak.Local.UpperHistory
public import GelfondSarnak.Probability.CoordinateFubini
public import GelfondSarnak.Probability.DrawProducts

@[expose] public section

/-! # Original independent difference pairs in a common finite stage pool -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The common pool keeps every stage's own drawing length and direction count. -/
abbrev UpperDrawPool (stages : ℕ) (directions length : ℕ → ℕ) :=
  (e : Fin stages) → Fin (directions e.val) → Fin (length e.val) × Fin (length e.val)

/-- Deterministic unused coordinates are zero in the original zero-based drawing intervals. -/
def upperDrawPoolBase (stages : ℕ) (directions length : ℕ → ℕ)
    (hpos : ∀ e, e < stages → 0 < length e) : UpperDrawPool stages directions length :=
  fun e _ => (⟨0,hpos e.val e.isLt⟩, ⟨0,hpos e.val e.isLt⟩)

/-- Read precisely the current original difference pairs; unused stages contribute zero. -/
def upperDrawPoolVector (stages : ℕ) (directions length : ℕ → ℕ)
    (n : ℕ) (draw : UpperDrawPool stages directions length) : Fin (directions n) → ℤ :=
  if hn : n < stages then fun i => drawDifference (draw ⟨n,hn⟩ i) else fun _ => 0

/-- The original one-stage independent pair law embedded without reweighting into the common pool.
-/
def upperStagePoolLaw (stages : ℕ) (directions length : ℕ → ℕ)
    (hpos : ∀ e, e < stages → 0 < length e) (n : ℕ) (hn : n < stages)
    (law : Fin (directions n) → FiniteLaw (Fin (length n))) :
    FiniteLaw (UpperDrawPool stages directions length) :=
  FiniteLaw.coordinatePool (upperDrawPoolBase stages directions length hpos) ⟨n,hn⟩
    (FiniteLaw.independent (fun i => (law i).prod (law i)))

/-- Paper: b:sp-iteration. The common pool preserves every complete original independent stage draw
exactly. -/
theorem upperStagePoolLaw_real (stages : ℕ) (directions length : ℕ → ℕ)
    (hpos : ∀ e, e < stages → 0 < length e) (n : ℕ) (hn : n < stages)
    (law : Fin (directions n) → FiniteLaw (Fin (length n)))
    (f : UpperDrawPool stages directions length → ℝ) :
    (upperStagePoolLaw stages directions length hpos n hn law).real f =
      (FiniteLaw.independent (fun i => (law i).prod (law i))).real (fun pairs =>
        f (Function.update (upperDrawPoolBase stages directions length hpos) ⟨n,hn⟩ pairs)) :=
  FiniteLaw.coordinatePool_real _ _ _ _

/-- Paper: b:sp-iteration. The current reader sees exactly the original integer pair differences. -/
theorem upperDrawPoolVector_current (stages : ℕ) (directions length : ℕ → ℕ)
    (hpos : ∀ e, e < stages → 0 < length e) (n : ℕ) (hn : n < stages)
    (pairs : Fin (directions n) → Fin (length n) × Fin (length n)) :
    upperDrawPoolVector stages directions length n
      (Function.update (upperDrawPoolBase stages directions length hpos) ⟨n,hn⟩ pairs) =
        fun i => drawDifference (pairs i) := by
  simp only [upperDrawPoolVector, dif_pos hn, Function.update_self]

/-- Paper: original offset marginals in b:local-window. The selected original independent family
remains intact after embedding in the common pool. -/
theorem upperStagePoolLaw_reader_real (stages : ℕ) (directions length : ℕ → ℕ)
    (hpos : ∀ e, e < stages → 0 < length e) (n : ℕ) (hn : n < stages)
    (law : Fin (directions n) → FiniteLaw (Fin (length n)))
    (f : (Fin (directions n) → Fin (length n) × Fin (length n)) → ℝ) :
    (upperStagePoolLaw stages directions length hpos n hn law).real (fun draw => f (draw ⟨n,hn⟩)) =
      (FiniteLaw.independent (fun i => (law i).prod (law i))).real f :=
  FiniteLaw.coordinatePool_reader_real _ _ _ _

/-- Paper: original offset marginals in b:local-window. Fixing every sibling and partner still
leaves the untouched selected first draw, in its exact original law. -/
theorem upperStagePoolLaw_single_draw_bound (stages : ℕ) (directions length : ℕ → ℕ)
    (hpos : ∀ e, e < stages → 0 < length e) (n : ℕ) (hn : n < stages)
    (law : Fin (directions n) → FiniteLaw (Fin (length n)))
    (i : Fin (directions n)) (f : UpperDrawPool stages directions length → ℝ) (C : ℝ)
    (hf : ∀ pairs partner, (law i).real (fun x =>
      f (Function.update (upperDrawPoolBase stages directions length hpos) ⟨n,hn⟩
        (Function.update pairs i (x, partner)))) ≤ C) :
    (upperStagePoolLaw stages directions length hpos n hn law).real f ≤ C := by
  rw [upperStagePoolLaw_real]
  exact FiniteLaw.independent_pair_first_bound law i _ C hf

end GelfondSarnak.Local
