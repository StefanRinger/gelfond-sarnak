module

public import GelfondSarnak.Local.OriginalUpperTerminalInputs
public import GelfondSarnak.Probability.CoordinateFubini

@[expose] public section

/-! # The terminal zero pattern retains its complete original uniform marginal -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators
namespace GelfondSarnak.Local
open Parameters Targets Probability

/-- Paper: original offset marginals in b:local-window. An already sampled coordinate is independent
of every initial pool value after all preceding updates, even if later coordinates repeat. -/
theorem upperFrozenSample_past_congr {κ : Type} [DecidableEq κ]
    (coordinate : ℕ → κ) (length : κ → ℕ) (n : ℕ)
    (h : History.{0,0} (UpperUniformPool length) n) (x y : UpperUniformPool length)
    (i : ℕ) (hi : i < n) :
    upperFrozenSample coordinate length n h x (coordinate i) =
      upperFrozenSample coordinate length n h y (coordinate i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hj : coordinate i = coordinate n
    · have hu (j : κ) (hh : j = coordinate n) :
          Function.update (upperFrozenSample coordinate length n h.1 x) (coordinate n) (h.2 (coordinate n)) j =
            Function.update (upperFrozenSample coordinate length n h.1 y) (coordinate n) (h.2 (coordinate n)) j := by
        subst j
        simp only [Function.update_self]
      exact hu (coordinate i) hj
    · have hlt : i < n := by
        by_contra hh
        have he : i = n := by omega
        exact hj (congrArg coordinate he)
      simp only [upperFrozenSample, Function.update_of_ne hj]
      exact ih h.1 hlt

/-- Paper: original offset marginals in b:local-window. Replacing coordinates by independent draws
from their original uniform intervals preserves the complete original pool law exactly. -/
theorem upperFrozenSample_uniform_invariant {κ : Type} [Fintype κ] [DecidableEq κ]
    (coordinate : ℕ → κ) (length : κ → ℕ) (hpos : ∀ j, 0 < length j)
    (n : ℕ) (f : UpperUniformPool length → ℝ) :
    (uniformHistoryLaw (fun _ => upperUniformLaw length hpos) n).real
      (fun h : History.{0,0} (UpperUniformPool length) n =>
        (upperUniformLaw length hpos).real (fun x => f (upperFrozenSample coordinate length n h x))) =
      (upperUniformLaw length hpos).real f := by
  let p := upperUniformLaw length hpos
  induction n generalizing f with
  | zero =>
    simp only [uniformHistoryLaw, historyLaw, upperFrozenSample, FiniteLaw.real_const]
  | succ n ih =>
    change ((uniformHistoryLaw (fun _ => p) n).bind (fun _ => p)).real _ = p.real f
    rw [FiniteLaw.bind_real]
    simp only [upperFrozenSample]
    rw [FiniteLaw.real_commute]
    trans p.real (fun y => p.real (fun x => f (Function.update x (coordinate n) (y (coordinate n)))))
    · apply congrArg (FiniteLaw.real _)
      funext y
      exact ih (fun x => f (Function.update x (coordinate n) (y (coordinate n))))
    · rw [FiniteLaw.real_commute]
      change (upperUniformLaw length hpos).real (fun x =>
        (upperUniformLaw length hpos).real (fun y => f (Function.update x (coordinate n) (y (coordinate n))))) = _
      let laws (j : κ) : FiniteLaw (Fin (length j)) :=
        letI : Nonempty (Fin (length j)) := ⟨⟨0,hpos j⟩⟩
        FiniteLaw.uniform (Fin (length j))
      trans (FiniteLaw.independentPi laws).real (fun x =>
        (laws (coordinate n)).real (fun y => f (Function.update x (coordinate n) y)))
      · apply congrArg (FiniteLaw.real _)
        funext x
        exact upperUniformLaw_coordinate_real length hpos (coordinate n)
          (fun y => f (Function.update x (coordinate n) y))
      · exact (FiniteLaw.independentPi_resample_real laws (coordinate n) f).symm

/-- Paper: b:sp-iteration. Original leaf replacement depends only on the original leaf coordinates
of the pool. -/
theorem originalReplaceLeaves_congr {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N) (x y : UpperUniformPool (originalUpperPoolLength fixed N))
    (h : ∀ e : Fin (leafCount fixed), x e.succ = y e.succ) :
    originalReplaceLeaves fixed N v x = originalReplaceLeaves fixed N v y := by
  funext k
  by_cases hk : k.val ≤ (parameterTree fixed).processed.length
  · rw [originalReplaceLeaves_internal fixed N v x k hk, originalReplaceLeaves_internal fixed N v y k hk]
  · have hlt : (parameterTree fixed).processed.length < k.val := by omega
    rw [← originalLeafInputIndex_recover fixed k hlt]
    apply Fin.ext
    rw [originalReplaceLeaves_leaf, originalReplaceLeaves_leaf, h]

/-- Paper: original offset marginals in b:local-window. At the final original stage, the replaced
tree sample is independent of every initial auxiliary pool coordinate. -/
theorem originalUpperTerminalSample_replace_eq {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N)
    (u : History.{0,0} (UpperUniformPool (originalUpperPoolLength fixed N)) (leafCount fixed))
    (z : UpperUniformPool (originalUpperPoolLength fixed N)) :
    originalReplaceLeaves fixed N v (originalUpperTerminalSample fixed N u) =
      originalReplaceLeaves fixed N v
        (upperFrozenSample (originalUpperCurrent fixed) (originalUpperPoolLength fixed N) (leafCount fixed) u z) := by
  apply originalReplaceLeaves_congr
  intro e
  have h := upperFrozenSample_past_congr (originalUpperCurrent fixed) (originalUpperPoolLength fixed N)
    (leafCount fixed) u (fun j => ⟨0,originalUpperPoolLength_pos fixed N j⟩) z e.val e.isLt
  apply Fin.ext
  have hh := congrArg Fin.val h
  rw [originalUpperCurrent_eq fixed e.val e.isLt] at hh
  exact hh

end GelfondSarnak.Local
