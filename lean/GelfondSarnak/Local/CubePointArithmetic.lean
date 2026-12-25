module

public import GelfondSarnak.Local.CubeInputShifts

@[expose] public section

/-! # Exact dependence of a full original cube point on one untouched draw -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets
open scoped BigOperators

/-- Paper: original offset marginals in b:local-window. The selected first draw has coefficient
exactly one in the integer cube displacement. -/
theorem cubePairShiftInt_update {κ : Type*} [Fintype κ] [DecidableEq κ] {B : ℕ}
    (mask : Finset κ) (j : κ) (hj : j ∈ mask) (draws : κ → Fin B × Fin B) (p y : Fin B) :
    cubePairShiftInt mask (Function.update draws j (p, y)) =
      cubePairShiftInt (mask.erase j) draws - (y.val : ℤ) + (p.val : ℤ) := by
  have h := cubePairShift_update mask j hj draws p y
  rw [← cubePairShiftInt_cast, ← cubePairShiftInt_cast] at h
  exact_mod_cast h

/-- Paper: b:sp-lowform. Replacing one leaf displacement changes the full actual point by exactly
its selected step times the displacement difference. -/
theorem shiftedTreePoint_update_shift {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x shift : ℕ → ℤ)
    (j : Fin (parameterTree fixed).created.length) (z : ℤ) :
    shiftedTreePoint fixed hs grid datum x (Function.update shift (j.val + 1) z) =
      shiftedTreePoint fixed hs grid datum x shift +
        (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (j.val + 1) : ℤ) *
          (z - shift (j.val + 1)) := by
  unfold shiftedTreePoint
  rw [add_assoc]
  apply congrArg (fun t : ℤ => actualTreeTranslation fixed hs grid datum x + t)
  calc
    _ = ∑ i : Fin (parameterTree fixed).created.length,
        ((actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1) : ℤ) *
          shift (i.val + 1) +
        if i = j then
          (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (j.val + 1) : ℤ) *
            (z - shift (j.val + 1)) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i
        rw [Function.update_self, if_pos rfl]
        ring
      · rw [if_neg hi, Function.update_of_ne (by intro h; exact hi (Fin.ext (by omega))), add_zero]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- Paper: original offset marginals in b:local-window. Replacing the pair family at one leaf
replaces exactly that leaf's displacement in the full coordinate reader. -/
theorem leafCubeShift_update_node {shape : LocalShape} (fixed : LocalFixed shape)
    (directions length : Fin (parameterTree fixed).created.length → ℕ)
    (masks : (i : Fin (parameterTree fixed).created.length) → Finset (Fin (directions i)))
    (draws : (i : Fin (parameterTree fixed).created.length) →
      Fin (directions i) → Fin (length i) × Fin (length i))
    (j : Fin (parameterTree fixed).created.length)
    (hj : (parameterTree fixed).processed.length < j.val + 1)
    (newDraws : Fin (directions j) → Fin (length j) × Fin (length j)) :
    leafCubeShift fixed directions length masks (Function.update draws j newDraws) =
      Function.update (leafCubeShift fixed directions length masks draws) (j.val + 1)
        (cubePairShiftInt (masks j) newDraws) := by
  funext n
  by_cases hn : n = j.val + 1
  · subst n
    rw [leafCubeShift_leaf fixed directions length masks _ j hj, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hn]
    unfold leafCubeShift
    split_ifs with h
    · have hne : (⟨n - 1, by omega⟩ : Fin (parameterTree fixed).created.length) ≠ j := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_mk] at hval
        omega
      rw [Function.update_of_ne hne]
    · rfl

/-- Paper: original offset marginals in b:local-window. After fixing all siblings, the partner, all
original uniforms and the prefix, the full actual cube argument is affine in the untouched first
draw with its exact selected leaf step. -/
theorem shiftedTreePoint_one_draw {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (datum : LocalDatum shape) (x : ℕ → ℤ)
    (directions length : Fin (parameterTree fixed).created.length → ℕ)
    (masks : (i : Fin (parameterTree fixed).created.length) → Finset (Fin (directions i)))
    (draws : (i : Fin (parameterTree fixed).created.length) →
      Fin (directions i) → Fin (length i) × Fin (length i))
    (j : Fin (parameterTree fixed).created.length)
    (hj : (parameterTree fixed).processed.length < j.val + 1)
    (bit : Fin (directions j)) (hbit : bit ∈ masks j) (p y : Fin (length j)) :
    shiftedTreePoint fixed hs grid datum x
      (leafCubeShift fixed directions length masks (Function.update draws j (Function.update (draws j) bit (p, y)))) =
      (shiftedTreePoint fixed hs grid datum x (leafCubeShift fixed directions length masks draws) +
        (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (j.val + 1) : ℤ) *
          (cubePairShiftInt ((masks j).erase bit) (draws j) - (y.val : ℤ) - cubePairShiftInt (masks j) (draws j))) +
      (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (j.val + 1) : ℤ) * (p.val : ℤ) := by
  rw [leafCubeShift_update_node fixed directions length masks draws j hj,
    shiftedTreePoint_update_shift, leafCubeShift_leaf fixed directions length masks draws j hj,
    cubePairShiftInt_update (masks j) bit hbit (draws j) p y]
  ring

end GelfondSarnak.Local
