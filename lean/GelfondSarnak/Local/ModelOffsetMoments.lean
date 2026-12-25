module

public import GelfondSarnak.Local.ModelOffsetKernels

@[expose] public section

/-! # The genuine original kernel bounds every nonzero copied offset -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Drawing Probability Filter
open scoped BigOperators

namespace UpperIterationModel
variable {κ : Type*} (model : UpperIterationModel κ)

/-- Paper: original offset marginals in b:local-window. Empty later faces integrate out under their
genuine adaptive kernels. Therefore a bound at every actual last active stage gives the same bound
for every nonzero copy under the complete original frozen drawing law. -/
theorem frozen_nonzero_copy_bound (f : ℤ → ℝ) (C : ℝ)
    (hstep : ∀ n, n < model.stages → ∀ (d : History.{0,0} model.DrawPool n) (u : History.{0,0} model.UniformPool n),
      ∀ copy : UpperCopyIndex model.directions (n + 1), copy.2.Nonempty →
        (model.kernel n d u).real (fun draw => f ((model.copies (n + 1) (d, draw) copy).offset)) ≤ C) :
    ∀ n, n ≤ model.stages → ∀ (u : History.{0,0} model.UniformPool n) (copy : UpperCopyIndex model.directions n),
      copy ≠ zeroUpperCopyIndex model.directions n →
      (frozenDrawingLaw.{0,0,0,0} model.kernel n u).real (fun d => f ((model.copies n d copy).offset)) ≤ C := by
  intro n
  induction n with
  | zero =>
    intro _ _ copy hcopy
    change PUnit at copy
    cases copy
    exact False.elim (hcopy rfl)
  | succ n ih =>
    intro hn u copy hcopy
    rw [frozenDrawingLaw, FiniteLaw.bind_real]
    by_cases hface : copy.2 = ∅
    · have hprevious : copy.1 ≠ zeroUpperCopyIndex model.directions n := by
        intro hh
        apply hcopy
        exact Prod.ext hh hface
      simp only [copies, upperHistoryCopies, expandedUpperCopies, hface, Finset.sum_empty,
        mul_zero, add_zero, FiniteLaw.real_const]
      exact ih (by omega) u.1 copy.1 hprevious
    · apply FiniteLaw.real_le_const _ C
      intro d
      exact hstep n (by omega) d u.1 copy (Finset.nonempty_iff_ne_empty.mpr hface)

end UpperIterationModel

/-- Paper: b:sp-inherit, b:sp-upperdraw, original offset marginals in b:local-window. The genuine
constructed model kernel equidistributes every original retained offset at each nonempty current
face. The original root tests and the selected prefix slope laws discharge every Fourier hypothesis.
-/
theorem eventually_originalUpperModel_active_offset_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (datum : LocalDatum shape), LocalRootTests grid datum →
      ∀ (x : ℕ → ℤ) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
      (n : ℕ), n < leafCount fixed →
      let model := originalUpperModel fixed hs grid weights datum x hQ
      ∀ (d : History.{0,0} model.DrawPool n) (u : History.{0,0} model.UniformPool n)
        (copy : UpperCopyIndex model.directions (n + 1)), copy.2.Nonempty →
      ∀ label : LocalLabel shape, label ∈ fixed.retained → ∀ start referenceValue : ℝ, ∀ arc : ArcSet,
      (model.kernel n d u).real (fun draw => if
        ((((datum.polynomial label).eval (start + ((model.copies (n + 1) (d, draw) copy).offset : ℝ)) - referenceValue) /
          grid.targetModulus : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0) ≤
        arc.length + 3 * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-(4 : ℝ)) := by
  filter_upwards [eventually_actual_retained_pair_mass fixed hs] with N hpair
  intro grid weights datum hroot x hQ n hn
  dsimp only
  let model := originalUpperModel fixed hs grid weights datum x hQ
  intro d u copy hcopy label hlabel start referenceValue arc
  let e : Fin (leafCount fixed) := ⟨n, hn⟩
  choose m hm hdom using fun j => originalUpperModel_family_fourier fixed hs grid weights datum x hQ n d u j
  have hcreation : ((parameterTree fixed).pending.get e).creation = (originalLeafNodeIndex fixed e).val + 1 := by
    have hc := treeNode_creation fixed (originalLeafNodeIndex fixed e)
    rw [treeNode_originalLeafNodeIndex] at hc
    exact hc
  have hstep : (model.step n : ℝ) =
      (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
        ((parameterTree fixed).pending.get e).creation : ℝ) := by
    rw [hcreation, originalUpperModel_step fixed hs grid weights datum x hQ e]
    simp only [Int.cast_natCast]
  have hp := hpair grid datum hroot x e (Fin (originalUpperDirections fixed n)) copy.2 hcopy m hm
    (model.family n d u) hdom label hlabel
    (start + ((model.copies n d copy.1).offset : ℝ)) referenceValue arc
  refine (model.copy_stage_real n hn d u copy (fun offset => if
    ((((datum.polynomial label).eval (start + (offset : ℝ)) - referenceValue) /
      grid.targetModulus : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0)).trans_le ?_
  simp only [Int.cast_add, Int.cast_mul, cubePairShiftInt_cast, hstep, add_assoc] at hp ⊢
  convert hp using 1
  apply congrArg (fun f => (FiniteLaw.independent (fun j => (model.family n d u j).prod (model.family n d u j))).real f)
  funext pairs
  exact ite_cond_congr rfl

/-- Paper: original offset marginals in b:local-window. Every nonzero actual original copy
has the unconditional original arc bound under the complete genuine frozen drawing law,
uniformly in all fixed original and uniform inputs. -/
theorem eventually_originalUpperModel_nonzero_offset_bound {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (datum : LocalDatum shape), LocalRootTests grid datum →
      ∀ (x : ℕ → ℤ) (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
      (label : LocalLabel shape), label ∈ fixed.retained → ∀ start referenceValue : ℝ, ∀ arc : ArcSet,
      let model := originalUpperModel fixed hs grid weights datum x hQ
      ∀ n, n ≤ leafCount fixed → ∀ (u : History.{0,0} model.UniformPool n) (copy : UpperCopyIndex model.directions n),
        copy ≠ zeroUpperCopyIndex model.directions n →
        (frozenDrawingLaw.{0,0,0,0} model.kernel n u).real (fun d => if
          ((((datum.polynomial label).eval (start + ((model.copies n d copy).offset : ℝ)) - referenceValue) /
            grid.targetModulus : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0) ≤
          arc.length + 3 * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-(4 : ℝ)) := by
  filter_upwards [eventually_originalUpperModel_active_offset_bound fixed hs] with N hactive
  intro grid weights datum hroot x hQ label hlabel start referenceValue arc
  dsimp only
  let model := originalUpperModel fixed hs grid weights datum x hQ
  apply model.frozen_nonzero_copy_bound
    (fun offset => if ((((datum.polynomial label).eval (start + (offset : ℝ)) - referenceValue) /
      grid.targetModulus : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0)
    (arc.length + 3 * (localRadix fixed (localEpsilon fixed) N : ℝ) ^ (-(4 : ℝ)))
  intro n hn d u copy hcopy
  exact hactive grid weights datum hroot x hQ n hn d u copy hcopy label hlabel start referenceValue arc

end GelfondSarnak.Local
