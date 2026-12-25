import GelfondSarnak.Automata.UniformPrefix
import GelfondSarnak.ProofInputs
import Mathlib.Algebra.BigOperators.Intervals
import GelfondSarnak.Automata.PolynomialMonotonicity

/-!
# Actual monotone high-cylinder fibres and fixed progression cancellation

A high-cylinder fibre on the unchanged input interval is an actual finite interval. Its endpoints
may depend on the ambient scale. Möbius cancellation in progressions therefore controls every
fixed finite family of these fibres with bounded coefficients, without a fixed-endpoint
assumption.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical Filter
open scoped BigOperators Topology

/-- The actual high-cylinder fibre in the original input interval. -/
def orderedWindowFiber (value : ℕ → ℕ) (cutoff scale high : ℕ) : Finset ℕ :=
  (Finset.Ico cutoff scale).filter (fun n => value n = high)

/-- Paper: thm:automatic-orbit. A monotone high-digit
readout has interval fibres on the original terminal input interval. -/
theorem orderedWindowFiber_ordConnected (value : ℕ → ℕ) (cutoff scale high : ℕ)
    (hmono : MonotoneOn value (Set.Ici cutoff)) :
    Set.OrdConnected (orderedWindowFiber value cutoff scale high : Set ℕ) := by
  refine ⟨?_⟩
  intro first hfirst last hlast middle hmiddle
  obtain ⟨hfirstRange, hfirstValue⟩ := Finset.mem_filter.mp hfirst
  obtain ⟨hlastRange, hlastValue⟩ := Finset.mem_filter.mp hlast
  obtain ⟨hfirstLower, hfirstUpper⟩ := Finset.mem_Ico.mp hfirstRange
  obtain ⟨hlastLower, hlastUpper⟩ := Finset.mem_Ico.mp hlastRange
  have hmiddleLower : cutoff ≤ middle := hfirstLower.trans hmiddle.1
  have hmiddleUpper : middle < scale := hmiddle.2.trans_lt hlastUpper
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ico.mpr ⟨hmiddleLower, hmiddleUpper⟩, ?_⟩
  have hleft := hmono hfirstLower hmiddleLower hmiddle.1
  have hright := hmono hmiddleLower hlastLower hmiddle.2
  rw [hfirstValue] at hleft
  rw [hlastValue] at hright
  exact le_antisymm hright hleft

/-- Paper: thm:automatic-orbit. Every actual nonnegative
finite interval away from zero has original half-open progression endpoints,
including the empty interval and both boundary values. -/
theorem positive_ordConnected_finset_eq_Ioc (indices : Finset ℕ) (scale : ℕ)
    (hconnected : Set.OrdConnected (indices : Set ℕ))
    (hlower : ∀ n ∈ indices, 1 ≤ n) (hupper : ∀ n ∈ indices, n ≤ scale) :
    ∃ lower upper : ℕ, lower ≤ upper ∧ upper ≤ scale ∧ indices = Finset.Ioc lower upper := by
  by_cases hempty : indices = ∅
  · exact ⟨0, 0, le_rfl, Nat.zero_le _, by simp [hempty]⟩
  have hne := Finset.nonempty_iff_ne_empty.mpr hempty
  refine ⟨indices.min' hne - 1, indices.max' hne, ?_,
    hupper _ (indices.max'_mem hne), ?_⟩
  · exact (Nat.sub_le _ _).trans (indices.min'_le_max' hne)
  · ext n
    have hmin : 1 ≤ indices.min' hne := hlower _ (indices.min'_mem hne)
    constructor
    · intro hn
      have hlo := indices.min'_le n hn
      have hhi := indices.le_max' n hn
      exact Finset.mem_Ioc.mpr ⟨by omega, hhi⟩
    · intro hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
      exact hconnected.out (indices.min'_mem hne) (indices.max'_mem hne)
        ⟨by omega, hhi⟩

/-- The literal finite tag consisting of the original input residue and
its original high readout. Reduction of the high coordinate matters only
outside the stated range where the function will not be sampled. -/
def intervalFiberTag (modulus highCount : ℕ) (hhigh : 0 < highCount)
    (value : ℕ → ℕ) (n : ℕ) : ZMod modulus × Fin highCount :=
  ((n : ZMod modulus), ⟨value n % highCount, Nat.mod_lt _ hhigh⟩)

/-- Paper: thm:automatic-orbit. The actual input interval
partitions exactly into its original residue/high-cylinder fibres. The
coefficient of each fibre is retained unchanged and may depend on scale. -/
theorem sum_intervalFiberTag_eq_fibres (modulus highCount : ℕ) [NeZero modulus]
    (hhigh : 0 < highCount) (cutoff scale : ℕ) (value : ℕ → ℕ)
    (hvalue : ∀ n ∈ Finset.Ico cutoff scale, value n < highCount)
    (coefficient : ZMod modulus × Fin highCount → ℂ) (weight : ℕ → ℂ) :
    (∑ n ∈ Finset.Ico cutoff scale,
      coefficient (intervalFiberTag modulus highCount hhigh value n) * weight n) =
      ∑ i : ZMod modulus × Fin highCount, coefficient i *
        ∑ n ∈ (orderedWindowFiber value cutoff scale i.2.val).filter
          (fun n : ℕ => (n : ZMod modulus) = i.1), weight n := by
  let tag := intervalFiberTag modulus highCount hhigh value
  have hpartition := Finset.sum_fiberwise (Finset.Ico cutoff scale) tag
    (fun n => coefficient (tag n) * weight n)
  rw [← hpartition]
  apply Finset.sum_congr rfl
  intro i hi
  have hfiber : (Finset.Ico cutoff scale).filter (fun n => tag n = i) =
      (orderedWindowFiber value cutoff scale i.2.val).filter
        (fun n : ℕ => (n : ZMod modulus) = i.1) := by
    ext n
    simp only [Finset.mem_filter, orderedWindowFiber]
    constructor
    · rintro ⟨hn, heq⟩
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg (fun p : ZMod modulus × Fin highCount => p.2.val) heq
      change value n % highCount = i.2.val at hsnd
      rw [Nat.mod_eq_of_lt (hvalue n hn)] at hsnd
      exact ⟨⟨hn, hsnd⟩, hfst⟩
    · rintro ⟨⟨hn, hv⟩, hr⟩
      refine ⟨hn, Prod.ext hr (Fin.ext ?_)⟩
      change value n % highCount = i.2.val
      rw [Nat.mod_eq_of_lt (hvalue n hn), hv]
  calc
    _ = ∑ n ∈ (Finset.Ico cutoff scale).filter (fun n => tag n = i),
        coefficient i * weight n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [(Finset.mem_filter.mp hn).2]
    _ = _ := by rw [hfiber, Finset.mul_sum]

end
end GelfondSarnak.Automata
