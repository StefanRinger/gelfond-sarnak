module

public import GelfondSarnak.Parameters.ActualGridBands

@[expose] public section

/-! # Exact final local quantifiers with the original epsilon retained -/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- The literal original local bound at one real scale, including every
frequency, finite original data space and allowed data-measurable amplitude. -/
def LocalEstimateAt {shape : LocalShape} (fixed : LocalFixed shape) (epsilon c C N : ℝ) : Prop :=
  ∀ (grid : LocalGrid fixed epsilon N) (weights : LocalWeights shape),
    (∀ (a : Fin shape.baseCount) (j : Fin (shape.positionCount a)), weights a j 0 = 0) →
    ∀ (count : ℕ) (data : LocalData shape count), LocalHypotheses grid data →
      ∀ amplitude : Fin count → ℂ, (∀ index, ‖amplitude index‖ ≤ 1) →
      localContractionQuantity fixed epsilon N weights data amplitude ≤
        C * Real.rpow (localRadix fixed epsilon N : ℝ)
          (-c * carryDefect (shape.base fixed.reference.2.1)
            (weights fixed.reference.2.1 fixed.reference.2.2))

/-- The complete local conclusion with epsilon fixed explicitly.
Its quantifiers and hypotheses are otherwise exactly those of b:local-window. -/
def LocalConclusionAtEpsilon {shape : LocalShape} (fixed : LocalFixed shape) (epsilon : ℝ) : Prop :=
  ∃ (c C : ℝ) (N₀ : ℕ),
    0 < epsilon ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
    ∀ N : ℝ, (N₀ : ℝ) ≤ N →
      (∀ a : Fin shape.baseCount, 4 ≤ localBaseRadix fixed epsilon N a) ∧
        LocalEstimateAt fixed epsilon c C N

/-- The concrete local statement retains exactly the epsilon constructed
by the original parameter tree, permitting all subsequent transfer caps. -/
abbrev LocalConclusionAtOriginalEpsilon {shape : LocalShape} (fixed : LocalFixed shape) : Prop :=
  LocalConclusionAtEpsilon fixed (localEpsilon fixed)

/-- Paper: b:local-window. A real eventual bound gives the exact
original natural threshold without changing any target quantifier. -/
theorem localConclusionAtEpsilon_of_eventual {shape : LocalShape} (fixed : LocalFixed shape)
    {epsilon c C : ℝ} (hepsilon : 0 < epsilon) (hc : 0 < c) (hC : 0 < C)
    (hradix : ∀ᶠ N : ℝ in atTop, ∀ a, 4 ≤ localBaseRadix fixed epsilon N a)
    (hbound : ∀ᶠ N : ℝ in atTop, LocalEstimateAt fixed epsilon c C N) :
    LocalConclusionAtEpsilon fixed epsilon := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hradix.and hbound)
  let N₀ : ℕ := max 2 ⌈R⌉₊
  refine ⟨c, C, N₀, hepsilon, hc, hC, Nat.le_max_left _ _, ?_⟩
  intro N hN
  apply hR N
  have hceil : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have hmax : (⌈R⌉₊ : ℝ) ≤ N₀ := by exact_mod_cast Nat.le_max_right 2 ⌈R⌉₊
  exact hceil.trans (hmax.trans hN)

/-- Paper: b:local-window. Forgetting the displayed epsilon recovers the full local
conclusion `LocalConclusion`. -/
theorem LocalConclusionAtEpsilon.toLocalConclusion {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon : ℝ} (h : LocalConclusionAtEpsilon fixed epsilon) : LocalConclusion shape fixed := by
  obtain ⟨c, C, N₀, hepsilon, hc, hC, hN₀, h⟩ := h
  exact ⟨epsilon, c, C, N₀, hepsilon, hc, hC, hN₀, h⟩

/-- Paper: b:local-window. A uniform eventual estimate at the actual
parameter-tree epsilon has the full local conclusion; the base-radix lower bounds and the
positivity of epsilon are part of the proof. -/
theorem localConclusionAtOriginalEpsilon_of_eventual {shape : LocalShape} (fixed : LocalFixed shape)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hbound : ∀ᶠ N : ℝ in atTop, LocalEstimateAt fixed (localEpsilon fixed) c C N) :
    LocalConclusionAtOriginalEpsilon fixed := by
  apply localConclusionAtEpsilon_of_eventual fixed (localEpsilon_pos fixed) hc hC _ hbound
  filter_upwards [eventual_local_radix_bounds fixed] with N hN
  intro a
  exact (hN.2 a).2.2

/-- Paper: b:local-window. The explicit local epsilon remains available
when using the original threshold and every original finite data space. -/
theorem LocalConclusionAtEpsilon.eventual {shape : LocalShape} {fixed : LocalFixed shape}
    {epsilon : ℝ} (h : LocalConclusionAtEpsilon fixed epsilon) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℝ in atTop, LocalEstimateAt fixed epsilon c C N := by
  obtain ⟨c, C, N₀, _, hc, hC, _, hN⟩ := h
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [eventually_ge_atTop (N₀ : ℝ)] with N h
  exact (hN N h).2

end GelfondSarnak.Local
