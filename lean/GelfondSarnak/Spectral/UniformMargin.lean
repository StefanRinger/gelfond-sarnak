import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace GelfondSarnak.Spectral

/-- Paper: e:uniform-fibres, the compactness step. The continuity actually
needed by the argument is stated explicitly: every truncated integral is
continuous. Coefficientwise continuity with unbounded frequency support
would not suffice. -/
theorem compact_uniform_margin {Y : Type*} [TopologicalSpace Y]
    (S : Set Y) (hS : IsCompact S) (F : ℕ → Y → ℝ) (τ : ℝ)
    (hContinuous : ∀ n, Continuous (F n))
    (hAntitone : ∀ y, Antitone (fun n => F n y))
    (hPointwise : ∀ y ∈ S, ∃ n, F n y < τ) :
    ∃ (J : ℕ) (γ : ℝ), 1 ≤ J ∧ 0 < γ ∧ ∀ y ∈ S, F J y ≤ τ - 3 * γ := by
  let U : ℕ → Set Y := fun n => {y | F n y < τ}
  have hOpen : ∀ n, IsOpen (U n) := fun n => isOpen_lt (hContinuous n) continuous_const
  have hCover : S ⊆ ⋃ n, U n := by
    intro y hy
    obtain ⟨n, hn⟩ := hPointwise y hy
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hDirected : Directed (· ⊆ ·) U := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · intro y hy
      exact lt_of_le_of_lt (hAntitone y (le_max_left i j)) hy
    · intro y hy
      exact lt_of_le_of_lt (hAntitone y (le_max_right i j)) hy
  obtain ⟨j, hj⟩ := hS.elim_directed_cover U hOpen hCover hDirected
  obtain ⟨a, ha, hLower⟩ := hS.exists_forall_le'
    ((continuous_const.sub (hContinuous j)).continuousOn)
    (a := (0 : ℝ)) (by intro y hy; exact sub_pos.mpr (hj hy))
  refine ⟨max j 1, a / 3, le_max_right j 1, div_pos ha (by norm_num), ?_⟩
  intro y hy
  have hl := hLower y hy
  have hm := hAntitone y (le_max_left j 1)
  change a ≤ τ - F j y at hl
  change F (max j 1) y ≤ F j y at hm
  linarith

end GelfondSarnak.Spectral
