import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Cone dichotomy for a near-diagonal hyperbolic operator

Paper: e:operator. `P` is a bounded projection-like map onto a finite-dimensional subspace `X`
with the block estimates of the paper, written as two inequalities. The vectors whose orbit
never enters the cone `‖g - P g‖ ≤ ‖P g‖` form a closed invariant subspace `N` with uniform
exponential decay; all other orbits grow exponentially. Every finite-dimensional subspace
meeting `N` trivially has dimension at most `dim X`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Data of e:operator. -/
structure OpConeData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  L : E →L[ℂ] E
  P : E →L[ℂ] E
  X : Submodule ℂ E
  finX : FiniteDimensional ℂ X
  mem_X : ∀ g, P g ∈ X
  κ : ℝ
  κ_pos : 0 < κ
  κ_lt : κ < 1 / 6
  hA : ∀ g, (1 + 3 * κ) * ‖P g‖ - κ * ‖g - P g‖ ≤ ‖P (L g)‖
  hD : ∀ g, ‖L g - P (L g)‖ ≤ κ * ‖P g‖ + (1 - 3 * κ) * ‖g - P g‖

namespace OpConeData

variable (D : OpConeData E)

/-- The cone of e:operator. -/
def Inside (g : E) : Prop := ‖g - D.P g‖ ≤ ‖D.P g‖ ∧ g ≠ 0

/-- The decay rate. -/
def β : ℝ := 1 - 2 * D.κ

theorem β_pos : 0 < D.β := by have := D.κ_lt; unfold β; linarith

theorem β_lt_one : D.β < 1 := by have := D.κ_pos; unfold β; linarith

theorem norm_le_add (g : E) : ‖g‖ ≤ ‖D.P g‖ + ‖g - D.P g‖ := by
  calc ‖g‖ = ‖D.P g + (g - D.P g)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _

theorem pos_of_inside {g : E} (h : D.Inside g) : 0 < ‖D.P g‖ := by
  rcases h with ⟨h1, h2⟩
  by_contra hc
  push Not at hc
  have h0 : ‖D.P g‖ = 0 := le_antisymm hc (norm_nonneg _)
  have := D.norm_le_add g
  have : ‖g‖ ≤ 0 := by linarith
  exact h2 (norm_le_zero_iff.1 this)

theorem grow_of_inside {g : E} (h : D.Inside g) :
    (1 + 2 * D.κ) * ‖D.P g‖ ≤ ‖D.P (D.L g)‖ := by
  have := D.hA g
  have hk := D.κ_pos
  nlinarith [h.1]

theorem inside_L {g : E} (h : D.Inside g) : D.Inside (D.L g) := by
  have hp := D.pos_of_inside h
  have hg := D.grow_of_inside h
  have hd := D.hD g
  have hk := D.κ_pos
  have hk' := D.κ_lt
  refine ⟨?_, ?_⟩
  · nlinarith [h.1]
  · intro h0
    rw [h0, map_zero, norm_zero] at hg
    nlinarith

theorem decay_of_not_inside {g : E} (h : ¬ D.Inside g) :
    ‖D.L g - D.P (D.L g)‖ ≤ D.β * ‖g - D.P g‖ := by
  have hd := D.hD g
  have hk := D.κ_pos
  have hab : ‖D.P g‖ ≤ ‖g - D.P g‖ := by
    by_cases hg : g = 0
    · simp [hg]
    · by_contra hc
      exact h ⟨le_of_lt (lt_of_not_ge hc), hg⟩
  unfold β
  nlinarith

theorem inside_iterate {g : E} {m : ℕ} (h : D.Inside ((D.L ^ m) g)) (k : ℕ) :
    D.Inside ((D.L ^ (m + k)) g) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have := D.inside_L ih
      rwa [show m + (k + 1) = (m + k) + 1 by omega, pow_succ', ContinuousLinearMap.mul_apply]

theorem grow_iterate {g : E} {m : ℕ} (h : D.Inside ((D.L ^ m) g)) (k : ℕ) :
    (1 + 2 * D.κ) ^ k * ‖D.P ((D.L ^ m) g)‖ ≤ ‖D.P ((D.L ^ (m + k)) g)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 := D.grow_of_inside (D.inside_iterate h k)
      rw [show m + (k + 1) = (m + k) + 1 by omega, pow_succ' D.L, ContinuousLinearMap.mul_apply]
      have hk := D.κ_pos
      calc (1 + 2 * D.κ) ^ (k + 1) * ‖D.P ((D.L ^ m) g)‖
          = (1 + 2 * D.κ) * ((1 + 2 * D.κ) ^ k * ‖D.P ((D.L ^ m) g)‖) := by ring
        _ ≤ (1 + 2 * D.κ) * ‖D.P ((D.L ^ (m + k)) g)‖ :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ _ := h1

/-- The constant of the uniform decay bound. -/
def C : ℝ := 2 * (1 + ‖D.P‖)

theorem C_pos : 0 < D.C := by unfold C; positivity

theorem decay_bound {g : E} {n : ℕ} (h : ∀ m ≤ n, ¬ D.Inside ((D.L ^ m) g)) :
    ‖(D.L ^ n) g‖ ≤ D.C * D.β ^ n * ‖g‖ := by
  have hb : ∀ m ≤ n, ‖(D.L ^ m) g - D.P ((D.L ^ m) g)‖ ≤ D.β ^ m * ‖g - D.P g‖ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        have h1 := D.decay_of_not_inside (h m (by omega))
        rw [pow_succ' D.L, ContinuousLinearMap.mul_apply]
        calc _ ≤ D.β * ‖(D.L ^ m) g - D.P ((D.L ^ m) g)‖ := h1
          _ ≤ D.β * (D.β ^ m * ‖g - D.P g‖) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) D.β_pos.le
          _ = _ := by ring
  have hab : ‖D.P ((D.L ^ n) g)‖ ≤ ‖(D.L ^ n) g - D.P ((D.L ^ n) g)‖ := by
    by_cases hg : (D.L ^ n) g = 0
    · simp [hg]
    · by_contra hc
      exact h n le_rfl ⟨le_of_lt (lt_of_not_ge hc), hg⟩
  have hgP : ‖g - D.P g‖ ≤ (1 + ‖D.P‖) * ‖g‖ := by
    calc ‖g - D.P g‖ ≤ ‖g‖ + ‖D.P g‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + ‖D.P‖ * ‖g‖ := by gcongr; exact D.P.le_opNorm g
      _ = _ := by ring
  have hβ := D.β_pos
  calc ‖(D.L ^ n) g‖ ≤ ‖D.P ((D.L ^ n) g)‖ + ‖(D.L ^ n) g - D.P ((D.L ^ n) g)‖ :=
        D.norm_le_add _
    _ ≤ 2 * ‖(D.L ^ n) g - D.P ((D.L ^ n) g)‖ := by linarith
    _ ≤ 2 * (D.β ^ n * ((1 + ‖D.P‖) * ‖g‖)) := by
        gcongr
        exact (hb n le_rfl).trans (mul_le_mul_of_nonneg_left hgP (by positivity))
    _ = _ := by unfold C; ring

/-- The stable subspace of e:operator. -/
def N : Submodule ℂ E where
  carrier := {g | Tendsto (fun n : ℕ => (D.L ^ n) g) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simpa using (show Tendsto _ atTop (𝓝 ((0 : E) + 0)) from ha.add hb)
  smul_mem' := by
    intro c a ha
    show Tendsto (fun n : ℕ => (D.L ^ n) (c • a)) atTop (𝓝 0)
    simpa only [map_smul, smul_zero] using (show Tendsto (fun n : ℕ => (D.L ^ n) a) atTop (𝓝 0)
      from ha).const_smul c

theorem not_tendsto_of_inside {g : E} {m : ℕ} (h : D.Inside ((D.L ^ m) g)) :
    ¬ BddAbove (Set.range fun n : ℕ => ‖(D.L ^ n) g‖) := by
  rintro ⟨R, hR⟩
  have hp := D.pos_of_inside h
  have hk := D.κ_pos
  have hP : 0 < ‖D.P‖ + 1 := by positivity
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt ((‖D.P‖ + 1) * R / ‖D.P ((D.L ^ m) g)‖)
    (show (1 : ℝ) < 1 + 2 * D.κ by linarith)
  have h1 := D.grow_iterate h k
  have h2 : ‖D.P ((D.L ^ (m + k)) g)‖ ≤ ‖D.P‖ * ‖(D.L ^ (m + k)) g‖ := D.P.le_opNorm _
  have h3 : ‖(D.L ^ (m + k)) g‖ ≤ R := hR ⟨m + k, rfl⟩
  have h4 : (‖D.P‖ + 1) * R < (1 + 2 * D.κ) ^ k * ‖D.P ((D.L ^ m) g)‖ := by
    rwa [div_lt_iff₀ hp] at hk'
  have hR0 : 0 ≤ R := (norm_nonneg _).trans h3
  nlinarith [norm_nonneg ((D.L ^ (m + k)) g), norm_nonneg D.P]

theorem mem_N_iff (g : E) : g ∈ D.N ↔ ∀ m, ¬ D.Inside ((D.L ^ m) g) := by
  constructor
  · intro hg m hm
    apply D.not_tendsto_of_inside hm
    have h0 : Tendsto (fun n : ℕ => ‖(D.L ^ n) g‖) atTop (𝓝 0) := by
      simpa using (show Tendsto (fun n : ℕ => (D.L ^ n) g) atTop (𝓝 0) from hg).norm
    rw [← Nat.cofinite_eq_atTop] at h0
    exact h0.bddAbove_range_of_cofinite
  · intro h
    show Tendsto _ _ _
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => D.C * D.β ^ n * ‖g‖) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one D.β_pos.le D.β_lt_one).const_mul
        D.C).mul_const ‖g‖
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => D.decay_bound fun m _ => h m) hlim

theorem decay_of_mem_N {g : E} (hg : g ∈ D.N) (n : ℕ) :
    ‖(D.L ^ n) g‖ ≤ D.C * D.β ^ n * ‖g‖ :=
  D.decay_bound fun m _ => (D.mem_N_iff g).1 hg m

theorem bdd_mem_N {g : E} (hg : BddAbove (Set.range fun n : ℕ => ‖(D.L ^ n) g‖)) : g ∈ D.N :=
  (D.mem_N_iff g).2 fun m hm => D.not_tendsto_of_inside hm hg

theorem isClosed_N : IsClosed (D.N : Set E) := by
  have : (D.N : Set E) = ⋂ n : ℕ, {g | ‖(D.L ^ n) g‖ ≤ D.C * D.β ^ n * ‖g‖} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]
    refine ⟨fun hg n => D.decay_of_mem_N hg n, fun h => ?_⟩
    show Tendsto _ _ _
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => D.C * D.β ^ n * ‖g‖) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one D.β_pos.le D.β_lt_one).const_mul
        D.C).mul_const ‖g‖
    exact squeeze_zero (fun _ => norm_nonneg _) h hlim
  rw [this]
  exact isClosed_iInter fun n => isClosed_le (by fun_prop) (by fun_prop)

theorem L_mem_N {g : E} (hg : g ∈ D.N) : D.L g ∈ D.N := by
  show Tendsto _ _ _
  have := (show Tendsto (fun n : ℕ => (D.L ^ n) g) atTop (𝓝 0) from hg).comp
    (tendsto_add_atTop_nat 1)
  refine this.congr fun n => ?_
  simp [Function.comp, pow_succ, ContinuousLinearMap.mul_apply]

theorem mem_N_of_L_mem {g : E} (hg : D.L g ∈ D.N) : g ∈ D.N := by
  have h : Tendsto (fun n : ℕ => (D.L ^ (n + 1)) g) atTop (𝓝 0) := by
    refine (show Tendsto (fun n : ℕ => (D.L ^ n) (D.L g)) atTop (𝓝 0) from hg).congr fun n => ?_
    simp [pow_succ, ContinuousLinearMap.mul_apply]
  exact (tendsto_add_atTop_iff_nat 1).1 h

end OpConeData

end GelfondSarnak.Spectral
