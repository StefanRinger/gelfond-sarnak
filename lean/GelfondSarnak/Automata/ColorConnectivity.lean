import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Connectivity of the actual proximity graph of colors

A dense realization in a convex real interval has finite chains at every
positive distance scale. Applying the color map proves connectivity of
the color graph used in single-vertex isolation.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section

/-- The equally spaced points between two real endpoints. -/
def segmentGridPoint (x y : ℝ) (N k : ℕ) : ℝ :=
  (1 - (k : ℝ) / N) * x + ((k : ℝ) / N) * y

/-- Paper: b:finite-window. Every subdivision point remains in the
original convex interval. -/
theorem segmentGridPoint_mem (D : Set ℝ) (hD : Convex ℝ D)
    (x y : ℝ) (hx : x ∈ D) (hy : y ∈ D) (N k : ℕ) (hN : 0 < N) (hk : k ≤ N) :
    segmentGridPoint x y N k ∈ D := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hkR : (k : ℝ) ≤ N := by exact_mod_cast hk
  have ht0 : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNR.le
  have ht1 : (k : ℝ) / N ≤ 1 := (div_le_one hNR).mpr hkR
  have h := hD hx hy (sub_nonneg.mpr ht1) ht0 (by ring : 1 - (k : ℝ) / N + (k : ℝ) / N = 1)
  simpa only [smul_eq_mul, segmentGridPoint] using h

/-- Paper: b:finite-window. Successive subdivision points have their
exact fixed spacing. -/
theorem segmentGridPoint_step (x y : ℝ) (N k : ℕ) :
    segmentGridPoint x y N (k + 1) - segmentGridPoint x y N k = (y - x) / N := by
  unfold segmentGridPoint
  push_cast
  ring

/-- Paper: b:finite-window. A dense set of realized points in an
interval is connected by finite proximity chains at every positive scale. -/
theorem dense_realization_proximity_chain {A : Type*}
    (realization : A → ℝ) (D : Set ℝ) (hD : Convex ℝ D)
    (hmem : ∀ a, realization a ∈ D)
    (hdense : ∀ x ∈ D, ∀ η : ℝ, 0 < η → ∃ a : A, |realization a - x| < η)
    (δ : ℝ) (hδ : 0 < δ) (a b : A) :
    Relation.ReflTransGen (fun u v : A => |realization u - realization v| < δ) a b := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (4 * |realization b - realization a| / δ))
  have hNR : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN.le)
  have hNpos : 0 < N := by exact_mod_cast hNR
  have hbudget : 4 * |realization b - realization a| < (N : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hN)
  have hstep : |realization b - realization a| / (N : ℝ) < δ / 4 := by
    apply (div_lt_iff₀ hNR).mpr
    nlinarith
  let grid : ℕ → ℝ := segmentGridPoint (realization a) (realization b) N
  have hpoints (i : Fin (N + 1)) : ∃ v : A, |realization v - grid i.val| < δ / 4 :=
    hdense (grid i.val)
      (segmentGridPoint_mem D hD _ _ (hmem a) (hmem b) N i.val hNpos (by omega))
      (δ / 4) (by positivity)
  let choice : Fin (N + 1) → A := fun i => Classical.choose (hpoints i)
  have hnear (i : Fin (N + 1)) : |realization (choice i) - grid i.val| < δ / 4 :=
    Classical.choose_spec (hpoints i)
  have hgrid0 : grid 0 = realization a := by simp [grid, segmentGridPoint]
  have hgridN : grid N = realization b := by simp [grid, segmentGridPoint, hNR.ne']
  have hfirst : |realization a - realization (choice ⟨0, by omega⟩)| < δ := by
    have h := hnear ⟨0, by omega⟩
    simp only [hgrid0, abs_sub_comm] at h
    linarith
  have hlast : |realization (choice ⟨N, by omega⟩) - realization b| < δ := by
    have h := hnear ⟨N, by omega⟩
    simp only [hgridN] at h
    linarith
  have hedges (k : ℕ) (hk : k < N) :
      |realization (choice ⟨k, by omega⟩) - realization (choice ⟨k + 1, by omega⟩)| < δ := by
    have hleft := hnear ⟨k, by omega⟩
    have hright := hnear ⟨k + 1, by omega⟩
    have hgrid : |grid k - grid (k + 1)| < δ / 4 := by
      rw [abs_sub_comm]
      change |segmentGridPoint (realization a) (realization b) N (k + 1) -
        segmentGridPoint (realization a) (realization b) N k| < δ / 4
      rw [segmentGridPoint_step, abs_div, abs_of_pos hNR]
      exact hstep
    have h₁ := abs_sub_le (realization (choice ⟨k, by omega⟩)) (grid k)
      (realization (choice ⟨k + 1, by omega⟩))
    have h₂ := abs_sub_le (grid k) (grid (k + 1))
      (realization (choice ⟨k + 1, by omega⟩))
    rw [abs_sub_comm (grid (k + 1))] at h₂
    linarith
  have hchain : ∀ (k : ℕ) (hk : k ≤ N),
      Relation.ReflTransGen (fun u v : A => |realization u - realization v| < δ)
        (choice ⟨0, by omega⟩) (choice ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).tail (hedges k (by omega))
  have hstart : Relation.ReflTransGen
      (fun u v : A => |realization u - realization v| < δ)
      a (choice ⟨0, by omega⟩) := Relation.ReflTransGen.single hfirst
  exact hstart.trans ((hchain N le_rfl).tail hlast)

/-- The actual color-proximity relation, witnessed by realized points. -/
def ColorProximity {A C : Type*} (realization : A → ℝ) (color : A → C)
    (δ : ℝ) (c d : C) : Prop :=
  ∃ a b : A, color a = c ∧ color b = d ∧ |realization a - realization b| < δ

/-- Paper: b:finite-window. The color graph is connected whenever
all colors occur in a dense realization of a convex real interval. -/
theorem color_proximity_connected {A C : Type*}
    (realization : A → ℝ) (color : A → C) (hcolor : Function.Surjective color)
    (D : Set ℝ) (hD : Convex ℝ D) (hmem : ∀ a, realization a ∈ D)
    (hdense : ∀ x ∈ D, ∀ η : ℝ, 0 < η → ∃ a : A, |realization a - x| < η)
    (δ : ℝ) (hδ : 0 < δ) (c d : C) :
    Relation.ReflTransGen (ColorProximity realization color δ) c d := by
  obtain ⟨a, rfl⟩ := hcolor c
  obtain ⟨b, rfl⟩ := hcolor d
  have h := dense_realization_proximity_chain realization D hD hmem hdense δ hδ a b
  exact Relation.ReflTransGen.lift color
    (fun u v huv => ⟨u, v, rfl, rfl, huv⟩) a b h

end
end GelfondSarnak.Automata
