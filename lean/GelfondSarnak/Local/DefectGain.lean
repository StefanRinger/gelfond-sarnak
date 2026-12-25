module

public import GelfondSarnak.Carry.Parameters
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! # Frequency-independent constants in the final local gain -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Local

/-- The factor in the carry exponent that does not depend on digit weights. -/
def carrySavingFactor (a s q : ℕ) : ℝ :=
  3 / (8 * (carryRadixExponent a s q : ℝ) * Real.log q *
    (((carryRadix a s q) ^ (a + 1) : ℕ) : ℝ))

/-- Paper: randombound, final paragraph of b:local-window.
The carry exponent is exactly linear in the chosen digit defect. -/
theorem carrySavingExponent_eq_factor (a s q : ℕ) (w : ℕ → ℝ) :
    carrySavingExponent a s q w = carrySavingFactor a s q * carryDefect q w := by
  unfold carrySavingExponent carryRate carrySavingFactor
  ring

/-- Paper: randombound. The coefficient is strictly positive and frequency-free. -/
theorem carrySavingFactor_pos (a : ℕ) {s q : ℕ} (hs : 0 < s) (hq : 2 ≤ q) :
    0 < carrySavingFactor a s q := by
  have hb : (0 : ℝ) < carryRadixExponent a s q := by
    exact_mod_cast carryRadixExponent_pos a hs hq
  have hqreal : (1 : ℝ) < q := by exact_mod_cast hq
  have hlog : 0 < Real.log q := Real.log_pos hqreal
  have hR : 0 < carryRadix a s q := carryRadix_pos a s hq
  unfold carrySavingFactor
  positivity

/-- Paper: final uniformity step of b:local-window.
A finite minimum of positive linear gains, capped at a fixed positive
constant, still dominates one frequency-independent multiple of the defect. -/
theorem finite_capped_gain {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (cap maxDefect : ℝ)
    (hcap : 0 < cap) (hmax : 0 < maxDefect) :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 0 ≤ D → D ≤ maxDefect →
      c * D ≤ cap ∧ ∀ i, c * D ≤ a i * D := by
  classical
  let amin := Finset.univ.inf' Finset.univ_nonempty a
  have hamin : 0 < amin := (Finset.lt_inf'_iff _).mpr (by simpa using ha)
  have hale (i : ι) : amin ≤ a i := Finset.inf'_le a (Finset.mem_univ i)
  refine ⟨min (cap / maxDefect) amin, lt_min (div_pos hcap hmax) hamin, ?_⟩
  intro D hD hDmax
  constructor
  · calc
      min (cap / maxDefect) amin * D ≤ (cap / maxDefect) * D :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hD
      _ ≤ (cap / maxDefect) * maxDefect :=
        mul_le_mul_of_nonneg_left hDmax (div_nonneg hcap.le hmax.le)
      _ = cap := div_mul_cancel₀ _ hmax.ne'
  · intro i
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (hale i)) hD

/-- Paper: b:local-window, b:sp-loc.
The finite minimum used after lower elimination can be chosen uniformly in
all digit weights, including defect zero. -/
theorem exists_uniform_local_gain (J R : ℕ) (hJ : 0 < J) (hR : 0 < R)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℕ → ℝ,
      c * carryDefect q w ≤ 1 / 10 ∧
      ∀ j r : ℕ, 1 ≤ j → j ≤ J → 1 ≤ r → r ≤ R →
        c * carryDefect q w ≤ carrySavingExponent (j + 1) r q w / (2 * ((J : ℝ) + 1)) := by
  letI : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  letI : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  let a : Fin J × Fin R → ℝ := fun z =>
    carrySavingFactor (z.1.val + 2) (z.2.val + 1) q / (2 * ((J : ℝ) + 1))
  have ha (z : Fin J × Fin R) : 0 < a z := by
    apply div_pos (carrySavingFactor_pos _ (by omega) hq)
    positivity
  obtain ⟨c, hc, hbound⟩ := finite_capped_gain a ha (1 / 10) 2 (by norm_num) (by norm_num)
  refine ⟨c, hc, ?_⟩
  intro w
  have h := hbound (carryDefect q w) (carryDefect_nonneg q w) (carryDefect_le_two q w)
  refine ⟨h.1, ?_⟩
  intro j r hj hjJ hr hrR
  have h' := h.2 (⟨j - 1, by omega⟩, ⟨r - 1, by omega⟩)
  dsimp [a] at h'
  rw [show j - 1 + 2 = j + 1 by omega, show r - 1 + 1 = r by omega] at h'
  rw [carrySavingExponent_eq_factor]
  convert h' using 1 <;> ring

end GelfondSarnak.Local
