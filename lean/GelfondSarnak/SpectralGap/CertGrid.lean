import GelfondSarnak.SpectralGap.CertPrefix
import GelfondSarnak.Spectral.FourierParseval

/-!
# Grid means on the letter torus

Paper: e:integral-certificate. If `f` is continuous on the letter torus and Lipschitz with
constant `L` in the maximum coordinate metric of the real coordinates, then its Haar integral
and its mean over the `N^d` grid points `m / N` differ by at most `L / (2N)`.

The proof averages the translates of `f` by the grid: every point lies within `1/(2N)` in each
coordinate of a grid point, and translation by a grid point permutes the grid.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators

variable {d : ℕ}

/-- The grid point `m / N` in real coordinates. -/
def certGridPt {N : ℕ} (m : Fin d → Fin N) : Fin d → ℝ := fun a => ((m a : ℕ) : ℝ) / N

private theorem certCoe_nat (n : ℕ) : (((n : ℕ) : ℝ) : FrequencyCircle) = 0 := by
  have : ((n : ℝ)) = n • (1 : ℝ) := by simp
  rw [this, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]

private theorem certCoe_fract (t : ℝ) : ((Int.fract t : ℝ) : FrequencyCircle) = (t : FrequencyCircle) := by
  have : t = Int.fract t + ⌊t⌋ • (1 : ℝ) := by rw [zsmul_one, Int.fract_add_floor]
  conv_rhs => rw [this, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
    add_zero]

/-- Every point of the torus has nonnegative real coordinates. -/
private theorem certTorus_surj (z : Fin d → FrequencyCircle) :
    ∃ x : Fin d → ℝ, (∀ a, 0 ≤ x a) ∧ certTorus x = z := by
  choose t ht using fun a => QuotientAddGroup.mk_surjective (z a)
  refine ⟨fun a => Int.fract (t a), fun a => Int.fract_nonneg _, funext fun a => ?_⟩
  simp only [certTorus, certCoe_fract]
  exact ht a

/-- Pointwise comparison of the grid average of the translates with the grid mean. -/
private theorem certGrid_pointwise (f : (Fin d → FrequencyCircle) → ℝ) (L : ℝ)
    (hL : ∀ x y : Fin d → ℝ, ∀ δ : ℝ, (∀ a, |x a - y a| ≤ δ) →
      f (certTorus x) ≤ f (certTorus y) + L * δ)
    (n : ℕ) (z : Fin d → FrequencyCircle) :
    |(∑ m : Fin d → Fin (n + 1), f (z + certTorus (certGridPt m))) -
      ∑ m : Fin d → Fin (n + 1), f (certTorus (certGridPt m))| ≤
        ((n + 1 : ℕ) : ℝ) ^ d * (L / (2 * ((n + 1 : ℕ) : ℝ))) := by
  obtain ⟨x, hx0, rfl⟩ := certTorus_surj z
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set j : Fin d → ℕ := fun a => ⌊((n + 1 : ℕ) : ℝ) * x a + 1 / 2⌋₊
  set c : Fin d → Fin (n + 1) := fun a => Fin.ofNat (n + 1) (j a)
  have hj : ∀ a, |x a - (j a : ℝ) / ((n + 1 : ℕ) : ℝ)| ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ)) :=
    fun a => by
    have h1 := Nat.floor_le (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * x a + 1 / 2 by
      have := hx0 a; positivity)
    have h2 := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * x a + 1 / 2)
    have e1 : x a - (j a : ℝ) / ((n + 1 : ℕ) : ℝ) =
        (((n + 1 : ℕ) : ℝ) * x a - j a) / ((n + 1 : ℕ) : ℝ) := by field_simp
    have e2 : 1 / (2 * ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) = 1 / 2 := by field_simp
    rw [e1, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos, e2, abs_le]
    constructor <;> linarith
  have hshift : ∀ m : Fin d → Fin (n + 1), certTorus (certGridPt (c + m)) =
      certTorus (fun a => ((j a + m a : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := fun m => funext fun a => by
    simp only [certTorus, certGridPt, Pi.add_apply, Fin.val_add, c, Fin.val_ofNat,
      Nat.mod_add_mod]
    have h3 : (((j a + m a : ℕ) : ℝ)) = (((j a + m a) % (n + 1) : ℕ) : ℝ) +
        ((n + 1 : ℕ) : ℝ) * (((j a + m a) / (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div (j a + m a) (n + 1)).symm
    have e : (((j a + m a : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        (((j a + m a) % (n + 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) +
        (((j a + m a) / (n + 1) : ℕ) : ℝ) := by
      rw [h3, add_div, mul_div_cancel_left₀ _ hNpos.ne']
    rw [e, AddCircle.coe_add, certCoe_nat, add_zero]
  have hpt : ∀ m : Fin d → Fin (n + 1), |f (certTorus x + certTorus (certGridPt m)) -
      f (certTorus (certGridPt (c + m)))| ≤ L / (2 * ((n + 1 : ℕ) : ℝ)) := fun m => by
    have hz : certTorus x + certTorus (certGridPt m) = certTorus (x + certGridPt m) := by
      funext a; simp [certTorus]
    rw [hz, hshift]
    have hd : ∀ a, |(x + certGridPt m) a - ((j a + m a : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)| ≤
        1 / (2 * ((n + 1 : ℕ) : ℝ)) := fun a => by
      have : (x + certGridPt m) a - ((j a + m a : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) =
          x a - (j a : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        simp only [Pi.add_apply, certGridPt]; push_cast; ring
      rw [this]; exact hj a
    have hd' : ∀ a, |((j a + m a : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - (x + certGridPt m) a| ≤
        1 / (2 * ((n + 1 : ℕ) : ℝ)) := fun a => by rw [abs_sub_comm]; exact hd a
    have u1 := hL _ _ _ hd
    have u2 := hL _ _ _ hd'
    rw [abs_le]
    have e : L * (1 / (2 * ((n + 1 : ℕ) : ℝ))) = L / (2 * ((n + 1 : ℕ) : ℝ)) := by ring
    constructor <;> linarith
  have hperm : (∑ m : Fin d → Fin (n + 1), f (certTorus (certGridPt (c + m)))) =
      ∑ m : Fin d → Fin (n + 1), f (certTorus (certGridPt m)) :=
    Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun _ => rfl)
  rw [← hperm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => hpt m).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
  simp only [Fintype.card_fin]; push_cast; exact le_rfl

/-- Paper: e:integral-certificate. The Haar integral of a Lipschitz function on the letter
torus differs from its mean over the `N^d` grid points `m / N` by at most `L / (2N)`. -/
theorem certGrid_bound (f : (Fin d → FrequencyCircle) → ℝ) (hf : Continuous f) (L : ℝ)
    (hL : ∀ x y : Fin d → ℝ, ∀ δ : ℝ, (∀ a, |x a - y a| ≤ δ) →
      f (certTorus x) ≤ f (certTorus y) + L * δ)
    (N : ℕ) (hN : 1 ≤ N) :
    |(∫ z, f z ∂letterTorusHaar d) -
      (∑ m : Fin d → Fin N, f (certTorus (certGridPt m))) / (N : ℝ) ^ d| ≤ L / (2 * N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let _ : Measure.IsAddHaarMeasure circleHaar := by unfold circleHaar; infer_instance
  let _ : Measure.IsAddHaarMeasure (letterTorusHaar d) := by
    unfold letterTorusHaar; infer_instance
  set μ := letterTorusHaar d
  set F := ∑ m : Fin d → Fin (n + 1), f (certTorus (certGridPt m))
  set C := ((n + 1 : ℕ) : ℝ) ^ d * (L / (2 * ((n + 1 : ℕ) : ℝ)))
  have hint : ∀ m : Fin d → Fin (n + 1),
      Integrable (fun z => f (z + certTorus (certGridPt m))) μ := fun m =>
    (hf.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : (∫ z, ∑ m : Fin d → Fin (n + 1), f (z + certTorus (certGridPt m)) ∂μ) =
      ((n + 1 : ℕ) : ℝ) ^ d * ∫ z, f z ∂μ := by
    rw [integral_finsetSum _ fun m _ => hint m]
    simp_rw [integral_add_right_eq_self (μ := μ) f]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
    simp only [Fintype.card_fin]; push_cast; ring
  have hG : Integrable (fun z => ∑ m : Fin d → Fin (n + 1), f (z + certTorus (certGridPt m))) μ :=
    integrable_finsetSum _ fun m _ => hint m
  have hpt : ∀ z, |(∑ m : Fin d → Fin (n + 1), f (z + certTorus (certGridPt m))) - F| ≤ C :=
    fun z => certGrid_pointwise f L hL n z
  have hup := integral_mono hG (integrable_const (F + C)) fun z => by
    have := (abs_le.1 (hpt z)).2; simp only; linarith
  have hlo := integral_mono (integrable_const (F - C)) hG fun z => by
    have := (abs_le.1 (hpt z)).1; simp only; linarith
  simp only [integral_const, probReal_univ, one_smul] at hup hlo
  rw [hsum] at hup hlo
  have hNd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ d := by positivity
  rw [abs_le]
  have hC : C / ((n + 1 : ℕ) : ℝ) ^ d = L / (2 * ((n + 1 : ℕ) : ℝ)) := by
    rw [div_eq_iff hNd.ne']; simp only [C]; ring
  have k1 : (∫ z, f z ∂μ) ≤ F / ((n + 1 : ℕ) : ℝ) ^ d + L / (2 * ((n + 1 : ℕ) : ℝ)) := by
    rw [← hC, ← add_div, le_div_iff₀ hNd]; linarith
  have k2 : F / ((n + 1 : ℕ) : ℝ) ^ d - L / (2 * ((n + 1 : ℕ) : ℝ)) ≤ (∫ z, f z ∂μ) := by
    rw [← hC, ← sub_div, div_le_iff₀ hNd]; linarith
  constructor <;> linarith

end GelfondSarnak.Spectral
