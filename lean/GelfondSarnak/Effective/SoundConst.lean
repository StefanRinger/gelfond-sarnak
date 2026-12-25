import GelfondSarnak.Effective.SoundGrid
import GelfondSarnak.Spectral.PeriodicBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The rational constants of a certificate

Paper: e:effective. Elementary inequalities for `gamma`, `nu`, `slope`, `rate` and `short`, and the
Perron bounds `s ≤ θ^{h/2}` and `γ ≤ log θ / 4`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {d : ℕ}

theorem effS_len (σ : Substitution (Fin d)) (n : ℕ) :
    effLen σ n = ∑ i, (iterateSubstitution σ n i).length := by
  have h : ∀ L : List ℕ, L.length = d → L.sum = ∑ i : Fin d, L.getD i 0 := by
    rintro L rfl
    rw [← Fin.sum_univ_getElem]
    exact Finset.sum_congr rfl fun i _ => by simp [List.getD_eq_getElem?_getD]
  rw [effLen, h _ (certLengths_length σ n)]
  exact Finset.sum_congr rfl fun i _ => certLengths_getD σ n i

/-- The Frobenius norm of a product of length `n` is at most the sum of the entries of `M^n`. -/
theorem effS_norm_le_len (σ : Substitution (Fin d)) (n : ℕ) (z : Fin d → FrequencyCircle) :
    frobeniusNorm (additiveFourierProduct σ n z) ≤ effLen σ n := by
  have h0 : ∀ i, 0 ≤ ∑ j, ‖additiveFourierProduct σ n z i j‖ := fun i =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : frobeniusNorm (additiveFourierProduct σ n z) ≤
      ∑ i, ∑ j, ‖additiveFourierProduct σ n z i j‖ := by
    unfold frobeniusNorm
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => h0 i, ?_⟩
    calc ∑ i, ∑ j, ‖additiveFourierProduct σ n z i j‖ ^ 2
        ≤ ∑ i, (∑ j, ‖additiveFourierProduct σ n z i j‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => h0 i
  refine h1.trans ?_
  rw [effS_len]; push_cast
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : ((iterateSubstitution σ n i).length : ℝ) =
      ∑ j, ((iterateSubstitution σ n i).count j : ℝ) := by
    have := Multiset.sum_count_eq_card (s := Finset.univ)
      (m := (iterateSubstitution σ n i : Multiset (Fin d))) (fun a _ => Finset.mem_univ a)
    simp only [Multiset.coe_count, Multiset.coe_card] at this
    exact_mod_cast this.symm
  rw [h2]
  exact Finset.sum_le_sum fun j _ => norm_wordFourier_le_count _ (fun a => Circle.norm_coe _) _ j

theorem EffCert.short_bound (σ : Substitution (Fin d)) (c : EffCert d) (r : ℕ) (hr : r ≤ c.n + c.h)
    (z : Fin d → FrequencyCircle) :
    frobeniusNorm (additiveFourierProduct σ r z) ≤ c.short σ := by
  refine (effS_norm_le_len σ r z).trans ?_
  rw [EffCert.short]
  have := Finset.single_le_sum (f := fun r => effLen σ r) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  exact_mod_cast this.trans (Nat.le_add_left _ _)

theorem EffCert.one_le_short (σ : Substitution (Fin d)) (c : EffCert d) :
    (1 : ℝ) ≤ c.short σ := by
  rw [EffCert.short]; push_cast
  have : (0 : ℝ) ≤ ∑ r ∈ Finset.range (c.n + c.h + 1), (effLen σ r : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

/-- Paper: e:effective. The Perron value has a rational logarithmic lower bound. -/
theorem effS_log_lower {σ : Substitution (Fin d)} {θ : ℝ} (hθ : IsPositivePerronValue σ θ) {B : ℕ}
    (h : effAux σ B = true) : 1 / (2 * (B : ℝ)) ≤ Real.log θ := by
  obtain ⟨hd, hB, -, h2⟩ := of_decide_eq_true h
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, hi⟩ := certLength_le_pow σ θ hθ
  have h3 : (2 : ℝ) ≤ θ ^ B := (by exact_mod_cast h2 i : (2 : ℝ) ≤ _).trans (hi B)
  have h4 := Real.log_le_log (by norm_num) h3
  rw [Real.log_pow] at h4
  have h5 := Real.log_two_gt_d9
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  rw [div_le_iff₀ (by positivity)]
  nlinarith

variable {σ : Substitution (Fin d)} {base : EffBase d} {c : EffCert d}

/-- Paper: e:effective. The tested rational `s` is a lower bound of `θ^{h/2}`. -/
theorem EffSChecked.s_le (h : EffSChecked σ base c) {θ : ℝ} (hθ : IsPositivePerronValue σ θ) :
    (c.s : ℝ) ≤ Real.exp (Real.log θ / 2 * c.h) := by
  obtain ⟨hd, -⟩ := of_decide_eq_true h.aux
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hθ0 : 0 < θ := one_pos.trans hθ.1
  obtain ⟨i, hi⟩ := certLength_le_pow σ θ hθ
  have h1 : (c.s : ℝ) ^ (2 * c.j) ≤ θ ^ (c.h * c.j) := by
    refine le_trans ?_ (hi (c.h * c.j))
    exact_mod_cast h.perron i
  have h2 : θ ^ (c.h * c.j) = Real.exp (Real.log θ / 2 * c.h) ^ (2 * c.j) := by
    rw [← Real.exp_nat_mul, ← Real.exp_log hθ0, ← Real.exp_nat_mul, Real.log_exp]
    congr 1; push_cast; ring
  rw [h2] at h1
  exact le_of_pow_le_pow_left₀ (by have := h.hj; omega) (Real.exp_pos _).le h1

theorem EffSChecked.gamma_pos (h : EffSChecked σ base c) : 0 < c.gamma := by
  have h1 : (0 : ℚ) < c.h := by exact_mod_cast h.hh
  have h2 : (0 : ℚ) < c.B := by exact_mod_cast (of_decide_eq_true h.aux).2.1
  exact lt_min (div_pos h.hkappa h1) (by positivity)

theorem EffSChecked.gamma_le_kappa (h : EffSChecked σ base c) :
    (c.gamma : ℝ) * c.h ≤ c.kappa := by
  have h1 : (0 : ℚ) < c.h := by exact_mod_cast h.hh
  have : c.gamma * c.h ≤ c.kappa := (le_div_iff₀ h1).mp (min_le_left _ _)
  exact_mod_cast this

theorem EffSChecked.gamma_le_log (h : EffSChecked σ base c) {θ : ℝ}
    (hθ : IsPositivePerronValue σ θ) : (c.gamma : ℝ) ≤ Real.log θ / 4 := by
  have h1 : (c.gamma : ℝ) ≤ 1 / (8 * c.B) := by
    have h0 : c.gamma ≤ 1 / (8 * c.B) := min_le_right _ _
    have h1 := (Rat.cast_le (K := ℝ)).mpr h0
    push_cast at h1
    exact h1
  have h2 := effS_log_lower hθ h.aux
  have : (1 : ℝ) / (8 * c.B) = 1 / (2 * c.B) / 4 := by ring
  linarith

theorem EffSChecked.gamma_le_one (h : EffSChecked σ base c) : c.gamma ≤ 1 := by
  have h2 : (1 : ℚ) ≤ c.B := by exact_mod_cast (of_decide_eq_true h.aux).2.1
  refine (min_le_right _ _).trans ?_
  rw [div_le_one (by positivity)]
  linarith

theorem EffSChecked.ampSum_nonneg (h : EffSChecked σ base c) : 0 ≤ c.ampSum := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact h.amp t ht

theorem EffSChecked.amp_le (h : EffSChecked σ base c) (t : EffTerm d) (ht : t ∈ c.terms) :
    t.amp ≤ 1 + c.ampSum := by
  have := List.single_le_sum (l := c.terms.map fun t => t.amp)
    (fun x hx => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx; exact h.amp t ht)
    t.amp (List.mem_map.mpr ⟨t, ht, rfl⟩)
  rw [EffCert.ampSum]; linarith

theorem EffSChecked.nu_pos (h : EffSChecked σ base c) : 0 < c.nu := by
  have h1 : (0 : ℚ) < c.g := by exact_mod_cast h.hg
  have := h.gamma_pos
  rw [EffCert.nu]; push_cast; positivity

/-- The total admissible deviation is at most `γ / 2`. -/
theorem EffSChecked.nu_total (h : EffSChecked σ base c) :
    ((c.terms.length : ℚ) + 1) * (c.g * c.nu) = c.gamma / 2 := by
  have h1 : (c.g : ℚ) ≠ 0 := by have := h.hg; positivity
  rw [EffCert.nu]; push_cast
  field_simp

theorem EffSChecked.nu_le_one (h : EffSChecked σ base c) : c.nu ≤ 1 := by
  have h1 : (1 : ℚ) ≤ c.g := by exact_mod_cast h.hg
  have h2 := h.nu_total
  have h3 := h.gamma_le_one
  have h4 := h.nu_pos
  have h5 : (0 : ℚ) ≤ c.terms.length := Nat.cast_nonneg _
  have h6 : c.nu ≤ ((c.terms.length : ℚ) + 1) * (c.g * c.nu) := by
    have h7 : c.nu ≤ c.g * c.nu := by nlinarith
    nlinarith
  linarith

theorem EffSChecked.slope_pos (h : EffSChecked σ base c) : 0 < c.slope := by
  have := h.ampSum_nonneg
  have := h.nu_pos
  exact lt_min (by positivity) (by positivity)

theorem EffSChecked.slope_mul_le (h : EffSChecked σ base c) : c.slope * (1 + c.ampSum) ≤ 1 := by
  have := h.ampSum_nonneg
  exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)

theorem EffSChecked.slope_mul_sq_le (h : EffSChecked σ base c) :
    c.slope * (1 + c.ampSum) ^ 2 ≤ c.nu / 2 := by
  have h1 := h.ampSum_nonneg
  have h2 : c.slope ≤ c.nu / (2 * (1 + c.ampSum) ^ 2) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h2
  linarith

theorem EffSChecked.rate_pos (h : EffSChecked σ base c) : 0 < c.rate := by
  have := h.slope_pos
  have := h.nu_pos
  rw [EffCert.rate]; positivity

theorem EffSChecked.rate_le_one (h : EffSChecked σ base c) : c.rate ≤ 1 := by
  have h1 := h.slope_pos
  have h2 := h.nu_pos
  have h3 := h.nu_le_one
  have h4 : c.slope ≤ 1 := by
    have := h.slope_mul_le
    have := h.ampSum_nonneg
    nlinarith
  rw [EffCert.rate]
  nlinarith

end GelfondSarnak.Spectral
