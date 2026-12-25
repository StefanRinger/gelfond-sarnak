import GelfondSarnak.LocalLaws.OstSmallArc
import GelfondSarnak.LocalLaws.ToolsLatticeTorus

/-!
# The residue mass

Paper, `cllt:o-llt`, proof, Paragraph "Completion of the local law": "At `t = 0` it also
says that the actual residue mass differs from `ρ_X(k)` by `O(δ)`."

* `ost_res_expand`: `d^{−1}∑_{j<d} e(−jr/d) E[e(jz/d)g] = E[1_{z≡r} g]` (finite Fourier
  inversion on `ℤ/dℤ`);
* `ost_rho_invert`: `d^{−1}∑_{j<d} e(−jk/d) ρ̂_X(j) = ρ_X(k)` (`ρ_X` depends only on
  `k mod d`);
* `ost_resmass_of`: the residue mass from the values `φ_X(j/d)`;
* `ostResidueMass_holds : OstResidueMassStatement` (from (cllt:o-small) at `t = 0`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_sum_eR_div {d : ℕ} (hd : 1 ≤ d) (n : ℤ) :
    ∑ j ∈ range d, eR ((j : ℝ) * n / d) = if (d : ℤ) ∣ n then (d : ℂ) else 0 := by
  simp only [eR_eq_e]
  exact sum_range_e_div hd n

theorem ost_modEq_iff_dvd (x r : ℤ) (d : ℕ) : x ≡ r [ZMOD (d : ℤ)] ↔ (d : ℤ) ∣ x - r := by
  rw [Int.modEq_iff_dvd, dvd_sub_comm]

/-- Finite Fourier inversion on `ℤ/dℤ` inside a sample mean. -/
theorem ost_res_expand (prime : Bool) (X : ℝ) {d : ℕ} (hd : 1 ≤ d) (zf : ℕ → ℕ) (g : ℕ → ℂ)
    (r : ℤ) :
    (d : ℂ)⁻¹ * ∑ j ∈ range d, eR (-((j : ℝ) * r / d)) *
        ostMeanC prime X (fun n => eR ((j : ℝ) * (zf n : ℝ) / d) * g n) =
      ostMeanC prime X (fun n => if (zf n : ℤ) ≡ r [ZMOD (d : ℤ)] then g n else 0) := by
  have hpt : ∀ n, (d : ℂ)⁻¹ * ∑ j ∈ range d, eR (-((j : ℝ) * r / d)) *
      (eR ((j : ℝ) * (zf n : ℝ) / d) * g n) =
        if (zf n : ℤ) ≡ r [ZMOD (d : ℤ)] then g n else 0 := by
    intro n
    have h1 : ∀ j ∈ range d, eR (-((j : ℝ) * r / d)) * (eR ((j : ℝ) * (zf n : ℝ) / d) * g n) =
        eR ((j : ℝ) * (((zf n : ℤ) - r : ℤ) : ℝ) / d) * g n := by
      intro j _
      rw [← mul_assoc, ← ost_eR_add]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ost_sum_eR_div hd]
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    by_cases hm : (zf n : ℤ) ≡ r [ZMOD (d : ℤ)]
    · rw [if_pos ((ost_modEq_iff_dvd _ _ _).mp hm), if_pos hm, ← mul_assoc, inv_mul_cancel₀ hd0,
        one_mul]
    · rw [if_neg (mt (ost_modEq_iff_dvd _ _ _).mpr hm), if_neg hm, zero_mul, mul_zero]
  unfold ostMeanC
  rw [Finset.sum_congr rfl (fun n (_ : n ∈ ostSample prime X) => (hpt n).symm)]
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem ost_prob_eq_meanC (prime : Bool) (X : ℝ) (E : ℕ → Prop) [DecidablePred E] :
    ((ostProb prime X E : ℝ) : ℂ) = ostMeanC prime X (fun n => if E n then (1 : ℂ) else 0) := by
  unfold ostProb ostMeanC
  rw [Finset.sum_boole]
  push_cast
  congr 3
  exact Finset.filter_congr_decidable _ _ _

theorem ost_rho_congr (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ) (prime : Bool) (X : ℝ)
    {k k' : ℤ} (h : k ≡ k' [ZMOD (dAlpha a A : ℤ)]) :
    ostRho a A P b j₀ rS sS prime X k = ostRho a A P b j₀ rS sS prime X k' := by
  unfold ostRho ostGLaw
  unfold Int.ModEq at h ⊢
  simp only [h]

theorem ost_res_count {d : ℕ} (hd : 1 ≤ d) (k : ℤ) :
    ((range d).filter (fun k' : ℕ => (d : ℤ) ∣ (k' : ℤ) - k)).card = 1 := by
  rw [Finset.card_eq_one]
  have hd0 : (0 : ℤ) < d := by exact_mod_cast hd
  refine ⟨(k % (d : ℤ)).toNat, ?_⟩
  ext k'
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  have hnn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg _ hd0.ne'
  have hlt : k % (d : ℤ) < d := Int.emod_lt_of_pos _ hd0
  have hdv : (d : ℤ) ∣ k - k % (d : ℤ) := (Int.mod_modEq k d).dvd
  constructor
  · rintro ⟨hk', hdk⟩
    have h1 : (k' : ℤ) ≡ k [ZMOD (d : ℤ)] := (ost_modEq_iff_dvd _ _ _).mpr hdk
    have h2 : (k' : ℤ) % d = k % d := h1
    have h3 : (k' : ℤ) % d = k' := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk')
    rw [h3] at h2
    rw [← h2]
    simp
  · intro hk'
    have h1 : (k' : ℤ) = k % d := by rw [hk']; exact Int.toNat_of_nonneg hnn
    refine ⟨by exact_mod_cast (h1 ▸ hlt : (k' : ℤ) < d), ?_⟩
    rw [h1, dvd_sub_comm]
    exact hdv

/-- `d^{−1}∑_{j<d} e(−jk/d) ρ̂_X(j) = ρ_X(k)`. -/
theorem ost_rho_invert (hb : Bounded a A) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ)
    (prime : Bool) (X : ℝ) (k : ℤ) :
    ((dAlpha a A : ℕ) : ℂ)⁻¹ * ∑ j ∈ range (dAlpha a A),
        eR (-((j : ℝ) * k / dAlpha a A)) * ostRhoHat a A P b j₀ rS sS prime X j =
      (ostRho a A P b j₀ rS sS prime X k : ℂ) := by
  have hd1 : 1 ≤ dAlpha a A := cost_dAlpha_pos hb
  unfold ostRhoHat
  set d := dAlpha a A with hd
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hswap : ∑ j ∈ range d, eR (-((j : ℝ) * k / d)) * ∑ k' ∈ range d,
      (ostRho a A P b j₀ rS sS prime X k' : ℂ) * eR ((j : ℝ) * (k' : ℕ) / d) =
      ∑ k' ∈ range d, ∑ j ∈ range d, eR (-((j : ℝ) * k / d)) *
        ((ostRho a A P b j₀ rS sS prime X k' : ℂ) * eR ((j : ℝ) * (k' : ℕ) / d)) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  have h1 : ∀ k' ∈ range d, ∑ j ∈ range d,
      eR (-((j : ℝ) * k / d)) * ((ostRho a A P b j₀ rS sS prime X k' : ℂ) *
        eR ((j : ℝ) * (k' : ℕ) / d)) =
      (ostRho a A P b j₀ rS sS prime X k' : ℂ) * (if (d : ℤ) ∣ (k' : ℤ) - k then (d : ℂ) else 0) := by
    intro k' _
    rw [← ost_sum_eR_div hd1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← ost_eR_add]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ k' ∈ range d, (ostRho a A P b j₀ rS sS prime X k' : ℂ) *
      (if (d : ℤ) ∣ (k' : ℤ) - k then (d : ℂ) else 0) =
      if (d : ℤ) ∣ (k' : ℤ) - k then (d : ℂ) * (ostRho a A P b j₀ rS sS prime X k : ℂ) else 0 := by
    intro k' _
    split_ifs with hk
    · rw [mul_comm, ost_rho_congr P b j₀ rS sS prime X ((ost_modEq_iff_dvd _ _ _).mpr hk)]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.sum_const, ost_res_count hd1 k,
    one_smul, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]

/-- The residue mass from the values `φ_X(j/d)`. -/
theorem ost_resmass_of (hb : Bounded a A) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ)
    (prime : Bool) (X : ℝ) {E : ℝ}
    (hφ : ∀ j : ℕ, j < dAlpha a A →
      ‖ostPhi a P b prime X ((j : ℝ) / dAlpha a A) - ostRhoHat a A P b j₀ rS sS prime X j‖ ≤ E)
    (k : ℤ) :
    |ostProb prime X (fun n => (ostScore a (ostV P b n) : ℤ) ≡ k [ZMOD (dAlpha a A : ℤ)]) -
        ostRho a A P b j₀ rS sS prime X k| ≤ E := by
  classical
  have hd1 : 1 ≤ dAlpha a A := cost_dAlpha_pos hb
  set d := dAlpha a A with hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hP := ost_res_expand prime X hd1 (fun n => ostScore a (ostV P b n)) (fun _ => 1) k
  simp only [mul_one] at hP
  have hphi : ∀ j : ℕ, ostMeanC prime X (fun n => eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / d))
      = ostPhi a P b prime X ((j : ℝ) / d) := by
    intro j
    unfold ostPhi
    congr 1
    funext n
    congr 1
    ring
  simp only [hphi] at hP
  have hR := ost_rho_invert hb P b j₀ rS sS prime X k
  rw [← hd] at hR
  have hdiff : (((ostProb prime X (fun n => (ostScore a (ostV P b n) : ℤ) ≡ k [ZMOD (d : ℤ)]) -
      ostRho a A P b j₀ rS sS prime X k : ℝ)) : ℂ) =
      (d : ℂ)⁻¹ * ∑ j ∈ range d, eR (-((j : ℝ) * k / d)) *
        (ostPhi a P b prime X ((j : ℝ) / d) - ostRhoHat a A P b j₀ rS sS prime X j) := by
    rw [Complex.ofReal_sub, ost_prob_eq_meanC, ← hP, ← hR, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul]
  have hs : ‖∑ j ∈ range d, eR (-((j : ℝ) * k / d)) *
      (ostPhi a P b prime X ((j : ℝ) / d) - ostRhoHat a A P b j₀ rS sS prime X j)‖ ≤ d * E := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ range d, ‖eR (-((j : ℝ) * k / d)) *
        (ostPhi a P b prime X ((j : ℝ) / d) - ostRhoHat a A P b j₀ rS sS prime X j)‖ ≤ E := by
      intro j hj
      rw [norm_mul, ost_eR_norm, one_mul]
      exact hφ j (Finset.mem_range.mp hj)
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hinv : ‖(d : ℂ)⁻¹‖ = (d : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hinv]
  calc (d : ℝ)⁻¹ * ‖∑ j ∈ range d, eR (-((j : ℝ) * k / d)) *
        (ostPhi a P b prime X ((j : ℝ) / d) - ostRhoHat a A P b j₀ rS sS prime X j)‖
      ≤ (d : ℝ)⁻¹ * (d * E) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = E := by field_simp

/-- The small-arc bound at `t = 0`. -/
theorem ost_small_at_zero {φ ρ : ℂ} {M V C y δ : ℝ} {j : ℕ}
    (h : ‖φ - ρ * eR (M * 0) * (Real.exp (-(2 * Real.pi ^ 2 * V * 0 ^ 2)) : ℂ)‖ ≤
      C * (|(0 : ℝ)| * y + if j = 0 then 0 else δ)) (hδ : 0 ≤ δ) :
    ‖φ - ρ‖ ≤ |C| * δ := by
  have h1 : eR (M * 0) = 1 := by simp [eR]
  have h2 : Real.exp (-(2 * Real.pi ^ 2 * V * 0 ^ 2)) = 1 := by simp
  rw [h1, h2, Complex.ofReal_one, mul_one, mul_one, abs_zero, zero_mul, zero_add] at h
  refine h.trans ?_
  split_ifs
  · rw [mul_zero]; exact mul_nonneg (abs_nonneg _) hδ
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) hδ

/-- Paper: `cllt:o-llt`, proof, Paragraph "Completion of the local law": the actual residue
mass differs from `ρ_X(k)` by `O(exp(−c'(log L)²))`. From (cllt:o-small) at `t = 0` and finite
Fourier inversion on `ℤ/dℤ`; `c'` is the constant of (cllt:o-small). -/
theorem ostResidueMass_holds : OstResidueMassStatement := by
  intro a A hb hdens P hPint hP1 hlead C₀ hC₀ j₀ rS sS hRC
  obtain ⟨c', C, X₀, hc', hsm⟩ := ostSmallArc_holds a A hb hdens P hPint hP1 hlead C₀ hC₀ j₀ rS sS hRC
  refine ⟨c', |C|, X₀, hc', fun prime X hX b hbX k => ?_⟩
  refine ost_resmass_of hb P b j₀ rS sS prime X (fun j hj => ?_) k
  have h := hsm prime X hX b hbX j hj 0 (by
    rw [abs_zero]; have : (0 : ℝ) < dAlpha a A := by exact_mod_cast cost_dAlpha_pos hb
    positivity)
  rw [add_zero] at h
  exact ost_small_at_zero h (Real.exp_pos _).le

end GelfondSarnak.LocalLaws
