import GelfondSarnak.SpectralWords.StatementsExtra
import GelfondSarnak.SpectralWords.LineCopies

/-!
# Paper: e:line, e:line-pmoment, e:subproducts, e:torus-amplification

Proofs of `LinePMomentStatement`, `LineSubproductsExplicitStatement`, `LineStatement` and
`TorusAmplificationStatement` (`SpectralWords/StatementsExtra.lean`).

* `lm_pmoment_of_products`: for any continuous family of torus points `φ` on a compact probability
  space whose majorant products have the exact expectation `a^{|J|}` in each residue class
  (e:line-product), the `p = 1/g` moment of `θ^{-m/2} ‖B_m(M^i φ)‖_F` decays at the rate
  `-log a₀ / (h g)` (blocks `lm_aligned`, Hölder `lm_holder_classes` across the `g` classes).
* `lm_interpolate`: weighted arithmetic-geometric mean interpolation between the moment of order
  `p` and the second moment: rate `β / (2 - p)`.
* `lm_subproducts_of_pmoment`: Markov's inequality and a union over the `(K+1)^2` pairs `(i, m)`.
* `lm_exists_spacing`: a spacing `g` with `θ^{hg} > 1 + C/c` exists.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.SpectralWords

open MeasureTheory
open scoped BigOperators Matrix
open GelfondSarnak.Spectral

variable {d : ℕ}

/-- A real trigonometric polynomial on the torus is continuous. -/
theorem lm_majorant_continuous {G : (Fin d → FrequencyCircle) → ℝ} {Γ : Finset (Fin d → ℤ)}
    {coeff : (Fin d → ℤ) → ℂ} (hGexp : ∀ z, (G z : ℂ) = ∑ k ∈ Γ, coeff k * torusPhase k z) :
    Continuous G := by
  have h : (fun z => ((G z : ℂ))) = fun z => ∑ k ∈ Γ, coeff k * torusPhase k z := funext hGexp
  have hc : Continuous (fun z => ((G z : ℂ))) := by
    rw [h]
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (torusPhase k).continuous
  convert Complex.continuous_re.comp hc using 1
  funext z
  simp

section Abstract

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The mean of a positive continuous function on a compact probability space is positive. -/
theorem lm_integral_pos (μ : Measure X) [IsProbabilityMeasure μ] [Nonempty X] {f : X → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have h1 : ∫ _x, f x₀ ∂μ ≤ ∫ x, f x ∂μ :=
    integral_mono (integrable_const _) (ampIntegrable_of_continuous μ hf)
      fun x => isMinOn_iff.mp hx₀ x (Set.mem_univ x)
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith [hf0 x₀]

/-- The exponent bookkeeping of e:line-pmoment. -/
theorem lm_exponent_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {h g : ℝ} (hh : 0 < h) (hg : 0 < g) {n m c : ℝ}
    (hm : m ≤ h * n + h * c) : -ℓ * (n * (1 / g)) ≤ ℓ * c / g + -(ℓ / (h * g)) * m := by
  rw [← sub_nonneg]
  have e : ℓ * c / g + -(ℓ / (h * g)) * m - -ℓ * (n * (1 / g)) =
      ℓ / (h * g) * (h * n + h * c - m) := by
    field_simp
    ring
  rw [e]
  exact mul_nonneg (by positivity) (by linarith)

/-- Paper: e:line-pmoment, abstract form. If the majorant products along `φ` have the exact
expectation `a^{|J|}` in each residue class of levels `≥ j₀` modulo `g` (e:line-product), then
`∫ (θ^{-m/2} ‖B_m(M^i φ)‖_F)^{1/g} ≤ C₃ exp(-(-log a₀)/(h g) m)` for all `i, m`. -/
theorem lm_pmoment_of_products (μ : Measure X) [IsProbabilityMeasure μ]
    (σ : Substitution (Fin d)) (θ : ℝ) (hθ : 1 < θ) (h : ℕ) (hh : 1 ≤ h)
    (G : (Fin d → FrequencyCircle) → ℝ) (hGc : Continuous G) (hG0 : ∀ z, 0 < G z)
    (hGB : ∀ z, θ ^ (-(h : ℝ) / 2) * frobeniusNorm (additiveFourierProduct σ h z) ≤ G z)
    (a a₀ : ℝ) (ha : 0 < a) (haa : a ≤ a₀) (ha₀ : a₀ < 1)
    (φ : X → Fin d → FrequencyCircle) (hφ : Continuous φ) (g : ℕ) (hg : 1 ≤ g) (j₀ : ℕ)
    (hprod : ∀ (r : ℕ) (J : Finset ℕ), (∀ j ∈ J, j₀ ≤ j ∧ j % g = r) →
      ∫ x, ∏ j ∈ J, G ((incidenceTorusAction σ)^[h * j] (φ x)) ∂μ = a ^ J.card) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ i m : ℕ,
      Integrable (fun x => (θ ^ (-(m : ℝ) / 2) * frobeniusNorm (additiveFourierProduct σ m
          ((incidenceTorusAction σ)^[i] (φ x)))) ^ (1 / (g : ℝ))) μ ∧
      ∫ x, (θ ^ (-(m : ℝ) / 2) * frobeniusNorm (additiveFourierProduct σ m
          ((incidenceTorusAction σ)^[i] (φ x)))) ^ (1 / (g : ℝ)) ∂μ ≤
        C₃ * Real.exp (-lineRate a₀ h g * m) := by
  classical
  have hθ0 : 0 < θ := by linarith
  have hlθ : 0 < Real.log θ := Real.log_pos hθ
  have ha₀0 : 0 < a₀ := lt_of_lt_of_le ha haa
  have hℓ0 : 0 < -Real.log a₀ := neg_pos.mpr (Real.log_neg ha₀0 ha₀)
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hp0 : (0 : ℝ) < 1 / (g : ℝ) := by positivity
  set L : ℝ := Real.log θ / 2 with hL
  have hG : ∀ z, frobeniusNorm (additiveFourierProduct σ h z) ≤ Real.exp (L * h) * G z := by
    intro z
    have h1 : Real.exp (L * h) * θ ^ (-(h : ℝ) / 2) = 1 := by
      rw [Real.rpow_def_of_pos hθ0, ← Real.exp_add, hL,
        show Real.log θ / 2 * h + Real.log θ * (-(h : ℝ) / 2) = 0 by ring, Real.exp_zero]
    calc frobeniusNorm (additiveFourierProduct σ h z)
        = Real.exp (L * h) * (θ ^ (-(h : ℝ) / 2) *
            frobeniusNorm (additiveFourierProduct σ h z)) := by
          rw [← mul_assoc, h1, one_mul]
      _ ≤ Real.exp (L * h) * G z := mul_le_mul_of_nonneg_left (hGB z) (Real.exp_pos _).le
  obtain ⟨D, hD1, hD⟩ := ampUniform_bound σ (h * (j₀ + 3))
  have hD0 : 0 ≤ D := by linarith
  have hD3 : 0 ≤ (D ^ 3) ^ (1 / (g : ℝ)) := Real.rpow_nonneg (pow_nonneg hD0 3) _
  refine ⟨(D ^ 3) ^ (1 / (g : ℝ)) * Real.exp (-Real.log a₀ * ((j₀ : ℝ) + 3) / g),
    mul_nonneg hD3 (Real.exp_pos _).le, fun i m => ?_⟩
  obtain ⟨j₁, j₂, hj₀₁, hj₁₂, hup, hlow, hb⟩ := lm_aligned σ h hh L D hD1 j₀ G hG0 hG hD i m
  set R : X → ℝ := fun x => θ ^ (-(m : ℝ) / 2) * frobeniusNorm (additiveFourierProduct σ m
      ((incidenceTorusAction σ)^[i] (φ x))) with hR
  have hR0 : ∀ x, 0 ≤ R x := fun x => mul_nonneg (by positivity) (frobeniusNorm_nonneg _)
  have hRc : Continuous R := continuous_const.mul ((ampContinuous_norm σ m).comp
      ((ampContinuous_action σ i).comp hφ))
  have hRpc : Continuous fun x => R x ^ (1 / (g : ℝ)) := hRc.rpow_const fun _ => Or.inr hp0.le
  refine ⟨ampIntegrable_of_continuous μ hRpc, ?_⟩
  set F : ℕ → X → ℝ := fun r x => ∏ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j % g = r),
      G ((incidenceTorusAction σ)^[h * j] (φ x)) with hF
  have hFc : ∀ r, Continuous (F r) := fun r => continuous_finsetProd _ fun j _ =>
    hGc.comp ((ampContinuous_action σ _).comp hφ)
  have hF0 : ∀ r x, 0 ≤ F r x := fun r x => Finset.prod_nonneg fun j _ => (hG0 _).le
  have hFint : ∀ r, ∫ x, F r x ∂μ =
      a ^ ((Finset.Ico j₁ j₂).filter (fun j => j % g = r)).card := by
    intro r
    refine hprod r _ fun j hj => ?_
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    exact ⟨hj₀₁.trans hj.1.1, hj.2⟩
  have hmaps : ∀ j ∈ Finset.Ico j₁ j₂, j % g ∈ Finset.range g :=
    fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  -- pointwise bound
  have hpt : ∀ x, R x ^ (1 / (g : ℝ)) ≤
      (D ^ 3) ^ (1 / (g : ℝ)) * ∏ r ∈ Finset.range g, F r x ^ (1 / (g : ℝ)) := by
    intro x
    have h1 : R x ≤ D ^ 3 * ∏ r ∈ Finset.range g, F r x := by
      have hsplit : ∏ r ∈ Finset.range g, F r x =
          ∏ j ∈ Finset.Ico j₁ j₂, G ((incidenceTorusAction σ)^[h * j] (φ x)) :=
        Finset.prod_fiberwise_of_maps_to hmaps _
      rw [hsplit]
      have hn : ((h * (j₂ - j₁) : ℕ) : ℝ) ≤ m := by exact_mod_cast hup
      have hθm : θ ^ (-(m : ℝ) / 2) * Real.exp (L * (h * (j₂ - j₁) : ℕ)) ≤ 1 := by
        rw [Real.rpow_def_of_pos hθ0, ← Real.exp_add, Real.exp_le_one_iff, hL]
        nlinarith
      have hP0 : 0 ≤ ∏ j ∈ Finset.Ico j₁ j₂, G ((incidenceTorusAction σ)^[h * j] (φ x)) :=
        Finset.prod_nonneg fun j _ => (hG0 _).le
      calc R x ≤ θ ^ (-(m : ℝ) / 2) * (D ^ 3 * (Real.exp (L * (h * (j₂ - j₁) : ℕ)) *
            ∏ j ∈ Finset.Ico j₁ j₂, G ((incidenceTorusAction σ)^[h * j] (φ x)))) :=
          mul_le_mul_of_nonneg_left (hb (φ x)) (by positivity)
        _ = D ^ 3 * ((θ ^ (-(m : ℝ) / 2) * Real.exp (L * (h * (j₂ - j₁) : ℕ))) *
            ∏ j ∈ Finset.Ico j₁ j₂, G ((incidenceTorusAction σ)^[h * j] (φ x))) := by ring
        _ ≤ D ^ 3 * (1 *
            ∏ j ∈ Finset.Ico j₁ j₂, G ((incidenceTorusAction σ)^[h * j] (φ x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθm hP0) (pow_nonneg hD0 3)
        _ = _ := by rw [one_mul]
    have h2 : R x ^ (1 / (g : ℝ)) ≤ (D ^ 3 * ∏ r ∈ Finset.range g, F r x) ^ (1 / (g : ℝ)) :=
      Real.rpow_le_rpow (hR0 x) h1 hp0.le
    rw [Real.mul_rpow (pow_nonneg hD0 3) (Finset.prod_nonneg fun r _ => hF0 r x),
      ← Real.finsetProd_rpow _ _ (fun r _ => hF0 r x)] at h2
    exact h2
  have hhol := lm_holder_classes μ g hg F hFc hF0 (fun r => by rw [hFint r]; exact pow_pos ha _)
  have hcard : ∑ r ∈ Finset.range g, ((Finset.Ico j₁ j₂).filter (fun j => j % g = r)).card =
      j₂ - j₁ :=
    (Finset.card_eq_sum_card_fiberwise (fun j hj => hmaps j hj)).symm.trans (Nat.card_Ico _ _)
  have hprodval : ∏ r ∈ Finset.range g, (∫ x, F r x ∂μ) ^ (1 / (g : ℝ)) =
      a ^ (((j₂ - j₁ : ℕ) : ℝ) * (1 / (g : ℝ))) := by
    rw [← hcard, Nat.cast_sum, Finset.sum_mul, Real.rpow_sum_of_pos ha]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [hFint r, Real.rpow_mul ha.le, Real.rpow_natCast]
  have hint2 : Integrable (fun x => (D ^ 3) ^ (1 / (g : ℝ)) *
      ∏ r ∈ Finset.range g, F r x ^ (1 / (g : ℝ))) μ :=
    ampIntegrable_of_continuous μ (continuous_const.mul (continuous_finsetProd _ fun r _ =>
      (hFc r).rpow_const fun _ => Or.inr hp0.le))
  have hlow' : (m : ℝ) ≤ h * ((j₂ - j₁ : ℕ) : ℝ) + h * ((j₀ : ℝ) + 3) := by
    have : ((m : ℕ) : ℝ) ≤ ((h * (j₂ - j₁) + h * (j₀ + 3) : ℕ) : ℝ) := by exact_mod_cast hlow
    push_cast at this
    linarith
  have hexp := lm_exponent_le hℓ0.le hh0 hg0 hlow'
  calc ∫ x, R x ^ (1 / (g : ℝ)) ∂μ
      ≤ ∫ x, (D ^ 3) ^ (1 / (g : ℝ)) * ∏ r ∈ Finset.range g, F r x ^ (1 / (g : ℝ)) ∂μ :=
        integral_mono (ampIntegrable_of_continuous μ hRpc) hint2 hpt
    _ = (D ^ 3) ^ (1 / (g : ℝ)) * ∫ x, ∏ r ∈ Finset.range g, F r x ^ (1 / (g : ℝ)) ∂μ :=
        integral_const_mul _ _
    _ ≤ (D ^ 3) ^ (1 / (g : ℝ)) * ∏ r ∈ Finset.range g, (∫ x, F r x ∂μ) ^ (1 / (g : ℝ)) :=
        mul_le_mul_of_nonneg_left hhol hD3
    _ = (D ^ 3) ^ (1 / (g : ℝ)) * a ^ (((j₂ - j₁ : ℕ) : ℝ) * (1 / (g : ℝ))) := by
        rw [hprodval]
    _ ≤ (D ^ 3) ^ (1 / (g : ℝ)) * a₀ ^ (((j₂ - j₁ : ℕ) : ℝ) * (1 / (g : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le haa (by positivity)) hD3
    _ = (D ^ 3) ^ (1 / (g : ℝ)) *
          Real.exp (-(-Real.log a₀) * (((j₂ - j₁ : ℕ) : ℝ) * (1 / (g : ℝ)))) := by
        rw [Real.rpow_def_of_pos ha₀0, neg_neg]
    _ ≤ (D ^ 3) ^ (1 / (g : ℝ)) * Real.exp (-Real.log a₀ * ((j₀ : ℝ) + 3) / g +
          -(-Real.log a₀ / (h * g)) * m) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hD3
    _ = (D ^ 3) ^ (1 / (g : ℝ)) * Real.exp (-Real.log a₀ * ((j₀ : ℝ) + 3) / g) *
          Real.exp (-lineRate a₀ h g * m) := by
        rw [Real.exp_add, lineRate, mul_assoc]

/-- Weighted arithmetic-geometric mean interpolation between the moment of order `p ∈ (0,1)` and
the second moment: `∫ f ≤ (A + B) e^{-β/(2-p)}` if `∫ f^p ≤ A e^{-β}` and `∫ f^2 ≤ B`. -/
theorem lm_interpolate {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {f : Y → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h1 : Integrable f μ)
    (hp : Integrable (fun x => f x ^ p) μ) (h2 : Integrable (fun x => f x ^ (2 : ℝ)) μ)
    {A B β : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpA : ∫ x, f x ^ p ∂μ ≤ A * Real.exp (-β)) (h2B : ∫ x, f x ^ (2 : ℝ) ∂μ ≤ B) :
    ∫ x, f x ∂μ ≤ (A + B) * Real.exp (-(β / (2 - p))) := by
  have h2p : 0 < 2 - p := by linarith
  set α : ℝ := 1 / (2 - p) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [hα, div_lt_one h2p]; linarith
  have hα1' : 0 < 1 - α := by linarith
  set c₁ : ℝ := Real.exp ((1 - α) * β) with hc₁
  set c₂ : ℝ := Real.exp (-(α * β)) with hc₂
  have hexp : p * α + 2 * (1 - α) = 1 := by rw [hα]; field_simp; ring
  have hpt : ∀ x, f x ≤ α * (c₁ * f x ^ p) + (1 - α) * (c₂ * f x ^ (2 : ℝ)) := by
    intro x
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hα0.le hα1'.le
      (mul_nonneg (Real.exp_pos ((1 - α) * β)).le (Real.rpow_nonneg (hf0 x) p))
      (mul_nonneg (Real.exp_pos (-(α * β))).le (Real.rpow_nonneg (hf0 x) 2))
      (by ring : α + (1 - α) = 1)
    refine le_trans (le_of_eq ?_) hamgm
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (hf0 x) p),
      Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (hf0 x) 2),
      ← Real.rpow_mul (hf0 x), ← Real.rpow_mul (hf0 x), ← Real.exp_mul, ← Real.exp_mul]
    have he : Real.exp ((1 - α) * β * α) * Real.exp (-(α * β) * (1 - α)) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 2
      ring
    have hsplit := Real.rpow_add' (hf0 x) (show p * α + 2 * (1 - α) ≠ 0 by rw [hexp]; norm_num)
    rw [hexp, Real.rpow_one] at hsplit
    calc f x = (Real.exp ((1 - α) * β * α) * Real.exp (-(α * β) * (1 - α))) *
          (f x ^ (p * α) * f x ^ (2 * (1 - α))) := by rw [he, one_mul]; exact hsplit
      _ = _ := by ring
  have hi1 : Integrable (fun x => α * (c₁ * f x ^ p)) μ := (hp.const_mul c₁).const_mul α
  have hi2 : Integrable (fun x => (1 - α) * (c₂ * f x ^ (2 : ℝ))) μ :=
    (h2.const_mul c₂).const_mul (1 - α)
  have hmono : ∫ x, f x ∂μ ≤
      ∫ x, (α * (c₁ * f x ^ p) + (1 - α) * (c₂ * f x ^ (2 : ℝ))) ∂μ :=
    integral_mono h1 (hi1.add hi2) hpt
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at hmono
  have hc : c₁ * Real.exp (-β) = c₂ := by
    rw [hc₁, hc₂, ← Real.exp_add]
    congr 1
    ring
  have hc₂0 : 0 < c₂ := Real.exp_pos _
  have e1 : α * (c₁ * ∫ x, f x ^ p ∂μ) ≤ α * (A * c₂) := by
    refine mul_le_mul_of_nonneg_left ?_ hα0.le
    calc c₁ * ∫ x, f x ^ p ∂μ ≤ c₁ * (A * Real.exp (-β)) :=
          mul_le_mul_of_nonneg_left hpA (Real.exp_pos _).le
      _ = A * c₂ := by rw [← hc]; ring
  have e2 : (1 - α) * (c₂ * ∫ x, f x ^ (2 : ℝ) ∂μ) ≤ (1 - α) * (c₂ * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2B hc₂0.le) hα1'.le
  have e3 : α * (A * c₂) + (1 - α) * (c₂ * B) ≤ (A + B) * c₂ := by
    nlinarith [mul_nonneg (mul_nonneg hα1'.le hA) hc₂0.le, mul_nonneg (mul_nonneg hα0.le hB) hc₂0.le]
  have e4 : c₂ = Real.exp (-(β / (2 - p))) := by
    rw [hc₂, hα]
    congr 1
    ring
  rw [← e4]
  linarith

/-- The first moment from the moment of order `1/g` and the second moment: rate
`b / (2 - 1/g)`. -/
theorem lm_first_moment (μ : Measure X) [IsProbabilityMeasure μ] (σ : Substitution (Fin d))
    (θ : ℝ) (hθ : 1 < θ) (φ : X → Fin d → FrequencyCircle) (hφ : Continuous φ) (g : ℕ)
    (hg : 1 ≤ g) (b C₃ C : ℝ) (hC₃ : 0 ≤ C₃) (hC : 0 ≤ C)
    (hmom : ∀ n : ℕ, ∫ x, (θ ^ (-(n : ℝ) / 2) *
      frobeniusNorm (additiveFourierProduct σ n (φ x))) ^ (1 / (g : ℝ)) ∂μ ≤
        C₃ * Real.exp (-b * n))
    (hsec : ∀ n : ℕ, ∫ x, frobeniusNorm (additiveFourierProduct σ n (φ x)) ^ 2 ∂μ ≤ C * θ ^ n)
    (n : ℕ) :
    Integrable (fun x => frobeniusNorm (additiveFourierProduct σ n (φ x))) μ ∧
      ∫ x, frobeniusNorm (additiveFourierProduct σ n (φ x)) ∂μ ≤
        (C₃ + C) * θ ^ ((n : ℝ) / 2) * Real.exp (-(b / (2 - 1 / (g : ℝ))) * n) := by
  have hθ0 : 0 < θ := by linarith
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  set B : X → ℝ := fun x => frobeniusNorm (additiveFourierProduct σ n (φ x)) with hB
  have hBc : Continuous B := (ampContinuous_norm σ n).comp hφ
  have hBi : Integrable B μ := ampIntegrable_of_continuous μ hBc
  refine ⟨hBi, ?_⟩
  set R : X → ℝ := fun x => θ ^ (-(n : ℝ) / 2) * B x with hR
  have hR0 : ∀ x, 0 ≤ R x := fun x => mul_nonneg (by positivity) (frobeniusNorm_nonneg _)
  have hRc : Continuous R := continuous_const.mul hBc
  have hBR : ∫ x, B x ∂μ = θ ^ ((n : ℝ) / 2) * ∫ x, R x ∂μ := by
    rw [hR, integral_const_mul, ← mul_assoc, ← Real.rpow_add hθ0,
      show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hR1 : ∫ x, R x ∂μ ≤ (C₃ + C) * Real.exp (-(b / (2 - 1 / (g : ℝ))) * n) := by
    rcases eq_or_lt_of_le hg with hg1 | hg2
    · subst hg1
      have h := hmom n
      simp only [Nat.cast_one, div_one, Real.rpow_one] at h
      have e : -(b / (2 - 1 / ((1 : ℕ) : ℝ))) * n = -b * n := by norm_num
      rw [e]
      calc ∫ x, R x ∂μ ≤ C₃ * Real.exp (-b * n) := h
        _ ≤ (C₃ + C) * Real.exp (-b * n) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · have hp1 : 1 / (g : ℝ) < 1 := by
        rw [div_lt_one hg0]
        exact_mod_cast hg2
      have hsec' : ∫ x, R x ^ (2 : ℝ) ∂μ ≤ C := by
        have e : ∀ x, R x ^ (2 : ℝ) = θ ^ (-(n : ℝ)) * B x ^ 2 := by
          intro x
          rw [Real.rpow_two, hR, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]
          congr 2
          push_cast
          ring
        simp_rw [e]
        rw [integral_const_mul]
        calc θ ^ (-(n : ℝ)) * ∫ x, B x ^ 2 ∂μ ≤ θ ^ (-(n : ℝ)) * (C * θ ^ n) :=
              mul_le_mul_of_nonneg_left (hsec n) (by positivity)
          _ = C := by
              rw [Real.rpow_neg hθ0.le, Real.rpow_natCast]
              field_simp
      have hRp : Integrable (fun x => R x ^ (1 / (g : ℝ))) μ :=
        ampIntegrable_of_continuous μ (hRc.rpow_const fun _ => Or.inr (by positivity))
      have hR2 : Integrable (fun x => R x ^ (2 : ℝ)) μ :=
        ampIntegrable_of_continuous μ (hRc.rpow_const fun _ => Or.inr (by norm_num))
      have h := lm_interpolate μ hR0 (by positivity) hp1 (ampIntegrable_of_continuous μ hRc) hRp
        hR2 hC₃ hC (β := b * n) (by simpa only [neg_mul] using hmom n) hsec'
      refine h.trans (le_of_eq ?_)
      congr 2
      ring
  rw [hBR]
  calc θ ^ ((n : ℝ) / 2) * ∫ x, R x ∂μ ≤
      θ ^ ((n : ℝ) / 2) * ((C₃ + C) * Real.exp (-(b / (2 - 1 / (g : ℝ))) * n)) :=
        mul_le_mul_of_nonneg_left hR1 (by positivity)
    _ = _ := by ring

omit [CompactSpace X] in
/-- Paper: e:subproducts, abstract form. Markov's inequality for the moment of order `1/g` and a
union over the pairs `(i, m)` with `i, m ≤ K`. -/
theorem lm_subproducts_of_pmoment (μ : Measure X) [IsProbabilityMeasure μ]
    (σ : Substitution (Fin d)) (θ : ℝ) (hθ : 1 < θ) (φ : X → Fin d → FrequencyCircle)
    (hφ : Continuous φ) (g : ℕ) (hg : 1 ≤ g) (b γ τ : ℝ) (hbγ : γ / g ≤ b) (hτ : 0 < τ)
    (C₃ : ℝ) (hC₃ : 0 ≤ C₃)
    (hmom : ∀ i m : ℕ, Integrable (fun x => (θ ^ (-(m : ℝ) / 2) *
        frobeniusNorm (additiveFourierProduct σ m
          ((incidenceTorusAction σ)^[i] (φ x)))) ^ (1 / (g : ℝ))) μ ∧
      ∫ x, (θ ^ (-(m : ℝ) / 2) * frobeniusNorm (additiveFourierProduct σ m
          ((incidenceTorusAction σ)^[i] (φ x)))) ^ (1 / (g : ℝ)) ∂μ ≤
        C₃ * Real.exp (-b * m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∃ E : Set X, MeasurableSet E ∧
      μ E ≤ ENNReal.ofReal (C * Real.exp (-(τ / (2 * g)) * K)) ∧
      ∀ x, x ∉ E → ∀ i m : ℕ, i + m ≤ K →
        frobeniusNorm (additiveFourierProduct σ m ((incidenceTorusAction σ)^[i] (φ x))) ≤
          Real.exp (τ * K) * Real.exp ((Real.log θ / 2 - γ) * m) := by
  classical
  have hθ0 : 0 < θ := by linarith
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  set δ : ℝ := τ / (2 * g) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨C₃ * (4 / δ ^ 2 * Real.exp δ), by positivity, fun K _ => ?_⟩
  set S : Finset (ℕ × ℕ) := Finset.range (K + 1) ×ˢ Finset.range (K + 1) with hS
  set f : ℕ → ℕ → X → ℝ := fun i m x =>
    frobeniusNorm (additiveFourierProduct σ m ((incidenceTorusAction σ)^[i] (φ x))) with hf
  set bound : ℕ → ℝ := fun m => Real.exp (τ * K) * Real.exp ((Real.log θ / 2 - γ) * m)
    with hbound
  have hfc : ∀ i m, Continuous (f i m) := fun i m =>
    (ampContinuous_norm σ m).comp ((ampContinuous_action σ i).comp hφ)
  refine ⟨⋃ q ∈ S, {x | bound q.2 < f q.1 q.2 x}, ?_, ?_, ?_⟩
  · exact Finset.measurableSet_biUnion S fun q _ =>
      measurableSet_lt measurable_const (hfc q.1 q.2).measurable
  · have hone : ∀ q ∈ S, μ {x | bound q.2 < f q.1 q.2 x} ≤
        ENNReal.ofReal (C₃ * Real.exp (-(2 * δ) * K)) := by
      intro q _
      obtain ⟨i, m⟩ := q
      set R : X → ℝ := fun x => (θ ^ (-(m : ℝ) / 2) * f i m x) ^ (1 / (g : ℝ)) with hR
      set c : ℝ := Real.exp ((τ * K - γ * m) * (1 / (g : ℝ))) with hc
      have hc0 : 0 < c := Real.exp_pos _
      have hsub : {x | bound m < f i m x} ⊆ {x | c ≤ R x} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        have e1 : θ ^ (-(m : ℝ) / 2) * bound m = Real.exp (τ * K - γ * m) := by
          rw [hbound, Real.rpow_def_of_pos hθ0, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        have e2 : Real.exp (τ * K - γ * m) < θ ^ (-(m : ℝ) / 2) * f i m x := by
          rw [← e1]
          exact mul_lt_mul_of_pos_left hx (by positivity)
        have e3 := Real.rpow_le_rpow (Real.exp_pos _).le e2.le
          (by positivity : (0 : ℝ) ≤ 1 / (g : ℝ))
        rw [← Real.exp_mul] at e3
        exact e3
      obtain ⟨hRi, hRm⟩ := hmom i m
      have hmk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x =>
        Real.rpow_nonneg (mul_nonneg (by positivity) (frobeniusNorm_nonneg _)) _) hRi c
      have hreal : μ.real {x | c ≤ R x} ≤ C₃ * Real.exp (-b * m) / c := by
        rw [le_div_iff₀ hc0]
        have : c * μ.real {x | c ≤ R x} ≤ C₃ * Real.exp (-b * m) := hmk.trans hRm
        linarith
      have hfinal : C₃ * Real.exp (-b * m) / c ≤ C₃ * Real.exp (-(2 * δ) * K) := by
        rw [div_le_iff₀ hc0, mul_assoc, hc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₃
        have e : -(2 * δ) * K + (τ * K - γ * m) * (1 / (g : ℝ)) = -(γ / g) * m := by
          rw [hδ]
          field_simp
          ring
        rw [e]
        have := mul_le_mul_of_nonneg_right hbγ (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
        linarith
      calc μ {x | bound m < f i m x} ≤ μ {x | c ≤ R x} := measure_mono hsub
        _ = ENNReal.ofReal (μ.real {x | c ≤ R x}) := (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (C₃ * Real.exp (-(2 * δ) * K)) :=
          ENNReal.ofReal_le_ofReal (hreal.trans hfinal)
    have hy : δ * (K + 1) / 2 ≤ Real.exp (δ * (K + 1) / 2) := by
      linarith [Real.add_one_le_exp (δ * (K + 1) / 2)]
    have hy2 : (δ * (K + 1) / 2) ^ 2 ≤ Real.exp (δ * (K + 1)) := by
      have e : Real.exp (δ * (K + 1)) = Real.exp (δ * (K + 1) / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [e]
      exact pow_le_pow_left₀ (by positivity) hy 2
    have hK2 : ((K : ℝ) + 1) ^ 2 ≤ 4 / δ ^ 2 * Real.exp (δ * (K + 1)) := by
      have e : ((K : ℝ) + 1) ^ 2 = 4 / δ ^ 2 * (δ * (K + 1) / 2) ^ 2 := by
        field_simp
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hy2 (by positivity)
    have hexp : Real.exp (δ * K) * Real.exp (-(2 * δ) * K) = Real.exp (-δ * K) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc μ (⋃ q ∈ S, {x | bound q.2 < f q.1 q.2 x})
        ≤ ∑ q ∈ S, μ {x | bound q.2 < f q.1 q.2 x} := measure_biUnion_finset_le S _
      _ ≤ ∑ q ∈ S, ENNReal.ofReal (C₃ * Real.exp (-(2 * δ) * K)) := Finset.sum_le_sum hone
      _ = ENNReal.ofReal ((((K + 1) * (K + 1) : ℕ) : ℝ) * (C₃ * Real.exp (-(2 * δ) * K))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hS, Finset.card_product, Finset.card_range,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (C₃ * (4 / δ ^ 2 * Real.exp δ) * Real.exp (-δ * K)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          push_cast
          calc ((K : ℝ) + 1) * ((K : ℝ) + 1) * (C₃ * Real.exp (-(2 * δ) * K))
              = C₃ * (((K : ℝ) + 1) ^ 2 * Real.exp (-(2 * δ) * K)) := by ring
            _ ≤ C₃ * (4 / δ ^ 2 * Real.exp (δ * (K + 1)) * Real.exp (-(2 * δ) * K)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hK2 (Real.exp_pos _).le) hC₃
            _ = C₃ * (4 / δ ^ 2 * Real.exp δ) * (Real.exp (δ * K) * Real.exp (-(2 * δ) * K)) := by
              rw [show δ * ((K : ℝ) + 1) = δ + δ * K by ring, Real.exp_add]
              ring
            _ = _ := by rw [hexp]
  · intro x hx i m him
    by_contra hlt
    exact hx (Set.mem_iUnion₂.mpr ⟨(i, m), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, not_le.mp hlt⟩)

end Abstract

/-- A spacing `g` with `θ^{hg} > 1 + C/c` exists (e:torus-amplification, e:line). -/
theorem lm_exists_spacing {θ : ℝ} (hθ : 1 < θ) {h : ℕ} (hh : 1 ≤ h) (v : Fin d → ℝ)
    (Γ : Finset (Fin d → ℤ)) (hne : ∀ k ∈ Γ, k ≠ 0 → (∑ i, (k i : ℝ) * v i) ≠ 0) :
    ∃ g : ℕ, 1 ≤ g ∧ Supplements.MajorantSpacing θ h g v Γ := by
  classical
  set S : ℝ := ∑ k ∈ Γ, |∑ i, (k i : ℝ) * v i| with hS
  set T : ℝ := ∑ k ∈ Γ.filter (fun k => k ≠ 0), S / |∑ i, (k i : ℝ) * v i| with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΘ : 1 < θ ^ h := one_lt_pow₀ hθ (by omega)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 + T) hΘ
  refine ⟨n + 1, by omega, fun k hk k' hk' hk'0 => ?_⟩
  have hpos : 0 < |∑ i, (k' i : ℝ) * v i| := abs_pos.mpr (hne k' hk' hk'0)
  have h1 : |∑ i, (k i : ℝ) * v i| ≤ S :=
    Finset.single_le_sum (f := fun k : Fin d → ℤ => |∑ i, (k i : ℝ) * v i|)
      (fun _ _ => abs_nonneg _) hk
  have h2 : S / |∑ i, (k' i : ℝ) * v i| ≤ T :=
    Finset.single_le_sum (f := fun k : Fin d → ℤ => S / |∑ i, (k i : ℝ) * v i|)
      (fun _ _ => div_nonneg hS0 (abs_nonneg _)) (Finset.mem_filter.mpr ⟨hk', hk'0⟩)
  have h3 : (θ ^ h) ^ n ≤ θ ^ (h * (n + 1)) := by
    rw [pow_mul]
    exact pow_le_pow_right₀ hΘ.le (by omega)
  have h4 : S / |∑ i, (k' i : ℝ) * v i| < θ ^ (h * (n + 1)) - 1 := by linarith
  rw [div_lt_iff₀ hpos] at h4
  linarith

/-! ## The statements -/

/-- Paper: e:line-pmoment. -/
theorem linePMomentStatement_holds : LinePMomentStatement := by
  intro d σ θ hprim hθ hirr h hh G Γ coeff a₀ hmaj v hv hev g hg hsp u hu
  obtain ⟨hGexp, hG0, hGB, ha₀, ha₁⟩ := hmaj
  have hGc := lm_majorant_continuous hGexp
  obtain ⟨j₀, hprod⟩ := lm_line_product σ θ hprim hθ hirr h hh G Γ coeff hGexp v hv hev g hg
    hsp u hu
  exact lm_pmoment_of_products circleHaar σ θ hθ.1 h hh G hGc hG0 hGB _ a₀
    (lm_integral_pos (letterTorusHaar d) hGc hG0) ha₀ ha₁ (fun t k => u k • t)
    (continuous_pi fun k => continuous_id.nsmul _) g hg j₀ hprod

/-- The constants of e:line are positive and compatible. -/
theorem lm_line_constants {θ a₀ : ℝ} (hθ : 1 < θ) (ha₀ : 0 < a₀) (ha₁ : a₀ < 1) {h g : ℕ}
    (hh : 1 ≤ h) (hg : 1 ≤ g) :
    0 < lineRate a₀ h g ∧ 0 < lineGamma θ a₀ h ∧ 0 < lineTau θ a₀ h ∧
      0 < lineDelta0 θ a₀ h g ∧ lineGamma θ a₀ h / g ≤ lineRate a₀ h g := by
  have hℓ0 : 0 < -Real.log a₀ := neg_pos.mpr (Real.log_neg ha₀ ha₁)
  have hlθ : 0 < Real.log θ := Real.log_pos hθ
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hγ : 0 < lineGamma θ a₀ h := lt_min (by positivity) (by positivity)
  refine ⟨by unfold lineRate; positivity, hγ, by unfold lineTau; positivity,
    by unfold lineDelta0 lineTau; positivity, ?_⟩
  have h1 : lineGamma θ a₀ h / g ≤ (-Real.log a₀ / (2 * h)) / g :=
    div_le_div_of_nonneg_right (min_le_left _ _) hg0.le
  have h2 : (-Real.log a₀ / (2 * h)) / g = lineRate a₀ h g / 2 := by
    unfold lineRate
    field_simp
  have h3 : 0 < lineRate a₀ h g := by unfold lineRate; positivity
  linarith

/-- Paper: e:subproducts. -/
theorem lineSubproductsExplicitStatement_holds : LineSubproductsExplicitStatement := by
  intro d σ θ hprim hθ hirr h hh G Γ coeff a₀ hmaj v hv hev g hg hsp u hu
  have ha₀ : 0 < a₀ := lt_of_lt_of_le
    (lm_integral_pos (letterTorusHaar d) (lm_majorant_continuous hmaj.1) hmaj.2.1) hmaj.2.2.2.1
  obtain ⟨-, -, hτ, -, hbγ⟩ := lm_line_constants hθ.1 ha₀ hmaj.2.2.2.2 hh hg
  obtain ⟨C₃, hC₃, hmom⟩ := linePMomentStatement_holds σ θ hprim hθ hirr h hh G Γ coeff a₀ hmaj
    v hv hev g hg hsp u hu
  exact lm_subproducts_of_pmoment circleHaar σ θ hθ.1 (fun t k => u k • t)
    (continuous_pi fun k => continuous_id.nsmul _) g hg (lineRate a₀ h g) (lineGamma θ a₀ h)
    (lineTau θ a₀ h) hbγ hτ C₃ hC₃ hmom

/-- Paper: e:line. -/
theorem lineStatement_holds : LineStatement := by
  intro d σ θ hprim hθ hirr h hh G Γ coeff a₀ hmaj u hu
  obtain ⟨hθ1, v, hv, hev⟩ := hθ
  have ha₀ : 0 < a₀ := lt_of_lt_of_le
    (lm_integral_pos (letterTorusHaar d) (lm_majorant_continuous hmaj.1) hmaj.2.1) hmaj.2.2.2.1
  obtain ⟨g, hg, hsp⟩ := lm_exists_spacing hθ1 hh v Γ
    (fun k _ hk => ampIntRow_dot_ne_zero σ hirr θ v hv hev k hk)
  obtain ⟨hb, -, -, -, -⟩ := lm_line_constants hθ1 ha₀ hmaj.2.2.2.2 hh hg
  have hθ : IsPositivePerronValue σ θ := ⟨hθ1, v, hv, hev⟩
  obtain ⟨C₃, hC₃, hmom⟩ := linePMomentStatement_holds σ θ hprim hθ hirr h hh G Γ coeff a₀ hmaj
    v hv hev g hg hsp u hu
  obtain ⟨C, hC, hpar⟩ := perron_fourier_second_moments σ θ hθ
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hg2 : 0 < 2 - 1 / (g : ℝ) := by
    have : 1 / (g : ℝ) ≤ 1 := by rw [div_le_one hg0]; exact_mod_cast hg
    linarith
  refine ⟨g, hg, ⟨C₃, hC₃, hmom⟩, ⟨C₃ + C, lineRate a₀ h g / (2 - 1 / (g : ℝ)), by positivity,
    by positivity, fun n => ?_⟩,
    lineSubproductsExplicitStatement_holds σ θ hprim hθ hirr h hh G Γ coeff a₀ hmaj v hv hev g hg
      hsp u hu⟩
  exact lm_first_moment circleHaar σ θ hθ1 (fun t k => u k • t)
    (continuous_pi fun k => continuous_id.nsmul _) g hg (lineRate a₀ h g) C₃ C hC₃ hC
    (fun n => (hmom 0 n).2) (fun n => (hpar n).2.1 u hu) n

/-- Paper: e:torus-amplification with the explicit saving e:explicit-torus. -/
theorem torusAmplificationStatement_holds : TorusAmplificationStatement := by
  intro d σ θ hprim hθ hirr h hh G Γ coeff a₀ hmaj v hv hev gT hgT hsp
  obtain ⟨hGexp, hG0, hGB, ha₀, ha₁⟩ := hmaj
  have hGc := lm_majorant_continuous hGexp
  have ha := lm_integral_pos (letterTorusHaar d) hGc hG0
  obtain ⟨C₃, hC₃, hmom⟩ := lm_pmoment_of_products (letterTorusHaar d) σ θ hθ.1 h hh G hGc hG0
    hGB _ a₀ ha ha₀ ha₁ id continuous_id gT hgT 0
    (fun r J hJ => lm_torus_product σ θ hθ hirr h hh G Γ coeff hGexp v hv hev gT hgT hsp r J
      (fun j hj => (hJ j hj).2))
  obtain ⟨C, hC, hpar⟩ := perron_fourier_second_moments σ θ hθ
  refine ⟨C₃ + C, by positivity, fun n => ?_⟩
  have H := lm_first_moment (letterTorusHaar d) σ θ hθ.1 id continuous_id gT hgT
    (lineRate a₀ h gT) C₃ C hC₃ hC (fun n => (hmom 0 n).2) (fun n => (hpar n).1) n
  have hg0 : (0 : ℝ) < gT := by exact_mod_cast hgT
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hg1 : (0 : ℝ) < 2 * gT - 1 := by
    have : (1 : ℝ) ≤ gT := by exact_mod_cast hgT
    linarith
  have e : lineRate a₀ h gT / (2 - 1 / (gT : ℝ)) = torusSaving a₀ h gT := by
    unfold lineRate torusSaving
    field_simp
  rw [e] at H
  exact H

end GelfondSarnak.SpectralWords
