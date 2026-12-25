import GelfondSarnak.SpectralGap.GapFamH2

/-!
# The transfer step and the overlap bound for `H_n`

Paper: e:invariant, e:overlap-lemma. `H_{n+1} = θ⁻¹ P(B H_n B^*)` exactly, and
`∫ √tr(H_n K_l) ≥ θ^{-(n+l)/2} ∫ ‖B_{n+l}‖_F`, by concavity of the square root on the finite
inverse fibres of `M^n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Filter Topology Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

variable {d : ℕ} (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ) (hd : 2 ≤ d)

theorem gapFib_congr_mat {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A A' : Matrix (Fin d) (Fin d) ℤ} (h : A = A') (hA : A.det ≠ 0) (hA' : A'.det ≠ 0)
    (f : GapT d → W) (w : GapT d) : gapFib A hA f w = gapFib A' hA' f w := by
  subst h; rfl

theorem gapFib_congr_fib {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Matrix (Fin d) (Fin d) ℤ} {hA : A.det ≠ 0} {f g : GapT d → W} {w : GapT d}
    (h : ∀ k ∈ gapKer A hA, f (gapSec A w + k) = g (gapSec A w + k)) :
    gapFib A hA f w = gapFib A hA g w := by
  unfold gapFib; congr 1; exact Finset.sum_congr rfl h

theorem gap_fib_point {n : ℕ} {w : GapT d} {k : GapT d}
    (hk : k ∈ gapKer (gapM σ ^ n) (gap_det_pow_ne_zero σ hirr hd n)) :
    (incidenceTorusAction σ)^[n] (gapSec (gapM σ ^ n) w + k) = w := by
  rw [← integerTorusHom_gapM_pow, map_add, integerTorusHom_gapSec _
    (gap_det_pow_ne_zero σ hirr hd n), mem_gapKer.1 hk, add_zero]

theorem gapCH_zero_eq (θ : ℝ) (n : ℕ) (z : GapT d) :
    gapCH σ hirr hd θ n 0 0 z = (θ ^ n)⁻¹ • gapPn σ hirr hd n
      (fun u => additiveFourierProduct σ n u * (additiveFourierProduct σ n u)ᴴ) z := by
  simp [gapCH, gapXH, gapTay_zero]

theorem gapFib_conj_succ (n : ℕ) (v : GapT d) :
    gapPn σ hirr hd n (fun u => additiveFourierProduct σ (n + 1) u *
        (additiveFourierProduct σ (n + 1) u)ᴴ) v =
      additiveFourierProduct σ 1 v * gapPn σ hirr hd n (fun u => additiveFourierProduct σ n u *
        (additiveFourierProduct σ n u)ᴴ) v * (additiveFourierProduct σ 1 v)ᴴ := by
  unfold gapPn gapFib
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro k hk
  dsimp only
  rw [additiveFourierProduct_add σ n 1, gap_fib_point σ hirr hd hk, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Paper: e:invariant. One more level is the transfer of `H_n`. -/
theorem gapCH_succ (θ : ℝ) (n : ℕ) (w : GapT d) :
    gapCH σ hirr hd θ (n + 1) 0 0 w = θ⁻¹ • gapPn σ hirr hd 1
      (fun v => additiveFourierProduct σ 1 v * gapCH σ hirr hd θ n 0 0 v *
        (additiveFourierProduct σ 1 v)ᴴ) w := by
  rw [gapCH_zero_eq]
  have hpow : gapM σ ^ (n + 1) = gapM σ * gapM σ ^ n := pow_succ' _ _
  have hM : (gapM σ).det ≠ 0 := gap_det_ne_zero σ hirr hd
  have e1 : gapPn σ hirr hd (n + 1) (fun u => additiveFourierProduct σ (n + 1) u *
      (additiveFourierProduct σ (n + 1) u)ᴴ) w =
      gapFib (gapM σ) hM (fun v => additiveFourierProduct σ 1 v * gapPn σ hirr hd n
        (fun u => additiveFourierProduct σ n u * (additiveFourierProduct σ n u)ᴴ) v *
        (additiveFourierProduct σ 1 v)ᴴ) w := by
    unfold gapPn
    rw [gapFib_congr_mat hpow _ (hpow ▸ gap_det_pow_ne_zero σ hirr hd (n + 1)),
      gapFib_mul _ _ hM (gap_det_pow_ne_zero σ hirr hd n)]
    congr 1; funext v
    exact gapFib_conj_succ σ hirr hd n v
  rw [e1]
  have e2 : gapPn σ hirr hd 1 (fun v => additiveFourierProduct σ 1 v *
      gapCH σ hirr hd θ n 0 0 v * (additiveFourierProduct σ 1 v)ᴴ) w =
      (θ ^ n)⁻¹ • gapFib (gapM σ) hM (fun v => additiveFourierProduct σ 1 v * gapPn σ hirr hd n
        (fun u => additiveFourierProduct σ n u * (additiveFourierProduct σ n u)ᴴ) v *
        (additiveFourierProduct σ 1 v)ᴴ) w := by
    unfold gapPn
    rw [gapFib_congr_mat (pow_one (gapM σ)) _ hM, ← gapFib_smul]
    congr 1; funext v
    rw [gapCH_zero_eq]
    simp [Matrix.mul_smul, Matrix.smul_mul, gapPn]
  rw [e2, smul_smul, pow_succ, mul_inv]
  congr 1; ring

/-- The kernels `K_l`. -/
def gapKl (θ : ℝ) (l : ℕ) (w : GapT d) : Matrix (Fin d) (Fin d) ℂ :=
  (θ ^ l)⁻¹ • ((additiveFourierProduct σ l w)ᴴ * additiveFourierProduct σ l w)

theorem gapCH_overlap_trace (θ : ℝ) (n l : ℕ) (w : GapT d) :
    (Matrix.trace (gapCH σ hirr hd θ n 0 0 w * gapKl σ θ l w)).re =
      (θ ^ n)⁻¹ * (θ ^ l)⁻¹ *
        gapPn σ hirr hd n (fun u => gapF2 (additiveFourierProduct σ (n + l) u)) w := by
  let ℓ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X => (Matrix.trace (X * gapKl σ θ l w)).re
      map_add' := fun X Y => by simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c X => by simp [Matrix.smul_mul, Matrix.trace_smul] }
  rw [gapCH_zero_eq, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, mul_assoc]
  congr 1
  have h := gapFib_linear (gapM σ ^ n) (gap_det_pow_ne_zero σ hirr hd n) ℓ
    (fun u => additiveFourierProduct σ n u * (additiveFourierProduct σ n u)ᴴ) w
  change (Matrix.trace (gapPn σ hirr hd n _ w * gapKl σ θ l w)).re = _
  unfold gapPn
  rw [show (Matrix.trace (gapFib (gapM σ ^ n) (gap_det_pow_ne_zero σ hirr hd n)
      (fun u => additiveFourierProduct σ n u * (additiveFourierProduct σ n u)ᴴ) w *
      gapKl σ θ l w)).re = ℓ (gapFib _ _ _ w) from rfl, h, ← smul_eq_mul, ← gapFib_smul]
  apply gapFib_congr_fib
  intro k hk
  simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk, gapKl, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
    additiveFourierProduct_add σ n l, gap_fib_point σ hirr hd hk, ← gapF2_eq_trace,
    Matrix.conjTranspose_mul]
  congr 2
  generalize additiveFourierProduct σ n (gapSec (gapM σ ^ n) w + k) = P
  generalize additiveFourierProduct σ l w = Q
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem gap_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (N : ℕ) : Real.sqrt (x ^ N) = Real.sqrt x ^ N := by
  rw [show x ^ N = (Real.sqrt x ^ N) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx],
    Real.sqrt_sq (by positivity)]

theorem gap_rpow_half {x : ℝ} (hx : 0 ≤ x) (N : ℕ) : x ^ ((N : ℝ) / 2) = Real.sqrt x ^ N := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf

theorem continuous_gapF2_product (N : ℕ) :
    Continuous fun u : GapT d => gapF2 (additiveFourierProduct σ N u) := by
  have := continuous_gapF2_gapTay σ N (gapVelH σ N) 0
  simpa [gapTay_zero] using this

theorem gap_bound_gapF2_product (N : ℕ) :
    ∃ M0, ∀ u : GapT d, gapF2 (additiveFourierProduct σ N u) ≤ M0 := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_gapF2_product σ N).continuousOn
  exact ⟨_, fun u => hx (Set.mem_univ u)⟩

/-- Paper: e:overlap-lemma. `∫ √tr(H_n K_l) ≥ 1` when the finite gap fails at every length. -/
theorem gapCH_overlap (θ : ℝ) (hθ : 1 < θ)
    (hgap : ∀ h : ℕ, θ ^ ((h : ℝ) / 2) ≤
      ∫ z, frobeniusNorm (additiveFourierProduct σ h z) ∂letterTorusHaar d) (n l : ℕ) :
    (∀ w, 0 ≤ (Matrix.trace (gapCH σ hirr hd θ n 0 0 w * gapKl σ θ l w)).re) ∧
    Integrable (fun w => Real.sqrt (Matrix.trace (gapCH σ hirr hd θ n 0 0 w *
      gapKl σ θ l w)).re) (letterTorusHaar d) ∧
    1 ≤ ∫ w, Real.sqrt (Matrix.trace (gapCH σ hirr hd θ n 0 0 w * gapKl σ θ l w)).re
      ∂letterTorusHaar d := by
  have hθ0 : 0 < θ := by linarith
  set c : ℝ := (θ ^ n)⁻¹ * (θ ^ l)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  set A := gapM σ ^ n
  have hA : A.det ≠ 0 := gap_det_pow_ne_zero σ hirr hd n
  set F : GapT d → ℝ := fun u => gapF2 (additiveFourierProduct σ (n + l) u)
  have hFc : Continuous F := continuous_gapF2_product σ (n + l)
  have hq : ∀ w, (Matrix.trace (gapCH σ hirr hd θ n 0 0 w * gapKl σ θ l w)).re =
      c * gapFib A hA F w := fun w => gapCH_overlap_trace σ hirr hd θ n l w
  have hqnn : ∀ w, 0 ≤ c * gapFib A hA F w := fun w =>
    mul_nonneg hc0.le (gapFib_nonneg _ _ (fun u => gapF2_nonneg _) w)
  refine ⟨fun w => hq w ▸ hqnn w, ?_⟩
  simp_rw [hq]
  obtain ⟨M0, hM0⟩ := gap_bound_gapF2_product σ (n + l)
  have hmeas : StronglyMeasurable fun w => Real.sqrt (c * gapFib A hA F w) :=
    (Real.continuous_sqrt.comp_stronglyMeasurable
      ((stronglyMeasurable_gapFib A hA hFc.stronglyMeasurable).const_mul c))
  have hint : Integrable (fun w => Real.sqrt (c * gapFib A hA F w)) (letterTorusHaar d) :=
    gap_integrable_of_le hmeas.aestronglyMeasurable (c := Real.sqrt (c * M0)) fun w => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (gapFib_le_sup _ _ hM0 w) hc0.le)
  refine ⟨hint, ?_⟩
  set G : GapT d → ℝ := fun u => frobeniusNorm (additiveFourierProduct σ (n + l) u)
  have hGc : Continuous G := by
    have : G = fun u => Real.sqrt (F u) := funext fun u => frobeniusNorm_eq_sqrt_gapF2 _
    rw [this]; exact Real.continuous_sqrt.comp hFc
  have hpt : ∀ w, Real.sqrt c * gapFib A hA G w ≤ Real.sqrt (c * gapFib A hA F w) := by
    intro w
    rw [Real.sqrt_mul hc0.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    simp only [gapFib, smul_eq_mul, G, frobeniusNorm_eq_sqrt_gapF2]
    exact gap_sqrt_avg _ ⟨0, mem_gapKer.2 (map_zero _)⟩ _ fun t _ => gapF2_nonneg _
  have hGi : Integrable (fun w => Real.sqrt c * gapFib A hA G w) (letterTorusHaar d) := by
    refine Integrable.const_mul ?_ _
    obtain ⟨M1, hM1⟩ : ∃ M1, ∀ u, G u ≤ M1 := by
      obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hGc.continuousOn
      exact ⟨_, fun u => hx (Set.mem_univ u)⟩
    refine gap_integrable_of_le (stronglyMeasurable_gapFib A hA
      hGc.stronglyMeasurable).aestronglyMeasurable (c := M1) fun w => ?_
    rw [abs_of_nonneg (gapFib_nonneg (f := G) _ _ (fun u => by
      simp only [G, frobeniusNorm_eq_sqrt_gapF2]; exact Real.sqrt_nonneg _) w)]
    exact gapFib_le_sup _ _ hM1 w
  calc (1 : ℝ) = Real.sqrt c * θ ^ (((n + l : ℕ) : ℝ) / 2) := by
        rw [gap_rpow_half hθ0.le, hc, ← mul_inv, ← pow_add, Real.sqrt_inv,
          gap_sqrt_pow hθ0.le, inv_mul_cancel₀ (by positivity)]
    _ ≤ Real.sqrt c * ∫ u, G u ∂letterTorusHaar d :=
        mul_le_mul_of_nonneg_left (hgap (n + l)) (Real.sqrt_nonneg _)
    _ = ∫ w, Real.sqrt c * gapFib A hA G w ∂letterTorusHaar d := by
        rw [integral_const_mul, integral_gapFib A hA hGc.stronglyMeasurable
          (gap_integrable_cont hGc)]
    _ ≤ _ := integral_mono hGi hint hpt

end GelfondSarnak.Spectral
