import GelfondSarnak.SpectralGap.GapAsm4
import GelfondSarnak.SpectralGap.GapAsm5
import GelfondSarnak.SpectralGap.GapFld
import GelfondSarnak.SpectralGap.GapGen
import GelfondSarnak.SpectralGap.GapHS
import GelfondSarnak.SpectralGap.GapOut
import GelfondSarnak.SpectralGap.GapInp
import GelfondSarnak.SpectralGap.OpMain

/-!
# The finite spectral gap from the finite periodic test

Paper: e:period-test. If the finite gap fails at every length, the overlap lemma gives
positive fields `H, K` with `tr(K(M^N z) B_N H B_N^*) = c θ^N` almost everywhere, with Gram
expansions along unstable and stable leaves. At a generic point near the periodic point `z*`
the transfer operator of the test then has constant output `Σ_j ‖O L^n φ_j‖² = c`, which the
operator lemma forbids.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate

section GapMainAux

variable {d : ℕ}

theorem gap_frob_one (hd : 2 ≤ d) : 1 ≤ frobeniusNorm (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h : ∑ i : Fin d, ∑ j : Fin d, ‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ ^ 2 = d := by
    have h1 : ∀ i : Fin d, ∑ j : Fin d, ‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ ^ 2 = 1 := by
      intro i
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    simp [h1]
  rw [frobeniusNorm, h, Real.one_le_sqrt]
  exact_mod_cast (by omega : 1 ≤ d)

theorem gap_hgap_of_not (hd : 2 ≤ d) (σ : Substitution (Fin d)) (θ : ℝ)
    (hfail : ¬ FiniteGap σ θ) :
    ∀ h : ℕ, θ ^ ((h : ℝ) / 2) ≤
      ∫ z, frobeniusNorm (additiveFourierProduct σ h z) ∂letterTorusHaar d := by
  intro h
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · simp only [CharP.cast_eq_zero, zero_div, Real.rpow_zero, additiveFourierProduct_zero,
      integral_const, smul_eq_mul]
    simpa using gap_frob_one hd
  · by_contra hlt
    exact hfail ⟨h, hpos, lt_of_not_ge hlt⟩

variable (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ)

theorem gapRn_zero (y : Fin d → ℝ) : gapRn σ hirr 0 y y = y := by
  apply gapOfReal_injective
  apply gap_eq_of_xi hirr
  intro α
  rw [gapXi_gapRn]
  split_ifs <;> simp

end GapMainAux

/-- Paper: e:period-test. The finite periodic test implies a finite spectral gap. -/
theorem finiteGap_of_periodTest {d : ℕ} (hd : 2 ≤ d) (σ : Substitution (Fin d)) (θ : ℝ)
    (hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hhyp : HyperbolicIncidence σ) (q : ℕ) (hq : 1 ≤ q) (z : Fin d → FrequencyCircle)
    (hz : (incidenceTorusAction σ)^[q] z = z) (htest : PeriodTest σ θ q z) : FiniteGap σ θ := by
  classical
  have _hprim := hprim
  by_contra hfail
  have hθ1 : 1 < θ := hθ.1
  have hθ0 : 0 < θ := by linarith
  have hgap := gap_hgap_of_not hd σ θ hfail
  obtain ⟨GH, GK, c, hc, hPH, hDH, hIH, hPK, hDK, hIK, hae⟩ := gap_fields hd σ θ hθ hirr hhyp hgap
  obtain ⟨J, r, Bop, L, D, hJ, hr, hDL, hL3, hPsi⟩ :=
    gap_operator_data σ hirr hhyp θ hθ1 q hq z htest
  obtain ⟨Cξ, hCξ, hξ⟩ := gap_xi_bound σ hirr
  set M := incidenceTorusAction σ
  set Good : GapT d → Prop := fun w => GapConv GH w ∧ ∀ N : ℕ, GapConv GK (M^[N] w) ∧
    (Matrix.trace (gapLimC GK 0 0 (M^[N] w) * additiveFourierProduct σ N w * gapLimC GH 0 0 w *
      (additiveFourierProduct σ N w)ᴴ)).re = c * θ ^ N
  have hBad : letterTorusHaar d {w | ¬ Good w} = 0 := ae_iff.1 hae
  have hA : ∀ n : ℕ, IsUnit (r • gapAn σ hirr (q * n)) := fun n => by
    have hu := gapAn_isUnit σ hirr hd (q * n)
    rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
    rw [Matrix.det_smul]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 hr.ne')).mul hu
  obtain ⟨y, hy, hgood⟩ := gap_generic z (fun n => r • gapAn σ hirr (q * n)) hA
    (fun _ => {w | ¬ Good w}) (fun _ => hBad) (1 / (2 * Cξ)) (by positivity)
  have hgood' : ∀ n : ℕ, Good (z + gapPi (r • gapRn σ hirr (q * n) y y)) := by
    intro n
    have := hgood n
    simp only [Set.mem_ofPred_eq, not_not] at this
    rwa [Matrix.smul_mulVec, gapAn_mulVec] at this
  -- the coordinates of `y`
  have hyb : ∀ α : GapRoot σ, ‖gapXi hirr α (gapOfReal y)‖ ≤ 1 / 2 := by
    intro α
    have := hξ α y (1 / (2 * Cξ)) (by positivity) fun i => (hy i).le
    calc ‖gapXi hirr α (gapOfReal y)‖ ≤ Cξ * (1 / (2 * Cξ)) := this
      _ = 1 / 2 := by field_simp
  set t0 : GapS σ → ℂ := fun α => gapXi hirr α.1 (gapOfReal y)
  set x0 : GapU σ → ℂ := fun α => gapXi hirr α.1 (gapOfReal y)
  have ht0 : ∀ α, ‖t0 α‖ < 1 := fun α => (hyb α.1).trans_lt (by norm_num)
  have hx0 : ∀ α, ‖x0 α‖ < 1 := fun α => (hyb α.1).trans_lt (by norm_num)
  have hsv : ∀ α, ‖gapSv σ q α‖ ≤ 1 := fun α => (norm_gapSv_lt σ q hq α).le
  have huv : ∀ α, ‖gapUv σ q α‖ ≤ 1 := fun α => (norm_gapUv_lt σ q hq α).le
  -- the base point
  set z0 := z + gapPi (r • y)
  have hz0 : Good z0 := by
    have := hgood' 0
    rwa [Nat.mul_zero, gapRn_zero] at this
  have hz0H : GapConv GH z0 := hz0.1
  have hz0K : GapConv GK z0 := by simpa using (hz0.2 0).1
  -- Gram factors, inputs and output
  obtain ⟨AH, hAHs, hAH⟩ := gap_gram_H σ hirr hhyp hPH hDH hIH hz0H r y
  obtain ⟨DK, hDKs, hDKid⟩ := gap_gram_K σ hirr hd hPK hDK hIK hz0K r y
  obtain ⟨hv, -, hv_sum, hv_eval⟩ := gap_input AH hAHs J⁻¹ t0
  obtain ⟨O, hO⟩ := gap_output DK hDKs x0 hx0 J
  have hJd : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).1 hJ
  refine D.no_constant_output O (fun ι => gapTensor (gapTau t0) (hv ι)) hv_sum c hc
    fun n _ => ?_
  rw [hDL]
  -- the data at level `n`
  set R := gapRn σ hirr (q * n) y y
  set wn := z + gapPi (r • R)
  set s : ℝ := gapSθ θ q ^ n
  set W : Matrix (Fin d) (Fin d) ℂ := (s : ℂ) • additiveFourierProduct σ (q * n) wn
  set Xn : GapU σ → ℂ := fun α => gapUv σ q α ^ n * x0 α
  set Tn : GapS σ → ℂ := fun α => gapSv σ q α ^ n * t0 α
  have hXn : Xn = fun α : GapU σ => ((α.1 : ℂ) ^ (q * n))⁻¹ * gapXi hirr α.1 (gapOfReal y) := by
    funext α; simp only [Xn, x0, gapUv, inv_pow, ← pow_mul]
  have hTn : Tn = fun α : GapS σ => (α.1 : ℂ) ^ (q * n) * gapXi hirr α.1 (gapOfReal y) := by
    funext α; simp only [Tn, t0, gapSv, ← pow_mul]
  have hXb : ∀ α, ‖Xn α‖ ≤ 1 := fun α => by
    simp only [Xn, norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (huv α)) (norm_nonneg _) (hx0 α).le
  have hTb : ∀ α, ‖Tn α‖ < 1 := fun α => by
    simp only [Tn, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hsv α))) (ht0 α)
  set a : Fin d → GapL2 ((GapU σ → ℕ) × Fin d) := fun k => ∑' e, gapMono Xn e • AH e k
  set Dv : Fin d → GapL2 ((GapS σ → ℕ) × Fin d) := fun i => ∑' e, gapMono Tn e • DK e i
  -- the fields at `w_n` and `M^{qn} w_n`
  have hwn : z0 + gapPi (r • R - r • y) = wn := by
    simp only [z0, wn, gapPi_sub, gapPi_add]
    abel
  have hMwn : z0 + gapPi (r • (gapRealIncidence σ ^ (q * n) *ᵥ R) - r • y) = M^[q * n] wn := by
    rw [gap_iterate_near_periodic σ q n z hz, Matrix.mulVec_smul]
    simp only [z0, gapPi_sub, gapPi_add]
    abel
  have hH : ∀ i i', HasSum (fun ι => a i ι * conj (a i' ι)) (gapLimC GH 0 0 wn i i') := by
    intro i i'
    have := hAH (q * n) (fun α => by have := hXb α; rwa [hXn] at this) i i'
    rw [hwn, ← hXn] at this
    exact this
  have hK : ∀ i i', HasSum (fun ι => conj (Dv i ι) * Dv i' ι)
      (gapLimC GK 0 0 (M^[q * n] wn) i i') := by
    intro i i'
    have := hDKid (q * n) (fun α => by have := (hTb α).le; rwa [hTn] at this) i i'
    rw [hMwn, ← hTn] at this
    exact this
  -- the output of one input vector
  have hterm : ∀ ι, O ((L ^ n) (gapTensor (gapTau t0) (hv ι))) =
      ∑ i, (∑ k, W i k * a k ι) • Dv i := by
    intro ι
    obtain ⟨hn, hLn, hev⟩ := gap_iterate (gapSv σ q) hsv (gapUv σ q) huv Bop L hL3 t0 ht0 (hv ι) n
    rw [hLn, hO _ hTb]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hmat := gap_mat_identity σ hirr hd θ q z hz J hJ r Bop hPsi y n y
    have hev0 : ∀ j, ∑' b, gapMono x0 b * hn (b, j) =
        ∑ k, gapItMat Bop (gapSv σ q) (gapUv σ q) t0 n x0 j k *
          ∑ l, J⁻¹ k l * a l ι := by
      intro j
      rw [(hev x0 hx0 j).tsum_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hv_eval ι Xn hXb k).tsum_eq]
    simp only [hev0]
    rw [hmat]
    have hJJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJd
    set v : Fin d → ℂ := fun l => a l ι
    set sM := ((s : ℝ) : ℂ) • (J⁻¹ * additiveFourierProduct σ (q * n) wn * J)
    have e1 : (∑ j, J i j * ∑ k, sM j k * ∑ l, J⁻¹ k l * a l ι) =
        (J *ᵥ (sM *ᵥ (J⁻¹ *ᵥ v))) i := by
      simp [Matrix.mulVec, dotProduct, v]
    have e2 : J * sM * J⁻¹ = W := by
      rw [Matrix.mul_assoc]
      simp only [sM, W, Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      simp only [Matrix.mul_assoc, hJJ, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
    rw [e1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e2]
    rfl
  -- the Hilbert–Schmidt sum
  have hHS := gap_hs_trace a Dv (gapLimC GH 0 0 wn) (gapLimC GK 0 0 (M^[q * n] wn)) W hH hK
  have hval : (Matrix.trace (gapLimC GK 0 0 (M^[q * n] wn) * W * gapLimC GH 0 0 wn * Wᴴ)).re =
      c := by
    have hov := ((hgood' n).2 (q * n)).2
    have hW : Wᴴ = (s : ℂ) • (additiveFourierProduct σ (q * n) wn)ᴴ := by
      simp only [W, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    rw [hW]
    simp only [W, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_smul]
    rw [smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul, hov]
    have hs2 : s * s * θ ^ (q * n) = 1 := by
      have : (Real.sqrt θ ^ q)⁻¹ * (Real.sqrt θ ^ q)⁻¹ * θ ^ q = 1 := by
        have hsq : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ0.le
        have hne : Real.sqrt θ ^ q ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 hθ0).ne'
        have ha : Real.sqrt θ ^ q * Real.sqrt θ ^ q = θ ^ q := by rw [← mul_pow, hsq]
        rw [← ha]
        field_simp
      calc s * s * θ ^ (q * n) = ((Real.sqrt θ ^ q)⁻¹ * (Real.sqrt θ ^ q)⁻¹ * θ ^ q) ^ n := by
            simp only [s, gapSθ, mul_pow, pow_mul]
        _ = 1 := by rw [this, one_pow]
    calc s * s * (c * θ ^ (q * n)) = c * (s * s * θ ^ (q * n)) := by ring
      _ = c := by rw [hs2, mul_one]
  rw [← hval]
  exact hHS.congr_fun fun ι => by rw [hterm ι]

end GelfondSarnak.Spectral
