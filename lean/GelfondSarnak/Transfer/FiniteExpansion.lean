module

public import GelfondSarnak.Differencing.FiniteLaw

@[expose] public section

/-! Averaging a complete finite Fourier expansion before estimating its modes. -/
set_option autoImplicit false
open scoped BigOperators
namespace GelfondSarnak.Transfer
noncomputable section
open Classical

/-- The entire expansion is averaged under the original finite law before
absolute values are taken. -/
theorem mean_finite_expansion {ι κ : Type*} [Fintype ι] (p : FiniteLaw ι)
    (S : Finset κ) (coefficient : κ → ℝ) (phase : κ → ι → ℂ) :
    p.complex (fun i => ∑ k ∈ S, (coefficient k : ℂ) * phase k i) =
      ∑ k ∈ S, (coefficient k : ℂ) * p.complex (phase k) := by
  simp only [FiniteLaw.complex, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A nonnegative coefficient mass transfers all genuine mode estimates. -/
theorem norm_finite_expansion_mean_le {ι κ : Type*} [Fintype ι] (p : FiniteLaw ι)
    (S : Finset κ) (coefficient : κ → ℝ) (phase : κ → ι → ℂ) {M C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ k ∈ S, 0 ≤ coefficient k)
    (hmass : (∑ k ∈ S, coefficient k) ≤ M)
    (hmode : ∀ k ∈ S, ‖p.complex (phase k)‖ ≤ C) :
    ‖p.complex (fun i => ∑ k ∈ S, (coefficient k : ℂ) * phase k i)‖ ≤ M * C := by
  rw [mean_finite_expansion]
  calc
    _ ≤ ∑ k ∈ S, ‖(coefficient k : ℂ) * p.complex (phase k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ S, coefficient k * C := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc k hk)]
      exact mul_le_mul_of_nonneg_left (hmode k hk) (hc k hk)
    _ = (∑ k ∈ S, coefficient k) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass hC

/-- Paper: b:sp-lin.
The true function differs from its averaged full expansion only by its proved
pointwise truncation error; no frequency count is lost. -/
theorem finite_expansion_estimate {ι κ : Type*} [Fintype ι] (p : FiniteLaw ι)
    (S : Finset κ) (coefficient : κ → ℝ) (phase : κ → ι → ℂ) (f : ι → ℂ)
    {M C E : ℝ} (hC : 0 ≤ C) (hc : ∀ k ∈ S, 0 ≤ coefficient k)
    (hmass : (∑ k ∈ S, coefficient k) ≤ M)
    (hmode : ∀ k ∈ S, ‖p.complex (phase k)‖ ≤ C)
    (happrox : ∀ i, ‖f i - ∑ k ∈ S, (coefficient k : ℂ) * phase k i‖ ≤ E) :
    ‖p.complex f‖ ≤ M * C + E := by
  have hsum := norm_finite_expansion_mean_le p S coefficient phase hC hc hmass hmode
  have hres : ‖p.complex f - p.complex (fun i => ∑ k ∈ S, (coefficient k : ℂ) * phase k i)‖ ≤ E := by
    rw [← p.complex_sub]
    exact p.norm_complex_le_const _ E happrox
  exact (norm_le_insert' _ _).trans (add_le_add hsum hres)

/-- The constant mode is separated exactly before bounding the nonzero modes. -/
theorem finite_expansion_sub_one {ι κ : Type*} [Fintype ι] (p : FiniteLaw ι)
    (S : Finset κ) (zeroMode : κ) (hz : zeroMode ∈ S)
    (coefficient : κ → ℝ) (phase : κ → ι → ℂ)
    (hcz : coefficient zeroMode = 1) (hphasez : ∀ i, phase zeroMode i = 1) :
    p.complex (fun i => ∑ k ∈ S, (coefficient k : ℂ) * phase k i) - 1 =
      ∑ k ∈ S.erase zeroMode, (coefficient k : ℂ) * p.complex (phase k) := by
  rw [mean_finite_expansion, ← Finset.sum_erase_add _ _ hz]
  have heq : phase zeroMode = fun _ => (1 : ℂ) := funext hphasez
  rw [hcz, Complex.ofReal_one, heq, p.complex_const, one_mul, add_sub_cancel_right]

/-- Paper: b:sp-adm.
An exact constant coefficient one and all genuine nonzero-mode estimates
give the desired mean-one estimate for the actual weight. -/
theorem finite_expansion_mean_one {ι κ : Type*} [Fintype ι] (p : FiniteLaw ι)
    (S : Finset κ) (zeroMode : κ) (hz : zeroMode ∈ S)
    (coefficient : κ → ℝ) (phase : κ → ι → ℂ) (f : ι → ℂ)
    {M C E : ℝ} (hC : 0 ≤ C) (hc : ∀ k ∈ S, 0 ≤ coefficient k)
    (hmass : (∑ k ∈ S, coefficient k) ≤ M)
    (hcz : coefficient zeroMode = 1) (hphasez : ∀ i, phase zeroMode i = 1)
    (hmode : ∀ k ∈ S, k ≠ zeroMode → ‖p.complex (phase k)‖ ≤ C)
    (happrox : ∀ i, ‖f i - ∑ k ∈ S, (coefficient k : ℂ) * phase k i‖ ≤ E) :
    ‖p.complex f - 1‖ ≤ M * C + E := by
  have hmassErase : (∑ k ∈ S.erase zeroMode, coefficient k) ≤ M :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun k hk _ => hc k hk)).trans hmass
  have hbound := norm_finite_expansion_mean_le p (S.erase zeroMode) coefficient phase hC
    (fun k hk => hc k (Finset.mem_of_mem_erase hk)) hmassErase
    (fun k hk => hmode k (Finset.mem_of_mem_erase hk) (Finset.mem_erase.mp hk).1)
  rw [mean_finite_expansion] at hbound
  rw [← finite_expansion_sub_one p S zeroMode hz coefficient phase hcz hphasez] at hbound
  have hres : ‖p.complex f - p.complex (fun i => ∑ k ∈ S, (coefficient k : ℂ) * phase k i)‖ ≤ E := by
    rw [← p.complex_sub]
    exact p.norm_complex_le_const _ E happrox
  calc
    _ = ‖(p.complex (fun i => ∑ k ∈ S, (coefficient k : ℂ) * phase k i) - 1) +
        (p.complex f - p.complex (fun i => ∑ k ∈ S, (coefficient k : ℂ) * phase k i))‖ := by
      congr 1
      ring
    _ ≤ ‖p.complex (fun i => ∑ k ∈ S, (coefficient k : ℂ) * phase k i) - 1‖ +
        ‖p.complex f - p.complex (fun i => ∑ k ∈ S, (coefficient k : ℂ) * phase k i)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hbound hres

end
end GelfondSarnak.Transfer
