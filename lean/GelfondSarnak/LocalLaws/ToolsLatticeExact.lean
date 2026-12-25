import GelfondSarnak.LocalLaws.ToolsLatticeTorus

/-!
# The exact inversion identity on the fundamental box

Paper, proof of Lemma `a:lattice-inversion`: "On the support of
`ν_{[k]}`, each `S_i − k_i` is a multiple of `D_i`. Orthogonality on the indicated interval
therefore gives the exact identity `ν(S = k) = (∏_iD_i)∫_𝓕 ν̂_{[k]}(t)e(−t·k) dt`."
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory
open scoped BigOperators

/-- Orthogonality on `[−1/(2D), 1/(2D)]` for multiples of `D`. -/
theorem integral_Icc_e_mul_int {D : ℕ} (hD : 1 ≤ D) {n : ℤ} (hn : (D : ℤ) ∣ n) :
    ∫ t in Set.Icc (-(1 / (2 * (D : ℝ)))) (1 / (2 * (D : ℝ))), e (t * n) =
      if n = 0 then (((D : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hab : -(1 / (2 * (D : ℝ))) ≤ 1 / (2 * (D : ℝ)) := by
    have : 0 ≤ 1 / (2 * (D : ℝ)) := by positivity
    linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  split_ifs with h0
  · subst h0
    simp only [Int.cast_zero, mul_zero, e_zero, intervalIntegral.integral_const]
    rw [Complex.real_smul, mul_one]
    congr 1
    field_simp
    ring
  · obtain ⟨m, rfl⟩ := hn
    set c : ℂ := 2 * (Real.pi : ℂ) * ((D * m : ℤ) : ℂ) * Complex.I with hc
    have hc0 : c ≠ 0 := by
      rw [hc]
      have hm : ((D * m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h0
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hm) Complex.I_ne_zero
    have hpt : ∀ t : ℝ, e (t * ((D * m : ℤ) : ℝ)) = Complex.exp (c * t) := by
      intro t; rw [e_eq_exp, hc]; congr 1; push_cast; ring
    simp_rw [hpt]
    rw [integral_exp_mul_complex hc0]
    have hper : Complex.exp (c * ((1 / (2 * (D : ℝ)) : ℝ) : ℂ)) =
        Complex.exp (c * ((-(1 / (2 * (D : ℝ))) : ℝ) : ℂ)) := by
      have : c * ((1 / (2 * (D : ℝ)) : ℝ) : ℂ) =
          c * ((-(1 / (2 * (D : ℝ))) : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hc]
        have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
        push_cast
        field_simp
        ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

theorem latFundamental_eq_pi {d : ℕ} (Dm : Fin d → ℕ) :
    latFundamental Dm =
      Set.univ.pi fun i => Set.Icc (-(1 / (2 * (Dm i : ℝ)))) (1 / (2 * (Dm i : ℝ))) := by
  ext t
  simp only [latFundamental, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Icc, abs_le]

theorem measurableSet_latFundamental {d : ℕ} (Dm : Fin d → ℕ) :
    MeasurableSet (latFundamental Dm) := by
  rw [latFundamental_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem isCompact_latFundamental {d : ℕ} (Dm : Fin d → ℕ) :
    IsCompact (latFundamental Dm) := by
  rw [latFundamental_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem volume_latFundamental_lt_top {d : ℕ} (Dm : Fin d → ℕ) :
    volume (latFundamental Dm) < ⊤ :=
  (isCompact_latFundamental Dm).measure_lt_top

/-- Orthogonality on the fundamental box `𝓕` for vectors of multiples of the `D_i`. -/
theorem integral_latFundamental_e {d : ℕ} {Dm : Fin d → ℕ} (hD : ∀ i, 1 ≤ Dm i)
    (n : Fin d → ℤ) (hn : ∀ i, (Dm i : ℤ) ∣ n i) :
    ∫ t in latFundamental Dm, e (∑ i, t i * (n i : ℝ)) =
      if n = 0 then (((∏ i, (Dm i : ℝ)⁻¹) : ℝ) : ℂ) else 0 := by
  rw [latFundamental_eq_pi, volume_pi, Measure.restrict_pi_pi]
  simp_rw [e_sum]
  rw [integral_fintype_prod_eq_prod (f := fun i (t : ℝ) => e (t * (n i : ℝ)))]
  simp_rw [fun i => integral_Icc_e_mul_int (hD i) (hn i)]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have hi' : n i ≠ 0 := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi'])

/-- Paper: proof of `a:lattice-inversion`, the exact identity
`ν(S = k) = (∏_iD_i)∫_𝓕 ν̂_{[k]}(t)e(−t·k) dt`. -/
theorem latFourier_inversion {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {d : ℕ} {S : Ω → Fin d → ℤ} (hS : Measurable S) {Dm : Fin d → ℕ}
    (hD : ∀ i, 1 ≤ Dm i) (k : Fin d → ℤ) :
    (((ν (S ⁻¹' {k})).toReal : ℝ) : ℂ) =
      (((∏ i, (Dm i : ℝ)) : ℝ) : ℂ) *
        ∫ t in latFundamental Dm, latFourier ν S Dm k t * e (-∑ i, t i * (k i : ℝ)) := by
  set R := latResidueSet S Dm k with hR_def
  set F := latFundamental Dm with hF_def
  have hR : MeasurableSet R := measurableSet_latResidueSet hS Dm k
  have hDpos : ∀ i, (0 : ℝ) < Dm i := fun i => by have := hD i; positivity
  have : IsFiniteMeasure (volume.restrict F) :=
    isFiniteMeasure_restrict.2 (volume_latFundamental_lt_top Dm).ne
  let f : (Fin d → ℝ) → Ω → ℂ := fun t ω => e (∑ i, t i * ((S ω i - k i : ℤ) : ℝ))
  -- Step 1: the integrand as an integral over the residue class
  have h1 : ∀ t, latFourier ν S Dm k t * e (-∑ i, t i * (k i : ℝ)) = ∫ ω in R, f t ω ∂ν := by
    intro t
    unfold latFourier
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [f]
    rw [← e_add]
    congr 1
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  simp_rw [h1]
  -- Step 2: Fubini
  have hmeas : Measurable (Function.uncurry f) := by
    let g : (Fin d → ℝ) × (Fin d → ℤ) → ℂ := fun p => e (∑ i, p.1 i * ((p.2 i - k i : ℤ) : ℝ))
    have hg : Measurable g := by
      apply measurable_from_prod_countable_left
      intro y
      exact (continuous_e''.comp (by fun_prop)).measurable
    have hcomp : Measurable fun p : (Fin d → ℝ) × Ω => g (p.1, S p.2) :=
      hg.comp (measurable_fst.prodMk (hS.comp measurable_snd))
    have heq : Function.uncurry f = fun p : (Fin d → ℝ) × Ω => g (p.1, S p.2) := by
      funext p; rfl
    rw [heq]; exact hcomp
  have hint : Integrable (Function.uncurry f) ((volume.restrict F).prod (ν.restrict R)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      simp only [Function.uncurry, f, norm_e, le_refl])
  rw [integral_integral_swap hint]
  -- Step 3: the inner integral
  have h3 : ∀ ω ∈ R, ∫ t in F, f t ω =
      (S ⁻¹' {k}).indicator (fun _ => (((∏ i, (Dm i : ℝ)⁻¹) : ℝ) : ℂ)) ω := by
    intro ω hω
    have hdvd : ∀ i, (Dm i : ℤ) ∣ (S ω i - k i) := by
      intro i
      have := hω i
      exact (Int.modEq_iff_dvd.1 this.symm)
    have := integral_latFundamental_e hD (fun i => S ω i - k i) hdvd
    simp only [f]
    rw [this]
    by_cases hk : S ω = k
    · have h0 : (fun i => S ω i - k i) = 0 := by funext i; rw [hk]; simp
      rw [if_pos h0, Set.indicator_of_mem (by simpa using hk)]
    · have h0 : (fun i => S ω i - k i) ≠ 0 := by
        intro h; apply hk; funext i; have := congrFun h i; simp at this; omega
      rw [if_neg h0, Set.indicator_of_notMem (by simpa using hk)]
  rw [setIntegral_congr_fun hR h3, setIntegral_indicator (hS (measurableSet_singleton k)),
    setIntegral_const]
  have hsub : R ∩ S ⁻¹' {k} = S ⁻¹' {k} := by
    apply Set.inter_eq_right.2
    intro ω hω
    have : S ω = k := hω
    intro i; rw [this]
  rw [hsub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [measureReal_def]
  have hone : (∏ i, (Dm i : ℝ)) * ∏ i, (Dm i : ℝ)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hDpos i).ne'
  linear_combination (-(ν (S ⁻¹' {k})).toReal) * hone

end GelfondSarnak.LocalLaws
