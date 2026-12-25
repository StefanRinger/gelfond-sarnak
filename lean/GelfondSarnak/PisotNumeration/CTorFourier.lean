import GelfondSarnak.PisotNumeration.CTorEndo

/-!
# Trigonometric polynomials on the torus (tools for `c:separated-trials`)

* `ctorTor_integral_mFourier`: `∫ e(k·x) dx = [k = 0]` for the Haar probability `volume`
  (translation by a half period of one nonzero coordinate negates the character);
* `ctorTor_trig_repr`: a trigonometric polynomial is a finite sum `∑_{k ∈ S} a_k e(k·x)` with
  `0 ∈ S`; its Haar integral is the constant term `a_0` (`ctorTor_integral_trig`);
* `ctorTor_prod_expand`, `ctorTor_integral_prod`: the expansion of a product of translated
  evaluations `∏_j f_j(E_j x + τ_j)` into characters with combined rows `∑_j κ_j E_j`;
* `ctorTor_integral_prod_approx`: if every nonzero combined row has `ν`-Fourier coefficient of
  size `≤ ε`, the integral differs from the product of the constant terms by at most
  `ε ∏_j ‖f_j‖_A` (absolute Fourier norms);
* `ctorTor_trig_majorant`: real trigonometric majorants `φ ≤ P ≤ φ + ε` of continuous functions
  (density of trigonometric polynomials, Stone–Weierstrass; replaces the Fejér convolution of
  the paper).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus Matrix

variable {ι : Type*} [Fintype ι]

theorem ctorTor_mFourier_zero_apply (x : UnitAddTorus ι) : mFourier (0 : ι → ℤ) x = 1 := by
  rw [mFourier_zero]; rfl

theorem ctorTor_mFourier_add_pt (k : ι → ℤ) (x c : UnitAddTorus ι) :
    mFourier k (x + c) = mFourier k x * mFourier k c := by
  obtain ⟨y, rfl⟩ := ctorProj_surjective x
  obtain ⟨z, rfl⟩ := ctorProj_surjective c
  rw [← ctorProj_add, ctorTor_mFourier_proj, ctorTor_mFourier_proj, ctorTor_mFourier_proj,
    ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

theorem ctorTor_norm_mFourier (k : ι → ℤ) (x : UnitAddTorus ι) : ‖mFourier k x‖ = 1 := by
  obtain ⟨y, rfl⟩ := ctorProj_surjective x
  rw [ctorTor_mFourier_proj, Complex.norm_exp]
  simp

theorem ctorTor_mFourier_sum {α : Type*} (s : Finset α) (K : α → ι → ℤ) (x : UnitAddTorus ι) :
    ∏ j ∈ s, mFourier (K j) x = mFourier (∑ j ∈ s, K j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ctorTor_mFourier_zero_apply]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, mFourier_add]

theorem ctorTor_integrable (ν : Measure (UnitAddTorus ι)) [IsFiniteMeasure ν]
    (f : C(UnitAddTorus ι, ℂ)) : Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `∫ e(k·x) dx = [k = 0]` for the Haar probability measure. -/
theorem ctorTor_integral_mFourier (k : ι → ℤ) :
    ∫ x : UnitAddTorus ι, mFourier k x = if k = 0 then 1 else 0 := by
  classical
  split_ifs with hk
  · subst hk
    simp [ctorTor_mFourier_zero_apply]
  · obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (funext h)
    set c : UnitAddTorus ι := ctorProj (Pi.single i (1 / (2 * (k i : ℝ))))
    have hki : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
    have hc : mFourier k c = -1 := by
      rw [ctorTor_mFourier_proj]
      have : ∑ j, (k j : ℝ) * (Pi.single i (1 / (2 * (k i : ℝ))) : ι → ℝ) j = 1 / 2 := by
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
        simp only [Pi.single_eq_same]
        field_simp
      rw [this]
      have : 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ)) : ℂ) = Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    have h := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus ι)))
      (fun x => mFourier k x) c
    simp only [ctorTor_mFourier_add_pt, hc, mul_neg, mul_one, integral_neg] at h
    have h2 : (2 : ℂ) * ∫ x, mFourier k x = 0 := by
      rw [two_mul]; nth_rewrite 1 [← h]; ring
    simpa using h2

/-- A trigonometric polynomial is a finite sum of characters, with `0` among the frequencies. -/
theorem ctorTor_trig_repr [DecidableEq ι] {f : C(UnitAddTorus ι, ℂ)} (hf : IsCTorTrig f) :
    ∃ (S : Finset (ι → ℤ)) (a : (ι → ℤ) → ℂ), 0 ∈ S ∧
      ∀ x, f x = ∑ k ∈ S, a k * mFourier k x := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  refine ⟨insert 0 c.support, c, Finset.mem_insert_self _ _, fun x => ?_⟩
  rw [← hc, Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply]
  rw [Finset.sum_insert_of_eq_zero_if_notMem]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rfl
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, zero_mul]

/-- The Haar integral of a finite character sum is its constant term. -/
theorem ctorTor_integral_trig (S : Finset (ι → ℤ)) (a : (ι → ℤ) → ℂ) (h0 : 0 ∈ S) :
    ∫ x : UnitAddTorus ι, ∑ k ∈ S, a k * mFourier k x = a 0 := by
  classical
  rw [integral_finsetSum _ fun k _ => (ctorTor_integrable _ (mFourier k)).const_mul (a k)]
  simp_rw [integral_const_mul, ctorTor_integral_mFourier, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' S 0]
  simp [h0]

/-- Expansion of a product of translated evaluations into characters. -/
theorem ctorTor_prod_expand {L : ℕ} (S : Fin L → Finset (ι → ℤ)) (a : Fin L → (ι → ℤ) → ℂ)
    (E : Fin L → Matrix ι ι ℤ) (τ : Fin L → UnitAddTorus ι) (x : UnitAddTorus ι) :
    ∏ j, ∑ k ∈ S j, a j k * mFourier k (ctorEndo (E j) x + τ j) =
      ∑ κ ∈ Fintype.piFinset S, (∏ j, a j (κ j) * mFourier (κ j) (τ j)) *
        mFourier (∑ j, vecMul (κ j) (E j)) x := by
  simp_rw [ctorTor_mFourier_add_pt, ctorTor_mFourier_endo]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← ctorTor_mFourier_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

theorem ctorTor_integral_prod (ν : Measure (UnitAddTorus ι)) [IsFiniteMeasure ν] {L : ℕ}
    (f : Fin L → C(UnitAddTorus ι, ℂ)) (S : Fin L → Finset (ι → ℤ)) (a : Fin L → (ι → ℤ) → ℂ)
    (hf : ∀ j x, f j x = ∑ k ∈ S j, a j k * mFourier k x)
    (E : Fin L → Matrix ι ι ℤ) (τ : Fin L → UnitAddTorus ι) :
    ∫ x, ∏ j, f j (ctorEndo (E j) x + τ j) ∂ν =
      ∑ κ ∈ Fintype.piFinset S, (∏ j, a j (κ j) * mFourier (κ j) (τ j)) *
        ∫ x, mFourier (∑ j, vecMul (κ j) (E j)) x ∂ν := by
  simp_rw [hf, ctorTor_prod_expand]
  rw [integral_finsetSum _ fun κ _ => (ctorTor_integrable _ _).const_mul _]
  simp_rw [integral_const_mul]

/-- The approximate factorization: if every nonzero choice of frequencies has a combined row
whose `ν`-Fourier coefficient is at most `ε`, the integral of the product is the product of the
constant terms up to `ε ∏_j ∑_k |a_{j,k}|`. -/
theorem ctorTor_integral_prod_approx (ν : Measure (UnitAddTorus ι)) [IsProbabilityMeasure ν]
    {L : ℕ} (f : Fin L → C(UnitAddTorus ι, ℂ)) (S : Fin L → Finset (ι → ℤ))
    (a : Fin L → (ι → ℤ) → ℂ) (hf : ∀ j x, f j x = ∑ k ∈ S j, a j k * mFourier k x)
    (h0 : ∀ j, 0 ∈ S j) (E : Fin L → Matrix ι ι ℤ) (τ : Fin L → UnitAddTorus ι) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ κ ∈ Fintype.piFinset S, κ ≠ 0 →
      ‖∫ x, mFourier (∑ j, vecMul (κ j) (E j)) x ∂ν‖ ≤ ε) :
    ‖∫ x, ∏ j, f j (ctorEndo (E j) x + τ j) ∂ν - ∏ j, a j 0‖ ≤
      ε * ∏ j, ∑ k ∈ S j, ‖a j k‖ := by
  classical
  rw [ctorTor_integral_prod ν f S a hf E τ]
  have hmem : (0 : Fin L → ι → ℤ) ∈ Fintype.piFinset S := Fintype.mem_piFinset.2 h0
  rw [← Finset.add_sum_erase _ _ hmem]
  have hterm0 : (∏ j, a j ((0 : Fin L → ι → ℤ) j) * mFourier ((0 : Fin L → ι → ℤ) j) (τ j)) *
      ∫ x, mFourier (∑ j, vecMul ((0 : Fin L → ι → ℤ) j) (E j)) x ∂ν = ∏ j, a j 0 := by
    simp [ctorTor_mFourier_zero_apply]
  rw [hterm0, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have hbound : ∀ κ ∈ (Fintype.piFinset S).erase 0,
      ‖(∏ j, a j (κ j) * mFourier (κ j) (τ j)) *
        ∫ x, mFourier (∑ j, vecMul (κ j) (E j)) x ∂ν‖ ≤ ε * ∏ j, ‖a j (κ j)‖ := by
    intro κ hκ
    obtain ⟨hκ0, hκS⟩ := Finset.mem_erase.1 hκ
    rw [norm_mul, norm_prod]
    simp_rw [norm_mul, ctorTor_norm_mFourier, mul_one]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hε κ hκS hκ0) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hε0
  rw [Finset.prod_univ_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _

/-- Real trigonometric majorants: for continuous real `φ` and `ε > 0` there is a real-valued
trigonometric polynomial `P` with `φ ≤ P ≤ φ + ε`. -/
theorem ctorTor_trig_majorant (φ : UnitAddTorus ι → ℝ) (hφ : Continuous φ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : C(UnitAddTorus ι, ℂ), IsCTorTrig P ∧
      ∀ x, P x = ((P x).re : ℂ) ∧ φ x ≤ (P x).re ∧ (P x).re ≤ φ x + ε := by
  set φc : C(UnitAddTorus ι, ℂ) := ⟨fun x => (φ x : ℂ), Complex.continuous_ofReal.comp hφ⟩
  have hcl : φc ∈ (mFourierSubalgebra ι).topologicalClosure := by
    rw [mFourierSubalgebra_closure_eq_top]; trivial
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at hcl
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.1 hcl (ε / 2) (by positivity)
  set P : C(UnitAddTorus ι, ℂ) := (1 / 2 : ℂ) • (p + star p) + ((ε / 2 : ℝ) : ℂ) • 1
  have hPmem : P ∈ mFourierSubalgebra ι :=
    add_mem (StarSubalgebra.smul_mem _ (add_mem hp (star_mem hp)) _)
      (StarSubalgebra.smul_mem _ (one_mem _) _)
  have hPx : ∀ x, P x = (((p x).re + ε / 2 : ℝ) : ℂ) := by
    intro x
    simp only [P, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.star_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one]
    apply Complex.ext <;> simp
    ring
  refine ⟨P, ?_, fun x => ?_⟩
  · rw [IsCTorTrig, ← mFourierSubalgebra_coe]
    exact hPmem
  · have hd : ‖(φ x : ℂ) - p x‖ < ε / 2 := by
      have := (ContinuousMap.dist_apply_le_dist (f := φc) (g := p) x).trans_lt hdist
      rwa [dist_eq_norm] at this
    have hre : |φ x - (p x).re| < ε / 2 := by
      have := (Complex.abs_re_le_norm ((φ x : ℂ) - p x)).trans_lt hd
      simpa using this
    rw [hPx x]
    simp only [Complex.ofReal_re]
    refine ⟨trivial, ?_, ?_⟩ <;> linarith [abs_lt.1 hre]

end GelfondSarnak.PisotNumeration
