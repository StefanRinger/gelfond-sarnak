import GelfondSarnak.PisotNumeration.CNegSGrid
import GelfondSarnak.PisotNumeration.CSmp4Cell

/-!
# Case (B) sampling: few sample points fall into bad cells at negative heights

Paper, proof of Proposition `c:arithmetic-sampling`, case (B): the box discrepancy of the
negative upper coordinates. For an integer `v`, the character `k` of the torus point
`p_{−j}(v) = physPoint(−v β^j)` is `e(v φ_j(k))`, where
`φ_j(k) = ∑_{σ ≠ 1} ξ(k)^σ β_σ^j` is the negative frequency of `c:negative-frequency`
(`cnegS_dot_negPt`, `cnegS_ePhase_negPt`). It is real, `|φ_j(k)| ≤ C |k| ρ^j`
(`cnegS_freq_upper`), and `c:negative-frequency` bounds it below. The Fejér majorant and the
intermediate Weyl bound then count the sample points of an integer-valued polynomial whose
coordinate `p_{−j}(V(y))` falls into a set of bad grid cells (`cnegS_grid_count`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial MeasureTheory Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### The negative frequency -/

theorem cnegS_trace_calgXi (k : Fin (dimP β) → ℤ) :
    Algebra.trace ℚ (Fld β) (calgXi β k) = (k (calgIdx0 β) : ℚ) := by
  unfold calgXi
  rw [map_sum]
  have h : ∀ m : Fin (dimP β), Algebra.trace ℚ (Fld β) ((k m : Fld β) * dualB β m) =
      (k m : ℚ) * (if calgIdx0 β = m then 1 else 0) := by
    intro m
    have := trace_dualB_mul (β := β) m (calgIdx0 β)
    simp only [calgIdx0, pow_zero, mul_one] at this
    have e1 : ((k m : Fld β)) * dualB β m = (k m : ℚ) • dualB β m := by
      rw [Algebra.smul_def, map_intCast]
    rw [e1, LinearMap.map_smul, smul_eq_mul, this]
    rfl
  simp_rw [h]
  simp

open Classical in
/-- `ξ(k) = k_0 − ∑_{σ ≠ 1} σ(ξ(k))` (the trace of `ξ(k)` is `k_0`). -/
theorem cnegS_xiF_eq (k : Fin (dimP β) → ℤ) :
    ((xiF β k : ℝ) : ℂ) = (k (calgIdx0 β) : ℂ) -
      ∑ σ ∈ Finset.univ.filter (fun σ : Emb β => σ ≠ realEmb β), σ (calgXi β k) := by
  have ht := trace_eq_sum (β := β) (calgXi β k)
  rw [cnegS_trace_calgXi] at ht
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Emb β => σ ≠ realEmb β)] at ht
  have hreal : ∑ σ ∈ Finset.univ.filter (fun σ : Emb β => ¬ σ ≠ realEmb β), σ (calgXi β k) =
      ((xiF β k : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single (realEmb β)]
    · rw [realEmb_apply, coe_calgXi]
    · intro σ hσ hne
      rw [Finset.mem_filter] at hσ
      exact absurd (not_not.mp hσ.2) hne
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (realEmb β), not_not.mpr rfl⟩) h
  rw [hreal] at ht
  push_cast at ht
  linear_combination (-1 : ℂ) * ht

open Classical in
/-- `ξ(k A^j) = (kA^j)_0 − φ_j(k)`. -/
theorem cnegS_xiF_pow_eq (k : Fin (dimP β) → ℤ) (j : ℕ) :
    ((xiF β (k ᵥ* (calgA β ^ j)) : ℝ) : ℂ) =
      ((k ᵥ* (calgA β ^ j)) (calgIdx0 β) : ℂ) - cnegFreq β k j := by
  rw [cnegS_xiF_eq]
  congr 1
  unfold cnegFreq
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [calgXi_vecMul_pow, map_mul, map_pow]
  ring

/-- The negative frequency is real. -/
theorem cnegS_freq_im (k : Fin (dimP β) → ℤ) (j : ℕ) : (cnegFreq β k j).im = 0 := by
  have h := congrArg Complex.im (cnegS_xiF_pow_eq k j)
  simp only [Complex.ofReal_im, Complex.sub_im, Complex.intCast_im] at h
  linarith

theorem cnegS_freq_eq_re (k : Fin (dimP β) → ℤ) (j : ℕ) :
    cnegFreq β k j = (((cnegFreq β k j).re : ℝ) : ℂ) :=
  Complex.ext rfl (by rw [cnegS_freq_im, Complex.ofReal_im])

/-- The character `k` of `p_{−j}(z)`: `k · p_{−j}(z) = z (φ_j(k) − (kA^j)_0)`. -/
theorem cnegS_dot_negPt (k : Fin (dimP β) → ℤ) (j : ℕ) (z : ℝ) :
    dotR k (cnegPt β j z) =
      z * (cnegFreq β k j).re - z * ((k ᵥ* (calgA β ^ j)) (calgIdx0 β) : ℝ) := by
  unfold cnegPt
  rw [csmp4_dotR_physPoint]
  have h := congrArg Complex.re (cnegS_xiF_pow_eq k j)
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.intCast_re] at h
  rw [calg_xiF_vecMul_pow] at h
  have : -(z * β ^ j) * xiF β k = -z * (β ^ j * xiF β k) := by ring
  rw [this, h]
  ring

/-- For integers `v`, the character `k` of `p_{−j}(v)` is `e(v φ_j(k))`. -/
theorem cnegS_ePhase_negPt (k : Fin (dimP β) → ℤ) (j : ℕ) (v : ℤ) :
    ePhase (dotR k (cnegPt β j (v : ℝ))) = e ((v : ℝ) * (cnegFreq β k j).re) := by
  rw [cnegS_dot_negPt, sub_eq_add_neg,
    show -((v : ℝ) * ((k ᵥ* (calgA β ^ j)) (calgIdx0 β) : ℝ)) =
      ((-(v * (k ᵥ* (calgA β ^ j)) (calgIdx0 β)) : ℤ) : ℝ) by push_cast; ring,
    ePhase_add_int, csmp4_ePhase_eq_e]

/-- `|φ_j(k)| ≤ |k| · cnegSXiM · ρ^j`. -/
theorem cnegS_freq_upper (hP : IsPisot β) (hd : 2 ≤ dimP β) (k : Fin (dimP β) → ℤ) (j : ℕ) :
    ‖cnegFreq β k j‖ ≤ ‖k‖ * cnegSDualM β * csampRho β ^ j := by
  classical
  unfold cnegFreq
  refine (norm_sum_le _ _).trans ?_
  have hρ0 : 0 ≤ csampRho β := by
    obtain ⟨σ₀, -, h⟩ := csep_rho_attained hd; rw [← h]; exact norm_nonneg _
  have hterm : ∀ σ : Emb β, ‖σ (calgXi β k)‖ ≤ ‖k‖ * ∑ m : Fin (dimP β), ‖σ (dualB β m)‖ := by
    intro σ
    unfold calgXi
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := norm_le_pi_norm k m
    rwa [Int.norm_eq_abs] at this
  calc ∑ σ ∈ Finset.univ.filter (fun σ : Emb β => σ ≠ realEmb β),
        ‖σ (calgXi β k) * σ (gen β) ^ j‖
      ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Emb β => σ ≠ realEmb β),
          ‖k‖ * (∑ m : Fin (dimP β), ‖σ (dualB β m)‖) * csampRho β ^ j := by
        refine Finset.sum_le_sum fun σ hσ => ?_
        rw [Finset.mem_filter] at hσ
        rw [norm_mul, norm_pow]
        exact mul_le_mul (hterm σ) (pow_le_pow_left₀ (norm_nonneg _) (csep_le_rho hσ.2) j)
          (by positivity) (by positivity)
    _ = ‖k‖ * (∑ σ ∈ Finset.univ.filter (fun σ : Emb β => σ ≠ realEmb β),
          ∑ m : Fin (dimP β), ‖σ (dualB β m)‖) * csampRho β ^ j := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ‖k‖ * cnegSDualM β * csampRho β ^ j := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          (pow_nonneg hρ0 _)
        unfold cnegSDualM
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun σ _ _ => norm_nonneg _

/-! ### The count -/

open Classical in
/-- Paper: c:arithmetic-sampling, case (B) (the discrepancy of the negative upper
coordinates). For a real polynomial `V` of degree `≤ s`, integer-valued on the sample points,
such that every phase `V(y) φ_j(k)`, `0 < |k| ≤ K`, has an intermediate leading coefficient,
the number of `y ∈ [A₀, A₀ + L)` whose coordinate `p_{−j}(V(y))` falls into a set `B` of grid
cells of denominator `R ≥ 8(K+1)` is at most `(4/(K+1))^d #B (L + (K+1)^d L^{1−κ})`. -/
theorem cnegS_grid_count {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ κ L₀ : ℝ, 0 < κ ∧ ∀ (R K : ℕ), 0 < R → 8 * (K + 1) ≤ R →
      ∀ (Bset : Finset (Fin (dimP β) → Fin R)) (L : ℕ), L₀ ≤ L →
      ∀ (A₀ : ℤ) (V : ℝ[X]), V.natDegree ≤ s →
      (∀ n : ℕ, ∃ m : ℤ, V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) = m) → ∀ j : ℕ,
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (∀ m, |k m| ≤ K) →
        (L : ℝ) ^ (η - s) ≤ |(cnegFreq β k j).re * V.coeff s| ∧
        |(cnegFreq β k j).re * V.coeff s| ≤ (L : ℝ) ^ (-η)) →
      (((range L).filter (fun n : ℕ => ∃ g ∈ Bset,
          ctorProj (cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ ctorCell R g)).card : ℝ) ≤
        (4 / ((K : ℝ) + 1)) ^ dimP β * Bset.card *
          (L + ((K : ℝ) + 1) ^ dimP β * (L : ℝ) ^ (1 - κ)) := by
  classical
  obtain ⟨κ, L₀, hκ, hW⟩ := csmp4_weyl_mid hs hη hη1
  refine ⟨κ, max L₀ 1, hκ, fun R K hR hK Bset L hL A₀ V hV hint j hlead => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hfej := csmp4_fejer_count hR hK Bset L
    (fun n : ℕ => cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ)))
    (E := (L : ℝ) ^ (1 - κ)) (Real.rpow_nonneg hL0.le _) ?_
  · convert hfej using 3
  intro k hk hkK
  set γ : ℝ := (cnegFreq β k j).re with hγ
  set φ : ℝ[X] := C γ * V with hφ
  have hφdeg : φ.natDegree ≤ s := (natDegree_C_mul_le γ V).trans hV
  have hφc : φ.coeff s = γ * V.coeff s := by rw [hφ, coeff_C_mul]
  obtain ⟨hlo, hhi⟩ := hlead k hk hkK
  have hlo' : (L : ℝ) ^ (η - s) ≤ |φ.coeff s| := by rw [hφc]; exact hlo
  have hhi' : |φ.coeff s| ≤ (L : ℝ) ^ (-η) := by rw [hφc]; exact hhi
  have hmean := hW L (le_trans (le_max_left _ _) hL) A₀ φ hφdeg hlo' hhi'
  have hsum : ∑ n ∈ range L, ePhase (dotR k
      (cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ)))) =
      (L : ℂ) * intervalMean A₀ L (fun y => e (φ.eval (y : ℝ))) := by
    unfold intervalMean intervalSum
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hL0.ne'), one_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    obtain ⟨m, hm⟩ := hint n
    rw [hm, cnegS_ePhase_negPt]
    show _ = e (eval _ (C γ * V))
    rw [eval_mul, eval_C, hm, hγ, mul_comm]
  rw [hsum, norm_mul, Complex.norm_natCast]
  calc (L : ℝ) * ‖intervalMean A₀ L (fun y => e (φ.eval (y : ℝ)))‖ ≤ L * (L : ℝ) ^ (-κ) :=
        mul_le_mul_of_nonneg_left hmean hL0.le
    _ = (L : ℝ) ^ (1 - κ) := by
        rw [Real.rpow_sub hL0, Real.rpow_one, Real.rpow_neg hL0.le]; field_simp

end GelfondSarnak.PisotNumeration
