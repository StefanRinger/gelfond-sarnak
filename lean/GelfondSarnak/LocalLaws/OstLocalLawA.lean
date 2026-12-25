import GelfondSarnak.LocalLaws.OstResidue
import GelfondSarnak.LocalLaws.ToolsLattice

/-!
# The hypotheses of `a:lattice-inversion` for (cllt:o-gauss)

Paper, `cllt:o-llt`, proof, Paragraph "Completion of the local law": "Apply
Lemma `a:lattice-inversion` with `D = d`, `ν` the sample law of `z(V)`, `w = (log L)^8`,
`δ = exp(−c'(log L)²)`. Its off-centre hypothesis is (cllt:o-phibound); the central one
follows from (cllt:o-small) and the residue indicator expansion, and at `t = 0` it also says
that the actual residue mass differs from `ρ_X(k)` by `O(δ)`."

Dimension one: `S(n) = z(V)`, `D = (d)`, `m = (M_L)`, `Σ = (V_L)`; `ν = ostSmp` is the uniform
probability measure on the sample.

* identifications `ost_latFourier_eq`, `ost_fullFourier_eq`, `ost_latMass_eq`,
  `ost_pointMass_eq`, `ost_latGaussMain_eq`;
* `ost_offCentre_full`: the full-torus bound from (cllt:o-phibound);
* `ost_central_hyp`: the central hypothesis from (cllt:o-small).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-- The integer vector `S(n) = (z(V))` (dimension one). -/
def ostSvec (a : ℕ → ℕ) (P : Polynomial ℚ) (b : ℕ) (n : ℕ) : Fin 1 → ℤ :=
  fun _ => (ostScore a (ostV P b n) : ℤ)

/-- The lattice `D = (d)`. -/
def ostDm1 (d : ℕ) : Fin 1 → ℕ := fun _ => d

/-- The centre `m = (M_L)`. -/
def ostCentre (M : ℝ) : Fin 1 → ℝ := fun _ => M

/-- The covariance `Σ = (V_L)`. -/
def ostSig (V : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => V)

/-- Copy of `mixed_distZ_eq_circleNorm` (`MixedBasic.lean`). -/
theorem ost_distZ_eq_circleNorm (t : ℝ) : distZ t = GelfondSarnak.circleNorm t := by
  rw [distZ, GelfondSarnak.circleNorm_eq_abs_sub_round]

theorem ost_pi_norm_one (t : Fin 1 → ℝ) : ‖t‖ = |t 0| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
    rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm t 0

theorem ost_svec_sum (a : ℕ → ℕ) (P : Polynomial ℚ) (b : ℕ) (t : Fin 1 → ℝ) (n : ℕ) :
    ∑ i, t i * (ostSvec a P b n i : ℝ) = t 0 * (ostScore a (ostV P b n) : ℝ) := by
  simp [ostSvec]

theorem ost_residueSet_iff (a : ℕ → ℕ) (P : Polynomial ℚ) (b d : ℕ) (r : Fin 1 → ℤ) (n : ℕ) :
    n ∈ latResidueSet (ostSvec a P b) (ostDm1 d) r ↔
      (ostScore a (ostV P b n) : ℤ) ≡ r 0 [ZMOD (d : ℤ)] := by
  simp only [latResidueSet, Set.mem_setOf_eq, Fin.forall_fin_one, ostSvec, ostDm1]

theorem ost_latFourier_eq (a : ℕ → ℕ) (P : Polynomial ℚ) (b d : ℕ) (prime : Bool) (X : ℝ)
    (r : Fin 1 → ℤ) (t : Fin 1 → ℝ) :
    latFourier (ostSmp (ostSample prime X)) (ostSvec a P b) (ostDm1 d) r t =
      ostMeanC prime X (fun n => if (ostScore a (ostV P b n) : ℤ) ≡ r 0 [ZMOD (d : ℤ)] then
        eR (t 0 * (ostScore a (ostV P b n) : ℝ)) else 0) := by
  classical
  unfold latFourier
  rw [← integral_indicator MeasurableSet.of_discrete, ost_smp_integral_C]
  unfold ostMeanC
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Set.indicator_apply, ost_svec_sum, ← eR_eq_e]
  simp only [ost_residueSet_iff]

theorem ost_fullFourier_eq (a : ℕ → ℕ) (P : Polynomial ℚ) (b : ℕ) (prime : Bool) (X : ℝ)
    (t : Fin 1 → ℝ) :
    ∫ n, GelfondSarnak.e (∑ i, t i * (ostSvec a P b n i : ℝ)) ∂(ostSmp (ostSample prime X)) =
      ostPhi a P b prime X (t 0) := by
  rw [ost_smp_integral_C]
  unfold ostPhi ostMeanC
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ost_svec_sum, ← eR_eq_e]

theorem ost_smp_real (S : Finset ℕ) (E : Set ℕ) [DecidablePred (· ∈ E)] :
    ((ostSmp S) E).toReal = ((S.filter (· ∈ E)).card : ℝ) / (S.card : ℝ) := by
  rw [← measureReal_def, ← integral_indicator_one MeasurableSet.of_discrete, ost_smp_integral_R]
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [Set.indicator_apply]

theorem ost_latMass_eq (a : ℕ → ℕ) (P : Polynomial ℚ) (b d : ℕ) (prime : Bool) (X : ℝ)
    (r : Fin 1 → ℤ) :
    latMass (ostSmp (ostSample prime X)) (ostSvec a P b) (ostDm1 d) r =
      ostProb prime X (fun n => (ostScore a (ostV P b n) : ℤ) ≡ r 0 [ZMOD (d : ℤ)]) := by
  classical
  unfold latMass ostProb
  rw [ost_smp_real]
  congr 3
  ext n
  simp only [Finset.mem_filter, ost_residueSet_iff]

theorem ost_pointMass_eq (a : ℕ → ℕ) (P : Polynomial ℚ) (b : ℕ) (prime : Bool) (X : ℝ) (k : ℤ) :
    ((ostSmp (ostSample prime X)) (ostSvec a P b ⁻¹' {fun _ => k})).toReal =
      ostProb prime X (fun n => (ostScore a (ostV P b n) : ℤ) = k) := by
  classical
  unfold ostProb
  rw [ost_smp_real]
  congr 3
  ext n
  simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, congrFun h2 0⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, funext fun _ => h2⟩

theorem ost_sig_quad (V : ℝ) (t : Fin 1 → ℝ) : t ⬝ᵥ (ostSig V *ᵥ t) = V * t 0 ^ 2 := by
  simp [ostSig, dotProduct, Matrix.mulVec_diagonal]
  ring

theorem ost_sig_symm (V : ℝ) : (ostSig V).transpose = ostSig V := by
  rw [ostSig, Matrix.diagonal_transpose]

theorem ost_latGaussMain_eq {V : ℝ} (hV : 0 < V) (d : ℕ) (ρ M : ℝ) (k : ℤ) :
    latGaussMain (ostDm1 d) ρ (ostCentre M) (ostSig V) (fun _ => k) =
      (d : ℝ) * ρ * ostGauss M V k := by
  have hdet : (ostSig V).det = V := by simp [ostSig]
  have hinv : (ostSig V)⁻¹ = Matrix.diagonal (fun _ => V⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [ostSig, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ hV.ne'
  have hquad : (fun i => (((fun _ => k) i : ℤ) : ℝ) - ostCentre M i) ⬝ᵥ
      ((ostSig V)⁻¹ *ᵥ fun i => (((fun _ => k) i : ℤ) : ℝ) - ostCentre M i) =
      ((k : ℝ) - M) ^ 2 / V := by
    rw [hinv]
    simp only [dotProduct, Matrix.mulVec_diagonal, ostCentre, Fin.sum_univ_one]
    field_simp
  unfold latGaussMain ostGauss
  rw [hdet, hquad]
  have hprod : ∏ i, ((ostDm1 d i : ℕ) : ℝ) = d := by simp [ostDm1]
  have hpow : (2 * Real.pi) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  have hexp : Real.exp (-(1 / 2) * (((k : ℝ) - M) ^ 2 / V)) =
      Real.exp (-((k : ℝ) - M) ^ 2 / (2 * V)) := by
    congr 1
    field_simp
  rw [hprod, hpow, hexp, Real.sqrt_mul (by positivity) V]
  have h1 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  field_simp

theorem ost_gauss_le_one {M V : ℝ} (hV : 1 ≤ V) (k : ℝ) : ostGauss M V k ≤ 1 := by
  unfold ostGauss
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h1 : 1 ≤ Real.sqrt (2 * Real.pi * V) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [div_le_one (by linarith)]
  refine le_trans ?_ h1
  rw [Real.exp_le_one_iff]
  have : 0 ≤ (k - M) ^ 2 / (2 * V) := by
    have : 0 < V := by linarith
    positivity
  linarith [show -(k - M) ^ 2 / (2 * V) = -((k - M) ^ 2 / (2 * V)) by ring]

theorem ost_gauss_nonneg (M V k : ℝ) : 0 ≤ ostGauss M V k := by
  unfold ostGauss
  positivity

/-! ## The off-centre hypothesis -/

/-- The full-torus bound `|ν̂(t)| ≤ A L^7 exp(−(c_φ/C₁) L ‖dt‖²_𝕋)` from (cllt:o-phibound) and
`L ≤ C₁ log X`. -/
theorem ost_offCentre_full (a : ℕ → ℕ) (A : ℕ) (P : Polynomial ℚ) (b : ℕ) (prime : Bool) {X : ℝ}
    (L : ℕ) {Cφ cφ C₁' Aφ : ℝ} (hX1 : 1 ≤ X) (hcφ : 0 < cφ) (hC₁' : 0 < C₁')
    (hLX : (L : ℝ) ≤ C₁' * Real.log X) (hA : |Cφ| ≤ Aφ)
    (hφ : ∀ t : ℝ, ‖ostPhi a P b prime X t‖ ≤
      Cφ * (L : ℝ) ^ 7 * X ^ (-(cφ * distZ ((dAlpha a A : ℝ) * t) ^ 2)))
    (t : Fin 1 → ℝ) (i : Fin 1) :
    ‖∫ n, GelfondSarnak.e (∑ i, t i * (ostSvec a P b n i : ℝ)) ∂(ostSmp (ostSample prime X))‖ ≤
      Aφ * (L : ℝ) ^ (7 : ℝ) * Real.exp (-(cφ / C₁') * L *
        GelfondSarnak.circleNorm (((ostDm1 (dAlpha a A)) i : ℝ) * t i) ^ 2) := by
  rw [ost_fullFourier_eq, Fin.fin_one_eq_zero i]
  refine (hφ (t 0)).trans ?_
  have hcirc : GelfondSarnak.circleNorm (((ostDm1 (dAlpha a A)) 0 : ℝ) * t 0) =
      distZ ((dAlpha a A : ℝ) * t 0) := by
    rw [ost_distZ_eq_circleNorm]
    rfl
  rw [hcirc]
  set x := distZ ((dAlpha a A : ℝ) * t 0)
  have hX0 : 0 < X := by linarith
  rw [Real.rpow_def_of_pos hX0]
  have h7 : (L : ℝ) ^ (7 : ℝ) = (L : ℝ) ^ (7 : ℕ) := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h7]
  have hexp : Real.exp (Real.log X * -(cφ * x ^ 2)) ≤ Real.exp (-(cφ / C₁') * L * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h1 : cφ / C₁' * L ≤ cφ * Real.log X := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC₁']
      have := mul_le_mul_of_nonneg_left hLX hcφ.le
      linarith
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_right h1 hx2
    linarith
  have hL7 : 0 ≤ (L : ℝ) ^ 7 := by positivity
  calc Cφ * (L : ℝ) ^ 7 * Real.exp (Real.log X * -(cφ * x ^ 2))
      ≤ |Cφ| * (L : ℝ) ^ 7 * Real.exp (Real.log X * -(cφ * x ^ 2)) := by
        gcongr
        exact le_abs_self _
    _ ≤ Aφ * (L : ℝ) ^ 7 * Real.exp (-(cφ / C₁') * L * x ^ 2) := by
        have hA0 : 0 ≤ Aφ := (abs_nonneg _).trans hA
        exact mul_le_mul (mul_le_mul_of_nonneg_right hA hL7) hexp (Real.exp_pos _).le
          (mul_nonneg hA0 hL7)

/-! ## The central hypothesis -/

/-- The central hypothesis of `a:lattice-inversion`: for `‖t‖ ≤ T ≤ 1/(2d)`,
`ν̂_r(t) = ρ_r e(tM) exp(−2π²Vt²) + O(|t|(log L)^8 + δ)`, from (cllt:o-small) through the
residue indicator expansion, and the residue mass at `t = 0`. Stated for any centre `M` and
variance `V ≥ 0` for which the small-arc bound holds (`M = M_L`, `V = V_L` in (cllt:o-gauss)). -/
theorem ost_central_hyp (hb : Bounded a A) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ)
    (prime : Bool) (X : ℝ) (L : ℕ) {M V C c' T Acen : ℝ} (hV : 0 ≤ V) (hT : T ≤ 1 / (2 * (dAlpha a A : ℝ)))
    (hAcen : 2 * |C| ≤ Acen)
    (hsm : ∀ j : ℕ, j < dAlpha a A → ∀ t : ℝ, |t| ≤ 1 / (2 * (dAlpha a A : ℝ)) →
      ‖ostPhi a P b prime X ((j : ℝ) / dAlpha a A + t) -
          ostRhoHat a A P b j₀ rS sS prime X j * eR (M * t) *
            (Real.exp (-(2 * Real.pi ^ 2 * V * t ^ 2)) : ℂ)‖ ≤
        C * (|t| * Real.log L ^ 8 + if j = 0 then 0 else Real.exp (-(c' * Real.log L ^ 2))))
    (r : Fin 1 → ℤ) (t : Fin 1 → ℝ) (ht : ‖t‖ ≤ T) :
    ‖latFourier (ostSmp (ostSample prime X)) (ostSvec a P b) (ostDm1 (dAlpha a A)) r t -
        (latMass (ostSmp (ostSample prime X)) (ostSvec a P b) (ostDm1 (dAlpha a A)) r : ℂ) *
          GelfondSarnak.e (∑ i, t i * ostCentre (M) i) *
          (Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (ostSig (V) *ᵥ t)))) : ℂ)‖ ≤
      Acen * (Real.log L ^ 8 * ‖t‖ + Real.exp (-(c' * Real.log L ^ 2))) := by
  have hd1 : 1 ≤ dAlpha a A := cost_dAlpha_pos hb
  have hd0 : (0 : ℝ) < dAlpha a A := by exact_mod_cast hd1
  have hτ : ‖t‖ = |t 0| := ost_pi_norm_one t
  have hτT : |t 0| ≤ 1 / (2 * (dAlpha a A : ℝ)) := hτ ▸ ht.trans hT
  have hδ : 0 ≤ Real.exp (-(c' * Real.log L ^ 2)) := (Real.exp_pos _).le
  have hy8 : 0 ≤ Real.log L ^ 8 := by positivity
  -- the residue mass
  have hRM := ost_resmass_of hb P b j₀ rS sS prime X (E := |C| * Real.exp (-(c' * Real.log L ^ 2)))
    (fun j hj => by
      have h := hsm j hj 0 (by rw [abs_zero]; positivity)
      rw [add_zero] at h
      exact ost_small_at_zero h hδ) (r 0)
  have hR := ost_rho_invert hb P b j₀ rS sS prime X (r 0)
  -- the Fourier transform of the residue class
  have hF := ost_res_expand prime X hd1 (fun n => ostScore a (ostV P b n))
    (fun n => eR (t 0 * (ostScore a (ostV P b n) : ℝ))) (r 0)
  simp only [← ost_phi_split] at hF
  rw [ost_latFourier_eq, ost_latMass_eq, ← hF]
  have h1 : GelfondSarnak.e (∑ i, t i * ostCentre (M) i) =
      eR (M * t 0) := by
    simp only [Fin.sum_univ_one, ostCentre]
    rw [← eR_eq_e, mul_comm]
  have h2 : 2 * Real.pi ^ 2 * (t ⬝ᵥ (ostSig (V) *ᵥ t)) =
      2 * Real.pi ^ 2 * V * t 0 ^ 2 := by
    rw [ost_sig_quad]
    ring
  rw [h1, h2]
  set d := dAlpha a A with hd
  set y8 := Real.log L ^ 8
  set δ := Real.exp (-(c' * Real.log L ^ 2))
  set EG : ℂ := eR (M * t 0) *
    (Real.exp (-(2 * Real.pi ^ 2 * V * t 0 ^ 2)) : ℂ) with hEG
  have hEGn : ‖EG‖ ≤ 1 := by
    rw [hEG, norm_mul, ost_eR_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ 2 * Real.pi ^ 2 * V * t 0 ^ 2 := by positivity
    linarith
  set Pr := ostProb prime X (fun n => (ostScore a (ostV P b n) : ℤ) ≡ r 0 [ZMOD (d : ℤ)])
  set ρ := ostRho a A P b j₀ rS sS prime X (r 0)
  set c : ℕ → ℂ := fun j => eR (-((j : ℝ) * (r 0 : ℝ) / d))
  set φ : ℕ → ℂ := fun j => ostPhi a P b prime X ((j : ℝ) / d + t 0)
  set ρh : ℕ → ℂ := fun j => ostRhoHat a A P b j₀ rS sS prime X j
  have hs : ∑ j ∈ range d, c j * (φ j - ρh j * EG) =
      ∑ j ∈ range d, c j * φ j - (∑ j ∈ range d, c j * ρh j) * EG := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have key : (d : ℂ)⁻¹ * ∑ j ∈ range d, c j * φ j - (Pr : ℂ) * (eR (M * t 0)) *
      (Real.exp (-(2 * Real.pi ^ 2 * V * t 0 ^ 2)) : ℂ) =
      (d : ℂ)⁻¹ * ∑ j ∈ range d, c j * (φ j - ρh j * EG) + ((ρ : ℂ) - Pr) * EG := by
    rw [hs, ← hR, hEG]
    ring
  rw [key]
  have hterm : ∀ j ∈ range d, ‖c j * (φ j - ρh j * EG)‖ ≤ |C| * (|t 0| * y8 + δ) := by
    intro j hj
    rw [norm_mul, ost_eR_norm, one_mul]
    have h := hsm j (Finset.mem_range.mp hj) (t 0) hτT
    rw [mul_assoc (ostRhoHat a A P b j₀ rS sS prime X j)] at h
    refine h.trans ?_
    have hite : (if j = 0 then (0 : ℝ) else δ) ≤ δ := by split_ifs <;> simp [hδ]
    have hite0 : 0 ≤ (if j = 0 then (0 : ℝ) else δ) := by split_ifs <;> simp [hδ]
    have hX0 : 0 ≤ |t 0| * y8 + if j = 0 then (0 : ℝ) else δ := by positivity
    calc C * (|t 0| * y8 + if j = 0 then 0 else δ) ≤ |C| * (|t 0| * y8 + if j = 0 then 0 else δ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hX0
      _ ≤ |C| * (|t 0| * y8 + δ) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hsum : ‖(d : ℂ)⁻¹ * ∑ j ∈ range d, c j * (φ j - ρh j * EG)‖ ≤ |C| * (|t 0| * y8 + δ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    calc (d : ℝ)⁻¹ * ‖∑ j ∈ range d, c j * (φ j - ρh j * EG)‖
        ≤ (d : ℝ)⁻¹ * (d * (|C| * (|t 0| * y8 + δ))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = |C| * (|t 0| * y8 + δ) := by field_simp
  have hmass : ‖((ρ : ℂ) - Pr) * EG‖ ≤ |C| * δ := by
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    calc |Pr - ρ| * ‖EG‖ ≤ |C| * δ * 1 :=
          mul_le_mul hRM hEGn (norm_nonneg _) (mul_nonneg (abs_nonneg _) hδ)
      _ = |C| * δ := mul_one _
  refine (norm_add_le _ _).trans ?_
  rw [hτ]
  have hC0 := abs_nonneg C
  have hA0 : 0 ≤ y8 * |t 0| + δ := by positivity
  have h3 : 2 * |C| * (y8 * |t 0| + δ) ≤ Acen * (y8 * |t 0| + δ) :=
    mul_le_mul_of_nonneg_right hAcen hA0
  have h4 : |C| * (|t 0| * y8 + δ) + |C| * δ ≤ 2 * |C| * (y8 * |t 0| + δ) := by
    have : 0 ≤ |C| * (y8 * |t 0|) := by positivity
    nlinarith
  linarith

end GelfondSarnak.LocalLaws
