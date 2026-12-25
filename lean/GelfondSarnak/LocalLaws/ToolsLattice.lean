import GelfondSarnak.LocalLaws.ToolsLatticeExact

/-!
# Lemma `a:lattice-inversion`

Paper, `sections/local-limit-tools.tex`, Lemma `a:lattice-inversion`
("Local inversion on a fixed lattice"). The proof is the one of the paper:

* the exact identity `ν(S = k) = (∏_iD_i)∫_𝓕 ν̂_{[k]}(t)e(−t·k) dt` (`latFourier_inversion`);
* for large `L` the central cube `‖t‖_∞ ≤ T` lies in `𝓕`; outside it the off-centre bound
  contributes `≤ AL^{B−cK²} ≤ AL^{−M}` once `cK² ≥ B + M`;
* the integrated central error is `≤ A(wT + δ)(2T)^d`;
* the Gaussian integral is extended to `ℝ^d` at cost `≤ L^{−π²c₀K²}(πc₀)^{−d/2} ≤ L^{−M}·O(1)`
  once `π²c₀K² ≥ M` (`gaussTail_le`), and its Fourier transform is computed exactly
  (`gaussFourier`);
* boundedly many smaller values of `L` are covered by increasing the constant.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory
open scoped BigOperators Matrix

theorem continuous_latFourier {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {d : ℕ} {S : Ω → Fin d → ℤ} (hS : Measurable S) (Dm : Fin d → ℕ)
    (r : Fin d → ℤ) : Continuous (latFourier ν S Dm r) := by
  unfold latFourier
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro t
    exact (measurable_comp_intVec hS (fun n => e (∑ i, t i * (n i : ℝ)))).aestronglyMeasurable
  · intro t; exact ae_of_all _ fun ω => (norm_e _).le
  · exact ae_of_all _ fun ω => continuous_e''.comp (by fun_prop)

theorem latMass_le_one {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} (hν : ν Set.univ ≤ 1)
    {d : ℕ} (S : Ω → Fin d → ℤ) (Dm : Fin d → ℕ) (r : Fin d → ℤ) :
    0 ≤ latMass ν S Dm r ∧ latMass ν S Dm r ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold latMass
  have h : ν (latResidueSet S Dm r) ≤ 1 := (measure_mono (Set.subset_univ _)).trans hν
  calc (ν (latResidueSet S Dm r)).toReal ≤ (1 : ENNReal).toReal :=
        ENNReal.toReal_mono ENNReal.one_ne_top h
    _ = 1 := ENNReal.toReal_one

/-- `L^B exp(−cK² log L) ≤ L^{−M}` for `L ≥ 1`, `cK² ≥ B + M`. -/
theorem rpow_mul_exp_le {L B M q : ℝ} (hL : 1 ≤ L) (hq : B + M ≤ q) :
    L ^ B * Real.exp (-q * Real.log L) ≤ L ^ (-M) := by
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.rpow_def_of_pos hL0, Real.rpow_def_of_pos hL0, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith

/-- The large-`L` estimate of `a:lattice-inversion`, before the choice of constants. -/
theorem lattice_core {d : ℕ} {Dm : Fin d → ℕ} (hD : ∀ i, 1 ≤ Dm i) {c₀ A B c M K L : ℝ}
    (hc₀ : 0 < c₀) (hA : 0 < A) (hc : 0 < c) (hL : 3 ≤ L) (hK : 0 ≤ K)
    (hKc : B + M ≤ c * K ^ 2) (hKg : M ≤ Real.pi ^ 2 * c₀ * K ^ 2)
    (hTF : ∀ i, K * Real.sqrt (Real.log L / L) ≤ 1 / (2 * (Dm i : ℝ)))
    {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν] (hν : ν Set.univ ≤ 1)
    {S : Ω → Fin d → ℤ} (hS : Measurable S) (m : Fin d → ℝ) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (hpos : ∀ x : Fin d → ℝ, c₀ * L * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (Sig *ᵥ x)) {w δ : ℝ}
    (hw : 0 ≤ w) (hδ : 0 ≤ δ)
    (hoff : ∀ r : Fin d → ℤ, ∀ t ∈ latFundamental Dm,
      ‖latFourier ν S Dm r t‖ ≤ A * L ^ B * Real.exp (-c * L * ‖t‖ ^ 2))
    (hcen : ∀ r : Fin d → ℤ, ∀ t : Fin d → ℝ, ‖t‖ ≤ K * Real.sqrt (Real.log L / L) →
      ‖latFourier ν S Dm r t -
          (latMass ν S Dm r : ℂ) * e (∑ i, t i * m i) *
            (Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (Sig *ᵥ t)))) : ℂ)‖ ≤
        A * (w * ‖t‖ + δ))
    (k : Fin d → ℤ) :
    ‖(((ν (S ⁻¹' {k})).toReal : ℝ) : ℂ) -
        (((∏ i, (Dm i : ℝ)) : ℝ) : ℂ) * (latMass ν S Dm k : ℂ) *
          ∫ t, gaussIntegrand Sig (fun i => m i - (k i : ℝ)) t‖ ≤
      (∏ i, (Dm i : ℝ)) * (Real.sqrt (1 / (Real.pi * c₀)) ^ d * L ^ (-M) +
        A * (w * (K * Real.sqrt (Real.log L / L)) + δ) *
          (2 * (K * Real.sqrt (Real.log L / L))) ^ d + A * L ^ (-M)) := by
  set T := K * Real.sqrt (Real.log L / L) with hT_def
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hT0 : 0 ≤ T := by positivity
  have hT2 : T ^ 2 * L = K ^ 2 * Real.log L := by
    rw [hT_def, mul_pow, Real.sq_sqrt (div_nonneg hlog hL0.le)]
    field_simp
  set Dprod : ℝ := ∏ i, (Dm i : ℝ) with hDprod
  have hDprod0 : 0 ≤ Dprod := Finset.prod_nonneg fun i _ => by positivity
  set F := latFundamental Dm with hF_def
  set Q : Set (Fin d → ℝ) := {t | ‖t‖ ≤ T} with hQ_def
  have hQm : MeasurableSet Q := measurableSet_le continuous_norm.measurable measurable_const
  have hQF : Q ⊆ F := by
    intro t ht i
    have h1 : |t i| ≤ ‖t‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm t i
    exact h1.trans ((show ‖t‖ ≤ T from ht).trans (hTF i))
  set φ : (Fin d → ℝ) → ℂ := fun t => latFourier ν S Dm k t * e (-∑ i, t i * (k i : ℝ))
    with hφ_def
  have hφc : Continuous φ :=
    (continuous_latFourier ν hS Dm k).mul (continuous_e''.comp (by fun_prop))
  have hφF : IntegrableOn φ F := hφc.continuousOn.integrableOn_compact
    (isCompact_latFundamental Dm)
  set x : Fin d → ℝ := fun i => m i - (k i : ℝ) with hx_def
  set gI := gaussIntegrand Sig x with hgI_def
  have hc₀L : 0 < c₀ * L := by positivity
  have hgI : Integrable gI := integrable_gaussIntegrand hc₀L hpos x
  set ρ := latMass ν S Dm k with hρ_def
  obtain ⟨hρ0, hρ1⟩ := latMass_le_one hν S Dm k
  -- the identities
  have hex := latFourier_inversion ν hS hD k
  have hsplit : ∫ t in F, φ t = (∫ t in Q, φ t) + ∫ t in F \ Q, φ t := by
    rw [← integral_inter_add_sdiff hQm hφF, Set.inter_eq_right.2 hQF]
  have hcentral : ∫ t in Q, φ t =
      (ρ : ℂ) * (∫ t in Q, gI t) + ∫ t in Q, (φ t - (ρ : ℂ) * gI t) := by
    rw [integral_sub (hφF.mono_set hQF) (hgI.integrableOn.const_mul _), integral_const_mul]
    ring
  have hQc : Qᶜ = {t : Fin d → ℝ | T < ‖t‖} := by
    ext t; simp [hQ_def, not_le]
  have hgauss : ∫ t in Q, gI t = (∫ t, gI t) - ∫ t in {t : Fin d → ℝ | T < ‖t‖}, gI t := by
    rw [← hQc, ← integral_add_compl hQm hgI]; ring
  have hdiff : (((ν (S ⁻¹' {k})).toReal : ℝ) : ℂ) - ((Dprod : ℝ) : ℂ) * (ρ : ℂ) * ∫ t, gI t =
      ((Dprod : ℝ) : ℂ) * (-(ρ : ℂ) * (∫ t in {t : Fin d → ℝ | T < ‖t‖}, gI t) +
        (∫ t in Q, (φ t - (ρ : ℂ) * gI t)) + ∫ t in F \ Q, φ t) := by
    rw [hex]
    simp only [hφ_def] at hsplit hcentral ⊢
    rw [hsplit, hcentral, hgauss]
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hDprod0]
  apply mul_le_mul_of_nonneg_left _ hDprod0
  -- bound 1: the Gaussian tail
  have hb1 : ‖-(ρ : ℂ) * (∫ t in {t : Fin d → ℝ | T < ‖t‖}, gI t)‖ ≤
      Real.sqrt (1 / (Real.pi * c₀)) ^ d * L ^ (-M) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
    have htail := gaussTail_le hc₀L hpos x hT0
    have he : Real.exp (-(Real.pi ^ 2 * (c₀ * L)) * T ^ 2) ≤ L ^ (-M) := by
      rw [Real.rpow_def_of_pos hL0]
      apply Real.exp_le_exp.2
      have : Real.pi ^ 2 * (c₀ * L) * T ^ 2 = Real.pi ^ 2 * c₀ * K ^ 2 * Real.log L := by
        linear_combination (Real.pi ^ 2 * c₀) * hT2
      nlinarith
    have hs : Real.sqrt (Real.pi / (Real.pi ^ 2 * (c₀ * L))) ^ d ≤
        Real.sqrt (1 / (Real.pi * c₀)) ^ d := by
      apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
      apply Real.sqrt_le_sqrt
      rw [show Real.pi / (Real.pi ^ 2 * (c₀ * L)) = 1 / (Real.pi * c₀) / L by
        field_simp]
      exact div_le_self (by positivity) hL1
    calc ρ * ‖∫ t in {t : Fin d → ℝ | T < ‖t‖}, gI t‖
        ≤ 1 * ‖∫ t in {t : Fin d → ℝ | T < ‖t‖}, gI t‖ :=
          mul_le_mul_of_nonneg_right hρ1 (norm_nonneg _)
      _ ≤ Real.exp (-(Real.pi ^ 2 * (c₀ * L)) * T ^ 2) *
            Real.sqrt (Real.pi / (Real.pi ^ 2 * (c₀ * L))) ^ d := by rw [one_mul]; exact htail
      _ ≤ L ^ (-M) * Real.sqrt (1 / (Real.pi * c₀)) ^ d :=
          mul_le_mul he hs (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  -- bound 2: the central error
  have hvolQ : volume Q = ENNReal.ofReal ((2 * T) ^ d) := by
    have : Q = Metric.closedBall (0 : Fin d → ℝ) T := by
      ext t; simp [hQ_def, mem_closedBall_zero_iff]
    rw [this, Real.volume_pi_closedBall 0 hT0, Fintype.card_fin]
  have hb2 : ‖∫ t in Q, (φ t - (ρ : ℂ) * gI t)‖ ≤ A * (w * T + δ) * (2 * T) ^ d := by
    have hfin : volume Q < ⊤ := by rw [hvolQ]; exact ENNReal.ofReal_lt_top
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := A * (w * T + δ)) hfin
      (f := fun t => φ t - (ρ : ℂ) * gI t) (fun t ht => by
        have htT : ‖t‖ ≤ T := ht
        have hpt : φ t - (ρ : ℂ) * gI t = (latFourier ν S Dm k t -
            (latMass ν S Dm k : ℂ) * e (∑ i, t i * m i) *
              (Real.exp (-(2 * Real.pi ^ 2 * (t ⬝ᵥ (Sig *ᵥ t)))) : ℂ)) *
            e (-∑ i, t i * (k i : ℝ)) := by
          simp only [hφ_def, hgI_def, gaussIntegrand, hx_def, hρ_def]
          have : e (∑ i, t i * (m i - (k i : ℝ))) =
              e (∑ i, t i * m i) * e (-∑ i, t i * (k i : ℝ)) := by
            rw [← e_add]; congr 1
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]; ring
        rw [hpt, norm_mul, norm_e, mul_one]
        refine (hcen k t htT).trans ?_
        apply mul_le_mul_of_nonneg_left _ hA.le
        nlinarith [norm_nonneg t])
    rw [measureReal_def, hvolQ, ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  -- bound 3: off the central cube
  have hb3 : ‖∫ t in F \ Q, φ t‖ ≤ A * L ^ (-M) := by
    have hball : F \ Q ⊆ Metric.closedBall (0 : Fin d → ℝ) (1 / 2) := by
      intro t ht
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      have h := ht.1 i
      have hDi : (1 : ℝ) ≤ Dm i := by exact_mod_cast hD i
      calc |t i| ≤ 1 / (2 * (Dm i : ℝ)) := h
        _ ≤ 1 / 2 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
    have hvol1 : volume (Metric.closedBall (0 : Fin d → ℝ) (1 / 2)) = 1 := by
      rw [Real.volume_pi_closedBall 0 (by norm_num)]; norm_num
    have hfin : volume (F \ Q) < ⊤ :=
      lt_of_le_of_lt (measure_mono hball) (by rw [hvol1]; exact ENNReal.one_lt_top)
    have hbd : ∀ t ∈ F \ Q, ‖φ t‖ ≤ A * L ^ B * Real.exp (-(c * K ^ 2) * Real.log L) := by
      intro t ht
      have htF : t ∈ F := ht.1
      have htQ : T < ‖t‖ := lt_of_not_ge ht.2
      simp only [hφ_def]
      rw [norm_mul, norm_e, mul_one]
      refine (hoff k t htF).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.2
      have h1 : T ^ 2 ≤ ‖t‖ ^ 2 := pow_le_pow_left₀ hT0 htQ.le 2
      have h2 : c * K ^ 2 * Real.log L = c * (T ^ 2 * L) := by rw [hT2]; ring
      have h3 : c * L * T ^ 2 ≤ c * L * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      nlinarith
    have h := norm_setIntegral_le_of_norm_le_const hfin hbd
    have hvolle : volume.real (F \ Q) ≤ 1 := by
      rw [measureReal_def]
      calc (volume (F \ Q)).toReal ≤
            (volume (Metric.closedBall (0 : Fin d → ℝ) (1 / 2))).toReal :=
          ENNReal.toReal_mono (by rw [hvol1]; exact ENNReal.one_ne_top) (measure_mono hball)
        _ = 1 := by rw [hvol1, ENNReal.toReal_one]
    calc ‖∫ t in F \ Q, φ t‖ ≤ A * L ^ B * Real.exp (-(c * K ^ 2) * Real.log L) *
          volume.real (F \ Q) := h
      _ ≤ A * L ^ B * Real.exp (-(c * K ^ 2) * Real.log L) * 1 :=
          mul_le_mul_of_nonneg_left hvolle (by positivity)
      _ = A * (L ^ B * Real.exp (-(c * K ^ 2) * Real.log L)) := by ring
      _ ≤ A * L ^ (-M) := mul_le_mul_of_nonneg_left (rpow_mul_exp_le hL1 hKc) hA.le
  calc ‖-(ρ : ℂ) * (∫ t in {t : Fin d → ℝ | T < ‖t‖}, gI t) +
        (∫ t in Q, (φ t - (ρ : ℂ) * gI t)) + ∫ t in F \ Q, φ t‖
      ≤ ‖-(ρ : ℂ) * (∫ t in {t : Fin d → ℝ | T < ‖t‖}, gI t)‖ +
          ‖∫ t in Q, (φ t - (ρ : ℂ) * gI t)‖ + ‖∫ t in F \ Q, φ t‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := add_le_add (add_le_add hb1 hb2) hb3

theorem le_sq_of_sqrt_le {x K : ℝ} (h : Real.sqrt x ≤ K) : x ≤ K ^ 2 := by
  by_cases hx : 0 ≤ x
  · calc x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx).symm
      _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  · have : 0 ≤ K ^ 2 := sq_nonneg K
    linarith

/-- Paper: Lemma `a:lattice-inversion` ("Local inversion on a fixed lattice"). -/
theorem latticeInversion_holds : LatticeInversionStatement := by
  intro d hd Dm hD c₀ C₀ A B c M hc₀ hC₀ hA hB hc hM
  refine ⟨max 1 (max (Real.sqrt ((B + M) / c)) (Real.sqrt (M / (Real.pi ^ 2 * c₀)))), ?_⟩
  intro K hK
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hK0 : 0 ≤ K := by linarith
  have hKc : B + M ≤ c * K ^ 2 := by
    have h := le_sq_of_sqrt_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK)
    rw [div_le_iff₀ hc] at h; linarith
  have hKg : M ≤ Real.pi ^ 2 * c₀ * K ^ 2 := by
    have h := le_sq_of_sqrt_le (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK)
    rw [div_le_iff₀ (by positivity)] at h; linarith
  set Dprod : ℝ := ∏ i, (Dm i : ℝ) with hDprod
  have hDprod0 : 0 ≤ Dprod := Finset.prod_nonneg fun i _ => by positivity
  set Dsum : ℝ := ∑ i, (Dm i : ℝ) with hDsum
  have hDi : ∀ i, (Dm i : ℝ) ≤ Dsum := fun i =>
    Finset.single_le_sum (f := fun j => (Dm j : ℝ)) (fun j _ => by positivity)
      (Finset.mem_univ i)
  set G₀ := Real.sqrt (1 / (Real.pi * c₀)) ^ d with hG₀
  set Cbig := Dprod * (G₀ + 2 ^ d * A + A) with hCbig
  set L₁ := max 3 (64 * K ^ 4 * Dsum ^ 4) with hL₁
  set G₃ := 1 + Dprod * Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * c₀)) ^ d with hG₃
  refine ⟨max Cbig (G₃ * L₁ ^ M), ?_⟩
  intro L hL Ω _ ν hν S hSm m Sig hSym hSig w δ hw hδ hoff hcen k
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hν ENNReal.one_lt_top⟩
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  set T := K * Real.sqrt (Real.log L / L) with hT_def
  have hT0 : 0 ≤ T := by positivity
  have hpos : ∀ x : Fin d → ℝ, c₀ * L * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (Sig *ᵥ x) := fun x => (hSig x).1
  have hc₀L : 0 < c₀ * L := by positivity
  have hLM : 0 < L ^ (-M) := Real.rpow_pos_of_pos hL0 _
  set E := w * T ^ (d + 1) + δ * T ^ d + L ^ (-M) with hE
  have hE0 : L ^ (-M) ≤ E := by
    have : 0 ≤ w * T ^ (d + 1) := by positivity
    have : 0 ≤ δ * T ^ d := by positivity
    linarith
  set ρ := latMass ν S Dm k with hρ
  obtain ⟨hρ0, hρ1⟩ := latMass_le_one hν S Dm k
  -- the main term
  set y : Fin d → ℝ := fun i => (k i : ℝ) - m i with hy
  obtain ⟨hval0, hval1⟩ := gaussValue_bounds hSym hc₀L hpos y
  have hmain_eq : latGaussMain Dm ρ m Sig k = Dprod * ρ *
      (1 / ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt Sig.det) *
        Real.exp (-(1 / 2) * (y ⬝ᵥ (Sig⁻¹ *ᵥ y)))) := by
    unfold latGaussMain; rw [hy]; ring
  by_cases hLL : L₁ ≤ L
  · -- large `L`
    have hL64 : 64 * K ^ 4 * Dsum ^ 4 ≤ L := le_trans (le_max_right _ _) hLL
    have hTF : ∀ i, T ≤ 1 / (2 * (Dm i : ℝ)) := by
      intro i
      have hDi1 : (1 : ℝ) ≤ Dm i := by exact_mod_cast hD i
      have hsqrtL : 8 * K ^ 2 * Dsum ^ 2 ≤ Real.sqrt L := by
        calc 8 * K ^ 2 * Dsum ^ 2 = Real.sqrt ((8 * K ^ 2 * Dsum ^ 2) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt L := Real.sqrt_le_sqrt (by nlinarith)
      have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
        have := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 1 / 2)
        rw [← Real.sqrt_eq_rpow] at this
        linarith
      have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
      have hT2 : T ^ 2 = K ^ 2 * (Real.log L / L) := by
        rw [hT_def, mul_pow, Real.sq_sqrt (div_nonneg hlog hL0.le)]
      have hLsq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL0.le).symm
      have hb : 0 < 1 / (2 * (Dm i : ℝ)) := by positivity
      have hsq : T ^ 2 ≤ (1 / (2 * (Dm i : ℝ))) ^ 2 := by
        rw [hT2]
        have hDsq : (Dm i : ℝ) ^ 2 ≤ Dsum ^ 2 := pow_le_pow_left₀ (by positivity) (hDi i) 2
        rw [div_pow, one_pow, mul_pow, le_div_iff₀ (by positivity)]
        calc K ^ 2 * (Real.log L / L) * (2 ^ 2 * (Dm i : ℝ) ^ 2)
            ≤ K ^ 2 * (2 * Real.sqrt L / L) * (2 ^ 2 * Dsum ^ 2) := by
              apply mul_le_mul _ (by nlinarith) (by positivity) (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact div_le_div_of_nonneg_right hlogL hL0.le
          _ = 8 * K ^ 2 * Dsum ^ 2 / Real.sqrt L := by
              have hfrac : 2 * Real.sqrt L / L = 2 / Real.sqrt L := by
                rw [div_eq_div_iff hL0.ne' hsL.ne', mul_assoc, Real.mul_self_sqrt hL0.le]
              rw [hfrac]; field_simp; ring
          _ ≤ 1 := by rw [div_le_one hsL]; exact hsqrtL
      exact le_of_pow_le_pow_left₀ two_ne_zero hb.le hsq
    have hcore := lattice_core hD hc₀ hA hc hL hK0 hKc hKg hTF ν hν hSm m Sig hpos hw hδ hoff
      hcen k
    obtain ⟨_, hft⟩ := gaussFourier hSym hc₀L hpos (fun i => m i - (k i : ℝ))
    have hyneg : y ⬝ᵥ (Sig⁻¹ *ᵥ y) =
        (fun i => m i - (k i : ℝ)) ⬝ᵥ (Sig⁻¹ *ᵥ fun i => m i - (k i : ℝ)) := by
      have : y = -(fun i => m i - (k i : ℝ)) := by funext i; simp [hy]
      rw [this, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    have hcomplex : ((latGaussMain Dm ρ m Sig k : ℝ) : ℂ) = ((Dprod : ℝ) : ℂ) * (ρ : ℂ) *
        ∫ t, gaussIntegrand Sig (fun i => m i - (k i : ℝ)) t := by
      unfold gaussIntegrand
      rw [hft, hmain_eq, hyneg]
      push_cast; ring
    have habs : |(ν (S ⁻¹' {k})).toReal - latGaussMain Dm ρ m Sig k| =
        ‖(((ν (S ⁻¹' {k})).toReal : ℝ) : ℂ) - ((Dprod : ℝ) : ℂ) * (ρ : ℂ) *
          ∫ t, gaussIntegrand Sig (fun i => m i - (k i : ℝ)) t‖ := by
      rw [← hcomplex, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [habs]
    refine hcore.trans ?_
    have hexp : Dprod * (G₀ * L ^ (-M) + A * (w * T + δ) * (2 * T) ^ d + A * L ^ (-M)) =
        Dprod * ((G₀ + A) * L ^ (-M) + 2 ^ d * A * (w * T ^ (d + 1) + δ * T ^ d)) := by
      rw [mul_pow, pow_succ]; ring
    rw [hexp]
    have hG0 : 0 ≤ G₀ := by positivity
    have hT1 : 0 ≤ w * T ^ (d + 1) + δ * T ^ d := by positivity
    have h2A : 0 ≤ 2 ^ d * A := by positivity
    calc Dprod * ((G₀ + A) * L ^ (-M) + 2 ^ d * A * (w * T ^ (d + 1) + δ * T ^ d))
        ≤ Dprod * ((G₀ + 2 ^ d * A + A) * E) := by
          apply mul_le_mul_of_nonneg_left _ hDprod0
          have hsplitE : (G₀ + 2 ^ d * A + A) * E = (G₀ + A) * L ^ (-M) +
              2 ^ d * A * (w * T ^ (d + 1) + δ * T ^ d) +
              ((G₀ + A) * (w * T ^ (d + 1) + δ * T ^ d) + 2 ^ d * A * L ^ (-M)) := by
            rw [hE]; ring
          have hrest : 0 ≤ (G₀ + A) * (w * T ^ (d + 1) + δ * T ^ d) + 2 ^ d * A * L ^ (-M) :=
            add_nonneg (mul_nonneg (by linarith) hT1) (mul_nonneg h2A hLM.le)
          linarith
      _ = Cbig * E := by rw [hCbig]; ring
      _ ≤ max Cbig (G₃ * L₁ ^ M) * E :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · -- small `L`: boundedly many values, covered by the constant
    have hLL' : L ≤ L₁ := le_of_lt (not_le.1 hLL)
    have hnu : (ν (S ⁻¹' {k})).toReal ≤ 1 := by
      have h : ν (S ⁻¹' {k}) ≤ 1 := (measure_mono (Set.subset_univ _)).trans hν
      calc (ν (S ⁻¹' {k})).toReal ≤ (1 : ENNReal).toReal :=
            ENNReal.toReal_mono ENNReal.one_ne_top h
        _ = 1 := ENNReal.toReal_one
    have hnu0 : 0 ≤ (ν (S ⁻¹' {k})).toReal := ENNReal.toReal_nonneg
    have hs : Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * (c₀ * L))) ^ d ≤
        Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * c₀)) ^ d := by
      apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
      apply Real.sqrt_le_sqrt
      rw [show Real.pi / (2 * Real.pi ^ 2 * (c₀ * L)) = Real.pi / (2 * Real.pi ^ 2 * c₀) / L by
        field_simp]
      exact div_le_self (by positivity) hL1
    set V := 1 / ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt Sig.det) *
        Real.exp (-(1 / 2) * (y ⬝ᵥ (Sig⁻¹ *ᵥ y))) with hV
    have hmain0 : 0 ≤ latGaussMain Dm ρ m Sig k := by
      rw [hmain_eq]; exact mul_nonneg (mul_nonneg hDprod0 hρ0) hval0
    have hmain1 : latGaussMain Dm ρ m Sig k ≤
        Dprod * Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * c₀)) ^ d := by
      rw [hmain_eq]
      calc Dprod * ρ * V ≤ Dprod * 1 * V := by
            apply mul_le_mul_of_nonneg_right _ hval0
            exact mul_le_mul_of_nonneg_left hρ1 hDprod0
        _ ≤ Dprod * 1 * Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * c₀)) ^ d :=
            mul_le_mul_of_nonneg_left (hval1.trans hs) (by linarith)
        _ = _ := by ring
    have hG3 : |(ν (S ⁻¹' {k})).toReal - latGaussMain Dm ρ m Sig k| ≤ G₃ := by
      rw [abs_le]; constructor <;> · rw [hG₃]; linarith
    have hratio : 1 ≤ L₁ ^ M * L ^ (-M) := by
      rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 _),
        one_mul]
      exact Real.rpow_le_rpow hL0.le hLL' hM.le
    have hG30 : 0 ≤ G₃ := by rw [hG₃]; positivity
    calc |(ν (S ⁻¹' {k})).toReal - latGaussMain Dm ρ m Sig k| ≤ G₃ := hG3
      _ ≤ G₃ * (L₁ ^ M * L ^ (-M)) := le_mul_of_one_le_right hG30 hratio
      _ = G₃ * L₁ ^ M * L ^ (-M) := by ring
      _ ≤ max Cbig (G₃ * L₁ ^ M) * E := by
          apply mul_le_mul (le_max_right _ _) hE0 hLM.le
          exact le_trans (by positivity) (le_max_right _ _)

end GelfondSarnak.LocalLaws
