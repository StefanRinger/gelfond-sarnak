import GelfondSarnak.Morphic.MRPretRegVar
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.ShortIntervals.MRTLogShortQuarter

/-!
# The pretentious case of MR Theorem 1.7: the energy of the difference with the model

Matomäki–Radziwiłł, arXiv:2007.04290v1, proof of Theorem 1.7 in the pretentious case. Let `B` be
the typical part of `f` on `(N, 2N]` (`mrtTypicalCoefficient` of `LambertDigits`) and `A` the
typical part of the model `n^{iτ}`. With `m` the mean of `f(n)n^{−iτ}` up to `N`, the difference
`b = (B − mA)/2` (restricted to `(N, 2N]`) has small short sums in mean square:

* near `τ` (`|t − τ| < U`) the energy of `D_B − mD_A` is the input `Near`
  (`halasz_near_dyadic_energy` of `LambertDigits`, applied in `Morphic/MRPretNear.lean`);
* off `τ` the energies of `D_B` and of `D_A` are each bounded separately by the
  `LambertDigits` partition into small and no-small bands (`mrt_log_energy_partition_bound`)
  and its off-center energy (`mrt_no_small_off_center_energy`), here the inputs `OB` and
  `OA`;
* the kernel lemma `mrt_dyadic_kernel_quarter_height` and the energy identity
  `mrt_literal_short_energy_dyadic` give the short sums.

Main statement: `pret_typical_energy`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Finset MeasureTheory
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

/-- The dyadic polynomial is linear in the coefficients. -/
theorem pret_dyadic_sub (b₁ b₂ : ℕ → ℂ) (c : ℂ) (N : ℕ) (t : ℝ) :
    mrtDyadicPolynomial (fun n => b₁ n - c * b₂ n) N t =
      mrtDyadicPolynomial b₁ N t - c * mrtDyadicPolynomial b₂ N t := by
  unfold mrtDyadicPolynomial mrtExponentialPolynomial
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- The phase means are linear in the function. -/
theorem pret_phaseMean_sub (F₁ F₂ : ℕ → ℂ) (c : ℂ) (u : ℝ) (k : ℕ) :
    halaszPhaseMean (fun n => F₁ n - c * F₂ n) u k =
      halaszPhaseMean F₁ u k - c * halaszPhaseMean F₂ u k := by
  unfold halaszPhaseMean
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- The dyadic polynomial only sees the coefficients on `(N, 2N]`. -/
theorem pret_dyadic_congr {b₁ b₂ : ℕ → ℂ} {N : ℕ} (h : ∀ n ∈ Ioc N (2 * N), b₁ n = b₂ n)
    (t : ℝ) : mrtDyadicPolynomial b₁ N t = mrtDyadicPolynomial b₂ N t := by
  unfold mrtDyadicPolynomial mrtExponentialPolynomial
  exact Finset.sum_congr rfl fun n hn => by simp only [h n hn]

/-- The part of the energy off the window `(τ − U, τ + U]`, from the `LambertDigits`
partition into small and no-small bands: it is at most the off-center energy plus the error
of the partition. -/
theorem pret_off_restrict {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (S : Set ℝ)
    {v N τ U E : ℝ} (hv : 0 ≤ v) (hvN : v ≤ N)
    (hpart : (∫ t in -v..v, g t) ≤ (∫ t in Set.Ioc (-v) v ∩ S, g t) + E) :
    (∫ t in Set.Ioc (-v) v \ Set.Ioc (τ - U) (τ + U), g t) ≤
      (∫ t in (Set.Ioc (-N) N ∩ S) ∩ {t | U ≤ |t - τ|}, g t) + E := by
  have hint : ∀ a b : ℝ, IntegrableOn g (Set.Ioc a b) := fun a b =>
    (hg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  set s := Set.Ioc (-v) v with hs
  set I := Set.Ioc (τ - U) (τ + U) with hI
  have h1 := integral_inter_add_sdiff (measurableSet_Ioc : MeasurableSet I) (hint (-v) v)
  have h2 := integral_inter_add_sdiff (measurableSet_Ioc : MeasurableSet I)
    ((hint (-v) v).mono_set (Set.inter_subset_left : s ∩ S ⊆ s))
  have h3 : (∫ t in (s ∩ S) ∩ I, g t) ≤ ∫ t in s ∩ I, g t :=
    setIntegral_mono_set ((hint (-v) v).mono_set Set.inter_subset_left)
      (Filter.Eventually.of_forall fun t => hg0 t)
      (Filter.Eventually.of_forall (fun t ht => ⟨ht.1.1, ht.2⟩ :
        (s ∩ S) ∩ I ⊆ s ∩ I))
  have hsub : (s ∩ S) \ I ⊆ (Set.Ioc (-N) N ∩ S) ∩ {t | U ≤ |t - τ|} := by
    intro t ht
    obtain ⟨⟨⟨ht1, ht2⟩, htS⟩, htI⟩ := ht
    refine ⟨⟨⟨by linarith, by linarith⟩, htS⟩, ?_⟩
    show U ≤ |t - τ|
    by_contra hlt
    push Not at hlt
    rw [abs_lt] at hlt
    exact htI ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  have h4 : (∫ t in (s ∩ S) \ I, g t) ≤
      ∫ t in (Set.Ioc (-N) N ∩ S) ∩ {t | U ≤ |t - τ|}, g t :=
    setIntegral_mono_set
      ((hint (-N) N).mono_set (Set.inter_subset_left.trans Set.inter_subset_left))
      (Filter.Eventually.of_forall fun t => hg0 t) (Filter.Eventually.of_forall hsub)
  have h5 : (∫ t in -v..v, g t) = ∫ t in s, g t := intervalIntegral.integral_of_le (by linarith)
  linarith

/-- The energy of `(D_B − mD_A)/2` on `[−v, v]`: the window around `τ` costs a quarter of the
near energy of `D_B − mD_A`, the rest at most half the sum of the energies of `D_B` and `D_A`
off the window (`‖m‖ ≤ 1`). -/
theorem pret_split_energy {DB DA : ℝ → ℂ} (hB : Continuous DB) (hA : Continuous DA) {m : ℂ}
    (hm : ‖m‖ ≤ 1) {v τ U Near OB OA : ℝ} (hv : 0 ≤ v) (hU : 0 ≤ U)
    (hnear : (∫ u in -U..U, ‖DB (τ + u) - m * DA (τ + u)‖ ^ 2) ≤ Near)
    (hoffB : (∫ t in Set.Ioc (-v) v \ Set.Ioc (τ - U) (τ + U), ‖DB t‖ ^ 2) ≤ OB)
    (hoffA : (∫ t in Set.Ioc (-v) v \ Set.Ioc (τ - U) (τ + U), ‖DA t‖ ^ 2) ≤ OA) :
    (∫ t in -v..v, ‖(DB t - m * DA t) / 2‖ ^ 2) ≤ Near / 4 + (OB + OA) / 2 := by
  set g : ℝ → ℝ := fun t => ‖(DB t - m * DA t) / 2‖ ^ 2 with hg
  have hgc : Continuous g := ((hB.sub (continuous_const.mul hA)).div_const 2).norm.pow 2
  have hBc : Continuous fun t => ‖DB t‖ ^ 2 := hB.norm.pow 2
  have hAc : Continuous fun t => ‖DA t‖ ^ 2 := hA.norm.pow 2
  have hint : ∀ (h : ℝ → ℝ), Continuous h → ∀ a b : ℝ, IntegrableOn h (Set.Ioc a b) :=
    fun h hh a b => (hh.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  set s := Set.Ioc (-v) v with hs
  set I := Set.Ioc (τ - U) (τ + U) with hI
  have h1 := integral_inter_add_sdiff (measurableSet_Ioc : MeasurableSet I) (hint g hgc (-v) v)
  have h5 : (∫ t in -v..v, g t) = ∫ t in s, g t := intervalIntegral.integral_of_le (by linarith)
  -- the window
  have hwin : (∫ t in s ∩ I, g t) ≤ Near / 4 := by
    have hmono : (∫ t in s ∩ I, g t) ≤ ∫ t in I, g t :=
      setIntegral_mono_set (hint g hgc _ _) (Filter.Eventually.of_forall fun t => sq_nonneg _)
        (Filter.Eventually.of_forall (Set.inter_subset_right : s ∩ I ⊆ I))
    have htr : (∫ t in I, g t) = ∫ u in -U..U, g (τ + u) := by
      rw [intervalIntegral.integral_comp_add_left g τ, show τ + -U = τ - U by ring,
        intervalIntegral.integral_of_le (by linarith)]
    have hq : (∫ u in -U..U, g (τ + u)) =
        (∫ u in -U..U, ‖DB (τ + u) - m * DA (τ + u)‖ ^ 2) / 4 := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [hg, norm_div]
      norm_num
      ring
    rw [htr, hq] at hmono
    linarith
  -- off the window
  have hoff : (∫ t in s \ I, g t) ≤ (OB + OA) / 2 := by
    have hpt : ∀ t, g t ≤ (‖DB t‖ ^ 2 + ‖DA t‖ ^ 2) / 2 := by
      intro t
      have h1 : ‖DB t - m * DA t‖ ≤ ‖DB t‖ + ‖DA t‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hm
      have h2 : ‖DB t - m * DA t‖ ^ 2 ≤ (‖DB t‖ + ‖DA t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      simp only [hg, norm_div]
      norm_num
      nlinarith [sq_nonneg (‖DB t‖ - ‖DA t‖)]
    have hsI : s \ I ⊆ s := Set.diff_subset
    have hmono : (∫ t in s \ I, g t) ≤ ∫ t in s \ I, (‖DB t‖ ^ 2 + ‖DA t‖ ^ 2) / 2 :=
      setIntegral_mono_on ((hint g hgc _ _).mono_set hsI)
        ((hint _ ((hBc.add hAc).div_const 2) _ _).mono_set hsI)
        (measurableSet_Ioc.diff measurableSet_Ioc) fun t _ => hpt t
    have hsplit : (∫ t in s \ I, (‖DB t‖ ^ 2 + ‖DA t‖ ^ 2) / 2) =
        ((∫ t in s \ I, ‖DB t‖ ^ 2) + ∫ t in s \ I, ‖DA t‖ ^ 2) / 2 := by
      rw [integral_div, integral_add ((hint _ hBc _ _).mono_set hsI)
        ((hint _ hAc _ _).mono_set hsI)]
    rw [hsplit] at hmono
    linarith
  rw [h5, ← h1]
  linarith

/-- The difference `1_{(N,2N]}(B − mA)/2` of the typical part `B` of `f` and the model `mA`. -/
def pretDiff (B A : ℕ → ℂ) (m : ℂ) (N n : ℕ) : ℂ :=
  if n ∈ Ioc N (2 * N) then (B n - m * A n) / 2 else 0

/-- MR, proof of Theorem 1.7 (pretentious case): the short sums of `b = 1_{(N,2N]}(B − mA)/2` are
small in mean square, from the near energy of `D_B − mD_A` around `τ`, the off-center energies of
`D_B` and `D_A`, and the `LambertDigits` partition errors (the same as in
`mrt_log_short_energy_quarter`). -/
theorem pret_typical_energy (B A : ℕ → ℂ) {m : ℂ} (hm : ‖m‖ ≤ 1)
    {N H : ℕ} (hH4 : 4 ≤ H) (hHN : H ≤ N)
    (hB : ∀ n ∈ Ioc N (2 * N), ‖B n‖ ≤ 1) (hA : ∀ n ∈ Ioc N (2 * N), ‖A n‖ ≤ 1)
    (SB SA : Set ℝ) {τ U ρ P Q Near OB OA : ℝ} (hU : 0 ≤ U) (hρ : 0 < ρ) (hP : 0 < P)
    (hQ : 0 ≤ Q) (hNear : 0 ≤ Near) (hOB : 0 ≤ OB) (hOA : 0 ≤ OA)
    (hpartB : ∀ v : ℝ, 0 < v → (∫ t in -v..v, ‖mrtDyadicPolynomial B N t‖ ^ 2) ≤
      (∫ t in Set.Ioc (-v) v ∩ SB, ‖mrtDyadicPolynomial B N t‖ ^ 2) +
        (33792 * Real.exp 1 * (v / N + 1) * ρ⁻¹ + 1024 * Real.exp 2 * (v * Q / N + 1) * ρ⁻¹ +
          2 * (v / N + 1) * P⁻¹))
    (hpartA : ∀ v : ℝ, 0 < v → (∫ t in -v..v, ‖mrtDyadicPolynomial A N t‖ ^ 2) ≤
      (∫ t in Set.Ioc (-v) v ∩ SA, ‖mrtDyadicPolynomial A N t‖ ^ 2) +
        (33792 * Real.exp 1 * (v / N + 1) * ρ⁻¹ + 1024 * Real.exp 2 * (v * Q / N + 1) * ρ⁻¹ +
          2 * (v / N + 1) * P⁻¹))
    (hoffB : (∫ t in (Set.Ioc (-(N : ℝ)) N ∩ SB) ∩ {t | U ≤ |t - τ|},
      ‖mrtDyadicPolynomial B N t‖ ^ 2) ≤ OB)
    (hoffA : (∫ t in (Set.Ioc (-(N : ℝ)) N ∩ SA) ∩ {t | U ≤ |t - τ|},
      ‖mrtDyadicPolynomial A N t‖ ^ 2) ≤ OA)
    (hnear : (∫ u in -U..U,
      ‖mrtDyadicPolynomial B N (τ + u) - m * mrtDyadicPolynomial A N (τ + u)‖ ^ 2) ≤ Near) :
    (∫ x in (N : ℝ)..(2 * N), ‖shortExponentialSum (pretDiff B A m N) H 0 x‖ ^ 2) /
        ((N : ℝ) * (H : ℝ) ^ 2) ≤
      (139968 / (2 * Real.pi)) *
        (12 * (Near / 4 + (OB + OA) / 2 + 33792 * Real.exp 1 * ρ⁻¹ + 2 * P⁻¹ +
          1024 * Real.exp 2 * ρ⁻¹ * (1 + Q / H)) + 2048 * Real.exp 1 / (H : ℝ) ^ 2) := by
  have hH : 0 < H := by omega
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (4 : ℝ) ≤ H := by exact_mod_cast hH4
  set b := pretDiff B A m N with hbdef
  have hD : ∀ t, mrtDyadicPolynomial b N t =
      (mrtDyadicPolynomial B N t - m * mrtDyadicPolynomial A N t) / 2 := by
    intro t
    unfold mrtDyadicPolynomial mrtExponentialPolynomial
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [hbdef, pretDiff, if_pos hn]
    ring
  have hD2 : ∀ t, mrtDyadicPolynomial b (2 * N) t = 0 := by
    intro t
    unfold mrtDyadicPolynomial mrtExponentialPolynomial
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn' : n ∉ Ioc N (2 * N) := by
      simp only [Finset.mem_Ioc] at hn ⊢
      omega
    simp only [hbdef, pretDiff, if_neg hn', zero_div, zero_mul]
  have hbb : ∀ n ∈ Ioc N (2 * N), ‖b n‖ ≤ 1 := by
    intro n hn
    simp only [hbdef, pretDiff, if_pos hn, norm_div]
    have h2 : ‖B n - m * A n‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [hB n hn, hA n hn, norm_nonneg m, norm_nonneg (A n)]
    norm_num
    linarith
  have hT : 0 < (N : ℝ) / H := by positivity
  have hTN : (N : ℝ) / H ≤ (N : ℝ) / 4 := (div_le_iff₀ hHr).mpr (by nlinarith)
  have hcB : Continuous (mrtDyadicPolynomial B N) := mrtExponentialPolynomial_continuous _ _ _
  have hcA : Continuous (mrtDyadicPolynomial A N) := mrtExponentialPolynomial_continuous _ _ _
  set δ := Near / 4 + (OB + OA) / 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set A' := δ + 33792 * Real.exp 1 * ρ⁻¹ + 2 * P⁻¹ with hA'
  set B' := 1024 * Real.exp 2 * ρ⁻¹ with hB'
  have hA0 : 0 ≤ A' := by positivity
  have hB0 : 0 ≤ B' := by positivity
  have hε : 0 ≤ A' + B' * (1 + (N : ℝ) / H * Q / N) := by positivity
  have hsmall : ∀ v, (N : ℝ) / H ≤ v → v ≤ (N : ℝ) / 4 →
      (∫ t in -v..v, ‖mrtDyadicPolynomial b N t‖ ^ 2) ≤
        (A' + B' * (1 + (N : ℝ) / H * Q / N)) * (v / ((N : ℝ) / H) + 1) := by
    intro v hv hvN
    have hv0 : 0 < v := hT.trans_le hv
    have hvN' : v ≤ N := by linarith
    set E := 33792 * Real.exp 1 * (v / N + 1) * ρ⁻¹ + 1024 * Real.exp 2 * (v * Q / N + 1) * ρ⁻¹ +
      2 * (v / N + 1) * P⁻¹ with hE
    have hoB := pret_off_restrict (hcB.norm.pow 2) (fun _ => sq_nonneg _) SB (τ := τ) (U := U)
      hv0.le hvN' (hpartB v hv0)
    have hoA := pret_off_restrict (hcA.norm.pow 2) (fun _ => sq_nonneg _) SA (τ := τ) (U := U)
      hv0.le hvN' (hpartA v hv0)
    have hsp := pret_split_energy hcB hcA hm hv0.le hU hnear
      (hoB.trans (add_le_add_left hoffB _)) (hoA.trans (add_le_add_left hoffA _))
    have heq : (∫ t in -v..v, ‖mrtDyadicPolynomial b N t‖ ^ 2) =
        ∫ t in -v..v, ‖(mrtDyadicPolynomial B N t - m * mrtDyadicPolynomial A N t) / 2‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hD]
    rw [heq]
    have hvN0 : 0 ≤ v / N := div_nonneg hv0.le hNr.le
    calc _ ≤ Near / 4 + (OB + E + (OA + E)) / 2 := hsp
      _ = δ + E := by rw [hδ]; ring
      _ ≤ A' * (v / N + 1) + B' * (v * Q / N + 1) := by
          rw [hE, hA', hB']
          nlinarith [mul_nonneg hδ0 hvN0]
      _ ≤ _ := mrt_linear_prefix_two_slopes hNr hT (by linarith) hQ hv0.le hA0 hB0
  have hker := mrt_dyadic_kernel_quarter_height b hN hbb hT hTN hε hsmall
  have hker2 : (∫ t : ℝ, mrtShortKernel ((N : ℝ) / H) t *
      ‖mrtDyadicPolynomial b (2 * N) t‖ ^ 2) = 0 := by
    simp [hD2]
  have hlit := mrt_literal_short_energy_dyadic b hH hHN
  rw [hker2, add_zero] at hlit
  apply hlit.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hTQ : (N : ℝ) / H * Q / N = Q / H := by field_simp
  have hTN2 : ((N : ℝ) / H / N) ^ 2 = 1 / (H : ℝ) ^ 2 := by field_simp
  rw [hTQ, hTN2] at hker
  have hHe : 0 ≤ 1024 * Real.exp 1 * (1 / (H : ℝ) ^ 2) := by positivity
  have hε' : 0 ≤ A' + B' * (1 + Q / H) := by positivity
  calc _ ≤ 6 * (A' + B' * (1 + Q / H)) + 1024 * Real.exp 1 * (1 / (H : ℝ) ^ 2) := hker
    _ ≤ 12 * (A' + B' * (1 + Q / H)) + 2048 * Real.exp 1 / (H : ℝ) ^ 2 := by
        have : 1024 * Real.exp 1 * (1 / (H : ℝ) ^ 2) * 2 = 2048 * Real.exp 1 / (H : ℝ) ^ 2 := by
          ring
        nlinarith
    _ = _ := by rw [hA', hB', hδ]

end

end GelfondSarnak.Morphic
