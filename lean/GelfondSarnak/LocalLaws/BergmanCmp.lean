import GelfondSarnak.LocalLaws.BergmanCmpAsymp
import GelfondSarnak.LocalLaws.BlockModes

/-!
# Lemma `cllt:bgcompare`

Paper, `pisot-laws.tex`, Lemma `cllt:bgcompare` (Section `cllt:bgcentral`): for
`1 ≤ j ≤ (log L)²`, `|E_X Z^j − E (Z_m^*)^j| ≪ (CL)^j exp(−c (log L)³)`.

Proof (assembly). Expand both moments over the `m^j` tuples of central pairs
(`bgcf_sample_expand`, `bgcf_model_expand`); for each tuple compare sample and model chain by
`bgcf_tuple`, with the parameters `R = 12⌈ℓ³⌉ + 12`, `K = ⌈exp(400(ℓ³ + 1))⌉`, `ℓ = log L`, and
Lemma `cllt:blockmodeslemma` (`blockModes_holds`, `D₀ = 5`) at the scale `w = ℓ⁶` for the nonzero
modes. All error terms are `O(j² exp(−c ℓ³))` (`BergmanCmpAsymp.lean`).

Deviation from the paper: the paper uses the window half-width `R ≍ (log L)³` and "the trial
estimate of Section `cllt:bgtransfer`" for the failure probability; here the failure probability is
bounded directly on the stationary binary chain (`bgcb_fail_stat`: disjoint blocks of six digits,
each a marker `01000` with conditional probability at least `φ^{−5}`), on both the model and the
Haar side. The constant `c` is `min(−log(1 − φ^{−5}), 1)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Filter GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ## Numerical steps of the assembly -/

theorem bgcz_exp3 : (14 : ℝ) ≤ Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [e]
  have h0 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
  have h1 : (7.29 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  nlinarith

theorem bgcz_logX (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) (X : ℝ) :
    Real.log X = bgL P X * Real.log φ / P.natDegree := by
  have hlφ : 0 < Real.log φ := by linarith [bgca_logphi.1]
  have hs0 : (0 : ℝ) < P.natDegree := by
    have : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hdeg
    linarith
  rw [bgca_L_eq]; field_simp

/-- The sample is large: `B_X ≥ exp(ℓ³)` once `ℓ = log L ≥ 768 s`. -/
theorem bgcz_size (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) (primes : Bool) {X : ℝ}
    (hX4 : 4 ≤ X) (hLpos : 0 < bgL P X) (hℓ1 : 1 ≤ Real.log (bgL P X))
    (hℓs : 768 * (P.natDegree : ℝ) ≤ Real.log (bgL P X)) :
    Real.exp (Real.log (bgL P X) ^ 3) ≤ bgSampleSize primes X := by
  refine le_trans ?_ (bgca_sample_size primes hX4)
  have hXpos : 0 < X := by linarith
  set L := bgL P X with hL
  set ℓ := Real.log L with hℓ
  set s : ℝ := (P.natDegree : ℝ) with hs
  have hs1 : (1 : ℝ) ≤ s := by simp only [hs]; exact_mod_cast hdeg
  have hlφ := bgca_logphi
  have hLexp : L = Real.exp ℓ := (Real.exp_log hLpos).symm
  have hℓpos : 0 ≤ ℓ := by linarith
  have hL4 : ℓ ^ 4 / 24 ≤ L := by
    rw [hLexp]
    have := Real.pow_div_factorial_le_exp ℓ hℓpos 4
    have e : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [e] at this; exact this
  have hlogX : Real.log X = L * Real.log φ / s := bgcz_logX P hdeg X
  have hlogX' : L / (4 * s) ≤ Real.log X := by
    rw [hlogX]
    have : L / (4 * s) = (L / s) * (1 / 4) := by field_simp
    rw [this, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hlφ.1 (by positivity)
  have hℓ3 : (1 : ℝ) ≤ ℓ ^ 3 := one_le_pow₀ hℓ1
  have hA : ℓ ^ 3 + 3 ≤ Real.log X / 2 := by
    have h1 : 768 * s * ℓ ^ 3 ≤ ℓ ^ 4 := by
      have : ℓ ^ 4 = ℓ * ℓ ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hℓs (by positivity)
    have h2 : 192 * s * (ℓ ^ 3 + 3) ≤ ℓ ^ 4 := by nlinarith
    have h3 : 8 * s * (ℓ ^ 3 + 3) ≤ L := by nlinarith
    have h4 : (ℓ ^ 3 + 3) ≤ L / (4 * s) / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]; linarith
    linarith
  have hsq : √X = Real.exp (Real.log X / 2) := by
    rw [← Real.log_sqrt hXpos.le, Real.exp_log (Real.sqrt_pos.mpr hXpos)]
  have h14 : Real.log 14 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact bgcz_exp3
  rw [hsq, le_div_iff₀ (by norm_num)]
  calc Real.exp (ℓ ^ 3) * 14 = Real.exp (ℓ ^ 3 + Real.log 14) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (Real.log X / 2) := Real.exp_le_exp.mpr (by linarith)

/-- The frequencies of `bgcf_tuple` lie in the range of Lemma `cllt:blockmodeslemma`:
`j K φ^{i_top + R + 2} ≤ X^s φ^{−w/2}`, `w = ℓ⁶`. -/
theorem bgcz_range (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) {X : ℝ} (hXpos : 0 < X)
    (hLpos : 0 < bgL P X) (hℓ9 : 9 ≤ Real.log (bgL P X)) {j itop : ℕ}
    (hjℓ : (j : ℝ) ≤ Real.log (bgL P X) ^ 2)
    (hitop : (itop : ℝ) ≤ bgL P X - Real.log (bgL P X) ^ 7) :
    (j : ℝ) * bgcParK (Real.log (bgL P X)) * φ ^ (itop + bgcParR (Real.log (bgL P X)) + 2) ≤
      X ^ P.natDegree * φ ^ (-(Real.log (bgL P X) ^ 6 / 2)) := by
  set L := bgL P X with hL
  set ℓ := Real.log L with hℓ
  have hlφ := bgca_logphi
  have e1 : φ ^ (itop + bgcParR ℓ + 2) ≤ Real.exp (L * Real.log φ) *
      Real.exp ((bgcParR ℓ + 2 - ℓ ^ 7) * Real.log φ) := by
    rw [bgca_phi_pow, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith
  have e2 : Real.exp (L * Real.log φ) = X ^ P.natDegree := by
    have : L * Real.log φ = P.natDegree * Real.log X := by
      have hlφ' : Real.log φ ≠ 0 := by linarith
      have hs0 : (P.natDegree : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hdeg
        linarith
      rw [bgcz_logX P hdeg X, ← hL]; field_simp
    rw [this, Real.exp_nat_mul, Real.exp_log hXpos]
  have e3 : φ ^ (-(ℓ ^ 6 / 2)) = Real.exp (Real.log φ * (-(ℓ ^ 6 / 2))) := by
    rw [Real.rpow_def_of_pos Real.goldenRatio_pos]
  rw [e3]
  have hQ5 := bgca_Q5 hℓ9 hjℓ
  have hjK : (0 : ℝ) ≤ j * bgcParK ℓ := by positivity
  calc (j : ℝ) * bgcParK ℓ * φ ^ (itop + bgcParR ℓ + 2) ≤ (j : ℝ) * bgcParK ℓ *
        (Real.exp (L * Real.log φ) * Real.exp ((bgcParR ℓ + 2 - ℓ ^ 7) * Real.log φ)) :=
        mul_le_mul_of_nonneg_left e1 hjK
    _ = X ^ P.natDegree * ((j : ℝ) * bgcParK ℓ *
          Real.exp ((bgcParR ℓ + 2 - ℓ ^ 7) * Real.log φ)) := by rw [e2]; ring
    _ ≤ X ^ P.natDegree * Real.exp (Real.log φ * (-(ℓ ^ 6 / 2))) :=
        mul_le_mul_of_nonneg_left hQ5 (by positivity)

/-- The error of one tuple, `bgcErr`, is at most `j D₁ exp(−ℓ³)`. -/
theorem bgcz_err {C₀ B₁ Cb cbm ℓ : ℝ} (hC₀ : 0 ≤ C₀) (hB₁ : 1 ≤ B₁) (hCb : 0 ≤ Cb)
    (P : Polynomial ℚ) (primes : Bool) (X : ℝ) {j j' m itop n₀ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hcbm : 1605 ≤ cbm * ℓ) (hjℓ : (j : ℝ) ≤ ℓ ^ 2) (hj'1 : 1 ≤ j') (hj'j : j' ≤ j)
    (hℓ7 : 14 * ℓ ^ 3 + 25 ≤ ℓ ^ 7)
    (hlo : ℓ ^ 7 + 1 ≤ ((itop + 2 - 2 * m - bgcParR ℓ : ℕ) : ℝ) + bgcParR ℓ)
    (hneg : 2 * (bgcNeg P primes X : ℝ) / bgSampleSize primes X ≤ 2 * n₀ * Real.exp (-(ℓ ^ 3))) :
    bgcErr C₀ B₁ P primes X j' (bgcParR ℓ) m itop (bgcParK ℓ) (Cb * Real.exp (-(cbm * ℓ ^ 6))) ≤
      j * (C₀ * (B₁ + Cb) + Cb + 1 + 2 * n₀) * Real.exp (-(ℓ ^ 3)) := by
  unfold bgcErr
  set R := bgcParR ℓ with hR
  set K := bgcParK ℓ with hK
  set η := Cb * Real.exp (-(cbm * ℓ ^ 6)) with hη
  set e := Real.exp (-(ℓ ^ 3)) with he
  have hℓpos : 0 ≤ ℓ := by linarith
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hη0 : 0 ≤ η := by positivity
  have h1 : B₁ * φ ^ (2 * R) * (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ B₁ * e := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (bgca_Q1 hℓpos) (by linarith)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hKb : (1 : ℝ) ≤ 2 * (K : ℝ) + 1 := by linarith
  have h2 : (2 * (K : ℝ) + 1) ^ (2 * j') * η ≤ Cb * e := by
    have a1 : (2 * (K : ℝ) + 1) ^ (2 * j') ≤ (2 * (K : ℝ) + 1) ^ (2 * j) :=
      pow_le_pow_right₀ hKb (by omega)
    have a2 := bgca_Q2 hℓ1 hjℓ
    have a3 := bgca_Q6 hℓ1 hcbm
    calc (2 * (K : ℝ) + 1) ^ (2 * j') * η ≤ Real.exp (1604 * ℓ ^ 5) * η :=
          mul_le_mul_of_nonneg_right (a1.trans a2) hη0
      _ = Cb * (Real.exp (1604 * ℓ ^ 5) * Real.exp (-(cbm * ℓ ^ 6))) := by rw [hη]; ring
      _ ≤ Cb * e := mul_le_mul_of_nonneg_left a3 hCb
  have h3 : (K : ℝ) ^ 2 * η ≤ (2 * (K : ℝ) + 1) ^ (2 * j') * η := by
    refine mul_le_mul_of_nonneg_right ?_ hη0
    calc (K : ℝ) ^ 2 ≤ (2 * (K : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hK0 (by linarith) 2
      _ ≤ (2 * (K : ℝ) + 1) ^ (2 * j') := pow_le_pow_right₀ hKb (by omega)
  have h4 : (φ ^ 2)⁻¹ ^ (itop + 2 - 2 * m - R) ≤ e := by
    refine (bgca_Q3 _).trans (Real.exp_le_exp.mpr ?_)
    have hRle := bgca_R_le hℓpos
    linarith
  have hj'r : (j' : ℝ) ≤ j := by exact_mod_cast hj'j
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (le_trans hj'1 hj'j)
  have hA : (j' : ℝ) * C₀ * (B₁ * φ ^ (2 * R) * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) ≤
      j * (C₀ * (B₁ + Cb)) * e := by
    have hle : B₁ * φ ^ (2 * R) * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η ≤ (B₁ + Cb) * e := by
      linarith
    have hpos : 0 ≤ B₁ * φ ^ (2 * R) * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η := by
      have : 0 ≤ B₁ * φ ^ (2 * R) * (K : ℝ) ^ (-(1 / 8 : ℝ)) := by
        have : (0 : ℝ) ≤ (K : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hK0 _
        have : 0 ≤ B₁ := by linarith
        positivity
      positivity
    calc (j' : ℝ) * C₀ * (B₁ * φ ^ (2 * R) * (K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * η) ≤
        (j : ℝ) * C₀ * ((B₁ + Cb) * e) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hj'r hC₀) hle hpos
            (mul_nonneg (by linarith) hC₀)
      _ = _ := by ring
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hfin : j * (C₀ * (B₁ + Cb)) * e + Cb * e + e + 2 * n₀ * e ≤
      j * (C₀ * (B₁ + Cb) + Cb + 1 + 2 * n₀) * e := by
    have : 0 ≤ (Cb + 1 + 2 * n₀) * e := by positivity
    nlinarith
  linarith

/-- Collecting the three error terms of `bgcf_tuple`. -/
theorem bgcz_combine {j : ℕ} (hj : 1 ≤ j) {D₁ E e x Err1 Errj q : ℝ} (hD₁ : 1 ≤ D₁) (hE : 0 ≤ E)
    (he : e ≤ E) (hq : q ≤ E) (h1 : Errj ≤ j * D₁ * e) (h2 : Err1 ≤ j * D₁ * e)
    (hx : x ≤ Errj + 2 * j * Err1 + 8 * j * q) : x ≤ 11 * (j : ℝ) ^ 2 * D₁ * E := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  have hD0 : 0 ≤ (j : ℝ) * D₁ := by positivity
  have f1 : (j : ℝ) * D₁ * e ≤ j * D₁ * E := mul_le_mul_of_nonneg_left he hD0
  have f2 : 8 * (j : ℝ) * q ≤ 8 * j * E := mul_le_mul_of_nonneg_left hq (by positivity)
  have f3 : 2 * (j : ℝ) * Err1 ≤ 2 * j * (j * D₁ * E) :=
    mul_le_mul_of_nonneg_left (h2.trans f1) (by positivity)
  have f4 : (j : ℝ) * D₁ * E ≤ (j : ℝ) ^ 2 * D₁ * E := by
    have := mul_le_mul_of_nonneg_right hjj (mul_nonneg (by linarith : (0 : ℝ) ≤ D₁) hE)
    nlinarith
  have f5 : 8 * (j : ℝ) * E ≤ 8 * (j : ℝ) ^ 2 * D₁ * E := by
    have h1 := mul_le_mul_of_nonneg_left hD₁ (mul_nonneg (sq_nonneg (j : ℝ)) hE)
    have h2 := mul_le_mul_of_nonneg_right hjj hE
    nlinarith
  have f6 : 2 * (j : ℝ) * (j * D₁ * E) = 2 * ((j : ℝ) ^ 2 * D₁ * E) := by ring
  have e1' := h1.trans f1
  linarith

/-- Summing over the `m^j` tuples. -/
theorem bgcz_sum {j m : ℕ} (hj : 1 ≤ j) {L D₁ E : ℝ} (hmL : (m : ℝ) ≤ L) (hD₁ : 1 ≤ D₁)
    (hE : 0 ≤ E) (a : (Fin j → ℕ) → ℝ)
    (ha : ∀ t ∈ Fintype.piFinset (fun _ : Fin j => range m), |a t| ≤ 11 * (j : ℝ) ^ 2 * D₁ * E) :
    |3 ^ j * ∑ t ∈ Fintype.piFinset (fun _ : Fin j => range m), a t| ≤ (132 * D₁ * L) ^ j * E := by
  have hcard : ((Fintype.piFinset (fun _ : Fin j => range m)).card : ℝ) = (m : ℝ) ^ j := by
    rw [Fintype.card_piFinset_const, Finset.card_range]; push_cast; ring
  have hj4 : (j : ℝ) ^ 2 ≤ 4 ^ j := by
    have h1 : (j : ℝ) ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h2]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have hL0 : 0 ≤ L := le_trans (Nat.cast_nonneg _) hmL
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ j)]
  calc (3 : ℝ) ^ j * |∑ t ∈ Fintype.piFinset (fun _ : Fin j => range m), a t| ≤
      3 ^ j * ((m : ℝ) ^ j * (11 * (j : ℝ) ^ 2 * D₁ * E)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum ha).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ 3 ^ j * (L ^ j * (11 * 4 ^ j * D₁ * E)) := by
        have hmj : (m : ℝ) ^ j ≤ L ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) hmL j
        have hD0 : 0 ≤ D₁ * E := by positivity
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul hmj ?_ (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_right hj4 hD0
        nlinarith
    _ = (11 * D₁) * (12 * L) ^ j * E := by
        rw [mul_pow, show (12 : ℝ) ^ j = 3 ^ j * 4 ^ j by rw [← mul_pow]; norm_num]; ring
    _ ≤ (11 * D₁) ^ j * (12 * L) ^ j * E := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hE
        exact le_self_pow₀ (by linarith) (by omega)
    _ = (132 * D₁ * L) ^ j * E := by
        rw [← mul_pow]; ring_nf

/-- Paper: Lemma `cllt:bgcompare`. For `1 ≤ j ≤ (log L)²`,
`|E_X Z^j − E (Z_m^*)^j| ≤ (CL)^j exp(−c (log L)³)` for constants `c, C > 0` independent of `j`
and `X`. See the module docstring for the proof and the deviation from the paper (the failure
probability of the detection windows is bounded on the stationary binary chain instead of by
the trial estimate of Section `cllt:bgtransfer`). -/
theorem bergmanCompare_holds : BergmanCompareStatement := by
  intro P hP hdeg hlc
  obtain ⟨C₀, B₁, hC₀, hB₁, htuple⟩ := bgcf_tuple
  obtain ⟨cbm, hcbm, hbm⟩ := blockModes_holds P hP hdeg hlc 5 (by norm_num)
  obtain ⟨Cbm, Xbm, hmodes⟩ := hbm (fun X => Real.log (bgL P X) ^ 6) (bgca_w_large P hdeg)
    (bgca_w_small P hdeg)
  obtain ⟨n₀, hn₀⟩ := bgca_neg P hdeg hlc
  set Cb := max Cbm 0 with hCb
  have hCb0 : 0 ≤ Cb := le_max_right _ _
  set κ := -Real.log (1 - (φ ^ 5)⁻¹) with hκ
  have hκpos : 0 < κ := by
    have hq1 : (φ ^ 5)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ Real.one_lt_goldenRatio (by norm_num))
    have hq0 : 0 < (φ ^ 5)⁻¹ := by positivity
    have := Real.log_neg (by linarith : (0 : ℝ) < 1 - (φ ^ 5)⁻¹) (by linarith)
    simp only [hκ]; linarith
  set c := min κ 1 with hc
  have hc0 : 0 < c := lt_min hκpos one_pos
  set D₁ : ℝ := C₀ * (B₁ + Cb) + Cb + 1 + 2 * n₀ with hD₁
  have hD₁1 : 1 ≤ D₁ := by
    have : 0 ≤ C₀ * (B₁ + Cb) := mul_nonneg hC₀ (by linarith)
    have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    simp only [hD₁]; linarith
  set ℓ₀ : ℝ := max (max 9 (1605 / cbm)) (768 * P.natDegree) with hℓ₀
  refine ⟨c, 132 * D₁, max (max Xbm 4) (Real.exp (Real.exp ℓ₀)), hc0, by positivity, ?_⟩
  intro X hX primes j hj hjℓ
  have hXbm : Xbm ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX4 : 4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXe : Real.exp (Real.exp ℓ₀) ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := by linarith
  have hlogX : Real.exp ℓ₀ ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp ℓ₀)]; exact Real.log_le_log (Real.exp_pos _) hXe
  have hL1 : Real.log X ≤ bgL P X := bgca_logX_le_L P hdeg (by linarith)
  have hLpos : 0 < bgL P X := lt_of_lt_of_le (Real.exp_pos _) (hlogX.trans hL1)
  have hℓ0 : ℓ₀ ≤ Real.log (bgL P X) := by
    rw [← Real.log_exp ℓ₀]; exact Real.log_le_log (Real.exp_pos _) (hlogX.trans hL1)
  have hℓ9 : 9 ≤ Real.log (bgL P X) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ0
  have hℓc : 1605 / cbm ≤ Real.log (bgL P X) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ0
  have hℓs : 768 * (P.natDegree : ℝ) ≤ Real.log (bgL P X) := le_trans (le_max_right _ _) hℓ0
  have hsizeA := bgcz_size P hdeg primes hX4 hLpos (by linarith) hℓs
  set L := bgL P X with hL
  set ℓ := Real.log L with hℓ
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓpos : 0 ≤ ℓ := by linarith
  have hLexp : L = Real.exp ℓ := (Real.exp_log hLpos).symm
  have hcbmℓ : 1605 ≤ cbm * ℓ := by
    rw [div_le_iff₀ hcbm] at hℓc; linarith
  have hℓ3 : (1 : ℝ) ≤ ℓ ^ 3 := one_le_pow₀ hℓ1
  have hℓ4 : (6561 : ℝ) ≤ ℓ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9) hℓ9 4; norm_num at this; linarith
  have hℓ7 : 14 * ℓ ^ 3 + 25 ≤ ℓ ^ 7 := by
    have : ℓ ^ 7 = ℓ ^ 4 * ℓ ^ 3 := by ring
    nlinarith
  have hE0 : 0 ≤ Real.exp (-(c * ℓ ^ 3)) := (Real.exp_pos _).le
  have hRHS0 : 0 ≤ (132 * D₁ * L) ^ j * Real.exp (-(c * ℓ ^ 3)) := by positivity
  by_cases hm0 : (bgCentralPairs L).card = 0
  · -- no central pairs: both moments vanish
    have hI : bgCentralPairs L = (range 0).image fun k => 0 - 2 * k := by
      rw [Finset.card_eq_zero] at hm0; rw [hm0]; simp
    have hinj : Set.InjOn (fun k => 0 - 2 * k) (range 0 : Set ℕ) := by simp
    rw [bgcf_sample_expand P primes X j 0 0 hI hinj, hm0, bgcf_model_expand 0 j]
    have hpi : Fintype.piFinset (fun _ : Fin j => range 0) = ∅ :=
      Fintype.piFinset_eq_empty.mpr ⟨⟨0, by omega⟩, Finset.range_zero⟩
    rw [hpi, Finset.sum_empty, Finset.sum_empty, mul_zero, sub_self, abs_zero]
    exact hRHS0
  -- the central pairs `i_top − 2k`, `k < m`
  set m := (bgCentralPairs L).card with hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨itop, heven, h2m, hbot, htopL, hI⟩ := bgcf_pairs L rfl hm1
  have hinj : Set.InjOn (fun k => itop - 2 * k) (range m : Set ℕ) := by
    intro k hk k' hk' h
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    simp only at h
    omega
  rw [bgcf_sample_expand P primes X j m itop hI hinj, bgcf_model_expand m j, ← mul_sub,
    ← Finset.sum_sub_distrib]
  -- parameters
  set R := bgcParR ℓ with hRdef
  set K := bgcParK ℓ with hKdef
  set η := Cb * Real.exp (-(cbm * ℓ ^ 6)) with hη
  have hη0 : 0 ≤ η := by positivity
  have hRle := bgca_R_le hℓpos
  have hW : ℓ ^ 7 ≤ (bgW L : ℝ) := Nat.le_ceil _
  have hRW : R + 1 ≤ bgW L := by
    have : (R : ℝ) + 1 ≤ bgW L := by linarith
    exact_mod_cast this
  have hitop : 2 * m + R ≤ itop + 1 := by omega
  have hK2 : 2 ≤ K := bgca_K_two hℓpos
  have hsizepos : 0 < bgSampleSize primes X := lt_of_lt_of_le (Real.exp_pos _) hsizeA
  have hS : (bgSample primes X).Nonempty := by
    rw [← Finset.card_pos]; unfold bgSampleSize at hsizepos; exact_mod_cast hsizepos
  have hneg : 2 * (bgcNeg P primes X : ℝ) / bgSampleSize primes X ≤
      2 * n₀ * Real.exp (-(ℓ ^ 3)) := by
    rw [div_le_iff₀ hsizepos]
    have h1 : (bgcNeg P primes X : ℝ) ≤ n₀ := by exact_mod_cast hn₀ primes X
    have h2 : 1 ≤ Real.exp (-(ℓ ^ 3)) * bgSampleSize primes X := by
      have := mul_le_mul_of_nonneg_left hsizeA (Real.exp_pos (-(ℓ ^ 3))).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this; linarith
    have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    nlinarith
  -- the hypotheses of the tuple comparison
  have hsmall : 2 * j * K * φ ^ (-((itop + R + 1 - 2 * (m - 1) : ℕ) : ℤ)) < 1 := by
    refine bgca_Q4 (by linarith) hjℓ ?_
    have : bgW L ≤ itop + R + 1 - 2 * (m - 1) := by omega
    exact hW.trans (by exact_mod_cast this)
  have hmode : ∀ a b : ℤ, 1 ≤ |b| → (|b| : ℝ) ≤ j * K * φ ^ (itop + R + 2) →
      ‖blockMean primes X (fun n => eR ((a + b * φ) / 5 * (intEval P n : ℝ)))‖ ≤ η := by
    intro a b hb1 hb2
    have hrange := bgcz_range P hdeg hXpos hLpos hℓ9 hjℓ (itop := itop) (by linarith)
    have := hmodes primes X hXbm a b hb1 (hb2.trans hrange)
    rw [show ((5 : ℕ) : ℝ) = 5 by norm_num] at this
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  -- the error of one tuple
  have hlo : ℓ ^ 7 + 1 ≤ ((itop + 2 - 2 * m - R : ℕ) : ℝ) + R := by
    have hn : bgW L + 1 ≤ itop + 2 - 2 * m - R + R := by omega
    have hn' : (bgW L : ℝ) + 1 ≤ ((itop + 2 - 2 * m - R : ℕ) : ℝ) + R := by exact_mod_cast hn
    linarith
  have hq := bgca_Q7 hℓpos
  have hc1 : Real.exp (-(ℓ ^ 3)) ≤ Real.exp (-(c * ℓ ^ 3)) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right (min_le_right κ 1) (by linarith : (0 : ℝ) ≤ ℓ ^ 3)
    linarith
  have hc2 : Real.exp (-(κ * ℓ ^ 3)) ≤ Real.exp (-(c * ℓ ^ 3)) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right (min_le_left κ 1) (by linarith : (0 : ℝ) ≤ ℓ ^ 3)
    linarith
  have hEtot : ∀ t ∈ Fintype.piFinset (fun _ : Fin j => range m),
      |(∑ n ∈ bgSample primes X, ∏ l,
          bgcG3 (bgPairCostAt (intEval P n).toNat (itop - 2 * t l))) / bgSampleSize primes X -
        bgcPES m (fun l => ∏ i, bgcG3 ((l.getD (t i) bgcDefEdge).cost))| ≤
      11 * (j : ℝ) ^ 2 * D₁ * Real.exp (-(c * ℓ ^ 3)) := by
    intro t ht
    have htm : ∀ l, t l < m := fun l => Finset.mem_range.mp (Fintype.mem_piFinset.mp ht l)
    have hT := htuple P primes X R m itop K η t hj (bgca_R_even ℓ) (bgca_R_two ℓ) hm1 hitop heven
      htm hS hK2 hη0 hsmall hmode
    have e1 := bgcz_err hC₀ hB₁ hCb0 P primes X (j' := j) hℓ1 hcbmℓ hjℓ hj le_rfl hℓ7 hlo hneg
    have e2 := bgcz_err hC₀ hB₁ hCb0 P primes X (j' := 1) hℓ1 hcbmℓ hjℓ le_rfl hj hℓ7 hlo hneg
    exact bgcz_combine hj hD₁1 hE0 hc1 (hq.trans hc2) e1 e2 hT
  -- summing over the tuples
  have hmL : (m : ℝ) ≤ L := by
    have h1 : ((2 * (m - 1) : ℕ) : ℝ) ≤ (itop : ℝ) := by exact_mod_cast h2m
    have h2 : (2 : ℝ) ≤ L := by
      rw [hLexp]; have := Real.add_one_le_exp ℓ; linarith
    have h3 : ((2 * (m - 1) : ℕ) : ℝ) = 2 * ((m : ℝ) - 1) := by
      push_cast [Nat.cast_sub hm1]; ring
    have h4 : (0 : ℝ) ≤ bgW L := Nat.cast_nonneg _
    rw [h3] at h1
    linarith
  exact bgcz_sum hj hmL hD₁1 hE0 _ hEtot

end GelfondSarnak.LocalLaws
