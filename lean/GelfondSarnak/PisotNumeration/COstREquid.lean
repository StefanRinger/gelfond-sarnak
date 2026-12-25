import GelfondSarnak.PisotNumeration.COstRModes
import GelfondSarnak.PisotNumeration.CFOrbModes
import GelfondSarnak.PisotNumeration.CTermTableModes

/-!
# The exact Ostrowski resonance: equidistribution of the exact circle variables

Paper, Proposition `c:ostrowski-resonance` (proof): "The discontinuities of the indicator
defining `W_c` have `δ`-neighbourhood volume `O(δ)`, uniformly in the shifts. … Convolve the
indicator with product Fejér kernels … A smoothed majorant of the larger boundary neighbourhood
bounds visits to the smaller one by `O(Xδ + K^sX^{1-c_1})`. The nonconstant modes of the
smoothed indicator have the same bound; the constant modes are precisely the main term."

`costr_equid`: a function bounded by one on `[0,1)^s` that is constant off at most `N` affine
hyperplanes (`CTermPiecewise`), sampled at the exact circle variables `{αn^{l+1}/T₁}` of
`n ≡ u (mod T)`, may be replaced by its Haar average in sums with the five standard weights over
`[lower, upper] ⊆ [1, X]`, with error `O(X^{1-c})` (constants depending on `α, s, T, T₁, N`
only). The smoothing is `cfOrb_class_smooth` (the grid Fejér smoothing of `c:table-modes`) at
`H = X^ε`; the modes are `costr_class_mode`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

theorem costr_piecewise_mono {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℂ} {N N' : ℝ}
    (h : CTermPiecewise f N) (hN : N ≤ N') : CTermPiecewise f N' := by
  obtain ⟨F, hF, hF0, hf⟩ := h
  exact ⟨F, hF.trans hN, hF0, hf⟩

/-- The trivial bound of a smoothing difference by twice the majorant mass. -/
theorem costr_trivial_diff {X : ℝ} (hX : 2 ≤ X) {s : ℕ} {f : (Fin s → ℝ) → ℂ}
    (hf1 : ∀ t, ‖f t‖ ≤ 1) (y : ℕ → Fin s → ℝ) (weight : Targets.ArithmeticWeight)
    (lower upper T u : ℕ) (hl : 1 ≤ lower) (hup : (upper : ℝ) ≤ X) :
    ‖∑ n ∈ (Icc lower upper).filter (fun n => n % T = u), (weight.value n : ℂ) * f (y n) -
        cTermHaar f * ∑ n ∈ (Icc lower upper).filter (fun n => n % T = u),
          (weight.value n : ℂ)‖ ≤ 2 * (X * (1 + Real.log (2 * X))) := by
  set I := (Icc lower upper).filter (fun n => n % T = u)
  have hmaj : ∑ n ∈ I, (cTermMaj weight).value n ≤ X * (1 + Real.log (2 * X)) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n _ _ => cterm_maj_nonneg weight n)).trans
      (cterm_maj_sum_log (by linarith) weight lower upper hl hup)
  have h1 : ‖∑ n ∈ I, (weight.value n : ℂ) * f (y n)‖ ≤ ∑ n ∈ I, (cTermMaj weight).value n := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |weight.value n| * ‖f (y n)‖ ≤ |weight.value n| * 1 :=
          mul_le_mul_of_nonneg_left (hf1 _) (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact cterm_maj_abs weight n
  have h2 : ‖cTermHaar f * ∑ n ∈ I, (weight.value n : ℂ)‖ ≤
      ∑ n ∈ I, (cTermMaj weight).value n := by
    rw [norm_mul]
    have hH := cfOrb_haar_norm_le hf1
    have hS : ‖∑ n ∈ I, (weight.value n : ℂ)‖ ≤ ∑ n ∈ I, (cTermMaj weight).value n := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact cterm_maj_abs weight n
    calc ‖cTermHaar f‖ * ‖∑ n ∈ I, (weight.value n : ℂ)‖ ≤ 1 * ‖∑ n ∈ I, (weight.value n : ℂ)‖ :=
          mul_le_mul_of_nonneg_right hH (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hS
  calc _ ≤ ‖∑ n ∈ I, (weight.value n : ℂ) * f (y n)‖ +
        ‖cTermHaar f * ∑ n ∈ I, (weight.value n : ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- Paper: c:ostrowski-resonance (proof). Equidistribution of the exact circle variables
against piecewise constant functions, on each class modulo `T`, for the five weights. -/
theorem costr_equid {α cL : ℝ} (hcL : 0 < cL)
    (hα : ∀ κ : ℤ, κ ≠ 0 → ∀ u : ℤ, cL / |(κ : ℝ)| ≤ |(κ : ℝ) * α - u|) (s : ℕ) (hs : 1 ≤ s)
    (T₁ T : ℕ) (hT₁ : 0 < T₁) (hT : 0 < T) (N : ℝ) :
    ∃ cE CE : ℝ, 0 < cE ∧ cE ≤ 1 ∧ 0 ≤ CE ∧ ∀ X : ℝ, 2 ≤ X → ∀ f : (Fin s → ℝ) → ℂ,
      (∀ t, ‖f t‖ ≤ 1) → CTermPiecewise f N →
      ∀ (weight : Targets.ArithmeticWeight) (lower upper u : ℕ), 1 ≤ lower → (upper : ℝ) ≤ X →
        u < T →
        ‖∑ n ∈ (Icc lower upper).filter (fun n => n % T = u),
            (weight.value n : ℂ) * f (costrParam α s T₁ n) -
          cTermHaar f * ∑ n ∈ (Icc lower upper).filter (fun n => n % T = u),
            (weight.value n : ℂ)‖ ≤ CE * X ^ (1 - cE) := by
  obtain ⟨Km, c0, A, hKm, hc0, hc08, hmode⟩ := costr_class_mode hcL hα s
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set ε : ℝ := c0 / (4 * s * (21 + s)) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hε2 : 2 * (s : ℝ) * (21 + s) * ε = c0 / 2 := by rw [hε]; field_simp; ring
  have hε1 : (21 + (s : ℝ)) * ε ≤ 1 / 16 := by
    have h : (21 + (s : ℝ)) * ε = c0 / (4 * s) := by rw [hε]; field_simp
    rw [h, div_le_iff₀ (by positivity)]
    nlinarith
  have hε3 : 6 * ε ≤ c0 / 2 := by
    rw [← hε2]
    have h6 : (6 : ℝ) ≤ 2 * s * (21 + s) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h6 hεpos.le]
  have hε4 : 3 * ε ≤ 1 := by nlinarith
  obtain ⟨CA, hCA, hlogb⟩ := cterm_log_pow_bound (A + 1) (b := 3 * ε) (by positivity) hε4
  set H0 : ℝ := max 2 N with hH0
  have hH02 : (2 : ℝ) ≤ H0 := le_max_left _ _
  set TT : ℝ := ((T * T * T₁ : ℕ) : ℝ) with hTT
  have hTT0 : 0 ≤ TT := by rw [hTT]; positivity
  set X1 : ℝ := max (H0 ^ (1 / ε)) (TT ^ (16 : ℝ)) with hX1
  set cH : ℝ := cfOrbCH s with hcH
  have hcH0 : 0 < cH := cfOrbCH_pos s
  set Ctr : ℝ := 2 * (X1 * (1 + Real.log (2 * X1))) with hCtr
  set CE : ℝ := max Ctr ((cH + 5 * Km) * CA) with hCE
  have hX1pos : 0 < X1 :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (le_max_left _ _)
  have hCtr0 : 0 ≤ Ctr := by
    have : 0 ≤ Real.log (2 * X1) := by
      have h1 : (1 : ℝ) ≤ H0 ^ (1 / ε) := Real.one_le_rpow (by linarith) (by positivity)
      have := le_max_left (H0 ^ (1 / ε)) (TT ^ (16 : ℝ))
      exact Real.log_nonneg (by linarith)
    rw [hCtr]; positivity
  refine ⟨3 * ε, CE, by positivity, hε4, hCtr0.trans (le_max_left _ _), ?_⟩
  intro X hX f hf1 hpw weight lower upper u hl hup hu
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hXe1 : 1 ≤ X ^ (1 - 3 * ε) := Real.one_le_rpow (by linarith) (by linarith)
  by_cases hsmall : X < X1
  · -- the trivial range
    refine (costr_trivial_diff hX hf1 _ weight lower upper T u hl hup).trans ?_
    have hmono : X * (1 + Real.log (2 * X)) ≤ X1 * (1 + Real.log (2 * X1)) := by
      have : Real.log (2 * X) ≤ Real.log (2 * X1) :=
        Real.log_le_log (by linarith) (by linarith)
      have h1 : 0 ≤ 1 + Real.log (2 * X) := by linarith
      nlinarith
    calc 2 * (X * (1 + Real.log (2 * X))) ≤ Ctr := by rw [hCtr]; linarith
      _ ≤ CE := le_max_left _ _
      _ ≤ CE * X ^ (1 - 3 * ε) := le_mul_of_one_le_right (hCtr0.trans (le_max_left _ _)) hXe1
  push Not at hsmall
  -- the smoothing scale `H = X^ε`
  set H : ℝ := X ^ ε with hHdef
  have hH0 : 0 < H := Real.rpow_pos_of_pos hX0 _
  have hHge : H0 ≤ H := by
    have h1 : H0 ^ (1 / ε) ≤ X := (le_max_left _ _).trans hsmall
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 hεpos.le
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hεpos.ne', Real.rpow_one] at h2
  have hH2 : 2 ≤ H := hH02.trans hHge
  have hNH : N ≤ H ^ 1 := by rw [pow_one]; exact (le_max_right _ _).trans hHge
  have hTTX : TT ≤ X ^ (1 / 16 : ℝ) := by
    have h1 : TT ^ (16 : ℝ) ≤ X := (le_max_right _ _).trans hsmall
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hTT0 _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rwa [← Real.rpow_mul hTT0, show (16 : ℝ) * (1 / 16) = 1 by norm_num, Real.rpow_one] at h2
  have hcard : Fintype.card (Fin s) = s := Fintype.card_fin s
  set K : ℕ := cfOrbK H 1 (Fintype.card (Fin s)) with hKdef
  have hK1 : H ^ (20 * 1 + s) ≤ K := by rw [hKdef, hcard]; exact Nat.le_ceil _
  have hK2 : (K : ℝ) < H ^ (20 * 1 + s) + 1 := by
    rw [hKdef, hcard]; exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨hKH, -, -⟩ := cterm_param_bounds hH2 1 s le_rfl hs K hK1 hK2
  have hHpow : H ^ (20 * 1 + s + 1) = X ^ ((21 + (s : ℝ)) * ε) := by
    rw [hHdef, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    congr 1; push_cast; ring
  have hKX : (K : ℝ) + 1 ≤ X ^ (1 / 16 : ℝ) := by
    refine hKH.trans ?_
    rw [hHpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hε1
  have hK1' : 1 ≤ K := by
    have : (1 : ℝ) ≤ H ^ (20 * 1 + s) := one_le_pow₀ (by linarith)
    exact_mod_cast this.trans hK1
  have hTL : (K : ℝ) * T * T * T₁ ≤ X ^ (1 / 8 : ℝ) := by
    have e1 : (K : ℝ) * T * T * T₁ = K * TT := by rw [hTT]; push_cast; ring
    rw [e1]
    have h18 : X ^ (1 / 8 : ℝ) = X ^ (1 / 16 : ℝ) * X ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    rw [h18]
    exact mul_le_mul (by linarith) hTTX hTT0 (by positivity)
  -- the mode bound
  set M : ℝ := Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hmodes : ∀ v : Targets.ArithmeticWeight,
      ∀ j : Fin s → Fin (K + 1) × Fin (K + 1), freqF j ≠ 0 →
        ‖∑ n ∈ (Icc lower upper).filter (fun n => n % T = u), (v.value n : ℂ) *
          ePhase (dotR (freqF j) (costrParam α s T₁ n))‖ ≤ M := fun v j hj =>
    hmode X T₁ T K hX hT₁ hT hK1' hTL (freqF j) hj
      (fun i => by have := cterm_freqF_abs_le j i; exact_mod_cast this) v lower upper u hup hu
  have hsm := cfOrb_class_smooth hH2 1 le_rfl (by rw [hcard]; exact hs) hf1
    (costr_piecewise_mono hpw hNH) ((Icc lower upper).filter (fun n => n % T = u))
    weight.value (cTermMaj weight).value (cterm_maj_abs weight) (costrParam α s T₁)
    (fun n => costr_param_mem_cube α s T₁ n) hM0 (hmodes weight) (hmodes (cTermMaj weight))
  rw [← hKdef, hcard] at hsm
  refine hsm.trans ?_
  -- final arithmetic
  have hmaj : ∑ n ∈ (Icc lower upper).filter (fun n => n % T = u), (cTermMaj weight).value n ≤
      X * (1 + Real.log (2 * X)) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n _ _ => cterm_maj_nonneg weight n)).trans
      (cterm_maj_sum_log (by linarith) weight lower upper hl hup)
  set Lg : ℝ := 1 + Real.log (2 * X) with hLg
  have hLg1 : 1 ≤ Lg := by rw [hLg]; linarith
  have hLgA : Lg ^ A ≤ Lg ^ (A + 1) := pow_le_pow_right₀ hLg1 (by omega)
  have hLg1' : Lg ≤ Lg ^ (A + 1) := by
    calc Lg = Lg ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hLg1 (by omega)
  have hH6 : (H ^ (6 * 1))⁻¹ = X ^ (-(6 * ε)) := by
    rw [hHdef, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le, Real.rpow_neg hX0.le]
    congr 2; push_cast; ring
  have hKs : (((K : ℝ) + 1) ^ 2) ^ s ≤ X ^ (c0 / 2) := by
    have h1 : (((K : ℝ) + 1) ^ 2) ^ s ≤ ((X ^ ((21 + (s : ℝ)) * ε)) ^ 2) ^ s := by
      rw [← hHpow]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hKH 2) s
    refine h1.trans (le_of_eq ?_)
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le, ← hε2]
    congr 1; push_cast; ring
  have hXa : X ^ (-(6 * ε)) * X = X ^ (1 - 6 * ε) := by
    rw [mul_comm, ← Real.rpow_one_add' hX0.le (by linarith)]; ring_nf
  have hXb : X ^ (c0 / 2) * X ^ (1 - c0) ≤ X ^ (1 - 6 * ε) := by
    rw [← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hXc : X ^ (1 - 6 * ε) * X ^ (3 * ε) = X ^ (1 - 3 * ε) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have hlb := hlogb X hX
  have hX6 : 0 ≤ X ^ (1 - 6 * ε) := Real.rpow_nonneg hX0.le _
  have hXn : 0 ≤ X ^ (-(6 * ε)) := Real.rpow_nonneg hX0.le _
  calc cH * (H ^ (6 * 1))⁻¹ *
        ∑ n ∈ (Icc lower upper).filter (fun n => n % T = u), (cTermMaj weight).value n +
        5 * ((((K : ℝ) + 1) ^ 2) ^ s * M)
      ≤ cH * X ^ (-(6 * ε)) * (X * Lg) + 5 * (X ^ (c0 / 2) * M) := by
        rw [hH6]
        gcongr
    _ = cH * (X ^ (-(6 * ε)) * X) * Lg + 5 * Km * (X ^ (c0 / 2) * X ^ (1 - c0)) * Lg ^ A := by
        rw [hM]; ring
    _ ≤ cH * X ^ (1 - 6 * ε) * Lg ^ (A + 1) + 5 * Km * X ^ (1 - 6 * ε) * Lg ^ (A + 1) := by
        rw [hXa]
        gcongr
    _ = (cH + 5 * Km) * X ^ (1 - 6 * ε) * Lg ^ (A + 1) := by ring
    _ ≤ (cH + 5 * Km) * X ^ (1 - 6 * ε) * (CA * X ^ (3 * ε)) := by gcongr
    _ = (cH + 5 * Km) * CA * (X ^ (1 - 6 * ε) * X ^ (3 * ε)) := by ring
    _ = (cH + 5 * Km) * CA * X ^ (1 - 3 * ε) := by rw [hXc]
    _ ≤ CE * X ^ (1 - 3 * ε) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hX0.le _)

end GelfondSarnak.PisotNumeration
