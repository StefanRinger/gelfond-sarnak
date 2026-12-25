import GelfondSarnak.PisotNumeration.CTermModesCore

/-!
# The exact Ostrowski resonance: nonconstant modes of the exact circle variables

Paper, Proposition `c:ostrowski-resonance` (proof): "Its exact circle variables are
`x_l(n) = αn^l/(Bd_α)`. … For `0 < |k| ≤ X^{1/100}`, after expanding a class into linear
phases, the leading coefficient `η` at the largest occupied degree `l` satisfies
`‖vη‖ ≥ (Bd_α)^{-1}‖vk_lα‖ ≫ (v|k|)^{-1}`. … Lemmas `a:classical-prime-minor-leading` and
`a:linear-minor` therefore give `O(X^{1-c_1})` for each such mode."

Here `α` is any real number with a Diophantine bound `‖κα‖ ≥ c_L/|κ|` (`κ ∈ ℤ ∖ {0}`; for the
Ostrowski number this is c:ostrowski-detection), the circle variables are
`costrParam α s T₁ n = ({αn^{l+1}/T₁})_{l < s}`, and the classes are taken modulo an arbitrary
`T` (in the application `T₁ = s!d_α` and `T = s!d_α M` for an extra progression modulo `M`).
The minor-arc input is `cterm_dyadic_minor_unif` (Lemmas `a:classical-prime-minor-leading` and
`a:linear-minor` for the five weights, on whole initial segments).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Polynomial Finset

/-- The exact circle variables `x_l(n) = {αn^{l+1}/T₁}`, `l < s`. -/
def costrParam (α : ℝ) (s T₁ n : ℕ) : Fin s → ℝ :=
  fun l => Int.fract (α * (n : ℝ) ^ ((l : ℕ) + 1) / T₁)

theorem costr_param_mem_cube (α : ℝ) (s T₁ n : ℕ) : costrParam α s T₁ n ∈ cTermCube (Fin s) := by
  simp only [cTermCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, costrParam]
  exact fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The phase polynomial of a mode `k` with the class character `a/T`. -/
def costrModePoly (α : ℝ) (s T₁ T : ℕ) (k : Fin s → ℤ) (a : ℕ) : ℝ[X] :=
  (∑ i : Fin s, monomial ((i : ℕ) + 1) ((k i : ℝ) * α / T₁)) + monomial 1 ((a : ℝ) / T)

theorem costr_modePoly_eval (α : ℝ) (s T₁ T : ℕ) (k : Fin s → ℤ) (a n : ℕ) :
    e (∑ i, (k i : ℝ) * costrParam α s T₁ n i + (a : ℝ) / T * n) =
      e ((costrModePoly α s T₁ T k a).eval (n : ℝ)) := by
  have hz : ∑ i, (k i : ℝ) * costrParam α s T₁ n i =
      (∑ i : Fin s, (k i : ℝ) * α / T₁ * (n : ℝ) ^ ((i : ℕ) + 1)) -
        ((∑ i, k i * ⌊α * (n : ℝ) ^ ((i : ℕ) + 1) / T₁⌋ : ℤ) : ℝ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [costrParam, Int.fract]
    ring
  rw [hz, sub_add_eq_add_sub, e_sub_int]
  congr 1
  simp only [costrModePoly, eval_add, eval_finsetSum, eval_monomial, pow_one]

theorem costr_modePoly_natDegree (α : ℝ) (s T₁ T : ℕ) (k : Fin s → ℤ) (a : ℕ) (l0 : Fin s)
    (hk : ∀ i : Fin s, l0 < i → k i = 0) :
    (costrModePoly α s T₁ T k a).natDegree ≤ (l0 : ℕ) + 1 := by
  unfold costrModePoly
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_monomial_le _).trans (by omega)))
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  by_cases hi : l0 < i
  · rw [hk i hi]; simp
  · push Not at hi
    refine (natDegree_monomial_le _).trans ?_
    have : (i : ℕ) ≤ l0 := hi
    omega

theorem costr_modePoly_coeff (α : ℝ) (s T₁ T : ℕ) (k : Fin s → ℤ) (a : ℕ) (l0 : Fin s) :
    (costrModePoly α s T₁ T k a).coeff ((l0 : ℕ) + 1) =
      (k l0 : ℝ) * α / T₁ + (if (l0 : ℕ) = 0 then (a : ℝ) / T else 0) := by
  unfold costrModePoly
  rw [coeff_add, finsetSum_coeff, coeff_monomial]
  congr 1
  · simp only [coeff_monomial, add_left_inj, Fin.val_inj]
    rw [Finset.sum_eq_single l0]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  · by_cases h : (l0 : ℕ) = 0
    · simp only [h, ite_true]
    · rw [ite_eq_right_iff.2 (fun h' => by omega), ite_eq_right_iff.2 (fun h' => absurd h' h)]

/-- Paper: c:ostrowski-resonance (proof). The minor-arc gap of the leading coefficient
`k α/T₁ + a'/T` of a mode: `|kα/T₁ + a'/T − num/q| ≥ c_L/(L T² T₁) q^{-2}`. -/
theorem costr_mode_gap {α cL : ℝ} (hcL : 0 < cL)
    (hα : ∀ κ : ℤ, κ ≠ 0 → ∀ u : ℤ, cL / |(κ : ℝ)| ≤ |(κ : ℝ) * α - u|)
    (T₁ T L : ℕ) (hT₁ : 0 < T₁) (hT : 0 < T) (k0 : ℤ) (hk0 : k0 ≠ 0)
    (hkL : |k0| ≤ L) (a' num : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    cL / ((L : ℝ) * T * T * T₁) / (q : ℝ) ^ 2 ≤
      |((k0 : ℝ) * α / T₁ + (a' : ℝ) / T) - (num : ℝ) / (q : ℝ)| := by
  set κ : ℤ := (q : ℤ) * k0 * T with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) hk0) (by omega)
  have hl := hα κ hκ0 (num * T * T₁ - q * a' * T₁)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hT₁R : (0 : ℝ) < T₁ := by exact_mod_cast hT₁
  have heq : ((k0 : ℝ) * α / T₁ + (a' : ℝ) / T) - (num : ℝ) / (q : ℝ) =
      ((κ : ℝ) * α - ((num * T * T₁ - q * a' * T₁ : ℤ) : ℝ)) / ((q : ℝ) * T * T₁) := by
    rw [hκ]; push_cast; field_simp; ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * T * T₁)]
  have hkR : |(k0 : ℝ)| ≤ L := by
    have : ((|k0| : ℤ) : ℝ) ≤ ((L : ℤ) : ℝ) := by exact_mod_cast hkL
    push_cast at this; exact this
  have hκabs : |(κ : ℝ)| ≤ (q : ℝ) * L * T := by
    rw [hκ]; push_cast
    rw [abs_mul, abs_mul, abs_of_pos hqR, abs_of_pos hTR]
    have := mul_le_mul_of_nonneg_left hkR hqR.le
    nlinarith
  have hκpos : 0 < |(κ : ℝ)| := abs_pos.2 (by exact_mod_cast hκ0)
  have h1 : cL / ((q : ℝ) * L * T) ≤
      |(κ : ℝ) * α - ((num * T * T₁ - q * a' * T₁ : ℤ) : ℝ)| :=
    (div_le_div_of_nonneg_left hcL.le hκpos hκabs).trans hl
  have hLpos : (0 : ℝ) < L := by
    have h := lt_of_lt_of_le hκpos hκabs
    by_contra hL
    push Not at hL
    have : (q : ℝ) * L * T ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hqR.le hL) hTR.le
    linarith
  rw [le_div_iff₀ (by positivity)]
  calc cL / ((L : ℝ) * T * T * T₁) / (q : ℝ) ^ 2 * ((q : ℝ) * T * T₁) =
      cL / ((q : ℝ) * L * T) := by field_simp
    _ ≤ _ := h1

/-- Paper: c:ostrowski-resonance (proof). One nonconstant mode `k` of the exact circle
variables, twisted by an additive character `a/T`, has a power saving on every initial
interval, for each of the five weights, as soon as `L T² T₁ ≤ X^{1/8}`. -/
theorem costr_mode_sum {α cL : ℝ} (hcL : 0 < cL)
    (hα : ∀ κ : ℤ, κ ≠ 0 → ∀ u : ℤ, cL / |(κ : ℝ)| ≤ |(κ : ℝ) * α - u|) (s : ℕ) :
    ∃ (Km c0 : ℝ) (A : ℕ), 0 < Km ∧ 0 < c0 ∧ c0 ≤ 1 / 8 ∧ ∀ (X : ℝ) (T₁ T L : ℕ), 2 ≤ X →
      0 < T₁ → 0 < T → 1 ≤ L → (L : ℝ) * T * T * T₁ ≤ X ^ (1 / 8 : ℝ) →
      ∀ k : Fin s → ℤ, k ≠ 0 → (∀ i, |k i| ≤ L) →
      ∀ (a : ℕ) (weight : Targets.ArithmeticWeight) (lower upper : ℕ), (upper : ℝ) ≤ X →
        ‖∑ n ∈ Icc lower upper, (weight.value n : ℂ) *
            e (∑ i, (k i : ℝ) * costrParam α s T₁ n i + (a : ℝ) / T * n)‖ ≤
          Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A := by
  obtain ⟨K, c, A, hK, hc, hDy⟩ := cterm_dyadic_minor_unif s
  set ρ0 : ℝ := 1 / 24 with hρ0
  set c0 : ℝ := min (c * ρ0) (1 / 8) with hc0
  have hc0pos : 0 < c0 := lt_min (mul_pos hc (by norm_num)) (by norm_num)
  have hc0le : c0 ≤ 1 / 8 := min_le_right _ _
  set X1 : ℝ := max (max 9 ((2 : ℝ) ^ 24)) ((2 / cL) ^ 4) with hX1
  have hX1pos : 0 < X1 := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨2 + 4 * K + 2 * X1 ^ c0, c0, A + 1, by positivity, hc0pos, hc0le, ?_⟩
  intro X T₁ T L hX hT₁ hT hL hTL k hk hkL a weight lower upper hup
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ 1 + Real.log (2 * X) := by linarith
  have hXc : X = X ^ (1 - c0) * X ^ c0 := by
    rw [← Real.rpow_add hX0]; simp
  have hXc0 : 0 ≤ X ^ (1 - c0) := Real.rpow_nonneg hX0.le _
  have hpowA : 1 + Real.log (2 * X) ≤ (1 + Real.log (2 * X)) ^ (A + 1) := by
    calc 1 + Real.log (2 * X) = (1 + Real.log (2 * X)) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
  by_cases hsmall : X < X1
  · -- trivial range
    have htriv := cterm_trivial_Icc (by linarith) (fun n => e (∑ i, (k i : ℝ) *
      costrParam α s T₁ n i + (a : ℝ) / T * n)) (fun n => (norm_e _).le) weight lower upper hup
    refine htriv.trans ?_
    have h1 : X ^ c0 ≤ X1 ^ c0 := Real.rpow_le_rpow hX0.le hsmall.le hc0pos.le
    have h2 : 2 * X ≤ 2 * X1 ^ c0 * X ^ (1 - c0) := by
      have := mul_le_mul_of_nonneg_left h1 hXc0
      calc 2 * X = 2 * (X ^ (1 - c0) * X ^ c0) := by rw [← hXc]
        _ ≤ 2 * (X ^ (1 - c0) * X1 ^ c0) := by linarith
        _ = _ := by ring
    have hK4 : 0 ≤ (2 + 4 * K) * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ (A + 1) := by
      have : 0 ≤ (1 + Real.log (2 * X)) ^ (A + 1) := by positivity
      have : 0 ≤ 2 + 4 * K := by linarith
      positivity
    calc 2 * X * (1 + Real.log (2 * X)) ≤
          2 * X1 ^ c0 * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ (A + 1) :=
          mul_le_mul h2 hpowA (by linarith) (by positivity)
      _ ≤ _ := by nlinarith
  push Not at hsmall
  have hX9 : 9 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hsmall)
  have hX2 : (2 : ℝ) ^ 24 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hsmall)
  have hXcL : (2 / cL) ^ 4 ≤ X := (le_max_right _ _).trans hsmall
  -- the parameters
  set Y0 : ℝ := X ^ (1 / 2 : ℝ) with hY0
  set R : ℝ := X ^ ρ0 with hR
  set γ : ℝ := cL / ((L : ℝ) * T * T * T₁) with hγ
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hT₁R : (0 : ℝ) < T₁ := by exact_mod_cast hT₁
  have hY03 : 3 ≤ Y0 := by
    have : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hY0, ← this]
    exact Real.rpow_le_rpow (by norm_num) hX9 (by norm_num)
  have hY0X : Y0 ≤ X := by
    rw [hY0]
    calc X ^ (1 / 2 : ℝ) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = X := Real.rpow_one X
  have hR2 : 2 ≤ R := by
    have : ((2 : ℝ) ^ 24) ^ ρ0 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hρ0]
      norm_num
    rw [hR, ← this]
    exact Real.rpow_le_rpow (by positivity) hX2 (by rw [hρ0]; norm_num)
  have hRY0 : R ≤ Y0 :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hρ0]; norm_num)
  have hγpos : 0 < γ := by rw [hγ]; positivity
  have hRd : R ^ (2 + 1) = X ^ (1 / 8 : ℝ) := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le, hρ0]
    norm_num
  have hRγ : R ^ (2 + 1) < γ * Y0 := by
    rw [hRd]
    have h18 : 0 < X ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hX0 _
    have h14 : 2 / cL ≤ X ^ (1 / 4 : ℝ) := by
      have : ((2 / cL) ^ 4) ^ (1 / 4 : ℝ) = 2 / cL := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← this]
      exact Real.rpow_le_rpow (by positivity) hXcL (by norm_num)
    have hsplit : Y0 = X ^ (1 / 4 : ℝ) * X ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := by
      rw [hY0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]; norm_num
    have hden : 0 < (L : ℝ) * T * T * T₁ := by positivity
    rw [hγ, hsplit, div_mul_eq_mul_div, lt_div_iff₀ hden]
    have h2 : 2 ≤ cL * X ^ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ hcL] at h14; linarith
    calc X ^ (1 / 8 : ℝ) * ((L : ℝ) * T * T * T₁) ≤ X ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hTL h18.le
      _ < cL * X ^ (1 / 4 : ℝ) * (X ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ)) := by
          have : 0 < X ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := by positivity
          nlinarith
      _ = _ := by ring
  -- the leading row
  classical
  set Lset := (univ : Finset (Fin s)).filter (fun l => k l ≠ 0) with hLset
  have hne : Lset.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hk
    funext i
    by_contra hi
    have : i ∈ Lset := mem_filter.2 ⟨mem_univ _, hi⟩
    rw [h] at this; simp at this
  set l0 := Lset.max' hne with hl0
  have hl0mem : l0 ∈ Lset := Lset.max'_mem hne
  have hrow : k l0 ≠ 0 := (mem_filter.1 hl0mem).2
  have hkz : ∀ i : Fin s, l0 < i → k i = 0 := by
    intro i hi
    by_contra h
    have : i ∈ Lset := mem_filter.2 ⟨mem_univ _, h⟩
    exact absurd (Lset.le_max' _ this) (not_le.2 hi)
  have hsum : ∑ n ∈ Icc lower upper, (weight.value n : ℂ) *
      e (∑ i, (k i : ℝ) * costrParam α s T₁ n i + (a : ℝ) / T * n) =
      ∑ n ∈ Icc lower upper, (weight.value n : ℂ) *
        e ((costrModePoly α s T₁ T k a).eval (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← costr_modePoly_eval]
  rw [hsum]
  have hgap : ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
      γ / (q : ℝ) ^ 2 ≤ |(costrModePoly α s T₁ T k a).coeff ((l0 : ℕ) + 1) -
        (num : ℝ) / (q : ℝ)| := by
    intro num q hq _
    rw [costr_modePoly_coeff]
    set a' : ℤ := if (l0 : ℕ) = 0 then (a : ℤ) else 0 with ha'
    have ha'R : (if (l0 : ℕ) = 0 then (a : ℝ) / T else 0) = (a' : ℝ) / T := by
      rw [ha']; split_ifs <;> simp
    rw [ha'R]
    exact costr_mode_gap hcL hα T₁ T L hT₁ hT (k l0) hrow (hkL l0) a' num q hq
  have hb := hDy ((l0 : ℕ) + 1) (by omega) (by have := l0.2; omega) X Y0 R γ 2 hY03 hY0X hR2
    hRY0 hγpos hRγ _ (costr_modePoly_natDegree α s T₁ T k a l0 hkz) hgap weight lower upper hup
  refine hb.trans ?_
  -- final arithmetic
  have hY0b : Y0 + 1 ≤ 2 * X ^ (1 - c0) := by
    have h1 : Y0 ≤ X ^ (1 - c0) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : 1 ≤ X ^ (1 - c0) := Real.one_le_rpow (by linarith) (by linarith)
    linarith
  have hRc : R ^ (-c) ≤ X ^ (-c0) := by
    rw [hR, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by
      have : c0 ≤ c * ρ0 := min_le_left _ _
      nlinarith)
  have hY0c : Y0 ^ (-1 / 4 : ℝ) ≤ X ^ (-c0) := by
    rw [hY0, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hXX : X * X ^ (-c0) = X ^ (1 - c0) := by
    rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
  have hmain : K * X * (1 + Real.log (2 * X)) ^ A * (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ)) ≤
      2 * K * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A := by
    have hA0 : 0 ≤ (1 + Real.log (2 * X)) ^ A := by positivity
    calc K * X * (1 + Real.log (2 * X)) ^ A * (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ)) ≤
        K * X * (1 + Real.log (2 * X)) ^ A * (X ^ (-c0) + X ^ (-c0)) := by gcongr
      _ = 2 * K * (X * X ^ (-c0)) * (1 + Real.log (2 * X)) ^ A := by ring
      _ = _ := by rw [hXX]
  have hpowS : (1 + Real.log (2 * X)) * (1 + Real.log (2 * X)) ^ A =
      (1 + Real.log (2 * X)) ^ (A + 1) := by rw [pow_succ]; ring
  exact cterm_final_arith hY0b hmain hL1 hpowA hpowS hXc0 (Real.rpow_nonneg hX1pos.le c0)

/-- Paper: c:ostrowski-resonance (proof). A nonconstant mode of the exact circle variables on a
residue class modulo `T`: expand the class into linear phases. -/
theorem costr_class_mode {α cL : ℝ} (hcL : 0 < cL)
    (hα : ∀ κ : ℤ, κ ≠ 0 → ∀ u : ℤ, cL / |(κ : ℝ)| ≤ |(κ : ℝ) * α - u|) (s : ℕ) :
    ∃ (Km c0 : ℝ) (A : ℕ), 0 < Km ∧ 0 < c0 ∧ c0 ≤ 1 / 8 ∧ ∀ (X : ℝ) (T₁ T L : ℕ), 2 ≤ X →
      0 < T₁ → 0 < T → 1 ≤ L → (L : ℝ) * T * T * T₁ ≤ X ^ (1 / 8 : ℝ) →
      ∀ k : Fin s → ℤ, k ≠ 0 → (∀ i, |k i| ≤ L) →
      ∀ (v : Targets.ArithmeticWeight) (lower upper u : ℕ), (upper : ℝ) ≤ X → u < T →
        ‖∑ n ∈ (Icc lower upper).filter (fun n => n % T = u), (v.value n : ℂ) *
            ePhase (dotR k (costrParam α s T₁ n))‖ ≤
          Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A := by
  obtain ⟨Km, c0, A, hKm, hc0, hc08, hmode⟩ := costr_mode_sum hcL hα s
  refine ⟨Km, c0, A, hKm, hc0, hc08, ?_⟩
  intro X T₁ T L hX hT₁ hT hL hTL k hk hkL v lower upper u hup hu
  have : NeZero T := ⟨hT.ne'⟩
  have hfil : (Icc lower upper).filter (fun n => n % T = u) =
      (Icc lower upper).filter (fun n : ℕ => (n : ZMod T) = (u : ZMod T)) := by
    ext n
    simp only [mem_filter, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu]
  rw [hfil, progression_sum_eq_fourier, norm_mul, norm_inv, Complex.norm_natCast]
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hB0 : 0 ≤ Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A := by
    have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    positivity
  calc (T : ℝ)⁻¹ * ‖∑ a : ZMod T, ZMod.stdAddChar (-(a * (u : ZMod T))) *
        ∑ n ∈ Icc lower upper, (v.value n : ℂ) * ePhase (dotR k (costrParam α s T₁ n)) *
          e (((a.val : ℝ) / (T : ℝ)) * (n : ℝ))‖
      ≤ (T : ℝ)⁻¹ * ∑ _a : ZMod T, Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ A := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_))
          (by positivity)
        rw [norm_mul]
        have h1 : ‖(ZMod.stdAddChar (-(a * (u : ZMod T))) : ℂ)‖ = 1 := by
          simp [ZMod.stdAddChar_apply]
        rw [h1, one_mul]
        have h2 : ∑ n ∈ Icc lower upper, (v.value n : ℂ) *
            ePhase (dotR k (costrParam α s T₁ n)) * e (((a.val : ℝ) / (T : ℝ)) * (n : ℝ)) =
            ∑ n ∈ Icc lower upper, (v.value n : ℂ) *
              e (∑ i, (k i : ℝ) * costrParam α s T₁ n i + ((a.val : ℕ) : ℝ) / T * n) := by
          refine sum_congr rfl fun n _ => ?_
          rw [cterm_ePhase_eq_e, e_add, dotR]
          ring
        rw [h2]
        exact hmode X T₁ T L hX hT₁ hT hL hTL k hk hkL a.val v lower upper hup
    _ = _ := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hTR.ne',
          one_mul]

end GelfondSarnak.PisotNumeration
