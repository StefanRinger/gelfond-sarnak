import GelfondSarnak.LocalLaws.ToolsCentral

/-!
# Lemma `a:central-comparison`, the "In particular" clause

Paper, `sections/local-limit-tools.tex`, Lemma `a:central-comparison`.
With `r = ⌈C₁ log L⌉`, `M_{2r} = 4(CL)^r r!` and `|t| ≤ T = K√(log L/L)`, every term
`(2π|t|)^jΔ_j/j!` (`1 ≤ j ≤ 2r`) is `O(|t|L^{−M}/log L)` in both regimes, and
`(2π|t|)^{2r}·2M_{2r}/(2r)! ≤ 8|t|(e·4π²K²C/C₁)^r L^{1/2}/K`, which is `O(|t|L^{−M})` once
`C₁ ≥ 4π²eK²Ce^{M+1}`. This is the computation behind "the Taylor tail is at most `L^{−M}`
uniformly for `|t| ≤ T`".
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory

/-- `y^j/j! ≤ y·exp(Y)` for `0 ≤ y ≤ Y` and `j ≥ 1`. -/
theorem pow_div_factorial_le_mul_exp {y Y : ℝ} (hy : 0 ≤ y) (hyY : y ≤ Y) {j : ℕ}
    (hj : 1 ≤ j) : y ^ j / (j.factorial : ℝ) ≤ y * Real.exp Y := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h1 : y ^ i / (i.factorial : ℝ) ≤ Real.exp y := Real.pow_div_factorial_le_exp y hy i
  have h2 : Real.exp y ≤ Real.exp Y := Real.exp_le_exp.2 hyY
  have hf : (0 : ℝ) < i.factorial := by positivity
  have hfs : (i.factorial : ℝ) ≤ ((i + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ i)
  calc y ^ (i + 1) / ((i + 1).factorial : ℝ) ≤ y ^ (i + 1) / (i.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hf hfs
    _ = y * (y ^ i / i.factorial) := by rw [pow_succ]; ring
    _ ≤ y * Real.exp Y := mul_le_mul_of_nonneg_left (h1.trans h2) hy

/-- `x ≤ exp x`. -/
theorem le_exp_self' (x : ℝ) : x ≤ Real.exp x := by
  have := Real.add_one_le_exp x; linarith

/-- `√L = exp(log L/2)` for `L > 0`. -/
theorem sqrt_eq_exp_half_log {L : ℝ} (hL : 0 < L) :
    Real.sqrt L = Real.exp (Real.log L / 2) := by
  have h : Real.exp (Real.log L / 2) ^ 2 = L := by
    rw [← Real.exp_nat_mul]; push_cast
    rw [show (2 : ℝ) * (Real.log L / 2) = Real.log L by ring, Real.exp_log hL]
  conv_lhs => rw [← h]
  rw [Real.sqrt_sq (Real.exp_pos _).le]

/-- Regime one, one term: `(2π|t|)^j(CL)^j E/j! ≤ 2π|t|(2πCL)^{2r}E` for `1 ≤ j ≤ 2r`,
`CL ≥ 1`, `|t| ≤ 1`. -/
theorem regimeOne_term {C c L t : ℝ} (hCL : 1 ≤ C * L) (ht : |t| ≤ 1) {j r : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ 2 * r) :
    (2 * Real.pi * |t|) ^ j * centralRegimeOne C c L j / (j.factorial : ℝ) ≤
      2 * Real.pi * |t| * ((2 * Real.pi * (C * L)) ^ (2 * r) *
        Real.exp (-c * Real.log L ^ 3)) := by
  unfold centralRegimeOne
  set E := Real.exp (-c * Real.log L ^ 3)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hf : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hnn : 0 ≤ (2 * Real.pi * |t|) ^ (i + 1) * ((C * L) ^ (i + 1) * E) := by
    have : 0 ≤ C * L := by linarith
    positivity
  have h1 : (2 * Real.pi * |t|) ^ i ≤ (2 * Real.pi) ^ (2 * r) := by
    calc (2 * Real.pi * |t|) ^ i ≤ (2 * Real.pi) ^ i := by
          apply pow_le_pow_left₀ (by positivity)
          calc 2 * Real.pi * |t| ≤ 2 * Real.pi * 1 :=
                mul_le_mul_of_nonneg_left ht (by positivity)
            _ = 2 * Real.pi := mul_one _
      _ ≤ (2 * Real.pi) ^ (2 * r) := pow_le_pow_right₀ h2pi (by omega)
  have h2 : (C * L) ^ (i + 1) ≤ (C * L) ^ (2 * r) := pow_le_pow_right₀ hCL hj
  calc (2 * Real.pi * |t|) ^ (i + 1) * ((C * L) ^ (i + 1) * E) / ((i + 1).factorial : ℝ)
      ≤ (2 * Real.pi * |t|) ^ (i + 1) * ((C * L) ^ (i + 1) * E) := div_le_self hnn hf
    _ = 2 * Real.pi * |t| * ((2 * Real.pi * |t|) ^ i * (C * L) ^ (i + 1) * E) := by ring
    _ ≤ 2 * Real.pi * |t| * ((2 * Real.pi) ^ (2 * r) * (C * L) ^ (2 * r) * E) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hE
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 2 * Real.pi * |t| * ((2 * Real.pi * (C * L)) ^ (2 * r) * E) := by rw [← mul_pow]

/-- Regime one, total: `2r(2πCL)^{2r}exp(−c log³L) ≤ L^{−M}` for large `log L`. -/
theorem regimeOne_total {C c L M C₁ : ℝ} (hC : 0 < C) (hc : 0 < c) (hL : 0 < L) (hM : 0 ≤ M)
    (hC₁ : 0 ≤ C₁) (hu1 : 1 ≤ Real.log L) {r : ℕ} (hr : (r : ℝ) ≤ C₁ * Real.log L + 1)
    (hu : (2 * (C₁ + 1) * (2 + |Real.log (2 * Real.pi * C)|) + M) / c ≤ Real.log L) :
    (2 * r : ℝ) * ((2 * Real.pi * (C * L)) ^ (2 * r) * Real.exp (-c * Real.log L ^ 3)) ≤
      Real.exp (-M * Real.log L) := by
  set u := Real.log L with hu_def
  set ℓ := Real.log (2 * Real.pi * C)
  have h2piC : 0 < 2 * Real.pi * C := by positivity
  have hlog : Real.log (2 * Real.pi * (C * L)) = ℓ + u := by
    rw [← mul_assoc, Real.log_mul h2piC.ne' hL.ne']
  have hx : 0 < 2 * Real.pi * (C * L) := by positivity
  have hpow : (2 * Real.pi * (C * L)) ^ (2 * r) = Real.exp ((2 * r : ℝ) * (ℓ + u)) := by
    calc (2 * Real.pi * (C * L)) ^ (2 * r)
        = (Real.exp (Real.log (2 * Real.pi * (C * L)))) ^ (2 * r) := by rw [Real.exp_log hx]
      _ = Real.exp (((2 * r : ℕ) : ℝ) * Real.log (2 * Real.pi * (C * L))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((2 * r : ℝ) * (ℓ + u)) := by rw [hlog]; push_cast; ring
  have hR : (2 * r : ℝ) ≤ Real.exp (2 * r) := le_exp_self' _
  rw [hpow]
  have hR0 : (0 : ℝ) ≤ 2 * r := by positivity
  calc (2 * r : ℝ) * (Real.exp ((2 * r : ℝ) * (ℓ + u)) * Real.exp (-c * u ^ 3))
      ≤ Real.exp (2 * r) * (Real.exp ((2 * r : ℝ) * (ℓ + u)) * Real.exp (-c * u ^ 3)) :=
        mul_le_mul_of_nonneg_right hR (by positivity)
    _ = Real.exp (2 * r + (2 * r : ℝ) * (ℓ + u) + -c * u ^ 3) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp (-M * u) := by
        apply Real.exp_le_exp.2
        have hℓ : ℓ ≤ |ℓ| := le_abs_self ℓ
        have hℓ0 : 0 ≤ |ℓ| := abs_nonneg ℓ
        have hRu : (2 * r : ℝ) ≤ 2 * (C₁ + 1) * u := by nlinarith
        have hcu : 2 * (C₁ + 1) * (2 + |ℓ|) + M ≤ c * u := by
          rw [div_le_iff₀ hc] at hu; linarith
        have h1 : (2 * r : ℝ) * (1 + ℓ + u) ≤ 2 * (C₁ + 1) * u * (1 + |ℓ| + u) := by
          calc (2 * r : ℝ) * (1 + ℓ + u) ≤ (2 * r : ℝ) * (1 + |ℓ| + u) :=
                mul_le_mul_of_nonneg_left (by linarith) hR0
            _ ≤ 2 * (C₁ + 1) * u * (1 + |ℓ| + u) :=
                mul_le_mul_of_nonneg_right hRu (by linarith)
        have h2 : 2 * (C₁ + 1) * u * (1 + |ℓ| + u) ≤ 2 * (C₁ + 1) * (2 + |ℓ|) * u ^ 2 := by
          have : 1 + |ℓ| + u ≤ (2 + |ℓ|) * u := by nlinarith
          have h0 : 0 ≤ 2 * (C₁ + 1) * u := by positivity
          calc 2 * (C₁ + 1) * u * (1 + |ℓ| + u) ≤ 2 * (C₁ + 1) * u * ((2 + |ℓ|) * u) :=
                mul_le_mul_of_nonneg_left this h0
            _ = 2 * (C₁ + 1) * (2 + |ℓ|) * u ^ 2 := by ring
        have h3 : (2 * (C₁ + 1) * (2 + |ℓ|) + M) * u ^ 2 ≤ c * u * u ^ 2 :=
          mul_le_mul_of_nonneg_right hcu (by positivity)
        have h3' : (2 * (C₁ + 1) * (2 + |ℓ|) + M) * u ^ 2 ≤ c * u ^ 3 :=
          h3.trans_eq (by ring)
        have h4 : M * u ≤ M * u ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hM
        have h5 : (2 * r : ℝ) + (2 * r : ℝ) * (ℓ + u) = (2 * r : ℝ) * (1 + ℓ + u) := by ring
        linarith

/-- Regime two, one term: for `1 ≤ j`, `|t| ≤ K√(u/L)` (`u = log L ≥ 0`),
`(2π|t|)^jL^{j/2}E/j! ≤ 2π|t|·e^{u/2}e^{2πK√u}E`. -/
theorem regimeTwo_term {K c L t : ℝ} (hL : 0 < L) (hu0 : 0 ≤ Real.log L)
    (ht : |t| ≤ K * Real.sqrt (Real.log L / L)) {j : ℕ} (hj1 : 1 ≤ j) :
    (2 * Real.pi * |t|) ^ j * centralRegimeTwo c L j / (j.factorial : ℝ) ≤
      2 * Real.pi * |t| * (Real.exp (Real.log L / 2) *
        Real.exp (2 * Real.pi * K * Real.sqrt (Real.log L)) *
          Real.exp (-c * Real.log L ^ 2 / Real.log (Real.log L))) := by
  unfold centralRegimeTwo
  set u := Real.log L with hu_def
  set E := Real.exp (-c * u ^ 2 / Real.log u)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hrpow : L ^ ((j : ℝ) / 2) = Real.exp (u / 2) ^ j := by
    rw [Real.rpow_def_of_pos hL, ← Real.exp_nat_mul]; congr 1; ring
  set y := 2 * Real.pi * |t| * Real.exp (u / 2) with hy_def
  have hy0 : 0 ≤ y := by positivity
  have hyY : y ≤ 2 * Real.pi * K * Real.sqrt u := by
    have hsq : Real.exp (u / 2) = Real.sqrt L := (sqrt_eq_exp_half_log hL).symm
    have hmul : Real.sqrt (u / L) * Real.sqrt L = Real.sqrt u := by
      rw [← Real.sqrt_mul (div_nonneg hu0 hL.le), div_mul_cancel₀ _ hL.ne']
    have : |t| * Real.exp (u / 2) ≤ K * Real.sqrt u := by
      rw [hsq, ← hmul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _)
    rw [hy_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity) |>.trans_eq (by ring)
  have hkey := pow_div_factorial_le_mul_exp hy0 hyY hj1
  calc (2 * Real.pi * |t|) ^ j * (L ^ ((j : ℝ) / 2) * E) / (j.factorial : ℝ)
      = y ^ j / (j.factorial : ℝ) * E := by rw [hrpow, hy_def, mul_pow]; ring
    _ ≤ y * Real.exp (2 * Real.pi * K * Real.sqrt u) * E :=
        mul_le_mul_of_nonneg_right hkey hE
    _ = _ := by rw [hy_def]; ring

/-- Regime two, total: `2r·e^{u/2}e^{2πK√u}exp(−cu²/log u) ≤ L^{−M}` for large `u = log L`. -/
theorem regimeTwo_total {K c L M C₁ : ℝ} (hK : 0 < K) (hc : 0 < c) (hu1 : 1 < Real.log L) {r : ℕ} (hr : (r : ℝ) ≤ C₁ * Real.log L + 1)
    (hs : 2 * (2 * (C₁ + 1) + 1 / 2 + M + 2 * Real.pi * K) / c ≤ Real.sqrt (Real.log L)) :
    (2 * r : ℝ) * (Real.exp (Real.log L / 2) *
        Real.exp (2 * Real.pi * K * Real.sqrt (Real.log L)) *
          Real.exp (-c * Real.log L ^ 2 / Real.log (Real.log L))) ≤
      Real.exp (-M * Real.log L) := by
  set u := Real.log L with hu_def
  set s := Real.sqrt u with hs_def
  have hu0 : 0 ≤ u := by linarith
  have hsu : s ^ 2 = u := Real.sq_sqrt hu0
  have hs1 : 1 ≤ s := by
    rw [hs_def]; calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
  have hv0 : 0 < Real.log u := Real.log_pos hu1
  have hv : Real.log u ≤ 2 * s := by
    have := Real.log_le_rpow_div hu0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  have hR : (2 * r : ℝ) ≤ Real.exp (2 * r) := le_exp_self' _
  calc (2 * r : ℝ) * (Real.exp (u / 2) * Real.exp (2 * Real.pi * K * s) *
        Real.exp (-c * u ^ 2 / Real.log u))
      ≤ Real.exp (2 * r) * (Real.exp (u / 2) * Real.exp (2 * Real.pi * K * s) *
        Real.exp (-c * u ^ 2 / Real.log u)) := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = Real.exp (2 * r + u / 2 + 2 * Real.pi * K * s + -c * u ^ 2 / Real.log u) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.exp (-M * u) := by
        apply Real.exp_le_exp.2
        have hdiv : c * u ^ 2 / (2 * s) ≤ c * u ^ 2 / Real.log u :=
          div_le_div_of_nonneg_left (by positivity) hv0 hv
        have hcs : c * u ^ 2 / (2 * s) = c * s ^ 3 / 2 := by
          rw [← hsu]; field_simp
        have hneg : -c * u ^ 2 / Real.log u = -(c * u ^ 2 / Real.log u) := by ring
        rw [hneg]
        have hRu : (2 * r : ℝ) ≤ 2 * (C₁ + 1) * s ^ 2 := by rw [hsu]; nlinarith
        have hcs2 : 2 * (2 * (C₁ + 1) + 1 / 2 + M + 2 * Real.pi * K) ≤ c * s := by
          rw [div_le_iff₀ hc] at hs; linarith
        have hK2 : 2 * Real.pi * K * s ≤ 2 * Real.pi * K * s ^ 2 := by
          have : s ≤ s ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left this (by positivity)
        have h3 : 2 * (2 * (C₁ + 1) + 1 / 2 + M + 2 * Real.pi * K) * s ^ 2 ≤ c * s * s ^ 2 :=
          mul_le_mul_of_nonneg_right hcs2 (by positivity)
        rw [← hsu] at *
        nlinarith

/-- The Taylor tail with `M_{2r} = 4(CL)^r r!`:
`(2π|t|)^{2r}/(2r)!·2M_{2r} ≤ (8/K)|t|L^{−M}` once `C₁ ≥ 4π²eK²Ce^{M+1}`. -/
theorem centralTail_le {K M C C₁ L t : ℝ} (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hC₁1 : 1 ≤ C₁) (hC₁ : 4 * Real.pi ^ 2 * Real.exp 1 * K ^ 2 * C * Real.exp (M + 1) ≤ C₁)
    (hL : 0 < L) (hu1 : 1 ≤ Real.log L) (ht : |t| ≤ K * Real.sqrt (Real.log L / L))
    {r : ℕ} (hr1 : 1 ≤ r) (hr : C₁ * Real.log L ≤ r) :
    (2 * Real.pi * |t|) ^ (2 * r) / ((2 * r).factorial : ℝ) *
        (2 * (4 * (C * L) ^ r * (r.factorial : ℝ))) ≤
      8 / K * |t| * Real.exp (-M * Real.log L) := by
  set u := Real.log L with hu_def
  set T := K * Real.sqrt (u / L) with hT_def
  have hu0 : 0 ≤ u := by linarith
  have hT0 : 0 < T := by
    rw [hT_def]; exact mul_pos hK (Real.sqrt_pos.2 (div_pos (by linarith) hL))
  have hT2 : T ^ 2 = K ^ 2 * (u / L) := by
    rw [hT_def, mul_pow, Real.sq_sqrt (div_nonneg hu0 hL.le)]
  -- `1/T ≤ e^{u/2}/K`
  have hTinv : 1 / T ≤ Real.exp (u / 2) / K := by
    have hsq : Real.sqrt (u / L) = Real.sqrt u / Real.sqrt L := Real.sqrt_div' u hL.le
    have hsu : 1 ≤ Real.sqrt u := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hu1
    have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
    rw [← sqrt_eq_exp_half_log hL, div_le_div_iff₀ hT0 hK, one_mul, hT_def, hsq]
    have : Real.sqrt L * (K * (Real.sqrt u / Real.sqrt L)) = K * Real.sqrt u := by
      field_simp
    rw [this]
    nlinarith
  -- factorials
  have hfac : ((r.factorial : ℝ) * r.factorial) ≤ ((2 * r).factorial : ℝ) := by
    have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add r r)
    rw [show r + r = 2 * r by ring] at this
    exact_mod_cast this
  have hrf : (0 : ℝ) < r.factorial := by positivity
  have h2rf : (0 : ℝ) < (2 * r).factorial := by positivity
  -- `(2π|t|)^{2r} ≤ 2π|t|(2πT)^{2r}/(2πT)`
  have htT : |t| ≤ T := ht
  have hpowt : (2 * Real.pi * |t|) ^ (2 * r) ≤
      2 * Real.pi * |t| * ((2 * Real.pi * T) ^ (2 * r) / (2 * Real.pi * T)) := by
    obtain ⟨i, hi⟩ : ∃ i, 2 * r = i + 1 := ⟨2 * r - 1, by omega⟩
    rw [hi, pow_succ, pow_succ]
    have h2T : 0 < 2 * Real.pi * T := by positivity
    rw [mul_div_assoc, div_self h2T.ne', mul_one]
    rw [mul_comm (2 * Real.pi * |t|)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left htT (by positivity)
  -- `(2πT)^{2r}(CL)^r = (4π²K²Cu)^r`
  have hcomb : (2 * Real.pi * T) ^ (2 * r) * (C * L) ^ r =
      (4 * Real.pi ^ 2 * K ^ 2 * C * u) ^ r := by
    rw [pow_mul, ← mul_pow]
    congr 1
    rw [mul_pow, mul_pow, hT2]
    field_simp
    ring
  -- `x^r/r! ≤ (ex/r)^r ≤ exp(−(M+1)u)`
  set x := 4 * Real.pi ^ 2 * K ^ 2 * C * u with hx_def
  have hx0 : 0 ≤ x := by positivity
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hstir : x ^ r / (r.factorial : ℝ) ≤ (Real.exp 1 * x / r) ^ r := by
    have h := Real.pow_div_factorial_le_exp (r : ℝ) (le_of_lt hrpos) r
    -- `r^r/r! ≤ e^r`
    have hr' : (1 : ℝ) / (r.factorial : ℝ) ≤ Real.exp 1 ^ r / (r : ℝ) ^ r := by
      rw [← Real.exp_nat_mul, mul_one]
      rw [div_le_iff₀ hrf] at h
      rw [div_le_div_iff₀ hrf (by positivity), one_mul]
      linarith
    calc x ^ r / (r.factorial : ℝ) = x ^ r * (1 / (r.factorial : ℝ)) := by ring
      _ ≤ x ^ r * (Real.exp 1 ^ r / (r : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hr' (by positivity)
      _ = (Real.exp 1 * x / r) ^ r := by rw [div_pow, mul_pow]; ring
  have hratio : Real.exp 1 * x / r ≤ Real.exp (-(M + 1)) := by
    rw [div_le_iff₀ hrpos]
    have hC₁pos : 0 < C₁ := by linarith
    have h1 : Real.exp 1 * x * Real.exp (M + 1) ≤ C₁ * u := by
      rw [hx_def]
      have := mul_le_mul_of_nonneg_right hC₁ hu0
      nlinarith [Real.exp_pos 1, Real.exp_pos (M + 1)]
    have h2 : Real.exp (-(M + 1)) * Real.exp (M + 1) = 1 := by
      rw [← Real.exp_add]; simp
    have hEpos : 0 < Real.exp (M + 1) := Real.exp_pos _
    have h3 : Real.exp 1 * x ≤ C₁ * u * Real.exp (-(M + 1)) := by
      have : Real.exp 1 * x = Real.exp 1 * x * Real.exp (M + 1) * Real.exp (-(M + 1)) := by
        rw [mul_assoc (Real.exp 1 * x), mul_comm (Real.exp (M + 1)), h2, mul_one]
      rw [this]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    calc Real.exp 1 * x ≤ C₁ * u * Real.exp (-(M + 1)) := h3
      _ ≤ r * Real.exp (-(M + 1)) := mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
      _ = Real.exp (-(M + 1)) * r := by ring
  have hpowr : (Real.exp 1 * x / r) ^ r ≤ Real.exp (-(M + 1) * u) := by
    calc (Real.exp 1 * x / r) ^ r ≤ Real.exp (-(M + 1)) ^ r :=
          pow_le_pow_left₀ (by positivity) hratio r
      _ = Real.exp (-(M + 1) * r) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(M + 1) * u) := by
          apply Real.exp_le_exp.2
          have : u ≤ r := by nlinarith
          nlinarith
  -- assemble
  have hmain : (2 * Real.pi * |t|) ^ (2 * r) / ((2 * r).factorial : ℝ) *
        (2 * (4 * (C * L) ^ r * (r.factorial : ℝ))) ≤
      8 * (2 * Real.pi * |t|) ^ (2 * r) * (C * L) ^ r / (r.factorial : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h2rf hrf]
    have h0 : 0 ≤ 8 * (2 * Real.pi * |t|) ^ (2 * r) * (C * L) ^ r := by positivity
    calc (2 * Real.pi * |t|) ^ (2 * r) * (2 * (4 * (C * L) ^ r * (r.factorial : ℝ))) *
          (r.factorial : ℝ)
        = 8 * (2 * Real.pi * |t|) ^ (2 * r) * (C * L) ^ r *
            ((r.factorial : ℝ) * r.factorial) := by ring
      _ ≤ 8 * (2 * Real.pi * |t|) ^ (2 * r) * (C * L) ^ r * ((2 * r).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hfac h0
  have hCL0 : 0 ≤ (C * L) ^ r := by positivity
  calc (2 * Real.pi * |t|) ^ (2 * r) / ((2 * r).factorial : ℝ) *
        (2 * (4 * (C * L) ^ r * (r.factorial : ℝ)))
      ≤ 8 * (2 * Real.pi * |t|) ^ (2 * r) * (C * L) ^ r / (r.factorial : ℝ) := hmain
    _ ≤ 8 * (2 * Real.pi * |t| * ((2 * Real.pi * T) ^ (2 * r) / (2 * Real.pi * T))) *
          (C * L) ^ r / (r.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hrf.le
        apply mul_le_mul_of_nonneg_right _ hCL0
        exact mul_le_mul_of_nonneg_left hpowt (by norm_num)
    _ = 8 * Real.pi * |t| / (Real.pi * T) * (x ^ r / (r.factorial : ℝ)) := by
        rw [← hcomb]; field_simp
    _ ≤ 8 * Real.pi * |t| / (Real.pi * T) * Real.exp (-(M + 1) * u) := by
        apply mul_le_mul_of_nonneg_left (hstir.trans hpowr) (by positivity)
    _ = 8 * |t| * (1 / T) * Real.exp (-(M + 1) * u) := by
        field_simp
    _ ≤ 8 * |t| * (Real.exp (u / 2) / K) * Real.exp (-(M + 1) * u) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hTinv (by positivity)
    _ = 8 / K * |t| * Real.exp (-(M + 1 / 2) * u) := by
        have : Real.exp (u / 2) * Real.exp (-(M + 1) * u) = Real.exp (-(M + 1 / 2) * u) := by
          rw [← Real.exp_add]; ring_nf
        rw [← this]; ring
    _ ≤ 8 / K * |t| * Real.exp (-M * u) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.2
        nlinarith

/-- Assembly: (a:central-error) with `Δ_0 = |Eχ − a|`, `Δ_j = bound j`, a uniform bound
`(2π|t|)^j bound(j)/j! ≤ 2π|t|W` for `1 ≤ j ≤ 2r` with `2rW ≤ G`, and the tail bound `H`. -/
theorem central_of_bound {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} {Y : Ω' → ℝ} {χ : Ω → ℂ} {a : ℂ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y Q) (hχ : AEStronglyMeasurable χ P) (hχ1 : ∀ ω, ‖χ ω‖ ≤ 1)
    (ha : ‖a‖ ≤ 1) {r : ℕ} (hr1 : 1 ≤ r)
    (hX2 : Integrable (fun ω => X ω ^ (2 * r)) P) (hY2 : Integrable (fun ω => Y ω ^ (2 * r)) Q)
    {bound : ℕ → ℝ} (herr : CentralMomentErrors P Q X Y χ a r bound) {M₂ : ℝ}
    (hM₂ : (∫ ω, |Y ω| ^ (2 * r) ∂Q) ≤ M₂) (t : ℝ) {W G H : ℝ}
    (hterm : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * r →
      (2 * Real.pi * |t|) ^ j * bound j / (j.factorial : ℝ) ≤ 2 * Real.pi * |t| * W)
    (htot : (2 * r : ℝ) * W ≤ G)
    (htail : (2 * Real.pi * |t|) ^ (2 * r) / ((2 * r).factorial : ℝ) * (2 * M₂) ≤ H) :
    ‖(∫ ω, χ ω * e (t * X ω) ∂P) - a * ∫ ω, e (t * Y ω) ∂Q‖ ≤
      ‖(∫ ω, χ ω ∂P) - a‖ + 2 * Real.pi * |t| * G + H := by
  set Δ : ℕ → ℝ := fun j => if j = 0 then ‖(∫ ω, χ ω ∂P) - a‖ else bound j with hΔ
  have hΔj : ∀ j, j ≠ 0 → Δ j = bound j := fun j hj => by simp [hΔ, hj]
  have h2r0 : 2 * r ≠ 0 := by omega
  have hmain := centralComparison_holds Ω Ω' P Q X Y χ a r Δ M₂ hX hY hχ hχ1 ha hr1 hX2 hY2
    (by simp [hΔ])
    (fun j hj1 hj2 => by rw [hΔj j (by omega)]; exact herr.1 j hj1 hj2) hM₂
    (by rw [hΔj _ h2r0]; exact herr.2) t
  refine hmain.trans ?_
  rw [hΔj _ h2r0, show Δ 0 = ‖(∫ ω, χ ω ∂P) - a‖ by simp [hΔ]]
  have hsum : ∑ j ∈ Finset.Ico 1 (2 * r), (2 * Real.pi * |t|) ^ j * Δ j / (j.factorial : ℝ) ≤
      ((2 * r - 1 : ℕ) : ℝ) * (2 * Real.pi * |t| * W) := by
    have := Finset.sum_le_sum (s := Finset.Ico 1 (2 * r))
      (f := fun j => (2 * Real.pi * |t|) ^ j * Δ j / (j.factorial : ℝ))
      (g := fun _ => 2 * Real.pi * |t| * W) (fun j hj => by
        rw [Finset.mem_Ico] at hj
        rw [hΔj j (by omega)]
        exact hterm j hj.1 hj.2.le)
    simpa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using this
  have hlast := hterm (2 * r) (by omega) le_rfl
  have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * r - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hsum
  have htw : 2 * Real.pi * |t| * ((2 * r : ℝ) * W) ≤ 2 * Real.pi * |t| * G :=
    mul_le_mul_of_nonneg_left htot (by positivity)
  have hsplit : (2 * Real.pi * |t|) ^ (2 * r) / ((2 * r).factorial : ℝ) *
      (2 * M₂ + bound (2 * r)) =
      (2 * Real.pi * |t|) ^ (2 * r) / ((2 * r).factorial : ℝ) * (2 * M₂) +
        (2 * Real.pi * |t|) ^ (2 * r) * bound (2 * r) / ((2 * r).factorial : ℝ) := by ring
  rw [hsplit]
  nlinarith

/-- Paper: Lemma `a:central-comparison`, "In particular" clause. -/
theorem centralComparisonConsequence_holds : CentralComparisonConsequenceStatement := by
  intro K M C c hK hM hC hc
  refine ⟨max 1 (4 * Real.pi ^ 2 * Real.exp 1 * K ^ 2 * C * Real.exp (M + 1)), ?_⟩
  intro C₁ hC₁
  have hC₁1 : 1 ≤ C₁ := le_trans (le_max_left _ _) hC₁
  have hC₁big : 4 * Real.pi ^ 2 * Real.exp 1 * K ^ 2 * C * Real.exp (M + 1) ≤ C₁ :=
    le_trans (le_max_right _ _) hC₁
  set U₀ := max 2 (max ((2 * (C₁ + 1) * (2 + |Real.log (2 * Real.pi * C)|) + M) / c)
      ((2 * (2 * (C₁ + 1) + 1 / 2 + M + 2 * Real.pi * K) / c) ^ 2)) with hU₀
  refine ⟨2 * Real.pi + 8 / K, max (Real.exp U₀) (max (1 / C) (4 * K ^ 4)), ?_⟩
  intro L hL Ω Ω' _ _ P Q _ _ X Y χ a hX hY hχ hχ1 ha hX2 hY2 hM2 hreg t ht
  have hLexp : Real.exp U₀ ≤ L := le_trans (le_max_left _ _) hL
  have hLC : 1 / C ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hLexp
  have hu : U₀ ≤ Real.log L := by
    rw [← Real.log_exp U₀]; exact Real.log_le_log (Real.exp_pos _) hLexp
  have hu2 : 2 ≤ Real.log L := le_trans (le_max_left _ _) hu
  have hu1 : 1 ≤ Real.log L := by linarith
  have hu1' : 1 < Real.log L := by linarith
  have huA : (2 * (C₁ + 1) * (2 + |Real.log (2 * Real.pi * C)|) + M) / c ≤ Real.log L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have huB : (2 * (2 * (C₁ + 1) + 1 / 2 + M + 2 * Real.pi * K) / c) ^ 2 ≤ Real.log L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  have hs : 2 * (2 * (C₁ + 1) + 1 / 2 + M + 2 * Real.pi * K) / c ≤ Real.sqrt (Real.log L) := by
    have h0 : 0 ≤ 2 * (2 * (C₁ + 1) + 1 / 2 + M + 2 * Real.pi * K) / c := by positivity
    calc 2 * (2 * (C₁ + 1) + 1 / 2 + M + 2 * Real.pi * K) / c
        = Real.sqrt ((2 * (2 * (C₁ + 1) + 1 / 2 + M + 2 * Real.pi * K) / c) ^ 2) :=
          (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt (Real.log L) := Real.sqrt_le_sqrt huB
  have hCL : 1 ≤ C * L := by
    rw [div_le_iff₀ hC] at hLC; linarith
  have hT1 : K * Real.sqrt (Real.log L / L) ≤ 1 := by
    have hLK : 4 * K ^ 4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
    have hlog : Real.log L ≤ 2 * Real.sqrt L := by
      have := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at this
      linarith
    have hsL : 2 * K ^ 2 ≤ Real.sqrt L := by
      calc 2 * K ^ 2 = Real.sqrt ((2 * K ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt (by nlinarith)
    have hsLpos : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
    have hfrac : K ^ 2 * (Real.log L / L) ≤ 1 := by
      have hLsq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL0.le).symm
      rw [mul_div_assoc', div_le_one hL0]
      calc K ^ 2 * Real.log L ≤ K ^ 2 * (2 * Real.sqrt L) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = (2 * K ^ 2) * Real.sqrt L := by ring
        _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_right hsL hsLpos.le
        _ = L := hLsq.symm
    have hsq : K * Real.sqrt (Real.log L / L) = Real.sqrt (K ^ 2 * (Real.log L / L)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hK.le]
    rw [hsq]
    calc Real.sqrt (K ^ 2 * (Real.log L / L)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hfrac
      _ = 1 := Real.sqrt_one
  have ht1 : |t| ≤ 1 := ht.trans hT1
  set r := centralOrder C₁ L with hr_def
  have hCu0 : 0 ≤ C₁ * Real.log L := by positivity
  have hr_ge : C₁ * Real.log L ≤ r := Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ C₁ * Real.log L + 1 := (Nat.ceil_lt_add_one hCu0).le
  have hr1 : 1 ≤ r := Nat.one_le_ceil_iff.2 (by positivity)
  have htail := centralTail_le hK hM hC hC₁1 hC₁big hL0 hu1 ht hr1 hr_ge
  have hrpow : L ^ (-M) = Real.exp (-M * Real.log L) := by
    rw [Real.rpow_def_of_pos hL0]; ring_nf
  have hfinal : ∀ G H : ℝ, G = Real.exp (-M * Real.log L) →
      H = 8 / K * |t| * Real.exp (-M * Real.log L) →
      ‖(∫ ω, χ ω ∂P) - a‖ + 2 * Real.pi * |t| * G + H =
        ‖(∫ ω, χ ω ∂P) - a‖ + (2 * Real.pi + 8 / K) * |t| * L ^ (-M) := by
    intro G H hG hH; rw [hG, hH, hrpow]; ring
  rcases hreg with hreg | hreg
  · refine (central_of_bound hX hY hχ hχ1 ha hr1 hX2 hY2 hreg hM2 t
      (W := (2 * Real.pi * (C * L)) ^ (2 * r) * Real.exp (-c * Real.log L ^ 3))
      (fun j hj1 hj2 => regimeOne_term hCL ht1 hj1 hj2)
      (regimeOne_total hC hc hL0 hM.le (by linarith) hu1 hr_le huA)
      htail).trans_eq ?_
    exact hfinal _ _ rfl rfl
  · refine (central_of_bound hX hY hχ hχ1 ha hr1 hX2 hY2 hreg hM2 t
      (W := Real.exp (Real.log L / 2) * Real.exp (2 * Real.pi * K * Real.sqrt (Real.log L)) *
        Real.exp (-c * Real.log L ^ 2 / Real.log (Real.log L)))
      (fun j hj1 _ => regimeTwo_term hL0 (by linarith) ht hj1)
      (regimeTwo_total hK hc hu1' hr_le hs)
      htail).trans_eq ?_
    exact hfinal _ _ rfl rfl

/-- Paper: Lemma `a:central-comparison`, the directional form for fixed-dimensional vectors:
the "In particular" clause applied to `X = ∑_i b_iX_i`, `Y = ∑_i b_iY_i`. -/
theorem centralComparisonDirectional_holds : CentralComparisonDirectionalStatement := by
  intro K M C c hK hM hC hc
  obtain ⟨C₁₀, hC₁₀⟩ := centralComparisonConsequence_holds K M C c hK hM hC hc
  refine ⟨C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨A, L₀, hAL⟩ := hC₁₀ C₁ hC₁
  refine ⟨A, L₀, fun L hL d Ω Ω' _ _ P Q _ _ X Y χ a hχ1 ha hχ b _ hXm hYm hX2 hY2 hM2 hreg =>
    ?_⟩
  exact hAL L hL Ω Ω' P Q (fun ω => ∑ i, b i * X ω i) (fun ω => ∑ i, b i * Y ω i) χ a hXm hYm
    hχ hχ1 ha hX2 hY2 hM2 hreg

end GelfondSarnak.LocalLaws
