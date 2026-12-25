import GelfondSarnak.Pisot.Trials
import GelfondSarnak.Foundation.CharactersCore

/-!
# Separated box trials along arbitrary inputs

Paper, Lemma `c:marker-failure` (proof): "Separated trials at `R` with Fourier range `H³`".

For a box of centre `p` and radius `ε` on `𝕋^d` and test levels `h_0, …, h_{T−1}`, the inputs
`v` failing every test `dZ(p_{h_i}(v/c) − p) < ε`, `p_h(x) = physPoint(−x/β^h)`, are majorized
by the product `∏_i g(p_{h_i}(v/c))` of the nonnegative trigonometric polynomial
`g(y) = 1 + u₀^m − ∏_k u(y_k − p_k)^m`, `u(x) = |1 + e(x)|²/4 = cos²(πx)`, which is at least
one off the box.  Expanding the product, the constant modes give `ĝ(0)^T ≤ q₀^T < 1` per
input, the others are joint characters of frequency `λ = −∑_i ξ(k_i)/(cβ^{h_i})` of degree at
most `m`, with total coefficient mass at most `3^T`:

`∑_{fail} w(n) ≤ q₀^T ∑ w(n) + 3^T max_{k ≠ 0} |∑ w(n) e(v_n λ_k)|`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

/-- `u(x) = |1 + e(x)|²/4 = cos²(πx)`. -/
def ctermU (x : ℝ) : ℝ := Complex.normSq (1 + e x) / 4

theorem cterm_U_complex (x : ℝ) : (ctermU x : ℂ) = (1 + e x) * (1 + e (-x)) / 4 := by
  rw [ctermU, e_neg]
  have : (1 : ℂ) + (starRingEnd ℂ) (e x) = (starRingEnd ℂ) (1 + e x) := by simp
  rw [this, Complex.mul_conj]
  push_cast; ring

theorem cterm_U_nonneg (x : ℝ) : 0 ≤ ctermU x := by
  unfold ctermU; exact div_nonneg (Complex.normSq_nonneg _) (by norm_num)

theorem cterm_U_le_one (x : ℝ) : ctermU x ≤ 1 := by
  unfold ctermU
  rw [Complex.normSq_eq_norm_sq]
  have : ‖1 + e x‖ ≤ 2 := by
    calc ‖1 + e x‖ ≤ ‖(1 : ℂ)‖ + ‖e x‖ := norm_add_le _ _
      _ = 2 := by rw [norm_one, norm_e]; norm_num
  have h0 : 0 ≤ ‖1 + e x‖ := norm_nonneg _
  nlinarith

theorem cterm_normSq_one_add_e (x : ℝ) :
    Complex.normSq (1 + e x) = 2 + 2 * Real.cos (2 * Real.pi * x) := by
  rw [e_eq_exp, Complex.normSq_apply]
  have h : Complex.exp (↑(2 * Real.pi * x) * Complex.I) =
      ↑(Real.cos (2 * Real.pi * x)) + ↑(Real.sin (2 * Real.pi * x)) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
  nlinarith

/-- The value of `u` off a window of radius `ε`. -/
def ctermU0 (ε : ℝ) : ℝ := (2 + 2 * Real.cos (2 * Real.pi * ε)) / 4

theorem cterm_U_le_U0 {ε x : ℝ} (hε : 0 ≤ ε) (hx : ε ≤ dZ x) : ctermU x ≤ ctermU0 ε := by
  unfold ctermU ctermU0
  rw [cterm_normSq_one_add_e]
  have hd : dZ x ≤ 1 / 2 := dZ_le_half x
  have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * dZ x) := by
    unfold dZ
    rcases abs_cases (x - round x) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1, mul_sub,
        show 2 * Real.pi * (round x : ℝ) = (round x : ℤ) * (2 * Real.pi) by ring,
        Real.cos_sub_int_mul_two_pi]
    · rw [h1, mul_neg, Real.cos_neg, mul_sub,
        show 2 * Real.pi * (round x : ℝ) = (round x : ℤ) * (2 * Real.pi) by ring,
        Real.cos_sub_int_mul_two_pi]
  rw [hcos]
  have : Real.cos (2 * Real.pi * dZ x) ≤ Real.cos (2 * Real.pi * ε) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  linarith

theorem cterm_U0_lt_one {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : ctermU0 ε < 1 := by
  unfold ctermU0
  have : Real.cos (2 * Real.pi * ε) < Real.cos 0 := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    · nlinarith [Real.pi_pos]
    · positivity
  rw [Real.cos_zero] at this
  linarith

theorem cterm_U0_nonneg (ε : ℝ) : 0 ≤ ctermU0 ε := by
  unfold ctermU0
  have := Real.neg_one_le_cos (2 * Real.pi * ε)
  linarith

/-- The binomial coefficients of `u^m`. -/
def ctermUc (m : ℕ) (ab : Fin (m + 1) × Fin (m + 1)) : ℝ :=
  ((m.choose ab.1 : ℕ) : ℝ) * ((m.choose ab.2 : ℕ) : ℝ) / 4 ^ m

theorem cterm_Uc_nonneg (m : ℕ) (ab : Fin (m + 1) × Fin (m + 1)) : 0 ≤ ctermUc m ab := by
  unfold ctermUc; positivity

theorem cterm_Uc_sum (m : ℕ) : ∑ ab, ctermUc m ab = 1 := by
  unfold ctermUc
  rw [← Finset.sum_div, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have h : ∑ a : Fin (m + 1), ((m.choose a : ℕ) : ℝ) = 2 ^ m := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ((m.choose a : ℕ) : ℝ))]
    exact_mod_cast Nat.sum_range_choose m
  rw [h, show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
  field_simp

/-- The expansion of `u(x)^m`. -/
theorem cterm_U_pow_expand (m : ℕ) (x : ℝ) :
    ((ctermU x ^ m : ℝ) : ℂ) = ∑ ab : Fin (m + 1) × Fin (m + 1),
      (ctermUc m ab : ℂ) * e ((((ab.1 : ℕ) : ℤ) - ((ab.2 : ℕ) : ℤ) : ℤ) * x) := by
  push_cast
  rw [cterm_U_complex, div_pow, mul_pow]
  have h1 : (1 + e x) ^ m = ∑ a : Fin (m + 1), ((m.choose a : ℕ) : ℂ) * e ((a : ℕ) * x) := by
    rw [add_comm, add_pow, ← Fin.sum_univ_eq_sum_range
      (fun a => e x ^ a * 1 ^ (m - a) * ((m.choose a : ℕ) : ℂ))]
    refine sum_congr rfl fun a _ => ?_
    rw [one_pow, mul_one, ← e_nat_mul, mul_comm]
  have h2 : (1 + e (-x)) ^ m = ∑ b : Fin (m + 1), ((m.choose b : ℕ) : ℂ) * e (-((b : ℕ) * x)) := by
    rw [add_comm, add_pow, ← Fin.sum_univ_eq_sum_range
      (fun b => e (-x) ^ b * 1 ^ (m - b) * ((m.choose b : ℕ) : ℂ))]
    refine sum_congr rfl fun b _ => ?_
    rw [one_pow, mul_one, ← e_nat_mul, mul_comm, mul_neg]
  rw [h1, h2, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun b _ => ?_
  unfold ctermUc
  push_cast
  rw [show ((a : ℕ) - (b : ℕ) : ℝ) * x = (a : ℕ) * x + -((b : ℕ) * x) by ring, e_add]
  ring

theorem cterm_Uc_diag_ge (m : ℕ) :
    1 / ((m : ℝ) + 1) ^ 2 ≤ ∑ ab ∈ univ.filter (fun ab : Fin (m + 1) × Fin (m + 1) =>
      ((ab.1 : ℕ) : ℤ) - ((ab.2 : ℕ) : ℤ) = 0), ctermUc m ab := by
  set a0 : Fin (m + 1) := ⟨m / 2, by omega⟩
  have hmem : (a0, a0) ∈ univ.filter (fun ab : Fin (m + 1) × Fin (m + 1) =>
      ((ab.1 : ℕ) : ℤ) - ((ab.2 : ℕ) : ℤ) = 0) := mem_filter.2 ⟨mem_univ _, sub_self _⟩
  refine le_trans ?_ (single_le_sum (fun ab _ => cterm_Uc_nonneg m ab) hmem)
  unfold ctermUc
  -- the central binomial coefficient is at least the average `2^m/(m + 1)`
  have hmid : (2 : ℝ) ^ m ≤ (m + 1) * ((m.choose (m / 2) : ℕ) : ℝ) := by
    have h := Nat.sum_range_choose m
    have hle : ∑ i ∈ range (m + 1), m.choose i ≤ ∑ _i ∈ range (m + 1), m.choose (m / 2) :=
      sum_le_sum fun i _ => Nat.choose_le_middle i m
    rw [h, sum_const, card_range, smul_eq_mul] at hle
    exact_mod_cast hle
  have h4 : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  simp only [a0]
  rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (0 : ℝ) ≤ 2 ^ m := by positivity
  nlinarith [mul_le_mul hmid hmid h2 (by positivity)]

section Box

variable {d : ℕ}

/-- `Φ(y) = ∏_k u(y_k − p_k)^m`. -/
def ctermPhi (m : ℕ) (p y : Fin d → ℝ) : ℝ := ∏ k, ctermU (y k - p k) ^ m

/-- The box majorant `g(y) = 1 + u₀^m − Φ(y)`. -/
def ctermG (m : ℕ) (ε : ℝ) (p y : Fin d → ℝ) : ℝ := 1 + ctermU0 ε ^ m - ctermPhi m p y

theorem cterm_Phi_nonneg (m : ℕ) (p y : Fin d → ℝ) : 0 ≤ ctermPhi m p y :=
  prod_nonneg fun k _ => pow_nonneg (cterm_U_nonneg _) _

theorem cterm_Phi_le_one (m : ℕ) (p y : Fin d → ℝ) : ctermPhi m p y ≤ 1 :=
  prod_le_one₀ (fun k _ => pow_nonneg (cterm_U_nonneg _) _)
    fun k _ => pow_le_one₀ (cterm_U_nonneg _) (cterm_U_le_one _)

theorem cterm_G_nonneg (m : ℕ) (ε : ℝ) (p y : Fin d → ℝ) : 0 ≤ ctermG m ε p y := by
  unfold ctermG
  have := cterm_Phi_le_one m p y
  have := pow_nonneg (cterm_U0_nonneg ε) m
  linarith

theorem cterm_G_ge_one_of_fail (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (p y : Fin d → ℝ)
    (h : ¬ ∀ k, dZ (y k - p k) < ε) : 1 ≤ ctermG m ε p y := by
  push Not at h
  obtain ⟨k0, hk0⟩ := h
  unfold ctermG ctermPhi
  have h1 : ∏ k, ctermU (y k - p k) ^ m ≤ ctermU0 ε ^ m := by
    rw [← mul_prod_erase _ _ (mem_univ k0)]
    have h2 : ∏ k ∈ univ.erase k0, ctermU (y k - p k) ^ m ≤ 1 :=
      prod_le_one₀ (fun k _ => pow_nonneg (cterm_U_nonneg _) _)
        fun k _ => pow_le_one₀ (cterm_U_nonneg _) (cterm_U_le_one _)
    have h3 : ctermU (y k0 - p k0) ^ m ≤ ctermU0 ε ^ m :=
      pow_le_pow_left₀ (cterm_U_nonneg _) (cterm_U_le_U0 hε hk0) m
    calc ctermU (y k0 - p k0) ^ m * ∏ k ∈ univ.erase k0, ctermU (y k - p k) ^ m ≤
        ctermU0 ε ^ m * 1 :=
          mul_le_mul h3 h2 (prod_nonneg fun k _ => pow_nonneg (cterm_U_nonneg _) _)
            (pow_nonneg (cterm_U0_nonneg ε) m)
      _ = _ := mul_one _
  linarith

/-- The frequencies of the box majorant. -/
def ctermGF {m : ℕ} : Option (Fin d → Fin (m + 1) × Fin (m + 1)) → Fin d → ℤ
  | none => 0
  | some σ => freqF σ

/-- The coefficients of the box majorant. -/
def ctermGB (m : ℕ) (ε : ℝ) : Option (Fin d → Fin (m + 1) × Fin (m + 1)) → ℝ
  | none => 1 + ctermU0 ε ^ m
  | some σ => -∏ k, ctermUc m (σ k)

theorem cterm_G_expand (m : ℕ) (ε : ℝ) (p y : Fin d → ℝ) :
    (ctermG m ε p y : ℂ) = ∑ ι, (ctermGB m ε ι : ℂ) * e (dotR (ctermGF ι) (y - p)) := by
  rw [Fintype.sum_option]
  simp only [ctermGB, ctermGF, dotR_zero_left, e_zero, mul_one]
  have hPhi : (ctermPhi m p y : ℂ) = ∑ σ : Fin d → Fin (m + 1) × Fin (m + 1),
      (∏ k, (ctermUc m (σ k) : ℂ)) * e (dotR (freqF σ) (y - p)) := by
    unfold ctermPhi
    push_cast
    simp_rw [← Complex.ofReal_pow, cterm_U_pow_expand]
    rw [Finset.prod_univ_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, dotR, e_sum]
    congr 1
  unfold ctermG
  push_cast
  rw [hPhi, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  push_cast
  try ring

theorem cterm_GB_mass (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∑ ι : Option (Fin d → Fin (m + 1) × Fin (m + 1)), ‖(ctermGB m ε ι : ℂ)‖ ≤ 3 := by
  rw [Fintype.sum_option]
  simp only [ctermGB, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |1 + ctermU0 ε ^ m| ≤ 2 := by
    have h0 := pow_nonneg (cterm_U0_nonneg ε) m
    have h1 := pow_le_one₀ (cterm_U0_nonneg ε) (cterm_U0_lt_one hε hε2).le (n := m)
    rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : ∑ σ : Fin d → Fin (m + 1) × Fin (m + 1), |-∏ k, ctermUc m (σ k)| = 1 := by
    simp_rw [abs_neg]
    have e : ∀ σ : Fin d → Fin (m + 1) × Fin (m + 1), |∏ k, ctermUc m (σ k)| =
        ∏ k, ctermUc m (σ k) := fun σ =>
      abs_of_nonneg (prod_nonneg fun k _ => cterm_Uc_nonneg m _)
    simp_rw [e]
    rw [← Fintype.prod_sum (fun (_ : Fin d) ab => ctermUc m ab)]
    simp [cterm_Uc_sum]
  linarith

theorem cterm_GB_zero_eq (m : ℕ) (ε : ℝ) :
    ∑ ι ∈ univ.filter (fun ι : Option (Fin d → Fin (m + 1) × Fin (m + 1)) => ctermGF ι = 0),
      ctermGB m ε ι = 1 + ctermU0 ε ^ m - (∑ ab ∈ univ.filter
        (fun ab : Fin (m + 1) × Fin (m + 1) => ((ab.1 : ℕ) : ℤ) - ((ab.2 : ℕ) : ℤ) = 0),
          ctermUc m ab) ^ d := by
  classical
  set D : Fin (m + 1) × Fin (m + 1) → Prop := fun ab => ((ab.1 : ℕ) : ℤ) - ((ab.2 : ℕ) : ℤ) = 0
    with hD
  have hdiag : ∀ σ : Fin d → Fin (m + 1) × Fin (m + 1), (freqF σ = 0) ↔ ∀ k, D (σ k) := by
    intro σ
    constructor
    · intro h k; have := congrFun h k; simpa [freqF, hD] using this
    · intro h; funext k; simpa [freqF, hD] using h k
  rw [Finset.sum_filter, Fintype.sum_option]
  have h0 : (if ctermGF (none : Option (Fin d → Fin (m + 1) × Fin (m + 1))) = 0 then
      ctermGB (d := d) m ε none else 0) = 1 + ctermU0 ε ^ m := by
    simp [ctermGF, ctermGB]
  have hs : ∀ σ : Fin d → Fin (m + 1) × Fin (m + 1),
      (if ctermGF (some σ) = 0 then ctermGB m ε (some σ) else 0) =
        -∏ k, (if D (σ k) then ctermUc m (σ k) else 0) := by
    intro σ
    rw [Finset.prod_ite_zero]
    by_cases h : ∀ k, D (σ k)
    · have h' : ctermGF (some σ) = 0 := (hdiag σ).2 h
      have h'' : ∀ i ∈ univ, D (σ i) := fun i _ => h i
      rw [if_pos h', if_pos h'']; rfl
    · have h' : ¬ ctermGF (some σ) = 0 := fun h' => h ((hdiag σ).1 h')
      have h'' : ¬ ∀ i ∈ univ, D (σ i) := fun h'' => h fun i => h'' i (mem_univ i)
      rw [if_neg h', if_neg h'', neg_zero]
  rw [h0, Finset.sum_congr rfl fun σ _ => hs σ, Finset.sum_neg_distrib,
    ← Fintype.prod_sum (fun (_ : Fin d) ab => if D ab then ctermUc m ab else 0)]
  rw [prod_const, card_univ, Fintype.card_fin, ← Finset.sum_filter]
  ring

theorem cterm_GB_zero (m : ℕ) (ε : ℝ) :
    ∑ ι ∈ univ.filter (fun ι : Option (Fin d → Fin (m + 1) × Fin (m + 1)) => ctermGF ι = 0),
      ctermGB m ε ι ≤ 1 + ctermU0 ε ^ m - (1 / ((m : ℝ) + 1) ^ 2) ^ d := by
  rw [cterm_GB_zero_eq]
  have h2 := pow_le_pow_left₀ (by positivity) (cterm_Uc_diag_ge m) d
  linarith

theorem cterm_GB_zero_nonneg (m : ℕ) (ε : ℝ) :
    0 ≤ ∑ ι ∈ univ.filter (fun ι : Option (Fin d → Fin (m + 1) × Fin (m + 1)) => ctermGF ι = 0),
      ctermGB m ε ι := by
  rw [cterm_GB_zero_eq]
  have h1 : ∑ ab ∈ univ.filter (fun ab : Fin (m + 1) × Fin (m + 1) =>
      ((ab.1 : ℕ) : ℤ) - ((ab.2 : ℕ) : ℤ) = 0), ctermUc m ab ≤ 1 := by
    rw [← cterm_Uc_sum m]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun ab _ _ => cterm_Uc_nonneg m ab
  have h0 : 0 ≤ ∑ ab ∈ univ.filter (fun ab : Fin (m + 1) × Fin (m + 1) =>
      ((ab.1 : ℕ) : ℤ) - ((ab.2 : ℕ) : ℤ) = 0), ctermUc m ab :=
    sum_nonneg fun ab _ => cterm_Uc_nonneg m ab
  have h2 := pow_le_one₀ h0 h1 (n := d)
  have h3 := pow_nonneg (cterm_U0_nonneg ε) m
  linarith

/-- For every window there is a degree with `ĝ(0) < 1`. -/
theorem cterm_exists_m {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ m : ℕ, 1 + ctermU0 ε ^ m - (1 / ((m : ℝ) + 1) ^ 2) ^ d < 1 := by
  have hu0 := cterm_U0_nonneg ε
  have hu1 := cterm_U0_lt_one hε hε2
  have ht : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (2 * d) * ctermU0 ε ^ n)
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * d)
      (abs_lt.2 ⟨by linarith, hu1⟩)
    have h2 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (2 * d) * ctermU0 ε ^ (n + 1))
        Filter.atTop (nhds 0) := h1.comp (Filter.tendsto_add_atTop_nat 1)
    have h3 := h2.div_const (ctermU0 ε)
    by_cases hz : ctermU0 ε = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [hz, zero_pow (by omega), mul_zero]
    · rw [zero_div] at h3
      refine h3.congr fun n => ?_
      push_cast
      rw [pow_succ]; field_simp
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  refine ⟨m, ?_⟩
  have hpos : (0 : ℝ) < ((m : ℝ) + 1) ^ (2 * d) := by positivity
  have : ctermU0 ε ^ m < (1 / ((m : ℝ) + 1) ^ 2) ^ d := by
    rw [div_pow, one_pow, ← pow_mul, lt_div_iff₀ hpos]
    linarith [mul_comm (((m : ℝ) + 1) ^ (2 * d)) (ctermU0 ε ^ m)]
  linarith

/-- The degree of the box majorant: the frequencies are bounded by `m`. -/
theorem cterm_GF_abs_le {m : ℕ} (ι : Option (Fin d → Fin (m + 1) × Fin (m + 1))) (k : Fin d) :
    |ctermGF ι k| ≤ m := by
  cases ι with
  | none => simp [ctermGF]
  | some σ =>
    simp only [ctermGF, freqF]
    have h1 := (σ k).1.2
    have h2 := (σ k).2.2
    rw [abs_le]; constructor <;> omega

end Box

end GelfondSarnak.PisotNumeration
