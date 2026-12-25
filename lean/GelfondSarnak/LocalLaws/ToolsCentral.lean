import GelfondSarnak.LocalLaws.Statements
import GelfondSarnak.LocalLimit.ModelMoments

/-!
# Lemma `a:central-comparison`, inequality (a:central-error)

Paper, `sections/local-limit-tools.tex`, Lemma `a:central-comparison`
("Central comparison with a retained selector"). The proof is the one of the paper: expand
`e(tx)` to order `2r` with the Lagrange remainder `|R_{2r}(x)| ≤ (2π|x|)^{2r}/(2r)!`, subtract
the two expansions term by term, and bound the two remainders by
`(2π|t|)^{2r}(EX^{2r} + E|Y|^{2r})/(2r)! ≤ (2π|t|)^{2r}(2M_{2r} + Δ_{2r})/(2r)!`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory

/-- The Taylor coefficients of `x ↦ e(tx)`: `c_j(t) = (2πit)^j/j!`. -/
def centralTaylorCoeff (t : ℝ) (j : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ j / (j.factorial : ℂ)

theorem norm_centralTaylorCoeff (t : ℝ) (j : ℕ) :
    ‖centralTaylorCoeff t j‖ = (2 * Real.pi * |t|) ^ j / (j.factorial : ℝ) := by
  unfold centralTaylorCoeff
  rw [norm_div, norm_pow, Complex.norm_natCast]
  congr 2
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_two, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one]

/-- Taylor expansion of `e(tx)` in `x` with the Lagrange remainder bound
`|e(tx) − ∑_{j<n} c_j(t)x^j| ≤ (2π|t|)^n|x|^n/n!`. -/
theorem norm_e_mul_sub_taylor (t x : ℝ) (n : ℕ) :
    ‖e (t * x) - ∑ j ∈ Finset.range n, centralTaylorCoeff t j * ((x ^ j : ℝ) : ℂ)‖ ≤
      (2 * Real.pi * |t|) ^ n / (n.factorial : ℝ) * |x| ^ n := by
  have h := GelfondSarnak.LocalLimit.norm_cexp_I_sub_taylor (2 * Real.pi * (t * x)) n
  rw [e_eq_exp]
  have hsum : ∑ j ∈ Finset.range n, centralTaylorCoeff t j * ((x ^ j : ℝ) : ℂ) =
      ∑ k ∈ Finset.range n,
        (((2 * Real.pi * (t * x) : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold centralTaylorCoeff
    push_cast
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
    ring
  rw [hsum]
  refine h.trans (le_of_eq ?_)
  simp only [abs_mul, abs_two, abs_of_pos Real.pi_pos, mul_pow]
  ring

/-- Powers of order at most `n` (`n` even) are dominated by `1 + x^n`. -/
theorem abs_pow_le_one_add_pow_even {x : ℝ} {j n : ℕ} (hj : j ≤ n) (hn : Even n) :
    |x ^ j| ≤ 1 + x ^ n := by
  rw [abs_pow, ← hn.pow_abs]
  rcases le_total |x| 1 with h | h
  · have : |x| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg x) h
    have : 0 ≤ |x| ^ n := pow_nonneg (abs_nonneg x) n
    linarith
  · have : |x| ^ j ≤ |x| ^ n := pow_le_pow_right₀ h hj
    linarith

/-- If `X^n` is integrable for an even `n` on a probability space, so is `X^j` for `j ≤ n`. -/
theorem integrable_pow_of_le_even {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n : ℕ} (hn : Even n)
    (hXn : Integrable (fun ω => X ω ^ n) P) {j : ℕ} (hj : j ≤ n) :
    Integrable (fun ω => X ω ^ j) P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hXn)
    (hX.pow_const j).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_pow_le_one_add_pow_even hj hn

theorem continuous_e' : Continuous e := by
  have : e = fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    funext x; exact e_eq_exp x
  rw [this]
  fun_prop

/-- The remainder estimate on one side: for `|χ| ≤ 1`, `E(χe(tX)) − ∑_{j<n} c_j E(χX^j)` is
bounded by `(2π|t|)^n EX^n/n!` (`n` even). -/
theorem norm_selector_taylor_remainder {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {χ : Ω → ℂ} (hX : AEMeasurable X P)
    (hχ : AEStronglyMeasurable χ P) (hχ1 : ∀ ω, ‖χ ω‖ ≤ 1) {n : ℕ} (hn : Even n)
    (hXn : Integrable (fun ω => X ω ^ n) P) (t : ℝ) :
    ‖(∫ ω, χ ω * e (t * X ω) ∂P) -
        ∑ j ∈ Finset.range n, centralTaylorCoeff t j * ∫ ω, χ ω * ((X ω ^ j : ℝ) : ℂ) ∂P‖ ≤
      (2 * Real.pi * |t|) ^ n / (n.factorial : ℝ) * ∫ ω, X ω ^ n ∂P := by
  have hint : ∀ j ∈ Finset.range n,
      Integrable (fun ω => centralTaylorCoeff t j * (χ ω * ((X ω ^ j : ℝ) : ℂ))) P := by
    intro j hj
    have hXj := integrable_pow_of_le_even hX hn hXn (le_of_lt (Finset.mem_range.1 hj))
    exact (hXj.ofReal.bdd_mul hχ (ae_of_all _ hχ1)).const_mul _
  have hmain : Integrable (fun ω => χ ω * e (t * X ω)) P := by
    refine Integrable.of_bound (hχ.mul ?_) 1 (ae_of_all _ fun ω => ?_)
    · exact (continuous_e'.measurable.comp_aemeasurable (hX.const_mul t)).aestronglyMeasurable
    · rw [norm_mul, norm_e, mul_one]; exact hχ1 ω
  have hsum : ∑ j ∈ Finset.range n, centralTaylorCoeff t j *
        ∫ ω, χ ω * ((X ω ^ j : ℝ) : ℂ) ∂P =
      ∫ ω, ∑ j ∈ Finset.range n, centralTaylorCoeff t j * (χ ω * ((X ω ^ j : ℝ) : ℂ)) ∂P := by
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  rw [hsum, ← integral_sub hmain (integrable_finsetSum _ hint), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hXn.const_mul _)) (ae_of_all _ fun ω => ?_)
  have hfac : ∑ j ∈ Finset.range n, centralTaylorCoeff t j * (χ ω * ((X ω ^ j : ℝ) : ℂ)) =
      χ ω * ∑ j ∈ Finset.range n, centralTaylorCoeff t j * ((X ω ^ j : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfac, ← mul_sub, norm_mul]
  have h1 := norm_e_mul_sub_taylor t (X ω) n
  rw [hn.pow_abs] at h1
  have h0 : 0 ≤ ‖e (t * X ω) -
      ∑ j ∈ Finset.range n, centralTaylorCoeff t j * ((X ω ^ j : ℝ) : ℂ)‖ := norm_nonneg _
  calc ‖χ ω‖ * ‖e (t * X ω) -
        ∑ j ∈ Finset.range n, centralTaylorCoeff t j * ((X ω ^ j : ℝ) : ℂ)‖
      ≤ 1 * ‖e (t * X ω) -
        ∑ j ∈ Finset.range n, centralTaylorCoeff t j * ((X ω ^ j : ℝ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_right (hχ1 ω) h0
    _ ≤ (2 * Real.pi * |t|) ^ n / (n.factorial : ℝ) * X ω ^ n := by rw [one_mul]; exact h1

/-- Paper: Lemma `a:central-comparison`, inequality (a:central-error). -/
theorem centralComparison_holds : CentralComparisonStatement := by
  intro Ω Ω' _ _ P Q _ _ X Y χ a r Δ M₂ hX hY hχ hχ1 ha hr hX2 hY2 h0 hj hM h2r t
  set n := 2 * r with hn_def
  have hn : Even n := even_two_mul r
  have hnpos : 0 < n := by omega
  set K : ℝ := (2 * Real.pi * |t|) ^ n / (n.factorial : ℝ) with hK_def
  have hK0 : 0 ≤ K := by positivity
  -- the remainders
  set DX : ℂ := (∫ ω, χ ω * e (t * X ω) ∂P) -
      ∑ j ∈ Finset.range n, centralTaylorCoeff t j * ∫ ω, χ ω * ((X ω ^ j : ℝ) : ℂ) ∂P
    with hDX
  have hDXb : ‖DX‖ ≤ K * ∫ ω, X ω ^ n ∂P :=
    norm_selector_taylor_remainder hX hχ hχ1 hn hX2 t
  set DY : ℂ := (∫ ω, (1 : ℂ) * e (t * Y ω) ∂Q) -
      ∑ j ∈ Finset.range n, centralTaylorCoeff t j * ∫ ω, (1 : ℂ) * ((Y ω ^ j : ℝ) : ℂ) ∂Q
    with hDY
  have hDYb : ‖DY‖ ≤ K * ∫ ω, Y ω ^ n ∂Q :=
    norm_selector_taylor_remainder (χ := fun _ => (1 : ℂ)) hY aestronglyMeasurable_const
      (fun _ => by simp) hn hY2 t
  simp only [one_mul] at hDY
  have hYint : ∀ j, ∫ ω, ((Y ω ^ j : ℝ) : ℂ) ∂Q = ((∫ ω, Y ω ^ j ∂Q : ℝ) : ℂ) :=
    fun j => integral_complex_ofReal
  have hYn : ∫ ω, Y ω ^ n ∂Q = ∫ ω, |Y ω| ^ n ∂Q := by
    congr 1; funext ω; exact (hn.pow_abs (Y ω)).symm
  -- the decomposition
  have hdecomp : (∫ ω, χ ω * e (t * X ω) ∂P) - a * ∫ ω, e (t * Y ω) ∂Q =
      ∑ j ∈ Finset.range n, centralTaylorCoeff t j *
          ((∫ ω, χ ω * ((X ω ^ j : ℝ) : ℂ) ∂P) - a * ((∫ ω, Y ω ^ j ∂Q : ℝ) : ℂ)) +
        (DX - a * DY) := by
    have eX : (∫ ω, χ ω * e (t * X ω) ∂P) = ∑ j ∈ Finset.range n, centralTaylorCoeff t j *
        ∫ ω, χ ω * ((X ω ^ j : ℝ) : ℂ) ∂P + DX := by rw [hDX]; ring
    have eY : (∫ ω, e (t * Y ω) ∂Q) = ∑ j ∈ Finset.range n, centralTaylorCoeff t j *
        ((∫ ω, Y ω ^ j ∂Q : ℝ) : ℂ) + DY := by
      rw [hDY]; simp only [hYint]; ring
    rw [eX, eY]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    have : ∀ j ∈ Finset.range n, a * (centralTaylorCoeff t j * ((∫ ω, Y ω ^ j ∂Q : ℝ) : ℂ)) =
        centralTaylorCoeff t j * (a * ((∫ ω, Y ω ^ j ∂Q : ℝ) : ℂ)) := fun _ _ => by ring
    rw [Finset.sum_congr rfl this]
    ring
  -- the term `j = 0`
  have hzero : centralTaylorCoeff t 0 *
      ((∫ ω, χ ω * ((X ω ^ 0 : ℝ) : ℂ) ∂P) - a * ((∫ ω, Y ω ^ 0 ∂Q : ℝ) : ℂ)) =
      (∫ ω, χ ω ∂P) - a := by
    simp [centralTaylorCoeff]
  rw [hdecomp, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hnpos, hzero]
  -- the bounds
  have hsumb : ‖∑ j ∈ Finset.Ico 1 n, centralTaylorCoeff t j *
      ((∫ ω, χ ω * ((X ω ^ j : ℝ) : ℂ) ∂P) - a * ((∫ ω, Y ω ^ j ∂Q : ℝ) : ℂ))‖ ≤
      ∑ j ∈ Finset.Ico 1 n, (2 * Real.pi * |t|) ^ j * Δ j / (j.factorial : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hjm => ?_)
    rw [Finset.mem_Ico] at hjm
    rw [norm_mul, norm_centralTaylorCoeff]
    have := hj j hjm.1 hjm.2
    have hc : 0 ≤ (2 * Real.pi * |t|) ^ j / (j.factorial : ℝ) := by positivity
    calc (2 * Real.pi * |t|) ^ j / (j.factorial : ℝ) *
          ‖(∫ ω, χ ω * ((X ω ^ j : ℝ) : ℂ) ∂P) - a * ((∫ ω, Y ω ^ j ∂Q : ℝ) : ℂ)‖
        ≤ (2 * Real.pi * |t|) ^ j / (j.factorial : ℝ) * Δ j :=
          mul_le_mul_of_nonneg_left this hc
      _ = (2 * Real.pi * |t|) ^ j * Δ j / (j.factorial : ℝ) := by ring
  have hEX : ∫ ω, X ω ^ n ∂P ≤ M₂ + Δ n := by
    have := (abs_le.1 h2r).1
    have := (abs_le.1 h2r).2
    rw [hYn] at *
    linarith
  have hremb : ‖DX - a * DY‖ ≤ K * (2 * M₂ + Δ n) := by
    have h1 : ‖a * DY‖ ≤ K * M₂ := by
      rw [norm_mul]
      calc ‖a‖ * ‖DY‖ ≤ 1 * ‖DY‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
        _ ≤ K * M₂ := by
          rw [one_mul]; refine hDYb.trans ?_; rw [hYn]
          exact mul_le_mul_of_nonneg_left hM hK0
    have h2 : ‖DX‖ ≤ K * (M₂ + Δ n) := hDXb.trans (mul_le_mul_of_nonneg_left hEX hK0)
    calc ‖DX - a * DY‖ ≤ ‖DX‖ + ‖a * DY‖ := norm_sub_le _ _
      _ ≤ K * (M₂ + Δ n) + K * M₂ := add_le_add h2 h1
      _ = K * (2 * M₂ + Δ n) := by ring
  calc ‖((∫ ω, χ ω ∂P) - a + ∑ j ∈ Finset.Ico (0 + 1) n, centralTaylorCoeff t j *
          ((∫ ω, χ ω * ((X ω ^ j : ℝ) : ℂ) ∂P) - a * ((∫ ω, Y ω ^ j ∂Q : ℝ) : ℂ))) +
        (DX - a * DY)‖
      ≤ ‖(∫ ω, χ ω ∂P) - a‖ + ‖∑ j ∈ Finset.Ico 1 n, centralTaylorCoeff t j *
          ((∫ ω, χ ω * ((X ω ^ j : ℝ) : ℂ) ∂P) - a * ((∫ ω, Y ω ^ j ∂Q : ℝ) : ℂ))‖ +
        ‖DX - a * DY‖ := by
        refine (norm_add_le _ _).trans ?_
        exact add_le_add_left (norm_add_le _ _) _
    _ ≤ Δ 0 + ∑ j ∈ Finset.Ico 1 n, (2 * Real.pi * |t|) ^ j * Δ j / (j.factorial : ℝ) +
        K * (2 * M₂ + Δ n) := add_le_add (add_le_add h0 hsumb) hremb
    _ = _ := by rw [hK_def]

end GelfondSarnak.LocalLaws
