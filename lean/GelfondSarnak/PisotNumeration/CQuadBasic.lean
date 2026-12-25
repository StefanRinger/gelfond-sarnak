import GelfondSarnak.PisotNumeration.CQuadStatement
import GelfondSarnak.Pisot.ParamCount

/-!
# Quadratic units: the basic facts

Paper, Appendix `pisot.tex`, Section `c:quadratic-units`: for `β² − aβ + σ = 0`, `σ = ±1`,
`β > 1`, put `γ = a − β = σ/β`. Then `a ≥ 3`, `a − 1 < β < a`, `γ = 1/β` for `σ = 1` and
`a ≥ 1`, `a < β < a + 1`, `γ = −1/β` for `σ = −1`; `β` is a nonintegral Pisot unit with
minimal polynomial `X² − aX + σ`, `dimP β = 2` and `resonanceD β = a − 1 − σ = D`
("the trace and norm are integers, and `|γ| < 1` gives the indicated ranges").

Algebra in `𝒪 = ℤ[β]`: every integer polynomial `p` has `p(β) = m + kβ` and `p(γ) = m + kγ`
with the same integers (`cquad_pair`), `p(β) = 0` forces `p(γ) = 0` (`cquad_conj`), and
`m + kβ` determines `(m, k)` (`cquad_lin_inj`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Polynomial

namespace CQuadData

variable (q : CQuadData)

/-- The conjugate `γ = a − β = σ/β`. -/
def γ : ℝ := q.a - q.β

/-- The polynomial `X² − aX + σ`. -/
def poly : ℤ[X] := X ^ 2 - C q.a * X + C q.σ

theorem beta_pos : 0 < q.β := by linarith [q.one_lt]

theorem sum_eq : q.β + q.γ = q.a := by unfold γ; ring

theorem mul_eq : q.β * q.γ = q.σ := by
  unfold γ; have := q.root; linarith [show q.β * (q.a - q.β) = q.a * q.β - q.β ^ 2 by ring]

theorem sq_eq : q.β ^ 2 = q.a * q.β - q.σ := by linarith [q.root]

theorem gamma_sq : q.γ ^ 2 = q.a * q.γ - q.σ := by
  have h1 := q.mul_eq; have h2 := q.sum_eq
  have : q.γ ^ 2 - q.a * q.γ + q.σ = q.γ * (q.γ - q.a) + q.β * q.γ := by rw [h1]; ring
  have h3 : q.γ - q.a = -q.β := by linarith
  rw [h3] at this; linarith [show q.γ * (-q.β) + q.β * q.γ = 0 by ring]

theorem poly_monic : q.poly.Monic := by
  have : q.poly = X ^ 2 + (-C q.a * X + C q.σ) := by unfold poly; ring
  rw [this]
  exact Monic.add_of_left (monic_X_pow 2) (by compute_degree!)

theorem poly_natDegree : q.poly.natDegree = 2 := by
  unfold poly; compute_degree!

theorem aeval_poly (x : ℝ) : aeval x q.poly = x ^ 2 - q.a * x + q.σ := by
  unfold poly; simp

theorem aeval_poly_beta : aeval q.β q.poly = 0 := by rw [aeval_poly]; exact q.root

theorem aeval_poly_gamma : aeval q.γ q.poly = 0 := by
  rw [aeval_poly]; linarith [q.gamma_sq]

theorem isIntegral : IsIntegral ℤ q.β := ⟨q.poly, q.poly_monic, by
  rw [← aeval_def]; exact q.aeval_poly_beta⟩

instance instFact : Fact (IsIntegral ℤ q.β) := ⟨q.isIntegral⟩

/-! ### Positive norm -/

theorem pos_gamma (h : q.σ = 1) : q.γ = 1 / q.β := by
  have := q.mul_eq; rw [h] at this
  field_simp [q.beta_pos.ne']; push_cast at this; linarith

theorem pos_range (h : q.σ = 1) :
    3 ≤ q.a ∧ (q.a : ℝ) - 1 < q.β ∧ q.β < q.a ∧ 0 < q.γ ∧ q.γ < 1 ∧ q.γ < 1 / 2 := by
  have hb := q.one_lt
  have hb0 := q.beta_pos
  have hg := q.pos_gamma h
  have hg0 : 0 < q.γ := by rw [hg]; positivity
  have hg1 : q.γ < 1 := by rw [hg, div_lt_one hb0]; exact hb
  have hs := q.sum_eq
  have ha2 : (2 : ℝ) < q.a := by
    have : q.β + 1 / q.β - 2 = (q.β - 1) ^ 2 / q.β := by field_simp; ring
    have h2 : 0 < (q.β - 1) ^ 2 / q.β := div_pos (by nlinarith) hb0
    rw [← hg] at this; linarith
  have ha3 : 3 ≤ q.a := by
    have : (2 : ℤ) < q.a := by exact_mod_cast ha2
    omega
  have hb2 : 2 < q.β := by
    have : (3 : ℝ) ≤ q.a := by exact_mod_cast ha3
    linarith
  have hg2 : q.γ < 1 / 2 := by
    rw [hg]; exact (div_lt_div_iff_of_pos_left one_pos hb0 two_pos).2 hb2
  exact ⟨ha3, by linarith, by linarith, hg0, hg1, hg2⟩

/-! ### Negative norm -/

theorem neg_gamma (h : q.σ = -1) : q.γ = -1 / q.β := by
  have := q.mul_eq; rw [h] at this
  field_simp [q.beta_pos.ne']; push_cast at this; linarith

theorem neg_range (h : q.σ = -1) :
    1 ≤ q.a ∧ (q.a : ℝ) < q.β ∧ q.β < q.a + 1 ∧ -1 < q.γ ∧ q.γ < 0 := by
  have hb := q.one_lt
  have hb0 := q.beta_pos
  have hg := q.neg_gamma h
  have hg0 : q.γ < 0 := by rw [hg, neg_div]; exact neg_neg_of_pos (by positivity)
  have hg1 : -1 < q.γ := by
    rw [hg, neg_div, neg_lt_neg_iff, div_lt_one hb0]; exact hb
  have hs := q.sum_eq
  have ha0 : (0 : ℝ) < q.a := by linarith
  have ha1 : 1 ≤ q.a := by
    have : (0 : ℤ) < q.a := by exact_mod_cast ha0
    omega
  exact ⟨ha1, by linarith, by linarith, hg1, hg0⟩

/-! ### Nonintegrality, the minimal polynomial, Pisot -/

theorem nonint : ∀ n : ℤ, (n : ℝ) ≠ q.β := by
  intro n hn
  rcases q.hσ with h | h
  · obtain ⟨-, h1, h2, -⟩ := q.pos_range h
    rw [← hn] at h1 h2
    have e1 : q.a - 1 < n := by exact_mod_cast h1
    have e2 : n < q.a := by exact_mod_cast h2
    omega
  · obtain ⟨-, h1, h2, -⟩ := q.neg_range h
    rw [← hn] at h1 h2
    have e1 : q.a < n := by exact_mod_cast h1
    have e2 : n < q.a + 1 := by exact_mod_cast h2
    omega

theorem minpoly_eq : minpoly ℤ q.β = q.poly := by
  have hdvd : minpoly ℤ q.β ∣ q.poly := minpoly.isIntegrallyClosed_dvd q.isIntegral
    q.aeval_poly_beta
  have h2 : 2 ≤ (minpoly ℤ q.β).natDegree := by
    rw [← dimP_eq]; exact two_le_dimP q.nonint
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic q.isIntegral) q.poly_monic hdvd
    (by rw [q.poly_natDegree]; exact h2)).symm

theorem dimP_eq_two : dimP q.β = 2 := by
  rw [dimP_eq, q.minpoly_eq, q.poly_natDegree]

theorem isPisot : IsPisot q.β := by
  refine ⟨q.isIntegral, q.one_lt, fun z hz hne => ?_⟩
  rw [q.minpoly_eq] at hz
  have hz' : z ^ 2 - (q.a : ℂ) * z + (q.σ : ℂ) = 0 := by
    unfold poly at hz; simpa using hz
  have hfac : (z - q.β) * (z - q.γ) = 0 := by
    have h1 : ((q.β : ℝ) : ℂ) + (q.γ : ℂ) = (q.a : ℂ) := by
      rw [← Complex.ofReal_add, q.sum_eq]; simp
    have h2 : ((q.β : ℝ) : ℂ) * (q.γ : ℂ) = (q.σ : ℂ) := by
      rw [← Complex.ofReal_mul, q.mul_eq]; simp
    linear_combination hz' - z * h1 + h2
  rcases mul_eq_zero.1 hfac with h | h
  · exact absurd (sub_eq_zero.1 h) hne
  · rw [sub_eq_zero.1 h, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    rcases q.hσ with hs | hs
    · obtain ⟨-, -, -, h0, h1, -⟩ := q.pos_range hs; constructor <;> linarith
    · obtain ⟨-, -, -, h0, h1⟩ := q.neg_range hs; constructor <;> linarith

theorem D_nonneg : 0 ≤ q.a - 1 - q.σ := by
  rcases q.hσ with h | h
  · obtain ⟨h3, -⟩ := q.pos_range h; omega
  · obtain ⟨h1, -⟩ := q.neg_range h; omega

theorem resonanceD_eq : resonanceD q.β = cquadD q := by
  unfold resonanceD cquadD
  rw [q.minpoly_eq]
  unfold poly
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, one_pow, mul_one]
  have h := q.D_nonneg
  omega

theorem D_pos : 0 < cquadD q := by
  unfold cquadD
  rcases q.hσ with h | h
  · obtain ⟨h3, -⟩ := q.pos_range h; omega
  · obtain ⟨h1, -⟩ := q.neg_range h; omega

/-! ### Algebra in `ℤ[β]` -/

/-- Polynomials of degree `< 2` vanishing at `β` vanish. -/
theorem eq_zero_of_deg_lt (p : ℤ[X]) (hp : p.natDegree < 2) (h0 : aeval q.β p = 0) : p = 0 := by
  have hdvd := minpoly.isIntegrallyClosed_dvd q.isIntegral h0
  rw [q.minpoly_eq] at hdvd
  exact eq_zero_of_dvd_of_natDegree_lt hdvd (by rw [q.poly_natDegree]; exact hp)

/-- `m + kβ` determines `(m, k)`. -/
theorem lin_inj {m k m' k' : ℤ} (h : (m : ℝ) + k * q.β = m' + k' * q.β) : m = m' ∧ k = k' := by
  have hp := q.eq_zero_of_deg_lt (C (m - m') + C (k - k') * X) (by compute_degree!)
    (by simp; linarith)
  have h0 := congrArg (fun p => p.coeff 0) hp
  have h1 := congrArg (fun p => p.coeff 1) hp
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, coeff_X_zero, coeff_zero] at h0 h1
  simp at h0 h1
  omega

/-- Paper: c:quadratic-reflection (conjugation). An integer polynomial vanishing at `β`
vanishes at `γ`. -/
theorem conj (p : ℤ[X]) (hp : aeval q.β p = 0) : aeval q.γ p = 0 := by
  obtain ⟨r, hr⟩ := minpoly.isIntegrallyClosed_dvd q.isIntegral hp
  rw [hr, q.minpoly_eq, map_mul, q.aeval_poly_gamma, zero_mul]

/-- Every element `p(β)` of `ℤ[β]` is `m + kβ`, with conjugate `p(γ) = m + kγ`. -/
theorem pair (p : ℤ[X]) : ∃ m k : ℤ, aeval q.β p = m + k * q.β ∧ aeval q.γ p = m + k * q.γ := by
  set r := p %ₘ q.poly with hr
  have hdeg : r.natDegree < 2 := by
    rw [← q.poly_natDegree]
    exact natDegree_modByMonic_lt p q.poly_monic (by
      intro h1; have := q.poly_natDegree; rw [h1] at this; simp at this)
  have hsplit := modByMonic_add_div p q.poly
  have hrep : r = C (r.coeff 0) + C (r.coeff 1) * X := by
    conv_lhs => rw [as_sum_range' r 2 hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_one]
  refine ⟨r.coeff 0, r.coeff 1, ?_, ?_⟩
  · rw [← hsplit, map_add, map_mul, q.aeval_poly_beta, zero_mul, add_zero, ← hr]
    conv_lhs => rw [hrep]
    simp
  · rw [← hsplit, map_add, map_mul, q.aeval_poly_gamma, zero_mul, add_zero, ← hr]
    conv_lhs => rw [hrep]
    simp

end CQuadData

end GelfondSarnak.PisotNumeration
