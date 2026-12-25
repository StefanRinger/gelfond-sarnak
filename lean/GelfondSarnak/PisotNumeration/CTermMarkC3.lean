import GelfondSarnak.PisotNumeration.CTermMarkC2
import GelfondSarnak.Power.FirstDerivativeCalculus

/-!
# Slowly varying polynomial phases

Paper, Lemma `c:marker-failure` (3), proof ("convert length to sample count using
`P'(n) ≫ X^{s−1}`").  For large `x`: `k₁x^{s−1} ≤ P'(x) ≤ k₂x^{s−1}`, `P'` is monotone,
and `k₀x^s ≤ P(x) ≤ k₃x^s`.  The first derivative test (Kusmin–Landau) then bounds
`∑_{X ≤ n < 2X} e(θ(P(n) + b)) ≪ 1/(|θ|X^{s−1})` as long as `|θ|X^{s−1} ≪ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset Polynomial Filter

theorem cterm_PR_lc (P : Polynomial ℚ) : (ctermPR P).leadingCoeff = (P.leadingCoeff : ℝ) := by
  rw [leadingCoeff, cterm_PR_natDegree, cterm_PR_coeff]; rfl

theorem cterm_poly_ev_nonneg (Q : ℝ[X]) (hQ : 0 ≤ Q.leadingCoeff) :
    ∀ᶠ x in atTop, 0 ≤ Q.eval x := by
  by_cases hd : 0 < Q.degree
  · exact (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg Q hd hQ).eventually
      (eventually_ge_atTop 0)
  · push Not at hd
    have h0 := natDegree_eq_zero_iff_degree_le_zero.2 hd
    filter_upwards with x
    rw [eq_C_of_degree_le_zero hd, eval_C]
    rwa [leadingCoeff, h0] at hQ

/-- Eventual two-sided bounds `a/2 x^k < Q(x) < 2a x^k` for a polynomial of degree `k` with
leading coefficient `a > 0`. -/
theorem cterm_poly_ev_bounds (Q : ℝ[X]) (hQ : 0 < Q.leadingCoeff) :
    ∀ᶠ x in atTop, Q.leadingCoeff / 2 * x ^ Q.natDegree < Q.eval x ∧
      Q.eval x < 2 * Q.leadingCoeff * x ^ Q.natDegree := by
  have hQne : Q ≠ 0 := fun h => by rw [h, leadingCoeff_zero] at hQ; exact lt_irrefl _ hQ
  have hdegeq : Q.degree = ((X : ℝ[X]) ^ Q.natDegree).degree := by
    rw [degree_X_pow, degree_eq_natDegree hQne]
  have ht := div_tendsto_atTop_leadingCoeff_div_of_degree_eq Q ((X : ℝ[X]) ^ Q.natDegree) hdegeq
  rw [leadingCoeff_X_pow, div_one] at ht
  have hev1 : ∀ᶠ x in atTop, Q.leadingCoeff / 2 < Q.eval x / ((X : ℝ[X]) ^ Q.natDegree).eval x :=
    ht.eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ x in atTop, Q.eval x / ((X : ℝ[X]) ^ Q.natDegree).eval x < 2 * Q.leadingCoeff :=
    ht.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev1, hev2, eventually_gt_atTop 0] with x h1 h2 hx
  rw [eval_pow, eval_X] at h1 h2
  have hp : 0 < x ^ Q.natDegree := pow_pos hx _
  rw [lt_div_iff₀ hp] at h1
  rw [div_lt_iff₀ hp] at h2
  exact ⟨h1, h2⟩

/-- Paper: c:marker-failure (3), proof. Bounds and monotonicity of `P'` and bounds for `P`. -/
theorem cterm_PR_deriv (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ x1 k0 k1 k2 k3 : ℝ, 1 ≤ x1 ∧ 0 < k0 ∧ 0 < k1 ∧ 0 < k2 ∧ 0 < k3 ∧
      (∀ x, x1 ≤ x → k1 * x ^ (P.natDegree - 1) ≤ (derivative (ctermPR P)).eval x ∧
        (derivative (ctermPR P)).eval x ≤ k2 * x ^ (P.natDegree - 1)) ∧
      (∀ x, x1 ≤ x → k0 * x ^ P.natDegree ≤ (ctermPR P).eval x ∧
        (ctermPR P).eval x ≤ k3 * x ^ P.natDegree) ∧
      MonotoneOn (fun x => (derivative (ctermPR P)).eval x) (Set.Ici x1) := by
  have hlc0 : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlc
  have hspos : (0 : ℝ) < (P.natDegree : ℝ) := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hD1deg : (derivative (ctermPR P)).natDegree = P.natDegree - 1 := by
    rw [natDegree_derivative, cterm_PR_natDegree]
  have hD1lc : (derivative (ctermPR P)).leadingCoeff = (P.leadingCoeff : ℝ) * P.natDegree := by
    rw [leadingCoeff_derivative, cterm_PR_lc, cterm_PR_natDegree]
  have hD1pos : 0 < (derivative (ctermPR P)).leadingCoeff := by rw [hD1lc]; positivity
  have hev1 := cterm_poly_ev_bounds _ hD1pos
  have hev0 := cterm_poly_ev_bounds (ctermPR P) (by rw [cterm_PR_lc]; exact hlc0)
  have hev3 := cterm_poly_ev_nonneg (derivative (derivative (ctermPR P)))
    (by rw [leadingCoeff_derivative]; positivity)
  obtain ⟨x1, hx1⟩ := eventually_atTop.1 (hev1.and (hev0.and (hev3.and (eventually_ge_atTop 1))))
  rw [hD1deg, hD1lc] at hx1
  rw [cterm_PR_lc, cterm_PR_natDegree] at hx1
  refine ⟨x1, (P.leadingCoeff : ℝ) / 2, (P.leadingCoeff : ℝ) * P.natDegree / 2,
    2 * ((P.leadingCoeff : ℝ) * P.natDegree), 2 * (P.leadingCoeff : ℝ),
    (hx1 x1 le_rfl).2.2.2, by positivity, by positivity, by positivity, by positivity,
    fun x hx => ⟨(hx1 x hx).1.1.le, (hx1 x hx).1.2.le⟩,
    fun x hx => ⟨(hx1 x hx).2.1.1.le, (hx1 x hx).2.1.2.le⟩, ?_⟩
  refine monotoneOn_of_deriv_nonneg (convex_Ici x1)
    (derivative (ctermPR P)).continuous.continuousOn
    (derivative (ctermPR P)).differentiable.differentiableOn fun x hx => ?_
  rw [interior_Ici] at hx
  rw [Polynomial.deriv]
  exact (hx1 x (le_of_lt hx)).2.2.1

theorem cterm_PR_hasDeriv (P : Polynomial ℚ) (θ b x : ℝ) :
    HasDerivAt (fun x => θ * ((ctermPR P).eval x + b))
      (θ * (derivative (ctermPR P)).eval x) x := by
  have := (((ctermPR P).hasDerivAt x).add_const b).const_mul θ
  simpa using this

/-- Paper: c:marker-failure (3), proof. The first derivative test for the slowly varying
phases `θ(P(n) + b)`, `X ≤ n < 2X`. -/
theorem cterm_poly_KL (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ X1 k1 k2 : ℝ, 1 ≤ X1 ∧ 0 < k1 ∧ 0 < k2 ∧ ∀ X : ℝ, X1 ≤ X → ∀ θ : ℝ, θ ≠ 0 →
      |θ| * k2 * X ^ (P.natDegree - 1) ≤ 1 / 2 → ∀ b : ℝ,
        ‖∑ n ∈ Ico ⌈X⌉₊ ⌈2 * X⌉₊, e (θ * ((ctermPR P).eval (n : ℝ) + b))‖ ≤
          1 / (|θ| * k1 * X ^ (P.natDegree - 1)) := by
  obtain ⟨x1, -, k1, k2, -, hx1, -, hk1, hk2, -, hbd, -, hmono⟩ := cterm_PR_deriv P hdeg hlc
  refine ⟨x1, k1, k2 * 3 ^ (P.natDegree - 1), hx1, hk1, by positivity,
    fun X hX θ hθ hup b => ?_⟩
  set s1 := P.natDegree - 1
  have hX1 : 1 ≤ X := hx1.trans hX
  have hX0 : 0 < X := by linarith
  set A := ⌈X⌉₊ with hA
  set N1 := ⌈2 * X⌉₊ with hN1
  have hAX : X ≤ (A : ℝ) := Nat.le_ceil X
  have hAX' : (A : ℝ) < X + 1 := Nat.ceil_lt_add_one hX0.le
  have hN1X : (N1 : ℝ) < 2 * X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hAN : A < N1 := by
    have : (A : ℝ) < N1 := by
      have := Nat.le_ceil (2 * X)
      have h2 : ((A : ℕ) : ℝ) ≤ X + 1 := hAX'.le
      -- `⌈X⌉ < ⌈2X⌉` since `X + 1 ≤ 2X`
      have h3 : ⌈X⌉₊ < ⌈2 * X⌉₊ := by
        have : ⌈X⌉₊ + 1 ≤ ⌈2 * X⌉₊ := by
          rw [← Nat.ceil_add_one hX0.le]
          exact Nat.ceil_le_ceil (by linarith)
        omega
      exact_mod_cast h3
    exact_mod_cast this
  obtain ⟨L, hL⟩ : ∃ L, N1 - A = L + 1 := ⟨N1 - A - 1, by omega⟩
  set f : ℝ → ℝ := fun x => θ * ((ctermPR P).eval x + b) with hf
  have hsum : ∑ n ∈ Ico A N1, e (θ * ((ctermPR P).eval (n : ℝ) + b)) =
      ∑ n ∈ range (L + 1), e (f ((A : ℝ) + n)) := by
    rw [sum_Ico_eq_sum_range, hL]
    refine sum_congr rfl fun n _ => ?_
    simp only [hf]; push_cast; rfl
  rw [hsum]
  have hderiv : ∀ x, deriv f x = θ * (derivative (ctermPR P)).eval x :=
    fun x => (cterm_PR_hasDeriv P θ b x).deriv
  have hcont : ContinuousOn f (Set.Icc (A : ℝ) (A + L + 1)) :=
    (continuous_const.mul ((ctermPR P).continuous.add continuous_const)).continuousOn
  have hdiff : DifferentiableOn ℝ f (Set.Ioo (A : ℝ) (A + L + 1)) :=
    fun x _ => (cterm_PR_hasDeriv P θ b x).differentiableAt.differentiableWithinAt
  have hAL : (A : ℝ) + L + 1 = N1 := by
    have : (L : ℝ) + 1 = (N1 : ℝ) - A := by
      have h : ((N1 - A : ℕ) : ℝ) = ((L + 1 : ℕ) : ℝ) := by rw [hL]
      rw [Nat.cast_sub hAN.le] at h
      push_cast at h; linarith
    linarith
  -- the derivative on the interval
  have hXs : 0 < X ^ s1 := pow_pos hX0 _
  have hD : ∀ x ∈ Set.Ioo (A : ℝ) (A + L + 1),
      k1 * X ^ s1 ≤ (derivative (ctermPR P)).eval x ∧
        (derivative (ctermPR P)).eval x ≤ k2 * 3 ^ s1 * X ^ s1 := by
    intro x hx
    rw [hAL] at hx
    have hxX : X ≤ x := hAX.trans hx.1.le
    have hx3 : x ≤ 3 * X := by linarith [hx.2]
    have hb := hbd x (hX.trans hxX)
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0.le hxX _) hk1.le) hb.1
    · refine hb.2.trans ?_
      calc k2 * x ^ s1 ≤ k2 * (3 * X) ^ s1 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hx3 _) hk2.le
        _ = k2 * 3 ^ s1 * X ^ s1 := by rw [mul_pow]; ring
  have hsub : Set.Ioo (A : ℝ) (A + L + 1) ⊆ Set.Ici x1 := fun x hx =>
    Set.mem_Ici.2 (hX.trans (hAX.trans hx.1.le))
  have hgap : 0 < |θ| * k1 * X ^ s1 := by
    have := abs_pos.2 hθ
    positivity
  rcases lt_or_gt_of_ne hθ with hneg | hpos
  · have habs : |θ| = -θ := abs_of_neg hneg
    refine PowerTransfer.first_derivative_sum_of_negative_deriv f A L hgap hcont hdiff
      (fun x hx => ?_) (Or.inr ?_)
    · rw [hderiv]
      obtain ⟨h1, h2⟩ := hD x hx
      rw [habs] at hup ⊢
      constructor
      · have : -θ * (derivative (ctermPR P)).eval x ≤ -θ * (k2 * 3 ^ s1 * X ^ s1) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
        nlinarith
      · have : -θ * (k1 * X ^ s1) ≤ -θ * (derivative (ctermPR P)).eval x :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        nlinarith
    · intro x hx y hy hxy
      rw [hderiv, hderiv]
      have := hmono (hsub hx) (hsub hy) hxy
      exact mul_le_mul_of_nonpos_left this hneg.le
  · have habs : |θ| = θ := abs_of_pos hpos
    refine PowerTransfer.first_derivative_sum_of_deriv f A L hgap hcont hdiff
      (fun x hx => ?_) (Or.inl ?_)
    · rw [hderiv]
      obtain ⟨h1, h2⟩ := hD x hx
      rw [habs] at hup ⊢
      constructor
      · have : θ * (k1 * X ^ s1) ≤ θ * (derivative (ctermPR P)).eval x :=
          mul_le_mul_of_nonneg_left h1 hpos.le
        linarith
      · have : θ * (derivative (ctermPR P)).eval x ≤ θ * (k2 * 3 ^ s1 * X ^ s1) :=
          mul_le_mul_of_nonneg_left h2 hpos.le
        linarith
    · intro x hx y hy hxy
      rw [hderiv, hderiv]
      exact mul_le_mul_of_nonneg_left (hmono (hsub hx) (hsub hy) hxy) hpos.le

end GelfondSarnak.PisotNumeration
