import GelfondSarnak.PisotNumeration.CTermMarkIrr
import GelfondSarnak.PisotNumeration.CTermDyadic

/-!
# `Λ`-weighted trial modes are `o(N)`

Paper, Lemma `c:marker-failure` (2), proof.  If the leading coefficient `α = θa_s` of the
phase `θ(P(n) + b)` satisfies a Liouville bound `|α − a/q| ≥ γq^{−d}`, the minor-arc estimate
(`cterm_dyadic_minor`, with `Y₀ = N^{1/2}` and `R = (1 + log 2N)^{(A+2)/c}`) gives
`∑_{n ≤ N} Λ(n)e(θ(P(n) + b)) = o(N)`, uniformly in `b`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial Filter

/-- `1 + log 2x ≤ (2 + 1/ε)x^ε` for `x ≥ 1`. -/
theorem cterm_ell_le {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log (2 * x) ≤ (2 + 1 / ε) * x ^ ε := by
  have hx0 : 0 < x := by linarith
  rw [Real.log_mul (by norm_num) hx0.ne']
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h3 := Real.log_le_rpow_div hx0.le hε
  have h4 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have : (2 + 1 / ε) * x ^ ε = 2 * x ^ ε + x ^ ε / ε := by ring
  rw [this]
  linarith

/-- `max 2 ((1 + log 2x)^κ) ≤ C x^δ` for `x ≥ 1`. -/
theorem cterm_ell_rpow_le {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → max 2 ((1 + Real.log (2 * x)) ^ κ) ≤ C * x ^ δ := by
  set ε := δ / κ with hε
  have hε0 : 0 < ε := div_pos hδ hκ
  refine ⟨2 + (2 + 1 / ε) ^ κ, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hl0 : 0 ≤ 1 + Real.log (2 * x) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
  have h1 := cterm_ell_le hε0 hx
  have h2 : (1 + Real.log (2 * x)) ^ κ ≤ (2 + 1 / ε) ^ κ * x ^ δ := by
    calc (1 + Real.log (2 * x)) ^ κ ≤ ((2 + 1 / ε) * x ^ ε) ^ κ :=
          Real.rpow_le_rpow hl0 h1 hκ.le
      _ = (2 + 1 / ε) ^ κ * x ^ δ := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le,
            hε, div_mul_cancel₀ _ hκ.ne']
  have h3 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have h4 : 0 ≤ (2 + 1 / ε) ^ κ * x ^ δ := by positivity
  refine max_le (by nlinarith) (h2.trans (by nlinarith))

/-- Paper: c:marker-failure (2), proof. The `Λ`-weighted sums of `e(θ(P(n) + b))` are `o(N)`,
uniformly in `b`, when `θa_s` obeys a Liouville bound. -/
theorem cterm_vm_small (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff)
    (dd : ℕ) {θ γ : ℝ} (hγ : 0 < γ)
    (hL : ∀ (num : ℤ) (q : ℕ), 1 ≤ q →
      γ / (q : ℝ) ^ dd ≤ |θ * (P.leadingCoeff : ℝ) - num / q|) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℝ,
      ‖∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        e (θ * ((ctermPR P).eval (n : ℝ) + b))‖ ≤ η * N := by
  obtain ⟨K, c, A, hK, hc, hmin⟩ := cterm_dyadic_minor P.natDegree hdeg
  set κ1 : ℝ := ((A : ℝ) + 2) / c with hκ1
  have hκ10 : 0 < κ1 := by positivity
  -- the asymptotic conditions
  obtain ⟨C3, hC3, hb3⟩ := cterm_ell_rpow_le hκ10 (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨C4, hC4, hb4⟩ := cterm_ell_rpow_le hκ10
    (show (0 : ℝ) < 1 / (4 * ((dd : ℝ) + 1)) by positivity)
  set ε6 : ℝ := 1 / (16 * ((A : ℝ) + 2)) with hε6
  have hε60 : 0 < ε6 := by positivity
  set C6 : ℝ := 2 + 1 / ε6 with hC6
  set D6 : ℝ := 2 * C6 + 2 * K * C6 ^ (A + 1) with hD6
  have hev : ∀ᶠ x : ℝ in atTop, 9 ≤ x ∧ C3 ≤ x ^ (1 / 4 : ℝ) ∧ 2 ≤ x ^ (1 / 2 : ℝ) ∧
      C4 ^ (dd + 1) / γ < x ^ (1 / 4 : ℝ) ∧ 4 * K / η ≤ Real.log x ∧
      2 * D6 / η ≤ x ^ (1 / 16 : ℝ) := by
    refine (eventually_ge_atTop 9).and ((((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop
      C3)).and (((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 2).and
      (((tendsto_rpow_atTop (by norm_num)).eventually_gt_atTop _).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _)))))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hev] with N hN b
  obtain ⟨h9, hC3x, h2x, hC4x, hlogx, hD6x⟩ := hN
  set x : ℝ := (N : ℝ) with hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set ℓ := 1 + Real.log (2 * x) with hℓ
  have hlogle : Real.log x ≤ ℓ := by
    have := Real.log_le_log hx0 (show x ≤ 2 * x by linarith); linarith
  have hℓ1 : 1 ≤ ℓ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
  have hℓ0 : 0 < ℓ := by linarith
  set Y0 : ℝ := x ^ (1 / 2 : ℝ) with hY0
  set R : ℝ := max 2 (ℓ ^ κ1) with hR
  have hY03 : 3 ≤ Y0 := by
    have : (9 : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h9 (by norm_num)
    have h9' : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h9'] at this; exact this
  have hY0x : Y0 ≤ x := by
    calc Y0 ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRY0 : R ≤ Y0 := by
    have h1 := hb3 x hx1
    have h2 : C3 * x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hC3x (Real.rpow_nonneg hx0.le _)
    have h3 : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Y0 := by
      rw [← Real.rpow_add hx0, hY0]; norm_num
    linarith only [h1, h2, h3, le_max_left 2 ((1 + Real.log (2 * x)) ^ κ1),
      le_max_right 2 ((1 + Real.log (2 * x)) ^ κ1)]
  have hRγ : R ^ (dd + 1) < γ * Y0 := by
    have h1 := hb4 x hx1
    have h2 : R ^ (dd + 1) ≤ (C4 * x ^ (1 / (4 * ((dd : ℝ) + 1)))) ^ (dd + 1) :=
      pow_le_pow_left₀ (by positivity) h1 _
    have h3 : (C4 * x ^ (1 / (4 * ((dd : ℝ) + 1)))) ^ (dd + 1) = C4 ^ (dd + 1) * x ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le]
      congr 2
      push_cast
      field_simp
    have h4 : C4 ^ (dd + 1) < γ * x ^ (1 / 4 : ℝ) := by rwa [div_lt_iff₀ hγ, mul_comm] at hC4x
    have h5 : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Y0 := by
      rw [← Real.rpow_add hx0, hY0]; norm_num
    have h6 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    calc R ^ (dd + 1) ≤ C4 ^ (dd + 1) * x ^ (1 / 4 : ℝ) := h2.trans h3.le
      _ < γ * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_lt_mul_of_pos_right h4 (by positivity)
      _ = γ * Y0 := by rw [mul_assoc, h5]
  -- the polynomial
  set Q : ℝ[X] := C θ * (ctermPR P + C b) with hQ
  have hQdeg : Q.natDegree ≤ P.natDegree := by
    rw [hQ]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · rw [cterm_PR_natDegree]
    · rw [natDegree_C]; exact Nat.zero_le _
  have hQc : Q.coeff P.natDegree = θ * (P.leadingCoeff : ℝ) := by
    rw [hQ, coeff_C_mul, coeff_add, coeff_C, cterm_PR_coeff, Polynomial.leadingCoeff]
    rw [if_neg (by omega), add_zero]
  have hgap : ∀ (num : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ R →
      γ / (q : ℝ) ^ dd ≤ |Q.coeff P.natDegree - (num : ℝ) / (q : ℝ)| := by
    intro num q hq _
    rw [hQc]; exact hL num q hq
  have hmain := hmin (X := x) (Y0 := Y0) (R := R) (γ := γ) dd hY03 hY0x hR2 hRY0 hγ hRγ Q hQdeg
    hgap Targets.ArithmeticWeight.vonMangoldt 1 N le_rfl
  have hsum : ∑ n ∈ Icc 1 N, ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ) *
      e (Q.eval (n : ℝ)) = ∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        e (θ * ((ctermPR P).eval (n : ℝ) + b)) := by
    refine sum_congr rfl fun n _ => ?_
    rw [hQ]
    simp only [eval_mul, eval_C, eval_add]
    rfl
  rw [hsum] at hmain
  refine hmain.trans ?_
  -- the three terms
  have hRc : R ^ (-c) ≤ ℓ ^ (-((A : ℝ) + 2)) := by
    calc R ^ (-c) ≤ (ℓ ^ κ1) ^ (-c) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hℓ0 _) (le_max_right _ _)
            (by linarith)
      _ = ℓ ^ (-((A : ℝ) + 2)) := by
          rw [← Real.rpow_mul hℓ0.le, hκ1]; congr 1; field_simp
  have hY4 : Y0 ^ (-1 / 4 : ℝ) = x ^ (-(1 / 8 : ℝ)) := by
    rw [hY0, ← Real.rpow_mul hx0.le]; norm_num
  have hℓA : ℓ ^ A * ℓ ^ (-((A : ℝ) + 2)) * ℓ = ℓ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hℓ0, show (A : ℝ) + -((A : ℝ) + 2) = -2 by ring,
      Real.rpow_neg hℓ0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hT2 : 2 * ℓ * (K * x * ℓ ^ A * ℓ ^ (-((A : ℝ) + 2))) ≤ η / 2 * x := by
    have : 2 * ℓ * (K * x * ℓ ^ A * ℓ ^ (-((A : ℝ) + 2))) = 2 * K * x * ℓ⁻¹ := by
      rw [← hℓA]; ring
    rw [this]
    have h1 : 4 * K / η ≤ ℓ := hlogx.trans hlogle
    rw [div_le_iff₀ hη] at h1
    have h2 : ℓ⁻¹ ≤ η / (4 * K) := by
      rw [inv_le_comm₀ hℓ0 (by positivity), inv_div, div_le_iff₀ hη]; linarith
    calc 2 * K * x * ℓ⁻¹ ≤ 2 * K * x * (η / (4 * K)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = η / 2 * x := by field_simp; ring
  -- the remaining terms are `O(x^{15/16})`
  have hℓ6 := cterm_ell_le hε60 hx1
  have hx15 : ∀ a : ℝ, a ≤ 15 / 16 → x ^ a ≤ x ^ (15 / 16 : ℝ) :=
    fun a ha => Real.rpow_le_rpow_of_exponent_le hx1 ha
  have hT1 : (Y0 + 1) * ℓ ≤ 2 * C6 * x ^ (15 / 16 : ℝ) := by
    have h1 : 1 ≤ Y0 := by linarith
    have h2 : (Y0 + 1) * ℓ ≤ 2 * Y0 * (C6 * x ^ ε6) :=
      mul_le_mul (by linarith) hℓ6 hℓ0.le (by positivity)
    have h3 : Y0 * x ^ ε6 = x ^ (1 / 2 + ε6) := by rw [hY0, ← Real.rpow_add hx0]
    have h4 : 1 / 2 + ε6 ≤ 15 / 16 := by
      have : ε6 ≤ 1 / 32 := by
        rw [hε6, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
      linarith
    calc (Y0 + 1) * ℓ ≤ 2 * Y0 * (C6 * x ^ ε6) := h2
      _ = 2 * C6 * (Y0 * x ^ ε6) := by ring
      _ ≤ 2 * C6 * x ^ (15 / 16 : ℝ) := by
          rw [h3]; exact mul_le_mul_of_nonneg_left (hx15 _ h4) (by positivity)
  have hT3 : 2 * ℓ * (K * x * ℓ ^ A * x ^ (-(1 / 8 : ℝ))) ≤
      2 * K * C6 ^ (A + 1) * x ^ (15 / 16 : ℝ) := by
    have h1 : ℓ ^ (A + 1) ≤ (C6 * x ^ ε6) ^ (A + 1) := pow_le_pow_left₀ hℓ0.le hℓ6 _
    have h2 : (C6 * x ^ ε6) ^ (A + 1) = C6 ^ (A + 1) * x ^ (ε6 * ((A : ℝ) + 1)) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ ε6), ← Real.rpow_mul hx0.le]; push_cast; ring_nf
    have h3 : x * x ^ (ε6 * ((A : ℝ) + 1)) * x ^ (-(1 / 8 : ℝ)) =
        x ^ (1 + ε6 * ((A : ℝ) + 1) + -(1 / 8 : ℝ)) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
    have h4 : 1 + ε6 * ((A : ℝ) + 1) + -(1 / 8 : ℝ) ≤ 15 / 16 := by
      have : ε6 * ((A : ℝ) + 1) ≤ 1 / 16 := by
        rw [hε6, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have h5 : 2 * ℓ * (K * x * ℓ ^ A * x ^ (-(1 / 8 : ℝ))) =
        2 * K * ℓ ^ (A + 1) * (x * x ^ (-(1 / 8 : ℝ))) := by rw [pow_succ]; ring
    rw [h5]
    calc 2 * K * ℓ ^ (A + 1) * (x * x ^ (-(1 / 8 : ℝ))) ≤
        2 * K * (C6 ^ (A + 1) * x ^ (ε6 * ((A : ℝ) + 1))) * (x * x ^ (-(1 / 8 : ℝ))) := by
          gcongr
          exact h1.trans h2.le
      _ = 2 * K * C6 ^ (A + 1) * (x * x ^ (ε6 * ((A : ℝ) + 1)) * x ^ (-(1 / 8 : ℝ))) := by ring
      _ ≤ 2 * K * C6 ^ (A + 1) * x ^ (15 / 16 : ℝ) := by
          rw [h3]; exact mul_le_mul_of_nonneg_left (hx15 _ h4) (by positivity)
  have hT13 : 2 * C6 * x ^ (15 / 16 : ℝ) + 2 * K * C6 ^ (A + 1) * x ^ (15 / 16 : ℝ) ≤ η / 2 * x := by
    have h1 : x ^ (15 / 16 : ℝ) * x ^ (1 / 16 : ℝ) = x := by
      rw [← Real.rpow_add hx0]; norm_num
    have h2 : D6 ≤ η / 2 * x ^ (1 / 16 : ℝ) := by
      rw [div_le_iff₀ hη] at hD6x; linarith
    calc 2 * C6 * x ^ (15 / 16 : ℝ) + 2 * K * C6 ^ (A + 1) * x ^ (15 / 16 : ℝ) =
        D6 * x ^ (15 / 16 : ℝ) := by rw [hD6]; ring
      _ ≤ η / 2 * x ^ (1 / 16 : ℝ) * x ^ (15 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
      _ = η / 2 * x := by rw [mul_assoc, mul_comm (x ^ (1 / 16 : ℝ)), h1]
  -- assemble
  have hsplit : (Y0 + 1) * (1 + Real.log (2 * x)) + 2 * (1 + Real.log (2 * x)) *
      (K * x * (1 + Real.log (2 * x)) ^ A * (R ^ (-c) + Y0 ^ (-1 / 4 : ℝ))) ≤
      (Y0 + 1) * ℓ + 2 * ℓ * (K * x * ℓ ^ A * ℓ ^ (-((A : ℝ) + 2))) +
        2 * ℓ * (K * x * ℓ ^ A * x ^ (-(1 / 8 : ℝ))) := by
    rw [← hℓ, hY4]
    have h0 : 0 ≤ 2 * ℓ * (K * x * ℓ ^ A) := by positivity
    have e1 : 2 * ℓ * (K * x * ℓ ^ A * (R ^ (-c) + x ^ (-(1 / 8 : ℝ)))) =
        2 * ℓ * (K * x * ℓ ^ A) * R ^ (-c) + 2 * ℓ * (K * x * ℓ ^ A * x ^ (-(1 / 8 : ℝ))) := by ring
    have e2 : 2 * ℓ * (K * x * ℓ ^ A * ℓ ^ (-((A : ℝ) + 2))) =
        2 * ℓ * (K * x * ℓ ^ A) * ℓ ^ (-((A : ℝ) + 2)) := by ring
    rw [e1, e2]
    linarith only [mul_le_mul_of_nonneg_left hRc h0]
  linarith only [hsplit, hT1, hT2, hT3, hT13]

end GelfondSarnak.PisotNumeration
