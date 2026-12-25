import GelfondSarnak.PisotNumeration.CTermMarkC5

/-!
# Upper resets for almost all inputs

Paper, Lemma `c:marker-failure` (3), proof.  Cut at the level `q` with
`X^s/H ≤ β^q ≤ βX^s/H`.  The reset word `ρ` occurs at one of the places `q + Gi`, `i < T`,
`T = ⌊w/(4G)⌋`, of the greedy digits of `(P(n) + b)/c` for all `X ≤ n < 2X` outside a set of
`O(XH^{−c₁})` inputs (box trials at `q + J₀ + K + |ρ| + Gi` forcing the reset, counted by the
first derivative test); all these places lie below the top place of the input.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Polynomial

variable {β : ℝ}

theorem cterm_q_exists (hβ : 1 < β) {Y : ℝ} (hY : 1 ≤ Y) :
    ∃ q : ℕ, Y ≤ β ^ q ∧ β ^ q ≤ β * Y := by
  classical
  have hex : ∃ q : ℕ, Y ≤ β ^ q := by
    obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt Y hβ
    exact ⟨q, hq.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, pow_zero]; nlinarith
  · have hlt : ¬ Y ≤ β ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
    push Not at hlt
    have e : β ^ Nat.find hex = β * β ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    exact mul_le_mul_of_nonneg_left hlt.le (by linarith)

theorem cterm_PR_mono (P : Polynomial ℚ) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ x1 k0 k3 : ℝ, 1 ≤ x1 ∧ 0 < k0 ∧ 0 < k3 ∧
      (∀ x, x1 ≤ x → k0 * x ^ P.natDegree ≤ (ctermPR P).eval x ∧
        (ctermPR P).eval x ≤ k3 * x ^ P.natDegree) ∧
      MonotoneOn (fun x => (ctermPR P).eval x) (Set.Ici x1) := by
  obtain ⟨x1, k0, k1, k2, k3, hx1, hk0, hk1, hk2, hk3, hD, hB, -⟩ := cterm_PR_deriv P hdeg hlc
  refine ⟨x1, k0, k3, hx1, hk0, hk3, hB, ?_⟩
  refine monotoneOn_of_deriv_nonneg (convex_Ici x1) (ctermPR P).continuous.continuousOn
    (ctermPR P).differentiable.differentiableOn fun x hx => ?_
  rw [interior_Ici] at hx
  rw [Polynomial.deriv]
  have hx' : x1 ≤ x := le_of_lt hx
  have h1 := (hD x hx').1
  have hx0 : 0 < x := by linarith
  have h2 : 0 ≤ k1 * x ^ (P.natDegree - 1) := by positivity
  linarith

variable [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper: c:marker-failure (3), proof. Upper resets above the cut `q` for almost all inputs. -/
theorem cterm_high_reset (hW : WeakFiniteness) (hP : IsPisot β) {P : Polynomial ℚ}
    (hPI : IntegerValued P) (hdeg : 1 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) {c : ℝ}
    (hc : 0 < c) (Fr : PisotFrame (lowFirst M) β) :
    ∃ (c1 C : ℝ) (w1 : ℕ), 0 < c1 ∧ c1 ≤ 1 ∧ 0 < C ∧ ∀ w : ℕ, w1 ≤ w → ∀ X : ℝ,
      (β ^ w) ^ 2 ≤ X → ∀ q : ℕ, X ^ P.natDegree / β ^ w ≤ β ^ q →
      β ^ q ≤ β * (X ^ P.natDegree / β ^ w) → ∀ b : ℕ,
      ∃ E : Finset ℕ, ((E.card : ℕ) : ℝ) ≤ C * X * (β ^ w : ℝ) ^ (-c1) ∧
        ∀ n ∈ Ico ⌈X⌉₊ ⌈2 * X⌉₊, n ∉ E → ∃ p, q ≤ p ∧
          p + (cTermRho Fr).length < topPlace β (((intEval P n + b : ℤ) : ℝ) / c) ∧
          cTermResetAt β (cTermRho Fr) (((intEval P n + b : ℤ) : ℝ) / c) p := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨K, J₀, p0, ε, hε, hreset⟩ := cterm_reset_trial hW hP Fr
  obtain ⟨ε', hε'def⟩ : ∃ ε', ε' = min ε (1 / 2) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε'def]; exact lt_min hε (by norm_num)
  have hε'2 : ε' ≤ 1 / 2 := by rw [hε'def]; exact min_le_right _ _
  have hε'1 : ε' ≤ ε := by rw [hε'def]; exact min_le_left _ _
  obtain ⟨G0, Qh, Ch, M', X1, hG01, hQ0, hQ1, hCh, hM', hX1, hcount⟩ :=
    cterm_high_count hβ hPI hdeg hlc hc hε'0 hε'2 p0
  obtain ⟨x1, k0, k3, hx1, hk0, hk3, hPb, -⟩ := cterm_PR_mono P hdeg hlc
  obtain ⟨G3, hG3⟩ := pow_unbounded_of_one_lt (3 : ℝ) hβ
  obtain ⟨G, hGdef⟩ : ∃ G, G = max G0 G3 := ⟨_, rfl⟩
  have hGG0 : G0 ≤ G := by rw [hGdef]; exact le_max_left _ _
  have hG1 : 1 ≤ G := le_trans hG01 hGG0
  have h3G : (3 : ℝ) ≤ β ^ G :=
    hG3.le.trans (pow_le_pow_right₀ hβ.le (by rw [hGdef]; exact le_max_right _ _))
  obtain ⟨c01, C01, hc01, hC01, hqT⟩ := cterm_qT_le hβ hQ0 hQ1 G hG1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (cTermRho Fr).length := ⟨_, rfl⟩
  obtain ⟨N1, hN1⟩ := pow_unbounded_of_one_lt (β ^ (1 + ℓ) * c / k0) hβ
  obtain ⟨Nw, hNw⟩ := pow_unbounded_of_one_lt (2 * M' + X1 + x1) hβ
  obtain ⟨c1, hc1def⟩ : ∃ c1 : ℝ, c1 = min c01 (1 / 2) := ⟨_, rfl⟩
  have hc1p : 0 < c1 := by rw [hc1def]; exact lt_min hc01 (by norm_num)
  have hc1a : c1 ≤ c01 := by rw [hc1def]; exact min_le_left _ _
  have hc1b : c1 ≤ 1 / 2 := by rw [hc1def]; exact min_le_right _ _
  have hpl : 0 < β ^ (1 + (J₀ + K + ℓ)) := pow_pos hβ0 _
  refine ⟨c1, 2 * C01 + Ch * β ^ (1 + (J₀ + K + ℓ)), max Nw (2 * N1 + 1), hc1p,
    hc1b.trans (by norm_num), by positivity, fun w hw X hXH q hq1 hq2 b => ?_⟩
  obtain ⟨H, hHdef⟩ : ∃ H, H = β ^ w := ⟨_, rfl⟩
  rw [← hHdef] at hXH hq1 hq2 ⊢
  have hH1 : 1 ≤ H := by rw [hHdef]; exact one_le_pow₀ hβ.le
  have hH0 : 0 < H := by linarith
  have hHNw : 2 * M' + X1 + x1 < H := by
    rw [hHdef]; exact hNw.trans_le (pow_le_pow_right₀ hβ.le (le_of_max_le_left hw))
  have hHX : H ≤ X := by nlinarith
  have hX0 : 0 < X := by linarith
  have hXX1 : X1 ≤ X := by linarith
  have hXx1 : x1 ≤ X := by linarith
  set s := P.natDegree with hs
  have hXs : X ^ s = X ^ (s - 1) * X := by rw [← pow_succ]; congr 1; omega
  have hXs1 : 0 < X ^ (s - 1) := pow_pos hX0 _
  have hXsp : 0 < X ^ s := pow_pos hX0 _
  obtain ⟨T, hTdef⟩ : ∃ T, T = w / (4 * G) := ⟨_, rfl⟩
  obtain ⟨hT1, hT2⟩ := cterm_div_facts w 4 G (by norm_num) hG1
  rw [← hTdef] at hT1 hT2
  obtain ⟨h0, hh0⟩ : ∃ h0, h0 = q + (J₀ + K + ℓ) := ⟨_, rfl⟩
  have hβq : 0 < β ^ q := pow_pos hβ0 q
  -- the hypothesis of the high count
  have hcond : M' * X ^ (s - 1) * (β ^ h0)⁻¹ ≤ 1 / 2 := by
    have h1 : (β ^ h0)⁻¹ ≤ H / X ^ s := by
      have hle : X ^ s / H ≤ β ^ h0 :=
        hq1.trans (pow_le_pow_right₀ hβ.le (by omega))
      have := inv_anti₀ (by positivity) hle
      rwa [inv_div] at this
    calc M' * X ^ (s - 1) * (β ^ h0)⁻¹ ≤ M' * X ^ (s - 1) * (H / X ^ s) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M' * H / X := by rw [hXs]; field_simp
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hX0]
          nlinarith
  refine ⟨(Ico ⌈X⌉₊ ⌈2 * X⌉₊).filter fun n => ∀ i : Fin T, ¬ ∀ k,
      dZ (ctermY β (((intEval P n + b : ℤ) : ℝ) / c) (ctermLev h0 G i) k - p0 k) < ε', ?_, ?_⟩
  · have hc0 := hcount G hGG0 X hXX1 h0 T hcond (b : ℤ)
    refine hc0.trans ?_
    -- `q^T ≤ C₀₁H^{−c₀₁}`
    have hqTw : Qh ^ T ≤ C01 * H ^ (-c01) := by
      rw [hHdef]
      refine hqT w T ?_
      have e : 6 * G * (T + 1) = 6 * (G * (T + 1)) := by ring
      rw [e]; omega
    -- `3^T β^{h₀ + GT}/X^{s−1} ≤ β^{1+ℓ'} X β^{2GT}/H`
    have h3T : (3 : ℝ) ^ T ≤ β ^ (G * T) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) h3G T
    have hpow : β ^ (h0 + G * T) ≤ β * (X ^ s / H) * β ^ (J₀ + K + ℓ) * β ^ (G * T) := by
      rw [hh0, pow_add, pow_add]
      gcongr
    have h2GT : β ^ (2 * (G * T)) ≤ H ^ (1 / 2 : ℝ) := by
      have hsq : (β ^ (2 * (G * T))) ^ 2 ≤ H := by
        rw [← pow_mul, hHdef]
        exact pow_le_pow_right₀ hβ.le (by omega)
      have := Real.abs_le_sqrt hsq
      rw [abs_of_pos (pow_pos hβ0 _), Real.sqrt_eq_rpow] at this
      exact this
    have hHhalf : H ^ (1 / 2 : ℝ) / H = H ^ (-(1 / 2) : ℝ) := by
      rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub_one hH0.ne']
    have hmono1 : H ^ (-c01) ≤ H ^ (-c1) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (neg_le_neg hc1a)
    have hmono2 : H ^ (-(1 / 2) : ℝ) ≤ H ^ (-c1) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (neg_le_neg hc1b)
    have hA : Qh ^ T * (X + 1) ≤ 2 * C01 * X * H ^ (-c1) := by
      have h1 : Qh ^ T * (X + 1) ≤ C01 * H ^ (-c01) * (2 * X) :=
        mul_le_mul hqTw (by linarith) (by linarith) (by positivity)
      have h2 : C01 * H ^ (-c01) * (2 * X) ≤ C01 * H ^ (-c1) * (2 * X) := by gcongr
      linarith
    have hB : 3 ^ T * (Ch * β ^ (h0 + G * T) / X ^ (s - 1)) ≤
        Ch * β ^ (1 + (J₀ + K + ℓ)) * X * H ^ (-c1) := by
      have e1 : 3 ^ T * (Ch * β ^ (h0 + G * T) / X ^ (s - 1)) ≤
          β ^ (G * T) * (Ch * (β * (X ^ s / H) * β ^ (J₀ + K + ℓ) * β ^ (G * T)) /
            X ^ (s - 1)) := by
        gcongr
      have e2 : β ^ (G * T) * (Ch * (β * (X ^ s / H) * β ^ (J₀ + K + ℓ) * β ^ (G * T)) /
            X ^ (s - 1)) = Ch * β ^ (1 + (J₀ + K + ℓ)) * X * (β ^ (2 * (G * T)) / H) := by
        rw [hXs, show 1 + (J₀ + K + ℓ) = (J₀ + K + ℓ) + 1 by ring, pow_succ β (J₀ + K + ℓ),
          show 2 * (G * T) = G * T + G * T by ring, pow_add β (G * T) (G * T)]
        field_simp
      have e3 : β ^ (2 * (G * T)) / H ≤ H ^ (-c1) := by
        calc β ^ (2 * (G * T)) / H ≤ H ^ (1 / 2 : ℝ) / H :=
              div_le_div_of_nonneg_right h2GT hH0.le
          _ = H ^ (-(1 / 2) : ℝ) := hHhalf
          _ ≤ H ^ (-c1) := hmono2
      rw [e2] at e1
      refine e1.trans ?_
      gcongr
    linarith
  · intro n hn hnE
    rw [mem_filter] at hnE
    push Not at hnE
    obtain ⟨i, hi⟩ := hnE hn
    obtain ⟨yn, hyn_def⟩ : ∃ yn, yn = (((intEval P n + b : ℤ) : ℝ) / c) := ⟨_, rfl⟩
    rw [← hyn_def] at hi ⊢
    have hnX : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (mem_Ico.1 hn).1)
    have hyn : yn = ((ctermPR P).eval (n : ℝ) + b) / c := by
      rw [hyn_def, cterm_input_eq hPI]; push_cast; ring
    have hPn := hPb n (hXx1.trans hnX)
    have hn0 : 0 < (n : ℝ) := by linarith
    have hPn0 : 0 ≤ (ctermPR P).eval (n : ℝ) := by
      have : 0 < k0 * (n : ℝ) ^ s := by positivity
      linarith [hPn.1]
    have hy0 : 0 ≤ yn := by rw [hyn]; positivity
    have hyl : k0 * X ^ s / c ≤ yn := by
      rw [hyn]
      apply div_le_div_of_nonneg_right _ hc.le
      have : k0 * X ^ s ≤ k0 * (n : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0.le hnX _) hk0.le
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      linarith [hPn.1]
    have hbox : ∀ k, dZ (ctermY β yn (ctermLev h0 G i) k - p0 k) < ε :=
      fun k => (hi k).trans_le hε'1
    have hlev : J₀ + K + (cTermRho Fr).length ≤ ctermLev h0 G i := by
      unfold ctermLev; rw [← hℓ]; omega
    have hr := hreset yn hy0 _ hlev hbox
    have hpos : ctermLev h0 G i - J₀ - K - (cTermRho Fr).length = q + G * (i : ℕ) := by
      unfold ctermLev; rw [← hℓ]; omega
    rw [hpos] at hr
    refine ⟨q + G * (i : ℕ), le_self_add, ?_, hr⟩
    rw [← hℓ]
    -- `β^{q + GT + ℓ} ≤ y_n`
    have hGi : G * (i : ℕ) ≤ G * T := Nat.mul_le_mul_left _ i.2.le
    have h1 : β ^ (q + G * T + ℓ) ≤ β * (X ^ s / H) * β ^ (G * T) * β ^ ℓ := by
      rw [pow_add β (q + G * T) ℓ, pow_add β q (G * T)]
      gcongr
    have h2 : β ^ (1 + ℓ) * c / k0 * β ^ (G * T) ≤ H := by
      calc β ^ (1 + ℓ) * c / k0 * β ^ (G * T) ≤ β ^ N1 * β ^ (G * T) :=
            mul_le_mul_of_nonneg_right hN1.le (by positivity)
        _ = β ^ (N1 + G * T) := by rw [pow_add]
        _ ≤ β ^ w := pow_le_pow_right₀ hβ.le (by
            have := le_of_max_le_right hw
            omega)
        _ = H := hHdef.symm
    have h3 : β * (X ^ s / H) * β ^ (G * T) * β ^ ℓ ≤ k0 * X ^ s / c := by
      have e : β * (X ^ s / H) * β ^ (G * T) * β ^ ℓ =
          (β ^ (1 + ℓ) * c / k0 * β ^ (G * T)) * (k0 * X ^ s / c) / H := by
        rw [show 1 + ℓ = ℓ + 1 by ring, pow_succ β ℓ]; field_simp
      rw [e, div_le_iff₀ hH0]
      have h4 : 0 ≤ k0 * X ^ s / c := by positivity
      calc (β ^ (1 + ℓ) * c / k0 * β ^ (G * T)) * (k0 * X ^ s / c) ≤ H * (k0 * X ^ s / c) :=
            mul_le_mul_of_nonneg_right h2 h4
        _ = k0 * X ^ s / c * H := mul_comm _ _
    have htop : β ^ (q + G * T + ℓ) ≤ yn := h1.trans (h3.trans hyl)
    have hlt : β ^ (q + G * T + ℓ) < β ^ topPlace β yn :=
      htop.trans_lt (lt_pow_topPlace hβ _)
    have := (pow_lt_pow_iff_right₀ hβ).1 hlt
    omega

end GelfondSarnak.PisotNumeration
