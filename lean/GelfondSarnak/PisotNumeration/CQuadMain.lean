import GelfondSarnak.PisotNumeration.CQuadPos

/-!
# Theorem `c:quadratic-character`: `F = S` for positive norm

Paper, Appendix `pisot.tex`, proof of Theorem `c:quadratic-character`, positive norm:
"`S = 2Z − e_0`. [...] Each of the `O(K^s)` remaining modes is a polynomial twist of the positive
character with frequencies `2θ_j`; this gives `X^{−c‖2Dθ_{j₀}‖²}`. Choose `K = X^{ηΘ}`."

At the width `w = ⌊εΘ log_β X⌋`, `Θ = ‖2Dθ_{j₀}‖²` (`D_S = 2D`), the three error terms of
`cquad_pos_fixed` are `X^{−c₃Θ}`; below the fixed threshold the trivial bound suffices
(the numerics are those of `crank_bound_of_caseP`).

* `cquad_charS_pos_of_caseP`: the bound for `S` from the case-(P) bound for `Z` with frequencies
  `2θ_j` and twist degree `≤ max(k, s)`;
* `cquad_charS_pos`: the bound for `S`, positive norm, from the inputs of case (P);
* `cquad_character_of`: Theorem `c:quadratic-character` for `F = Z` (both norms) and for `F = S`
  with positive norm.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

/-- Paper: c:quadratic-character (`F = S`, positive norm), from case (P) for `Z = z_+(·/1)`
with twists of degree `≤ max(k, s)`. -/
theorem cquad_charS_pos_of_caseP (q : CQuadData) (h : q.σ = 1) (P : Polynomial ℚ)
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (k : ℕ) (hcaseP : PisotCharacterBound q.β 1 P S (max k P.natDegree)) :
    CCharScoreBound (cquadScore q.β .S) (cquadDF q .S) P S k := by
  have hDF : cquadDF q .S = 2 * cquadD q := by simp [cquadDF, h]
  rw [hDF]
  show CCharScoreBound (cquadS q.β) (2 * cquadD q) P S k
  obtain ⟨c₂, CP, cH, Km, c0, A, EM, ET, n0, wmin, hc₂, hCP, hcH, hKm, hc0, hc08, hET1, -,
    hfix⟩ := cquad_pos_fixed q h P hPint hP1 hlead S k hcaseP
  have hβ : 1 < q.β := q.one_lt
  have hβ0 : 0 < q.β := by linarith
  set ε : ℝ := min (min 1 (1 / (2 * (ET : ℝ))))
    (min (c₂ / (2 * ((EM : ℝ) + 1))) (c0 / (2 * ((EM : ℝ) + 1)))) with hεdef
  have hET0 : (0 : ℝ) < ET := by exact_mod_cast hET1
  have hε0 : 0 < ε := by
    rw [hεdef]
    refine lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / (2 * (ET : ℝ)) := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ c₂ / (2 * ((EM : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ c0 / (2 * ((EM : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hEM0 : (0 : ℝ) ≤ EM := Nat.cast_nonneg _
  have hεEM1 : ε * EM ≤ ε * ((EM : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hε0.le
  have hεEM2 : ε * EM ≤ c₂ / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((EM : ℝ) + 1))).1 hε3
    linarith
  have hεEM0 : ε * EM ≤ c0 / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((EM : ℝ) + 1))).1 hε4
    linarith
  have hεET : ε * ET ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (ET : ℝ))).1 hε2
    linarith
  obtain ⟨CA, hCA0, hCA⟩ := cterm_log_pow_bound A (b := c0 / 4) (by positivity) (by linarith)
  set c₃ : ℝ := min (min ε c0) (c₂ / 2) with hc₃def
  have hc₃0 : 0 < c₃ := lt_min (lt_min hε0 hc0) (by positivity)
  have hc₃ε : c₃ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hc₃0' : c₃ ≤ c0 := (min_le_left _ _).trans (min_le_right _ _)
  have hc₃2 : c₃ ≤ c₂ / 2 := min_le_right _ _
  set Cfin : ℝ := 2 * cH * q.β + 4 * Km * CA + CP + 4 * (n0 : ℝ) + 2 * q.β ^ wmin with hCfin
  have hCfin0 : 0 ≤ Cfin := by positivity
  refine ⟨c₃, hc₃0, Cfin, hCfin0, ?_⟩
  intro X hX weight cut hlow hup b θ Q hQ j₀ hj₀
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  set Θ := distZ (((2 * cquadD q : ℕ) : ℝ) * θ j₀) ^ 2 with hΘ
  have hΘ0 : 0 ≤ Θ := sq_nonneg _
  have hΘ4 : Θ ≤ 1 / 4 := by
    have h := abs_sub_round (((2 * cquadD q : ℕ) : ℝ) * θ j₀)
    have h0 : 0 ≤ distZ (((2 * cquadD q : ℕ) : ℝ) * θ j₀) := abs_nonneg _
    have h2 := pow_le_pow_left₀ h0 h 2
    rw [hΘ]
    unfold distZ at h2 ⊢
    norm_num at h2 ⊢
    exact h2
  have hΘeq : distZ ((resonanceD q.β : ℝ) * (2 * θ j₀)) ^ 2 = Θ := by
    rw [hΘ, q.resonanceD_eq]
    congr 2
    push_cast; ring
  set L := Real.log (2 * X) with hL
  have hL1 : 1 ≤ L := cterm_one_le_log_two_mul hX
  have hL6 : L ≤ L ^ 6 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL61 : 1 ≤ L ^ 6 := one_le_pow₀ hL1
  set E := X ^ (-(c₃ * Θ)) with hE
  have hE0 : 0 < E := Real.rpow_pos_of_pos hX0 _
  have hε1' : ε ≤ 1 := hε1
  have hc₃Θ : c₃ * Θ ≤ 1 / 4 := by
    have h1 : c₃ * Θ ≤ 1 * Θ := mul_le_mul_of_nonneg_right (hc₃ε.trans hε1') hΘ0
    linarith
  have hXE : 1 ≤ X * E := by
    have e1 : X * E = X ^ (1 + -(c₃ * Θ)) := by rw [Real.rpow_add hX0, Real.rpow_one]
    rw [e1]
    exact Real.one_le_rpow hX1 (by linarith)
  have hLX : X * (1 + L) ≤ 2 * (X * L ^ 6) := by
    have : 1 + L ≤ 2 * L ^ 6 := by linarith
    have := mul_le_mul_of_nonneg_left this hX0.le
    linarith
  -- the trivial bound
  have htriv : ‖∑ n ∈ cut.indices ⌊X⌋₊, (weight.value n : ℂ) *
      eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (cquadS q.β (intEval P (n + j) + b j) : ℝ))‖
      ≤ X * (1 + L) := by
    have hsub : cut.indices ⌊X⌋₊ ⊆ Icc 1 ⌊X⌋₊ := by
      unfold Targets.ProgressionCut.indices; exact filter_subset _ _
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ n ∈ cut.indices ⌊X⌋₊, (cTermMaj weight).value n := by
          refine sum_le_sum fun n _ => ?_
          rw [norm_mul, cchar_norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact cterm_maj_abs weight n
      _ ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (cTermMaj weight).value n :=
          sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => cterm_maj_nonneg _ _
      _ ≤ X * (1 + L) := cterm_maj_sum_log hX1 weight 1 ⌊X⌋₊ le_rfl (Nat.floor_le hX0.le)
  have hεΘ : 0 ≤ ε * Θ := by positivity
  set w := ⌊(ε * Θ) * Real.logb q.β X⌋₊ with hw
  by_cases hww : wmin ≤ w
  swap
  · -- below the threshold: `X^{εΘ} < β^{wmin}`
    push Not at hww
    have hsmall := crank_width_small hβ hX1 hεΘ hww
    have h1 : X ^ (c₃ * Θ) ≤ X ^ (ε * Θ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (mul_le_mul_of_nonneg_right hc₃ε hΘ0)
    have h2 : 1 ≤ q.β ^ wmin * E := by
      rw [hE, Real.rpow_neg hX0.le]
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hX0 _), one_mul]
      linarith
    have h0 : 0 ≤ X * L ^ 6 * E := by positivity
    have hC : 2 * q.β ^ wmin ≤ Cfin := by
      rw [hCfin]
      have : 0 ≤ 2 * cH * q.β + 4 * Km * CA + CP + 4 * (n0 : ℝ) := by
        positivity
      linarith
    calc _ ≤ X * (1 + L) := htriv
      _ ≤ 2 * (X * L ^ 6) := hLX
      _ ≤ 2 * (X * L ^ 6) * (q.β ^ wmin * E) := le_mul_of_one_le_right (by positivity) h2
      _ = (2 * q.β ^ wmin) * (X * L ^ 6 * E) := by ring
      _ ≤ Cfin * (X * L ^ 6 * E) := mul_le_mul_of_nonneg_right hC h0
      _ = Cfin * X * L ^ 6 * E := by ring
  -- the main case
  obtain ⟨hHX, hXH⟩ := crank_width hβ hX1 hεΘ
  rw [← hw] at hHX hXH
  set H := q.β ^ w with hH
  have hH1 : 1 ≤ H := one_le_pow₀ hβ.le
  have hH0 : 0 < H := by linarith
  have hεΘ4 : ε * Θ ≤ ε / 4 := by
    have := mul_le_mul_of_nonneg_left hΘ4 hε0.le
    linarith
  have hεΘEM : ε * Θ * EM ≤ (c₂ / 2) * Θ := by
    have := mul_le_mul_of_nonneg_right hεEM2 hΘ0
    linarith [show ε * Θ * EM = ε * EM * Θ by ring]
  have hεΘEM' : ε * Θ * EM ≤ c0 / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hΘ4 (mul_nonneg hε0.le hEM0)
    have h2 : ε * EM * (1 / 4) ≤ c0 / 2 * (1 / 4) := mul_le_mul_of_nonneg_right hεEM0 (by norm_num)
    linarith [show ε * Θ * EM = ε * EM * Θ by ring]
  have hHpow : ∀ n : ℕ, H ^ n ≤ X ^ (ε * Θ * n) := by
    intro n
    rw [Real.rpow_mul_natCast hX0.le]
    exact pow_le_pow_left₀ hH0.le hHX n
  have hcondB : (q.β ^ w) ^ ET ≤ X ^ (1 / 8 : ℝ) := by
    refine (hHpow ET).trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    have h1 := mul_le_mul_of_nonneg_left hΘ4 (mul_nonneg hε0.le hET0.le)
    have h2 : ε * ET * (1 / 4) ≤ 1 / 2 * (1 / 4) := mul_le_mul_of_nonneg_right hεET (by norm_num)
    linarith [show ε * Θ * ET = ε * ET * Θ by ring]
  have hb := hfix w hww X hX hcondB weight cut hlow hup b θ Q hQ j₀ hj₀
  rw [← hH, hΘeq] at hb
  -- term 1: the smoothing error
  have hXε : X ^ (-(ε * Θ)) ≤ E := crank_rpow_anti hX1 (mul_le_mul_of_nonneg_right hc₃ε hΘ0)
  have hHinv : H⁻¹ ≤ q.β * X ^ (-(ε * Θ)) := by
    rw [Real.rpow_neg hX0.le, inv_le_comm₀ hH0 (by positivity), mul_inv, inv_inv]
    have h := mul_le_mul_of_nonneg_left hXH (inv_nonneg.2 hβ0.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hβ0.ne', one_mul] at h
  have hT1 : cH * (H ^ (6 * 1))⁻¹ * (X * (1 + L)) ≤ 2 * cH * q.β * X * L ^ 6 * E := by
    have h1 : (H ^ (6 * 1))⁻¹ ≤ H⁻¹ := by
      refine inv_anti₀ hH0 ?_
      calc H = H ^ 1 := (pow_one H).symm
        _ ≤ H ^ (6 * 1) := pow_le_pow_right₀ hH1 (by norm_num)
    have h2 : (H ^ (6 * 1))⁻¹ ≤ q.β * E := h1.trans (hHinv.trans
      (mul_le_mul_of_nonneg_left hXε hβ0.le))
    have h3 : X * (1 + L) ≤ 2 * (X * L ^ 6) := hLX
    calc cH * (H ^ (6 * 1))⁻¹ * (X * (1 + L)) ≤ cH * (q.β * E) * (2 * (X * L ^ 6)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hcH.le) h3 (by positivity) (by positivity)
      _ = 2 * cH * q.β * X * L ^ 6 * E := by ring
  -- term 2: the modes
  have hHEM : H ^ EM ≤ X ^ (ε * Θ * EM) := hHpow EM
  have hT2a : H ^ EM * (4 * (Km * X ^ (1 - c0) * (1 + L) ^ A)) ≤ 4 * Km * CA * X * L ^ 6 * E := by
    have h1 : X ^ (ε * Θ * EM) ≤ X ^ (c0 / 2) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h2 : (1 + L) ^ A ≤ CA * X ^ (c0 / 4) := hCA X hX
    have h3 : X ^ (c0 / 2) * X ^ (1 - c0) * X ^ (c0 / 4) = X * X ^ (-(c0 / 4)) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
      rw [show X * X ^ (-(c0 / 4)) = X ^ (1 + -(c0 / 4)) by rw [Real.rpow_add hX0, Real.rpow_one]]
      congr 1; ring
    have hc3Θ' : c₃ * Θ ≤ c0 / 4 := by
      have h1 := mul_le_mul_of_nonneg_right hc₃0' hΘ0
      have h2 := mul_le_mul_of_nonneg_left hΘ4 hc0.le
      linarith
    have h4 : X ^ (-(c0 / 4)) ≤ E := crank_rpow_anti hX1 hc3Θ'
    have hp1 : 0 ≤ X ^ (1 - c0) := by positivity
    calc H ^ EM * (4 * (Km * X ^ (1 - c0) * (1 + L) ^ A)) ≤
        X ^ (c0 / 2) * (4 * (Km * X ^ (1 - c0) * (CA * X ^ (c0 / 4)))) := by
          refine mul_le_mul (hHEM.trans h1) ?_ (by positivity) (by positivity)
          gcongr
      _ = 4 * Km * CA * (X ^ (c0 / 2) * X ^ (1 - c0) * X ^ (c0 / 4)) := by ring
      _ = 4 * Km * CA * (X * X ^ (-(c0 / 4))) := by rw [h3]
      _ ≤ 4 * Km * CA * (X * E) := by gcongr
      _ = (4 * Km * CA * (X * E)) * 1 := by ring
      _ ≤ (4 * Km * CA * (X * E)) * L ^ 6 :=
          mul_le_mul_of_nonneg_left hL61 (by positivity)
      _ = 4 * Km * CA * X * L ^ 6 * E := by ring
  have hT2b : H ^ EM * (CP * X * L ^ 6 * X ^ (-(c₂ * Θ))) ≤ CP * X * L ^ 6 * E := by
    have h1 : X ^ (ε * Θ * EM) * X ^ (-(c₂ * Θ)) ≤ E := by
      rw [← Real.rpow_add hX0]
      refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
      have := mul_le_mul_of_nonneg_right hc₃2 hΘ0
      linarith
    have h2 : H ^ EM * X ^ (-(c₂ * Θ)) ≤ E :=
      (mul_le_mul_of_nonneg_right hHEM (by positivity)).trans h1
    calc H ^ EM * (CP * X * L ^ 6 * X ^ (-(c₂ * Θ))) =
        CP * X * L ^ 6 * (H ^ EM * X ^ (-(c₂ * Θ))) := by ring
      _ ≤ CP * X * L ^ 6 * E := mul_le_mul_of_nonneg_left h2 (by positivity)
  -- term 3: the initially negative inputs
  have hT3 : 2 * ((1 + L) * (n0 : ℝ)) ≤ 4 * (n0 : ℝ) * X * L ^ 6 * E := by
    have h1 : (n0 : ℝ) ≤ n0 * (X * E) := le_mul_of_one_le_right (by positivity) hXE
    have h4 : 1 + L ≤ 2 * L ^ 6 := by linarith
    calc 2 * ((1 + L) * (n0 : ℝ)) ≤ 2 * ((2 * L ^ 6) * ((n0 : ℝ) * (X * E))) := by
          gcongr
      _ = 4 * (n0 : ℝ) * X * L ^ 6 * E := by ring
  have hfinal : ‖∑ n ∈ cut.indices ⌊X⌋₊, (weight.value n : ℂ) *
      eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (cquadS q.β (intEval P (n + j) + b j) : ℝ))‖
      ≤ (2 * cH * q.β + 4 * Km * CA + CP + 4 * (n0 : ℝ)) * X * L ^ 6 * E := by
    refine hb.trans ?_
    have := add_le_add (add_le_add hT1 (mul_add (H ^ EM) _ _ ▸ add_le_add hT2a hT2b)) hT3
    linarith
  refine hfinal.trans ?_
  have h0 : 0 ≤ X * L ^ 6 * E := by positivity
  have hC : 2 * cH * q.β + 4 * Km * CA + CP + 4 * (n0 : ℝ) ≤ Cfin := by
    rw [hCfin]; have : (0 : ℝ) ≤ 2 * q.β ^ wmin := by positivity
    linarith
  calc (2 * cH * q.β + 4 * Km * CA + CP + 4 * (n0 : ℝ)) * X * L ^ 6 * E =
      (2 * cH * q.β + 4 * Km * CA + CP + 4 * (n0 : ℝ)) * (X * L ^ 6 * E) := by
        ring
    _ ≤ Cfin * (X * L ^ 6 * E) := mul_le_mul_of_nonneg_right hC h0
    _ = Cfin * X * L ^ 6 * E := by ring


/-- Paper: c:quadratic-character (`F = S`, positive norm), from the inputs of case (P)
(the local theorem c:pisot-local and the arithmetic sampling c:arithmetic-sampling), used with
twist degree `max(k, s)`. -/
theorem cquad_charS_pos
    (hLoc : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CLocLocalStatement β)
    (hSamp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CArithSamplingStatement β)
    (q : CQuadData) (h : q.σ = 1) (P : Polynomial ℚ) (hPint : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (J : Finset ℕ) (hJ : J.Nonempty)
    (hJ1 : P.natDegree = 1 → J.card = 1) (k : ℕ) :
    CCharScoreBound (cquadScore q.β .S) (cquadDF q .S) P J k :=
  cquad_charS_pos_of_caseP q h P hPint hP1 hlead J k
    (cchar_caseB_zplus hLoc hSamp q.β q.isPisot q.nonint P hPint hP1 hlead J hJ hJ1
      (max k P.natDegree))

/-- Paper: c:quadratic-character for `F = Z` (both norms) and for `F = S` with positive norm
`σ = 1`, under Barge's weak finiteness, from the inputs of case (P) (`CLocLocalStatement`,
`CArithSamplingStatement`), exactly as `crank_character`. This is `CQuadCharacterStatement`
except for `F = S` with negative norm `σ = −1`, which is not covered here. -/
theorem cquad_character_of
    (hLoc : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
      (∀ n : ℤ, (n : ℝ) ≠ β) → CLocLocalStatement β)
    (hSamp : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
      (∀ n : ℤ, (n : ℝ) ≠ β) → CArithSamplingStatement β) :
    WeakFiniteness → ∀ (q : CQuadData) (F : CQuadScore), (F = .Z ∨ q.σ = 1) →
      ∀ (P : Polynomial ℚ), IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∀ J : Finset ℕ, J.Nonempty → (P.natDegree = 1 → J.card = 1) → ∀ k : ℕ,
        CCharScoreBound (cquadScore q.β F) (cquadDF q F) P J k := by
  intro hW q F hF P hPint hP1 hlead J hJ hJ1 k
  cases F with
  | Z => exact cquad_charZ (hLoc hW) (hSamp hW) q P hPint hP1 hlead J hJ hJ1 k
  | S =>
    have h : q.σ = 1 := hF.resolve_left (by simp)
    exact cquad_charS_pos (hLoc hW) (hSamp hW) q h P hPint hP1 hlead J hJ hJ1 k

end GelfondSarnak.PisotNumeration
