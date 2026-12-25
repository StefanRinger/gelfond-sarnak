import GelfondSarnak.PisotNumeration.CRankFixed
import GelfondSarnak.PisotNumeration.CCharMain
import GelfondSarnak.PisotNumeration.CTermTableModes

/-!
# Theorem `c:rank-character`

Paper, Appendix `pisot.tex`, Theorem `c:rank-character`: under the trace hypothesis
`c:rank-trace`, the rank score `z_G` satisfies the case-(P) character bound
`c:pisot-character-bound`, with the same `D = |f_β(1)|`.

Proof (as in the paper): at the marker width `w = ⌊εΘ log_β X⌋`, `Θ = ‖Dθ_{j₀}‖²`, the rank sum
is the case-(P) sum against the reading of the corrections (`crank_fixed`); the smoothing error
`H^{−6C}`, the failures `H^{−c_f}` and the modes `H^{E_M}X^{−c₂Θ}` are all `X^{−c₃Θ}` for
`H = β^w ≍ X^{εΘ}`; when `w` is below the fixed threshold, `X^Θ` is bounded and the trivial
bound suffices.

* `crank_bound_of_caseP`: the bound for `z_G` from the case-(P) bound for `z_+(·/c)` with twists
  of degree `≤ max(k, s)`;
* `crank_character`: `CRankStatement`, from the inputs of case (P) (`CLocLocalStatement`,
  `CArithSamplingStatement`), exactly as in `cchar_masterCRowOne`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

/-- The width `w = ⌊t log_β X⌋` gives `β^w ≤ X^t ≤ β^{w+1}`. -/
theorem crank_width {β X t : ℝ} (hβ : 1 < β) (hX : 1 ≤ X) (ht : 0 ≤ t) :
    β ^ ⌊t * Real.logb β X⌋₊ ≤ X ^ t ∧ X ^ t ≤ β * β ^ ⌊t * Real.logb β X⌋₊ := by
  have hβ0 : 0 < β := by linarith
  have hX0 : 0 < X := by linarith
  have hL : 0 ≤ Real.logb β X := Real.logb_nonneg hβ hX
  set u := t * Real.logb β X with hu
  have hu0 : 0 ≤ u := mul_nonneg ht hL
  have hXt : X ^ t = β ^ u := by
    rw [hu, mul_comm, Real.rpow_mul hβ0.le, Real.rpow_logb hβ0 hβ.ne' hX0]
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
  have h2 : u < ⌊u⌋₊ + 1 := Nat.lt_floor_add_one u
  rw [hXt]
  constructor
  · rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hβ.le h1
  · calc β ^ u ≤ β ^ ((⌊u⌋₊ : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hβ.le h2.le
      _ = β * β ^ ⌊u⌋₊ := by rw [Real.rpow_add hβ0, Real.rpow_one, Real.rpow_natCast, mul_comm]

/-- Below the threshold, `X^t < β^{w₀}`. -/
theorem crank_width_small {β X t : ℝ} (hβ : 1 < β) (hX : 1 ≤ X) (ht : 0 ≤ t) {w₀ : ℕ}
    (h : ⌊t * Real.logb β X⌋₊ < w₀) : X ^ t < β ^ w₀ := by
  have hβ0 : 0 < β := by linarith
  have hX0 : 0 < X := by linarith
  have hL : 0 ≤ Real.logb β X := Real.logb_nonneg hβ hX
  have hu0 : 0 ≤ t * Real.logb β X := mul_nonneg ht hL
  have hlt : t * Real.logb β X < w₀ := (Nat.floor_lt hu0).1 h
  have hXt : X ^ t = β ^ (t * Real.logb β X) := by
    rw [mul_comm, Real.rpow_mul hβ0.le, Real.rpow_logb hβ0 hβ.ne' hX0]
  rw [hXt, ← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt hβ hlt

/-- `X^{−a} ≤ X^{−b}` for `b ≤ a`, `X ≥ 1`. -/
theorem crank_rpow_anti {X a b : ℝ} (hX : 1 ≤ X) (hab : b ≤ a) : X ^ (-a) ≤ X ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_le hX (by linarith)

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:rank-character. The character bound for the rank score from the case-(P) bound
(with twists of degree `≤ max(k, s)`) for the same `c`. -/
theorem crank_bound_of_caseP (hW : WeakFiniteness) (hP : IsPisot β)
    (hβZ : ∀ n : ℤ, (n : ℝ) ≠ β) (m : ℝ → ℕ) (hm : ∀ a ∈ caps β, 0 < m a)
    (bstar : ℝ → ℕ → ℤ) (c : Fld β) (hc : 0 < (c : ℝ)) (htr : CRankTrace β m c)
    (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (hS : S.Nonempty) (k : ℕ)
    (hcaseP : PisotCharacterBound β (c : ℝ) P S (max k P.natDegree)) :
    CCharScoreBound (crankScore β m bstar) (resonanceD β) P S k := by
  obtain ⟨c₂, CP, cf, Cf, cH, Km, c0, A, EM, ET, n0, wmin, Cn, hc₂, hCP, hcf, hCf, hcH, hKm,
    hc0, hc08, hET1, hCn1, -, hfix⟩ :=
    crank_fixed hW hP hβZ m hm bstar c hc htr P hPint hP1 hlead S hS k hcaseP
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set A3 := cTermA3 β P.natDegree with hA3
  set ε : ℝ := min (min (1 / (100 * ((A3 : ℝ) + 1))) (1 / (2 * (ET : ℝ))))
    (min (c₂ / (2 * ((EM : ℝ) + 1))) (c0 / (2 * ((EM : ℝ) + 1)))) with hεdef
  have hET0 : (0 : ℝ) < ET := by exact_mod_cast hET1
  have hε0 : 0 < ε := by
    rw [hεdef]
    refine lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1 / (100 * ((A3 : ℝ) + 1)) := (min_le_left _ _).trans (min_le_left _ _)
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
  have hεA : ε ≤ 1 / (100 * ((A3 : ℝ) + 1)) := hε1
  obtain ⟨CA, hCA0, hCA⟩ := cterm_log_pow_bound A (b := c0 / 4) (by positivity) (by linarith)
  set c₃ : ℝ := min (min ε c0) (min (c₂ / 2) (cf * ε)) with hc₃def
  have hc₃0 : 0 < c₃ := lt_min (lt_min hε0 hc0) (lt_min (by positivity) (by positivity))
  have hc₃ε : c₃ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hc₃0' : c₃ ≤ c0 := (min_le_left _ _).trans (min_le_right _ _)
  have hc₃2 : c₃ ≤ c₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃f : c₃ ≤ cf * ε := (min_le_right _ _).trans (min_le_right _ _)
  set Cfin : ℝ := 2 * cH * β + 4 * Km * CA + CP + 4 * (n0 + S.card * (Cf * β ^ cf)) +
    2 * β ^ wmin with hCfin
  have hCfin0 : 0 ≤ Cfin := by positivity
  refine ⟨c₃, hc₃0, Cfin, hCfin0, ?_⟩
  intro X hX weight cut hlow hup b θ Q hQ j₀ hj₀
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  set Θ := distZ ((resonanceD β : ℝ) * θ j₀) ^ 2 with hΘ
  have hΘ0 : 0 ≤ Θ := sq_nonneg _
  have hΘ4 : Θ ≤ 1 / 4 := by
    have h := abs_sub_round ((resonanceD β : ℝ) * θ j₀)
    have h0 : 0 ≤ distZ ((resonanceD β : ℝ) * θ j₀) := abs_nonneg _
    have h2 := pow_le_pow_left₀ h0 h 2
    rw [hΘ]
    unfold distZ at h2 ⊢
    norm_num at h2 ⊢
    exact h2
  set L := Real.log (2 * X) with hL
  have hL1 : 1 ≤ L := cterm_one_le_log_two_mul hX
  have hL6 : L ≤ L ^ 6 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL61 : 1 ≤ L ^ 6 := one_le_pow₀ hL1
  set E := X ^ (-(c₃ * Θ)) with hE
  have hE0 : 0 < E := Real.rpow_pos_of_pos hX0 _
  have hε1' : ε ≤ 1 := hε1.trans (by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ A3 := Nat.cast_nonneg _
    linarith)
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
      eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (crankScore β m bstar (intEval P (n + j) + b j) : ℝ))‖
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
  set w := ⌊(ε * Θ) * Real.logb β X⌋₊ with hw
  by_cases hww : wmin ≤ w
  swap
  · -- below the threshold: `X^{εΘ} < β^{wmin}`
    push Not at hww
    have hsmall := crank_width_small hβ hX1 hεΘ hww
    have h1 : X ^ (c₃ * Θ) ≤ X ^ (ε * Θ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (mul_le_mul_of_nonneg_right hc₃ε hΘ0)
    have h2 : 1 ≤ β ^ wmin * E := by
      rw [hE, Real.rpow_neg hX0.le]
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hX0 _), one_mul]
      linarith
    have h0 : 0 ≤ X * L ^ 6 * E := by positivity
    have hC : 2 * β ^ wmin ≤ Cfin := by
      rw [hCfin]
      have : 0 ≤ 2 * cH * β + 4 * Km * CA + CP + 4 * (n0 + S.card * (Cf * β ^ cf)) := by
        positivity
      linarith
    calc _ ≤ X * (1 + L) := htriv
      _ ≤ 2 * (X * L ^ 6) := hLX
      _ ≤ 2 * (X * L ^ 6) * (β ^ wmin * E) := le_mul_of_one_le_right (by positivity) h2
      _ = (2 * β ^ wmin) * (X * L ^ 6 * E) := by ring
      _ ≤ Cfin * (X * L ^ 6 * E) := mul_le_mul_of_nonneg_right hC h0
      _ = Cfin * X * L ^ 6 * E := by ring
  -- the main case
  obtain ⟨hHX, hXH⟩ := crank_width hβ hX1 hεΘ
  rw [← hw] at hHX hXH
  set H := β ^ w with hH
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
  have hcondA : β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) := by
    refine hHX.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    have h4 : ε / 4 ≤ 1 / (100 * ((A3 : ℝ) + 1)) := by linarith
    linarith
  have hHpow : ∀ n : ℕ, H ^ n ≤ X ^ (ε * Θ * n) := by
    intro n
    rw [Real.rpow_mul_natCast hX0.le]
    exact pow_le_pow_left₀ hH0.le hHX n
  have hcondB : (β ^ w) ^ ET ≤ X ^ (1 / 8 : ℝ) := by
    refine (hHpow ET).trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    have h1 := mul_le_mul_of_nonneg_left hΘ4 (mul_nonneg hε0.le hET0.le)
    have h2 : ε * ET * (1 / 4) ≤ 1 / 2 * (1 / 4) := mul_le_mul_of_nonneg_right hεET (by norm_num)
    linarith [show ε * Θ * ET = ε * ET * Θ by ring]
  have hb := hfix w hww X hX hcondA hcondB weight cut hlow hup b θ Q hQ j₀ hj₀
  rw [← hH] at hb
  -- term 1: the smoothing error
  have hXε : X ^ (-(ε * Θ)) ≤ E := crank_rpow_anti hX1 (mul_le_mul_of_nonneg_right hc₃ε hΘ0)
  have hHinv : H⁻¹ ≤ β * X ^ (-(ε * Θ)) := by
    rw [Real.rpow_neg hX0.le, inv_le_comm₀ hH0 (by positivity), mul_inv, inv_inv]
    have h := mul_le_mul_of_nonneg_left hXH (inv_nonneg.2 hβ0.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hβ0.ne', one_mul] at h
  have hT1 : cH * (H ^ (6 * Cn))⁻¹ * (X * (1 + L)) ≤ 2 * cH * β * X * L ^ 6 * E := by
    have h1 : (H ^ (6 * Cn))⁻¹ ≤ H⁻¹ := by
      refine inv_anti₀ hH0 ?_
      calc H = H ^ 1 := (pow_one H).symm
        _ ≤ H ^ (6 * Cn) := pow_le_pow_right₀ hH1 (by omega)
    have h2 : (H ^ (6 * Cn))⁻¹ ≤ β * E := h1.trans (hHinv.trans
      (mul_le_mul_of_nonneg_left hXε hβ0.le))
    have h3 : X * (1 + L) ≤ 2 * (X * L ^ 6) := hLX
    calc cH * (H ^ (6 * Cn))⁻¹ * (X * (1 + L)) ≤ cH * (β * E) * (2 * (X * L ^ 6)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hcH.le) h3 (by positivity) (by positivity)
      _ = 2 * cH * β * X * L ^ 6 * E := by ring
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
  -- term 3: the failures
  have hHcf : H ^ (-cf) ≤ β ^ cf * E := by
    have h1 : X ^ (ε * Θ) / β ≤ H := by rw [div_le_iff₀ hβ0]; linarith
    have h2 : H ^ (-cf) ≤ (X ^ (ε * Θ) / β) ^ (-cf) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    have h3 : (X ^ (ε * Θ) / β) ^ (-cf) = β ^ cf * X ^ (-(cf * (ε * Θ))) := by
      rw [Real.div_rpow (by positivity) hβ0.le, ← Real.rpow_mul hX0.le, Real.rpow_neg hβ0.le,
        div_eq_mul_inv, inv_inv]
      ring_nf
    have h4 : X ^ (-(cf * (ε * Θ))) ≤ E := by
      refine crank_rpow_anti hX1 ?_
      have := mul_le_mul_of_nonneg_right hc₃f hΘ0
      linarith [show cf * (ε * Θ) = cf * ε * Θ by ring]
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have hT3 : 2 * ((1 + L) * (n0 + S.card * (Cf * X * H ^ (-cf)))) ≤
      4 * (n0 + S.card * (Cf * β ^ cf)) * X * L ^ 6 * E := by
    have h1 : (n0 : ℝ) ≤ n0 * (X * E) := le_mul_of_one_le_right (by positivity) hXE
    have h2 : Cf * X * H ^ (-cf) ≤ Cf * β ^ cf * (X * E) := by
      calc Cf * X * H ^ (-cf) ≤ Cf * X * (β ^ cf * E) :=
            mul_le_mul_of_nonneg_left hHcf (by positivity)
        _ = Cf * β ^ cf * (X * E) := by ring
    have h3 : (n0 : ℝ) + S.card * (Cf * X * H ^ (-cf)) ≤
        (n0 + S.card * (Cf * β ^ cf)) * (X * E) := by
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg S.card)
      calc (n0 : ℝ) + S.card * (Cf * X * H ^ (-cf)) ≤
          n0 * (X * E) + S.card * (Cf * β ^ cf * (X * E)) := add_le_add h1 this
        _ = _ := by ring
    have h4 : 1 + L ≤ 2 * L ^ 6 := by linarith
    have h5 : 0 ≤ (n0 + S.card * (Cf * β ^ cf)) * (X * E) := by positivity
    have h6 : 0 ≤ (n0 : ℝ) + S.card * (Cf * X * H ^ (-cf)) := by positivity
    calc 2 * ((1 + L) * (n0 + S.card * (Cf * X * H ^ (-cf)))) ≤
        2 * ((2 * L ^ 6) * ((n0 + S.card * (Cf * β ^ cf)) * (X * E))) := by
          gcongr
      _ = 4 * (n0 + S.card * (Cf * β ^ cf)) * X * L ^ 6 * E := by ring
  have hfinal : ‖∑ n ∈ cut.indices ⌊X⌋₊, (weight.value n : ℂ) *
      eR (Q.eval (n : ℝ) + ∑ j ∈ S, θ j * (crankScore β m bstar (intEval P (n + j) + b j) : ℝ))‖
      ≤ (2 * cH * β + 4 * Km * CA + CP + 4 * (n0 + S.card * (Cf * β ^ cf))) * X * L ^ 6 * E := by
    refine hb.trans ?_
    have := add_le_add (add_le_add hT1 (mul_add (H ^ EM) _ _ ▸ add_le_add hT2a hT2b)) hT3
    linarith
  refine hfinal.trans ?_
  have h0 : 0 ≤ X * L ^ 6 * E := by positivity
  have hC : 2 * cH * β + 4 * Km * CA + CP + 4 * (n0 + S.card * (Cf * β ^ cf)) ≤ Cfin := by
    rw [hCfin]; have : (0 : ℝ) ≤ 2 * β ^ wmin := by positivity
    linarith
  calc (2 * cH * β + 4 * Km * CA + CP + 4 * (n0 + S.card * (Cf * β ^ cf))) * X * L ^ 6 * E =
      (2 * cH * β + 4 * Km * CA + CP + 4 * (n0 + S.card * (Cf * β ^ cf))) * (X * L ^ 6 * E) := by
        ring
    _ ≤ Cfin * (X * L ^ 6 * E) := mul_le_mul_of_nonneg_right hC h0
    _ = Cfin * X * L ^ 6 * E := by ring

/-- Paper: c:rank-character (Theorem "rank character", Theorem C (i)). Under Barge's
weak finiteness and the trace hypothesis c:rank-trace, the rank score `z_G` of every positive
copy function `m` and every cap table `b^*` satisfies the case-(P) character bound
c:pisot-character-bound with the same resonance integer `D = |f_β(1)|`, for every
integer-valued `P` of degree `s ≥ 1` with positive leading coefficient, every finite nonempty
`S` (a singleton if `s = 1`) and every twist degree `k`. The inputs are exactly those of
case (P) (`cchar_masterCRowOne`): the local theorem c:pisot-local and the arithmetic sampling
c:arithmetic-sampling, used here with twist degree `max(k, s)`. -/
theorem crank_character
    (hLoc : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
      (∀ n : ℤ, (n : ℝ) ≠ β) → CLocLocalStatement β)
    (hSamp : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
      (∀ n : ℤ, (n : ℝ) ≠ β) → CArithSamplingStatement β) :
    CRankStatement := by
  intro hW β _ hP hβZ m hm bstar c hc htr P hPint hP1 hlead S hS hS1 k
  exact crank_bound_of_caseP hW hP hβZ m hm bstar c hc htr P hPint hP1 hlead S hS k
    (cchar_caseP_of β hP (hLoc hW β hP hβZ) (hSamp hW β hP hβZ) c hc P hPint hP1 hlead S hS hS1
      (max k P.natDegree))

end GelfondSarnak.PisotNumeration
