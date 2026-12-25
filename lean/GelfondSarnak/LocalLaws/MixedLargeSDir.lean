import GelfondSarnak.LocalLaws.MixedLargeSData

/-!
# The direction tests of case Z

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, slope tests in case Z: the
tests of `c:ostrowski-directions` for the data measure `mixedsData` with the step parameter
`D₀ u`; the velocity forms are `u` times the reserved values of the arrays scaled by `D₀`, and
the slope mass comes from the weight `mixedsW` at `D₀ u` (`mixeds_slope_mass`).

`mixeds_dir_test`: copy of `PisotNumeration.COst.costs_dir_test` (file `PisotNumeration/COstSDirMass.lean`) for
`mixedsData`, `K = mixedK r s`, `1 ≤ D₀ ≤ N^{2r}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Parameters Filter

variable {a : ℕ → ℕ} {A : ℕ}

open Classical in
/-- Paper: `cllt:mixed-tests`, the direction tests (test 3) for the data of case Z (copy of
`PisotNumeration.COst.costs_dir_test` with the step parameter `D₀ u`). -/
theorem mixeds_dir_test (hb : Bounded a A) (r s : ℕ) (hs : 1 ≤ s) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100000 → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ (sh : COstLShape), sh.s = s → 1 ≤ sh.slopeBound → sh.ng ≤ 2 →
      ∀ (pp : COstSPoly sh) (lset : Finset ℕ), s ∈ lset →
      ∀ (mmW lam : Fin sh.ng → ℤ), (∀ i, lam i ≠ 0) →
        (∀ i, pp.mm i ^ sh.s = lam i * mmW i ^ sh.s) →
        (∀ i, |((sh.s : ℤ) * pp.cf sh.s * lam i : ℝ)| ≤ N ^ (1 / 100 : ℝ)) →
      ∀ (Jg : Finset ℤ), (∀ y ∈ Jg, CSampRowIndep sh.ng 1 s lset (costsAlpha a) mmW
          N (mixedK r s) (y : ℝ)) →
      ∀ (D₀ : ℕ) (hD₀ : 1 ≤ D₀), (D₀ : ℝ) ≤ N ^ (2 * r) →
      ∀ U : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ U →
      ∀ (Y : ℝ) (hY : 0 < Y), (Jg.card : ℝ) ≤ Y →
      ∀ (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u),
        (∀ y u, w y u = mixedsW sh.ng s lset 1 N D₀ (costsAlpha a) mmW (y : ℝ) u) →
      ∃ bad : Finset (Fin (mixedsData a pp Jg U Y hY.le w hw D₀ hD₀).count),
        ∑ ι ∈ bad, (mixedsData a pp Jg U Y hY.le w hw D₀ hD₀).mass ι ≤
          sh.slopeBound * (costlQ ε N) ^ (-1 : ℝ) ∧
        ∀ ι, 0 < (mixedsData a pp Jg U Y hY.le w hw D₀ hD₀).mass ι → ι ∉ bad →
          DirTests a (costlQ ε N) (costlH ε) ((mixedsData a pp Jg U Y hY.le w hw D₀ hD₀).datum ι).vel
            sh.g₀ := by
  intro ε hε hε5
  obtain ⟨N₁, hmass⟩ := mixeds_slope_mass r s hs
  set K : ℕ := mixedK r s with hKdef
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (mixeds_K_facts r s).2.1
  set CH : ℝ := 1 / ε + 2 with hCH
  have hCH0 : 0 < CH := by positivity
  have hA0 : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have ev := (eventually_ge_atTop (max N₁ 2)).and <|
    (eventually_constant_le_rpow (by positivity : (0 : ℝ) < 1199 * ε) (1296 * CH)).and <|
    (csamp_ev_mul_le (864 * CH) (p := 1 - 20 * (K : ℝ)) (q := 0) (by linarith)).and <|
    (csamp_ev_mul_le (16 * ((A : ℝ) + 1)) (p := 60 * ε) (q := 100 * ε) (by linarith)).and <|
    (csamp_ev_mul_le (6 * ((A : ℝ) + 1)) (p := 201 / 100) (q := 4) (by norm_num)).and
    (eventually_constant_le_rpow hε 4)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN sh hsh hsB hng pp lset hsl mmW lam hlam hmm hsize Jg hind D₀ hD₀ hD0N
    U hU Y hY hJY w hw hwdef => ?_⟩
  obtain ⟨hNm, e1, e2, e3, e4, e5⟩ := hN₀ N hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNm
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNm
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  set Q := costlQ ε N with hQdef
  have hQe : ∀ x : ℝ, Q ^ x = N ^ (ε * x) := fun x => by
    rw [hQdef, costlQ, ← Real.rpow_mul hN0.le]
  have hQ4 : 4 ≤ Q := by rw [hQdef, costlQ]; exact e5
  have hQ1 : 1 < Q := by linarith
  have hQ0 : 0 < Q := by linarith
  set H := costlH ε with hHdef
  have hHle : (H : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hεH : ε * H ≤ 1 + ε := by
    have := mul_lt_mul_of_pos_left hHle hε
    rw [mul_add, mul_one, mul_one_div_cancel hε.ne'] at this
    linarith
  subst hsh
  -- the parameters of the slope mass
  set T := costsDirIdx a Q H sh.g₀ with hT
  set F : ℤ := (sh.s : ℤ) * pp.cf sh.s with hF
  set arr : (ℕ × Fin sh.ng × (Fin 2 → ℤ) × ℤ) → CSampResv sh.ng 1 sh.s lset → ℤ :=
    fun τ => csmp2Arr (s := sh.s) (lset := lset) F lam (fun i _ => costsForm a Q sh.g₀ τ i)
    with harr
  set γ : ℝ := Q ^ (-3000 : ℝ) with hγ
  set Hn : ℕ := ⌈Q ^ (6000 : ℝ)⌉₊ with hHn
  have hγ0 : 0 < γ := by positivity
  have hγ4 : γ ≤ 1 / 4 := by
    have h1 : γ ≤ Q ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ1.le (by norm_num)
    have h2 : Q ^ (-1 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by norm_num) hQ4
    linarith
  have hQ6 : (1 : ℝ) ≤ Q ^ (6000 : ℝ) := Real.one_le_rpow hQ1.le (by norm_num)
  have hHn1 : 1 ≤ Hn := Nat.one_le_iff_ne_zero.mpr (by rw [hHn]; positivity)
  have hHnle : (Hn : ℝ) ≤ 2 * Q ^ (6000 : ℝ) := by
    have h1 : (Hn : ℝ) ≤ Q ^ (6000 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have hγHn : 1 / (γ * Hn) ≤ γ := by
    have hHnQ : Q ^ (6000 : ℝ) ≤ (Hn : ℝ) := Nat.le_ceil _
    have hprod : γ * Q ^ (6000 : ℝ) = Q ^ (3000 : ℝ) := by
      rw [hγ, ← Real.rpow_add hQ0]; norm_num
    have hγinv : γ = (Q ^ (3000 : ℝ))⁻¹ := by
      rw [hγ, Real.rpow_neg hQ0.le]
    rw [one_div]
    calc (γ * Hn)⁻¹ ≤ (γ * Q ^ (6000 : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hHnQ hγ0.le)
      _ = γ := by rw [hprod, hγinv]
  -- the arrays are nonzero and of size at most `N^4`
  have harr0 : ∀ τ ∈ T, arr τ ≠ 0 := by
    intro τ hτ
    have hτ' := hτ
    rw [hT, costsDirIdx, Finset.mem_filter] at hτ'
    refine csmp2_arr_ne_zero sh.s_pos hsl
      (mul_ne_zero (by exact_mod_cast (by have := sh.s_pos; omega : sh.s ≠ 0)) pp.lead_ne)
      hlam ?_
    intro h0
    apply hτ'.2
    funext i
    exact congrFun (congrFun h0 i) 0
  have hbd : ∀ τ ∈ T, ∀ h : ℤ, |h| ≤ Hn → ∀ R, |((h * arr τ R : ℤ) : ℝ)| ≤
      N ^ ((4 : ℕ) : ℝ) := by
    intro τ hτ h hh R
    have hent := costs_dirIdx_size hb hQ1 H sh.g₀ τ hτ R.1.grp
    have hh' : |(h : ℝ)| ≤ 2 * Q ^ (6000 : ℝ) := by
      have : |(h : ℝ)| ≤ (Hn : ℝ) := by rw [← Int.cast_abs]; exact_mod_cast hh
      linarith
    have hF' := hsize R.1.grp
    have heq : ((h * arr τ R : ℤ) : ℝ) = (h : ℝ) * (((sh.s : ℤ) * pp.cf sh.s * lam R.1.grp : ℤ) : ℝ) *
        ((costsForm a Q sh.g₀ τ R.1.grp : ℤ) : ℝ) := by
      simp only [harr, csmp2Arr, hF]; push_cast; ring
    rw [heq, abs_mul, abs_mul]
    have hF'' : |(((sh.s : ℤ) * pp.cf sh.s * lam R.1.grp : ℤ) : ℝ)| ≤ N ^ (1 / 100 : ℝ) := by
      push_cast; exact hF'
    have hQQ : Q ^ (6000 : ℝ) * Q ^ ((H : ℝ) + 600) ≤ N ^ (2 : ℝ) := by
      rw [← Real.rpow_add hQ0, hQe]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    calc |(h : ℝ)| * |(((sh.s : ℤ) * pp.cf sh.s * lam R.1.grp : ℤ) : ℝ)| *
          |((costsForm a Q sh.g₀ τ R.1.grp : ℤ) : ℝ)|
        ≤ 2 * Q ^ (6000 : ℝ) * N ^ (1 / 100 : ℝ) * (3 * ((A : ℝ) + 1) * Q ^ ((H : ℝ) + 600)) :=
          mul_le_mul (mul_le_mul hh' hF'' (abs_nonneg _) (by positivity)) hent
            (abs_nonneg _) (by positivity)
      _ = 6 * ((A : ℝ) + 1) * N ^ (1 / 100 : ℝ) * (Q ^ (6000 : ℝ) * Q ^ ((H : ℝ) + 600)) := by
          ring
      _ ≤ 6 * ((A : ℝ) + 1) * N ^ (1 / 100 : ℝ) * N ^ (2 : ℝ) := by gcongr
      _ = 6 * ((A : ℝ) + 1) * N ^ (201 / 100 : ℝ) := by
          rw [mul_assoc _ (N ^ (1 / 100 : ℝ)), ← Real.rpow_add hN0]; norm_num
      _ ≤ N ^ (4 : ℝ) := e4
      _ = N ^ ((4 : ℕ) : ℝ) := by norm_num
  -- the arrays scaled by `D₀`
  set arr' : (ℕ × Fin sh.ng × (Fin 2 → ℤ) × ℤ) → CSampResv sh.ng 1 sh.s lset → ℤ :=
    fun τ R => (D₀ : ℤ) * arr τ R with harr'
  have harr0' : ∀ τ ∈ T, arr' τ ≠ 0 := by
    intro τ hτ h0
    apply harr0 τ hτ
    funext R
    have := congrFun h0 R
    simp only [harr', Pi.zero_apply, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h (by exact_mod_cast (show D₀ ≠ 0 by omega))
    · exact h
  have hbd' : ∀ τ ∈ T, ∀ h : ℤ, |h| ≤ Hn → ∀ R, |((h * arr' τ R : ℤ) : ℝ)| ≤
      N ^ ((4 + 2 * r : ℕ) : ℝ) := by
    intro τ hτ h hh R
    have h1 := hbd τ hτ h hh R
    have e : ((h * arr' τ R : ℤ) : ℝ) = (D₀ : ℝ) * ((h * arr τ R : ℤ) : ℝ) := by
      simp only [harr']; push_cast; ring
    rw [e, abs_mul, Nat.abs_cast]
    calc (D₀ : ℝ) * |((h * arr τ R : ℤ) : ℝ)| ≤ N ^ (2 * r) * N ^ ((4 : ℕ) : ℝ) :=
          mul_le_mul hD0N h1 (abs_nonneg _) (by positivity)
      _ = N ^ ((4 + 2 * r : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Real.rpow_natCast, ← pow_add]; congr 1; omega
  have hD' : (D₀ : ℝ) ≤ N ^ ((2 * r + sh.s + 3 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact hD0N.trans (pow_le_pow_right₀ hN1 (by omega))
  have hwm := hmass N hNN₁ sh.ng hng lset (costsAlpha a) mmW Jg hind D₀ hD₀ hD' U hU T arr'
    harr0' Hn hHn1 hbd' γ hγ0 hγ4
  -- the arithmetic
  have hTc : (T.card : ℝ) ≤ 54 * CH * Q ^ (1800 : ℝ) := by
    refine (costs_dirIdx_card hQ1.le H sh.g₀).trans ?_
    have hng' : (sh.ng : ℝ) ≤ 2 := by exact_mod_cast hng
    have hQp : 0 ≤ Q ^ (1800 : ℝ) := by positivity
    have hH1 : (H : ℝ) + 1 ≤ CH := by rw [hCH]; linarith
    calc 27 * (sh.ng : ℝ) * ((H : ℝ) + 1) * Q ^ (1800 : ℝ) ≤ 27 * 2 * CH * Q ^ (1800 : ℝ) := by
          gcongr
      _ = 54 * CH * Q ^ (1800 : ℝ) := by ring
  have hY' : Y⁻¹ * (Jg.card : ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ hY, mul_one]; exact hJY
  have hbracket : 4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + 1 / (γ * Hn)) ≤
      12 * γ + 8 * N ^ (-(20 * (K : ℝ))) :=
    calc 4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + 1 / (γ * Hn))
        ≤ 4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + γ) :=
          mul_le_mul_of_nonneg_left (by linarith [hγHn]) (by norm_num)
      _ = 12 * γ + 8 * N ^ (-(20 * (K : ℝ))) := by ring
  have hQinv : Q ^ (-1 : ℝ) * Q = 1 := by rw [Real.rpow_neg_one]; field_simp
  have hQ1' : 0 < Q ^ (-1 : ℝ) := by positivity
  have hP1 : 54 * CH * Q ^ (1800 : ℝ) * (12 * γ) ≤ Q ^ (-1 : ℝ) / 2 := by
    have hexp : Q ^ (1800 : ℝ) * γ * Q ^ (1199 : ℝ) = Q ^ (-1 : ℝ) := by
      rw [hγ, ← Real.rpow_add hQ0, ← Real.rpow_add hQ0]; norm_num
    have hc : 1296 * CH ≤ Q ^ (1199 : ℝ) := by rw [hQe, mul_comm ε]; exact e1
    have hp : 0 ≤ Q ^ (1800 : ℝ) * γ := by positivity
    have h1 := mul_le_mul_of_nonneg_left hc hp
    rw [hexp] at h1
    linarith
  have hP2 : 54 * CH * Q ^ (1800 : ℝ) * (8 * N ^ (-(20 * (K : ℝ)))) ≤ Q ^ (-1 : ℝ) / 2 := by
    have hQ2 : Q ^ (1800 : ℝ) * Q ≤ N := by
      have : Q ^ (1800 : ℝ) * Q = Q ^ (1801 : ℝ) := by
        rw [show (1801 : ℝ) = 1800 + 1 by norm_num, Real.rpow_add hQ0, Real.rpow_one]
      rw [this, hQe]
      calc N ^ (ε * 1801) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N := Real.rpow_one N
    have hNK : N * N ^ (-(20 * (K : ℝ))) = N ^ (1 - 20 * (K : ℝ)) := by
      rw [show (1 - 20 * (K : ℝ)) = 1 + -(20 * (K : ℝ)) by ring, Real.rpow_add hN0,
        Real.rpow_one]
    have hB : 864 * CH * N ^ (1 - 20 * (K : ℝ)) ≤ 1 := by
      have := e2; rw [Real.rpow_zero] at this; exact this
    have hNK0 : 0 ≤ N ^ (-(20 * (K : ℝ))) := by positivity
    have h1 : 54 * CH * Q ^ (1800 : ℝ) * (8 * N ^ (-(20 * (K : ℝ)))) * Q * 2 ≤
        864 * CH * N ^ (1 - 20 * (K : ℝ)) := by
      rw [← hNK]
      calc 54 * CH * Q ^ (1800 : ℝ) * (8 * N ^ (-(20 * (K : ℝ)))) * Q * 2
          = (864 * CH) * ((Q ^ (1800 : ℝ) * Q) * N ^ (-(20 * (K : ℝ)))) := by ring
        _ ≤ (864 * CH) * (N * N ^ (-(20 * (K : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ2 hNK0) (by positivity)
        _ = 864 * CH * (N * N ^ (-(20 * (K : ℝ)))) := by ring
    have h2 : 54 * CH * Q ^ (1800 : ℝ) * (8 * N ^ (-(20 * (K : ℝ)))) * Q ≤ 1 / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact h1.trans hB
    have h3 : 54 * CH * Q ^ (1800 : ℝ) * (8 * N ^ (-(20 * (K : ℝ)))) =
        54 * CH * Q ^ (1800 : ℝ) * (8 * N ^ (-(20 * (K : ℝ)))) * Q * Q ^ (-1 : ℝ) := by
      rw [mul_assoc _ Q, mul_comm Q, hQinv, mul_one]
    rw [h3]
    calc 54 * CH * Q ^ (1800 : ℝ) * (8 * N ^ (-(20 * (K : ℝ)))) * Q * Q ^ (-1 : ℝ)
        ≤ 1 / 2 * Q ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right h2 hQ1'.le
      _ = Q ^ (-1 : ℝ) / 2 := by ring
  have hTcard0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hbr0 : 0 ≤ 4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + 1 / (γ * Hn)) := by positivity
  have hC8 : 0 ≤ 54 * CH * Q ^ (1800 : ℝ) := by positivity
  have hQi : 0 ≤ Q ^ (-1 : ℝ) := by positivity
  have hYi : 0 ≤ Y⁻¹ := inv_nonneg.mpr hY.le
  -- the bad set
  let G : ℤ × ℕ → ℝ := fun p => if ∃ t ∈ T, circleNorm (((p.2 : ℤ) : ℝ) *
    csmp2ResVal (costsAlpha a) mmW (arr' t) (p.1 : ℝ)) < γ then 1 else 0
  have hQA : 8 * ((A : ℝ) + 1) * Q ^ (60 : ℝ) < Q ^ (100 : ℝ) := by
    have h1 : 16 * ((A : ℝ) + 1) * Q ^ (60 : ℝ) ≤ Q ^ (100 : ℝ) := by
      rw [hQe, hQe]; rw [mul_comm ε 60, mul_comm ε 100]; exact e3
    have h2 : 0 < 8 * ((A : ℝ) + 1) * Q ^ (60 : ℝ) := by positivity
    linarith
  refine ⟨Finset.univ.filter (fun ι => ¬ ∀ τ ∈ T,
      γ ≤ distZ (∑ i, ((costsForm a Q sh.g₀ τ i : ℤ) : ℝ) * ((mixedsData a pp Jg U Y hY.le w hw D₀ hD₀).datum ι).vel i)),
    ?_, fun ι _ hι => costs_dir_of_forms hb hQ1 hQA H _ sh.g₀ (by
      rw [Finset.mem_filter] at hι
      push Not at hι
      exact hι (Finset.mem_univ _))⟩
  have hGι : ∀ ι, (if ¬ ∀ τ ∈ T, γ ≤ distZ (∑ i, ((costsForm a Q sh.g₀ τ i : ℤ) : ℝ) *
      ((mixedsData a pp Jg U Y hY.le w hw D₀ hD₀).datum ι).vel i) then (1 : ℝ) else 0) = G (csmp2Atom Jg U ι).1 := by
    intro ι
    have hval : ∀ τ, ∑ i, ((costsForm a Q sh.g₀ τ i : ℤ) : ℝ) * ((mixedsData a pp Jg U Y hY.le w hw D₀ hD₀).datum ι).vel i =
        (((csmp2Atom Jg U ι).1.2 : ℤ) : ℝ) *
          csmp2ResVal (costsAlpha a) mmW (arr' τ) ((csmp2Atom Jg U ι).1.1 : ℝ) := fun τ => by
      refine (costs_formVal_datum pp hsl mmW lam hmm (csmp2Atom Jg U ι).1.1
        (D₀ * (csmp2Atom Jg U ι).1.2) (Nat.mul_pos hD₀ (csmp2Atoms_u (csmp2Atom Jg U ι)))
        (fun i => costsForm a Q sh.g₀ τ i)).trans ?_
      simp only [harr', csmp2ResVal]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ => ?_
      ring
    simp only [G, hval, distZ, ← circleNorm_eq_abs_sub_round, not_forall, not_le, exists_prop]
  have hsum : ∑ ι ∈ Finset.univ.filter (fun ι => ¬ ∀ τ ∈ T,
      γ ≤ distZ (∑ i, ((costsForm a Q sh.g₀ τ i : ℤ) : ℝ) * ((mixedsData a pp Jg U Y hY.le w hw D₀ hD₀).datum ι).vel i)), (mixedsData a pp Jg U Y hY.le w hw D₀ hD₀).mass ι =
      Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (fun u => mixedsW sh.ng sh.s lset 1 N D₀
        (costsAlpha a) mmW (y : ℝ) u *
        (if ∃ t ∈ T, circleNorm (u * csmp2ResVal (costsAlpha a) mmW (arr' t) (y : ℝ)) < γ
          then 1 else 0)) := by
    rw [Finset.sum_filter]
    have h1 : ∀ ι, (if ¬ ∀ τ ∈ T, γ ≤ distZ (∑ i, ((costsForm a Q sh.g₀ τ i : ℤ) : ℝ) *
        ((mixedsData a pp Jg U Y hY.le w hw D₀ hD₀).datum ι).vel i) then (mixedsData a pp Jg U Y hY.le w hw D₀ hD₀).mass ι else 0) = (mixedsData a pp Jg U Y hY.le w hw D₀ hD₀).mass ι * G (csmp2Atom Jg U ι).1 := by
      intro ι; rw [← hGι]; split_ifs <;> simp
    simp only [h1]
    rw [mixeds_data_sum_real a pp Jg U Y hY.le w hw D₀ hD₀ G]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold cupRealMean
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun n _ => ?_)
    simp only [hwdef, G, Int.toNat_natCast]
  rw [hsum]
  calc Y⁻¹ * ∑ y ∈ Jg, cupRealMean U (fun u => mixedsW sh.ng sh.s lset 1 N D₀
        (costsAlpha a) mmW (y : ℝ) u *
        (if ∃ t ∈ T, circleNorm (u * csmp2ResVal (costsAlpha a) mmW (arr' t) (y : ℝ)) < γ
          then 1 else 0))
      ≤ Y⁻¹ * (Jg.card * (T.card * (4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) +
          1 / (γ * Hn))))) := mul_le_mul_of_nonneg_left hwm hYi
    _ = (Y⁻¹ * Jg.card) * (T.card * (4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) +
          1 / (γ * Hn)))) := by ring
    _ ≤ 1 * (T.card * (4 * (2 * γ + 2 * N ^ (-(20 * (K : ℝ))) + 1 / (γ * Hn)))) :=
        mul_le_mul_of_nonneg_right hY' (mul_nonneg hTcard0 hbr0)
    _ ≤ (54 * CH * Q ^ (1800 : ℝ)) * (12 * γ + 8 * N ^ (-(20 * (K : ℝ)))) := by
        rw [one_mul]
        exact mul_le_mul hTc hbracket hbr0 hC8
    _ ≤ Q ^ (-1 : ℝ) / 2 + Q ^ (-1 : ℝ) / 2 := by rw [mul_add]; exact add_le_add hP1 hP2
    _ = 1 * Q ^ (-1 : ℝ) := by ring
    _ ≤ sh.slopeBound * Q ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_right hsB hQi


end GelfondSarnak.LocalLaws
