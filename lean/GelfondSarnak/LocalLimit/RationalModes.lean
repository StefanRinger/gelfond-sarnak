import GelfondSarnak.LocalLimit.IntegerPolynomial
import GelfondSarnak.LocalLimit.PositiveClassMeasures
import GelfondSarnak.GRH.PolynomialRationalWeyl
import GelfondSarnak.GRH.PolynomialHigherMinorArcs
import GelfondSarnak.Arithmetic.PrimeBounds
import GelfondSarnak.Arithmetic.PartialSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Rational polynomial modes in the middle range

Proves Paper Lemma `b:local-limit-rational-modes` (`appendices/integer-laws.tex`): for an
integer-valued real polynomial `P` of degree `g ≥ 2` with positive leading coefficient, `G = q - 1`,
`M = g! * lcm(d, G)`, `L = g * log N / log q`, `w = ⌈(log L)^3⌉`, and uniformly over `(a, D) = 1`
with `2^(w/2) ≤ D ≤ q^(L - w + 1)` and all residues `r : ZMod M`, both the unweighted
(`primeStarts = false`) and prime-start (`primeStarts = true`) normalized exponential sums satisfy

`‖∑_{n ≤ N, n ≡ r (mod M), P(n) ≥ 0} h(n) e(a P(n) / D)‖ / B_h(N) ≤ exp (-c w)`

for all sufficiently large `N`, with a fixed `c > 0` depending only on `g`.
Neither case uses GRH.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLimit

open scoped BigOperators
open Filter Polynomial Targets Arithmetic

noncomputable section

/-- Log-scale length `L = g * log_q N` from the paper `b:thm-llt-statement`. -/
def lltLength (q g N : ℕ) : ℝ :=
  (g : ℝ) * Real.log (N : ℝ) / Real.log (q : ℝ)

/-- Cutoff `w = ⌈(log L)^3⌉` from the paper `b:thm-llt-statement`. -/
def lltWidth (q g N : ℕ) : ℕ :=
  Nat.ceil ((Real.log (lltLength q g N)) ^ 3)

theorem lltLength_pos {q g N : ℕ} (hq : 2 ≤ q) (hg : 1 ≤ g) (hN : 2 ≤ N) :
    0 < lltLength q g N := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  unfold lltLength
  positivity

theorem q_rpow_lltLength {q g N : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N) :
    (q : ℝ) ^ lltLength q g N = (N : ℝ) ^ g := by
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogq : Real.log (q : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < q by omega))).ne'
  rw [Real.rpow_def_of_pos hqPos, lltLength]
  rw [show Real.log (q : ℝ) * ((g : ℝ) * Real.log (N : ℝ) / Real.log (q : ℝ)) =
      (g : ℝ) * Real.log (N : ℝ) by field_simp [hlogq]]
  rw [show (g : ℝ) * Real.log (N : ℝ) = Real.log (N : ℝ) * (g : ℝ) by ring,
    ← Real.rpow_def_of_pos hNPos, Real.rpow_natCast]

theorem tendsto_lltLength_atTop {q g : ℕ} (hq : 2 ≤ q) (hg : 1 ≤ g) :
    Tendsto (lltLength q g) atTop atTop := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hc : 0 < (g : ℝ) / Real.log (q : ℝ) := div_pos hgR hlogq
  have h : Tendsto (fun N : ℕ => ((g : ℝ) / Real.log (q : ℝ)) * Real.log (N : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  exact h.congr fun N => by unfold lltLength; ring

theorem tendsto_lltWidth_atTop {q g : ℕ} (hq : 2 ≤ q) (hg : 1 ≤ g) :
    Tendsto (fun N : ℕ => (lltWidth q g N : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun N : ℕ => Real.log (lltLength q g N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_lltLength_atTop hq hg)
  have hpow : Tendsto (fun N : ℕ => (Real.log (lltLength q g N)) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by omega : 3 ≠ 0)).comp hlog
  exact tendsto_atTop_mono (fun N => Nat.le_ceil _) hpow

/-- Any fixed constant times any fixed power of `log(2N)` is eventually beaten
by `exp (α * w)` for every fixed `α > 0`. -/
theorem eventually_const_log_pow_le_exp_width {q g : ℕ} (hq : 2 ≤ q) (hg : 1 ≤ g)
    (C : ℝ) (K : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop, C * Real.log (2 * (N : ℝ)) ^ K ≤ Real.exp (α * (lltWidth q g N : ℝ)) := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hlogL : Tendsto (fun N : ℕ => Real.log (lltLength q g N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_lltLength_atTop hq hg)
  let A : ℝ := 2 * Real.log (q : ℝ) / (g : ℝ)
  have hA : 0 < A := div_pos (by positivity) hgR
  have hconst_bound : ∀ᶠ N : ℕ in atTop,
      max 1 C ≤ Real.exp ((α / 2) * (lltWidth q g N : ℝ)) := by
    have ht := (Real.tendsto_exp_atTop.comp
      ((tendsto_lltWidth_atTop hq hg).const_mul_atTop (by positivity : 0 < α / 2)))
    exact ht.eventually (eventually_ge_atTop (max 1 C))
  have hu_large : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ 1 ≤ Real.log (lltLength q g N) ∧
      (K : ℝ) * (Real.log A + 1) ≤ (α / 4) * (Real.log (lltLength q g N)) ^ 3 ∧
      (K : ℝ) ≤ (α / 4) * (Real.log (lltLength q g N)) ^ 2 := by
    refine (eventually_ge_atTop 2).and ((hlogL.eventually (eventually_ge_atTop 1)).and ?_)
    have h1 := ((tendsto_pow_atTop (by omega : 3 ≠ 0)).comp hlogL).const_mul_atTop
      (by positivity : 0 < α / 4) |>.eventually (eventually_ge_atTop ((K : ℝ) * (Real.log A + 1)))
    have h2 := ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp hlogL).const_mul_atTop
      (by positivity : 0 < α / 4) |>.eventually (eventually_ge_atTop (K : ℝ))
    exact h1.and h2
  filter_upwards [hconst_bound, hu_large] with N hC ⟨hN2, hu1, hK1, hK2⟩
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlog2N : Real.log (2 * (N : ℝ)) ≤ A * lltLength q g N := by
    have h1 : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hNR
      linarith
    have h2 : A * lltLength q g N = 2 * Real.log (N : ℝ) := by
      dsimp [A]; unfold lltLength; field_simp [hlogq.ne', hgR.ne']
    linarith
  have hlogPos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  have hLpos : 0 < lltLength q g N := lltLength_pos hq hg hN2
  set u := Real.log (lltLength q g N)
  have hlog_log : Real.log (Real.log (2 * (N : ℝ))) ≤ Real.log A + u := by
    have h1 := Real.log_le_log hlogPos hlog2N
    rwa [Real.log_mul hA.ne' hLpos.ne'] at h1
  have hKlog : (K : ℝ) * Real.log (Real.log (2 * (N : ℝ))) ≤ (α / 2) * (lltWidth q g N : ℝ) := by
    have hu_le : u ≤ u ^ 3 := by nlinarith
    have hu_sq : u * u ^ 2 = u ^ 3 := by ring
    have hw_ge : u ^ 3 ≤ (lltWidth q g N : ℝ) := Nat.le_ceil _
    calc (K : ℝ) * Real.log (Real.log (2 * (N : ℝ)))
        ≤ (K : ℝ) * (Real.log A + u) := mul_le_mul_of_nonneg_left hlog_log (Nat.cast_nonneg K)
      _ ≤ (K : ℝ) * (Real.log A + 1) + (K : ℝ) * u := by
          have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
          nlinarith
      _ ≤ (α / 4) * u ^ 3 + ((α / 4) * u ^ 2) * u := by
          apply add_le_add hK1 (mul_le_mul_of_nonneg_right hK2 (by linarith))
      _ = (α / 2) * u ^ 3 := by ring
      _ ≤ (α / 2) * (lltWidth q g N : ℝ) := mul_le_mul_of_nonneg_left hw_ge (by positivity)
  have hpow_le : Real.log (2 * (N : ℝ)) ^ K ≤ Real.exp ((α / 2) * (lltWidth q g N : ℝ)) := by
    have heq : Real.log (2 * (N : ℝ)) ^ K =
        Real.exp ((K : ℝ) * Real.log (Real.log (2 * (N : ℝ)))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlogPos, mul_comm]
    rw [heq]
    exact Real.exp_le_exp.mpr hKlog
  calc C * Real.log (2 * (N : ℝ)) ^ K
      ≤ max 1 C * Real.log (2 * (N : ℝ)) ^ K :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ Real.exp ((α / 2) * (lltWidth q g N : ℝ)) *
        Real.exp ((α / 2) * (lltWidth q g N : ℝ)) :=
        mul_le_mul hC hpow_le (by positivity) (Real.exp_pos _).le
    _ = Real.exp (α * (lltWidth q g N : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Any fixed multiple of `w` is eventually bounded by `ε * log N`. -/
theorem eventually_width_le_eps_log {q g : ℕ} (hq : 2 ≤ q) (hg : 1 ≤ g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (lltWidth q g N : ℝ) ≤ ε * Real.log (N : ℝ) := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  let c : ℝ := ε * Real.log (q : ℝ) / (g : ℝ)
  have hc : 0 < c := by positivity
  have hlog_small : Tendsto (fun x : ℝ => Real.log x ^ 3 / x) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 3 : ℝ)) atTop (nhds 0) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3) |>.tendsto_div_nhds_zero
    have h3 := h1.pow 3
    simp only [zero_pow (by omega : 3 ≠ 0)] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx.le]
    norm_num
  have hL : Tendsto (lltLength q g) atTop atTop := tendsto_lltLength_atTop hq hg
  have hratio := (hlog_small.comp hL).eventually (gt_mem_nhds (by positivity : 0 < c / 2))
  have hbig := (tendsto_lltLength_atTop hq hg).eventually (eventually_ge_atTop (max 2 (2 / c)))
  filter_upwards [hratio, hbig] with N hr hLge
  have hLpos : 0 < lltLength q g N := by linarith [(le_max_left 2 (2 / c)).trans hLge]
  have h1 : Real.log (lltLength q g N) ^ 3 ≤ (c / 2) * lltLength q g N := by
    exact (div_le_iff₀ hLpos).mp hr.le
  have h2 : 1 ≤ (c / 2) * lltLength q g N := by
    have : 2 / c ≤ lltLength q g N := (le_max_right 2 (2 / c)).trans hLge
    have := (div_le_iff₀ hc).mp this
    linarith
  have hw_le : (lltWidth q g N : ℝ) ≤ Real.log (lltLength q g N) ^ 3 + 1 :=
    (Nat.ceil_lt_add_one (by
      exact pow_nonneg (Real.log_nonneg (by linarith [(le_max_left 2 (2 / c)).trans hLge])) 3)).le
  have hce : c * lltLength q g N = ε * Real.log (N : ℝ) := by
    dsimp [c]; unfold lltLength; field_simp [hlogq.ne', hgR.ne']
  linarith

/-- Denominator bounds for the reduced rational leading coefficient
`a * A_P * scaleFac / (g! * D)` when `Nat.Coprime a.natAbs D`. -/
theorem reduced_den_bounds {a : ℤ} {D A gfac scaleFac : ℕ}
    (hD : 1 ≤ D) (hA : 1 ≤ A) (hgfac : 1 ≤ gfac) (hscale : 1 ≤ scaleFac)
    (hcop : Nat.Coprime a.natAbs D) :
    let r : ℚ := ((a * ((A * scaleFac : ℕ) : ℤ) : ℤ) : ℚ) / (((gfac * D : ℕ) : ℤ) : ℚ)
    D ≤ r.den * (A * scaleFac) ∧ r.den ≤ gfac * D := by
  intro r
  have hgD_pos : 0 < gfac * D := Nat.mul_pos (by omega) (by omega)
  have hnum_eq : r.num * ((gfac * D : ℕ) : ℤ) = (a * ((A * scaleFac : ℕ) : ℤ)) * (r.den : ℤ) := by
    have hq : (r.num : ℚ) / (r.den : ℚ) =
        ((a * ((A * scaleFac : ℕ) : ℤ) : ℤ) : ℚ) / (((gfac * D : ℕ) : ℤ) : ℚ) :=
      Rat.num_div_den r
    have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    have hgD_ne : (((gfac * D : ℕ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hgD_pos.ne'
    rw [div_eq_div_iff hden_ne hgD_ne] at hq
    exact_mod_cast hq
  have hnat_eq : r.num.natAbs * (gfac * D) = a.natAbs * (A * scaleFac) * r.den := by
    have := congrArg Int.natAbs hnum_eq
    simpa [Int.natAbs_mul, mul_assoc] using this
  have hden_dvd : r.den ∣ gfac * D := by
    have h1 : r.den ∣ r.num.natAbs * (gfac * D) := ⟨a.natAbs * (A * scaleFac), by linarith⟩
    exact r.reduced.symm.dvd_of_dvd_mul_left h1
  have hD_dvd : D ∣ r.den * (A * scaleFac) := by
    have h1 : D ∣ a.natAbs * (A * scaleFac) * r.den := by
      rw [← hnat_eq]
      exact ⟨r.num.natAbs * gfac, by ring⟩
    have h2 : D ∣ a.natAbs * (r.den * (A * scaleFac)) := by
      convert h1 using 1; ring
    exact hcop.symm.dvd_of_dvd_mul_left h2
  refine ⟨Nat.le_of_dvd (Nat.mul_pos r.den_pos (Nat.mul_pos (by omega) (by omega))) hD_dvd,
    Nat.le_of_dvd hgD_pos hden_dvd⟩

private theorem rational_mode_grid_bound {q g M N w D A_P scaleFac len Bwin approxDen : ℕ}
    {L Cgrid : ℝ}
    (hq : 2 ≤ q) (hg : 2 ≤ g) (hM : 1 ≤ M) (hD : 1 ≤ D)
    (hAP_ge1 : 1 ≤ A_P) (hscale_ge1 : 1 ≤ scaleFac)
    (hNpos : (0 : ℝ) < N) (hlen_pos : 0 < len) (hBwin_ge4 : 4 ≤ Bwin)
    (happrox_pos : 1 ≤ approxDen)
    (hden1 : D ≤ approxDen * (A_P * scaleFac))
    (hden2 : approxDen ≤ g.factorial * D)
    (hDlow : (2 : ℝ) ^ ((w : ℝ) / 2) ≤ (D : ℝ))
    (hDhigh : (D : ℝ) ≤ (q : ℝ) ^ (L - (w : ℝ) + 1))
    (hLq : (q : ℝ) ^ L = (N : ℝ) ^ g)
    (hlen_bounds : (N : ℝ) / (2 * (M : ℝ)) ≤ (len : ℝ) ∧ (len : ℝ) ≤ 2 * (N : ℝ) / (M : ℝ))
    (hBwin_le : (Bwin : ℝ) ≤ (len : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))))
    (hBwin_ge_half : (len : ℝ) / 2 * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) ≤ (Bwin : ℝ))
    (hB221 : (2 * (g.factorial : ℝ) * (M : ℝ) : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (-(w : ℝ)))
    (hB2221 : (4 * (M : ℝ) : ℝ) ^ (g - 1) * (2 : ℝ) ^ ((w : ℝ) / 8) ≤ (N : ℝ) ^ (g - 1) * (2 : ℝ) ^ (-(w : ℝ)))
    (hlog1 : Real.log (2 * (N : ℝ)) ≥ 1)
    (hlogc : (g.factorial : ℝ) * (q : ℝ) ≤ (N : ℝ) ^ g)
    (hCgrid : Cgrid = 24 * ((g : ℝ) ^ ((g - 1) ^ 2 + 1)) * 2 *
      ((g.factorial : ℝ) * (A_P : ℝ) * (scaleFac : ℝ) +
       (g.factorial : ℝ) * (q : ℝ) * ((4 * M : ℕ) : ℝ) ^ g + 2))
    (hgrid : Cgrid * Real.log (2 * (N : ℝ)) ^ (g ^ 2) ≤
      Real.exp ((Real.log 2 / 4) * (w : ℝ))) :
    GRH.rationalProductGridBudget approxDen g.factorial
      (Bwin ^ (g - 1)) (g - 1) len ≤ (2 : ℝ) ^ (-(w : ℝ) / 4) := by
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hAP_posR : (0 : ℝ) < A_P := by exact_mod_cast hAP_ge1
  have hw_nn : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have h2neg (x : ℝ) : (2 : ℝ) ^ (-x) = ((2 : ℝ) ^ x)⁻¹ := Real.rpow_neg (by norm_num) x
  have hden_bds : D ≤ approxDen * (A_P * scaleFac) ∧ approxDen ≤ g.factorial * D := ⟨hden1, hden2⟩
  have q_rpow_eq : (q : ℝ) ^ L = (N : ℝ) ^ g := hLq
  unfold GRH.rationalProductGridBudget
  have hD_le_pow : (D : ℝ) ≤ (q : ℝ) * (N : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ)) := by
    refine hDhigh.trans ?_
    rw [show L - (w : ℝ) + 1 = 1 + L + (-(w : ℝ)) by ring,
      Real.rpow_add (by exact_mod_cast (show 0 < q by omega)),
      Real.rpow_add (by exact_mod_cast (show 0 < q by omega)),
      Real.rpow_one, q_rpow_eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.rpow_neg (by exact_mod_cast (show 0 ≤ q by omega)),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hq) hw_nn)
  have hden_le : (approxDen : ℝ) ≤ (g.factorial : ℝ) * (q : ℝ) * (N : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ)) := by
    have h1 : (approxDen : ℝ) ≤ (g.factorial : ℝ) * (D : ℝ) := by exact_mod_cast hden_bds.2
    calc (approxDen : ℝ) ≤ (g.factorial : ℝ) * (D : ℝ) := h1
      _ ≤ (g.factorial : ℝ) * ((q : ℝ) * (N : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ))) :=
          mul_le_mul_of_nonneg_left hD_le_pow (by positivity)
      _ = _ := by ring
  have hden_ge : (D : ℝ) / ((A_P : ℝ) * (scaleFac : ℝ)) ≤ (approxDen : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hden_bds.1
  have ht1 : (g.factorial : ℝ) / (approxDen : ℝ) ≤
      (g.factorial : ℝ) * (A_P : ℝ) * (scaleFac : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / 2) := by
    calc (g.factorial : ℝ) / (approxDen : ℝ)
        ≤ (g.factorial : ℝ) / ((D : ℝ) / ((A_P : ℝ) * (scaleFac : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (g.factorial : ℝ) * (A_P : ℝ) * (scaleFac : ℝ) / (D : ℝ) := by
          field_simp [(by exact_mod_cast (show D ≠ 0 by omega) : (D : ℝ) ≠ 0), hAP_posR.ne',
            (by exact_mod_cast (show scaleFac ≠ 0 by omega) : (scaleFac : ℝ) ≠ 0)]
      _ ≤ (g.factorial : ℝ) * (A_P : ℝ) * (scaleFac : ℝ) / (2 : ℝ) ^ ((w : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hDlow
      _ = _ := by rw [div_eq_mul_inv, ← h2neg]; congr 2; ring
  have ht2 : (g.factorial : ℝ) / (len : ℝ) ≤ (2 : ℝ) ^ (-(w : ℝ) / 2) := by
    have h1 : (g.factorial : ℝ) / (len : ℝ) ≤ (2 * (g.factorial : ℝ) * (M : ℝ)) / (N : ℝ) := by
      calc _ ≤ (g.factorial : ℝ) / ((N : ℝ) / (2 * (M : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlen_bounds.1
        _ = _ := by field_simp [hNpos.ne', hM_posR.ne']
    have h2 : (2 * (g.factorial : ℝ) * (M : ℝ)) / (N : ℝ) ≤ (2 : ℝ) ^ (-(w : ℝ)) :=
      (div_le_iff₀ hNpos).mpr (by linarith [hB221])
    exact (h1.trans h2).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hBpow_ge : ((N : ℝ) / (4 * (M : ℝ))) ^ (g - 1) * (2 : ℝ) ^ (-(w : ℝ) / 8) ≤
      ((Bwin ^ (g - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    have h1 : (N : ℝ) / (4 * (M : ℝ)) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) ≤ (Bwin : ℝ) := by
      refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hBwin_ge_half
      rw [show (N : ℝ) / (4 * (M : ℝ)) = ((N : ℝ) / (2 * (M : ℝ))) / 2 by ring]
      linarith [hlen_bounds.1]
    calc ((N : ℝ) / (4 * (M : ℝ))) ^ (g - 1) * (2 : ℝ) ^ (-(w : ℝ) / 8)
        ≤ ((N : ℝ) / (4 * (M : ℝ))) ^ (g - 1) *
            ((2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ)))) ^ (g - 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hg_sub : ((g - 1 : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast (Nat.sub_le g 1)
          have : (-(w : ℝ) / (8 * (g : ℝ))) * ((g - 1 : ℕ) : ℝ) =
              -((w : ℝ) / 8) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) := by ring
          rw [this]
          have hfrac : ((g - 1 : ℕ) : ℝ) / (g : ℝ) ≤ 1 := (div_le_one hgR).mpr hg_sub
          nlinarith
      _ = ((N : ℝ) / (4 * (M : ℝ)) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ)))) ^ (g - 1) :=
          (mul_pow _ _ _).symm
      _ ≤ (Bwin : ℝ) ^ (g - 1) := pow_le_pow_left₀ (by positivity) h1 _
  have ht3 : (((Bwin ^ (g - 1) : ℕ) : ℝ))⁻¹ ≤ (2 : ℝ) ^ (-(w : ℝ) / 2) := by
    have h1 : (N : ℝ) ^ (g - 1) / (4 * (M : ℝ)) ^ (g - 1) * (2 : ℝ) ^ (-(w : ℝ) / 8) ≤
        ((Bwin ^ (g - 1) : ℕ) : ℝ) := by
      simpa [div_pow] using hBpow_ge
    have h2 : (2 : ℝ) ^ (w : ℝ) ≤ ((Bwin ^ (g - 1) : ℕ) : ℝ) := by
      refine le_trans ?_ h1
      have h3 := hB2221
      rw [h2neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h3
      have h4 : (2 : ℝ) ^ (w : ℝ) * (2 : ℝ) ^ ((w : ℝ) / 8) ≤
          (N : ℝ) ^ (g - 1) / (4 * (M : ℝ)) ^ (g - 1) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc (2 : ℝ) ^ (w : ℝ)
          = (2 : ℝ) ^ (w : ℝ) * (2 : ℝ) ^ ((w : ℝ) / 8) * (2 : ℝ) ^ (-(w : ℝ) / 8) := by
            rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            have : (w : ℝ) / 8 + -(w : ℝ) / 8 = 0 := by ring
            rw [this, Real.rpow_zero, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
    calc (((Bwin ^ (g - 1) : ℕ) : ℝ))⁻¹
        ≤ ((2 : ℝ) ^ (w : ℝ))⁻¹ := inv_anti₀ (by positivity) h2
      _ = (2 : ℝ) ^ (-(w : ℝ)) := (h2neg _).symm
      _ ≤ (2 : ℝ) ^ (-(w : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ht4 : (approxDen : ℝ) / (((Bwin ^ (g - 1) : ℕ) : ℝ) * (len : ℝ)) ≤
      (g.factorial : ℝ) * (q : ℝ) * ((4 * M : ℕ) : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ) / 2) := by
    have hden_prod : ((N : ℝ) / (4 * (M : ℝ))) ^ g * (2 : ℝ) ^ (-(w : ℝ) / 8) ≤
        ((Bwin ^ (g - 1) : ℕ) : ℝ) * (len : ℝ) := by
      have h1 : (N : ℝ) / (4 * (M : ℝ)) ≤ (len : ℝ) := by
        rw [show (N : ℝ) / (4 * (M : ℝ)) = ((N : ℝ) / (2 * (M : ℝ))) / 2 by ring]
        linarith [hlen_bounds.1, show (0 : ℝ) ≤ (N : ℝ) / (2 * (M : ℝ)) by positivity]
      have h2 := mul_le_mul hBpow_ge h1 (by positivity) (by positivity)
      calc ((N : ℝ) / (4 * (M : ℝ))) ^ g * (2 : ℝ) ^ (-(w : ℝ) / 8)
          = ((N : ℝ) / (4 * (M : ℝ))) ^ (g - 1) * (2 : ℝ) ^ (-(w : ℝ) / 8) *
              ((N : ℝ) / (4 * (M : ℝ))) := by
            conv_lhs => rw [show g = (g - 1) + 1 by omega, pow_succ]
            ring
        _ ≤ _ := h2
    calc (approxDen : ℝ) / (((Bwin ^ (g - 1) : ℕ) : ℝ) * (len : ℝ))
        ≤ ((g.factorial : ℝ) * (q : ℝ) * (N : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ))) /
            (((N : ℝ) / (4 * (M : ℝ))) ^ g * (2 : ℝ) ^ (-(w : ℝ) / 8)) :=
          div_le_div₀ (by positivity) hden_le (by positivity) hden_prod
      _ = (g.factorial : ℝ) * (q : ℝ) * ((4 * M : ℕ) : ℝ) ^ g *
            (2 : ℝ) ^ (-(w : ℝ) - (-(w : ℝ) / 8)) := by
          rw [div_pow, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          push_cast
          field_simp [hNpos.ne', hM_posR.ne',
            (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(w : ℝ) / 8))]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlogB : 1 + Real.log ((Bwin ^ (g - 1) : ℕ) : ℝ) ≤ (g : ℝ) * Real.log (2 * (N : ℝ)) := by
    have hB_le_N : (Bwin : ℝ) ≤ 2 * (N : ℝ) := by
      calc (Bwin : ℝ)
          ≤ (len : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) := hBwin_le
        _ ≤ (len : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw_nn) (by positivity)))
              (by positivity)
        _ ≤ 2 * (N : ℝ) / (M : ℝ) := by simpa using hlen_bounds.2
        _ ≤ 2 * (N : ℝ) := div_le_self (by positivity) (by exact_mod_cast hM)
    rw [Nat.cast_pow, Real.log_pow]
    have hlog_le : Real.log (Bwin : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < Bwin by omega)) hB_le_N
    have hg1_le : ((g - 1 : ℕ) : ℝ) ≤ (g : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
    have hlogB_nn : 0 ≤ Real.log (Bwin : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ Bwin by omega))
    have hmul := mul_le_mul hg1_le hlog_le hlogB_nn (by
      have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      linarith)
    linarith [hlog1]
  have hlogD : 1 + Real.log (approxDen : ℝ) ≤ 2 * (g : ℝ) * Real.log (2 * (N : ℝ)) := by
    have h1 : (approxDen : ℝ) ≤ (g.factorial : ℝ) * (q : ℝ) * (N : ℝ) ^ g := by
      calc (approxDen : ℝ)
          ≤ (g.factorial : ℝ) * (q : ℝ) * (N : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ)) := hden_le
        _ ≤ (g.factorial : ℝ) * (q : ℝ) * (N : ℝ) ^ g * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hw_nn))
              (by positivity)
        _ = (g.factorial : ℝ) * (q : ℝ) * (N : ℝ) ^ g := mul_one _
    have hlog_d := Real.log_le_log (by exact_mod_cast happrox_pos) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_d
    have h2log2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
      have he : Real.exp 1 ≤ 3 :=
        (Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by omega)).trans
          (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) (by linarith)
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      linarith
    have hlog2N : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) hNpos.ne'
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hg2R : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) := by linarith
    have hlog_c : 1 + Real.log ((g.factorial : ℝ) * (q : ℝ)) ≤ (g : ℝ) * Real.log (2 * (N : ℝ)) := by
      have h2 : Real.log ((g.factorial : ℝ) * (q : ℝ)) ≤ (g : ℝ) * Real.log (N : ℝ) :=
        (Real.log_le_log (by positivity) hlogc).trans_eq (Real.log_pow _ _)
      have hglog2 : (1 : ℝ) ≤ (g : ℝ) * Real.log 2 := by
        calc (1 : ℝ) ≤ 2 * Real.log 2 := h2log2
          _ ≤ (g : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hg2R hlog2_nn
      rw [hlog2N, mul_add]; linarith
    have hglogN : (g : ℝ) * Real.log (N : ℝ) ≤ (g : ℝ) * Real.log (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogN_le hgR.le
    linarith
  have hlogB_pow : (1 + Real.log ((Bwin ^ (g - 1) : ℕ) : ℝ)) ^ ((g - 1) ^ 2 - 1) ≤
      (g : ℝ) ^ ((g - 1) ^ 2) * Real.log (2 * (N : ℝ)) ^ ((g - 1) ^ 2 - 1) := by
    have h0 : 0 ≤ 1 + Real.log ((Bwin ^ (g - 1) : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((Bwin ^ (g - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow (g - 1) Bwin (by omega)
      linarith [Real.log_nonneg this]
    calc _ ≤ ((g : ℝ) * Real.log (2 * (N : ℝ))) ^ ((g - 1) ^ 2 - 1) :=
          pow_le_pow_left₀ h0 hlogB _
      _ = (g : ℝ) ^ ((g - 1) ^ 2 - 1) * Real.log (2 * (N : ℝ)) ^ ((g - 1) ^ 2 - 1) :=
          mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ g by omega)) (Nat.sub_le _ _))
          (by positivity)
  have hlog_tot :
      (1 + Real.log ((Bwin ^ (g - 1) : ℕ) : ℝ)) ^ ((g - 1) ^ 2 - 1) *
        (1 + Real.log (approxDen : ℝ)) ≤
      (g : ℝ) ^ ((g - 1) ^ 2 + 1) * 2 * Real.log (2 * (N : ℝ)) ^ (g ^ 2) := by
    have hdeg_le : (g - 1) ^ 2 - 1 + 1 ≤ g ^ 2 := by
      rw [Nat.sub_add_cancel (Nat.one_le_pow 2 (g - 1) (by omega))]
      exact Nat.pow_le_pow_left (Nat.sub_le g 1) 2
    calc _ ≤ ((g : ℝ) ^ ((g - 1) ^ 2) * Real.log (2 * (N : ℝ)) ^ ((g - 1) ^ 2 - 1)) *
            (2 * (g : ℝ) * Real.log (2 * (N : ℝ))) :=
          mul_le_mul hlogB_pow hlogD (by
            have : (1 : ℝ) ≤ (approxDen : ℝ) := by exact_mod_cast happrox_pos
            linarith [Real.log_nonneg this]) (by positivity)
      _ = (g : ℝ) ^ ((g - 1) ^ 2 + 1) * 2 * Real.log (2 * (N : ℝ)) ^ ((g - 1) ^ 2 - 1 + 1) := by
          rw [pow_succ (g : ℝ), pow_succ (Real.log (2 * (N : ℝ)))]; ring
      _ ≤ (g : ℝ) ^ ((g - 1) ^ 2 + 1) * 2 * Real.log (2 * (N : ℝ)) ^ (g ^ 2) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hlog1 hdeg_le) (by positivity)
  have hsum_terms : (g.factorial : ℝ) / (approxDen : ℝ) + (g.factorial : ℝ) / (len : ℝ) +
      (((Bwin ^ (g - 1) : ℕ) : ℝ))⁻¹ +
      (approxDen : ℝ) / (((Bwin ^ (g - 1) : ℕ) : ℝ) * (len : ℝ)) ≤
      ((g.factorial : ℝ) * (A_P : ℝ) * (scaleFac : ℝ) +
        (g.factorial : ℝ) * (q : ℝ) * ((4 * M : ℕ) : ℝ) ^ g + 2) * (2 : ℝ) ^ (-(w : ℝ) / 2) := by
    linarith [ht1, ht2, ht3, ht4]
  calc 24 * (1 + Real.log ((Bwin ^ (g - 1) : ℕ) : ℝ)) ^ ((g - 1) ^ 2 - 1) *
        (1 + Real.log (approxDen : ℝ)) *
        ((g.factorial : ℝ) / (approxDen : ℝ) + (g.factorial : ℝ) / (len : ℝ) +
          (((Bwin ^ (g - 1) : ℕ) : ℝ))⁻¹ +
          (approxDen : ℝ) / (((Bwin ^ (g - 1) : ℕ) : ℝ) * (len : ℝ)))
      ≤ Cgrid * Real.log (2 * (N : ℝ)) ^ (g ^ 2) * (2 : ℝ) ^ (-(w : ℝ) / 2) := by
        calc 24 * (1 + Real.log ((Bwin ^ (g - 1) : ℕ) : ℝ)) ^ ((g - 1) ^ 2 - 1) *
              (1 + Real.log (approxDen : ℝ)) *
              ((g.factorial : ℝ) / (approxDen : ℝ) + (g.factorial : ℝ) / (len : ℝ) +
                (((Bwin ^ (g - 1) : ℕ) : ℝ))⁻¹ +
                (approxDen : ℝ) / (((Bwin ^ (g - 1) : ℕ) : ℝ) * (len : ℝ)))
            = 24 * ((1 + Real.log ((Bwin ^ (g - 1) : ℕ) : ℝ)) ^ ((g - 1) ^ 2 - 1) *
                (1 + Real.log (approxDen : ℝ))) *
              ((g.factorial : ℝ) / (approxDen : ℝ) + (g.factorial : ℝ) / (len : ℝ) +
                (((Bwin ^ (g - 1) : ℕ) : ℝ))⁻¹ +
                (approxDen : ℝ) / (((Bwin ^ (g - 1) : ℕ) : ℝ) * (len : ℝ))) := by ring
          _ ≤ 24 * ((g : ℝ) ^ ((g - 1) ^ 2 + 1) * 2 * Real.log (2 * (N : ℝ)) ^ (g ^ 2)) *
                (((g.factorial : ℝ) * (A_P : ℝ) * (scaleFac : ℝ) +
                  (g.factorial : ℝ) * (q : ℝ) * ((4 * M : ℕ) : ℝ) ^ g + 2) *
                  (2 : ℝ) ^ (-(w : ℝ) / 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog_tot (by norm_num)) hsum_terms
                (by positivity) (by positivity)
          _ = Cgrid * Real.log (2 * (N : ℝ)) ^ (g ^ 2) * (2 : ℝ) ^ (-(w : ℝ) / 2) := by
              rw [hCgrid]; ring
    _ ≤ Real.exp ((Real.log 2 / 4) * (w : ℝ)) * (2 : ℝ) ^ (-(w : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hgrid (by positivity)
    _ = (2 : ℝ) ^ (-(w : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
        congr 1; ring

private theorem rational_mode_weyl_combine {g M N w len Bwin : ℕ} {val gridVal : ℝ}
    (hg : 2 ≤ g) (hM : 1 ≤ M) (hNpos : (0 : ℝ) < N) (hlen_pos : 0 < len)
    (hlen1 : (N : ℝ) / (2 * (M : ℝ)) ≤ (len : ℝ))
    (hBwin_le : (Bwin : ℝ) ≤ (len : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))))
    (hBwin_ge_half : (len : ℝ) / 2 * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) ≤ (Bwin : ℝ))
    (hB21 : (4 * (g : ℝ) * (M : ℝ) : ℝ) * (2 : ℝ) ^ ((w : ℝ) / (8 * (g : ℝ))) ≤
      (N : ℝ) * (2 : ℝ) ^ (-(w : ℝ)))
    (hgrid_bound : gridVal ≤ (2 : ℝ) ^ (-(w : ℝ) / 4))
    (hval_nn : 0 ≤ val)
    (hweyl : val ^ (2 ^ (g - 1)) ≤ ((g - 1 : ℕ) : ℝ) / (Bwin : ℝ) + vdError (g - 1) Bwin len +
      (2 : ℝ) ^ (g - 1) * Real.sqrt gridVal) :
    let c₀ := Real.log 2 / (16 * (g : ℝ) * (2 : ℝ) ^ (g - 1))
    val ≤ (6 * (2 : ℝ) ^ g + (g : ℝ) + (2 : ℝ) ^ (g - 1)) ^ (1 / (2 : ℝ) ^ (g - 1)) *
      Real.exp (-2 * c₀ * (w : ℝ)) := by
  intro c₀
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hw_nn : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have h2neg (x : ℝ) : (2 : ℝ) ^ (-x) = ((2 : ℝ) ^ x)⁻¹ := Real.rpow_neg (by norm_num) x
  have hterm1 : ((g - 1 : ℕ) : ℝ) / (Bwin : ℝ) ≤ (g : ℝ) * (2 : ℝ) ^ (-(w : ℝ)) := by
    have h2 : (N : ℝ) / (4 * (M : ℝ)) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) ≤ (Bwin : ℝ) := by
      refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hBwin_ge_half
      rw [show (N : ℝ) / (4 * (M : ℝ)) = ((N : ℝ) / (2 * (M : ℝ))) / 2 by ring]
      linarith [hlen1]
    calc ((g - 1 : ℕ) : ℝ) / (Bwin : ℝ)
        ≤ (g : ℝ) / ((N : ℝ) / (4 * (M : ℝ)) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ)))) :=
          div_le_div₀ (by positivity) (by exact_mod_cast (by omega : g - 1 ≤ g)) (by positivity) h2
      _ = (g : ℝ) * ((4 * (M : ℝ)) * (2 : ℝ) ^ ((w : ℝ) / (8 * (g : ℝ))) / (N : ℝ)) := by
          rw [show -(w : ℝ) / (8 * (g : ℝ)) = -((w : ℝ) / (8 * (g : ℝ))) by ring, h2neg]
          field_simp [hNpos.ne', hM_posR.ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((w : ℝ) / (8 * (g : ℝ))))]
      _ ≤ (g : ℝ) * (2 : ℝ) ^ (-(w : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hgR.le
          rw [div_le_iff₀ hNpos]
          have h1g : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
          have hle_g : (4 * (M : ℝ)) * (2 : ℝ) ^ ((w : ℝ) / (8 * (g : ℝ))) ≤
              (4 * (g : ℝ) * (M : ℝ)) * (2 : ℝ) ^ ((w : ℝ) / (8 * (g : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith [h1g] : (4 : ℝ) ≤ 4 * (g : ℝ)) hM_posR.le)
              (by positivity)
          exact hle_g.trans (hB21.trans_eq (mul_comm _ _))
  have hterm2 : vdError (g - 1) Bwin len ≤ 6 * (2 : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) := by
    unfold vdError
    have h1 : (2 : ℝ) ^ (g - 1) - 1 ≤ (2 : ℝ) ^ g := by
      have : (2 : ℝ) ^ (g - 1) ≤ (2 : ℝ) ^ g := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h2 : (Bwin : ℝ) / (len : ℝ) ≤ (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) :=
      (div_le_iff₀ (by exact_mod_cast hlen_pos)).mpr (by linarith [hBwin_le])
    calc 6 * ((2 : ℝ) ^ (g - 1) - 1) * (Bwin : ℝ) / (len : ℝ)
        = 6 * ((2 : ℝ) ^ (g - 1) - 1) * ((Bwin : ℝ) / (len : ℝ)) := by ring
      _ ≤ 6 * (2 : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) :=
          mul_le_mul (by linarith) h2 (by positivity) (by positivity)
  have hterm3 : (2 : ℝ) ^ (g - 1) * Real.sqrt gridVal ≤
      (2 : ℝ) ^ (g - 1) * (2 : ℝ) ^ (-(w : ℝ) / 8) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc Real.sqrt gridVal ≤ Real.sqrt ((2 : ℝ) ^ (-(w : ℝ) / 4)) := Real.sqrt_le_sqrt hgrid_bound
      _ = ((2 : ℝ) ^ (-(w : ℝ) / 4)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ = (2 : ℝ) ^ (-(w : ℝ) / 8) := by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hrhs : val ^ (2 ^ (g - 1)) ≤
      (6 * (2 : ℝ) ^ g + (g : ℝ) + (2 : ℝ) ^ (g - 1)) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) := by
    have hg1R : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
    have hpow_le1 : (2 : ℝ) ^ (-(w : ℝ)) ≤ (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        rw [neg_div]
        have : (w : ℝ) / (8 * (g : ℝ)) ≤ (w : ℝ) := div_le_self hw_nn (by linarith)
        linarith)
    have hpow_le2 : (2 : ℝ) ^ (-(w : ℝ) / 8) ≤ (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        rw [neg_div, neg_div]
        have : (w : ℝ) / (8 * (g : ℝ)) ≤ (w : ℝ) / 8 :=
          div_le_div_of_nonneg_left hw_nn (by norm_num) (by linarith : (8 : ℝ) ≤ 8 * (g : ℝ))
        linarith)
    have ht1' := hterm1.trans (mul_le_mul_of_nonneg_left hpow_le1 hgR.le)
    have ht3' := hterm3.trans (mul_le_mul_of_nonneg_left hpow_le2 (by positivity))
    calc val ^ (2 ^ (g - 1))
        ≤ ((g - 1 : ℕ) : ℝ) / (Bwin : ℝ) + vdError (g - 1) Bwin len +
            (2 : ℝ) ^ (g - 1) * Real.sqrt gridVal := hweyl
      _ ≤ (g : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) +
            6 * (2 : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) +
            (2 : ℝ) ^ (g - 1) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) :=
          add_le_add (add_le_add ht1' hterm2) ht3'
      _ = (6 * (2 : ℝ) ^ g + (g : ℝ) + (2 : ℝ) ^ (g - 1)) *
            (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) := by ring
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (g - 1) := by positivity
  have hinv_nn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (g - 1) := by positivity
  have hroot := Real.rpow_le_rpow (pow_nonneg hval_nn _) hrhs hinv_nn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hval_nn,
    Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hroot
  refine hroot.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2; dsimp [c₀]; ring

/-- Unweighted rational mode bound (Case `h = 1` of the paper `b:local-limit-rational-modes`). -/
theorem rational_mode_unit_bound {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    (hg : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (hInt : IsIntValuedOnNat P)
    (M : ℕ) (hM : 1 ≤ M) :
    let g := P.natDegree
    let c₀ := Real.log 2 / (16 * (g : ℝ) * (2 : ℝ) ^ (g - 1))
    ∀ᶠ N : ℕ in atTop,
      ∀ (r : ZMod M) (a : ℤ) (D : ℕ), 1 ≤ D → Nat.Coprime a.natAbs D →
        (2 : ℝ) ^ ((lltWidth q g N : ℝ) / 2) ≤ (D : ℝ) →
        (D : ℝ) ≤ (q : ℝ) ^ (lltLength q g N - (lltWidth q g N : ℝ) + 1) →
        ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
            e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))‖ ≤
          (N : ℝ) * Real.exp (-c₀ * (lltWidth q g N : ℝ)) := by
  intro g c₀
  obtain ⟨Qint, hQint, _⟩ := exists_int_poly_factorial_mul P hInt
  obtain ⟨hAP_pos, hAP_eq⟩ := int_poly_leading_coeff_pos hQint hlead
  let A_P : ℕ := (Qint.coeff g).toNat
  have hAP_ge1 : 1 ≤ A_P := by dsimp [A_P, g]; omega
  have hAP_real : (A_P : ℝ) = (g.factorial : ℝ) * P.leadingCoeff := by
    have : (A_P : ℤ) = Qint.coeff g := Int.toNat_of_nonneg hAP_pos.le
    rw [show (A_P : ℝ) = ((A_P : ℤ) : ℝ) by norm_cast, this, hAP_eq]
  have hAP_posR : (0 : ℝ) < A_P := by exact_mod_cast hAP_ge1
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  let scaleFac : ℕ := M ^ g
  have hscale_ge1 : 1 ≤ scaleFac := Nat.one_le_pow g M hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heps_w : ∀ᶠ N : ℕ in atTop, (lltWidth q g N : ℝ) ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) :=
    eventually_width_le_eps_log (g := g) hq (by omega) (by norm_num)
  have hw_log2 : ∀ᶠ N : ℕ in atTop,
      (2 * (A_P * scaleFac : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((lltWidth q g N : ℝ) / 2) := by
    have ht : Tendsto (fun N : ℕ => (2 : ℝ) ^ ((lltWidth q g N : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) (by norm_num)).comp
        ((tendsto_lltWidth_atTop (g := g) hq (by omega)).atTop_div_const (by norm_num))
    exact ht.eventually (eventually_ge_atTop _)
  let Cgrid : ℝ :=
    24 * ((g : ℝ) ^ ((g - 1) ^ 2 + 1)) * 2 *
      ((g.factorial : ℝ) * (A_P : ℝ) * (scaleFac : ℝ) +
       (g.factorial : ℝ) * (q : ℝ) * ((4 * M : ℕ) : ℝ) ^ g + 2)
  have hCgrid_pos : 0 < Cgrid := by dsimp [Cgrid]; positivity
  have hgrid_ev : ∀ᶠ N : ℕ in atTop,
      Cgrid * Real.log (2 * (N : ℝ)) ^ (g ^ 2) ≤
        Real.exp ((Real.log 2 / 4) * (lltWidth q g N : ℝ)) :=
    eventually_const_log_pow_le_exp_width (g := g) hq (by omega) Cgrid (g ^ 2) (by positivity)
  have hbound_ev : ∀ᶠ N : ℕ in atTop,
      (4 : ℝ) ≤ (N : ℝ) / (2 * (M : ℝ)) * (2 : ℝ) ^ (-(lltWidth q g N : ℝ) / (8 * (g : ℝ))) ∧
      (4 * (g : ℝ) * (M : ℝ) : ℝ) * (2 : ℝ) ^ ((lltWidth q g N : ℝ) / (8 * (g : ℝ))) ≤
        (N : ℝ) * (2 : ℝ) ^ (-(lltWidth q g N : ℝ)) ∧
      (2 * (g.factorial : ℝ) * (M : ℝ) : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (-(lltWidth q g N : ℝ)) ∧
      (4 * (M : ℝ) : ℝ) ^ (g - 1) * (2 : ℝ) ^ ((lltWidth q g N : ℝ) / 8) ≤
        (N : ℝ) ^ (g - 1) * (2 : ℝ) ^ (-(lltWidth q g N : ℝ)) ∧
      (2 * (M : ℝ) : ℝ) ≤ (N : ℝ) / 4 ∧
      (2 : ℝ) ≤ (g.factorial : ℝ) * (q : ℝ) * (N : ℝ) ^ g ∧
      Real.log (2 * (N : ℝ)) ≥ 1 ∧
      (g.factorial : ℝ) * (q : ℝ) ≤ (N : ℝ) ^ g := by
    have hNpow (ε : ℝ) (hε : 0 < ε) (C : ℝ) : ∀ᶠ N : ℕ in atTop,
        C * (2 : ℝ) ^ (2 * (lltWidth q g N : ℝ)) ≤ (N : ℝ) ^ ε := by
      have hwε := eventually_width_le_eps_log (g := g) hq (by omega) (show 0 < ε / (4 * Real.log 2) by positivity)
      have hNge : ∀ᶠ N : ℕ in atTop,
          max 1 C ≤ (N : ℝ) ^ (ε / 2) :=
        ((tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp
          tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
      filter_upwards [hwε, hNge, eventually_ge_atTop 2] with N hw hNc hN2
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have h2w : (2 : ℝ) ^ (2 * (lltWidth q g N : ℝ)) ≤ (N : ℝ) ^ (ε / 2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hNpos]
        apply Real.exp_le_exp.mpr
        have : Real.log 2 * (2 * (lltWidth q g N : ℝ)) ≤
            Real.log 2 * (2 * (ε / (4 * Real.log 2) * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) hlog2.le
        calc Real.log 2 * (2 * (lltWidth q g N : ℝ))
            ≤ Real.log 2 * (2 * (ε / (4 * Real.log 2) * Real.log (N : ℝ))) := this
          _ = Real.log (N : ℝ) * (ε / 2) := by field_simp [hlog2.ne']; ring
      calc C * (2 : ℝ) ^ (2 * (lltWidth q g N : ℝ))
          ≤ max 1 C * (2 : ℝ) ^ (2 * (lltWidth q g N : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) :=
            mul_le_mul hNc h2w (by positivity) (by positivity)
        _ = (N : ℝ) ^ ε := by rw [← Real.rpow_add hNpos]; congr 1; ring
    have hw_nonneg (N : ℕ) : (0 : ℝ) ≤ lltWidth q g N := Nat.cast_nonneg _
    have hlogC : ∀ᶠ N : ℕ in atTop, (g.factorial : ℝ) * (q : ℝ) ≤ (N : ℝ) ^ g := by
      filter_upwards [eventually_ge_atTop (max 1 (g.factorial * q))] with N hN
      have h1 : (g.factorial : ℝ) * (q : ℝ) ≤ (N : ℝ) := by
        have := (le_max_right 1 (g.factorial * q)).trans hN
        exact_mod_cast this
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (le_max_left 1 (g.factorial * q)).trans hN
      exact h1.trans (by simpa only [pow_one] using pow_le_pow_right₀ hN1 (show 1 ≤ g by omega))
    filter_upwards [hNpow 1 one_pos (max (8 * (M : ℝ)) (max (4 * (g : ℝ) * (M : ℝ))
        (max (2 * (g.factorial : ℝ) * (M : ℝ)) ((4 * (M : ℝ)) ^ (g - 1))))),
      hlogC, eventually_ge_atTop (max 4 (8 * M))] with N hNbig hlogc hN4
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < N := by linarith
    have h2w_mono (a b : ℝ) (hab : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hab
    have hpow1 : (N : ℝ) ^ (1 : ℝ) = (N : ℝ) := Real.rpow_one _
    rw [hpow1] at hNbig
    have hw := hw_nonneg N
    have h8g1 : (1 : ℝ) ≤ 8 * (g : ℝ) := by
      have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hlogc⟩
    · have h1 : (8 * (M : ℝ)) * (2 : ℝ) ^ ((lltWidth q g N : ℝ) / (8 * (g : ℝ))) ≤ (N : ℝ) := by
        calc _ ≤ (8 * (M : ℝ)) * (2 : ℝ) ^ (2 * (lltWidth q g N : ℝ)) :=
              mul_le_mul_of_nonneg_left (h2w_mono _ _ (by
                have : (lltWidth q g N : ℝ) / (8 * (g : ℝ)) ≤ (lltWidth q g N : ℝ) :=
                  div_le_self hw h8g1
                linarith)) (by positivity)
          _ ≤ max _ _ * (2 : ℝ) ^ (2 * (lltWidth q g N : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ (N : ℝ) := hNbig
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hpos : 0 < (2 : ℝ) ^ ((lltWidth q g N : ℝ) / (8 * (g : ℝ))) := by positivity
      have hneg : Real.exp (Real.log 2 * (-(lltWidth q g N : ℝ) / (8 * (g : ℝ)))) =
          ((2 : ℝ) ^ ((lltWidth q g N : ℝ) / (8 * (g : ℝ))))⁻¹ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]; congr 1; ring
      rw [hneg]
      rw [show (N : ℝ) / (2 * (M : ℝ)) * ((2 : ℝ) ^ ((lltWidth q g N : ℝ) / (8 * (g : ℝ))))⁻¹ =
          (N : ℝ) / ((2 * (M : ℝ)) * (2 : ℝ) ^ ((lltWidth q g N : ℝ) / (8 * (g : ℝ)))) by ring]
      rw [le_div_iff₀ (by positivity)]
      linarith
    · have h1 : (4 * (g : ℝ) * (M : ℝ)) *
          (2 : ℝ) ^ ((lltWidth q g N : ℝ) + (lltWidth q g N : ℝ) / (8 * (g : ℝ))) ≤ (N : ℝ) := by
        calc _ ≤ (4 * (g : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (2 * (lltWidth q g N : ℝ)) :=
              mul_le_mul_of_nonneg_left (h2w_mono _ _ (by
                have : (lltWidth q g N : ℝ) / (8 * (g : ℝ)) ≤ (lltWidth q g N : ℝ) :=
                  div_le_self hw h8g1
                linarith)) (by positivity)
          _ ≤ max _ _ * (2 : ℝ) ^ (2 * (lltWidth q g N : ℝ)) :=
              mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
          _ ≤ (N : ℝ) := hNbig
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h1
      have hneg : (2 : ℝ) ^ (-(lltWidth q g N : ℝ)) = ((2 : ℝ) ^ (lltWidth q g N : ℝ))⁻¹ :=
        Real.rpow_neg (by norm_num) _
      rw [hneg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    · have h1 : (2 * (g.factorial : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (lltWidth q g N : ℝ) ≤ (N : ℝ) := by
        calc _ ≤ (2 * (g.factorial : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (2 * (lltWidth q g N : ℝ)) :=
              mul_le_mul_of_nonneg_left (h2w_mono _ _ (by linarith)) (by positivity)
          _ ≤ max _ _ * (2 : ℝ) ^ (2 * (lltWidth q g N : ℝ)) :=
              mul_le_mul_of_nonneg_right
                ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (by positivity)
          _ ≤ (N : ℝ) := hNbig
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    · have h1 : (4 * (M : ℝ)) ^ (g - 1) *
          (2 : ℝ) ^ ((lltWidth q g N : ℝ) + (lltWidth q g N : ℝ) / 8) ≤ (N : ℝ) := by
        calc _ ≤ (4 * (M : ℝ)) ^ (g - 1) * (2 : ℝ) ^ (2 * (lltWidth q g N : ℝ)) :=
              mul_le_mul_of_nonneg_left (h2w_mono _ _ (by linarith)) (by positivity)
          _ ≤ max _ _ * (2 : ℝ) ^ (2 * (lltWidth q g N : ℝ)) :=
              mul_le_mul_of_nonneg_right
                ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (by positivity)
          _ ≤ (N : ℝ) := hNbig
      have hNle : (N : ℝ) ≤ (N : ℝ) ^ (g - 1) := by
        simpa only [pow_one] using pow_le_pow_right₀ hN1 (show 1 ≤ g - 1 by omega)
      have h2 := h1.trans hNle
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h2
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    · have : (8 * M : ℕ) ≤ N := (le_max_right 4 (8 * M)).trans hN4
      have : (8 * (M : ℝ)) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    · have h1 : (1 : ℝ) ≤ (g.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos g
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ g := one_le_pow₀ hN1
      calc (2 : ℝ) = 1 * 2 * 1 := by ring
        _ ≤ (g.factorial : ℝ) * (q : ℝ) * (N : ℝ) ^ g :=
            mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by linarith)) h3 (by norm_num) (by positivity)
    · have : (4 : ℝ) ≤ N := by exact_mod_cast ((le_max_left 4 (8 * M)).trans hN4)
      have h1 : Real.exp 1 ≤ 2 * (N : ℝ) := by
        have he3 : Real.exp 1 ≤ 3 :=
          (Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by omega)).trans
            (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
        linarith
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  let Kconst : ℝ := 2 * (6 * (2 : ℝ) ^ g + (g : ℝ) + (2 : ℝ) ^ (g - 1)) ^ (1 / (2 : ℝ) ^ (g - 1))
  have hKconst_pos : 0 < Kconst := by dsimp [Kconst]; positivity
  have hK_ev : ∀ᶠ N : ℕ in atTop, Kconst ≤ Real.exp (c₀ * (lltWidth q g N : ℝ)) := by
    have hc0 : 0 < c₀ := by dsimp [c₀]; positivity
    exact (Real.tendsto_exp_atTop.comp
      ((tendsto_lltWidth_atTop (g := g) hq (by omega)).const_mul_atTop hc0)).eventually
      (eventually_ge_atTop Kconst)
  filter_upwards [heps_w, hw_log2, hgrid_ev, hbound_ev, hK_ev,
    eventually_ge_atTop (max 4 (8 * M))] with N hwEps hD2 hgrid hB hK hNbig
  intro r a D hD hcop hDlow hDhigh
  have hMne : NeZero M := ⟨by omega⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hw_nn : (0 : ℝ) ≤ lltWidth q g N := Nat.cast_nonneg _
  set w := lltWidth q g N
  set L := lltLength q g N
  -- Reindex n ∈ [1, N], n ≡ r (mod M) as n = r.val + M * u, u ∈ [lo, lo + len)
  let lo : ℕ := if r.val = 0 then 1 else 0
  let hi : ℕ := if N < r.val then lo else (N - r.val) / M + 1
  let len : ℕ := hi - lo
  have hlen_bounds : (N : ℝ) / (2 * (M : ℝ)) ≤ (len : ℝ) ∧ (len : ℝ) ≤ 2 * (N : ℝ) / (M : ℝ) := by
    have hMle : (8 * M : ℕ) ≤ N := (le_max_right 4 (8 * M)).trans hNbig
    have hrlt : r.val < M := ZMod.val_lt r
    have hNr : r.val ≤ N := by omega
    have hhi : hi = (N - r.val) / M + 1 := by simp [hi, not_lt.mpr hNr]
    have hlo_le : lo ≤ 1 := by dsimp [lo]; split_ifs <;> omega
    have hlen_ge_nat : (N - r.val) / M ≤ len := by dsimp [len]; rw [hhi]; omega
    have hlen_le_nat : len ≤ N / M + 1 := by
      dsimp [len]; rw [hhi]
      have : (N - r.val) / M ≤ N / M := Nat.div_le_div_right (Nat.sub_le N r.val)
      omega
    have hdiv_ge : (N : ℝ) / (2 * (M : ℝ)) ≤ ((N - r.val) / M : ℕ) := by
      have h1 : N - r.val - M ≤ M * ((N - r.val) / M) := by
        have := Nat.div_add_mod (N - r.val) M
        have hmod := Nat.mod_lt (N - r.val) (show 0 < M by omega)
        omega
      have h2 : (N : ℝ) ≤ 2 * (M : ℝ) * (((N - r.val) / M : ℕ) : ℝ) := by
        have h3 : N ≤ 2 * (M * ((N - r.val) / M)) := by omega
        have : (N : ℝ) ≤ (2 * (M * ((N - r.val) / M)) : ℕ) := by exact_mod_cast h3
        push_cast at this; linarith
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hdiv_le : ((N / M + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (M : ℝ) := by
      have h1 : M * (N / M) ≤ N := Nat.mul_div_le N M
      have h2 : (M : ℝ) * ((N / M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      have h3 : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : M ≤ N)
      rw [le_div_iff₀ hM_posR]
      push_cast; linarith
    exact ⟨hdiv_ge.trans (Nat.cast_le.mpr hlen_ge_nat),
      (Nat.cast_le.mpr hlen_le_nat).trans hdiv_le⟩
  have hlen_pos : 0 < len := by
    have : (0 : ℝ) < len := lt_of_lt_of_le (by positivity) hlen_bounds.1
    exact_mod_cast this
  have hreindex :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))) =
        ∑ k ∈ Finset.range len,
          e ((a : ℝ) * P.eval ((r.val + M * (lo + k) : ℕ) : ℝ) / (D : ℝ)) := by
    let phi : ℕ → ℕ := fun k => r.val + M * (lo + k)
    have hinj : Function.Injective phi := by
      intro x y hxy
      dsimp [phi] at hxy
      have := Nat.eq_of_mul_eq_mul_left (show 0 < M by omega) (by omega : M * (lo + x) = M * (lo + y))
      omega
    have himg : (Finset.range len).image phi =
        (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r) := by
      ext n
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hrlt : r.val < M := ZMod.val_lt r
        have hNr : r.val ≤ N := by
          have := (le_max_right 4 (8 * M)).trans hNbig; omega
        have hhi_eq : hi = (N - r.val) / M + 1 := by simp [hi, not_lt.mpr hNr]
        have hk' : lo + k ≤ (N - r.val) / M := by dsimp [len] at hk; omega
        have hleN : r.val + M * (lo + k) ≤ N := by
          have := Nat.mul_le_mul_left M hk'
          have := Nat.mul_div_le (N - r.val) M
          omega
        have hge1 : 1 ≤ r.val + M * (lo + k) := by
          dsimp [lo] at hk' ⊢; split_ifs with hz
          · have : 1 ≤ lo + k := by dsimp [lo]; simp only [hz, ↓reduceIte]; omega
            nlinarith
          · omega
        refine ⟨⟨hge1, hleN⟩, ?_⟩
        dsimp [phi]
        push_cast
        simp
      · rintro ⟨⟨hn1, hnN⟩, hnmod⟩
        have hmod : n % M = r.val := by
          have := congrArg ZMod.val hnmod
          simpa [ZMod.val_natCast] using this
        have hdiv_eq : n = r.val + M * (n / M) := by
          have := Nat.div_add_mod n M; omega
        have hlo_le : lo ≤ n / M := by
          dsimp [lo]; split_ifs with hz
          · by_contra h0; push_neg at h0
            have hq0 : n / M = 0 := Nat.lt_one_iff.mp h0
            simp only [hz, hq0, mul_zero, add_zero] at hdiv_eq
            omega
          · exact Nat.zero_le _
        have hNr : r.val ≤ N := by
          have hrlt : r.val < M := ZMod.val_lt r
          have hMle : (8 * M : ℕ) ≤ N := (le_max_right 4 (8 * M)).trans hNbig
          omega
        have hhi_eq : hi = (N - r.val) / M + 1 := by simp [hi, not_lt.mpr hNr]
        have hdiv_le : n / M ≤ (N - r.val) / M := by
          apply (Nat.le_div_iff_mul_le (show 0 < M by omega)).mpr
          rw [mul_comm]; omega
        refine ⟨n / M - lo, by dsimp [len]; omega, ?_⟩
        dsimp [phi]; rw [Nat.add_sub_of_le hlo_le]; exact hdiv_eq.symm
    rw [← himg, Finset.sum_image (fun x _ y _ h => hinj h)]
  -- Build shifted polynomial and rational approximation
  let poly : Polynomial ℝ :=
    C ((a : ℝ) / (D : ℝ)) * (P.comp (C (r.val : ℝ) + C (M : ℝ) * X))
  have hpoly_info := shifted_rational_poly_coeff P r.val M a D
  let approx : ℚ := ((a * ((A_P * scaleFac : ℕ) : ℤ) : ℤ) : ℚ) / (((g.factorial * D : ℕ) : ℤ) : ℚ)
  have hden_bds := reduced_den_bounds hD hAP_ge1 (Nat.factorial_pos g) hscale_ge1 hcop
  have hden_ge2 : 2 ≤ approx.den := by
    have h1 : (2 * (A_P * scaleFac : ℕ) : ℝ) ≤ (D : ℝ) := hD2.trans hDlow
    have h2 : 2 * (A_P * scaleFac) ≤ D := by exact_mod_cast h1
    have h3 : D ≤ approx.den * (A_P * scaleFac) := hden_bds.1
    nlinarith [Nat.mul_pos hAP_ge1 hscale_ge1]
  have hcoeff_eq : poly.coeff g = (approx : ℝ) * ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one, mul_one, hpoly_info.2]
    dsimp [approx, scaleFac]
    push_cast
    rw [hAP_real]
    have hfac : (g.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos g).ne'
    have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
    field_simp [hfac, hDR]
    ring
  let Bwin : ℕ := Nat.floor ((len : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))))
  have hBwin_ge4 : 4 ≤ Bwin := Nat.le_floor (hB.1.trans (by
    exact mul_le_mul_of_nonneg_right hlen_bounds.1 (by positivity)))
  have hBwin_le : (Bwin : ℝ) ≤ (len : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) :=
    Nat.floor_le (by positivity)
  have hBwin_ge_half : (len : ℝ) / 2 * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))) ≤ (Bwin : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((len : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (8 * (g : ℝ))))
    have h2 := hB.1.trans (mul_le_mul_of_nonneg_right hlen_bounds.1 (by positivity))
    linarith
  have hweyl := GRH.interval_weyl_rational_window approx hden_ge2 (approx : ℝ)
    (by simp [abs_zero]) Bwin (g - 2) 1 len (by omega) le_rfl hlen_pos
    poly (by simpa only [show g - 2 + 2 = g by omega] using hpoly_info.1)
    (by simpa only [show g - 2 + 2 = g by omega] using hcoeff_eq) (lo : ℤ)
  have hmean_eq :
      intervalMean (lo : ℤ) len (fun u => e (poly.eval (u : ℝ))) =
        ((len : ℂ)⁻¹) * ∑ k ∈ Finset.range len,
          e ((a : ℝ) * P.eval ((r.val + M * (lo + k) : ℕ) : ℝ) / (D : ℝ)) := by
    unfold intervalMean
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    dsimp [poly]
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X]
    rw [show (r.val : ℝ) + (M : ℝ) * (((lo : ℤ) + (k : ℕ) : ℤ) : ℝ) = ((r.val + M * (lo + k) : ℕ) : ℝ) by
      push_cast; ring]
    ring
  -- Bound the three terms on the RHS of interval_weyl_rational_window
  have hg1 : g - 2 + 1 = g - 1 := by omega
  have hg2 : g - 2 + 2 = g := by omega
  rw [hg1, hg2, mul_one] at hweyl
  have hgrid_bound : GRH.rationalProductGridBudget approx.den g.factorial
      (Bwin ^ (g - 1)) (g - 1) len ≤ (2 : ℝ) ^ (-(w : ℝ) / 4) :=
    rational_mode_grid_bound hq hg hM hD hAP_ge1 hscale_ge1 hNpos hlen_pos
      (by omega) approx.den_pos hden_bds.1 hden_bds.2 hDlow hDhigh
      (q_rpow_lltLength hq (by omega)) hlen_bounds hBwin_le hBwin_ge_half
      hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2 rfl hgrid
  have hmean_bound : ‖intervalMean (lo : ℤ) len (fun u => e (poly.eval (u : ℝ)))‖ ≤
      (6 * (2 : ℝ) ^ g + (g : ℝ) + (2 : ℝ) ^ (g - 1)) ^ (1 / (2 : ℝ) ^ (g - 1)) *
        Real.exp (-2 * c₀ * (w : ℝ)) :=
    rational_mode_weyl_combine hg hM hNpos hlen_pos hlen_bounds.1 hBwin_le hBwin_ge_half
      hB.2.1 hgrid_bound (norm_nonneg _) hweyl
  rw [hreindex]
  have hlen_le_2N : (len : ℝ) ≤ 2 * (N : ℝ) :=
    hlen_bounds.2.trans (div_le_self (by positivity) (by exact_mod_cast hM))
  have hsum_eq : ‖∑ k ∈ Finset.range len,
      e ((a : ℝ) * P.eval ((r.val + M * (lo + k) : ℕ) : ℝ) / (D : ℝ))‖ =
      (len : ℝ) * ‖intervalMean (lo : ℤ) len (fun u => e (poly.eval (u : ℝ)))‖ := by
    rw [hmean_eq, norm_mul, norm_inv, Complex.norm_natCast]
    field_simp [(by exact_mod_cast hlen_pos.ne' : (len : ℝ) ≠ 0)]
  rw [hsum_eq]
  calc (len : ℝ) * ‖intervalMean (lo : ℤ) len (fun u => e (poly.eval (u : ℝ)))‖
      ≤ (2 * (N : ℝ)) * ((6 * (2 : ℝ) ^ g + (g : ℝ) + (2 : ℝ) ^ (g - 1)) ^ (1 / (2 : ℝ) ^ (g - 1)) *
          Real.exp (-2 * c₀ * (w : ℝ))) :=
        mul_le_mul hlen_le_2N hmean_bound (norm_nonneg _) (by positivity)
    _ = (N : ℝ) * Kconst * Real.exp (-2 * c₀ * (w : ℝ)) := by dsimp [Kconst]; ring
    _ ≤ (N : ℝ) * Real.exp (c₀ * (w : ℝ)) * Real.exp (-2 * c₀ * (w : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hNpos.le) (Real.exp_pos _).le
    _ = (N : ℝ) * Real.exp (-c₀ * (w : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Prime-start rational mode bound (Case `h = 1_prime` of the paper
`b:local-limit-rational-modes`), using `GRH.higher_minor_core_polynomial`
(no GRH premise), prime-power removal, and partial summation by `1 / log n`. -/
theorem rational_mode_prime_bound {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    (hg : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (hInt : IsIntValuedOnNat P)
    (M : ℕ) (hM : 1 ≤ M) :
    let g := P.natDegree
    let c₁ := Real.log 2 * min (1 / (32 * (g : ℝ))) (GRH.polynomialMinorExponent g / 16)
    ∀ᶠ N : ℕ in atTop,
      ∀ (r : ZMod M) (a : ℤ) (D : ℕ), 1 ≤ D → Nat.Coprime a.natAbs D →
        (2 : ℝ) ^ ((lltWidth q g N : ℝ) / 2) ≤ (D : ℝ) →
        (D : ℝ) ≤ (q : ℝ) ^ (lltLength q g N - (lltWidth q g N : ℝ) + 1) →
        ‖∑ p ∈ (Finset.Icc 1 N).filter (fun n => Nat.Prime n ∧ (n : ZMod M) = r),
            e ((a : ℝ) * P.eval (p : ℝ) / (D : ℝ))‖ ≤
          (primeCount N : ℝ) * Real.exp (-c₁ * (lltWidth q g N : ℝ)) := by
  intro g c₁
  obtain ⟨Qint, hQint, _⟩ := exists_int_poly_factorial_mul P hInt
  obtain ⟨hAP_pos, hAP_eq⟩ := int_poly_leading_coeff_pos hQint hlead
  let A_P : ℕ := (Qint.coeff g).toNat
  have hAP_ge1 : 1 ≤ A_P := by dsimp [A_P, g]; omega
  have hAP_real : (A_P : ℝ) = (g.factorial : ℝ) * P.leadingCoeff := by
    have : (A_P : ℤ) = Qint.coeff g := Int.toNat_of_nonneg hAP_pos.le
    rw [show (A_P : ℝ) = ((A_P : ℤ) : ℝ) by norm_cast, this, hAP_eq]
  have hAP_posR : (0 : ℝ) < A_P := by exact_mod_cast hAP_ge1
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmin_pos : 0 < GRH.polynomialMinorExponent g := by
    unfold GRH.polynomialMinorExponent; positivity
  let α : ℝ := min (1 / (32 * (g : ℝ))) (GRH.polynomialMinorExponent g / 16)
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  let Cminor : ℝ := 20480 * GRH.higherMinorTransferConstant g
  have hCminor_pos : 0 < Cminor :=
    mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (GRH.higherMinorTransferConstant_ge_one g))
  have hR_ge_A : ∀ᶠ N : ℕ in atTop,
      (A_P : ℝ) < (2 : ℝ) ^ (3 * (lltWidth q g N : ℝ) / 8) ∧
      (2 : ℝ) ≤ (2 : ℝ) ^ ((lltWidth q g N : ℝ) / 8) ∧
      ((g.factorial : ℝ) * (q : ℝ) * (4 : ℝ) ^ g) < (2 : ℝ) ^ (11 * (lltWidth q g N : ℝ) / 16) := by
    have ht (s : ℝ) (hs : 0 < s) (C : ℝ) : ∀ᶠ N : ℕ in atTop,
        C < (2 : ℝ) ^ (s * (lltWidth q g N : ℝ)) :=
      ((tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) (by norm_num)).comp
        ((tendsto_lltWidth_atTop (g := g) hq (by omega)).const_mul_atTop hs)).eventually
        (eventually_gt_atTop C)
    filter_upwards [ht (3 / 8) (by norm_num) (A_P : ℝ),
      ht (1 / 8) (by norm_num) 2,
      ht (11 / 16) (by norm_num) ((g.factorial : ℝ) * (q : ℝ) * (4 : ℝ) ^ g)] with N h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · simpa [show (3 / 8 : ℝ) * (lltWidth q g N : ℝ) = 3 * (lltWidth q g N : ℝ) / 8 by ring] using h1
    · rw [show (1 / 8 : ℝ) * (lltWidth q g N : ℝ) = (lltWidth q g N : ℝ) / 8 by ring] at h2
      exact h2.le
    · simpa [show (11 / 16 : ℝ) * (lltWidth q g N : ℝ) = 11 * (lltWidth q g N : ℝ) / 16 by ring] using h3
  have hX0_big : ∀ᶠ N : ℕ in atTop,
      (6 : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (-(lltWidth q g N : ℝ) / (16 * (g : ℝ))) := by
    have hwε := eventually_width_le_eps_log (g := g) hq (by omega)
      (show 0 < (8 * (g : ℝ)) / Real.log 2 by positivity)
    filter_upwards [hwε, eventually_ge_atTop 36] with N hw hN36
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h2 : (2 : ℝ) ^ ((lltWidth q g N : ℝ) / (16 * (g : ℝ))) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hNpos]
      apply Real.exp_le_exp.mpr
      calc Real.log 2 * ((lltWidth q g N : ℝ) / (16 * (g : ℝ)))
          ≤ Real.log 2 * (((8 * (g : ℝ)) / Real.log 2 * Real.log (N : ℝ)) / (16 * (g : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw (by positivity)) hlog2.le
        _ = Real.log (N : ℝ) * (1 / 2) := by field_simp [hlog2.ne', hgR.ne']; ring
    have hroot : (6 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) hNpos.le).mpr (by exact_mod_cast hN36)
    have hneg : (2 : ℝ) ^ (-(lltWidth q g N : ℝ) / (16 * (g : ℝ))) =
        ((2 : ℝ) ^ ((lltWidth q g N : ℝ) / (16 * (g : ℝ))))⁻¹ := by
      rw [show -(lltWidth q g N : ℝ) / (16 * (g : ℝ)) =
        -((lltWidth q g N : ℝ) / (16 * (g : ℝ))) by ring, Real.rpow_neg (by norm_num)]
    rw [hneg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have : (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith
  have habsorb : ∀ᶠ N : ℕ in atTop,
      ((3 / Real.log 2) * (1 + (2 * Cminor + 4) / Real.log 2)) *
          Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 9) ≤
        Real.exp (Real.log 2 * α * (lltWidth q g N : ℝ)) :=
    eventually_const_log_pow_le_exp_width (g := g) hq (by omega) _ (4 * g ^ 2 + 9) (by positivity)
  have hsqrt_le : ∀ᶠ N : ℕ in atTop,
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
        (N : ℝ) * (2 : ℝ) ^ (-(lltWidth q g N : ℝ) / (16 * (g : ℝ))) := by
    have hwε := eventually_width_le_eps_log (g := g) hq (by omega)
      (show 0 < (4 * (g : ℝ)) / Real.log 2 by positivity)
    have hlog_small : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
        tendsto_natCast_atTop_atTop
      filter_upwards [h.bound one_pos] with N hN
      simp only [Function.comp_apply, Real.norm_eq_abs, one_mul] at hN
      rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hN
      exact (le_abs_self _).trans hN
    filter_upwards [hwε, hlog_small, eventually_ge_atTop 2] with N hw hls hN2
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h2 : (2 : ℝ) ^ ((lltWidth q g N : ℝ) / (16 * (g : ℝ))) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hNpos]
      apply Real.exp_le_exp.mpr
      calc Real.log 2 * ((lltWidth q g N : ℝ) / (16 * (g : ℝ)))
          ≤ Real.log 2 * (((4 * (g : ℝ)) / Real.log 2 * Real.log (N : ℝ)) / (16 * (g : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw (by positivity)) hlog2.le
        _ = Real.log (N : ℝ) * (1 / 4) := by field_simp [hlog2.ne', hgR.ne']; ring
    have hprod : Real.sqrt (N : ℝ) * Real.log (N : ℝ) *
        (2 : ℝ) ^ ((lltWidth q g N : ℝ) / (16 * (g : ℝ))) ≤ (N : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) *
              (2 : ℝ) ^ ((lltWidth q g N : ℝ) / (16 * (g : ℝ)))
          ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
            gcongr
        _ = (N : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    rw [show -(lltWidth q g N : ℝ) / (16 * (g : ℝ)) =
      -((lltWidth q g N : ℝ) / (16 * (g : ℝ))) by ring, Real.rpow_neg (by norm_num),
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hprod
  filter_upwards [hR_ge_A, hX0_big, habsorb, hsqrt_le, eventually_ge_atTop 3]
    with N ⟨hRA, hR2, hDcoeff⟩ hX0b habs hsq hN3
  intro r a D hD hcop hDlow hDhigh
  have hMne : NeZero M := ⟨by omega⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog2N_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) := by
    have : Real.exp 1 ≤ 2 * (N : ℝ) := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      have he3 : Real.exp 1 ≤ 3 :=
        (Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by omega)).trans
          (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
      linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  set w := lltWidth q g N
  set L := lltLength q g N
  set R : ℝ := (2 : ℝ) ^ ((w : ℝ) / 8)
  have hw_nn : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hR_pos : 0 < R := by dsimp [R]; positivity
  -- Impose n ≡ r (mod M) by additive characters
  have hchar_reduce :
      ‖∑ p ∈ (Finset.Icc 1 N).filter (fun n => Nat.Prime n ∧ (n : ZMod M) = r),
          e ((a : ℝ) * P.eval (p : ℝ) / (D : ℝ))‖ ≤
        (M : ℝ)⁻¹ * ∑ j : ZMod M,
          ‖∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
              e ((a : ℝ) * P.eval (p : ℝ) / (D : ℝ) + ((j.val : ℝ) / (M : ℝ)) * (p : ℝ))‖ := by
    have hrewrite :
        (∑ p ∈ (Finset.Icc 1 N).filter (fun n => Nat.Prime n ∧ (n : ZMod M) = r),
            e ((a : ℝ) * P.eval (p : ℝ) / (D : ℝ))) =
          ((M : ℂ)⁻¹) * ∑ j : ZMod M, ZMod.stdAddChar (-j * r) *
            ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
              e ((a : ℝ) * P.eval (p : ℝ) / (D : ℝ) + ((j.val : ℝ) / (M : ℝ)) * (p : ℝ)) := by
      have h1 :
          (∑ p ∈ (Finset.Icc 1 N).filter (fun n => Nat.Prime n ∧ (n : ZMod M) = r),
              e ((a : ℝ) * P.eval (p : ℝ) / (D : ℝ))) =
            ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
              (if (p : ZMod M) = r then (1 : ℂ) else 0) *
                e ((a : ℝ) * P.eval (p : ℝ) / (D : ℝ)) := by
        rw [show (Finset.Icc 1 N).filter (fun n => Nat.Prime n ∧ (n : ZMod M) = r) =
            ((Finset.Icc 1 N).filter Nat.Prime).filter (fun n : ℕ => (n : ZMod M) = r) by
          ext n; simp [and_assoc]]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro p _
        split_ifs <;> simp
      rw [h1]
      simp_rw [residue_indicator_eq_fourier M _ r, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro p _
      have hadd : ZMod.stdAddChar (j * ((p : ZMod M) - r)) =
          ZMod.stdAddChar (-j * r) * e (((j.val : ℝ) / (M : ℝ)) * (p : ℝ)) := by
        rw [mul_sub, AddChar.map_sub_eq_div, div_eq_mul_inv,
          ← AddChar.map_neg_eq_inv, ← neg_mul, stdAddChar_mul_natCast_eq_e, mul_comm]
      rw [hadd, e_add]
      ring
    rw [hrewrite, norm_mul, norm_inv, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum; intro j _
    rw [norm_mul, show ‖ZMod.stdAddChar (-j * r)‖ = 1 by
      rw [stdAddChar_eq_e, norm_e], one_mul]
  -- Bound each frequency j : ZMod M uniformly
  let X₀ : ℕ := Nat.floor ((N : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))))
  have hX0_le : (X₀ : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))) :=
    Nat.floor_le (by positivity)
  have hX0_ge6 : 6 ≤ X₀ := Nat.le_floor hX0b
  have hX0_lt : (N : ℝ) / 2 * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))) ≤ (X₀ : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))))
    linarith
  let E_dyad : ℝ :=
    2 * Cminor * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) *
      R ^ (-GRH.polynomialMinorExponent g)
  let B_pref : ℝ := E_dyad + 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
  have hper_j (j : ZMod M) :
      ‖∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          e ((a : ℝ) * P.eval (p : ℝ) / (D : ℝ) + ((j.val : ℝ) / (M : ℝ)) * (p : ℝ))‖ ≤
        (N : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))) + B_pref / Real.log 2 := by
    let poly : Polynomial ℝ :=
      C ((a : ℝ) / (D : ℝ)) * P + C ((j.val : ℝ) / (M : ℝ)) * X
    have hpoly_deg : poly.natDegree ≤ g := by
      refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
      exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by omega)
    have hpoly_eval (n : ℕ) : poly.eval (n : ℝ) =
        (a : ℝ) * P.eval (n : ℝ) / (D : ℝ) + ((j.val : ℝ) / (M : ℝ)) * (n : ℝ) := by
      dsimp [poly]; simp only [eval_add, eval_mul, eval_C, eval_X]; ring
    let approx : ℚ := ((a * (A_P : ℤ) : ℤ) : ℚ) / (((g.factorial * D : ℕ) : ℤ) : ℚ)
    have hden_bds : D ≤ approx.den * A_P ∧ approx.den ≤ g.factorial * D := by
      have h := reduced_den_bounds hD hAP_ge1 (Nat.factorial_pos g) le_rfl hcop
      exact ⟨by simpa only [approx, mul_one] using h.1, by simpa only [approx, mul_one] using h.2⟩
    have hpoly_coeff : poly.coeff g = (approx : ℝ) := by
      dsimp [poly, approx]
      rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_of_ne_one (by omega : g ≠ 1), mul_zero,
        add_zero, show P.coeff g = P.leadingCoeff from rfl]
      push_cast; rw [hAP_real]
      have hfac : (g.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos g).ne'
      have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
      field_simp [hfac, hDR]
    have hden_gt_R : R < (approx.den : ℝ) := by
      have h1 : (D : ℝ) ≤ (approx.den : ℝ) * (A_P : ℝ) := by
        simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hden_bds.1
      have h2 : (2 : ℝ) ^ ((w : ℝ) / 2) ≤ (approx.den : ℝ) * (A_P : ℝ) := hDlow.trans h1
      have h3 : (A_P : ℝ) * R < (2 : ℝ) ^ ((w : ℝ) / 2) := by
        calc (A_P : ℝ) * R
            < (2 : ℝ) ^ (3 * (w : ℝ) / 8) * (2 : ℝ) ^ ((w : ℝ) / 8) :=
              mul_lt_mul_of_pos_right hRA hR_pos
          _ = (2 : ℝ) ^ ((w : ℝ) / 2) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      nlinarith
    have hD_le_pow : (D : ℝ) ≤ (q : ℝ) * (N : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ)) := by
      refine hDhigh.trans ?_
      rw [show L - (w : ℝ) + 1 = 1 + L + (-(w : ℝ)) by ring,
        Real.rpow_add (by exact_mod_cast (show 0 < q by omega)),
        Real.rpow_add (by exact_mod_cast (show 0 < q by omega)),
        Real.rpow_one, q_rpow_lltLength hq (by omega)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.rpow_neg (by exact_mod_cast (show 0 ≤ q by omega)),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hq) hw_nn)
    have hminor_of_scale (X : ℕ) (hXlow : (N : ℝ) / 4 * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))) ≤ (X : ℝ)) :
        ∀ (num : ℤ) (mod : ℕ), 1 ≤ mod → (mod : ℝ) ≤ R →
          R < |poly.coeff g - (num : ℝ) / (mod : ℝ)| * (X : ℝ) ^ g := by
      intro num mod hmod hmodR
      rw [hpoly_coeff]
      have hne : approx ≠ (num : ℚ) / (mod : ℚ) := by
        intro heq
        have hmul : approx.num * (mod : ℤ) = num * (approx.den : ℤ) := by
          have hq1 : (approx.num : ℚ) / (approx.den : ℚ) = (num : ℚ) / (mod : ℚ) := by
            simpa [Rat.num_div_den] using heq
          rw [div_eq_div_iff (by exact_mod_cast approx.den_pos.ne')
            (by exact_mod_cast (show mod ≠ 0 by omega))] at hq1
          exact_mod_cast hq1
        have hdvd : approx.den ∣ approx.num.natAbs * mod := by
          have := congrArg Int.natAbs hmul
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
          exact ⟨num.natAbs, by linarith⟩
        have hdvd' : approx.den ∣ mod := approx.reduced.symm.dvd_of_dvd_mul_left hdvd
        have hle : approx.den ≤ mod := Nat.le_of_dvd (by omega) hdvd'
        have : (approx.den : ℝ) ≤ R := (Nat.cast_le.mpr hle).trans hmodR
        linarith
      have hgap : 1 / ((approx.den : ℝ) * (mod : ℝ)) ≤ |(approx : ℝ) - (num : ℝ) / (mod : ℝ)| := by
        have hnum_ne : (approx.num * (mod : ℤ) - num * (approx.den : ℤ)) ≠ 0 := by
          intro hz
          apply hne
          rw [← Rat.num_div_den approx, div_eq_div_iff (by exact_mod_cast approx.den_pos.ne')
            (by exact_mod_cast (show mod ≠ 0 by omega))]
          have : approx.num * (mod : ℤ) = num * (approx.den : ℤ) := sub_eq_zero.mp hz
          exact_mod_cast this
        have h1 : (1 : ℝ) ≤ |((approx.num * (mod : ℤ) - num * (approx.den : ℤ) : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |approx.num * (mod : ℤ) - num * (approx.den : ℤ)| :=
            Int.one_le_abs hnum_ne
          have hR : (1 : ℝ) ≤ ((|approx.num * (mod : ℤ) - num * (approx.den : ℤ)| : ℤ) : ℝ) := by
            exact_mod_cast this
          simpa only [Int.cast_abs] using hR
        have hdpos : (0 : ℝ) < approx.den := by exact_mod_cast approx.den_pos
        have hmpos : (0 : ℝ) < mod := by exact_mod_cast hmod
        have hdiff_eq : (approx : ℝ) - (num : ℝ) / (mod : ℝ) =
            ((approx.num * (mod : ℤ) - num * (approx.den : ℤ) : ℤ) : ℝ) /
              ((approx.den : ℝ) * (mod : ℝ)) := by
          have hrat : (approx : ℝ) = (approx.num : ℝ) / (approx.den : ℝ) := Rat.cast_def approx
          rw [hrat]
          push_cast
          field_simp [hdpos.ne', hmpos.ne']
        rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hdpos hmpos)]
        exact div_le_div_of_nonneg_right h1 (mul_pos hdpos hmpos).le
      have hgapR : 1 / ((approx.den : ℝ) * R) ≤ |(approx : ℝ) - (num : ℝ) / (mod : ℝ)| :=
        (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left hmodR (by positivity))).trans hgap
      have hden_R2 : (approx.den : ℝ) * R ^ 2 < (X : ℝ) ^ g := by
        have hXg : (N : ℝ) ^ g / (4 : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ) / 16) ≤ (X : ℝ) ^ g := by
          calc _ = ((N : ℝ) / 4) ^ g * ((2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ)))) ^ g := by
                rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ)))),
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                congr 2; field_simp [hgR.ne']
            _ = ((N : ℝ) / 4 * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ)))) ^ g := (mul_pow _ _ _).symm
            _ ≤ (X : ℝ) ^ g := pow_le_pow_left₀ (by positivity) hXlow g
        have hden_ub : (approx.den : ℝ) * R ^ 2 ≤
            (g.factorial : ℝ) * (q : ℝ) * (N : ℝ) ^ g * (2 : ℝ) ^ (-(3 : ℝ) * (w : ℝ) / 4) := by
          have h1 : (approx.den : ℝ) ≤ (g.factorial : ℝ) * (D : ℝ) := by simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hden_bds.2
          have hR2eq : R ^ 2 = (2 : ℝ) ^ ((w : ℝ) / 4) := by
            dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; push_cast; ring
          rw [hR2eq]
          calc (approx.den : ℝ) * (2 : ℝ) ^ ((w : ℝ) / 4)
              ≤ (g.factorial : ℝ) * ((q : ℝ) * (N : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ))) *
                  (2 : ℝ) ^ ((w : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right
                  (h1.trans (mul_le_mul_of_nonneg_left hD_le_pow (by positivity))) (by positivity)
            _ = (g.factorial : ℝ) * (q : ℝ) * (N : ℝ) ^ g *
                  ((2 : ℝ) ^ (-(w : ℝ)) * (2 : ℝ) ^ ((w : ℝ) / 4)) := by ring
            _ = _ := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
        have hlt_pow : (g.factorial : ℝ) * (q : ℝ) * (4 : ℝ) ^ g *
            (2 : ℝ) ^ (-(3 : ℝ) * (w : ℝ) / 4) < (2 : ℝ) ^ (-(w : ℝ) / 16) := by
          have h1 : (2 : ℝ) ^ (-(3 : ℝ) * (w : ℝ) / 4) * (2 : ℝ) ^ (11 * (w : ℝ) / 16) =
              (2 : ℝ) ^ (-(w : ℝ) / 16) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
          calc (g.factorial : ℝ) * (q : ℝ) * (4 : ℝ) ^ g * (2 : ℝ) ^ (-(3 : ℝ) * (w : ℝ) / 4)
              < (2 : ℝ) ^ (11 * (w : ℝ) / 16) * (2 : ℝ) ^ (-(3 : ℝ) * (w : ℝ) / 4) :=
                mul_lt_mul_of_pos_right hDcoeff (by positivity)
            _ = (2 : ℝ) ^ (-(w : ℝ) / 16) := by rw [mul_comm, h1]
        calc (approx.den : ℝ) * R ^ 2
            ≤ (g.factorial : ℝ) * (q : ℝ) * (N : ℝ) ^ g * (2 : ℝ) ^ (-(3 : ℝ) * (w : ℝ) / 4) :=
              hden_ub
          _ = ((g.factorial : ℝ) * (q : ℝ) * (4 : ℝ) ^ g * (2 : ℝ) ^ (-(3 : ℝ) * (w : ℝ) / 4)) *
                ((N : ℝ) ^ g / (4 : ℝ) ^ g) := by
              field_simp [(by positivity : (0 : ℝ) < (4 : ℝ) ^ g)]
          _ < (2 : ℝ) ^ (-(w : ℝ) / 16) * ((N : ℝ) ^ g / (4 : ℝ) ^ g) :=
              mul_lt_mul_of_pos_right hlt_pow (by positivity)
          _ = (N : ℝ) ^ g / (4 : ℝ) ^ g * (2 : ℝ) ^ (-(w : ℝ) / 16) := by ring
          _ ≤ (X : ℝ) ^ g := hXg
      have hpos_dR : 0 < (approx.den : ℝ) * R := by positivity
      calc R < (X : ℝ) ^ g / ((approx.den : ℝ) * R) := by
            rw [lt_div_iff₀ hpos_dR]; nlinarith
        _ = (1 / ((approx.den : ℝ) * R)) * (X : ℝ) ^ g := by ring
        _ ≤ |(approx : ℝ) - (num : ℝ) / (mod : ℝ)| * (X : ℝ) ^ g :=
            mul_le_mul_of_nonneg_right hgapR (by positivity)
    -- Dyadic decomposition for von Mangoldt prefix sums on [X₀ + 1, m] for all m ≤ N
    have hmangoldt_prefix (m : ℕ) (hm : m ≤ N) :
        ‖∑ n ∈ Finset.Icc (X₀ + 1) m,
            (ArithmeticFunction.vonMangoldt n : ℂ) * e (poly.eval (n : ℝ))‖ ≤ E_dyad := by
      by_cases hmlt : m ≤ X₀
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]
        dsimp [E_dyad]; positivity
      let k0 : ℕ := Nat.log 2 (X₀ + 1)
      let k1 : ℕ := Nat.log 2 m
      have hk01 : k0 ≤ k1 := Nat.log_mono_right (by omega)
      have hpart : Finset.Icc (X₀ + 1) m =
          (Finset.Icc k0 k1).biUnion (fun k =>
            Finset.Icc (max (X₀ + 1) (2 ^ k)) (min m (2 * 2 ^ k - 1))) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_biUnion]
        constructor
        · intro ⟨hn1, hn2⟩
          refine ⟨Nat.log 2 n, ⟨Nat.log_mono_right hn1, Nat.log_mono_right hn2⟩, ?_, ?_⟩
          · exact max_le hn1 (Nat.pow_log_le_self 2 (by omega))
          · refine le_min hn2 ?_
            have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
            rw [pow_succ'] at this; omega
        · rintro ⟨k, _, hn1, hn2⟩
          exact ⟨(le_max_left _ _).trans hn1, hn2.trans (min_le_left _ _)⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Icc k0 k1 : Set ℕ)
          (fun k => Finset.Icc (max (X₀ + 1) (2 ^ k)) (min m (2 * 2 ^ k - 1))) := by
        intro k hk k' hk' hne
        apply Finset.disjoint_left.mpr
        intro n hn hn'
        simp only [Finset.mem_Icc] at hn hn'
        have h1 : 2 ^ k ≤ n := (le_max_right _ _).trans hn.1
        have h2 : n < 2 * 2 ^ k := by
          have := hn.2.trans (min_le_right _ _); have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num); omega
        have h1' : 2 ^ k' ≤ n := (le_max_right _ _).trans hn'.1
        have h2' : n < 2 * 2 ^ k' := by
          have := hn'.2.trans (min_le_right _ _); have : 1 ≤ 2 ^ k' := Nat.one_le_pow _ _ (by norm_num); omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 * 2 ^ k ≤ 2 ^ k' := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have : 2 * 2 ^ k' ≤ 2 ^ k := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      rw [hpart, Finset.sum_biUnion hdisj]
      calc _ ≤ ∑ k ∈ Finset.Icc k0 k1,
              ‖∑ n ∈ Finset.Icc (max (X₀ + 1) (2 ^ k)) (min m (2 * 2 ^ k - 1)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * e (poly.eval (n : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc k0 k1,
              Cminor * ((2 ^ k : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) *
                R ^ (-GRH.polynomialMinorExponent g) := by
            apply Finset.sum_le_sum; intro k hk
            have hk_ge : k0 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_le : k ≤ k1 := (Finset.mem_Icc.mp hk).2
            have h2k_ge : (X₀ + 1 : ℕ) < 2 * 2 ^ k := by
              have h1 : X₀ + 1 < 2 ^ (k0 + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (X₀ + 1)
              have h2 : 2 ^ (k0 + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              rw [pow_succ'] at h2; omega
            have h2k_ge3 : 3 ≤ 2 ^ k := by omega
            have h2k_leN : 2 ^ k ≤ N := (Nat.pow_log_le_self 2 (by omega)).trans hm |>
              fun h => (Nat.pow_le_pow_right (by norm_num) hk_le).trans h
            have h2k_low : (N : ℝ) / 4 * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))) ≤ ((2 ^ k : ℕ) : ℝ) := by
              have h1 : (X₀ : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
                have : X₀ ≤ 2 * 2 ^ k := by omega
                exact_mod_cast this
              rw [show (N : ℝ) / 4 * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))) =
                ((N : ℝ) / 2 * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ)))) / 2 by ring]
              linarith [hX0_lt, h1]
            have hlo : 2 ^ k ≤ max (X₀ + 1) (2 ^ k) := le_max_right _ _
            have hhi : min m (2 * 2 ^ k - 1) < 2 * 2 ^ k :=
              (min_le_right _ _).trans_lt (by have := Nat.one_le_pow k 2 (by norm_num); omega)
            have hcore := GRH.higher_minor_core_polynomial g hg h2k_ge3 hR2 poly hpoly_deg
              (hminor_of_scale (2 ^ k) h2k_low) (max (X₀ + 1) (2 ^ k)) (min m (2 * 2 ^ k - 1))
              hlo hhi .vonMangoldt (Or.inr rfl)
            have hlog_mono : Real.log (2 * ((2 ^ k : ℕ) : ℝ)) ^ (4 * g ^ 2 + 8) ≤
                Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) := by
              apply pow_le_pow_left₀
              · apply Real.log_nonneg
                have h3k : (3 : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast h2k_ge3
                linarith
              · exact Real.log_le_log (by positivity) (by
                  have hkN : ((2 ^ k : ℕ) : ℝ) ≤ N := by exact_mod_cast h2k_leN
                  linarith)
            refine hcore.trans ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_mono (by positivity))
              (by positivity)
        _ = Cminor * (∑ k ∈ Finset.Icc k0 k1, ((2 ^ k : ℕ) : ℝ)) *
              Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) * R ^ (-GRH.polynomialMinorExponent g) := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        _ ≤ E_dyad := by
            have hgeo : (∑ k ∈ Finset.Icc k0 k1, ((2 ^ k : ℕ) : ℝ)) ≤ 2 * (N : ℝ) := by
              have hsub : Finset.Icc k0 k1 ⊆ Finset.range (k1 + 1) := by
                intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
              calc ∑ k ∈ Finset.Icc k0 k1, ((2 ^ k : ℕ) : ℝ)
                  ≤ ∑ k ∈ Finset.range (k1 + 1), (2 : ℝ) ^ k := by
                    simpa [Nat.cast_pow] using Finset.sum_le_sum_of_subset_of_nonneg hsub
                      (fun _ _ _ => by positivity)
                _ = (2 : ℝ) ^ (k1 + 1) - 1 := by
                    have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (k1 + 1); linarith
                _ ≤ 2 * ((2 ^ k1 : ℕ) : ℝ) := by
                    rw [pow_succ' (2 : ℝ) k1, Nat.cast_pow]; push_cast; linarith
                _ ≤ 2 * (N : ℝ) := by
                    have : 2 ^ k1 ≤ N := (Nat.pow_log_le_self 2 (by omega)).trans hm
                    have : ((2 ^ k1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
                    linarith
            dsimp [E_dyad]
            calc Cminor * (∑ k ∈ Finset.Icc k0 k1, ((2 ^ k : ℕ) : ℝ)) *
                    Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) * R ^ (-GRH.polynomialMinorExponent g)
                ≤ Cminor * (2 * (N : ℝ)) *
                    Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) * R ^ (-GRH.polynomialMinorExponent g) := by
                  gcongr
              _ = _ := by ring
    -- Convert von Mangoldt prefix bound to prime log prefix bound
    let fseq : ℕ → ℂ := fun n => if X₀ < n ∧ Nat.Prime n then
        (Real.log (n : ℝ) : ℂ) * e (poly.eval (n : ℝ)) else 0
    have hpref : Arithmetic.PrefixSumBound fseq (N + 1) B_pref := by
      intro m hm
      have hmle : m ≤ N + 1 := hm
      let Mtop := min (m - 1) N
      by_cases hle : Mtop ≤ X₀
      · have hleft : ∑ n ∈ Finset.range m, fseq n = 0 := by
          apply Finset.sum_eq_zero; intro n hn
          have : ¬ (X₀ < n) := by have := Finset.mem_range.mp hn; omega
          simp [fseq, this]
        rw [hleft, norm_zero]; dsimp [B_pref, E_dyad]; positivity
      · push Not at hle
        have hsum_eq : (∑ n ∈ Finset.range m, fseq n) =
            primeLogSum (fun n => e (poly.eval (n : ℝ))) Mtop -
            primeLogSum (fun n => e (poly.eval (n : ℝ))) X₀ := by
          have h1 : (Finset.range m).filter (fun n => X₀ < n ∧ Nat.Prime n) =
              ((Finset.Icc 1 Mtop).filter Nat.Prime) \ ((Finset.Icc 1 X₀).filter Nat.Prime) := by
            ext n
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Finset.mem_Icc]
            constructor
            · rintro ⟨hn, hgt, hp⟩
              refine ⟨⟨⟨by omega, by dsimp [Mtop]; omega⟩, hp⟩, ?_⟩
              rintro ⟨⟨_, hleX⟩, _⟩; omega
            · rintro ⟨⟨⟨_, hleM⟩, hp⟩, hnot⟩
              refine ⟨by dsimp [Mtop] at hleM; omega, ?_, hp⟩
              by_contra hleX
              exact hnot ⟨⟨by omega, by omega⟩, hp⟩
          rw [show (∑ n ∈ Finset.range m, fseq n) =
              ∑ n ∈ (Finset.range m).filter (fun n => X₀ < n ∧ Nat.Prime n),
                (Real.log (n : ℝ) : ℂ) * e (poly.eval (n : ℝ)) by
            rw [Finset.sum_filter]]
          rw [h1]
          have hsub : (Finset.Icc 1 X₀).filter Nat.Prime ⊆ (Finset.Icc 1 Mtop).filter Nat.Prime :=
            Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hle.le)
          rw [Finset.sum_sdiff_eq_sub hsub]
          rfl
        rw [hsum_eq]
        have hmang_diff : mangoldtSum (fun n => e (poly.eval (n : ℝ))) Mtop -
            mangoldtSum (fun n => e (poly.eval (n : ℝ))) X₀ =
            ∑ n ∈ Finset.Icc (X₀ + 1) Mtop,
              (ArithmeticFunction.vonMangoldt n : ℂ) * e (poly.eval (n : ℝ)) := by
          unfold mangoldtSum
          have hsub : Finset.Icc 1 X₀ ⊆ Finset.Icc 1 Mtop := Finset.Icc_subset_Icc_right hle.le
          have hsdiff : Finset.Icc 1 Mtop \ Finset.Icc 1 X₀ = Finset.Icc (X₀ + 1) Mtop := by
            ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
          rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
        have hrewrite :
            primeLogSum (fun n => e (poly.eval (n : ℝ))) Mtop -
            primeLogSum (fun n => e (poly.eval (n : ℝ))) X₀ =
            (mangoldtSum (fun n => e (poly.eval (n : ℝ))) Mtop -
              mangoldtSum (fun n => e (poly.eval (n : ℝ))) X₀) -
            (mangoldtSum (fun n => e (poly.eval (n : ℝ))) Mtop -
              primeLogSum (fun n => e (poly.eval (n : ℝ))) Mtop) +
            (mangoldtSum (fun n => e (poly.eval (n : ℝ))) X₀ -
              primeLogSum (fun n => e (poly.eval (n : ℝ))) X₀) := by ring
        rw [hrewrite, hmang_diff]
        have hb1 := hmangoldt_prefix Mtop (min_le_right _ _)
        have hb2 := higherPrimePowers_error (fun n => e (poly.eval (n : ℝ))) Mtop (by omega)
          (fun _ => (norm_e _).le)
        have hb3 := higherPrimePowers_error (fun n => e (poly.eval (n : ℝ))) X₀ (by omega)
          (fun _ => (norm_e _).le)
        have hsqM : Real.sqrt (Mtop : ℝ) * Real.log (Mtop : ℝ) ≤
            Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
          apply mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast min_le_right (m - 1) N))
            (Real.log_le_log (by exact_mod_cast (show 0 < Mtop by omega))
              (by exact_mod_cast min_le_right (m - 1) N))
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Mtop by omega))) (Real.sqrt_nonneg _)
        have hsqX : Real.sqrt (X₀ : ℝ) * Real.log (X₀ : ℝ) ≤
            Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
          have hX0N : X₀ ≤ N := by omega
          apply mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hX0N))
            (Real.log_le_log (by exact_mod_cast (show 0 < X₀ by omega)) (by exact_mod_cast hX0N))
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X₀ by omega))) (Real.sqrt_nonneg _)
        calc _ ≤ ‖∑ n ∈ Finset.Icc (X₀ + 1) Mtop,
                (ArithmeticFunction.vonMangoldt n : ℂ) * e (poly.eval (n : ℝ))‖ +
              ‖mangoldtSum (fun n => e (poly.eval (n : ℝ))) Mtop -
                primeLogSum (fun n => e (poly.eval (n : ℝ))) Mtop‖ +
              ‖mangoldtSum (fun n => e (poly.eval (n : ℝ))) X₀ -
                primeLogSum (fun n => e (poly.eval (n : ℝ))) X₀‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ E_dyad + 2 * Real.sqrt (Mtop : ℝ) * Real.log (Mtop : ℝ) +
                2 * Real.sqrt (X₀ : ℝ) * Real.log (X₀ : ℝ) := add_le_add (add_le_add hb1 hb2) hb3
          _ ≤ B_pref := by dsimp [B_pref]; linarith
    -- Abel partial summation with weight n ↦ (log (max 2 n))⁻¹
    let wt : ℕ → ℝ := fun n => (Real.log (max 2 n : ℝ))⁻¹
    have hwt_anti : Antitone wt := by
      intro x y hxy
      apply inv_anti₀ (Real.log_pos (by exact_mod_cast (show 1 < max 2 x by omega)))
      exact Real.log_le_log (by exact_mod_cast (show 0 < max 2 x by omega))
        (by exact_mod_cast max_le_max_left 2 hxy)
    have hwt_nn : 0 ≤ wt (N + 1 - 1) := by
      dsimp [wt]; exact inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 N by omega)))
    have habel := Arithmetic.weighted_sum_le_of_antitone wt fseq (N + 1) B_pref
      (by dsimp [B_pref, E_dyad]; positivity) hpref hwt_anti hwt_nn
    have hwt0 : wt 0 = (Real.log 2)⁻¹ := by simp [wt]
    rw [hwt0, ← div_eq_mul_inv] at habel
    have htail_eq :
        (∑ p ∈ (Finset.Icc (X₀ + 1) N).filter Nat.Prime, e (poly.eval (p : ℝ))) =
          ∑ n ∈ Finset.range (N + 1), wt n • fseq n := by
      have hfilt : (Finset.range (N + 1)).filter (fun n => X₀ < n ∧ Nat.Prime n) =
          (Finset.Icc (X₀ + 1) N).filter Nat.Prime := by
        ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor <;> rintro ⟨h1, h2⟩
        · exact ⟨⟨by omega, by omega⟩, h2.2⟩
        · exact ⟨by omega, by omega, h2⟩
      rw [← hfilt, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro n _
      by_cases h : X₀ < n ∧ Nat.Prime n
      · rw [if_pos h]
        dsimp [fseq, wt]
        rw [if_pos h]
        have hmax : max (2 : ℝ) (n : ℝ) = (n : ℝ) := max_eq_right (by exact_mod_cast h.2.two_le)
        rw [hmax]
        have hlogp : Real.log (n : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast h.2.one_lt)).ne'
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hlogp, Complex.ofReal_one, one_mul]
      · simp [fseq, h]
    have hsplit_p :
        (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, e (poly.eval (p : ℝ))) =
          (∑ p ∈ (Finset.Icc 1 X₀).filter Nat.Prime, e (poly.eval (p : ℝ))) +
          (∑ p ∈ (Finset.Icc (X₀ + 1) N).filter Nat.Prime, e (poly.eval (p : ℝ))) := by
      have hunion : (Finset.Icc 1 N).filter Nat.Prime =
          (Finset.Icc 1 X₀).filter Nat.Prime ∪ (Finset.Icc (X₀ + 1) N).filter Nat.Prime := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
        have hX0N : X₀ ≤ N := by
          exact Nat.floor_le_of_le (by
            calc (N : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ)))
                ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left
                    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw_nn) (by positivity)))
                    hNpos.le
              _ = (N : ℝ) := mul_one _)
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          rcases le_or_gt n X₀ with hleX | hgtX
          · exact Or.inl ⟨⟨h1, hleX⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
      rw [hunion, Finset.sum_union]
      apply Finset.disjoint_left.mpr; intro n h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
    have hhead : ‖∑ p ∈ (Finset.Icc 1 X₀).filter Nat.Prime, e (poly.eval (p : ℝ))‖ ≤
        (N : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))) := by
      calc _ ≤ ∑ p ∈ (Finset.Icc 1 X₀).filter Nat.Prime, ‖e (poly.eval (p : ℝ))‖ := norm_sum_le _ _
        _ = (((Finset.Icc 1 X₀).filter Nat.Prime).card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 X₀).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ = (X₀ : ℝ) := by simp
        _ ≤ _ := hX0_le
    simp_rw [← hpoly_eval]
    rw [hsplit_p]
    exact (norm_add_le _ _).trans (add_le_add hhead (htail_eq ▸ habel))
  -- Combine over j : ZMod M and compare with primeCount N
  have hsum_bound :
      ‖∑ p ∈ (Finset.Icc 1 N).filter (fun n => Nat.Prime n ∧ (n : ZMod M) = r),
          e ((a : ℝ) * P.eval (p : ℝ) / (D : ℝ))‖ ≤
        (N : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))) + B_pref / Real.log 2 := by
    calc _ ≤ (M : ℝ)⁻¹ * ∑ _j : ZMod M,
            ((N : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))) + B_pref / Real.log 2) :=
          hchar_reduce.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => hper_j j) (by positivity))
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          field_simp [(by exact_mod_cast (show M ≠ 0 by omega) : (M : ℝ) ≠ 0)]
  have hR_pow_le : R ^ (-GRH.polynomialMinorExponent g) ≤ (2 : ℝ) ^ (-2 * α * (w : ℝ)) := by
    dsimp [R]; rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hα : α ≤ GRH.polynomialMinorExponent g / 16 := min_le_right _ _
    have h1 : 2 * α ≤ GRH.polynomialMinorExponent g / 8 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hw_nn
    linarith
  have h2pow_le : (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))) ≤ (2 : ℝ) ^ (-2 * α * (w : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hα : α ≤ 1 / (32 * (g : ℝ)) := min_le_left _ _
    have h1 : 2 * α ≤ 1 / (16 * (g : ℝ)) := by
      have : 2 * (1 / (32 * (g : ℝ))) = 1 / (16 * (g : ℝ)) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hw_nn
    have heq : (1 / (16 * (g : ℝ))) * (w : ℝ) = (w : ℝ) / (16 * (g : ℝ)) := by ring
    rw [neg_div]; linarith
  have hB_le : B_pref ≤ (2 * Cminor + 4) * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) *
      (2 : ℝ) ^ (-2 * α * (w : ℝ)) := by
    dsimp [B_pref, E_dyad]
    have hlog_pow1 : 1 ≤ Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) := one_le_pow₀ hlog2N_ge1
    calc 2 * Cminor * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) *
            R ^ (-GRH.polynomialMinorExponent g) + 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
        ≤ 2 * Cminor * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) *
            (2 : ℝ) ^ (-2 * α * (w : ℝ)) +
          4 * (N : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hR_pow_le (by positivity)) ?_
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ 2 * Cminor * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) *
            (2 : ℝ) ^ (-2 * α * (w : ℝ)) +
          4 * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) *
            (2 : ℝ) ^ (-2 * α * (w : ℝ)) := by
          apply add_le_add le_rfl
          have h1 := mul_le_mul_of_nonneg_left h2pow_le (show 0 ≤ 4 * (N : ℝ) by positivity)
          have h2 := le_mul_of_one_le_right (show 0 ≤ 4 * (N : ℝ) * (2 : ℝ) ^ (-2 * α * (w : ℝ)) by positivity) hlog_pow1
          linarith
      _ = _ := by ring
  have hprime_lb : (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) ≤ (primeCount N : ℝ) :=
    Arithmetic.primeCount_lower N hN3
  have hN_le_prime : (N : ℝ) ≤ (3 / Real.log 2) * (primeCount N : ℝ) * Real.log (2 * (N : ℝ)) := by
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log hNpos (by linarith)
    have h1 := (div_le_iff₀ hlogN_pos).mp hprime_lb
    have h2 : (N : ℝ) ≤ (3 / Real.log 2) * (primeCount N : ℝ) * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 / Real.log 2 by positivity)
      convert this using 1 <;> field_simp [hlog2.ne']
    exact h2.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  have hlog_pow1 : 1 ≤ Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) := one_le_pow₀ hlog2N_ge1
  calc _ ≤ (N : ℝ) * (2 : ℝ) ^ (-(w : ℝ) / (16 * (g : ℝ))) + B_pref / Real.log 2 := hsum_bound
    _ ≤ (N : ℝ) * Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) * (2 : ℝ) ^ (-2 * α * (w : ℝ)) +
        ((2 * Cminor + 4) / Real.log 2) * (N : ℝ) *
          Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) * (2 : ℝ) ^ (-2 * α * (w : ℝ)) := by
        apply add_le_add
        · have h1 := mul_le_mul_of_nonneg_left h2pow_le hNpos.le
          have h2 := le_mul_of_one_le_right (show 0 ≤ (N : ℝ) * (2 : ℝ) ^ (-2 * α * (w : ℝ)) by positivity) hlog_pow1
          linarith
        · calc B_pref / Real.log 2
              ≤ ((2 * Cminor + 4) * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) *
                  (2 : ℝ) ^ (-2 * α * (w : ℝ))) / Real.log 2 :=
                div_le_div_of_nonneg_right hB_le hlog2.le
            _ = _ := by ring
    _ = (1 + (2 * Cminor + 4) / Real.log 2) * (N : ℝ) *
          Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) * (2 : ℝ) ^ (-2 * α * (w : ℝ)) := by ring
    _ ≤ (1 + (2 * Cminor + 4) / Real.log 2) *
          ((3 / Real.log 2) * (primeCount N : ℝ) * Real.log (2 * (N : ℝ))) *
          Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 8) * (2 : ℝ) ^ (-2 * α * (w : ℝ)) := by
        gcongr
    _ = (primeCount N : ℝ) *
          (((3 / Real.log 2) * (1 + (2 * Cminor + 4) / Real.log 2)) *
            Real.log (2 * (N : ℝ)) ^ (4 * g ^ 2 + 9)) *
          (2 : ℝ) ^ (-2 * α * (w : ℝ)) := by
        rw [show 4 * g ^ 2 + 9 = (4 * g ^ 2 + 8) + 1 by omega, pow_succ]; ring
    _ ≤ (primeCount N : ℝ) * Real.exp (Real.log 2 * α * (w : ℝ)) *
          (2 : ℝ) ^ (-2 * α * (w : ℝ)) := by
        gcongr
    _ = (primeCount N : ℝ) * Real.exp (-c₁ * (w : ℝ)) := by
        rw [mul_assoc, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
        congr 2; dsimp [c₁, α]; ring

/-- Paper: `b:local-limit-rational-modes` (`appendices/integer-laws.tex`). Combined normalized
rational-mode bound for both `primeStarts = false` (`h = 1`) and `primeStarts = true`
(`h = 1_prime`), uniformly in `r : ZMod M` and all reduced fractions `a / D` with
`2^(w/2) ≤ D ≤ q^(L - w + 1)`. Omitting finitely many negative initial values is included via
`originalLocalLimitWeight`. -/
theorem rational_mode_bound {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    (hg : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (hInt : IsIntValuedOnNat P)
    (d M : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M) (hdM : d ∣ M) (aProg : ℤ) (primeStarts : Bool) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N : ℕ in atTop,
        ∀ (r : ZMod M) (a : ℤ) (D : ℕ), 1 ≤ D → Nat.Coprime a.natAbs D →
          (2 : ℝ) ^ ((lltWidth q P.natDegree N : ℝ) / 2) ≤ (D : ℝ) →
          (D : ℝ) ≤ (q : ℝ) ^ (lltLength q P.natDegree N - (lltWidth q P.natDegree N : ℝ) + 1) →
          ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              (originalLocalLimitWeight P N primeStarts d aProg n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))‖ ≤
            2 * Real.exp (-c * (lltWidth q P.natDegree N : ℝ)) := by
  let g := P.natDegree
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₀ : ℝ := Real.log 2 / (16 * (g : ℝ) * (2 : ℝ) ^ (g - 1))
  let c₁ : ℝ := Real.log 2 * min (1 / (32 * (g : ℝ))) (GRH.polynomialMinorExponent g / 16)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]; have : 0 < GRH.polynomialMinorExponent g := by
      unfold GRH.polynomialMinorExponent; positivity
    positivity
  let c : ℝ := min c₀ c₁
  have hc_pos : 0 < c := lt_min hc₀_pos hc₁_pos
  obtain ⟨start, hstart⟩ :=
    (Targets.AdmissibleInput.polynomial P hg hlead).eventually_nonnegative
  have hstart_ev : ∀ᶠ N : ℕ in atTop,
      (start : ℝ) ≤ (mainBaseline N primeStarts : ℝ) * Real.exp (-c * (lltWidth q g N : ℝ)) := by
    have hNbig := eventually_width_le_eps_log (g := g) hq (by omega)
      (show 0 < 1 / (8 * c) by positivity)
    let Nst : ℕ := max 4096 (max start (Nat.ceil ((3 * (start : ℝ) / Real.log 2) ^ 2)))
    filter_upwards [hNbig, eventually_ge_atTop Nst] with N hwidth hN3
    have hNge4096 : 4096 ≤ N := (le_max_left _ _).trans hN3
    have hNge3 : 3 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hexp_le : Real.exp (c * (lltWidth q g N : ℝ)) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hNpos]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hwidth hc_pos.le
      calc c * (lltWidth q g N : ℝ) ≤ c * (1 / (8 * c) * Real.log (N : ℝ)) := this
        _ = Real.log (N : ℝ) * (1 / 8) := by field_simp [hc_pos.ne']
    have hbase_lb : (Real.log 2 / 3) * (N : ℝ) / Real.log (N : ℝ) ≤
        (mainBaseline N primeStarts : ℝ) := by
      cases primeStarts with
      | false =>
        simp only [mainBaseline, Bool.false_eq_true, ite_false]
        have hlog1 : 1 ≤ Real.log (N : ℝ) := by
          have : Real.exp 1 ≤ (N : ℝ) := by
            have : (3 : ℝ) ≤ N := by exact_mod_cast hNge3
            have he3 : Real.exp 1 ≤ 3 :=
              (Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by omega)).trans
                (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
            linarith
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
        have hlog2_lt : Real.log 2 / 3 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (div_le_self (by positivity) hlog1).trans
          (mul_le_of_le_one_left hNpos.le hlog2_lt)
      | true =>
        simp only [mainBaseline, ite_true]
        exact Arithmetic.primeCount_lower N hNge3
    have hN_log : Real.log (N : ℝ) * Real.exp (c * (lltWidth q g N : ℝ)) ≤
        (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h8_le : (8 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have h4096 : ((8 : ℝ) ^ (4 : ℕ)) ≤ (N : ℝ) := by
          have : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge4096
          norm_num at *; linarith
        have hr := Real.rpow_le_rpow (by positivity) h4096 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)] at hr
        norm_num at hr; exact hr
      have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ (3 / 8 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (1 / 8))
        rw [Real.log_rpow hNpos] at h
        calc Real.log (N : ℝ) ≤ 8 * (N : ℝ) ^ (1 / 8 : ℝ) := by linarith
          _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right h8_le (by positivity)
          _ = (N : ℝ) ^ (3 / 8 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      calc _ ≤ (N : ℝ) ^ (3 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul hlog_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    have hstart_le : (start : ℝ) ≤ (Real.log 2 / 3) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hceil : (3 * (start : ℝ) / Real.log 2) ^ 2 ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by
          exact_mod_cast ((le_max_right start _).trans (le_max_right 4096 _)).trans hN3)
      have hsqrt : 3 * (start : ℝ) / Real.log 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.le_sqrt (by positivity) hNpos.le).mpr hceil
      have := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ Real.log 2 / 3 by positivity)
      convert this using 1
      field_simp [hlog2.ne']
    have hprod : (start : ℝ) * Real.exp (c * (lltWidth q g N : ℝ)) ≤
        (mainBaseline N primeStarts : ℝ) := by
      refine le_trans ?_ hbase_lb
      rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))]
      have h1 : (start : ℝ) * (Real.log (N : ℝ) * Real.exp (c * (lltWidth q g N : ℝ))) ≤
          (Real.log 2 / 3) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        calc _ ≤ (start : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hN_log (Nat.cast_nonneg start)
          _ ≤ ((Real.log 2 / 3) * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hstart_le (by positivity)
          _ = _ := by ring
      have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      rw [hsq] at h1
      linarith
    rwa [show -c * (lltWidth q g N : ℝ) = -(c * (lltWidth q g N : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have hmod_const (r : ZMod M) (n : ℕ) (hn : (n : ZMod M) = r) :
      Int.ModEq (d : ℤ) (n : ℤ) aProg ↔ Int.ModEq (d : ℤ) (r.val : ℤ) aProg := by
    have hMne : NeZero M := ⟨by omega⟩
    have hn_mod : Int.ModEq (M : ℤ) (n : ℤ) (r.val : ℤ) := by
      rw [Int.modEq_iff_dvd]
      have h1 : ((r.val - (n : ℤ) : ℤ) : ZMod M) = 0 := by
        push_cast; simp [hn]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp h1
    have hd_mod : Int.ModEq (d : ℤ) (n : ℤ) (r.val : ℤ) :=
      hn_mod.of_dvd (by exact_mod_cast hdM)
    exact ⟨fun h => hd_mod.symm.trans h, fun h => hd_mod.trans h⟩
  have hsum_drop_prefix (N : ℕ) (r : ZMod M) (a : ℤ) (D : ℕ)
      (hprog : Int.ModEq (d : ℤ) (r.val : ℤ) aProg) :
      ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          (originalLocalLimitRawWeight P primeStarts d aProg n : ℂ) *
            e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))) -
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          ((mainSamplingWeight primeStarts).value n : ℂ) *
            e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ)))‖ ≤ (start : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
            ‖((originalLocalLimitRawWeight P primeStarts d aProg n : ℂ) -
              ((mainSamplingWeight primeStarts).value n : ℂ)) *
              e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))‖ := by
          refine (norm_sum_le _ _).trans_eq ?_
          apply Finset.sum_congr rfl; intro n _; ring_nf
      _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
            if n < start then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum; intro n hn
          have hnmod : (n : ZMod M) = r := (Finset.mem_filter.mp hn).2
          have hpm : Int.ModEq (d : ℤ) (n : ℤ) aProg := (hmod_const r n hnmod).mpr hprog
          rw [norm_mul, norm_e, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          unfold originalLocalLimitRawWeight
          by_cases hlt : n < start
          · rw [if_pos hlt]
            have hval : 0 ≤ (mainSamplingWeight primeStarts).value n ∧
                (mainSamplingWeight primeStarts).value n ≤ 1 := by
              cases primeStarts <;>
                simp only [mainSamplingWeight, Bool.false_eq_true, ite_false, ite_true,
                  ArithmeticWeight.value] <;> split_ifs <;> norm_num
            split_ifs <;> simp [abs_of_nonneg hval.1, hval.2]
          · rw [if_neg hlt]
            have hnn : Targets.nonnegativeArgument P.eval n := hstart n (by omega)
            rw [if_pos ⟨hpm, hnn⟩, sub_self, abs_zero]
      _ ≤ ∑ n ∈ Finset.range start, (1 : ℝ) := by
          rw [show (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              if n < start then (1 : ℝ) else 0) =
              (((Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r)).filter (fun n => n < start)).card by
            simp [Finset.sum_boole]]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          have hsub : ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r)).filter (fun n => n < start) ⊆
              Finset.range start := fun n hn => by
            simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; exact hn.2
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range start)
      _ = (start : ℝ) := by simp
  refine ⟨c, hc_pos, ?_⟩
  cases primeStarts with
  | false =>
    filter_upwards [rational_mode_unit_bound hq P hg hlead hInt M hM, hstart_ev,
      eventually_ge_atTop 3] with N hunit hst hN3
    intro r a D hD hcop hDlow hDhigh
    have hbasePos : (0 : ℝ) < (mainBaseline N false : ℝ) := by
      simp only [mainBaseline, Bool.false_eq_true, ite_false]; exact_mod_cast (show 0 < N by omega)
    have hfactor :
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
            (originalLocalLimitWeight P N false d aProg n : ℂ) *
              e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))) =
          ((mainBaseline N false : ℝ) : ℂ)⁻¹ *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              (originalLocalLimitRawWeight P false d aProg n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
      simp only [originalLocalLimitWeight, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast, mul_assoc]
    rw [hfactor, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbasePos]
    by_cases hprog : Int.ModEq (d : ℤ) (r.val : ℤ) aProg
    · have hdrop := hsum_drop_prefix N r a D hprog
      have hmain_eq :
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              ((mainSamplingWeight false).value n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))) =
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ)) := by
        apply Finset.sum_congr rfl; intro n hn
        have hn1 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
        simp [mainSamplingWeight, ArithmeticWeight.value, hn1]
      have hraw_le :
          ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              (originalLocalLimitRawWeight P false d aProg n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))‖ ≤
            (start : ℝ) + (N : ℝ) * Real.exp (-c * (lltWidth q g N : ℝ)) := by
        have htri := norm_add_le
          ((∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              (originalLocalLimitRawWeight P false d aProg n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))) -
           (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              ((mainSamplingWeight false).value n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))))
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              ((mainSamplingWeight false).value n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ)))
        simp only [sub_add_cancel] at htri
        refine htri.trans (add_le_add hdrop ?_)
        rw [hmain_eq]
        refine (hunit r a D hD hcop hDlow hDhigh).trans ?_
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
        exact Real.exp_le_exp.mpr (by nlinarith [min_le_left c₀ c₁, (Nat.cast_nonneg (lltWidth q g N) : (0 : ℝ) ≤ _)])
      have hbase_eq : (mainBaseline N false : ℝ) = (N : ℝ) := by simp [mainBaseline]
      calc (mainBaseline N false : ℝ)⁻¹ * _
          ≤ (mainBaseline N false : ℝ)⁻¹ *
              ((mainBaseline N false : ℝ) * Real.exp (-c * (lltWidth q g N : ℝ)) +
               (mainBaseline N false : ℝ) * Real.exp (-c * (lltWidth q g N : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact hraw_le.trans (add_le_add hst (by rw [hbase_eq]))
        _ = 2 * Real.exp (-c * (lltWidth q g N : ℝ)) := by field_simp [hbasePos.ne']; ring
    · have hzero : (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          (originalLocalLimitRawWeight P false d aProg n : ℂ) *
            e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))) = 0 := by
        apply Finset.sum_eq_zero; intro n hn
        have hnot : ¬ Int.ModEq (d : ℤ) (n : ℤ) aProg :=
          fun h => hprog ((hmod_const r n (Finset.mem_filter.mp hn).2).mp h)
        simp [originalLocalLimitRawWeight, hnot]
      rw [hzero, norm_zero, mul_zero]; positivity
  | true =>
    filter_upwards [rational_mode_prime_bound hq P hg hlead hInt M hM, hstart_ev,
      eventually_ge_atTop 3] with N hprime hst hN3
    intro r a D hD hcop hDlow hDhigh
    have hbasePos : (0 : ℝ) < (mainBaseline N true : ℝ) := by
      simp only [mainBaseline, ite_true]
      have hlb := Arithmetic.primeCount_lower N hN3
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      exact lt_of_lt_of_le (by positivity) hlb
    have hfactor :
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
            (originalLocalLimitWeight P N true d aProg n : ℂ) *
              e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))) =
          ((mainBaseline N true : ℝ) : ℂ)⁻¹ *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              (originalLocalLimitRawWeight P true d aProg n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
      simp only [originalLocalLimitWeight, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast, mul_assoc]
    rw [hfactor, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbasePos]
    by_cases hprog : Int.ModEq (d : ℤ) (r.val : ℤ) aProg
    · have hdrop := hsum_drop_prefix N r a D hprog
      have hmain_eq :
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              ((mainSamplingWeight true).value n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))) =
            ∑ p ∈ (Finset.Icc 1 N).filter (fun n => Nat.Prime n ∧ (n : ZMod M) = r),
              e ((a : ℝ) * P.eval (p : ℝ) / (D : ℝ)) := by
        rw [show (Finset.Icc 1 N).filter (fun n => Nat.Prime n ∧ (n : ZMod M) = r) =
            ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r)).filter Nat.Prime by
          ext n; simp [and_comm, and_assoc]]
        conv_rhs => rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro n _
        simp only [mainSamplingWeight, ite_true, ArithmeticWeight.value]
        split_ifs <;> simp
      have hraw_le :
          ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              (originalLocalLimitRawWeight P true d aProg n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))‖ ≤
            (start : ℝ) + (primeCount N : ℝ) * Real.exp (-c * (lltWidth q g N : ℝ)) := by
        have htri := norm_add_le
          ((∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              (originalLocalLimitRawWeight P true d aProg n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))) -
           (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              ((mainSamplingWeight true).value n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))))
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
              ((mainSamplingWeight true).value n : ℂ) *
                e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ)))
        simp only [sub_add_cancel] at htri
        refine htri.trans (add_le_add hdrop ?_)
        rw [hmain_eq]
        refine (hprime r a D hD hcop hDlow hDhigh).trans ?_
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Real.exp_le_exp.mpr (by nlinarith [min_le_right c₀ c₁, (Nat.cast_nonneg (lltWidth q g N) : (0 : ℝ) ≤ _)])
      have hbase_eq : (mainBaseline N true : ℝ) = (primeCount N : ℝ) := by simp [mainBaseline]
      calc (mainBaseline N true : ℝ)⁻¹ * _
          ≤ (mainBaseline N true : ℝ)⁻¹ *
              ((mainBaseline N true : ℝ) * Real.exp (-c * (lltWidth q g N : ℝ)) +
               (mainBaseline N true : ℝ) * Real.exp (-c * (lltWidth q g N : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact hraw_le.trans (add_le_add hst (by rw [hbase_eq]))
        _ = 2 * Real.exp (-c * (lltWidth q g N : ℝ)) := by field_simp [hbasePos.ne']; ring
    · have hzero : (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          (originalLocalLimitRawWeight P true d aProg n : ℂ) *
            e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))) = 0 := by
        apply Finset.sum_eq_zero; intro n hn
        have hnot : ¬ Int.ModEq (d : ℤ) (n : ℤ) aProg :=
          fun h => hprog ((hmod_const r n (Finset.mem_filter.mp hn).2).mp h)
        simp [originalLocalLimitRawWeight, hnot]
      rw [hzero, norm_zero, mul_zero]; positivity

end

end GelfondSarnak.LocalLimit

