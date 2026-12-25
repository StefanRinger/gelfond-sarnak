import GelfondSarnak.PisotResidues.ResOrbOstCore
import GelfondSarnak.PisotResidues.OstFull
import GelfondSarnak.PisotNumeration.COstXMain
import GelfondSarnak.PisotNumeration.COstRNonres
import GelfondSarnak.Unconditional.GRHProved

/-!
# Theorem `c:residue-orbits`, Ostrowski branch: the power bound for one character

Paper, proof of Theorem `c:residue-orbits` (Ostrowski digits): for `θ_j = k_j/m` and
`v = P(n) + b`,
`|∑_{n ∈ I ∩ 𝒫} u(n) e(Q₀(n)) e(∑_{j<h} θ_j z_α(v+j))| ≪ X^{1-η}` uniformly in `b ≥ 0`, the cut,
`u ∈ {μ, λ}` and the real twist `Q₀` of degree `≤ k`, "using Dirichlet GRH".

The level: `H = X^ε` and `L` maximal with `14 d_α q_L ≤ ⌊H⌋` (so `q_L ≍ H`). The savings: the unit
modes (`roo_unit`, `X^{-c₀}`), Theorem `c:ostrowski-character` (`X^{-c₂/m²}` when `m ∤ d_α ∑k_j`),
Theorem `a:polynomial-twist` (`X^{-η_G}`, `Unconditional.grhDirichlet`) when `m ∣ d_α ∑ k_j`;
`ε` is a hundredth of their minimum.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Targets Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### The level `L` -/

/-- The level: `L` maximal with `14 d q_L ≤ ⌊H⌋`. -/
def rooL (a : ℕ → ℕ) (d : ℕ) (H : ℝ) : ℕ :=
  Nat.findGreatest (fun L => q a L * (14 * d) ≤ ⌊H⌋₊) ⌊H⌋₊

theorem roo_L_spec (hb : Bounded a A) {d : ℕ} (hd : 1 ≤ d) {H : ℝ}
    (hH : 14 * (d : ℝ) * (A + 1) + 1 ≤ H) :
    1 ≤ rooL a d H ∧ (q a (rooL a d H) : ℝ) * (14 * d) ≤ H ∧
      H ≤ 14 * (d : ℝ) * (A + 1) * q a (rooL a d H) := by
  have hH0 : (0 : ℝ) ≤ H := by
    have : (0 : ℝ) ≤ 14 * (d : ℝ) * (A + 1) := by positivity
    linarith
  have hfl : (14 * d * (A + 1) : ℕ) ≤ ⌊H⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have hP0 : q a 0 * (14 * d) ≤ ⌊H⌋₊ := by
    simp only [q, one_mul]
    exact le_trans (by nlinarith) hfl
  have hP1 : q a 1 * (14 * d) ≤ ⌊H⌋₊ := by
    have : q a 1 ≤ A := by simp only [q]; exact hb.le 1 le_rfl
    calc q a 1 * (14 * d) ≤ A * (14 * d) := Nat.mul_le_mul_right _ this
      _ ≤ 14 * d * (A + 1) := by nlinarith
      _ ≤ ⌊H⌋₊ := hfl
  have h1le : 1 ≤ ⌊H⌋₊ := le_trans (by nlinarith) hfl
  refine ⟨Nat.le_findGreatest h1le hP1, ?_, ?_⟩
  · have hs := Nat.findGreatest_spec (P := fun L => q a L * (14 * d) ≤ ⌊H⌋₊)
      (Nat.zero_le ⌊H⌋₊) hP0
    have : ((q a (rooL a d H) * (14 * d) : ℕ) : ℝ) ≤ (⌊H⌋₊ : ℝ) := by exact_mod_cast hs
    push_cast at this
    exact this.trans (Nat.floor_le hH0)
  · set L := rooL a d H with hL
    have hlt : ⌊H⌋₊ < q a (L + 1) * (14 * d) := by
      by_cases hk : L + 1 ≤ ⌊H⌋₊
      · have := Nat.findGreatest_is_greatest (P := fun L => q a L * (14 * d) ≤ ⌊H⌋₊)
          (k := L + 1) (by rw [hL, rooL]; omega) hk
        omega
      · have hq := cost_q_ge hb (L + 1)
        have : 1 ≤ 14 * d := by omega
        nlinarith
    have hq1 := cost_q_succ_le hb L
    have h2 : ⌊H⌋₊ + 1 ≤ (A + 1) * q a L * (14 * d) := by
      have : q a (L + 1) * (14 * d) ≤ (A + 1) * q a L * (14 * d) := Nat.mul_le_mul_right _ hq1
      omega
    have h3 : H < (⌊H⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one H
    have h4 : ((⌊H⌋₊ + 1 : ℕ) : ℝ) ≤ (((A + 1) * q a L * (14 * d) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h4
    nlinarith

/-! ### Auxiliary facts -/

theorem roo_distZ_neg (t : ℝ) : distZ (-t) = distZ t := by
  rw [distZ, distZ, ← GelfondSarnak.circleNorm_eq_abs_sub_round,
    ← GelfondSarnak.circleNorm_eq_abs_sub_round, GelfondSarnak.circleNorm_neg]

theorem roo_rooA_ne {P : Polynomial ℚ} (hPi : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) : rooA P ≠ 0 := by
  intro h0
  have h := congrFun h0 ⟨P.natDegree - 1, by omega⟩
  simp only [rooA, Pi.zero_apply] at h
  have hq := costr_rowCoeff_q P hPi 0 (P.natDegree - 1 + 1)
  rw [h, show P.natDegree - 1 + 1 = P.natDegree by omega] at hq
  have hcomp : P.comp (Polynomial.X + Polynomial.C ((0 : ℕ) : ℚ)) = P := by
    simp
  rw [hcomp, ← Polynomial.leadingCoeff] at hq
  have : (0 : ℚ) < (P.natDegree.factorial : ℚ) * P.leadingCoeff := by
    have := Nat.factorial_pos P.natDegree
    positivity
  push_cast at hq
  linarith

theorem roo_indices_card_le (cut : ProgressionCut) {X : ℝ} (hX : 0 ≤ X) :
    ((cut.indices ⌊X⌋₊).card : ℝ) ≤ X := by
  have h1 : (cut.indices ⌊X⌋₊).card ≤ ⌊X⌋₊ := by
    unfold ProgressionCut.indices
    calc _ ≤ (Finset.Icc 1 ⌊X⌋₊).card := Finset.card_filter_le _ _
      _ = ⌊X⌋₊ := by rw [Nat.card_Icc]; omega
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le hX)

theorem roo_mem_indices {cut : ProgressionCut} {N n : ℕ} (hn : n ∈ cut.indices N) : 1 ≤ n := by
  unfold ProgressionCut.indices at hn
  exact (mem_Icc.1 (mem_filter.1 hn).1).1

theorem roo_trivial {u : ArithmeticWeight} (hu : u = .moebius ∨ u = .liouville)
    (cut : ProgressionCut) {X : ℝ} (hX : 0 ≤ X) (g : ℕ → ℝ) (y : ℕ → ℝ) :
    ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (g n) * eR (y n)‖ ≤ X := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ cut.indices ⌊X⌋₊, ‖(u.value n : ℂ) * eR (g n) * eR (y n)‖
      ≤ ∑ _n ∈ cut.indices ⌊X⌋₊, (1 : ℝ) := sum_le_sum fun n _ => roo_weight_norm hu n _ _
    _ = (cut.indices ⌊X⌋₊).card := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ X := roo_indices_card_le cut hX

/-! ### The power bound for one character -/

set_option maxHeartbeats 4000000 in
/-- Paper: c:residue-orbits (proof), Ostrowski digits: for fixed `θ_j = k_j/m` (`j < h`), a
nonconstant integer-valued `P ≥ 0` and a twist degree `k`, there are `η > 0` and `C` with
`|∑_{n∈I∩𝒫} u(n) e(Q₀(n)) e(∑_j θ_j z_α(P(n) + b + j))| ≤ C X^{1-η}` for all `X ≥ 2`, `b ≥ 0`,
`u ∈ {μ, λ}`, cuts in `[1, X]` and real `Q₀` of degree `≤ k` (Dirichlet GRH,
`Unconditional.grhDirichlet`). -/
theorem roo_main (hb : Bounded a A) (hdens : DensityCondition a A) {m : ℕ} (hm : 1 ≤ m) {h : ℕ}
    (kk : Fin h → ℕ) {P : Polynomial ℚ} (hPi : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hnn' : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (kd : ℕ) :
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ (b : ℕ) (u : ArithmeticWeight),
      (u = .moebius ∨ u = .liouville) → ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ kd →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            eR (∑ i, ((kk i : ℝ) / m) * (z a (rooV P b n + i) : ℝ))‖ ≤ C * X ^ (1 - η) := by
  classical
  have hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ intEval P n := fun n hn => Int.floor_nonneg.mpr (hnn' n hn)
  have hlead := cfOrb_leading_pos hdeg hnn'
  set d := dAlpha a A with hd
  have hd1 : 1 ≤ d := cost_dAlpha_pos hb
  set B := P.natDegree.factorial with hB
  have hB1 : 1 ≤ B := Nat.factorial_pos _
  obtain ⟨-, j₀, -, r, s, hc⟩ := costResonanceFull_holds.1 a A hb
  obtain ⟨hper, Fb, hFb⟩ := (costResonanceFull_holds.2.1 a A hb j₀ r s).2 0
  have haco := roo_rooA_ne hPi hdeg hlead
  set cL : ℝ := 1 / (4 * ((A : ℝ) + 1)) with hcLdef
  have hcL : 0 < cL := by positivity
  have hα : ∀ κ : ℤ, κ ≠ 0 → ∀ u : ℤ, cL / |(κ : ℝ)| ≤ |(κ : ℝ) * alpha a - u| :=
    fun κ hκ u => by rw [hcLdef, div_div]; exact cost_dioph hb κ hκ u
  obtain ⟨Km, c0, Alog, hKm, hc0, hc08, hunit⟩ := roo_unit hcL hα (rooA P) haco
  obtain ⟨c₂, hc₂, CX, hCX, hchar⟩ := ostrowskiCharacter_explicit a A hb hdens P hPi hdeg hlead
    {0} (singleton_nonempty 0) (fun _ => card_singleton 0) (max kd P.natDegree)
  obtain ⟨CG, hCG, hprog⟩ := cfOrb_prog_bound Unconditional.grhDirichlet (max kd P.natDegree)
  set ηG := GRH.polynomialExponent (max kd P.natDegree) with hηGdef
  have hηG : 0 < ηG := GRH.polynomialExponent_pos _
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set cA := c₂ / (m : ℝ) ^ 2 with hcAdef
  have hcA : 0 < cA := by positivity
  obtain ⟨CL1, hCL1, hlog1⟩ := cterm_log_pow_bound Alog (b := c0 / 2) (by positivity)
    (by linarith)
  obtain ⟨CL2, hCL2, hlog2⟩ := cterm_log_pow_bound 6 (b := min (cA / 2) 1) (by positivity)
    (min_le_right _ _)
  set cs := min (c0 / 2) (min (min (cA / 2) 1) ηG) with hcsdef
  have hcs : 0 < cs := by positivity
  have hcs1 : cs ≤ c0 / 2 := min_le_left _ _
  have hcs2 : cs ≤ min (cA / 2) 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hcs3 : cs ≤ ηG := (min_le_right _ _).trans (min_le_right _ _)
  have hcs16 : cs ≤ 1 / 16 := hcs1.trans (by linarith)
  set ε := cs / 100 with hεdef
  have hε : 0 < ε := by positivity
  set CM := Km * CL1 + CX * CL2 + CG with hCMdef
  have hCM : 0 ≤ CM := by positivity
  set amax : ℕ := ∑ l, (rooA P l).natAbs with hamax
  set H₀ : ℝ := 14 * (d : ℝ) * (A + 1) + 1 + 14 * ((Fb.card : ℝ) + 2) with hH₀
  have hH₀2 : 2 ≤ H₀ := by
    have : (0 : ℝ) ≤ 14 * (d : ℝ) * (A + 1) := by positivity
    have : (0 : ℝ) ≤ (Fb.card : ℝ) := Nat.cast_nonneg _
    linarith
  set Y₁ : ℝ := ((amax : ℝ) * ((B * d : ℕ) : ℝ) ^ 3) ^ (16 : ℝ) with hY₁
  set X₀ : ℝ := max 2 (max (H₀ ^ (1 / ε)) Y₁) with hX₀
  have hX₀2 : 2 ≤ X₀ := le_max_left _ _
  set Cbig : ℝ := 84 * ((A : ℝ) + 3) * (A + 1) * h * d + 4 * cfOrbCH 1 + 21 * CM +
    (B * d : ℕ) * (21 * CM) + 21 * CM with hCbig
  have hCbig0 : 0 ≤ Cbig := by have := cfOrbCH_pos 1; positivity
  refine ⟨ε, Cbig + X₀ ^ ε, hε, fun X hX b u hu cut hcut Q₀ hQ₀ => ?_⟩
  have hX0 : 0 < X := by linarith only [hX]
  have hX1 : 1 ≤ X := by linarith only [hX]
  set N := ⌊X⌋₊ with hNdef
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  have hE0 : 0 ≤ X ^ (1 - ε) := by positivity
  -- small `X`
  by_cases hXs : X < X₀
  · refine (roo_trivial hu cut hX0.le _ _).trans ?_
    have h1 : X = X ^ ε * X ^ (1 - ε) := by
      rw [← Real.rpow_add hX0]; simp
    have h2 : X ^ ε ≤ X₀ ^ ε := Real.rpow_le_rpow hX0.le hXs.le hε.le
    calc X = X ^ ε * X ^ (1 - ε) := h1
      _ ≤ X₀ ^ ε * X ^ (1 - ε) := mul_le_mul_of_nonneg_right h2 hE0
      _ ≤ (Cbig + X₀ ^ ε) * X ^ (1 - ε) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCbig0) hE0
  push Not at hXs
  -- the scale `H = X^ε`
  set H : ℝ := X ^ ε with hHdef
  have hXH₀ : H₀ ^ (1 / ε) ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hXs)
  have hHH₀ : H₀ ≤ H := by
    have h1 : (H₀ ^ (1 / ε)) ^ ε ≤ X ^ ε := Real.rpow_le_rpow (by positivity) hXH₀ hε.le
    rwa [← Real.rpow_mul (by linarith only [hH₀2]), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
  have hH2 : 2 ≤ H := hH₀2.trans hHH₀
  have hH1 : 1 ≤ H := by linarith only [hH2]
  have hH0 : 0 < H := by linarith only [hH2]
  set K := cfOrbK H 1 1 with hKdef
  have hK1' : H ^ (20 * 1 + 1) ≤ (K : ℝ) := Nat.le_ceil _
  have hK2' : (K : ℝ) < H ^ (20 * 1 + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨hKH, -, -⟩ := cterm_param_bounds hH2 1 1 le_rfl le_rfl K hK1' hK2'
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ H ^ (20 * 1 + 1) := one_le_pow₀ hH1
    exact_mod_cast this.trans hK1'
  have hHpow : ∀ k : ℕ, H ^ k = X ^ (ε * k) := fun k => by
    rw [hHdef, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
  have hKH' : (K : ℝ) + 1 ≤ X ^ (ε * 22) := by
    have := hKH
    norm_num at this
    rw [hHpow] at this
    exact_mod_cast this
  have hK2 : ((K : ℝ) + 1) ^ 2 ≤ X ^ (44 * ε) := by
    have h1 : ((K : ℝ) + 1) ^ 2 ≤ (X ^ (ε * 22)) ^ 2 := pow_le_pow_left₀ (by positivity) hKH' 2
    rw [← Real.rpow_mul_natCast hX0.le] at h1
    convert h1 using 2
    push_cast; ring
  -- the unit-mode condition
  have hY₁X : Y₁ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hXs)
  have hamaxB : (amax : ℝ) * ((B * d : ℕ) : ℝ) ^ 3 ≤ X ^ (1 / 16 : ℝ) := by
    have h0 : 0 ≤ (amax : ℝ) * ((B * d : ℕ) : ℝ) ^ 3 := by positivity
    have := Real.rpow_le_rpow (by positivity) hY₁X (show (0 : ℝ) ≤ 1 / 16 by norm_num)
    rwa [hY₁, ← Real.rpow_mul h0, show (16 : ℝ) * (1 / 16) = 1 by norm_num, Real.rpow_one] at this
  have hcond : ∀ T T₁ : ℕ, T ≤ B * d → T₁ ≤ B * d →
      ((K * amax : ℕ) : ℝ) * T * T * T₁ ≤ X ^ (1 / 8 : ℝ) := by
    intro T T₁ hT hT₁
    have hTR : (T : ℝ) ≤ ((B * d : ℕ) : ℝ) := by exact_mod_cast hT
    have hT₁R : (T₁ : ℝ) ≤ ((B * d : ℕ) : ℝ) := by exact_mod_cast hT₁
    have hKX : (K : ℝ) ≤ X ^ (22 * ε) := by
      have := hKH'; rw [mul_comm] at this; linarith only [this]
    calc ((K * amax : ℕ) : ℝ) * T * T * T₁ ≤
        ((K * amax : ℕ) : ℝ) * ((B * d : ℕ) : ℝ) * ((B * d : ℕ) : ℝ) * ((B * d : ℕ) : ℝ) := by
          gcongr
      _ = (K : ℝ) * ((amax : ℝ) * ((B * d : ℕ) : ℝ) ^ 3) := by push_cast; ring
      _ ≤ X ^ (22 * ε) * X ^ (1 / 16 : ℝ) :=
          mul_le_mul hKX hamaxB (by positivity) (by positivity)
      _ = X ^ (22 * ε + 1 / 16) := (Real.rpow_add hX0 _ _).symm
      _ ≤ X ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hcs16, hεdef])
  -- the generic power facts
  have hE : X ^ (1 - cs) ≤ X ^ (1 - ε) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hεdef, hcs])
  have hKM : ∀ Y c : ℝ, 0 ≤ c → Y ≤ c * X ^ (1 - cs) → ((K : ℝ) + 1) ^ 2 * Y ≤ c * X ^ (1 - ε) := by
    intro Y c hc hY
    by_cases hY0 : Y ≤ 0
    · have : 0 ≤ c * X ^ (1 - ε) := by positivity
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hY0).trans this
    push Not at hY0
    calc ((K : ℝ) + 1) ^ 2 * Y ≤ X ^ (44 * ε) * (c * X ^ (1 - cs)) :=
          mul_le_mul hK2 hY hY0.le (by positivity)
      _ = c * X ^ (44 * ε + (1 - cs)) := by rw [Real.rpow_add hX0]; ring
      _ ≤ c * X ^ (1 - ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hεdef, hcs16, hcs])) hc
  have hHinv : H⁻¹ * N ≤ X ^ (1 - ε) := by
    rw [hHdef, ← Real.rpow_neg hX0.le]
    calc X ^ (-ε) * N ≤ X ^ (-ε) * X := mul_le_mul_of_nonneg_left hNX (by positivity)
      _ = X ^ (1 - ε) := by
        rw [show (1 : ℝ) - ε = -ε + 1 by ring, Real.rpow_add hX0, Real.rpow_one]
  have hH6 : (H ^ 6)⁻¹ * N ≤ X ^ (1 - ε) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hHinv
    exact inv_anti₀ hH0 (le_self_pow₀ hH1 (by norm_num))
  -- the mode bounds
  set MU : ℝ := Km * X ^ (1 - c0) * (1 + Real.log (2 * X)) ^ Alog with hMUdef
  have hlog0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith only [hX])
  have hMU0 : 0 ≤ MU := by positivity
  have hMUb : MU ≤ CM * X ^ (1 - cs) := by
    have h1 := hlog1 X hX
    calc MU ≤ Km * X ^ (1 - c0) * (CL1 * X ^ (c0 / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Km * CL1 * X ^ (1 - c0 / 2) := by
          rw [show (1 : ℝ) - c0 / 2 = (1 - c0) + c0 / 2 by ring, Real.rpow_add hX0]; ring
      _ ≤ Km * CL1 * X ^ (1 - cs) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hcs1]))
            (by positivity)
      _ ≤ CM * X ^ (1 - cs) := mul_le_mul_of_nonneg_right (by
          have : 0 ≤ CX * CL2 := by positivity
          linarith only [this, hCMdef, hCG.le]) (by positivity)
  -- the level
  have hHd : 14 * (d : ℝ) * (A + 1) + 1 ≤ H := by
    have : (0 : ℝ) ≤ 14 * ((Fb.card : ℝ) + 2) := by positivity
    linarith only [this, hHH₀, hH₀]
  obtain ⟨hL1, hLq, hLH⟩ := roo_L_spec hb hd1 hHd
  set L := rooL a d H with hLdef
  have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hqL0 : (0 : ℝ) ≤ q a L := Nat.cast_nonneg _
  have hcnt1 : (((q a L * 1 : ℕ) : ℝ) + 1) * 7 ≤ H := by
    push_cast
    have h1 : (0 : ℝ) ≤ (Fb.card : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ 14 * (d : ℝ) * (A + 1) := by positivity
    have hqd : (q a L : ℝ) ≤ q a L * d := le_mul_of_one_le_right hqL0 hd1R
    linarith only [h1, h2, hqd, hLq, hHH₀, hH₀]
  have hcntB : (((q a L * d : ℕ) : ℝ) + 1) * 7 + ((Fb.card : ℝ) + 1) * 7 ≤ H := by
    push_cast
    have h2 : (0 : ℝ) ≤ 14 * (d : ℝ) * (A + 1) := by positivity
    linarith only [h2, hLq, hHH₀, hH₀]
  -- the bad inputs
  have hMU1 : ∀ κ : ℤ, κ ≠ 0 → |κ| ≤ cfOrbK H 1 1 →
      ‖∑ n ∈ Icc 1 N, eR ((rooPoly (alpha a) (rooBeta a P b 1) (rooA P)
        (P.natDegree.factorial * 1) κ).eval (n : ℝ))‖ ≤ MU := by
    intro κ hκ hκK
    have := hunit X (B * 1) 1 K (rooBeta a P b 1) hX (by positivity) one_pos hK1
      (hcond 1 (B * 1) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
        (Nat.mul_le_mul_left _ hd1)) 1 N 0 le_rfl hNX zero_lt_one κ hκ hκK
    rwa [Finset.filter_true_of_mem (fun n _ => Nat.mod_one n)] at this
  have hbadc := roo_bad_count hb hPi hnn h b N hH2 hcnt1 hMU0 hMU1
  have hBadc : ((rooBad a L h).card : ℝ) ≤ ((A : ℝ) + 3) * h := by
    exact_mod_cast roo_bad_card hb hL1 h
  have hq0 : (0 : ℝ) < q a L := cost_q_pos_real hb L
  have hqinv : 1 / (q a L : ℝ) ≤ 14 * (d : ℝ) * (A + 1) / H := by
    rw [div_le_div_iff₀ hq0 hH0]; linarith only [hLH]
  have hbad1 : 6 * ((rooBad a L h).card : ℝ) / q a L * N ≤
      84 * ((A : ℝ) + 3) * (A + 1) * h * d * X ^ (1 - ε) := by
    calc 6 * ((rooBad a L h).card : ℝ) / q a L * N =
        6 * ((rooBad a L h).card : ℝ) * (1 / q a L) * N := by ring
      _ ≤ 6 * (((A : ℝ) + 3) * h) * (14 * (d : ℝ) * (A + 1) / H) * N := by gcongr
      _ = 84 * ((A : ℝ) + 3) * (A + 1) * h * d * (H⁻¹ * N) := by ring
      _ ≤ 84 * ((A : ℝ) + 3) * (A + 1) * h * d * X ^ (1 - ε) :=
          mul_le_mul_of_nonneg_left hHinv (by positivity)
  have hcH := cfOrbCH_pos 1
  have hbadN : (rooBadN a L h P b N : ℝ) ≤
      84 * ((A : ℝ) + 3) * (A + 1) * h * d * X ^ (1 - ε) + 2 * cfOrbCH 1 * X ^ (1 - ε) +
        20 * CM * X ^ (1 - ε) := by
    have h1 := hKM (MU + MU) (2 * CM) (by positivity) (by linarith only [hMUb])
    have h2 : cfOrbCH 1 * (H ^ 6)⁻¹ * N ≤ cfOrbCH 1 * X ^ (1 - ε) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hH6 hcH.le
    linarith only [hbadc, hbad1, h1, h2]
  by_cases hres : (m : ℤ) ∣ (d : ℤ) * ∑ i, (kk i : ℤ)
  · -- `d_α θ ∈ ℤ`
    set MG : ℝ := CG * X ^ (1 - ηG) with hMGdef
    have hMG0 : 0 ≤ MG := by positivity
    have hMGb : MG ≤ CM * X ^ (1 - cs) := by
      calc MG ≤ CG * X ^ (1 - cs) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hcs3]))
              hCG.le
        _ ≤ CM * X ^ (1 - cs) := mul_le_mul_of_nonneg_right (by
            have : 0 ≤ Km * CL1 := by positivity
            have : 0 ≤ CX * CL2 := by positivity
            linarith only [this, ‹0 ≤ Km * CL1›, hCMdef]) (by positivity)
    have hMUc : ∀ c < P.natDegree.factorial * dAlpha a A, ∀ κ : ℤ, κ ≠ 0 →
        |κ| ≤ cfOrbK H 1 1 →
        ‖∑ n ∈ (Icc 1 N).filter (fun n => n % (P.natDegree.factorial * dAlpha a A) = c),
          eR ((rooPoly (alpha a) (rooBeta a P b (dAlpha a A)) (rooA P)
            (P.natDegree.factorial * dAlpha a A) κ).eval (n : ℝ))‖ ≤ MU :=
      fun c hc κ hκ hκK => hunit X (B * d) (B * d) K (rooBeta a P b d) hX (by positivity)
        (by positivity) hK1 (hcond _ _ le_rfl le_rfl) 1 N c le_rfl hNX hc κ hκ hκK
    have hMGc : ∀ c < P.natDegree.factorial * dAlpha a A, ∀ Q : Polynomial ℝ,
        Q.natDegree ≤ max kd P.natDegree →
        ‖∑ n ∈ ((Icc 1 N).filter (fun n => n % (P.natDegree.factorial * dAlpha a A) = c)).filter
            (fun n => n ∈ cut.indices N), (u.value n : ℂ) * eR (Q.eval (n : ℝ))‖ ≤ MG := by
      intro c hc Q hQ
      rw [cfOrb_cut_filter]
      exact hprog X hX u hu Q hQ _ _ cut.modulus _ (B * d) c cut.modulus_pos (by positivity)
        (le_max_left _ _) ((Nat.cast_le.2 (min_le_left _ _)).trans hNX)
    have hB' := roo_caseB hb hc hPi hnn hper Fb hFb hL1 hm kk hres b N kd hu cut Q₀ hQ₀ hH2
      hcntB hMU0 hMG0 hMUc hMGc
    have h1 := hKM (MG + MU) (2 * CM) (by positivity) (by linarith only [hMGb, hMUb])
    have h2 : 2 * cfOrbCH 1 * (H ^ 6)⁻¹ * N ≤ 2 * cfOrbCH 1 * X ^ (1 - ε) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hH6 (by positivity)
    have hBd : (1 : ℝ) ≤ ((B * d : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have h3 : ((P.natDegree.factorial * dAlpha a A : ℕ) : ℝ) *
        (10 * (((cfOrbK H 1 1 : ℝ) + 1) ^ 2) * (MG + MU) + MG) ≤
        ((B * d : ℕ) : ℝ) * (21 * CM * X ^ (1 - ε)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have : MG ≤ CM * X ^ (1 - ε) := hMGb.trans (mul_le_mul_of_nonneg_left hE hCM)
      linarith only [this, h1]
    calc _ ≤ _ := hB'
      _ ≤ (84 * ((A : ℝ) + 3) * (A + 1) * h * d * X ^ (1 - ε) + 2 * cfOrbCH 1 * X ^ (1 - ε) +
            20 * CM * X ^ (1 - ε)) + 2 * cfOrbCH 1 * X ^ (1 - ε) +
            ((B * d : ℕ) : ℝ) * (21 * CM * X ^ (1 - ε)) := by linarith only [hbadN, h2, h3]
      _ ≤ Cbig * X ^ (1 - ε) := by
          have hexp : Cbig * X ^ (1 - ε) = 84 * ((A : ℝ) + 3) * (A + 1) * h * d * X ^ (1 - ε) +
              4 * cfOrbCH 1 * X ^ (1 - ε) + 21 * CM * X ^ (1 - ε) +
              ((B * d : ℕ) : ℝ) * (21 * CM * X ^ (1 - ε)) + 21 * CM * X ^ (1 - ε) := by
            rw [hCbig]; ring
          have : 0 ≤ CM * X ^ (1 - ε) := mul_nonneg hCM hE0
          linarith only [hexp, this]
      _ ≤ (Cbig + X₀ ^ ε) * X ^ (1 - ε) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE0
  · -- `d_α θ ∉ ℤ`
    set θs := ∑ i, (kk i : ℝ) / m with hθs
    set MC : ℝ := CX * X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * (1 / (m : ℝ)) ^ 2)) with hMCdef
    have hMC0 : 0 ≤ MC := by positivity
    have hθk : θs = ((∑ i, kk i : ℕ) : ℝ) / m := by
      rw [hθs, ← Finset.sum_div]; push_cast; rfl
    have hk : ¬ (m : ℤ) ∣ (d : ℤ) * ((∑ i, kk i : ℕ) : ℤ) := by
      push_cast; exact hres
    have hdist0 := costr_nonres_dist hm hk
    have hMCc : ∀ (Q : Polynomial ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) →
        Q.natDegree ≤ max kd P.natDegree →
        ‖∑ n ∈ cut.indices N, (u.value n : ℂ) *
          eR (Q.eval (n : ℝ) + σ * (∑ i, (kk i : ℝ) / m) * (z a (rooV P b n) : ℝ))‖ ≤ MC := by
      intro Q σ hσ hQ
      set cut' : ProgressionCut := { cut with lower := max cut.lower 1 } with hcut'
      have hch := hchar X hX u cut' (le_max_right _ _) hcut (fun _ => b) (fun _ => σ * θs) Q hQ 0
        (mem_singleton_self 0)
      rw [← cfOrb_cut_lower_one cut ⌊X⌋₊] at hch
      have hsum : ∑ n ∈ cut.indices N, (u.value n : ℂ) *
          eR (Q.eval (n : ℝ) + σ * (∑ i, (kk i : ℝ) / m) * (z a (rooV P b n) : ℝ)) =
          ∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q.eval (n : ℝ) +
            ∑ j ∈ ({0} : Finset ℕ), (fun _ => σ * θs) j *
              (z a (intEval P (n + j) + ((fun _ => b) j : ℕ)).toNat : ℝ)) := by
        refine sum_congr rfl fun n hn => ?_
        have hn1 := roo_mem_indices hn
        have hv : rooV P b n = (intEval P (n + 0) + (b : ℤ)).toNat := by
          rw [Nat.add_zero, rooV]
          have h1 : ((intEval P n).toNat : ℤ) = intEval P n := Int.toNat_of_nonneg (hnn n hn1)
          omega
        rw [sum_singleton, hv]
      rw [hsum]
      refine hch.trans ?_
      have hdist : 1 / (m : ℝ) ≤ distZ ((d : ℝ) * (σ * θs)) := by
        rcases hσ with rfl | rfl
        · rw [one_mul, hθk]; exact hdist0
        · rw [neg_one_mul, mul_neg, roo_distZ_neg, hθk]; exact hdist0
      have hexp : -(c₂ * distZ ((d : ℝ) * (σ * θs)) ^ 2) ≤ -(c₂ * (1 / (m : ℝ)) ^ 2) := by
        have : (1 / (m : ℝ)) ^ 2 ≤ distZ ((d : ℝ) * (σ * θs)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdist 2
        exact neg_le_neg (mul_le_mul_of_nonneg_left this hc₂.le)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hexp) (by positivity)
    have hMCb : MC ≤ CM * X ^ (1 - cs) := by
      have h1 : Real.log (2 * X) ^ 6 ≤ CL2 * X ^ (min (cA / 2) 1) :=
        (pow_le_pow_left₀ hlog0 (by linarith only [hlog0]) 6).trans (hlog2 X hX)
      have hcA' : c₂ * (1 / (m : ℝ)) ^ 2 = cA := by rw [hcAdef]; field_simp
      calc MC ≤ CX * X * (CL2 * X ^ (min (cA / 2) 1)) * X ^ (-cA) := by
            rw [hMCdef, hcA']; gcongr
        _ = CX * CL2 * X ^ (1 + min (cA / 2) 1 + -cA) := by
            rw [Real.rpow_add hX0, Real.rpow_add hX0, Real.rpow_one]; ring
        _ ≤ CX * CL2 * X ^ (1 - cs) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by
              have := min_le_left (cA / 2) 1
              linarith only [this, hcs2])) (by positivity)
        _ ≤ CM * X ^ (1 - cs) := mul_le_mul_of_nonneg_right (by
            have : 0 ≤ Km * CL1 := by positivity
            linarith only [this, hCMdef, hCG.le]) (by positivity)
    have hA' := roo_caseA hb hPi hnn hL1 (fun i => (kk i : ℝ) / m) b N kd hu cut Q₀ hQ₀ hH2 hcnt1
      hMU0 hMC0 hMU1 hMCc
    have h1 := hKM (MC + MU) (2 * CM) (by positivity) (by linarith only [hMCb, hMUb])
    have h2 : cfOrbCH 1 * (H ^ 6)⁻¹ * N ≤ cfOrbCH 1 * X ^ (1 - ε) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hH6 hcH.le
    have h3 : MC ≤ CM * X ^ (1 - ε) := hMCb.trans (mul_le_mul_of_nonneg_left hE hCM)
    have hBd : (1 : ℝ) ≤ ((B * d : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    calc _ ≤ _ := hA'
      _ ≤ (84 * ((A : ℝ) + 3) * (A + 1) * h * d * X ^ (1 - ε) + 2 * cfOrbCH 1 * X ^ (1 - ε) +
            20 * CM * X ^ (1 - ε)) + 2 * (cfOrbCH 1 * X ^ (1 - ε) + 5 * (2 * CM * X ^ (1 - ε))) +
            CM * X ^ (1 - ε) := by linarith only [hbadN, h1, h2, h3]
      _ ≤ Cbig * X ^ (1 - ε) := by
          have hexp : Cbig * X ^ (1 - ε) = 84 * ((A : ℝ) + 3) * (A + 1) * h * d * X ^ (1 - ε) +
              4 * cfOrbCH 1 * X ^ (1 - ε) + 21 * CM * X ^ (1 - ε) +
              ((B * d : ℕ) : ℝ) * (21 * CM * X ^ (1 - ε)) + 21 * CM * X ^ (1 - ε) := by
            rw [hCbig]; ring
          have h0 : 0 ≤ CM * X ^ (1 - ε) := mul_nonneg hCM hE0
          have h21 : 21 * CM * X ^ (1 - ε) ≤ ((B * d : ℕ) : ℝ) * (21 * CM * X ^ (1 - ε)) :=
            le_mul_of_one_le_left (by positivity) hBd
          linarith only [hexp, h0, h21]
      _ ≤ (Cbig + X₀ ^ ε) * X ^ (1 - ε) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE0

end GelfondSarnak.PisotResidues

