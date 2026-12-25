import GelfondSarnak.LocalLaws.OstIntro
import GelfondSarnak.LocalLaws.OstWordLog
import GelfondSarnak.LocalLaws.OstSample
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The coprime case of Theorem `cllt:o-llt`

Paper, Appendix `pisot-laws.tex`, Theorem `cllt:o-llt`: "For `(s_*, d) = 1` we have
`dρ_X(k) = 1`. In this case for every fixed `b ≥ 0` and all sufficiently large integers `k`
there is a prime `p` with `z(P(p) + b) = k`."

* `ostCoprimeRho_holds : OstCoprimeRhoStatement` (from `OstGUniform`);
* `ostPrimeAttainment_of : OstLocalLawStatement → OstPrimeAttainmentStatement`: the proof of
  the paper (choose `L` with `M_L ≥ k` first, `X = q_L^{1/s}`, apply (cllt:o-gauss) on the
  primes).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Filter
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-! ### `dρ_X = 1` -/

/-- The probabilities of the residue classes modulo `m ≥ 1` add up to one. -/
theorem ost_prob_mod_sum (prime : Bool) {X : ℝ} (hX : 2 ≤ X) {m : ℕ} (hm : 0 < m) :
    ∑ c ∈ range m, ostProb prime X (fun n => n % m = c) = 1 := by
  classical
  have hcard := ostSample_card_pos prime hX
  have hcardR : (0 : ℝ) < (ostSample prime X).card := by exact_mod_cast hcard
  unfold ostProb
  rw [← Finset.sum_div, div_eq_one_iff_eq hcardR.ne']
  have h := Finset.card_eq_sum_card_fiberwise (f := fun n => n % m) (s := ostSample prime X)
    (t := range m) (fun n _ => by simp only [coe_range, Set.mem_Iio]; exact Nat.mod_lt _ hm)
  rw [h]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  ext n; simp

/-- Paper: `cllt:o-llt`, "For `(s_*, d) = 1` we have `dρ_X(k) = 1`". -/
theorem ostCoprimeRho_holds : OstCoprimeRhoStatement := by
  intro a A hb P j₀ rS sS hcop prime X hX b k
  have hd := cost_dAlpha_pos hb
  have hB : 0 < ostB P := Nat.factorial_pos _
  unfold ostRho
  rw [Finset.mul_sum]
  have e : ∀ c ∈ range (ostB P * dAlpha a A),
      (dAlpha a A : ℝ) * (ostProb prime X (fun n => n % (ostB P * dAlpha a A) = c) *
        ostGLaw a (dAlpha a A) j₀ rS sS (intEval P c + b) k) =
      ostProb prime X (fun n => n % (ostB P * dAlpha a A) = c) := by
    intro c _
    rw [mul_left_comm, ostGUniform_holds a A hb j₀ rS sS hcop, mul_one]
  rw [Finset.sum_congr rfl e]
  exact ost_prob_mod_sum prime hX (Nat.mul_pos hB hd)

/-! ### Prime attainment -/

theorem ost_q_lt_succ (hb : Bounded a A) {h : ℕ} (hh : 1 ≤ h) : q a h < q a (h + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have h1 := q_add_two (a := a) k
  have h2 := cost_q_pos hb k
  have h3 := hb.pos (k + 2) (by omega)
  rw [show k + 1 + 1 = k + 2 from rfl, h1]
  nlinarith

theorem ost_q_lt (hb : Bounded a A) {h L : ℕ} (hL : 2 ≤ L) (hhL : h < L) : q a h < q a L := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · rw [q_zero]; exact lt_of_lt_of_le (by omega) (cost_q_ge hb L)
  · induction L with
    | zero => omega
    | succ L ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hhL with h1 | h1
      · exact (ih (by omega) h1).trans (ost_q_lt_succ hb (by omega))
      · rw [h1]; exact ost_q_lt_succ hb (by omega)

/-- `X = q_L^{1/s}` has cutoff `L` (`L ≥ 2`). -/
theorem ost_cut_root (hb : Bounded a A) {s L : ℕ} (hs : 1 ≤ s) (hL : 2 ≤ L) :
    ((q a L : ℝ) ^ ((1 : ℝ) / s)) ^ s = q a L ∧
      ostCut a s ((q a L : ℝ) ^ ((1 : ℝ) / s)) = L := by
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hpow : ((q a L : ℝ) ^ ((1 : ℝ) / s)) ^ s = q a L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hs0,
      Real.rpow_one]
  refine ⟨hpow, ?_⟩
  unfold ostCut
  rw [hpow]
  apply le_antisymm (ost_first_le hb le_rfl)
  by_contra hlt
  push Not at hlt
  have h1 := ost_le_q_first hb (q a L : ℝ)
  have h2 := ost_q_lt hb hL hlt
  have : (q a (costcFirst a (q a L : ℝ)) : ℝ) < q a L := by exact_mod_cast h2
  linarith

/-- The Gaussian lower bound `exp(−(k−M)²/(2V))/√(2πV) ≥ κ/√L`. -/
theorem ost_gauss_lower {M V k c C C₁ L : ℝ} (hc : 0 < c) (hC : 0 < C) (hL : 1 ≤ L)
    (hV1 : c * L ≤ V) (hV2 : V ≤ C * L) (hk : |k - M| ≤ C₁) :
    Real.exp (-(C₁ ^ 2 / (2 * c))) / Real.sqrt (2 * Real.pi * C) / Real.sqrt L ≤
      ostGauss M V k := by
  unfold ostGauss
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by nlinarith
  have hsq : (k - M) ^ 2 ≤ C₁ ^ 2 := by
    have := sq_abs (k - M)
    have h0 : 0 ≤ |k - M| := abs_nonneg _
    nlinarith
  have hexp : Real.exp (-(C₁ ^ 2 / (2 * c))) ≤ Real.exp (-(k - M) ^ 2 / (2 * V)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 2 * c ≤ 2 * V := by nlinarith
    calc (k - M) ^ 2 * (2 * c) ≤ C₁ ^ 2 * (2 * c) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ C₁ ^ 2 * (2 * V) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hsqrt : Real.sqrt (2 * Real.pi * V) ≤ Real.sqrt (2 * Real.pi * C) * Real.sqrt L := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have := Real.pi_pos
    nlinarith
  have hs1 : 0 < Real.sqrt (2 * Real.pi * V) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (2 * Real.pi * C) := Real.sqrt_pos.mpr (by positivity)
  have hs3 : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  rw [div_div, div_le_div_iff₀ (by positivity) hs1]
  calc Real.exp (-(C₁ ^ 2 / (2 * c))) * Real.sqrt (2 * Real.pi * V)
      ≤ Real.exp (-(k - M) ^ 2 / (2 * V)) * (Real.sqrt (2 * Real.pi * C) * Real.sqrt L) :=
        mul_le_mul hexp hsqrt hs1.le (Real.exp_pos _).le

/-- Eventually `C (log L)^9/L ≤ (κ/2)/√L`. -/
theorem ost_log_nine_eventually {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) :
    ∃ L₂ : ℕ, ∀ L : ℕ, L₂ ≤ L → C * Real.log L ^ 9 / L ≤ κ / 2 / Real.sqrt L := by
  have ho := (isLittleO_log_rpow_rpow_atTop (9 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).def
    (by positivity : (0 : ℝ) < κ / (2 * (C + 1)))
  have hev := tendsto_natCast_atTop_atTop.eventually (ho.and (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨L₂, fun L hL => ?_⟩
  obtain ⟨h1, h2⟩ := hL₂ L hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg h2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
  rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  rw [← Real.sqrt_eq_rpow] at h1
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  rw [div_le_div_iff₀ hL0 hs]
  have h3 : C * Real.log L ^ 9 ≤ C * (κ / (2 * (C + 1)) * Real.sqrt L) :=
    mul_le_mul_of_nonneg_left h1 hC
  have h4 : C * (κ / (2 * (C + 1)) * Real.sqrt L) * Real.sqrt L ≤ κ / 2 * L := by
    have e : C * (κ / (2 * (C + 1)) * Real.sqrt L) * Real.sqrt L =
        C / (C + 1) * (κ / 2) * (Real.sqrt L * Real.sqrt L) := by field_simp
    rw [e, hsq]
    have : C / (C + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hκL : 0 ≤ κ / 2 * L := by positivity
    nlinarith
  calc C * Real.log L ^ 9 * Real.sqrt L ≤ C * (κ / (2 * (C + 1)) * Real.sqrt L) * Real.sqrt L :=
        mul_le_mul_of_nonneg_right h3 hs.le
    _ ≤ κ / 2 * L := h4

/-- A positive sample probability gives a sample point. -/
theorem ost_exists_of_prob_pos {prime : Bool} {X : ℝ} {E : ℕ → Prop}
    (h : 0 < ostProb prime X E) : ∃ n ∈ ostSample prime X, E n := by
  classical
  unfold ostProb at h
  by_contra hne
  push Not at hne
  have : ((ostSample prime X).filter E) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro n hn; exact hne n hn
  rw [this, Finset.card_empty, Nat.cast_zero, zero_div] at h
  exact lt_irrefl _ h

/-- Paper: `cllt:o-llt`, prime attainment, from the local law (cllt:o-gauss). -/
theorem ostPrimeAttainment_of (hLL : OstLocalLawStatement) : OstPrimeAttainmentStatement := by
  intro a A hb hdens P hPint hP1 hlead j₀ rS sS hres hcop b
  set s := P.natDegree with hsdef
  obtain ⟨CL, X₀, hloc⟩ := hLL a A hb hdens P hPint hP1 hlead 1 one_pos j₀ rS sS hres
  obtain ⟨c, C', hc, L₀, hMV⟩ := ostMeanVarOrder_holds a A hb
  obtain ⟨C₁, hC₁⟩ := ost_increments hb
  have hC' : 0 < C' := by
    have h := hMV (max L₀ 1) (le_max_left _ _)
    have h1 : (1 : ℝ) ≤ (max L₀ 1 : ℕ) := by exact_mod_cast le_max_right _ _
    nlinarith [h.1, h.2.1]
  set κ := Real.exp (-(C₁ ^ 2 / (2 * c))) / Real.sqrt (2 * Real.pi * C') with hκdef
  have hκ : 0 < κ := by
    have : 0 < Real.sqrt (2 * Real.pi * C') := Real.sqrt_pos.mpr (by positivity)
    positivity
  obtain ⟨L₂, hL₂⟩ := ost_log_nine_eventually (C := max CL 0) (le_max_right _ _) hκ
  set Y : ℝ := max X₀ (max 2 (b : ℝ)) with hY
  have hY2 : 2 ≤ Y := le_trans (le_max_left _ _) (le_max_right _ _)
  set L₁ : ℕ := max (max L₀ L₂) (max 2 ⌈Y ^ s⌉₊) with hL₁
  refine ⟨⌊ostWordMean a L₁⌋₊ + 1, fun k hk => ?_⟩
  -- the first `L ≥ L₁` with `k ≤ M_L`
  have hex : ∃ L, L₁ ≤ L ∧ (k : ℝ) ≤ ostWordMean a L := by
    set L' := max L₁ (max L₀ ⌈(k : ℝ) / c⌉₊)
    refine ⟨L', le_max_left _ _, ?_⟩
    have h := (hMV L' (le_trans (le_max_left _ _) (le_max_right _ _))).1
    have h2 : (k : ℝ) / c ≤ L' := by
      have : ⌈(k : ℝ) / c⌉₊ ≤ L' := le_trans (le_max_right _ _) (le_max_right _ _)
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    rw [div_le_iff₀ hc] at h2
    linarith
  classical
  set L := Nat.find hex with hLdef
  obtain ⟨hL1, hkL⟩ := Nat.find_spec hex
  rw [← hLdef] at hL1 hkL
  have hgt : L₁ < L := by
    by_contra hle
    push Not at hle
    have hLe : L = L₁ := le_antisymm hle hL1
    rw [hLe] at hkL
    have h1 := Nat.lt_floor_add_one (ostWordMean a L₁)
    have hk' : ((⌊ostWordMean a L₁⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at hk'
    linarith
  have hLprev : ostWordMean a (L - 1) < k := by
    have := Nat.find_min hex (show L - 1 < L by omega)
    push Not at this
    exact this (by omega)
  have hkM : |(k : ℝ) - ostWordMean a L| ≤ C₁ := by
    have h := (hC₁ (L - 1)).1
    rw [show L - 1 + 1 = L by omega] at h
    have h0 : 0 ≤ C₁ := (abs_nonneg _).trans h
    rw [abs_le] at h ⊢
    constructor <;> linarith
  -- the scale `X = q_L^{1/s}`
  have hL2 : 2 ≤ L := by
    have : 2 ≤ L₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  obtain ⟨hXs, hcutX⟩ := ost_cut_root hb (L := L) hP1 hL2
  set X : ℝ := (q a L : ℝ) ^ ((1 : ℝ) / s) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hYs : Y ^ s ≤ X ^ s := by
    rw [hXs]
    have h1' : ⌈Y ^ s⌉₊ ≤ L := by
      have : ⌈Y ^ s⌉₊ ≤ L₁ := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have h2 : (L : ℝ) ≤ q a L := by exact_mod_cast cost_q_ge hb L
    exact (Nat.le_ceil _).trans ((by exact_mod_cast h1' : ((⌈Y ^ s⌉₊ : ℕ) : ℝ) ≤ L).trans h2)
  have hYX : Y ≤ X := le_of_pow_le_pow_left₀ (by omega) hX0 hYs
  have hXX₀ : X₀ ≤ X := le_trans (le_max_left _ _) hYX
  have hX2 : 2 ≤ X := le_trans hY2 hYX
  have hbX : (b : ℝ) ≤ 1 * X ^ s := by
    rw [one_mul]
    have h1 : (b : ℝ) ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hYX
    exact h1.trans (le_self_pow₀ (by linarith) (by omega))
  -- the local law at `k`
  have hlaw := hloc true X hXX₀ b hbX (k : ℤ)
  rw [← hsdef, hcutX] at hlaw
  have hrho := ostCoprimeRho_holds a A hb P j₀ rS sS hcop true X hX2 b (k : ℤ)
  rw [mul_assoc, ← mul_assoc (dAlpha a A : ℝ), hrho, one_mul] at hlaw
  have hLL₀ : L₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have hLL₂ : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  obtain ⟨-, -, hV1, hV2⟩ := hMV L hLL₀
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hkM' : |((k : ℤ) : ℝ) - ostWordMean a L| ≤ C₁ := by rw [Int.cast_natCast]; exact hkM
  have hg := ost_gauss_lower (M := ostWordMean a L) (C₁ := C₁) hc hC' hL1R hV1 hV2 hkM'
  have herr := hL₂ L hLL₂
  have hlog : 0 ≤ Real.log L ^ 9 / (L : ℝ) :=
    div_nonneg (pow_nonneg (Real.log_nonneg hL1R) 9) (by linarith)
  have hCL : CL * Real.log L ^ 9 / L ≤ max CL 0 * Real.log L ^ 9 / L := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlog
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hpos : 0 < ostProb true X (fun n => (ostScore a (ostV P b n) : ℤ) = (k : ℤ)) := by
    have h1 := (abs_le.mp hlaw).1
    have h2 : κ / 2 / Real.sqrt L < κ / Real.sqrt L := by
      apply div_lt_div_of_pos_right _ hs; linarith
    linarith
  obtain ⟨n, hn, hnk⟩ := ost_exists_of_prob_pos hpos
  have hnprime : n.Prime := by
    simp only [ostSample, ite_true, Finset.mem_filter] at hn
    exact hn.2
  have hz : z a (ostV P b n).toNat = k := by
    unfold ostScore at hnk; exact_mod_cast hnk
  have hk1 : 1 ≤ k := by omega
  refine ⟨n, hnprime, ?_, hz⟩
  by_contra hneg
  push Not at hneg
  have h0 : (ostV P b n).toNat = 0 := Int.toNat_of_nonpos (by unfold ostV; omega)
  rw [h0, ost_z_zero] at hz
  omega

end GelfondSarnak.LocalLaws
