import GelfondSarnak.PisotOrbits.Statements
import GelfondSarnak.PisotNumeration.CFCmQPair

/-!
# Lemma `ccost:pair-transfer` with the pair-correlation hypothesis (the paper)

Paper, Lemma `ccost:pair-transfer` ("Prime-pair transfer without a logarithmic loss") in the
paper's form (`CPairTransferStatement`): the hypothesis is the averaged pair correlation
`(log(2M)/M)² ∑_{p,p'} R_X(p,p';Y) ≤ E_b(X)` over the boxes, and the conclusion is
`X^{-1}|∑_{n∈I} u(n)F_X(n)| ≪_C b + (log X)^{-1} + √E_b(X)` uniformly in `X`, `b` and `I`.

The variant `PisotNumeration.cfcmq_pair_transfer` works with the bilinear `TypeIIEstimate` interface and
keeps a factor `log³(8X)` and terms `X^{-b/2}`, which are not uniform in `b`. Here the decomposition
(`PisotNumeration.cfcmq_log_sum_eq`, `cfcmq_bad_le`, `cfcmq_bad_split`, `cfcmq_main_eq_boxes`) is reused, and
three steps are new:

* the prime powers and the discrepancy `u(py) − u(p)u(y)` cost `O_C(X)` (`cpt_nonprime_le`,
  `cpt_disc_le`), from the convergent sum `∑ log d/(d√d)` (`cpt_logsum_le`), as in the paper
  ("since `∑_{p,j≥2}(log p)p^{-j} < ∞`");
* every dyadic box is bounded by Cauchy–Schwarz in `y` and the pair correlations
  (`cpt_box_le`): `|box| ≤ C² MY √E ≤ 2C²X√E`;
* for each `M` at most three `Y` satisfy `X/4 < MY < 2X` (`cpt_window`), so the main term is
  `O(C² X log X √E)` ("There are `O(log X)` relevant boxes, with a bounded number of `Y` for
  each `M`").

The last sentence of the lemma (the sufficient condition) is `cPairTransferSufficient_holds`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open Finset Real ArithmeticFunction GelfondSarnak.Arithmetic GelfondSarnak.PisotNumeration
open Filter Topology ComplexConjugate

/-! ### A convergent sum -/

/-- `log d/(d√d) ≤ 4 d^{-5/4}` for `d ≥ 1`. -/
theorem cpt_log_div_le (d : ℕ) (hd : 1 ≤ d) :
    Real.log d / ((d : ℝ) * √(d : ℝ)) ≤ 4 * (d : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : Real.log d ≤ (d : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) :=
    Real.log_le_rpow_div hd0.le (by norm_num)
  have h1 : (d : ℝ) * √(d : ℝ) = (d : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd0,
      Real.rpow_one]
  have h2 : 4 * (d : ℝ) ^ (-(5 / 4 : ℝ)) * (d : ℝ) ^ (3 / 2 : ℝ) = 4 * (d : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add hd0]; norm_num
  rw [h1, div_le_iff₀ (Real.rpow_pos_of_pos hd0 _), h2]
  linarith

theorem cpt_summable : Summable (fun n : ℕ => 4 * (n : ℝ) ^ (-(5 / 4 : ℝ))) :=
  (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 4

/-- The constant `4 ∑_n n^{-5/4}`. -/
def cptL : ℝ := ∑' n : ℕ, 4 * (n : ℝ) ^ (-(5 / 4 : ℝ))

theorem cptL_nonneg : 0 ≤ cptL := tsum_nonneg fun n => by positivity

/-- `∑_{0<d≤N} log d/(d√d) ≤ cptL`. -/
theorem cpt_logsum_le (N : ℕ) :
    ∑ d ∈ Ioc 0 N, Real.log d / ((d : ℝ) * √(d : ℝ)) ≤ cptL :=
  calc _ ≤ ∑ d ∈ Ioc 0 N, 4 * (d : ℝ) ^ (-(5 / 4 : ℝ)) :=
        sum_le_sum fun d hd => cpt_log_div_le d (mem_Ioc.mp hd).1
    _ ≤ cptL := cpt_summable.sum_le_tsum _ (fun n _ => by positivity)

/-- Paper, proof of `ccost:pair-transfer`: "Terms with `j ≥ 2` cost `O_C(X)`, since
`∑_{p,j≥2}(log p)p^{-j} < ∞`": `∑_{0<d≤N, d not prime} Λ(d)/d ≤ 4 + 2 cptL`. -/
theorem cpt_nonprime_le (N : ℕ) :
    ∑ d ∈ Ioc 0 N, (if d.Prime then 0 else Λ d) / d ≤ 4 + 2 * cptL := by
  have hab := cfcmq_abel_le (fun d => if d.Prime then 0 else Λ d)
    (fun j => 2 * √(j : ℝ) * Real.log j)
    (fun d => by split_ifs; exacts [le_rfl, vonMangoldt_nonneg])
    cfcmq_nonprime_partial_le 0 N (Nat.zero_le N)
  refine hab.trans (add_le_add ?_ ?_)
  · have hl : Real.log N ≤ 2 * √(N : ℝ) := by
      have := Real.log_le_rpow_div (Nat.cast_nonneg N) (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at this; linarith
    have hs : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    have hs0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hl hs0]
  · calc ∑ j ∈ Ioc 0 N, 2 * √(j : ℝ) * Real.log j / ((j : ℝ) * ((j : ℝ) + 1))
        ≤ ∑ j ∈ Ioc 0 N, 2 * (Real.log j / ((j : ℝ) * √(j : ℝ))) := by
          refine sum_le_sum fun j hj => ?_
          have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Ioc.mp hj).1
          have hj0 : (0 : ℝ) < j := by linarith
          have hsj : 0 < √(j : ℝ) := Real.sqrt_pos.mpr hj0
          have hsjj : √(j : ℝ) * √(j : ℝ) = j := Real.mul_self_sqrt hj0.le
          have hlj : 0 ≤ Real.log j := Real.log_nonneg hj1
          rw [div_le_iff₀ (by positivity)]
          have : 2 * (Real.log j / ((j : ℝ) * √(j : ℝ))) * ((j : ℝ) * ((j : ℝ) + 1)) =
              2 * Real.log j * (((j : ℝ) + 1) / √(j : ℝ)) := by
            field_simp
          rw [this]
          have h1 : √(j : ℝ) ≤ ((j : ℝ) + 1) / √(j : ℝ) := by
            rw [le_div_iff₀ hsj, hsjj]; linarith
          nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.log j)]
      _ = 2 * ∑ j ∈ Ioc 0 N, Real.log j / ((j : ℝ) * √(j : ℝ)) := by rw [mul_sum]
      _ ≤ 2 * cptL := by have := cpt_logsum_le N; linarith

/-! ### The discrepancy and the decomposition -/

/-- Paper, proof of `ccost:pair-transfer`: "The same estimate permits replacing `u(py)` by
`u(p)u(y)`; the discrepancy is supported on `p ∣ y`": the cost is at most `2C² N cptL`
(the first step is that of `PisotNumeration.cfcmq_disc_le`). -/
theorem cpt_disc_le (I : Finset ℕ) (N A B : ℕ) (u F : ℕ → ℂ)
    {C : ℝ} (hC : 1 ≤ C) (huC : ∀ n, ‖u n‖ ≤ C) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hI : ∀ n ∈ I, 1 ≤ n ∧ n ≤ N)
    (hu : ∀ p y : ℕ, p.Prime → 0 < y → ¬ p ∣ y → u (p * y) = u p * u y) :
    ‖∑ p ∈ cfcmqPs N A B, ∑ y ∈ Icc 1 N,
        (Λ p : ℂ) * (if p * y ∈ I then u (p * y) * F (p * y) else 0) - cfcmqMain I N A B u F‖ ≤
      2 * C ^ 2 * N * cptL := by
  have hC0 : 0 ≤ C := by linarith
  unfold cfcmqMain
  rw [← sum_sub_distrib]
  calc ‖∑ p ∈ cfcmqPs N A B, (∑ y ∈ Icc 1 N,
          (Λ p : ℂ) * (if p * y ∈ I then u (p * y) * F (p * y) else 0) -
        ∑ y ∈ Icc 1 N, (Real.log p : ℂ) * (if p * y ∈ I then u p * u y * F (p * y) else 0))‖
      ≤ ∑ p ∈ cfcmqPs N A B, ∑ y ∈ Icc 1 N,
          Real.log p * (if p ∣ y ∧ p * y ≤ N then 2 * C ^ 2 else 0) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        have hpP : p.Prime := (mem_filter.mp hp).2.1
        rw [← sum_sub_distrib]
        refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
        have hy0 : 0 < y := (mem_Icc.mp hy).1
        rw [vonMangoldt_apply_prime hpP, ← mul_sub]
        have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogp]
        refine mul_le_mul_of_nonneg_left ?_ hlogp
        by_cases hI' : p * y ∈ I
        · simp only [hI', ite_true]
          rw [← sub_mul]
          by_cases hdvd : p ∣ y
          · simp only [hdvd, (hI _ hI').2, and_self, ite_true]
            rw [norm_mul]
            have h1 : ‖u (p * y) - u p * u y‖ ≤ 2 * C ^ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_mul]
              have := huC (p * y); have := huC p; have := huC y
              nlinarith [norm_nonneg (u p), norm_nonneg (u y)]
            calc ‖u (p * y) - u p * u y‖ * ‖F (p * y)‖ ≤ 2 * C ^ 2 * 1 :=
                  mul_le_mul h1 (hF _) (norm_nonneg _) (by positivity)
              _ = _ := mul_one _
          · rw [hu p y hpP hy0 hdvd, sub_self, zero_mul, norm_zero]
            split_ifs <;> positivity
        · simp only [hI', ite_false, sub_self, norm_zero]
          split_ifs <;> positivity
    _ ≤ ∑ p ∈ cfcmqPs N A B, 2 * C ^ 2 * N * (Real.log p / ((p : ℝ) * √(p : ℝ))) := by
        refine sum_le_sum fun p hp => ?_
        have hp' := mem_filter.mp hp
        have hp1 : 1 ≤ p := (mem_Icc.mp hp'.1).1
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
        have hlogp0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
        have hcard := cfcmq_card_dvd_mul_le p N hp1
        have hs1 : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp1)
        have hss : √(p : ℝ) * √(p : ℝ) = p := Real.mul_self_sqrt hp0.le
        have hsp : √(p : ℝ) ≤ p := by nlinarith
        have hpp : (p : ℝ) * √(p : ℝ) ≤ (p : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hsp hp0.le
        calc Real.log p * ((((Icc 1 N).filter (fun y => p ∣ y ∧ p * y ≤ N)).card : ℝ) *
              (2 * C ^ 2))
            ≤ Real.log p * (((N : ℝ) / (p : ℝ) ^ 2) * (2 * C ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
                hlogp0
          _ = 2 * C ^ 2 * N * (Real.log p / (p : ℝ) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left hlogp0 (by positivity) hpp) (by positivity)
    _ = 2 * C ^ 2 * N * ∑ p ∈ cfcmqPs N A B, Real.log p / ((p : ℝ) * √(p : ℝ)) := by
        rw [mul_sum]
    _ ≤ 2 * C ^ 2 * N * cptL := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg ?_
          (fun d _ _ => ?_)).trans (cpt_logsum_le N)) (by positivity)
        · intro d hd
          have := mem_Icc.mp (mem_filter.mp hd).1
          exact mem_Ioc.mpr ⟨by omega, this.2⟩
        · have := Real.log_natCast_nonneg d; positivity

/-- Paper, proof of `ccost:pair-transfer` (the von Mangoldt decomposition, with the
discrepancy bound `cpt_disc_le`; otherwise as `PisotNumeration.cfcmq_decomp`). -/
theorem cpt_decomp (I : Finset ℕ) (N A B : ℕ) (hI : ∀ n ∈ I, 1 ≤ n ∧ n ≤ N) (u F : ℕ → ℂ)
    {C : ℝ} (hC : 1 ≤ C) (huC : ∀ n, ‖u n‖ ≤ C) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hu : ∀ p y : ℕ, p.Prime → 0 < y → ¬ p ∣ y → u (p * y) = u p * u y) :
    ‖∑ n ∈ I, (Real.log n : ℂ) * (u n * F n) - cfcmqMain I N A B u F‖ ≤
      C * N * (∑ d ∈ Ioc 0 A, Λ d / d + ∑ d ∈ Ioc B N, Λ d / d +
        ∑ d ∈ Ioc A N, (if d.Prime then 0 else Λ d) / d) +
      2 * C ^ 2 * N * cptL := by
  have hC0 : 0 ≤ C := by linarith
  rw [cfcmq_log_sum_eq I N hI, ← sum_filter_add_sum_filter_not (Icc 1 N)
    (fun d => d ∈ cfcmqPs N A B)]
  have hPs : (Icc 1 N).filter (fun d => d ∈ cfcmqPs N A B) = cfcmqPs N A B := by
    ext d; simp only [mem_filter, cfcmqPs]; tauto
  rw [hPs, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · have hbad := cfcmq_bad_le I N hI (cfcmqPs N A B) (fun n => u n * F n) (C := C) hC0
      (fun n => by
        rw [norm_mul]
        calc ‖u n‖ * ‖F n‖ ≤ C * 1 := mul_le_mul (huC n) (hF n) (norm_nonneg _) hC0
          _ = C := mul_one C)
    refine hbad.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact cfcmq_bad_split N A B
  · exact cpt_disc_le I N A B u F hC huC hF hI hu

/-! ### One box by Cauchy–Schwarz -/

/-- The `y ∈ [Y, 2Y)` with `my, m'y ∈ I`: "After expansion the permitted interval is
`[Y,2Y) ∩ I/p ∩ I/p'`". -/
def cptJ {X : ℝ} (I : SummationInterval X) (m m' Y : ℕ) : SummationInterval (Y : ℝ) where
  indices := (Ico Y (2 * Y)).filter (fun y => m * y ∈ I.indices ∧ m' * y ∈ I.indices)
  orderConnected := by
    refine ⟨fun a ha c hc y hy => ?_⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_Ico] at ha hc ⊢
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨⟨by omega, by omega⟩, I.orderConnected.out ha.2.1 hc.2.1
      ⟨Nat.mul_le_mul_left m hy1, Nat.mul_le_mul_left m hy2⟩,
      I.orderConnected.out ha.2.2 hc.2.2
      ⟨Nat.mul_le_mul_left m' hy1, Nat.mul_le_mul_left m' hy2⟩⟩
  lower := fun y hy => by
    have := (mem_Ico.mp (mem_filter.mp hy).1).1
    exact_mod_cast this
  upper := fun y hy => by
    have := (mem_Ico.mp (mem_filter.mp hy).1).2
    exact_mod_cast this

/-- `|∑_{y∈[Y,2Y)} [my ∈ I]F(my) · conj([m'y ∈ I]F(m'y))| ≤ Y R_X(m, m'; Y)`. -/
theorem cpt_inner_le {X : ℝ} (I : SummationInterval X) {F : ℕ → ℂ}
    (hF : ∀ n : ℕ, X ≤ (n : ℝ) → (n : ℝ) < 2 * X → ‖F n‖ ≤ 1) (m m' Y : ℕ) (hY : 1 ≤ Y) :
    ‖∑ y ∈ Ico Y (2 * Y), (if m * y ∈ I.indices then F (m * y) else 0) *
        conj (if m' * y ∈ I.indices then F (m' * y) else 0)‖ ≤
      (Y : ℝ) * cptCorr F X m m' Y := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have heq : ∑ y ∈ Ico Y (2 * Y), (if m * y ∈ I.indices then F (m * y) else 0) *
        conj (if m' * y ∈ I.indices then F (m' * y) else 0) =
      ∑ y ∈ (cptJ I m m' Y).indices, F (m * y) * conj (F (m' * y)) := by
    simp only [cptJ, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases ha : m * y ∈ I.indices <;> by_cases hb : m' * y ∈ I.indices <;> simp [ha, hb]
  rw [heq, cptCorr, ← mul_assoc, mul_inv_cancel₀ hY0.ne', one_mul]
  refine le_csSup ⟨((⌊2 * (Y : ℝ)⌋₊ + 1 : ℕ) : ℝ), ?_⟩ ⟨cptJ I m m' Y, fun y hy => ?_, rfl⟩
  · rintro r ⟨J, hJ, rfl⟩
    have hsub : J.indices ⊆ range (⌊2 * (Y : ℝ)⌋₊ + 1) := fun y hy => by
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor (J.upper y hy).le
    calc ‖∑ y ∈ J.indices, F (m * y) * conj (F (m' * y))‖
        ≤ ∑ y ∈ J.indices, ‖F (m * y) * conj (F (m' * y))‖ := norm_sum_le _ _
      _ ≤ ∑ _y ∈ J.indices, (1 : ℝ) := sum_le_sum fun y hy => by
          obtain ⟨a1, a2, a3, a4⟩ := hJ y hy
          rw [norm_mul, Complex.norm_conj]
          have h1 := hF _ a1 a2
          have h2 := hF _ a3 a4
          nlinarith [norm_nonneg (F (m * y)), norm_nonneg (F (m' * y))]
      _ = (J.indices.card : ℝ) := by simp
      _ ≤ _ := by
          have := (card_le_card hsub).trans (card_range _).le
          exact_mod_cast this
  · have hy' := (mem_filter.mp hy).2
    exact ⟨I.lower _ hy'.1, I.upper _ hy'.1, I.lower _ hy'.2, I.upper _ hy'.2⟩

theorem cptCorr_nonneg (F : ℕ → ℂ) (X : ℝ) (m m' : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    0 ≤ cptCorr F X m m' Y := by
  refine mul_nonneg (inv_nonneg.mpr hY) (Real.sSup_nonneg ?_)
  rintro r ⟨J, -, rfl⟩
  exact norm_nonneg _

/-- Paper, proof of `ccost:pair-transfer` (one dyadic box): "With `a_p = u(p) log p` and the
middle-prime restriction included, Cauchy–Schwarz in `y` bounds a box sum squared by
`C²Y ∑_y |∑_p a_p F_X(py)|² ≪_C Y² log²(2M) ∑_{p,p'} R_X(p,p';Y) ≪_C (MY)² E_b(X)`." Explicitly
`|box| ≤ C² MY √E ≤ 2C²X√E`; boxes outside `X/4 < MY < 2X` (or violating `M, Y > X^b/2`)
contain no middle prime `p` with `py ∈ I`. -/
theorem cpt_box_le {X b E C : ℝ} (hX : 2 ≤ X) (hb0 : 0 < b) (hb1 : b < 1) (hC : 1 ≤ C)
    (I : SummationInterval X) {u F : ℕ → ℂ} (huC : ∀ n, ‖u n‖ ≤ C)
    (hF : ∀ n : ℕ, X ≤ (n : ℝ) → (n : ℝ) < 2 * X → ‖F n‖ ≤ 1)
    (hyp : CPairBoxHyp F X b E) (M Y : ℕ) (hM : 1 ≤ M) (hY : 1 ≤ Y) :
    ‖typeIISum F I M Y (cfcmqAlpha ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊ u) u‖ ≤
      if X / 4 < (M : ℝ) * Y ∧ (M : ℝ) * Y < 2 * X then 2 * C ^ 2 * X * √E else 0 := by
  have hX0 : 0 < X := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  set α := cfcmqAlpha ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊ u with hα
  by_cases hcond : X ^ b / 2 < (M : ℝ) ∧ X ^ b / 2 < (Y : ℝ) ∧ X / 4 < (M : ℝ) * Y ∧
      (M : ℝ) * Y < 2 * X
  · obtain ⟨h1, h2, h3, h4⟩ := hcond
    rw [ite_eq_left ⟨h3, h4⟩]
    have hH := hyp M Y h1 h2 h3 h4
    set P := cptPrimes (M : ℝ) with hP
    set R : ℕ → ℕ → ℝ := fun m m' => cptCorr F X m m' Y with hR
    have hR0 : ∀ m m', 0 ≤ R m m' := fun m m' => cptCorr_nonneg F X m m' Y (by positivity)
    have hlog2M : 0 < Real.log (2 * M) := Real.log_pos (by linarith)
    set S := ∑ p ∈ P, ∑ p' ∈ P, R p p' with hS
    have hS0 : 0 ≤ S := sum_nonneg fun p _ => sum_nonneg fun p' _ => hR0 p p'
    have hE0 : 0 ≤ E := le_trans (by positivity) hH
    have hSE : Real.log (2 * M) ^ 2 * S ≤ (M : ℝ) ^ 2 * E := by
      have hM0 : (0 : ℝ) < M := by linarith
      have : (Real.log (2 * M) / M) ^ 2 * S * (M : ℝ) ^ 2 = Real.log (2 * M) ^ 2 * S := by
        field_simp
      rw [← this]
      have := mul_le_mul_of_nonneg_right hH (sq_nonneg (M : ℝ))
      linarith
    -- the inner sums `G y`
    set T : ℕ → ℕ → ℂ := fun m y => if m * y ∈ I.indices then F (m * y) else 0 with hT
    set G : ℕ → ℂ := fun y => ∑ m ∈ Ico M (2 * M), α m * T m y with hG
    have hbox : typeIISum F I M Y α u = ∑ y ∈ Ico Y (2 * Y), u y * G y := by
      unfold typeIISum
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [hG, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      simp only [hT]; ring
    -- membership of the middle primes
    have hPmem : ∀ m ∈ Ico M (2 * M), m ∈ cfcmqPs ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊ → m ∈ P := by
      intro m hm hmP
      have hm' := mem_Ico.mp hm
      have hpr := (mem_filter.mp hmP).2.1
      have hm1 : (M : ℝ) ≤ m := by exact_mod_cast hm'.1
      have hm2 : (m : ℝ) < 2 * M := by exact_mod_cast hm'.2
      simp only [hP, cptPrimes, mem_filter, mem_range]
      exact ⟨Nat.lt_ceil.mpr hm2, hpr, hm1, hm2⟩
    have hPsub : P ⊆ Ico M (2 * M) := by
      intro m hm
      simp only [hP, cptPrimes, mem_filter, mem_range] at hm
      obtain ⟨-, -, hm1, hm2⟩ := hm
      have : M ≤ m := by exact_mod_cast hm1
      have : m < 2 * M := by exact_mod_cast hm2
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have hαzero : ∀ m, m ∉ cfcmqPs ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊ → α m = 0 := by
      intro m hm; simp [hα, cfcmqAlpha, hm]
    -- the expansion of `∑ |G y|²`
    have hGexp : ((∑ y ∈ Ico Y (2 * Y), ‖G y‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Ico M (2 * M), ∑ m' ∈ Ico M (2 * M),
          α m * conj (α m') * ∑ y ∈ Ico Y (2 * Y), T m y * conj (T m' y) := by
      push_cast
      calc ∑ y ∈ Ico Y (2 * Y), (‖G y‖ : ℂ) ^ 2
          = ∑ y ∈ Ico Y (2 * Y), ∑ m ∈ Ico M (2 * M), ∑ m' ∈ Ico M (2 * M),
              α m * T m y * (conj (α m') * conj (T m' y)) := by
            refine sum_congr rfl fun y _ => ?_
            rw [← Complex.mul_conj', hG, map_sum, sum_mul_sum]
            simp only [map_mul]
        _ = ∑ m ∈ Ico M (2 * M), ∑ y ∈ Ico Y (2 * Y), ∑ m' ∈ Ico M (2 * M),
              α m * T m y * (conj (α m') * conj (T m' y)) := sum_comm
        _ = ∑ m ∈ Ico M (2 * M), ∑ m' ∈ Ico M (2 * M), ∑ y ∈ Ico Y (2 * Y),
              α m * T m y * (conj (α m') * conj (T m' y)) :=
            sum_congr rfl fun m _ => sum_comm
        _ = _ := by
            refine sum_congr rfl fun m _ => sum_congr rfl fun m' _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun y _ => by ring
    have hGsq : ∑ y ∈ Ico Y (2 * Y), ‖G y‖ ^ 2 ≤
        (C * Real.log (2 * M)) ^ 2 * Y * S := by
      have hnn : 0 ≤ ∑ y ∈ Ico Y (2 * Y), ‖G y‖ ^ 2 := sum_nonneg fun y _ => by positivity
      have hnorm : ∑ y ∈ Ico Y (2 * Y), ‖G y‖ ^ 2 =
          ‖((∑ y ∈ Ico Y (2 * Y), ‖G y‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [hnorm, hGexp]
      have hterm : ∀ m ∈ Ico M (2 * M), ∑ m' ∈ Ico M (2 * M),
          ‖α m * conj (α m') * ∑ y ∈ Ico Y (2 * Y), T m y * conj (T m' y)‖ ≤
          if m ∈ P then ∑ p' ∈ P, (C * Real.log (2 * M)) ^ 2 * (Y * R m p') else 0 := by
        intro m hm
        by_cases hmP : m ∈ cfcmqPs ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊
        · rw [ite_eq_left (hPmem m hm hmP)]
          calc ∑ m' ∈ Ico M (2 * M),
                ‖α m * conj (α m') * ∑ y ∈ Ico Y (2 * Y), T m y * conj (T m' y)‖
              ≤ ∑ m' ∈ Ico M (2 * M),
                  if m' ∈ P then (C * Real.log (2 * M)) ^ 2 * (Y * R m m') else 0 := by
                refine sum_le_sum fun m' hm' => ?_
                by_cases hm'P : m' ∈ cfcmqPs ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊
                · rw [ite_eq_left (hPmem m' hm' hm'P), norm_mul, norm_mul, Complex.norm_conj]
                  have ha := cfcmq_alpha_norm_le ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊ hC0 huC hm
                  have ha' :=
                    cfcmq_alpha_norm_le ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊ hC0 huC hm'
                  have hin := cpt_inner_le I hF m m' Y hY
                  rw [sq]
                  refine mul_le_mul (mul_le_mul ha ha' (norm_nonneg _) (by positivity)) hin
                    (norm_nonneg _) (by positivity)
                · rw [hαzero m' hm'P, _root_.map_zero, mul_zero, zero_mul, norm_zero]
                  split_ifs
                  · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hR0 _ _))
                  · exact le_rfl
            _ = ∑ p' ∈ P, (C * Real.log (2 * M)) ^ 2 * (Y * R m p') := by
                rw [sum_ite_mem, inter_eq_right.mpr hPsub]
        · have : ∀ m' ∈ Ico M (2 * M),
              ‖α m * conj (α m') * ∑ y ∈ Ico Y (2 * Y), T m y * conj (T m' y)‖ = 0 :=
            fun m' _ => by rw [hαzero m hmP, zero_mul, zero_mul, norm_zero]
          rw [sum_congr rfl this, sum_const_zero]
          split_ifs
          · exact sum_nonneg fun p' _ =>
              mul_nonneg (by positivity) (mul_nonneg (by positivity) (hR0 _ _))
          · exact le_rfl
      calc ‖∑ m ∈ Ico M (2 * M), ∑ m' ∈ Ico M (2 * M),
            α m * conj (α m') * ∑ y ∈ Ico Y (2 * Y), T m y * conj (T m' y)‖
          ≤ ∑ m ∈ Ico M (2 * M), ∑ m' ∈ Ico M (2 * M),
            ‖α m * conj (α m') * ∑ y ∈ Ico Y (2 * Y), T m y * conj (T m' y)‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun m _ => norm_sum_le _ _)
        _ ≤ ∑ m ∈ Ico M (2 * M),
            if m ∈ P then ∑ p' ∈ P, (C * Real.log (2 * M)) ^ 2 * (Y * R m p') else 0 :=
            sum_le_sum hterm
        _ = ∑ p ∈ P, ∑ p' ∈ P, (C * Real.log (2 * M)) ^ 2 * (Y * R p p') := by
            rw [sum_ite_mem, inter_eq_right.mpr hPsub]
        _ = (C * Real.log (2 * M)) ^ 2 * Y * S := by
            rw [hS, mul_sum]
            refine sum_congr rfl fun p _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun p' _ => by ring
    -- Cauchy–Schwarz in `y`
    have hcard : ((Ico Y (2 * Y)).card : ℝ) = Y := by
      rw [Nat.card_Ico]; push_cast [show 2 * Y - Y = Y by omega]; ring
    have hsum1 : ‖typeIISum F I M Y α u‖ ≤ C * ∑ y ∈ Ico Y (2 * Y), ‖G y‖ := by
      rw [hbox, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (huC y) (norm_nonneg _)
    have hCS := sq_sum_le_card_mul_sum_sq (s := Ico Y (2 * Y)) (f := fun y => ‖G y‖)
    rw [hcard] at hCS
    have hsq : ‖typeIISum F I M Y α u‖ ^ 2 ≤ (C ^ 2 * M * Y * √E) ^ 2 := by
      have hG0 : 0 ≤ ∑ y ∈ Ico Y (2 * Y), ‖G y‖ := sum_nonneg fun y _ => norm_nonneg _
      calc ‖typeIISum F I M Y α u‖ ^ 2 ≤ (C * ∑ y ∈ Ico Y (2 * Y), ‖G y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsum1 2
        _ = C ^ 2 * (∑ y ∈ Ico Y (2 * Y), ‖G y‖) ^ 2 := by ring
        _ ≤ C ^ 2 * (Y * ((C * Real.log (2 * M)) ^ 2 * Y * S)) := by
            refine mul_le_mul_of_nonneg_left (hCS.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left hGsq (by positivity)
        _ = C ^ 4 * Y ^ 2 * (Real.log (2 * M) ^ 2 * S) := by ring
        _ ≤ C ^ 4 * Y ^ 2 * ((M : ℝ) ^ 2 * E) :=
            mul_le_mul_of_nonneg_left hSE (by positivity)
        _ = (C ^ 2 * M * Y * √E) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hE0]; ring
    have hle : ‖typeIISum F I M Y α u‖ ≤ C ^ 2 * M * Y * √E :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
    refine hle.trans ?_
    have : C ^ 2 * M * Y * √E = C ^ 2 * √E * ((M : ℝ) * Y) := by ring
    rw [this, show 2 * C ^ 2 * X * √E = C ^ 2 * √E * (2 * X) by ring]
    exact mul_le_mul_of_nonneg_left h4.le (by positivity)
  · have hzero : typeIISum F I M Y α u = 0 := by
      unfold typeIISum
      refine sum_eq_zero fun m hm => sum_eq_zero fun y hy => ?_
      by_cases hp : m ∈ cfcmqPs ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊
      · by_cases hmy : m * y ∈ I.indices
        · exfalso
          apply hcond
          have hp' := (mem_filter.mp hp).2
          have hA : X ^ b < (m : ℝ) := Nat.lt_of_floor_lt hp'.2.1
          have hB : (m : ℝ) ≤ X ^ (1 - b) :=
            (Nat.le_floor_iff (Real.rpow_nonneg hX0.le _)).mp hp'.2.2
          have hlow : X ≤ (m : ℝ) * y := by exact_mod_cast I.lower _ hmy
          have hup : (m : ℝ) * y < 2 * X := by exact_mod_cast I.upper _ hmy
          have hm' := mem_Ico.mp hm
          have hy' := mem_Ico.mp hy
          have hm1 : (M : ℝ) ≤ m := by exact_mod_cast hm'.1
          have hm2 : (m : ℝ) < 2 * M := by exact_mod_cast hm'.2
          have hy1 : (Y : ℝ) ≤ y := by exact_mod_cast hy'.1
          have hy2 : (y : ℝ) < 2 * Y := by exact_mod_cast hy'.2
          have hsplit : X ^ b * X ^ (1 - b) = X := by
            rw [← Real.rpow_add hX0]; simp
          have hXb : 0 < X ^ b := Real.rpow_pos_of_pos hX0 _
          have hm0 : (0 : ℝ) < m := by linarith
          have hyb : X ^ b ≤ (y : ℝ) := by
            by_contra hcon
            push Not at hcon
            have : (m : ℝ) * y < X ^ (1 - b) * X ^ b := by
              calc (m : ℝ) * y < m * X ^ b := mul_lt_mul_of_pos_left hcon hm0
                _ ≤ X ^ (1 - b) * X ^ b := mul_le_mul_of_nonneg_right hB hXb.le
            nlinarith
          refine ⟨by linarith, by linarith, ?_, ?_⟩
          · nlinarith
          · nlinarith
        · simp [hmy]
      · simp [hα, cfcmqAlpha, hp]
    rw [hzero, norm_zero]
    split_ifs <;> positivity

/-! ### The dyadic boxes -/

/-- A set of exponents `j` with all `2^j` in a window of ratio `8` has at most three elements. -/
theorem cpt_window (s : Finset ℕ) (hs : ∀ j ∈ s, ∀ j' ∈ s, j' < j + 3) : s.card ≤ 3 := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  · have hsub : s ⊆ Ico (s.min' h) (s.min' h + 3) := fun j hj =>
      mem_Ico.mpr ⟨s.min'_le j hj, hs _ (s.min'_mem h) j hj⟩
    exact (card_le_card hsub).trans (by simp)

/-- "with a bounded number of `Y` for each `M`": for fixed `M = 2^i` at most three dyadic
`Y = 2^j` satisfy `X/4 < MY < 2X`. -/
theorem cpt_count_le {X B : ℝ} (hB : 0 ≤ B) (i J : ℕ) :
    ∑ j ∈ range J, (if X / 4 < ((2 ^ i : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ∧
      ((2 ^ i : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) < 2 * X then B else 0) ≤ 3 * B := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hB
  have hc := cpt_window ((range J).filter fun j => X / 4 < ((2 ^ i : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ∧
      ((2 ^ i : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) < 2 * X) (fun j hj j' hj' => by
    simp only [mem_filter] at hj hj'
    by_contra hcon
    push Not at hcon
    have hp : (2 : ℝ) ^ (j + 3) ≤ 2 ^ j' := pow_le_pow_right₀ (by norm_num) hcon
    have h2i : (0 : ℝ) < 2 ^ i := by positivity
    push_cast at hj hj'
    have : (2 : ℝ) ^ i * 2 ^ (j + 3) ≤ 2 ^ i * 2 ^ j' := mul_le_mul_of_nonneg_left hp h2i.le
    rw [pow_add] at this
    nlinarith [hj.2.1, hj'.2.2])
  exact_mod_cast hc

/-- Paper, proof of `ccost:pair-transfer` (the sum over the dyadic boxes): "There are
`O(log X)` relevant boxes, with a bounded number of `Y` for each `M`":
`|main| ≤ J · 3 · 2C²X√E` with `J = log₂⌊2X⌋ + 1`. -/
theorem cpt_main_le {X b E C : ℝ} (hX : 2 ≤ X) (hb0 : 0 < b) (hb1 : b < 1) (hC : 1 ≤ C)
    (I : SummationInterval X) {u F : ℕ → ℂ} (huC : ∀ n, ‖u n‖ ≤ C)
    (hF : ∀ n : ℕ, X ≤ (n : ℝ) → (n : ℝ) < 2 * X → ‖F n‖ ≤ 1)
    (hyp : CPairBoxHyp F X b E) :
    ‖cfcmqMain I.indices ⌊2 * X⌋₊ ⌊X ^ b⌋₊ ⌊X ^ (1 - b)⌋₊ u F‖ ≤
      ((Nat.log 2 ⌊2 * X⌋₊ + 1 : ℕ) : ℝ) * (3 * (2 * C ^ 2 * X * √E)) := by
  set J := Nat.log 2 ⌊2 * X⌋₊ + 1 with hJ
  have hNJ : ⌊2 * X⌋₊ < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) _
  rw [cfcmq_main_eq_boxes I _ _ _ J hNJ (cfcmq_interval_range (by linarith) I) u F]
  have hB : 0 ≤ 2 * C ^ 2 * X * √E := by have : 0 < X := by linarith
                                         positivity
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun i _ => (norm_sum_le _ _).trans ((sum_le_sum fun j _ =>
    cpt_box_le hX hb0 hb1 hC I huC hF hyp _ _ Nat.one_le_two_pow Nat.one_le_two_pow).trans
    (cpt_count_le hB i J))).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

/-! ### The explicit inequality and the lemma -/

/-- Paper, Lemma `ccost:pair-transfer`, explicit form at one scale: for `X ≥ 2`,
`0 < b ≤ 1/4`, `C ≥ 1`, `|u| ≤ C` with `u(py) = u(p)u(y)` for primes `p ∤ y`, `|F| ≤ 1` on
`[X, 2X)` and the pair-correlation hypothesis with `E`,
`|∑_{n∈I} u(n)F(n)| log X ≤ C²X(54 + 8 cptL + 22 b log X) + 18 C² X log(2X) √E`. -/
theorem cpt_explicit {X b E C : ℝ} (hX : 2 ≤ X) (hb0 : 0 < b) (hb1 : b ≤ 1 / 4) (hC : 1 ≤ C)
    (I : SummationInterval X) {u F : ℕ → ℂ} (huC : ∀ n, ‖u n‖ ≤ C)
    (hF : ∀ n : ℕ, X ≤ (n : ℝ) → (n : ℝ) < 2 * X → ‖F n‖ ≤ 1)
    (hu : ∀ p y : ℕ, p.Prime → 0 < y → ¬ p ∣ y → u (p * y) = u p * u y)
    (hyp : CPairBoxHyp F X b E) :
    ‖∑ n ∈ I.indices, u n * F n‖ * Real.log X ≤
      C ^ 2 * X * (54 + 8 * cptL + 22 * b * Real.log X) +
        18 * C ^ 2 * X * Real.log (2 * X) * √E := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hCC : C ≤ C ^ 2 := by nlinarith
  have hL := cptL_nonneg
  set A := ⌊X ^ b⌋₊ with hA
  set B := ⌊X ^ (1 - b)⌋₊ with hB
  set N := ⌊2 * X⌋₊ with hN
  have hNX : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hI := cfcmq_interval_range hX1 I
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlog2X : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  -- the truncation of `F` to `[X, 2X)`
  set F' : ℕ → ℂ := fun n => if X ≤ (n : ℝ) ∧ (n : ℝ) < 2 * X then F n else 0 with hF'
  have hF'1 : ∀ n, ‖F' n‖ ≤ 1 := fun n => by
    simp only [hF']
    split_ifs with h
    · exact hF n h.1 h.2
    · simp
  have hFI : ∀ n ∈ I.indices, F' n = F n := fun n hn => by
    simp only [hF', ite_eq_left (⟨I.lower n hn, I.upper n hn⟩ : X ≤ (n : ℝ) ∧ (n : ℝ) < 2 * X)]
  have hsumF : ∑ n ∈ I.indices, u n * F n = ∑ n ∈ I.indices, u n * F' n :=
    sum_congr rfl fun n hn => by rw [hFI n hn]
  have hmainF : cfcmqMain I.indices N A B u F' = cfcmqMain I.indices N A B u F := by
    unfold cfcmqMain
    refine sum_congr rfl fun p _ => sum_congr rfl fun y _ => ?_
    by_cases h : p * y ∈ I.indices
    · rw [ite_eq_left h, ite_eq_left h, hFI _ h]
    · rw [ite_eq_right h, ite_eq_right h]
  -- the first step: `log X` against `log n`
  have hsplit : (Real.log X : ℂ) * ∑ n ∈ I.indices, u n * F' n =
      ∑ n ∈ I.indices, (Real.log n : ℂ) * (u n * F' n) +
        ∑ n ∈ I.indices, ((Real.log X : ℂ) - Real.log n) * (u n * F' n) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  have hfirst : ‖∑ n ∈ I.indices, ((Real.log X : ℂ) - Real.log n) * (u n * F' n)‖ ≤
      2 * Real.log 2 * C * X := by
    refine (norm_sum_le _ _).trans ?_
    have hcard : ((I.indices.card : ℕ) : ℝ) ≤ 2 * X := by
      have : I.indices ⊆ Icc 1 N := fun n hn => mem_Icc.mpr (hI n hn)
      have h := card_le_card this
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      exact (Nat.cast_le.mpr h).trans hNX
    calc ∑ n ∈ I.indices, ‖((Real.log X : ℂ) - Real.log n) * (u n * F' n)‖
        ≤ ∑ _n ∈ I.indices, Real.log 2 * C := by
          refine sum_le_sum fun n hn => ?_
          have hlow := I.lower n hn
          have hup := I.upper n hn
          have hn0 : (0 : ℝ) < n := by linarith
          have h1 : Real.log X ≤ Real.log n := Real.log_le_log hX0 hlow
          have h2 : Real.log n ≤ Real.log 2 + Real.log X := by
            rw [← Real.log_mul (by norm_num) hX0.ne']
            exact Real.log_le_log hn0 hup.le
          rw [norm_mul, norm_mul]
          have h3 : ‖((Real.log X : ℂ) - Real.log n)‖ ≤ Real.log 2 := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
              abs_of_nonneg (by linarith)]
            linarith
          have h4 : ‖u n‖ * ‖F' n‖ ≤ C := by
            calc ‖u n‖ * ‖F' n‖ ≤ C * 1 := mul_le_mul (huC n) (hF'1 n) (norm_nonneg _) hC0
              _ = C := mul_one C
          exact mul_le_mul h3 h4 (by positivity) (Real.log_nonneg (by norm_num))
      _ = (I.indices.card : ℝ) * (Real.log 2 * C) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * X * (Real.log 2 * C) := by
          have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  -- the decomposition and the boxes
  have hdec := cpt_decomp I.indices N A B hI u F' hC huC hF'1 hu
  rw [hmainF] at hdec
  have hmain := cpt_main_le hX hb0 (by linarith) hC I huC hF hyp
  have hS12 := cfcmq_S12_le hX hb0 hb1
  have hS3 : ∑ d ∈ Ioc A N, (if d.Prime then 0 else Λ d) / d ≤ 4 + 2 * cptL := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le A))
      (fun d _ _ => ?_)) (cpt_nonprime_le N)
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    split_ifs; exacts [le_rfl, vonMangoldt_nonneg]
  have hJ := cfcmq_J_le hX
  have hK := cfcmqK_le
  have hK0 := cfcmqK_pos
  have hl2 := Real.log_two_lt_d9
  -- the bad divisors
  have hbad : C * N * (∑ d ∈ Ioc 0 A, Λ d / d + ∑ d ∈ Ioc B N, Λ d / d +
      ∑ d ∈ Ioc A N, (if d.Prime then 0 else Λ d) / d) ≤
      C ^ 2 * (2 * X) * (26 + 2 * cptL + 11 * b * Real.log X) := by
    have hsum : ∑ d ∈ Ioc 0 A, Λ d / d + ∑ d ∈ Ioc B N, Λ d / d +
        ∑ d ∈ Ioc A N, (if d.Prime then 0 else Λ d) / d ≤
        26 + 2 * cptL + 11 * b * Real.log X := by
      have : cfcmqK * (4 + 2 * b * Real.log X) ≤ 22 + 11 * b * Real.log X := by
        have : 0 ≤ b * Real.log X := by positivity
        nlinarith
      linarith
    have hnn : 0 ≤ ∑ d ∈ Ioc 0 A, Λ d / d + ∑ d ∈ Ioc B N, Λ d / d +
        ∑ d ∈ Ioc A N, (if d.Prime then 0 else Λ d) / d := by
      refine add_nonneg (add_nonneg ?_ ?_) ?_ <;>
        refine sum_nonneg fun d _ => div_nonneg ?_ (Nat.cast_nonneg _)
      · exact vonMangoldt_nonneg
      · exact vonMangoldt_nonneg
      · split_ifs; exacts [le_rfl, vonMangoldt_nonneg]
    exact mul_le_mul (mul_le_mul hCC hNX (Nat.cast_nonneg _) (by positivity)) hsum hnn
      (by positivity)
  have hdisc : 2 * C ^ 2 * N * cptL ≤ 4 * C ^ 2 * X * cptL := by
    have : 2 * C ^ 2 * N * cptL ≤ 2 * C ^ 2 * (2 * X) * cptL := by gcongr
    linarith
  have hmain' : ((Nat.log 2 N + 1 : ℕ) : ℝ) * (3 * (2 * C ^ 2 * X * √E)) ≤
      18 * C ^ 2 * X * Real.log (2 * X) * √E := by
    have h0 : 0 ≤ 3 * (2 * C ^ 2 * X * √E) := by positivity
    calc _ ≤ 3 * Real.log (2 * X) * (3 * (2 * C ^ 2 * X * √E)) :=
          mul_le_mul_of_nonneg_right hJ h0
      _ = _ := by ring
  -- assembly
  have htotal : ‖∑ n ∈ I.indices, (Real.log n : ℂ) * (u n * F' n)‖ ≤
      C ^ 2 * (2 * X) * (26 + 2 * cptL + 11 * b * Real.log X) + 4 * C ^ 2 * X * cptL +
        18 * C ^ 2 * X * Real.log (2 * X) * √E := by
    have h := norm_sub_norm_le (∑ n ∈ I.indices, (Real.log n : ℂ) * (u n * F' n))
      (cfcmqMain I.indices N A B u F)
    linarith [hmain.trans hmain']
  have hlhs : ‖∑ n ∈ I.indices, u n * F n‖ * Real.log X =
      ‖(Real.log X : ℂ) * ∑ n ∈ I.indices, u n * F' n‖ := by
    rw [hsumF, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogX0, mul_comm]
  rw [hlhs, hsplit]
  refine (norm_add_le _ _).trans ?_
  have hl2' : 2 * Real.log 2 * C * X ≤ 2 * C ^ 2 * X := by
    have : 2 * Real.log 2 * C * X ≤ 2 * 1 * C * X := by gcongr; linarith
    nlinarith
  nlinarith [htotal, hfirst]

/-- `CoprimeMultiplicative` gives the form `u(py) = u(p)u(y)` for primes `p ∤ y`. -/
theorem cpt_mult_prime {u : ℕ → ℂ} (hu : Morphic.CoprimeMultiplicative u) :
    ∀ p y : ℕ, p.Prime → 0 < y → ¬ p ∣ y → u (p * y) = u p * u y :=
  fun p y hp hy hpy => hu p y hp.pos hy ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpy)

/-- Paper: Lemma `ccost:pair-transfer` ("Prime-pair transfer without a logarithmic loss"),
main assertion: `X^{-1}|∑_{n∈I} u(n)F_X(n)| ≪_C b + (log X)^{-1} + √E_b(X)`, with the constant
`K = max(C,1)² (112 + 8 cptL)`. -/
theorem cPairTransfer_holds : CPairTransferStatement := by
  intro C _hC
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right C 1
  have hL := cptL_nonneg
  refine ⟨C' ^ 2 * (112 + 8 * cptL), by positivity, ?_⟩
  intro X b E hX hb0 hb1 F hF hyp u hmult huC I
  have huC' : ∀ n, ‖u n‖ ≤ C' := fun n => (huC n).trans (le_max_left _ _)
  have h := cpt_explicit hX hb0 (by linarith) hC'1 I huC' hF (cpt_mult_prime hmult) hyp
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hl2X : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    have : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    linarith
  have hsE : 0 ≤ √E := Real.sqrt_nonneg E
  set S := ‖∑ n ∈ I.indices, u n * F n‖ with hS
  have hS0 : 0 ≤ S := norm_nonneg _
  have hC2 : 1 ≤ C' ^ 2 := one_le_pow₀ hC'1
  -- `S log X ≤ X K (1 + b log X + √E log X)`
  have hkey : S * Real.log X ≤
      X * (C' ^ 2 * (112 + 8 * cptL)) * (1 + b * Real.log X + √E * Real.log X) := by
    refine h.trans ?_
    have h1 : 18 * C' ^ 2 * X * Real.log (2 * X) * √E ≤ 36 * C' ^ 2 * X * (√E * Real.log X) := by
      have : 0 ≤ 18 * C' ^ 2 * X * √E := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hl2X this]
    have hbl : 0 ≤ b * Real.log X := by positivity
    have hel : 0 ≤ √E * Real.log X := by positivity
    have hX2 : 0 ≤ C' ^ 2 * X := by positivity
    have e1 : C' ^ 2 * X * (54 + 8 * cptL) ≤ C' ^ 2 * X * (112 + 8 * cptL) :=
      mul_le_mul_of_nonneg_left (by linarith) hX2
    have e2 : C' ^ 2 * X * (22 * (b * Real.log X)) ≤
        C' ^ 2 * X * ((112 + 8 * cptL) * (b * Real.log X)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hbl) hX2
    have e3 : C' ^ 2 * X * (36 * (√E * Real.log X)) ≤
        C' ^ 2 * X * ((112 + 8 * cptL) * (√E * Real.log X)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hel) hX2
    nlinarith [e1, e2, e3, h1]
  -- divide by `X log X`
  rw [inv_mul_le_iff₀ hX0]
  refine le_of_mul_le_mul_right ?_ hlog
  have : X * (C' ^ 2 * (112 + 8 * cptL) * (b + (Real.log X)⁻¹ + √E)) * Real.log X =
      X * (C' ^ 2 * (112 + 8 * cptL)) * (1 + b * Real.log X + √E * Real.log X) := by
    field_simp
    ring
  rw [this]
  exact hkey

/-! ### The sufficient condition -/

/-- Chebyshev's bound for the primes of one box: `log(2M) · #{M ≤ p < 2M} ≤ 4K M` for `M ≥ 2`
(Paper, `a:glob-prime-bounds`, `π(T) ≪ T/log(2T)` in the form used here). -/
theorem cpt_primes_card_le (M : ℝ) (hM : 2 ≤ M) :
    Real.log (2 * M) * ((cptPrimes M).card : ℝ) ≤ 4 * cfcmqK * M := by
  have hM0 : 0 < M := by linarith
  have h1 : ((cptPrimes M).card : ℝ) * Real.log M ≤ ∑ p ∈ cptPrimes M, Real.log p := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    exact Real.log_le_log hM0 (mem_filter.mp hp).2.2.1
  have h2 : ∑ p ∈ cptPrimes M, Real.log p ≤ ∑ d ∈ Ioc 0 ⌊2 * M⌋₊, Λ d := by
    calc ∑ p ∈ cptPrimes M, Real.log p = ∑ p ∈ cptPrimes M, Λ p :=
          sum_congr rfl fun p hp => (vonMangoldt_apply_prime (mem_filter.mp hp).2.1).symm
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun d _ _ => vonMangoldt_nonneg)
          have hp' := (mem_filter.mp hp).2
          exact mem_Ioc.mpr ⟨hp'.1.pos, Nat.le_floor hp'.2.2.le⟩
  have h3 : ∑ d ∈ Ioc 0 ⌊2 * M⌋₊, Λ d ≤ cfcmqK * (2 * M) := by
    rw [cfcmq_sum_vonMangoldt_eq_psi]
    calc Chebyshev.psi ((⌊2 * M⌋₊ : ℕ) : ℝ) ≤ cfcmqK * ((⌊2 * M⌋₊ : ℕ) : ℝ) :=
          Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
      _ ≤ cfcmqK * (2 * M) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) cfcmqK_pos.le
  have h4 : Real.log (2 * M) ≤ 2 * Real.log M := by
    rw [Real.log_mul (by norm_num) hM0.ne']
    have : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM
    linarith
  have hc0 : (0 : ℝ) ≤ (cptPrimes M).card := Nat.cast_nonneg _
  calc Real.log (2 * M) * ((cptPrimes M).card : ℝ)
      ≤ 2 * Real.log M * ((cptPrimes M).card : ℝ) := mul_le_mul_of_nonneg_right h4 hc0
    _ = 2 * (((cptPrimes M).card : ℝ) * Real.log M) := by ring
    _ ≤ 2 * (cfcmqK * (2 * M)) := by linarith
    _ = 4 * cfcmqK * M := by ring

/-- Paper: Lemma `ccost:pair-transfer`, last sentence: "It suffices that
`R_X ≤ ε_b(X) + D_X`, `ε_b(X) → 0`, `D_X ≥ 0`, and the average of `D_X` over all integer pairs
is `o_b((log X)^{-2})`." Proof as in the paper: "the prime count bounds the `ε_b` contribution
by a constant times `ε_b`; positivity bounds the remaining prime sum by the full integer pair
sum." Here `E_b(X) = 16K²|ε(X)| + 4 sup_boxes (log X)² M^{-2} ∑_{m,m'} D_X(m, m'; Y)`. -/
theorem cPairTransferSufficient_holds : CPairTransferSufficientStatement := by
  intro b hb0 _hb1 F _hF ε D hε hD0 hR hD
  set g : ℝ → ℝ := fun X => sSup {v : ℝ | ∃ M Y : ℝ, X ^ b / 2 < M ∧ X ^ b / 2 < Y ∧
      X / 4 < M * Y ∧ M * Y < 2 * X ∧
      v = Real.log X ^ 2 * ((M ^ 2)⁻¹ * ∑ m ∈ cptInts M, ∑ m' ∈ cptInts M, D X m m' Y)} with hg
  have hg0 : ∀ X, 0 ≤ g X := fun X => Real.sSup_nonneg (by
    rintro v ⟨M, Y, -, -, -, -, rfl⟩
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (sum_nonneg fun m _ => sum_nonneg fun m' _ => hD0 _ _ _ _)))
  have hgle : ∀ δ, 0 < δ → ∀ᶠ X in atTop, g X ≤ δ := fun δ hδ => by
    filter_upwards [hD δ hδ] with X hX
    exact Real.sSup_le (by rintro v ⟨M, Y, h1, h2, h3, h4, rfl⟩; exact hX M Y h1 h2 h3 h4) hδ.le
  have hgt : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun X => lt_of_lt_of_le ha (hg0 X), fun a ha => ?_⟩
    filter_upwards [hgle (a / 2) (by linarith)] with X hX
    linarith
  set K := 16 * cfcmqK ^ 2 with hK
  refine ⟨fun X => K * |ε X| + 4 * g X, ?_, ?_⟩
  · have := ((hε.abs).const_mul K).add (hgt.const_mul 4)
    simpa using this
  · have hXb : ∀ᶠ X in atTop, (4 : ℝ) ≤ X ^ b := (tendsto_rpow_atTop hb0).eventually_ge_atTop 4
    filter_upwards [eventually_ge_atTop (2 : ℝ), hXb, hD 1 one_pos] with X hX2 hX4 hX1
    intro M Y h1 h2 h3 h4
    show _ ≤ K * |ε X| + 4 * g X
    have hM2 : 2 ≤ M := by linarith
    have hY2 : 2 ≤ Y := by linarith
    have hM0 : 0 < M := by linarith
    have hX0 : 0 < X := by linarith
    have hMX : M < X := by nlinarith
    have hlog2M0 : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
    have hl : Real.log (2 * M) ≤ 2 * Real.log X := by
      have : Real.log (2 * M) ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hX0.ne'] at this
      have : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
      linarith
    have hcard := cpt_primes_card_le M hM2
    set P := cptPrimes M with hP
    set c : ℝ := (P.card : ℝ) with hc
    have hPI : P ⊆ cptInts M := fun p hp => by
      simp only [hP, cptPrimes, cptInts, mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
    set sD := ∑ m ∈ cptInts M, ∑ m' ∈ cptInts M, D X m m' Y with hsD
    have hRsum : ∑ p ∈ P, ∑ p' ∈ P, cptCorr (F X) X p p' Y ≤ c ^ 2 * |ε X| + sD := by
      calc ∑ p ∈ P, ∑ p' ∈ P, cptCorr (F X) X p p' Y
          ≤ ∑ p ∈ P, ∑ p' ∈ P, (|ε X| + D X p p' Y) :=
            sum_le_sum fun p hp => sum_le_sum fun p' hp' =>
              (hR X M Y hX2 h1 h2 h3 h4 p hp p' hp').trans (by linarith [le_abs_self (ε X)])
        _ = c ^ 2 * |ε X| + ∑ p ∈ P, ∑ p' ∈ P, D X p p' Y := by
            simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hc]; ring
        _ ≤ c ^ 2 * |ε X| + sD := by
            refine add_le_add le_rfl ?_
            calc ∑ p ∈ P, ∑ p' ∈ P, D X p p' Y ≤ ∑ p ∈ P, ∑ p' ∈ cptInts M, D X p p' Y :=
                  sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg hPI
                    (fun _ _ _ => hD0 _ _ _ _)
              _ ≤ sD := sum_le_sum_of_subset_of_nonneg hPI
                    (fun _ _ _ => sum_nonneg fun _ _ => hD0 _ _ _ _)
    have hv : Real.log X ^ 2 * ((M ^ 2)⁻¹ * sD) ≤ g X :=
      le_csSup ⟨1, by rintro v ⟨M', Y', a1, a2, a3, a4, rfl⟩; exact hX1 M' Y' a1 a2 a3 a4⟩
        ⟨M, Y, h1, h2, h3, h4, rfl⟩
    have hq : 0 ≤ Real.log (2 * M) * c / M := by positivity
    have hq' : Real.log (2 * M) * c / M ≤ 4 * cfcmqK := by
      rw [div_le_iff₀ hM0]; linarith
    have hsq1 : (Real.log (2 * M) * c / M) ^ 2 ≤ K := by
      have := pow_le_pow_left₀ hq hq' 2
      rw [hK]; nlinarith
    have hs0 : 0 ≤ (M ^ 2)⁻¹ * sD :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
        (sum_nonneg fun m _ => sum_nonneg fun m' _ => hD0 _ _ _ _)
    have hsq2 : Real.log (2 * M) ^ 2 ≤ 4 * Real.log X ^ 2 := by nlinarith
    calc (Real.log (2 * M) / M) ^ 2 * ∑ p ∈ P, ∑ p' ∈ P, cptCorr (F X) X p p' Y
        ≤ (Real.log (2 * M) / M) ^ 2 * (c ^ 2 * |ε X| + sD) :=
          mul_le_mul_of_nonneg_left hRsum (sq_nonneg _)
      _ = (Real.log (2 * M) * c / M) ^ 2 * |ε X| + Real.log (2 * M) ^ 2 * ((M ^ 2)⁻¹ * sD) := by
          ring
      _ ≤ K * |ε X| + 4 * g X := by
          refine add_le_add (mul_le_mul_of_nonneg_right hsq1 (abs_nonneg _)) ?_
          nlinarith [mul_le_mul_of_nonneg_right hsq2 hs0]

end GelfondSarnak.PisotOrbits
