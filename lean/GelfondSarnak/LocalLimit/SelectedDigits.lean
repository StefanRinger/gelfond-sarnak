import GelfondSarnak.LocalLimit.RationalModes
import GelfondSarnak.LocalLimit.SmoothedDigitIndicator

/-!
# Joint distribution of a few selected base-`q` digits

Proves Paper Lemma `b:local-limit-selected-digits` (`appendices/integer-laws.tex`): for any residue
class `r : ZMod M` (with `d ∣ M`), any subset `S` of digit positions in `[w, ⌊L⌋ - w]` with
`S.card ≤ (log L)^2`, and any prescribed digits `b : ℕ → Fin q`,

`‖ν_r(∏_{j ∈ S} 1_{ε_j(⌊P(n)⌋) = b_j}) - m_r * q^{-|S|}‖ ≤ exp (-c' * w)`

uniformly in `r`, `S`, and `b`, for all sufficiently large `N`.
Here `ν_r` is the positive functional normalized only by `B_h(N)`
(`N` or `primeCount N`); no lower bound on `m_r` is used.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLimit

open scoped BigOperators
open Filter Polynomial Targets

noncomputable section

/-- The middle digit-position window `J = {j ∈ ℕ | w ≤ j ≤ ⌊L⌋ - w}`. -/
def lltDigitWindow (q g N : ℕ) : Finset ℕ :=
  Finset.Icc (lltWidth q g N) (Nat.floor (lltLength q g N) - lltWidth q g N)

/-- The positive residue-class functional `ν_r(F)` normalized by `B_h(N)`. -/
def lltClassExpect (P : Polynomial ℝ) (N : ℕ) (primeStarts : Bool)
    (d M : ℕ) (aProg : ℤ) (r : ZMod M) (F : ℕ → ℂ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
    (originalLocalLimitWeight P N primeStarts d aProg n : ℂ) * F n

/-- Real-valued version of `lltClassExpect`. -/
def lltClassExpectR (P : Polynomial ℝ) (N : ℕ) (primeStarts : Bool)
    (d M : ℕ) (aProg : ℤ) (r : ZMod M) (F : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
    originalLocalLimitWeight P N primeStarts d aProg n * F n

/-- The exact class mass `m_r = ν_r(1) ∈ [0, 1]`. -/
def lltClassMass (P : Polynomial ℝ) (N : ℕ) (primeStarts : Bool)
    (d M : ℕ) (aProg : ℤ) (r : ZMod M) : ℝ :=
  lltClassExpectR P N primeStarts d M aProg r (fun _ => 1)

/-- The `j`-th base-`q` digit of `⌊P(n)⌋.toNat`. -/
def polyDigit (q : ℕ) (P : Polynomial ℝ) (j n : ℕ) : ℕ :=
  ((Int.floor (P.eval (n : ℝ))).toNat / q ^ j) % q

theorem lltClassMass_bounds (P : Polynomial ℝ) (N : ℕ) (primeStarts : Bool)
    (d M : ℕ) (aProg : ℤ) (r : ZMod M) :
    0 ≤ lltClassMass P N primeStarts d M aProg r ∧
      lltClassMass P N primeStarts d M aProg r ≤ 1 := by
  unfold lltClassMass lltClassExpectR
  constructor
  · exact Finset.sum_nonneg fun n _ =>
      mul_nonneg (originalLocalLimitWeight_nonneg P N primeStarts d aProg n) zero_le_one
  · calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
            originalLocalLimitWeight P N primeStarts d aProg n * 1
        = ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
            originalLocalLimitWeight P N primeStarts d aProg n := by simp
      _ ≤ ∑ n ∈ Finset.Icc 1 N, originalLocalLimitWeight P N primeStarts d aProg n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun n _ _ => originalLocalLimitWeight_nonneg P N primeStarts d aProg n)
      _ ≤ 1 := originalLocalLimitWeight_sum_le_one P N primeStarts d aProg

theorem norm_lltClassExpect_le_const (P : Polynomial ℝ) (N : ℕ) (primeStarts : Bool)
    (d M : ℕ) (aProg : ℤ) (r : ZMod M) (F : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ n ∈ Finset.Icc 1 N, nonnegativeArgument P.eval n → ‖F n‖ ≤ B) :
    ‖lltClassExpect P N primeStarts d M aProg r F‖ ≤ B := by
  unfold lltClassExpect
  calc ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          (originalLocalLimitWeight P N primeStarts d aProg n : ℂ) * F n‖
      ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          originalLocalLimitWeight P N primeStarts d aProg n * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        have hnI : n ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hn).1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (originalLocalLimitWeight_nonneg P N primeStarts d aProg n)]
        by_cases hnn : nonnegativeArgument P.eval n
        · exact mul_le_mul_of_nonneg_left (hF n hnI hnn)
            (originalLocalLimitWeight_nonneg P N primeStarts d aProg n)
        · have hz : originalLocalLimitWeight P N primeStarts d aProg n = 0 := by
            simp [originalLocalLimitWeight, originalLocalLimitRawWeight, hnn]
          simp [hz]
    _ = (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          originalLocalLimitWeight P N primeStarts d aProg n) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun n _ _ => originalLocalLimitWeight_nonneg P N primeStarts d aProg n)).trans
          (originalLocalLimitWeight_sum_le_one P N primeStarts d aProg)
    _ = B := one_mul B

theorem lltClassExpect_ofReal (P : Polynomial ℝ) (N : ℕ) (primeStarts : Bool)
    (d M : ℕ) (aProg : ℤ) (r : ZMod M) (F : ℕ → ℝ) :
    lltClassExpect P N primeStarts d M aProg r (fun n => (F n : ℂ)) =
      ((lltClassExpectR P N primeStarts d M aProg r F : ℝ) : ℂ) := by
  unfold lltClassExpect lltClassExpectR
  push_cast
  rfl

/-- Elementary telescoping bound for products of complex numbers:
`‖∏ f - ∏ g‖ ≤ |S| * B^{|S|} * ε` when `‖f i‖ ≤ B`, `‖g i‖ ≤ B`, `1 ≤ B`, `‖f i - g i‖ ≤ ε`. -/
theorem norm_prod_sub_prod_le {α : Type*} [DecidableEq α] (S : Finset α)
    (f g : α → ℂ) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ B) (hg : ∀ i ∈ S, ‖g i‖ ≤ B)
    (hdiff : ∀ i ∈ S, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤ (S.card : ℝ) * B ^ S.card * ε := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hfS : ∀ i ∈ S, ‖f i‖ ≤ B := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgS : ∀ i ∈ S, ‖g i‖ ≤ B := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hdS : ∀ i ∈ S, ‖f i - g i‖ ≤ ε := fun i hi => hdiff i (Finset.mem_insert_of_mem hi)
    have hfa : ‖f a‖ ≤ B := hf a (Finset.mem_insert_self a S)
    have hda : ‖f a - g a‖ ≤ ε := hdiff a (Finset.mem_insert_self a S)
    have hprodG : ‖∏ i ∈ S, g i‖ ≤ B ^ S.card := by
      calc ‖∏ i ∈ S, g i‖ = ∏ i ∈ S, ‖g i‖ := norm_prod _ _
        _ ≤ ∏ _i ∈ S, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hgS
        _ = B ^ S.card := by simp
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have heq : f a * (∏ i ∈ S, f i) - g a * (∏ i ∈ S, g i) =
        f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) + (f a - g a) * (∏ i ∈ S, g i) := by ring
    rw [heq]
    calc _ ≤ ‖f a‖ * ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ + ‖f a - g a‖ * ‖∏ i ∈ S, g i‖ := by
          simpa [norm_mul] using norm_add_le (f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i))
            ((f a - g a) * (∏ i ∈ S, g i))
      _ ≤ B * ((S.card : ℝ) * B ^ S.card * ε) + ε * B ^ S.card :=
          add_le_add (mul_le_mul hfa (ih hfS hgS hdS) (norm_nonneg _) (by linarith))
            (mul_le_mul hda hprodG (norm_nonneg _) hε)
      _ ≤ B * ((S.card : ℝ) * B ^ S.card * ε) + ε * (B * B ^ S.card) := by
          have : B ^ S.card ≤ B * B ^ S.card := le_mul_of_one_le_left (by positivity) hB
          nlinarith
      _ = ((S.card + 1 : ℕ) : ℝ) * B ^ (S.card + 1) * ε := by
          push_cast; rw [pow_succ]; ring

/-- Key `p`-adic valuation lower bound from the paper `b:local-limit-selected-digits`:
if `q ≥ 2` does not divide the integer `H`, then the reduced denominator `D` of
`H / q^(j + 1)` satisfies `2^(j + 1) ≤ D ≤ q^(j + 1)`. -/
theorem reduced_den_of_not_dvd_pow {q : ℕ} (hq : 2 ≤ q) (j : ℕ) {H : ℤ}
    (hndvd : ¬ ((q : ℤ) ∣ H)) :
    let g0 := Nat.gcd H.natAbs (q ^ (j + 1))
    let a := H / (g0 : ℤ)
    let D := q ^ (j + 1) / g0
    1 ≤ D ∧ Nat.Coprime a.natAbs D ∧ 2 ^ (j + 1) ≤ D ∧ D ≤ q ^ (j + 1) := by
  intro g0 a D
  have hHne : H.natAbs ≠ 0 := by
    intro hz
    exact hndvd (by rw [Int.natAbs_eq_zero.mp hz]; exact dvd_zero _)
  have hqPos : 0 < q := by omega
  have hqpowPos : 0 < q ^ (j + 1) := pow_pos hqPos (j + 1)
  have hg0Pos : 0 < g0 := Nat.gcd_pos_of_pos_right H.natAbs hqpowPos
  have hg0_dvd_H : g0 ∣ H.natAbs := Nat.gcd_dvd_left _ _
  have hg0_dvd_q : g0 ∣ q ^ (j + 1) := Nat.gcd_dvd_right _ _
  have hD_pos : 1 ≤ D := Nat.div_pos (Nat.le_of_dvd hqpowPos hg0_dvd_q) hg0Pos
  have ha_abs : a.natAbs = H.natAbs / g0 := by
    have hdiv : (H / (g0 : ℤ)).natAbs = H.natAbs / g0 := by
      have hg0Z : (g0 : ℤ) ∣ H := Int.natCast_dvd.mpr hg0_dvd_H
      obtain ⟨k, hk⟩ := hg0Z
      have hg0ne : (g0 : ℤ) ≠ 0 := by exact_mod_cast hg0Pos.ne'
      rw [hk, Int.mul_ediv_cancel_left k hg0ne, Int.natAbs_mul, Int.natAbs_natCast,
        Nat.mul_div_cancel_left _ hg0Pos]
    exact hdiv
  have hcop : Nat.Coprime a.natAbs D := by
    rw [ha_abs]
    exact Nat.coprime_div_gcd_div_gcd hg0Pos
  have hD_le : D ≤ q ^ (j + 1) := Nat.div_le_self _ _
  have hprime_ex : ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ H.natAbs.factorization p < q.factorization p := by
    by_contra hall
    push Not at hall
    have hq_dvd_H : q ∣ H.natAbs := by
      rw [← Nat.factorization_le_iff_dvd hqPos.ne' hHne]
      intro p
      by_cases hp : p ∈ q.primeFactors
      · exact hall p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
      · have hz : q.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
        omega
    exact hndvd (Int.natCast_dvd.mpr hq_dvd_H)
  obtain ⟨p, hp, hpq, hfac_lt⟩ := hprime_ex
  have hqpow_fac : (q ^ (j + 1)).factorization p = (j + 1) * q.factorization p := by
    rw [Nat.factorization_pow]; simp
  have hg0_fac : g0.factorization p = H.natAbs.factorization p := by
    rw [show g0 = Nat.gcd H.natAbs (q ^ (j + 1)) from rfl,
      Nat.factorization_gcd hHne hqpowPos.ne']
    simp only [Finsupp.inf_apply, hqpow_fac]
    have : 1 ≤ q.factorization p := by
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpq, hqPos.ne'⟩))
    have : H.natAbs.factorization p ≤ (j + 1) * q.factorization p := by nlinarith
    omega
  have hD_fac : j + 1 ≤ D.factorization p := by
    have hmul : g0 * D = q ^ (j + 1) := Nat.mul_div_cancel' hg0_dvd_q
    have hadd : g0.factorization p + D.factorization p = (j + 1) * q.factorization p := by
      have := congrArg (fun n : ℕ => n.factorization p) hmul
      rwa [Nat.factorization_mul hg0Pos.ne' (by omega : D ≠ 0), Finsupp.add_apply, hqpow_fac] at this
    have hqp : 1 ≤ q.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpq, hqPos.ne'⟩))
    nlinarith
  have hD_ge : 2 ^ (j + 1) ≤ D := by
    have h1 : p ^ D.factorization p ∣ D := Nat.ordProj_dvd D p
    have h2 : p ^ D.factorization p ≤ D := Nat.le_of_dvd (by omega) h1
    have h3 : 2 ^ (j + 1) ≤ p ^ (j + 1) := Nat.pow_le_pow_left hp.two_le _
    have h4 : p ^ (j + 1) ≤ p ^ D.factorization p := Nat.pow_le_pow_right hp.pos hD_fac
    omega
  exact ⟨hD_pos, hcop, hD_ge, hD_le⟩

/-- For any fixed `K : ℕ` and `α > 0`, `w^K ≤ exp (α * w)` eventually. -/
theorem eventually_width_pow_le_exp {q g : ℕ} (hq : 2 ≤ q) (hg : 1 ≤ g)
    (K : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop, (lltWidth q g N : ℝ) ^ K ≤ Real.exp (α * (lltWidth q g N : ℝ)) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop K hα).comp_tendsto (tendsto_lltWidth_atTop hq hg)
  filter_upwards [h.bound one_pos] with N hN
  simp only [Function.comp_apply, Real.norm_eq_abs, one_mul, abs_of_pos (Real.exp_pos _)] at hN
  exact (le_abs_self _).trans hN

/-- For any fixed `C > 0`, `α > 0`, eventually `(log L)^2 * log (C * w) ≤ α * w`. -/
theorem eventually_log_sq_mul_log_width_le {q g : ℕ} (hq : 2 ≤ q) (hg : 1 ≤ g)
    {C α : ℝ} (hC : 1 ≤ C) (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop,
      (Real.log (lltLength q g N)) ^ 2 * Real.log (C * (lltWidth q g N : ℝ)) ≤
        α * (lltWidth q g N : ℝ) := by
  have hlogL := Real.tendsto_log_atTop.comp (tendsto_lltLength_atTop hq hg)
  have hcoef_pos : 0 < 4 * C / α ^ 4 := by positivity
  have hu_ev := hlogL.eventually (eventually_ge_atTop (max 2 (256 * C / α ^ 4)))
  have hw_ev := (tendsto_lltWidth_atTop hq hg).eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hu_ev, hw_ev] with N hu hw1
  set u := Real.log (lltLength q g N)
  set w := (lltWidth q g N : ℝ)
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have huC : 256 * C / α ^ 4 ≤ u := (le_max_right _ _).trans hu
  have hw_ge : u ^ 3 ≤ w := Nat.le_ceil _
  have hCw_pos : 0 < C * w := by positivity
  have hlog_le : Real.log (C * w) ≤ 4 * (C * w) ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hCw_pos (1 / 4))
    rw [Real.log_rpow hCw_pos] at h
    linarith
  have h4pow : (u ^ 2 * Real.log (C * w)) ^ 4 ≤ (α * w) ^ 4 := by
    have h1 : 0 ≤ u ^ 2 * Real.log (C * w) :=
      mul_nonneg (sq_nonneg u) (Real.log_nonneg (by nlinarith))
    have h2 : u ^ 2 * Real.log (C * w) ≤ u ^ 2 * (4 * (C * w) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (sq_nonneg u)
    calc (u ^ 2 * Real.log (C * w)) ^ 4
        ≤ (u ^ 2 * (4 * (C * w) ^ (1 / 4 : ℝ))) ^ 4 := pow_le_pow_left₀ h1 h2 4
      _ = 256 * C * u ^ 8 * ((C * w) ^ (1 / 4 : ℝ)) ^ 4 / C := by
          field_simp [(by linarith : C ≠ 0)]; ring
      _ = 256 * C * u ^ 8 * w := by
          rw [← Real.rpow_natCast ((C * w) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hCw_pos.le]
          norm_num
          field_simp [(by linarith : C ≠ 0)]
      _ ≤ (α ^ 4 * u) * u ^ 8 * w := by
          have : 256 * C ≤ α ^ 4 * u := ((div_le_iff₀ (pow_pos hα 4)).mp huC).trans_eq (mul_comm _ _)
          have : 0 ≤ u ^ 8 * w := by positivity
          nlinarith
      _ = α ^ 4 * (u ^ 3) ^ 3 * w := by ring
      _ ≤ α ^ 4 * w ^ 3 * w := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw_ge 3) (by positivity)
      _ = (α * w) ^ 4 := by ring
  have hnn2 : 0 ≤ α * w := by positivity
  by_contra hlt; push Not at hlt
  have := pow_lt_pow_left₀ hlt hnn2 (by omega : 4 ≠ 0)
  linarith

private theorem selected_digits_endpoint_bound {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    (d M : ℕ) (aProg : ℤ) (primeStarts : Bool) (N : ℕ) (r : ZMod M)
    (cm c0 : ℝ) (hc0_eq : c0 = min cm (Real.log 2 / 4))
    (hmode : ∀ (r : ZMod M) (a : ℤ) (D : ℕ), 1 ≤ D → Nat.Coprime a.natAbs D →
      (2 : ℝ) ^ ((lltWidth q P.natDegree N : ℝ) / 2) ≤ (D : ℝ) →
      (D : ℝ) ≤ (q : ℝ) ^ (lltLength q P.natDegree N - (lltWidth q P.natDegree N : ℝ) + 1) →
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          (originalLocalLimitWeight P N primeStarts d aProg n : ℂ) *
            e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))‖ ≤
        2 * Real.exp (-cm * (lltWidth q P.natDegree N : ℝ)))
    (hΔsmall : (q : ℝ) ^ (-(lltWidth q P.natDegree N : ℝ) / 4) < 1 / (4 * (q : ℝ)))
    (hw2 : 2 ≤ lltWidth q P.natDegree N)
    (hL2 : 2 ≤ lltLength q P.natDegree N)
    (j : ℕ) (hj : j ∈ lltDigitWindow q P.natDegree N) (m : ℤ) :
    let w := lltWidth q P.natDegree N
    let Δ : ℝ := (q : ℝ) ^ (-(w : ℝ) / 4)
    lltClassExpectR P N primeStarts d M aProg r
      (fun n => 2 * Fourier.circleTent (2 * Δ)
        (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - (m : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle)) ≤
      12 * Real.exp (-c0 * (w : ℝ)) := by
  intro w Δ
  set g := P.natDegree
  set L := lltLength q g N
  set Hend : ℕ := Nat.floor ((q : ℝ) ^ ((w : ℝ) / 2))
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < q := by linarith
  have hw1 : 1 ≤ w := Nat.le_trans (by decide : 1 ≤ 2) hw2
  have hw_nn : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hHend_ge1 : 1 ≤ Hend := Nat.le_floor (by
    rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith [hqR]) (by positivity))
  have hHend_ge_half : (q : ℝ) ^ ((w : ℝ) / 2) / 2 ≤ (Hend : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((q : ℝ) ^ ((w : ℝ) / 2))
    have h3 : (2 : ℝ) ≤ (q : ℝ) ^ ((w : ℝ) / 2) := by
      have hw2' : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
      calc (2 : ℝ) ≤ (q : ℝ) := hqR
        _ = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (q : ℝ) ^ ((w : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  have hq_pow_le_exp (s : ℝ) (hs : 0 ≤ s) :
      (q : ℝ) ^ (-s * (w : ℝ)) ≤ Real.exp (-s * Real.log 2 * (w : ℝ)) := by
    rw [Real.rpow_def_of_pos hqPos]
    apply Real.exp_le_exp.mpr
    have hlog_le : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hqR
    have hmul := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hs hw_nn)
    linarith
  have hj_bds := Finset.mem_Icc.mp hj
  have h2Δpos : 0 < 2 * Δ := by positivity
  have h2Δhalf : 2 * Δ ≤ 1 / 2 := by
    have : 1 / (4 * (q : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  let xof (n : ℕ) : UnitAddCircle :=
    (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - (m : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle)
  have htrunc :
      ‖lltClassExpect P N primeStarts d M aProg r
          (fun n => (Fourier.circleTent (2 * Δ) (xof n) : ℂ) -
            Fourier.tentPolynomial (2 * Δ) Hend (xof n))‖ ≤
        2 * (q : ℝ) ^ (-(w : ℝ) / 4) := by
    refine (norm_lltClassExpect_le_const P N primeStarts d M aProg r _ _ (by positivity)
      fun n _ _ => ?_)
    refine (Fourier.norm_circleTent_sub_polynomial h2Δpos h2Δhalf Hend hHend_ge1 (xof n)).trans ?_
    calc 2 / (2 * Δ * (Hend : ℝ))
        ≤ 2 / (2 * Δ * ((q : ℝ) ^ ((w : ℝ) / 2) / 2)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hHend_ge_half h2Δpos.le)
      _ = 2 / ((q : ℝ) ^ (-(w : ℝ) / 4) * (q : ℝ) ^ ((w : ℝ) / 2)) := by dsimp [Δ]; ring
      _ = 2 * (q : ℝ) ^ (-(w : ℝ) / 4) := by
          rw [← Real.rpow_add hqPos,
            show -(w : ℝ) / 4 + (w : ℝ) / 2 = (w : ℝ) / 4 by ring,
            div_eq_mul_inv, ← Real.rpow_neg hqPos.le]
          congr 2; ring
  have hpoly_bound :
      ‖lltClassExpect P N primeStarts d M aProg r
          (fun n => Fourier.tentPolynomial (2 * Δ) Hend (xof n))‖ ≤
        2 * Δ + 2 * Real.exp (-cm * (w : ℝ)) := by
    have hexp : lltClassExpect P N primeStarts d M aProg r
          (fun n => Fourier.tentPolynomial (2 * Δ) Hend (xof n)) =
        ∑ k ∈ Finset.Icc (-(Hend : ℤ)) (Hend : ℤ),
          (Fourier.tentCoefficient (2 * Δ) k : ℂ) *
            lltClassExpect P N primeStarts d M aProg r (fun n => fourier k (xof n)) := by
      unfold lltClassExpect Fourier.tentPolynomial
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro n _; ring
    rw [hexp]
    calc _ ≤ ∑ k ∈ Finset.Icc (-(Hend : ℤ)) (Hend : ℤ),
            Fourier.tentCoefficient (2 * Δ) k *
              ‖lltClassExpect P N primeStarts d M aProg r (fun n => fourier k (xof n))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Fourier.tentCoefficient_nonneg h2Δpos k)]
      _ ≤ Fourier.tentCoefficient (2 * Δ) 0 * 1 +
          ∑ k ∈ (Finset.Icc (-(Hend : ℤ)) (Hend : ℤ)).erase 0,
            Fourier.tentCoefficient (2 * Δ) k * (2 * Real.exp (-cm * (w : ℝ))) := by
          have h0mem : (0 : ℤ) ∈ Finset.Icc (-(Hend : ℤ)) (Hend : ℤ) := by simp
          rw [← Finset.add_sum_erase _ _ h0mem]
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ (Fourier.tentCoefficient_nonneg h2Δpos 0)
            exact norm_lltClassExpect_le_const P N primeStarts d M aProg r _ 1 zero_le_one
              (fun n _ _ => by simp)
          · apply Finset.sum_le_sum; intro k hk
            have hkne : k ≠ 0 := (Finset.mem_erase.mp hk).1
            have hkabs : (k.natAbs : ℝ) ≤ (q : ℝ) ^ ((w : ℝ) / 2) := by
              have hb := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
              have h1 : k.natAbs ≤ Hend := by omega
              exact ((Nat.cast_le (α := ℝ)).mpr h1).trans (Nat.floor_le (by positivity))
            apply mul_le_mul_of_nonneg_left _ (Fourier.tentCoefficient_nonneg h2Δpos k)
            -- k * (P(n) / q^(j+1) - m/q) = (k * P(n)) / q^(j+1) - k * m / q
            have hphase (n : ℕ) : fourier k (xof n) =
                e (-((k : ℝ) * (m : ℝ) / (q : ℝ))) *
                  e ((k : ℝ) * P.eval (n : ℝ) / (q : ℝ) ^ (j + 1)) := by
              have hx : xof n = ((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - (m : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) := rfl
              rw [hx, fourier_real_argument, ← e_add]; congr 1; ring
            have hfac : lltClassExpect P N primeStarts d M aProg r (fun n => fourier k (xof n)) =
                e (-((k : ℝ) * (m : ℝ) / (q : ℝ))) *
                  lltClassExpect P N primeStarts d M aProg r
                    (fun n => e ((k : ℝ) * P.eval (n : ℝ) / (q : ℝ) ^ (j + 1))) := by
              unfold lltClassExpect; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro n _; dsimp only; rw [hphase n]; ring
            rw [hfac, norm_mul, norm_e, one_mul]
            let g0 := Nat.gcd k.natAbs (q ^ (j + 1))
            let a' : ℤ := k / (g0 : ℤ)
            let D' : ℕ := q ^ (j + 1) / g0
            have hg0Pos : 0 < g0 := Nat.gcd_pos_of_pos_right _ (pow_pos (by omega) _)
            have hD'_ge1 : 1 ≤ D' :=
              Nat.div_pos (Nat.le_of_dvd (pow_pos (by omega) _) (Nat.gcd_dvd_right _ _)) hg0Pos
            have hcop : Nat.Coprime a'.natAbs D' := by
              have ha' : a'.natAbs = k.natAbs / g0 := by
                obtain ⟨u, hu⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left k.natAbs (q ^ (j + 1)))
                have hg0Z : (g0 : ℤ) ≠ 0 := by exact_mod_cast hg0Pos.ne'
                dsimp [a']
                rw [hu, Int.mul_ediv_cancel_left u hg0Z, Int.natAbs_mul, Int.natAbs_natCast,
                  Nat.mul_div_cancel_left _ hg0Pos]
              rw [ha']; exact Nat.coprime_div_gcd_div_gcd hg0Pos
            have hD'_low : (2 : ℝ) ^ ((w : ℝ) / 2) ≤ (D' : ℝ) := by
              have hg0_le : (g0 : ℝ) ≤ (q : ℝ) ^ ((w : ℝ) / 2) :=
                ((Nat.cast_le (α := ℝ)).mpr (Nat.gcd_le_left _ (by omega : 0 < k.natAbs))).trans hkabs
              have hmul : (g0 : ℝ) * (D' : ℝ) = (q : ℝ) ^ (j + 1) := by
                exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right k.natAbs (q ^ (j + 1)))
              have hq_ge : (q : ℝ) ^ ((w : ℝ) + 1) ≤ (q : ℝ) ^ (j + 1) := by
                rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le (by linarith)
                have : w ≤ j := hj_bds.1; exact_mod_cast (by omega : w + 1 ≤ j + 1)
              have h1 : (q : ℝ) ^ ((w : ℝ) / 2) ≤ (D' : ℝ) := by
                have h2 : (q : ℝ) ^ ((w : ℝ) / 2) * (q : ℝ) ^ ((w : ℝ) / 2) ≤
                    (q : ℝ) ^ ((w : ℝ) + 1) := by
                  rw [← Real.rpow_add hqPos]; apply Real.rpow_le_rpow_of_exponent_le (by linarith)
                  linarith
                have hg0R : (0 : ℝ) < g0 := by exact_mod_cast hg0Pos
                nlinarith
              exact (Real.rpow_le_rpow (by norm_num) hqR (by positivity)).trans h1
            have hD'_high : (D' : ℝ) ≤ (q : ℝ) ^ (L - (w : ℝ) + 1) := by
              have h1 : (D' : ℝ) ≤ (q : ℝ) ^ (j + 1) := by
                exact_mod_cast Nat.div_le_self (q ^ (j + 1)) g0
              refine h1.trans ?_
              rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le (by linarith)
              have hj2 : j ≤ Nat.floor L - w := hj_bds.2
              have hfl : (Nat.floor L : ℝ) ≤ L := Nat.floor_le (by linarith)
              have hsub : ((j + 1 : ℕ) : ℝ) ≤ (Nat.floor L : ℝ) - (w : ℝ) + 1 := by
                push_cast
                have : (j : ℝ) + (w : ℝ) ≤ (Nat.floor L : ℝ) := by exact_mod_cast (by omega : j + w ≤ Nat.floor L)
                linarith
              linarith
            have hrat_eq (n : ℕ) :
                (k : ℝ) * P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) =
                  (a' : ℝ) * P.eval (n : ℝ) / (D' : ℝ) := by
              have hg0ne : (g0 : ℝ) ≠ 0 := by exact_mod_cast hg0Pos.ne'
              have hD'ne : (D' : ℝ) ≠ 0 := by exact_mod_cast (show D' ≠ 0 by omega)
              obtain ⟨u, hu⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left k.natAbs (q ^ (j + 1)))
              have ha'_eq : (a' : ℝ) * (g0 : ℝ) = (k : ℝ) := by
                dsimp [a']
                rw [hu, Int.mul_ediv_cancel_left u (by exact_mod_cast hg0Pos.ne')]
                push_cast at hu ⊢; linarith
              have hD'_eq : (D' : ℝ) * (g0 : ℝ) = (q : ℝ) ^ (j + 1) := by
                have := Nat.mul_div_cancel' (Nat.gcd_dvd_right k.natAbs (q ^ (j + 1)))
                have : (g0 : ℝ) * (D' : ℝ) = (q : ℝ) ^ (j + 1) := by exact_mod_cast this
                linarith
              rw [← ha'_eq, ← hD'_eq]
              field_simp [hg0ne, hD'ne]
            unfold lltClassExpect
            simp_rw [hrat_eq]
            exact hmode r a' D' hD'_ge1 hcop hD'_low hD'_high
      _ ≤ 2 * Δ + 2 * Real.exp (-cm * (w : ℝ)) := by
          rw [Fourier.tentCoefficient_zero, mul_one, ← Finset.sum_mul]
          have hsum1 : ∑ k ∈ (Finset.Icc (-(Hend : ℤ)) (Hend : ℤ)).erase 0,
              Fourier.tentCoefficient (2 * Δ) k ≤ 1 :=
            Fourier.sum_tentCoefficient_le_one h2Δpos h2Δhalf _
          nlinarith [Real.exp_pos (-cm * (w : ℝ))]
  have hfull : lltClassExpectR P N primeStarts d M aProg r
      (fun n => Fourier.circleTent (2 * Δ) (xof n)) ≤
      4 * (q : ℝ) ^ (-(w : ℝ) / 4) + 2 * Real.exp (-cm * (w : ℝ)) := by
    have hre : lltClassExpectR P N primeStarts d M aProg r
          (fun n => Fourier.circleTent (2 * Δ) (xof n)) ≤
        ‖lltClassExpect P N primeStarts d M aProg r
          (fun n => (Fourier.circleTent (2 * Δ) (xof n) : ℂ))‖ := by
      rw [lltClassExpect_ofReal, Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    have htri : ‖lltClassExpect P N primeStarts d M aProg r
          (fun n => (Fourier.circleTent (2 * Δ) (xof n) : ℂ))‖ ≤
        ‖lltClassExpect P N primeStarts d M aProg r
          (fun n => (Fourier.circleTent (2 * Δ) (xof n) : ℂ) -
            Fourier.tentPolynomial (2 * Δ) Hend (xof n))‖ +
        ‖lltClassExpect P N primeStarts d M aProg r
          (fun n => Fourier.tentPolynomial (2 * Δ) Hend (xof n))‖ := by
      have hlin : lltClassExpect P N primeStarts d M aProg r
            (fun n => (Fourier.circleTent (2 * Δ) (xof n) : ℂ)) =
          lltClassExpect P N primeStarts d M aProg r
            (fun n => (Fourier.circleTent (2 * Δ) (xof n) : ℂ) -
              Fourier.tentPolynomial (2 * Δ) Hend (xof n)) +
          lltClassExpect P N primeStarts d M aProg r
            (fun n => Fourier.tentPolynomial (2 * Δ) Hend (xof n)) := by
        unfold lltClassExpect; rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro n _; ring
      rw [hlin]; exact norm_add_le _ _
    exact hre.trans (htri.trans (by dsimp [Δ] at hpoly_bound ⊢; linarith [htrunc, hpoly_bound]))
  have hq_exp : (q : ℝ) ^ (-(w : ℝ) / 4) ≤ Real.exp (-c0 * (w : ℝ)) := by
    have h1 := hq_pow_le_exp (1 / 4) (by norm_num)
    have h2 : Real.exp (-(1 / 4 : ℝ) * Real.log 2 * (w : ℝ)) ≤ Real.exp (-c0 * (w : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [hc0_eq.symm ▸ min_le_right cm (Real.log 2 / 4)])
    rw [show -(w : ℝ) / 4 = -(1 / 4 : ℝ) * (w : ℝ) by ring]; exact h1.trans h2
  have hcm_exp : Real.exp (-cm * (w : ℝ)) ≤ Real.exp (-c0 * (w : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [hc0_eq.symm ▸ min_le_left cm (Real.log 2 / 4)])
  have h2 : lltClassExpectR P N primeStarts d M aProg r
      (fun n => 2 * Fourier.circleTent (2 * Δ) (xof n)) =
      2 * lltClassExpectR P N primeStarts d M aProg r
        (fun n => Fourier.circleTent (2 * Δ) (xof n)) := by
    unfold lltClassExpectR; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
  rw [h2]; linarith

private theorem selected_digits_step3 {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    (d M : ℕ) (aProg : ℤ) (primeStarts : Bool) (N : ℕ) (r : ZMod M)
    (cm c0 Bcoef : ℝ) (hc0_eq : c0 = min cm (Real.log 2 / 4))
    (hmode : ∀ (r : ZMod M) (a : ℤ) (D : ℕ), 1 ≤ D → Nat.Coprime a.natAbs D →
      (2 : ℝ) ^ ((lltWidth q P.natDegree N : ℝ) / 2) ≤ (D : ℝ) →
      (D : ℝ) ≤ (q : ℝ) ^ (lltLength q P.natDegree N - (lltWidth q P.natDegree N : ℝ) + 1) →
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          (originalLocalLimitWeight P N primeStarts d aProg n : ℂ) *
            e ((a : ℝ) * P.eval (n : ℝ) / (D : ℝ))‖ ≤
        2 * Real.exp (-cm * (lltWidth q P.natDegree N : ℝ)))
    (hL2 : 2 ≤ lltLength q P.natDegree N)
    (S : Finset ℕ) (hS : S ⊆ lltDigitWindow q P.natDegree N) (b : ℕ → Fin q)
    (hcoef_sum : ∀ j : ℕ,
      (∑ k ∈ Finset.Icc (-(Nat.ceil ((q : ℝ) ^ (2 * (lltWidth q P.natDegree N : ℝ))) : ℤ))
          (Nat.ceil ((q : ℝ) ^ (2 * (lltWidth q P.natDegree N : ℝ))) : ℤ),
        ‖smoothDigitCoeff q (b j) ((q : ℝ) ^ (-(lltWidth q P.natDegree N : ℝ) / 4)) k‖) ≤ Bcoef) :
    let w := lltWidth q P.natDegree N
    let Δ : ℝ := (q : ℝ) ^ (-(w : ℝ) / 4)
    let H : ℕ := Nat.ceil ((q : ℝ) ^ (2 * (w : ℝ)))
    let polyFn (n : ℕ) : ℂ := ∏ j ∈ S, smoothDigitPoly q (b j) Δ H (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) : ℝ)) : UnitAddCircle)
    ‖lltClassExpect P N primeStarts d M aProg r polyFn -
      ((lltClassMass P N primeStarts d M aProg r * ((q : ℝ)⁻¹) ^ S.card : ℝ) : ℂ)‖ ≤
      2 * Bcoef ^ S.card * Real.exp (-c0 * (w : ℝ)) := by
  intro w Δ H polyFn
  set g := P.natDegree
  set L := lltLength q g N
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < q := by linarith
  have hw_nn : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  let idx := Finset.Icc (-(H : ℤ)) (H : ℤ)
  have hprod_exp (n : ℕ) : polyFn n =
      ∑ k ∈ Fintype.piFinset (fun _ : S => idx),
        (∏ j : S, smoothDigitCoeff q (b j.val) Δ (k j)) *
          e ((∑ j : S, (k j : ℝ) / (q : ℝ) ^ (j.val + 1)) * P.eval (n : ℝ)) := by
    dsimp only [polyFn, smoothDigitPoly]
    rw [← Finset.prod_coe_sort S, Finset.prod_univ_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.prod_mul_distrib]
    congr 1
    simp_rw [fourier_real_argument]
    rw [e_eq_exp, Finset.sum_mul, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul,
      Complex.exp_sum]
    apply Finset.prod_congr rfl; intro j _
    rw [e_eq_exp]; congr 1; push_cast; ring
  have h0mem : (0 : S → ℤ) ∈ Fintype.piFinset (fun _ : S => idx) := by
    simp [idx]
  have h0val :
      (∏ j : S, smoothDigitCoeff q (b j.val) Δ ((0 : S → ℤ) j)) *
        lltClassExpect P N primeStarts d M aProg r
          (fun n => e ((∑ j : S, ((0 : S → ℤ) j : ℝ) / (q : ℝ) ^ (j.val + 1)) * P.eval (n : ℝ))) =
      ((lltClassMass P N primeStarts d M aProg r * ((q : ℝ)⁻¹) ^ S.card : ℝ) : ℂ) := by
    have hprod0 : ∏ j : S, smoothDigitCoeff q (b j.val) Δ 0 = ((((q : ℝ)⁻¹) ^ S.card : ℝ) : ℂ) := by
      simp_rw [smoothDigitCoeff_zero hq _ hΔ_pos, one_div]
      simp [Finset.prod_const]
    simp only [Pi.zero_apply, Int.cast_zero, zero_div, Finset.sum_const_zero, zero_mul, e_zero,
      hprod0]
    have hm : lltClassExpect P N primeStarts d M aProg r (fun _ => (1 : ℂ)) =
        ((lltClassMass P N primeStarts d M aProg r : ℝ) : ℂ) :=
      lltClassExpect_ofReal P N primeStarts d M aProg r (fun _ => 1)
    rw [hm]; push_cast; ring
  have hexp_all : lltClassExpect P N primeStarts d M aProg r polyFn =
      ∑ k ∈ Fintype.piFinset (fun _ : S => idx),
        (∏ j : S, smoothDigitCoeff q (b j.val) Δ (k j)) *
          lltClassExpect P N primeStarts d M aProg r
            (fun n => e ((∑ j : S, (k j : ℝ) / (q : ℝ) ^ (j.val + 1)) * P.eval (n : ℝ))) := by
    unfold lltClassExpect
    simp_rw [hprod_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro n _; ring
  rw [hexp_all, ← Finset.add_sum_erase _ _ h0mem, h0val, add_sub_cancel_left]
  calc _ ≤ ∑ k ∈ (Fintype.piFinset (fun _ : S => idx)).erase 0,
            (∏ j : S, ‖smoothDigitCoeff q (b j.val) Δ (k j)‖) *
              ‖lltClassExpect P N primeStarts d M aProg r
                (fun n => e ((∑ j : S, (k j : ℝ) / (q : ℝ) ^ (j.val + 1)) * P.eval (n : ℝ)))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul, norm_prod]
    _ ≤ ∑ k ∈ (Fintype.piFinset (fun _ : S => idx)).erase 0,
            (∏ j : S, ‖smoothDigitCoeff q (b j.val) Δ (k j)‖) *
              (2 * Real.exp (-c0 * (w : ℝ))) := by
          apply Finset.sum_le_sum; intro k hk
          have hkne : k ≠ 0 := (Finset.mem_erase.mp hk).1
          by_cases hzero_coeff : ∃ j : S, k j ≠ 0 ∧ (q : ℤ) ∣ k j
          · obtain ⟨j, hjne, hjdvd⟩ := hzero_coeff
            have hp0 : ∏ i : S, ‖smoothDigitCoeff q (b i.val) Δ (k i)‖ = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j)
                (by rw [smoothDigitCoeff_eq_zero_of_dvd hq (b j.val) hΔ_pos hjne hjdvd, norm_zero])
            rw [hp0, zero_mul, zero_mul]
          · push Not at hzero_coeff
            apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            let Snz : Finset S := Finset.univ.filter (fun j : S => k j ≠ 0)
            have hSnz_ne : Snz.Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              apply hkne; funext j
              by_contra hj
              have : j ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
              rw [hempty] at this; simp at this
            let vals : Finset ℕ := Snz.image Subtype.val
            have hvals_ne : vals.Nonempty := hSnz_ne.image _
            let jMax : ℕ := vals.max' hvals_ne
            obtain ⟨jM, hjM_mem, hjM_eq⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals_ne)
            have hjM_S : jMax ∈ S := by dsimp [jMax]; rw [← hjM_eq]; exact jM.property
            have hjM_bds := Finset.mem_Icc.mp (hS hjM_S)
            have hjM_nz : k jM ≠ 0 := (Finset.mem_filter.mp hjM_mem).2
            let Hnum : ℤ := ∑ j ∈ Snz, k j * (q : ℤ) ^ (jMax - j.val)
            have hndvd : ¬ ((q : ℤ) ∣ Hnum) := by
              intro hdvd
              have hsplit : Hnum = k jM + ∑ j ∈ Snz.erase jM, k j * (q : ℤ) ^ (jMax - j.val) := by
                dsimp [Hnum]
                rw [← Finset.add_sum_erase _ _ hjM_mem, hjM_eq, Nat.sub_self, pow_zero, mul_one]
              have htail_dvd : (q : ℤ) ∣ ∑ j ∈ Snz.erase jM, k j * (q : ℤ) ^ (jMax - j.val) := by
                apply Finset.dvd_sum; intro j hj
                have hj_ne : j ≠ jM := (Finset.mem_erase.mp hj).1
                have hj_le : j.val ≤ jMax :=
                  Finset.le_max' vals j.val (Finset.mem_image_of_mem _ (Finset.mem_erase.mp hj).2)
                have hj_lt : j.val < jMax := by
                  by_contra hge; apply hj_ne; apply Subtype.ext; omega
                have hpos : 1 ≤ jMax - j.val := by omega
                exact dvd_mul_of_dvd_right (dvd_pow_self (q : ℤ) (by omega)) _
              rw [hsplit] at hdvd
              have : (q : ℤ) ∣ k jM := (Int.dvd_add_left htail_dvd).mp hdvd
              exact hzero_coeff jM hjM_nz this
            have hsum_eq : (∑ j : S, (k j : ℝ) / (q : ℝ) ^ (j.val + 1)) =
                (Hnum : ℝ) / (q : ℝ) ^ (jMax + 1) := by
              have h1 : (∑ j : S, (k j : ℝ) / (q : ℝ) ^ (j.val + 1)) =
                  ∑ j ∈ Snz, (k j : ℝ) / (q : ℝ) ^ (j.val + 1) := by
                symm
                apply Finset.sum_subset (Finset.subset_univ _)
                intro j _ hjnot
                simp only [Snz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjnot
                simp [hjnot]
              rw [h1]
              dsimp [Hnum]
              push_cast
              rw [Finset.sum_div]
              apply Finset.sum_congr rfl; intro j hj
              have hj_le : j.val ≤ jMax :=
                Finset.le_max' vals j.val (Finset.mem_image_of_mem _ hj)
              have hpow : (q : ℝ) ^ (jMax + 1) = (q : ℝ) ^ (j.val + 1) * (q : ℝ) ^ (jMax - j.val) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow]
              have hq1 : (q : ℝ) ^ (j.val + 1) ≠ 0 := pow_ne_zero _ hqPos.ne'
              have hq2 : (q : ℝ) ^ (jMax - j.val) ≠ 0 := pow_ne_zero _ hqPos.ne'
              field_simp [hq1, hq2]
            obtain ⟨hD_ge1, hcop, hD_low, hD_high⟩ := reduced_den_of_not_dvd_pow hq jMax hndvd
            set g0 := Nat.gcd Hnum.natAbs (q ^ (jMax + 1))
            set a' : ℤ := Hnum / (g0 : ℤ)
            set D' : ℕ := q ^ (jMax + 1) / g0
            have hD'_lowR : (2 : ℝ) ^ ((w : ℝ) / 2) ≤ (D' : ℝ) := by
              have h1 : (2 : ℝ) ^ (jMax + 1) ≤ (D' : ℝ) := by exact_mod_cast hD_low
              refine le_trans ?_ h1
              rw [← Real.rpow_natCast]
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have : (w : ℝ) ≤ (jMax : ℝ) := by exact_mod_cast hjM_bds.1
              push_cast; linarith
            have hD'_highR : (D' : ℝ) ≤ (q : ℝ) ^ (L - (w : ℝ) + 1) := by
              have h1 : (D' : ℝ) ≤ (q : ℝ) ^ (jMax + 1) := by exact_mod_cast hD_high
              refine h1.trans ?_
              rw [← Real.rpow_natCast]
              apply Real.rpow_le_rpow_of_exponent_le (by linarith)
              have hj2 : jMax ≤ Nat.floor L - w := hjM_bds.2
              have hfl : (Nat.floor L : ℝ) ≤ L := Nat.floor_le (by linarith)
              have hadd : jMax + w ≤ Nat.floor L := by
                have hj1 : w ≤ jMax := hjM_bds.1
                by_cases hw0 : w = 0
                · rw [hw0] at hj2 ⊢; simpa using hj2
                · have hne : Nat.floor L - w ≠ 0 := by omega
                  omega
              have : (jMax : ℝ) + (w : ℝ) ≤ (Nat.floor L : ℝ) := by exact_mod_cast hadd
              push_cast; linarith
            have hrat_eq (n : ℕ) :
                (∑ j : S, (k j : ℝ) / (q : ℝ) ^ (j.val + 1)) * P.eval (n : ℝ) =
                  (a' : ℝ) * P.eval (n : ℝ) / (D' : ℝ) := by
              rw [hsum_eq]
              have hg0Pos : 0 < g0 := Nat.gcd_pos_of_pos_right _ (pow_pos (by omega) _)
              have hg0ne : (g0 : ℝ) ≠ 0 := by exact_mod_cast hg0Pos.ne'
              have hD'ne : (D' : ℝ) ≠ 0 := by exact_mod_cast (show D' ≠ 0 by omega)
              obtain ⟨u, hu⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left Hnum.natAbs (q ^ (jMax + 1)))
              have ha'_eq : (a' : ℝ) * (g0 : ℝ) = (Hnum : ℝ) := by
                dsimp [a']
                rw [hu, Int.mul_ediv_cancel_left u (by exact_mod_cast hg0Pos.ne')]
                push_cast at hu ⊢; linarith
              have hD'_eq : (D' : ℝ) * (g0 : ℝ) = (q : ℝ) ^ (jMax + 1) := by
                have h1 : g0 * D' = q ^ (jMax + 1) :=
                  Nat.mul_div_cancel' (Nat.gcd_dvd_right Hnum.natAbs (q ^ (jMax + 1)))
                have h2 : (g0 : ℝ) * (D' : ℝ) = (q : ℝ) ^ (jMax + 1) := by exact_mod_cast h1
                linarith
              rw [← ha'_eq, ← hD'_eq]
              field_simp [hg0ne, hD'ne]
            unfold lltClassExpect
            simp_rw [hrat_eq]
            refine (hmode r a' D' hD_ge1 hcop hD'_lowR hD'_highR).trans ?_
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have hcm_le : c0 ≤ cm := hc0_eq.symm ▸ min_le_left cm (Real.log 2 / 4)
            exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hcm_le hw_nn])
    _ ≤ (∑ k ∈ Fintype.piFinset (fun _ : S => idx),
            ∏ j : S, ‖smoothDigitCoeff q (b j.val) Δ (k j)‖) *
          (2 * Real.exp (-c0 * (w : ℝ))) := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ ≤ Bcoef ^ S.card * (2 * Real.exp (-c0 * (w : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hps : ∑ k ∈ Fintype.piFinset (fun _ : S => idx), ∏ j : S, ‖smoothDigitCoeff q (b j.val) Δ (k j)‖ =
            ∏ j : S, ∑ k ∈ idx, ‖smoothDigitCoeff q (b j.val) Δ k‖ := by
          convert Finset.sum_prod_piFinset idx (fun (j : S) (c : ℤ) => ‖smoothDigitCoeff q (b j.val) Δ c‖)
        rw [hps]
        calc ∏ j : S, ∑ k ∈ idx, ‖smoothDigitCoeff q (b j.val) Δ k‖
            ≤ ∏ _j : S, Bcoef := Finset.prod_le_prod₀
              (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (fun j _ => hcoef_sum j.val)
          _ = Bcoef ^ S.card := by simp
    _ = 2 * Bcoef ^ S.card * Real.exp (-c0 * (w : ℝ)) := by ring

private theorem abs_prod_sub_prod_le_sum (T : Finset ℕ) (f g : ℕ → ℝ)
    (hf : ∀ i ∈ T, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i ∈ T, 0 ≤ g i ∧ g i ≤ 1) :
    |(∏ j ∈ T, f j) - (∏ j ∈ T, g j)| ≤ ∑ j ∈ T, |g j - f j| := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    have hfT : ∀ i ∈ T, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgT : ∀ i ∈ T, 0 ≤ g i ∧ g i ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfj := hf j (Finset.mem_insert_self j T)
    have hP : |∏ i ∈ T, g i| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i hi => (hgT i hi).1)]
      exact Finset.prod_le_one₀ (fun i hi => (hgT i hi).1) (fun i hi => (hgT i hi).2)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hrewrite : f j * (∏ i ∈ T, f i) - g j * (∏ i ∈ T, g i) =
        f j * ((∏ i ∈ T, f i) - (∏ i ∈ T, g i)) + (f j - g j) * (∏ i ∈ T, g i) := by ring
    rw [hrewrite]
    calc |f j * ((∏ i ∈ T, f i) - (∏ i ∈ T, g i)) + (f j - g j) * (∏ i ∈ T, g i)|
        ≤ |f j| * |(∏ i ∈ T, f i) - (∏ i ∈ T, g i)| + |f j - g j| * |∏ i ∈ T, g i| := by
          simpa [abs_mul] using abs_add_le (f j * ((∏ i ∈ T, f i) - (∏ i ∈ T, g i)))
            ((f j - g j) * (∏ i ∈ T, g i))
      _ ≤ 1 * (∑ i ∈ T, |g i - f i|) + |g j - f j| * 1 := by
          rw [abs_sub_comm (f j) (g j)]
          exact add_le_add
            (mul_le_mul (by rw [abs_of_nonneg hfj.1]; exact hfj.2) (ih hfT hgT) (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hP (abs_nonneg _))
      _ = |g j - f j| + ∑ i ∈ T, |g i - f i| := by ring

private theorem selected_digits_pt {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ) (hInt : IsIntValuedOnNat P)
    (Δ : ℝ) (S : Finset ℕ) (b : ℕ → Fin q)
    (hΔ_pos : 0 < Δ) (hΔsmall : Δ < 1 / (4 * (q : ℝ)))
    (n : ℕ) (hnn : nonnegativeArgument P.eval n) :
    |(∏ j ∈ S, if polyDigit q P j n = (b j).val then (1 : ℝ) else 0) -
     (∏ j ∈ S, smoothDigit q (b j) Δ (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) : ℝ)) : UnitAddCircle))| ≤
      ∑ j ∈ S,
        (2 * Fourier.circleTent (2 * Δ)
          (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - ((b j).val : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle) +
         2 * Fourier.circleTent (2 * Δ)
          (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - (((b j).val + 1 : ℕ) : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle)) := by
  obtain ⟨z, hz⟩ := hInt n
  have hznn : 0 ≤ z := Int.floor_nonneg.mp (by unfold nonnegativeArgument at hnn; dsimp only at hnn; rwa [hz, Int.floor_intCast] at hnn)
  have hzNat : ((Int.floor (P.eval (n : ℝ))).toNat : ℝ) = P.eval (n : ℝ) := by
    rw [hz, Int.floor_intCast]
    have : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hznn
    exact this
  have hind_eq : (∏ j ∈ S, if polyDigit q P j n = (b j).val then (1 : ℝ) else 0) =
      ∏ j ∈ S, digitArcIndicator q (b j) (P.eval (n : ℝ) / (q : ℝ) ^ (j + 1)) := by
    apply Finset.prod_congr rfl; intro j _
    rw [← hzNat, digitArcIndicator_nat_div hq (b j)]
    unfold polyDigit
    rw [hz, Int.floor_intCast]
  rw [hind_eq]
  have hsum_tel := abs_prod_sub_prod_le_sum S
    (fun j => digitArcIndicator q (b j) (P.eval (n : ℝ) / (q : ℝ) ^ (j + 1)))
    (fun j => smoothDigit q (b j) Δ (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) : ℝ)) : UnitAddCircle))
    (fun j _ => by dsimp [digitArcIndicator]; split_ifs <;> norm_num)
    (fun j _ => smoothDigit_bounds hq (b j) hΔ_pos hΔsmall _)
  exact hsum_tel.trans (Finset.sum_le_sum fun j _ =>
    abs_smoothDigit_sub_indicator_le hq (b j) hΔ_pos hΔsmall _)

private theorem selected_digits_step1 {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ) (hInt : IsIntValuedOnNat P)
    (d M : ℕ) (aProg : ℤ) (primeStarts : Bool) (N : ℕ) (r : ZMod M)
    (c0 : ℝ) (w : ℕ) (Δ : ℝ) (S : Finset ℕ) (b : ℕ → Fin q)
    (hΔ_pos : 0 < Δ) (hΔsmall : Δ < 1 / (4 * (q : ℝ)))
    (hent_bound : ∀ j ∈ S, ∀ m : ℕ,
      lltClassExpectR P N primeStarts d M aProg r
        (fun n => 2 * Fourier.circleTent (2 * Δ)
          (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - (m : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle)) ≤
        12 * Real.exp (-c0 * (w : ℝ))) :
    |lltClassExpectR P N primeStarts d M aProg r
        (fun n => ∏ j ∈ S, if polyDigit q P j n = (b j).val then (1 : ℝ) else 0) -
      lltClassExpectR P N primeStarts d M aProg r
        (fun n => ∏ j ∈ S, smoothDigit q (b j) Δ (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) : ℝ)) : UnitAddCircle))| ≤
      24 * (S.card : ℝ) * Real.exp (-c0 * (w : ℝ)) := by
  let indFn (n : ℕ) : ℝ := ∏ j ∈ S, if polyDigit q P j n = (b j).val then (1 : ℝ) else 0
  let smFn (n : ℕ) : ℝ := ∏ j ∈ S, smoothDigit q (b j) Δ (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) : ℝ)) : UnitAddCircle)
  change |lltClassExpectR P N primeStarts d M aProg r indFn -
    lltClassExpectR P N primeStarts d M aProg r smFn| ≤
    24 * (S.card : ℝ) * Real.exp (-c0 * (w : ℝ))
  have heq : lltClassExpectR P N primeStarts d M aProg r indFn -
      lltClassExpectR P N primeStarts d M aProg r smFn =
      lltClassExpectR P N primeStarts d M aProg r (fun n => indFn n - smFn n) := by
    unfold lltClassExpectR; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n _; exact (mul_sub _ _ _).symm
  rw [heq]
  calc |lltClassExpectR P N primeStarts d M aProg r (fun n => indFn n - smFn n)|
      ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          originalLocalLimitWeight P N primeStarts d aProg n * |indFn n - smFn n| := by
        unfold lltClassExpectR
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [abs_mul, abs_of_nonneg (originalLocalLimitWeight_nonneg P N primeStarts d aProg n)]
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          originalLocalLimitWeight P N primeStarts d aProg n *
            ∑ j ∈ S,
              (2 * Fourier.circleTent (2 * Δ)
                (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - ((b j).val : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle) +
               2 * Fourier.circleTent (2 * Δ)
                (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - (((b j).val + 1 : ℕ) : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle)) := by
        apply Finset.sum_le_sum; intro n _
        by_cases hnn : nonnegativeArgument P.eval n
        · exact mul_le_mul_of_nonneg_left (selected_digits_pt hq P hInt Δ S b hΔ_pos hΔsmall n hnn)
            (originalLocalLimitWeight_nonneg P N primeStarts d aProg n)
        · have hz : originalLocalLimitWeight P N primeStarts d aProg n = 0 := by
            simp [originalLocalLimitWeight, originalLocalLimitRawWeight, hnn]
          simp [hz]
    _ = ∑ j ∈ S,
          (lltClassExpectR P N primeStarts d M aProg r
            (fun n => 2 * Fourier.circleTent (2 * Δ)
              (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - ((b j).val : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle)) +
           lltClassExpectR P N primeStarts d M aProg r
            (fun n => 2 * Fourier.circleTent (2 * Δ)
              (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - (((b j).val + 1 : ℕ) : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle))) := by
        unfold lltClassExpectR
        trans ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod M) = r),
          ∑ j ∈ S, originalLocalLimitWeight P N primeStarts d aProg n *
            (2 * Fourier.circleTent (2 * Δ)
              (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - ((b j).val : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle) +
             2 * Fourier.circleTent (2 * Δ)
              (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - (((b j).val + 1 : ℕ) : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle))
        · apply Finset.sum_congr rfl; intro n _; exact Finset.mul_sum _ _ _
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n _; exact mul_add _ _ _
    _ ≤ ∑ _j ∈ S, (12 * Real.exp (-c0 * (w : ℝ)) + 12 * Real.exp (-c0 * (w : ℝ))) :=
        Finset.sum_le_sum fun j hj => add_le_add (hent_bound j hj (b j).val) (hent_bound j hj ((b j).val + 1))
    _ = 24 * (S.card : ℝ) * Real.exp (-c0 * (w : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Paper: `b:local-limit-selected-digits` (`appendices/integer-laws.tex`). Uniform joint
distribution of any `t ≤ (log L)^2` selected digits in the middle window `J = [w, ⌊L⌋ - w]`, for
every residue class `r : ZMod M` (`d ∣ M`) and both `primeStarts = false` (`h = 1`) and
`primeStarts = true` (`h = 1_prime`). -/
theorem selected_digits_estimate {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    (hg : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (hInt : IsIntValuedOnNat P)
    (d M : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M) (hdM : d ∣ M) (aProg : ℤ) (primeStarts : Bool) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N : ℕ in atTop,
        ∀ (r : ZMod M) (S : Finset ℕ),
          S ⊆ lltDigitWindow q P.natDegree N →
          (S.card : ℝ) ≤ (Real.log (lltLength q P.natDegree N)) ^ 2 →
          ∀ (b : ℕ → Fin q),
            |lltClassExpectR P N primeStarts d M aProg r
                (fun n => ∏ j ∈ S, if polyDigit q P j n = (b j).val then (1 : ℝ) else 0) -
              lltClassMass P N primeStarts d M aProg r * ((q : ℝ)⁻¹) ^ S.card| ≤
                Real.exp (-c * (lltWidth q P.natDegree N : ℝ)) := by
  let g := P.natDegree
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < q := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  obtain ⟨cm, hcm_pos, hmode_ev⟩ := rational_mode_bound hq P hg hlead hInt d M hd hM hdM aProg primeStarts
  let c0 : ℝ := min cm (Real.log 2 / 4)
  have hc0_pos : 0 < c0 := lt_min hcm_pos (by positivity)
  let c : ℝ := c0 / 2
  have hc_pos : 0 < c := by positivity
  have hΔ_small_ev : ∀ᶠ N : ℕ in atTop,
      (q : ℝ) ^ (-(lltWidth q g N : ℝ) / 4) < 1 / (4 * (q : ℝ)) ∧
      2 ≤ lltWidth q g N ∧
      2 ≤ lltLength q g N ∧
      1 ≤ Real.log (lltLength q g N) := by
    have ht : Tendsto (fun N : ℕ => (q : ℝ) ^ ((lltWidth q g N : ℝ) / 4)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (q : ℝ) (by linarith)).comp
        ((tendsto_lltWidth_atTop (g := g) hq (by omega)).atTop_div_const (by norm_num))
    have h1 := ht.eventually (eventually_gt_atTop (4 * (q : ℝ)))
    have h2 := (tendsto_lltWidth_atTop (g := g) hq (by omega)).eventually (eventually_ge_atTop (2 : ℝ))
    have h3 := (tendsto_lltLength_atTop (g := g) hq (by omega)).eventually (eventually_ge_atTop (Real.exp 1))
    filter_upwards [h1, h2, h3] with N hq4 hw2 hLe
    refine ⟨?_, by exact_mod_cast hw2, by linarith [Real.add_one_le_exp (1 : ℝ)], ?_⟩
    · rw [show -(lltWidth q g N : ℝ) / 4 = -((lltWidth q g N : ℝ) / 4) by ring,
        Real.rpow_neg hqPos.le, one_div]
      exact inv_strictAnti₀ (by positivity) hq4
    · simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hLe
  have hcost_ev : ∀ᶠ N : ℕ in atTop,
      (28 * (Real.log (lltLength q g N)) ^ 2 + 4) *
        ((3 + Real.log (q : ℝ) * (lltWidth q g N : ℝ)) ^
          Nat.floor ((Real.log (lltLength q g N)) ^ 2)) ≤
        Real.exp ((c0 / 2) * (lltWidth q g N : ℝ)) := by
    let Bbase : ℝ := 3 + Real.log (q : ℝ)
    have hBbase_ge1 : 1 ≤ Bbase := by dsimp [Bbase]; linarith
    have hlog := eventually_log_sq_mul_log_width_le (g := g) hq (by omega)
      (C := Bbase) (α := c0 / 4) hBbase_ge1 (by positivity)
    have hconst : ∀ᶠ N : ℕ in atTop,
        28 * (Real.log (lltLength q g N)) ^ 2 + 4 ≤ Real.exp ((c0 / 4) * (lltWidth q g N : ℝ)) := by
      have hlogL := Real.tendsto_log_atTop.comp (tendsto_lltLength_atTop (g := g) hq (by omega))
      filter_upwards [hlogL.eventually (eventually_ge_atTop (max 2 (max (128 / c0) (8 / c0))))]
        with N hu
      set u := Real.log (lltLength q g N)
      set w := (lltWidth q g N : ℝ)
      have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
      have hu8 : 8 / c0 ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
      have hw_ge : u ^ 3 ≤ w := Nat.le_ceil _
      have h32 : 28 * u ^ 2 + 4 ≤ 32 * u ^ 2 := by nlinarith
      have hlin : 32 * u ^ 2 ≤ 1 + (c0 / 4) * w := by
        have h1 : 128 ≤ c0 * u := by
          have := (le_max_left (128 / c0) (8 / c0)).trans ((le_max_right 2 _).trans hu)
          exact ((div_le_iff₀ hc0_pos).mp this).trans_eq (mul_comm _ _)
        have h2 : 128 * u ^ 2 ≤ c0 * u ^ 3 := by nlinarith [sq_nonneg u]
        have h3 : c0 * u ^ 3 ≤ c0 * w := mul_le_mul_of_nonneg_left hw_ge hc0_pos.le
        linarith
      exact h32.trans (hlin.trans (by linarith [Real.add_one_le_exp ((c0 / 4) * w)]))
    filter_upwards [hlog, hconst, hΔ_small_ev] with N hl hc' ⟨_, hw2, _, hu1⟩
    set u := Real.log (lltLength q g N)
    set w := (lltWidth q g N : ℝ)
    have hw_r1 : 1 ≤ w := by dsimp [w]; exact_mod_cast (show 1 ≤ lltWidth q g N by omega)
    have hbase_le : 3 + Real.log (q : ℝ) * w ≤ Bbase * w := by dsimp [Bbase]; nlinarith
    have hbase_pos : 0 < 3 + Real.log (q : ℝ) * w := by positivity
    have hpow_le : (3 + Real.log (q : ℝ) * w) ^ Nat.floor (u ^ 2) ≤
        Real.exp ((c0 / 4) * w) := by
      have hfl : (Nat.floor (u ^ 2) : ℝ) ≤ u ^ 2 := Nat.floor_le (sq_nonneg u)
      have hlog_nn : 0 ≤ Real.log (Bbase * w) := Real.log_nonneg (by nlinarith)
      calc (3 + Real.log (q : ℝ) * w) ^ Nat.floor (u ^ 2)
          ≤ (Bbase * w) ^ Nat.floor (u ^ 2) := pow_le_pow_left₀ hbase_pos.le hbase_le _
        _ = Real.exp ((Nat.floor (u ^ 2) : ℝ) * Real.log (Bbase * w)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
        _ ≤ Real.exp (u ^ 2 * Real.log (Bbase * w)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hfl hlog_nn)
        _ ≤ Real.exp ((c0 / 4) * w) := Real.exp_le_exp.mpr hl
    calc (28 * u ^ 2 + 4) * (3 + Real.log (q : ℝ) * w) ^ Nat.floor (u ^ 2)
        ≤ Real.exp ((c0 / 4) * w) * Real.exp ((c0 / 4) * w) :=
          mul_le_mul hc' hpow_le (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((c0 / 2) * w) := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [hmode_ev, hΔ_small_ev, hcost_ev] with N hmode ⟨hΔsmall, hw2, hL2, hu1⟩ hcost
  have hw1 : 1 ≤ lltWidth q g N := by omega
  intro r S hS hScard b
  set w := lltWidth q g N
  set L := lltLength q g N
  set Δ : ℝ := (q : ℝ) ^ (-(w : ℝ) / 4)
  set H : ℕ := Nat.ceil ((q : ℝ) ^ (2 * (w : ℝ)))
  set Hend : ℕ := Nat.floor ((q : ℝ) ^ ((w : ℝ) / 2))
  have hw_nn : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast hw1
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hH_ge1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by
    intro hz; have hceil := Nat.le_ceil ((q : ℝ) ^ (2 * (w : ℝ)))
    have h0 : (H : ℝ) = 0 := by exact_mod_cast hz
    linarith [Real.rpow_pos_of_pos hqPos (2 * (w : ℝ))])
  have hHend_ge1 : 1 ≤ Hend := Nat.le_floor (by
    rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith [hqR]) (by positivity))
  have hHend_ge_half : (q : ℝ) ^ ((w : ℝ) / 2) / 2 ≤ (Hend : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((q : ℝ) ^ ((w : ℝ) / 2))
    have h3 : (2 : ℝ) ≤ (q : ℝ) ^ ((w : ℝ) / 2) := by
      have hw2' : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
      calc (2 : ℝ) ≤ (q : ℝ) := hqR
        _ = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (q : ℝ) ^ ((w : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  have hq_pow_le_exp (s : ℝ) (hs : 0 ≤ s) :
      (q : ℝ) ^ (-s * (w : ℝ)) ≤ Real.exp (-s * Real.log 2 * (w : ℝ)) := by
    rw [Real.rpow_def_of_pos hqPos]
    apply Real.exp_le_exp.mpr
    have hlog_le : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hqR
    have hmul := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hs hw_nn)
    linarith
  have hent_bound (j : ℕ) (hj : j ∈ lltDigitWindow q g N) (m : ℤ) :
      lltClassExpectR P N primeStarts d M aProg r
        (fun n => 2 * Fourier.circleTent (2 * Δ)
          (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) - (m : ℝ) / (q : ℝ) : ℝ)) : UnitAddCircle)) ≤
        12 * Real.exp (-c0 * (w : ℝ)) :=
    selected_digits_endpoint_bound hq P d M aProg primeStarts N r cm c0 rfl
      hmode hΔsmall hw2 hL2 j hj m
  -- Step 1: replace exact digit indicators by smoothDigit
  let indFn (n : ℕ) : ℝ := ∏ j ∈ S, if polyDigit q P j n = (b j).val then (1 : ℝ) else 0
  let smFn (n : ℕ) : ℝ := ∏ j ∈ S, smoothDigit q (b j) Δ (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) : ℝ)) : UnitAddCircle)
  let polyFn (n : ℕ) : ℂ := ∏ j ∈ S, smoothDigitPoly q (b j) Δ H (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) : ℝ)) : UnitAddCircle)
  have hstep1 : |lltClassExpectR P N primeStarts d M aProg r indFn -
      lltClassExpectR P N primeStarts d M aProg r smFn| ≤
      24 * (S.card : ℝ) * Real.exp (-c0 * (w : ℝ)) :=
    selected_digits_step1 hq P hInt d M aProg primeStarts N r c0 w Δ S b hΔ_pos hΔsmall
      (fun j hj m => by simpa only [Int.cast_natCast] using hent_bound j (hS hj) (m : ℤ))
  -- Step 2: replace smoothDigit by smoothDigitPoly (cutoff H)
  let Bcoef : ℝ := 3 + Real.log (q : ℝ) * (w : ℝ)
  have hBcoef_ge1 : 1 ≤ Bcoef := by dsimp [Bcoef]; linarith [mul_nonneg hlogq.le hw_nn]
  have hlog_invΔ : Real.log (1 / Δ) = Real.log (q : ℝ) * (w : ℝ) / 4 := by
    dsimp [Δ]; rw [one_div, ← Real.rpow_neg hqPos.le, Real.log_rpow hqPos]; ring
  have hcoef_sum (j : ℕ) :
      (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ‖smoothDigitCoeff q (b j) Δ k‖) ≤ Bcoef := by
    refine (sum_norm_smoothDigitCoeff_le hq (b j) hΔ_pos hΔsmall H).trans ?_
    rw [hlog_invΔ]; dsimp [Bcoef]; linarith [mul_nonneg hlogq.le hw_nn]
  have hstep2 : ‖lltClassExpect P N primeStarts d M aProg r (fun n => (smFn n : ℂ)) -
      lltClassExpect P N primeStarts d M aProg r polyFn‖ ≤
      2 * (S.card : ℝ) * Bcoef ^ S.card * Real.exp (-c0 * (w : ℝ)) := by
    have htrunc_err : 2 / (Δ * (H : ℝ)) ≤ 2 * Real.exp (-c0 * (w : ℝ)) := by
      have hH_lb : (q : ℝ) ^ (2 * (w : ℝ)) ≤ (H : ℝ) := Nat.le_ceil _
      calc 2 / (Δ * (H : ℝ))
          ≤ 2 / (Δ * (q : ℝ) ^ (2 * (w : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hH_lb hΔ_pos.le)
        _ = 2 * (q : ℝ) ^ (-(7 / 4 : ℝ) * (w : ℝ)) := by
            dsimp [Δ]; rw [← Real.rpow_add hqPos,
              show -(w : ℝ) / 4 + 2 * (w : ℝ) = (7 / 4 : ℝ) * (w : ℝ) by ring,
              div_eq_mul_inv, ← Real.rpow_neg hqPos.le]
            congr 2; ring
        _ ≤ 2 * Real.exp (-(7 / 4 : ℝ) * Real.log 2 * (w : ℝ)) :=
            mul_le_mul_of_nonneg_left (hq_pow_le_exp (7 / 4) (by norm_num)) (by norm_num)
        _ ≤ 2 * Real.exp (-c0 * (w : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by
                have h1 : c0 ≤ Real.log 2 / 4 := min_le_right cm (Real.log 2 / 4)
                have h2 := mul_le_mul_of_nonneg_right h1 hw_nn
                have h3 : 0 ≤ Real.log 2 * (w : ℝ) := mul_nonneg hlog2.le hw_nn
                linarith)) (by norm_num)
    have hlin : lltClassExpect P N primeStarts d M aProg r (fun n => (smFn n : ℂ)) -
        lltClassExpect P N primeStarts d M aProg r polyFn =
        lltClassExpect P N primeStarts d M aProg r (fun n => (smFn n : ℂ) - polyFn n) := by
      unfold lltClassExpect; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro n _; ring
    rw [hlin]
    refine norm_lltClassExpect_le_const P N primeStarts d M aProg r _ _ (by positivity) ?_
    intro n _ _
    have hsm_cast : (smFn n : ℂ) =
        ∏ j ∈ S, (smoothDigit q (b j) Δ (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) : ℝ)) : UnitAddCircle) : ℂ) := by
      dsimp [smFn]; push_cast; rfl
    rw [hsm_cast]
    have htel := norm_prod_sub_prod_le S
      (fun j => (smoothDigit q (b j) Δ (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) : ℝ)) : UnitAddCircle) : ℂ))
      (fun j => smoothDigitPoly q (b j) Δ H (((P.eval (n : ℝ) / (q : ℝ) ^ (j + 1) : ℝ)) : UnitAddCircle))
      hBcoef_ge1 (by positivity : 0 ≤ 2 * Real.exp (-c0 * (w : ℝ)))
      (fun j _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (smoothDigit_bounds hq (b j) hΔ_pos hΔsmall _).1]
        exact (smoothDigit_bounds hq (b j) hΔ_pos hΔsmall _).2.trans hBcoef_ge1)
      (fun j _ => by
        unfold smoothDigitPoly
        refine (norm_sum_le _ _).trans ?_
        simpa only [norm_mul, fourier_real_argument, norm_e, mul_one] using hcoef_sum j)
      (fun j _ => (norm_smoothDigit_sub_poly_le hq (b j) hΔ_pos hΔsmall H hH_ge1 _).trans htrunc_err)
    exact htel.trans_eq (by ring)
  have hstep3 : ‖lltClassExpect P N primeStarts d M aProg r polyFn -
      ((lltClassMass P N primeStarts d M aProg r * ((q : ℝ)⁻¹) ^ S.card : ℝ) : ℂ)‖ ≤
      2 * Bcoef ^ S.card * Real.exp (-c0 * (w : ℝ)) :=
    selected_digits_step3 hq P d M aProg primeStarts N r cm c0 Bcoef rfl hmode hL2 S hS b hcoef_sum
  -- Combine Steps 1, 2, 3
  have hS_le_fl : S.card ≤ Nat.floor ((Real.log L) ^ 2) := Nat.le_floor hScard
  have hBpow_le : Bcoef ^ S.card ≤ Bcoef ^ Nat.floor ((Real.log L) ^ 2) :=
    pow_le_pow_right₀ hBcoef_ge1 hS_le_fl
  have hBpow_ge1 : 1 ≤ Bcoef ^ S.card := one_le_pow₀ hBcoef_ge1
  have hstep2R : |lltClassExpectR P N primeStarts d M aProg r smFn -
      lltClassMass P N primeStarts d M aProg r * ((q : ℝ)⁻¹) ^ S.card| ≤
      (2 * (S.card : ℝ) * Bcoef ^ S.card + 2 * Bcoef ^ S.card) * Real.exp (-c0 * (w : ℝ)) := by
    have hnorm_eq :
        |lltClassExpectR P N primeStarts d M aProg r smFn -
          lltClassMass P N primeStarts d M aProg r * ((q : ℝ)⁻¹) ^ S.card| =
        ‖lltClassExpect P N primeStarts d M aProg r (fun n => (smFn n : ℂ)) -
          ((lltClassMass P N primeStarts d M aProg r * ((q : ℝ)⁻¹) ^ S.card : ℝ) : ℂ)‖ := by
      rw [lltClassExpect_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (lltClassExpect P N primeStarts d M aProg r (fun n => (smFn n : ℂ)))
      (lltClassExpect P N primeStarts d M aProg r polyFn)
      ((lltClassMass P N primeStarts d M aProg r * ((q : ℝ)⁻¹) ^ S.card : ℝ) : ℂ)
    exact htri.trans (by linarith [hstep2, hstep3])
  have htot := (abs_sub_le _ _ _).trans (add_le_add hstep1 hstep2R)
  calc _ ≤ (24 * (S.card : ℝ) + 2 * (S.card : ℝ) * Bcoef ^ S.card + 2 * Bcoef ^ S.card) *
          Real.exp (-c0 * (w : ℝ)) := by linarith
    _ ≤ (28 * (Real.log L) ^ 2 + 4) * Bcoef ^ Nat.floor ((Real.log L) ^ 2) *
          Real.exp (-c0 * (w : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have h1 : 24 * (S.card : ℝ) ≤ 24 * (Real.log L) ^ 2 * Bcoef ^ Nat.floor ((Real.log L) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hScard (by norm_num : (0 : ℝ) ≤ 24)
          exact this.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hBcoef_ge1))
        have h2 : 2 * (S.card : ℝ) * Bcoef ^ S.card ≤
            2 * (Real.log L) ^ 2 * Bcoef ^ Nat.floor ((Real.log L) ^ 2) := by
          exact mul_le_mul (by linarith) hBpow_le (by positivity) (by positivity)
        have h3 : 2 * Bcoef ^ S.card ≤ 2 * Bcoef ^ Nat.floor ((Real.log L) ^ 2) := by linarith
        nlinarith [one_le_pow₀ hBcoef_ge1 (n := Nat.floor ((Real.log L) ^ 2))]
    _ ≤ Real.exp ((c0 / 2) * (w : ℝ)) * Real.exp (-c0 * (w : ℝ)) :=
        mul_le_mul_of_nonneg_right hcost (Real.exp_pos _).le
    _ = Real.exp (-c * (w : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp [c]; ring

end

end GelfondSarnak.LocalLimit
