import GelfondSarnak.Morphic.ZeroFreqTwist

/-!
# Frequency zero: tools for the assembly over dyadic bands

Paper, proof of Lemma d:short-projected: "On a subsequence with `|t| < 1`, the first factor is
`n^{it} + O(H/X)`. Pass to limits of `t` and of the second factor times `N_j^{it}`; the
approximant is then a fixed continuous function of `x` on this closed band. Cover `(0,c]` by
disjoint dyadic bands and sum their normalized errors."

In the Lean proof the bands are glued with a continuous partition of unity in the height (ramps
on the grid `a_m = c(3/4)^m`), so that every test function is continuous:

* `rampSeq`, `chiPart`: `χ_m = ρ_{m+1} − ρ_m ≥ 0`, `∑_{m<K} χ_m = ρ_K ≤ 1`, `χ_m` lives on
  `[a_{m+1}, 2a_{m+1}]` below `c`, `1 − ρ_K` lives below `a_{K−1}`;
* `norm_sub_partition_sq_le`: `|F − ∑χ_mφ_m|² ≤ 2(1 − ∑χ_m)²|F|² + 2∑χ_m|F − φ_m|²`;
* `norm_mrIntegralFactor_sub_le`: `|H⁻¹∫_n^{n+H}v^{it}dv − n^{it}| ≤ |t|H/n`;
* `shortAvg_sample`: at the sample `n`, `L_{H,0}(g b_θ A)` is the short mean of `a_j g b_θ`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs Real Finset
open scoped BigOperators

/-! ### A partition of unity in the height -/

/-- The ramp from `0` at `a` to `1` at `b`. -/
def ramp (a b x : ℝ) : ℝ := min 1 (max 0 ((x - a) / (b - a)))

theorem continuous_ramp (a b : ℝ) : Continuous (ramp a b) :=
  continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))

theorem ramp_nonneg (a b x : ℝ) : 0 ≤ ramp a b x :=
  le_min zero_le_one (le_max_left _ _)

theorem ramp_le_one (a b x : ℝ) : ramp a b x ≤ 1 := min_le_left _ _

theorem ramp_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : ramp a b x = 0 := by
  have : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [ramp, max_eq_left this, min_eq_right zero_le_one]

theorem ramp_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : ramp a b x = 1 := by
  have : 1 ≤ (x - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [ramp, max_eq_right (by linarith), min_eq_left this]

/-- The grid `a_m = c(3/4)^m`. -/
def grid (c : ℝ) (m : ℕ) : ℝ := c * (3 / 4) ^ m

theorem grid_pos {c : ℝ} (hc : 0 < c) (m : ℕ) : 0 < grid c m := by unfold grid; positivity

theorem grid_succ (c : ℝ) (m : ℕ) : grid c (m + 1) = 3 / 4 * grid c m := by
  unfold grid; ring

theorem grid_succ_lt {c : ℝ} (hc : 0 < c) (m : ℕ) : grid c (m + 1) < grid c m := by
  rw [grid_succ]; linarith [grid_pos hc m]

/-- `ρ_0 = 0`, `ρ_{k+1} = ramp(a_{k+1}, a_k)`. -/
def rampSeq (c : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | k + 1 => ramp (grid c (k + 1)) (grid c k)

/-- `χ_m = ρ_{m+1} − ρ_m`. -/
def chiPart (c : ℝ) (m : ℕ) (x : ℝ) : ℝ := rampSeq c (m + 1) x - rampSeq c m x

theorem continuous_rampSeq (c : ℝ) (k : ℕ) : Continuous (rampSeq c k) := by
  cases k with
  | zero => exact continuous_const
  | succ k => exact continuous_ramp _ _

theorem continuous_chiPart (c : ℝ) (m : ℕ) : Continuous (chiPart c m) :=
  (continuous_rampSeq c (m + 1)).sub (continuous_rampSeq c m)

theorem rampSeq_nonneg (c : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ rampSeq c k x := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact ramp_nonneg _ _ _

theorem rampSeq_le_one (c : ℝ) (k : ℕ) (x : ℝ) : rampSeq c k x ≤ 1 := by
  cases k with
  | zero => exact zero_le_one
  | succ k => exact ramp_le_one _ _ _

theorem rampSeq_mono {c : ℝ} (hc : 0 < c) (k : ℕ) (x : ℝ) :
    rampSeq c k x ≤ rampSeq c (k + 1) x := by
  cases k with
  | zero => exact ramp_nonneg _ _ _
  | succ k =>
    show ramp (grid c (k + 1)) (grid c k) x ≤ ramp (grid c (k + 2)) (grid c (k + 1)) x
    by_cases hx : x ≤ grid c (k + 1)
    · rw [ramp_of_le (grid_succ_lt hc k) hx]; exact ramp_nonneg _ _ _
    · push Not at hx
      rw [ramp_of_ge (grid_succ_lt hc (k + 1)) hx.le]; exact ramp_le_one _ _ _

theorem chiPart_nonneg {c : ℝ} (hc : 0 < c) (m : ℕ) (x : ℝ) : 0 ≤ chiPart c m x := by
  unfold chiPart; linarith [rampSeq_mono hc m x]

theorem chiPart_le_one {c : ℝ} (hc : 0 < c) (m : ℕ) (x : ℝ) : chiPart c m x ≤ 1 := by
  unfold chiPart; linarith [rampSeq_le_one c (m + 1) x, rampSeq_nonneg c m x]

theorem sum_chiPart (c : ℝ) (K : ℕ) (x : ℝ) :
    ∑ m ∈ Finset.range K, chiPart c m x = rampSeq c K x := by
  unfold chiPart
  rw [Finset.sum_range_sub (fun k => rampSeq c k x)]
  simp [rampSeq]

/-- Below `c`, `χ_m` lives on `[a_{m+1}, 2a_{m+1}]`. -/
theorem chiPart_support {c : ℝ} (hc : 0 < c) {m : ℕ} {x : ℝ} (hx : chiPart c m x ≠ 0)
    (hxc : x ≤ c) : grid c (m + 1) ≤ x ∧ x ≤ 2 * grid c (m + 1) := by
  constructor
  · by_contra hlt
    push Not at hlt
    apply hx
    unfold chiPart
    have h1 : rampSeq c (m + 1) x = 0 := ramp_of_le (grid_succ_lt hc m) hlt.le
    have h2 : rampSeq c m x = 0 := by
      cases m with
      | zero => rfl
      | succ k =>
        exact ramp_of_le (grid_succ_lt hc k) (hlt.le.trans (grid_succ_lt hc (k + 1)).le)
    rw [h1, h2, sub_zero]
  · cases m with
    | zero =>
      have : grid c 0 = c := by simp [grid]
      rw [grid_succ, this]; linarith
    | succ k =>
      by_contra hgt
      push Not at hgt
      have hk : grid c k ≤ x := by
        have : grid c (k + 1 + 1) = 9 / 16 * grid c k := by rw [grid_succ, grid_succ]; ring
        rw [this] at hgt
        linarith [grid_pos hc k]
      apply hx
      unfold chiPart
      have h1 : rampSeq c (k + 2) x = 1 :=
        ramp_of_ge (grid_succ_lt hc (k + 1)) ((grid_succ_lt hc k).le.trans hk)
      have h2 : rampSeq c (k + 1) x = 1 := ramp_of_ge (grid_succ_lt hc k) hk
      rw [h1, h2, sub_self]

/-- `1 − ρ_K` lives below `a_{K−1}`. -/
theorem one_sub_rampSeq {c : ℝ} (hc : 0 < c) (K : ℕ) {x : ℝ} (hx : grid c K ≤ x) :
    rampSeq c (K + 1) x = 1 :=
  ramp_of_ge (grid_succ_lt hc K) hx

/-- `|F − ∑χ_mφ_m|² ≤ 2(1 − ∑χ_m)²|F|² + 2∑χ_m|F − φ_m|²` for weights `χ_m ≥ 0`,
`∑χ_m ≤ 1`. -/
theorem norm_sub_partition_sq_le (s : Finset ℕ) (χ : ℕ → ℝ) (hχ0 : ∀ m, 0 ≤ χ m)
    (hsum : ∑ m ∈ s, χ m ≤ 1) (F : ℂ) (φ : ℕ → ℂ) :
    ‖F - ∑ m ∈ s, (χ m : ℂ) * φ m‖ ^ 2 ≤
      2 * (1 - ∑ m ∈ s, χ m) ^ 2 * ‖F‖ ^ 2 + 2 * ∑ m ∈ s, χ m * ‖F - φ m‖ ^ 2 := by
  have e : F - ∑ m ∈ s, (χ m : ℂ) * φ m =
      ((1 - ∑ m ∈ s, χ m : ℝ) : ℂ) * F + ∑ m ∈ s, (χ m : ℂ) * (F - φ m) := by
    push_cast
    rw [sub_mul, one_mul, Finset.sum_mul]
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  have hs0 : 0 ≤ 1 - ∑ m ∈ s, χ m := by linarith
  have h1 : ‖F - ∑ m ∈ s, (χ m : ℂ) * φ m‖ ≤
      (1 - ∑ m ∈ s, χ m) * ‖F‖ + ∑ m ∈ s, χ m * ‖F - φ m‖ := by
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    · refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ0 m)]
  have hcs : (∑ m ∈ s, χ m * ‖F - φ m‖) ^ 2 ≤ ∑ m ∈ s, χ m * ‖F - φ m‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun m => Real.sqrt (χ m))
      (fun m => Real.sqrt (χ m) * ‖F - φ m‖)
    have e1 : ∀ m, Real.sqrt (χ m) * (Real.sqrt (χ m) * ‖F - φ m‖) = χ m * ‖F - φ m‖ :=
      fun m => by rw [← mul_assoc, Real.mul_self_sqrt (hχ0 m)]
    have e2 : ∀ m, Real.sqrt (χ m) ^ 2 = χ m := fun m => Real.sq_sqrt (hχ0 m)
    have e3 : ∀ m, (Real.sqrt (χ m) * ‖F - φ m‖) ^ 2 = χ m * ‖F - φ m‖ ^ 2 :=
      fun m => by rw [mul_pow, e2]
    simp only [e1, e2, e3] at h
    have hnn : 0 ≤ ∑ m ∈ s, χ m * ‖F - φ m‖ ^ 2 :=
      Finset.sum_nonneg fun m _ => mul_nonneg (hχ0 m) (sq_nonneg _)
    calc (∑ m ∈ s, χ m * ‖F - φ m‖) ^ 2 ≤ (∑ m ∈ s, χ m) * ∑ m ∈ s, χ m * ‖F - φ m‖ ^ 2 := h
      _ ≤ 1 * ∑ m ∈ s, χ m * ‖F - φ m‖ ^ 2 := mul_le_mul_of_nonneg_right hsum hnn
      _ = _ := one_mul _
  have ha : 0 ≤ (1 - ∑ m ∈ s, χ m) * ‖F‖ := mul_nonneg hs0 (norm_nonneg _)
  have hb : 0 ≤ ∑ m ∈ s, χ m * ‖F - φ m‖ :=
    Finset.sum_nonneg fun m _ => mul_nonneg (hχ0 m) (norm_nonneg _)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg ((1 - ∑ m ∈ s, χ m) * ‖F‖ - ∑ m ∈ s, χ m * ‖F - φ m‖)]

/-! ### The first factor of the MR approximant -/

/-- `|H⁻¹∫_n^{n+H} v^{it} dv − n^{it}| ≤ |t|H/n`. -/
theorem norm_mrIntegralFactor_sub_le {n : ℝ} (hn : 0 < n) {H : ℝ} (hH : 0 < H) (t : ℝ) :
    ‖mrIntegralFactor n H t - Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I)‖ ≤
      |t| * H / n := by
  set e : ℝ → ℂ := fun v => Complex.exp (((t * Real.log v : ℝ) : ℂ) * Complex.I) with he
  have hcont : ContinuousOn e (Set.uIcc n (n + H)) := by
    refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
    refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
    refine Real.continuousOn_log.mono fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith)] at hv
    exact (show (0 : ℝ) < v by linarith [hv.1]).ne'
  have hint : IntervalIntegrable e volume n (n + H) := hcont.intervalIntegrable
  have hconst : ∫ _v in n..(n + H), e n = (H : ℂ) * e n := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul]
  have hdiff : mrIntegralFactor n H t - e n =
      (H : ℂ)⁻¹ * ∫ v in n..(n + H), (e v - e n) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hconst, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hH.ne'), one_mul]
    rfl
  rw [show Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) = e n from rfl, hdiff, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
  have hbd : ‖∫ v in n..(n + H), (e v - e n)‖ ≤ (|t| * H / n) * |n + H - n| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [Set.uIoc_of_le (by linarith)] at hv
    have hv0 : 0 < v := by linarith [hv.1]
    refine (norm_exp_sub_exp_le _ _).trans ?_
    rw [← mul_sub, abs_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    have h1 : Real.log v - Real.log n = Real.log (v / n) := (Real.log_div hv0.ne' hn.ne').symm
    have h2 : 0 ≤ Real.log (v / n) := Real.log_nonneg (by rw [le_div_iff₀ hn]; linarith [hv.1])
    have h3 : Real.log (v / n) ≤ v / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [h1, abs_of_nonneg h2]
    calc Real.log (v / n) ≤ v / n - 1 := h3
      _ = (v - n) / n := by field_simp
      _ ≤ H / n := by
          apply div_le_div_of_nonneg_right _ hn.le
          linarith [hv.2]
  rw [add_sub_cancel_left, abs_of_pos hH] at hbd
  calc H⁻¹ * ‖∫ v in n..(n + H), (e v - e n)‖ ≤ H⁻¹ * (|t| * H / n * H) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = |t| * H / n := by field_simp

/-! ### Samples -/

/-- The count twist `b_θ(n) = e(θ·#{p ∈ P : p ∣ n})` as an arithmetic function. -/
def cntTwist (P : Finset ℕ) (θ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (↑(2 * π * θ * ∑ p ∈ P, (if p ∣ n then (1 : ℝ) else 0)) * Complex.I)

theorem twistArr_eq (P : Finset ℕ) (θ : ℝ) (u : ℕ → ℂ) (t : ℝ) (m : ℕ) :
    twistArr P θ u t m = cntTwist P θ m * aArr u t m := rfl

theorem isCharLike_mul_cntTwist {g : ℕ → ℂ} (hg : IsCharLike g) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (θ : ℝ) : IsCharLike (fun n => g n * cntTwist P θ n) := by
  obtain ⟨hgb, hgm, q, hq, χ, S, hS⟩ := hg
  have hcm : CoprimeMultiplicative (cntTwist P θ) := by
    have h := coprimeMultiplicative_twistArr P hP θ (u := fun _ => (1 : ℂ))
      (fun m n _ _ _ => by simp) 0
    intro m n hm hn hmn
    have e : ∀ k, twistArr P θ (fun _ => (1 : ℂ)) 0 k = cntTwist P θ k := fun k => by
      simp [twistArr_eq, aArr]
    have := h m n hm hn hmn
    rwa [e, e, e] at this
  refine ⟨fun n => ?_, fun m n hm hn hmn => ?_, q, hq, χ, S ∪ P, fun p hp hpS => ?_⟩
  · rw [norm_mul, cntTwist, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hgb n
  · show g (m * n) * cntTwist P θ (m * n) = g m * cntTwist P θ m * (g n * cntTwist P θ n)
    rw [hgm m n hm hn hmn, hcm m n hm hn hmn]; ring
  · have hpS' : p ∉ S := fun h => hpS (Finset.mem_union_left _ h)
    have hpP : p ∉ P := fun h => hpS (Finset.mem_union_right _ h)
    have hc : cntTwist P θ p = 1 := by
      have : ∑ q ∈ P, (if q ∣ p then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [if_neg]
        intro hqp
        have := (Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp hqp
        exact hpP (this ▸ hq)
      rw [cntTwist, this]; simp
    show g p * cntTwist P θ p = _
    rw [hc, mul_one, hS p hp hpS']

theorem periodic_add_mul {g : ℕ → ℂ} {Q : ℕ} (hper : ∀ n, 1 ≤ n → g (n + Q) = g n) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) : g (n + k * Q) = g n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, hper _ (by omega), ih]

theorem periodic_eval {g : ℕ → ℂ} {Q : ℕ} (hQ : 1 ≤ Q) (hper : ∀ n, 1 ≤ n → g (n + Q) = g n)
    {m : ℕ} (hm : 1 ≤ m) : g (m % Q + Q) = g m := by
  rcases Nat.eq_zero_or_pos (m / Q) with h | h
  · have : m % Q = m := by
      rw [Nat.mod_eq_of_lt]; exact (Nat.div_eq_zero_iff_lt (by omega)).mp h
    rw [this, hper m hm]
  · obtain ⟨k, hk⟩ : ∃ k, m / Q = k + 1 := ⟨m / Q - 1, by omega⟩
    have e : m = (m % Q + Q) + k * Q := by
      have := Nat.mod_add_div m Q
      rw [hk] at this
      nlinarith
    conv_rhs => rw [e]
    rw [periodic_add_mul hper (by omega) k]

theorem sum_range_eq_sum_Ioc (f : ℕ → ℂ) (n H : ℕ) :
    ∑ i ∈ Finset.range H, f (n + (i + 1)) = ∑ m ∈ Finset.Ioc n (n + H), f m := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, ih, show n + (H + 1) = n + H + 1 by omega,
      Finset.sum_Ioc_succ_top (by omega)]

/-- At the sample `n ≥ 1`, `L_{H,0}(g b_θ A)` is the short mean of `a_j g b_θ`. -/
theorem shortAvg_sample {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (θ : ℝ) (H : ℕ)
    (N : ℕ → ℕ) {u : ℕ → ℕ → ℂ} (hu : ∀ j n, ‖u j n‖ ≤ 1) (t : ℕ → ℝ) (j : ℕ) {Q : ℕ}
    (hQ : 1 ≤ Q) {g : ℕ → ℂ} (hgb : ∀ n, ‖g n‖ ≤ 1) (hper : ∀ n, 1 ≤ n → g (n + Q) = g n)
    {n : ℕ} (hn : 1 ≤ n) :
    shortAvg H 0 (fun ω => resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω * countTwist P θ ω *
      aCoord ω) (modelPoint N u t j n) =
      shortMean (fun m => aArr (u j) (t j) m * (g m * cntTwist P θ m)) H n := by
  have hres : ∀ i : ℕ, resFun Q (fun s : Fin Q => g ((s : ℕ) + Q))
      (modelShift^[i + 1] (modelPoint N u t j n)) = g (n + (i + 1)) := by
    intro i
    have h1 : (modelShift^[i + 1] (modelPoint N u t j n)).2.1 (Q - 1) =
        rootQ Q ^ (n + (i + 1)) := by
      rw [modelShift_iterate_res, modelPoint_res hQ, Nat.sub_add_cancel hQ, ← pow_add]
    rw [resFun_rootQ_pow hQ (fun r => hgb _) h1]
    exact periodic_eval hQ hper (by omega)
  have e1 : shortAvg H 0 (fun ω => resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω *
      countTwist P θ ω * aCoord ω) (modelPoint N u t j n) =
      ∑ i ∈ Finset.range H, (H : ℂ)⁻¹ * g (n + (i + 1)) *
        (countTwist P θ (modelShift^[i + 1] (modelPoint N u t j n)) *
          aCoord (modelShift^[i + 1] (modelPoint N u t j n))) := by
    unfold shortAvg
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [hres]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    ring
  have hterm : ∀ i, countTwist P θ (modelShift^[i + 1] (modelPoint N u t j n)) *
      aCoord (modelShift^[i + 1] (modelPoint N u t j n)) =
        twistArr P θ (u j) (t j) (n + (i + 1)) := by
    intro i
    have hsum : ∑ p ∈ P, divF p (modelShift^[i + 1] (modelPoint N u t j n)) =
        ∑ p ∈ P, (if p ∣ n + (i + 1) then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun p hp =>
        divF_modelShift_iterate (hP p hp).one_lt.le N u t j n (i + 1)
    have ha : aCoord (modelShift^[i + 1] (modelPoint N u t j n)) =
        aArr (u j) (t j) (n + (i + 1)) := by
      rw [modelShift_iterate_modelPoint]
      show clampC 1 ((modelPoint N u t j (n + (i + 1))).2.2.1 (0, 0)) = _
      rw [modelPoint_a00 N u t j (by omega : 1 ≤ n + (i + 1)),
        clampC_of_norm_le (norm_aArr_le (hu j) _ _)]
    rw [countTwist, hsum, ha, twistArr]
  rw [e1, shortMean, ← sum_range_eq_sum_Ioc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hterm, twistArr_eq]
  ring

theorem norm_shortAvg_sample_le {P : Finset ℕ} (θ : ℝ) {H : ℕ} (hH : 1 ≤ H) {Q : ℕ}
    (g : ℕ → ℂ) (ω : ModelPt) :
    ‖shortAvg H 0 (fun ω => resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω * countTwist P θ ω *
      aCoord ω) ω‖ ≤ 4 :=
  norm_shortAvg_le hH 0 fun i => by
    rw [norm_mul, norm_mul, norm_countTwist, mul_one]
    nlinarith [norm_resFun_le Q (fun s : Fin Q => g ((s : ℕ) + Q)) (modelShift^[i + 1] ω),
      norm_aCoord_le (modelShift^[i + 1] ω), norm_nonneg (aCoord (modelShift^[i + 1] ω)),
      norm_nonneg (resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) (modelShift^[i + 1] ω))]

end

end GelfondSarnak.Morphic
