import GelfondSarnak.Morphic.ZeroFreqParts
import GelfondSarnak.Morphic.ZeroFreqHeight

/-!
# Frequency zero of Lemma d:short-projected: assembly in the model

Paper, proof of Lemma d:short-projected, second assertion: "Matomäki–Radziwiłł's
short-interval theorem gives, for `X ≤ x ≤ 2X`,
`H^{-1}∑_{x<n≤x+H} f(n) = (H^{-1}∫_x^{x+H}u^{it}du)·(X^{-1}∑_{X<n≤2X} f(n)n^{-it}) + E(x)`
with `X^{-1}∑|E(x)|² ≪ 1/log H`. If `|t| ≥ 1`, Halász plus (d:unique-twist)
makes the second factor `o(1)`. On a subsequence with `|t| < 1`, the first factor is
`n^{it} + O(H/X)`. Pass to limits of `t` and of the second factor times `N_j^{it}`; the approximant
is then a fixed continuous function of `x` on this closed band. Cover `(0,c]` by disjoint dyadic
bands and sum their normalized errors."

The Lean proof follows this: the bands are glued with the continuous partition of unity of
`ZeroFreqParts`, the frequencies are clamped to `[−2, 2]` (a limit `|τ| < 3/2` gives the
convergence case, `|τ| ≥ 3/2` the Halász case), and the empirical means of a bounded continuous
majorant converge to its integral (`integral_le_of_empirical`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs Real Finset
open scoped BigOperators

/-! ### Clamping -/

theorem clamp2_eq {T : ℝ} (h : |T| ≤ 2) : max (-2) (min 2 T) = T := by
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

theorem abs_clamp2_le (T : ℝ) : |max (-2) (min 2 T)| ≤ |T| := by
  rcases le_or_gt |T| 2 with h | h
  · rw [clamp2_eq h]
  · have : |max (-2) (min 2 T)| ≤ 2 :=
      abs_le.mpr ⟨by linarith [le_max_left (-2 : ℝ) (min 2 T)],
        max_le (by norm_num) (min_le_left _ _)⟩
    linarith

theorem abs_le_two_of_clamp2 {T : ℝ} (h : |max (-2) (min 2 T)| < 3 / 2) : |T| ≤ 2 := by
  by_contra h'
  push Not at h'
  rcases lt_abs.mp h' with h1 | h1
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)] at h
    norm_num at h
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at h
    norm_num at h

/-! ### Pointwise approximation and band sums -/

theorem abs_log_le_of_mem {a x : ℝ} (ha : 0 < a) (h1 : a ≤ x) (h2 : x ≤ 2 * a) :
    |Real.log x| ≤ |Real.log a| + 1 := by
  have hx : 0 < x := by linarith
  have l1 : Real.log a ≤ Real.log x := Real.log_le_log ha h1
  have l2 : Real.log x ≤ Real.log 2 + Real.log a := by
    rw [← Real.log_mul two_ne_zero ha.ne']; exact Real.log_le_log hx h2
  have l3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a)]
  · linarith [le_abs_self (Real.log a)]

/-- In the convergence case: `|(H⁻¹∫_n^{n+H}v^{iT})·M − (n/N)^{iτ}L| ≤ 2|T|H/n + |N^{iT}M − L|
+ 2|T − τ|(|log a| + 1)` for `n/N ∈ [a, 2a]`. -/
theorem approx_conv {n : ℕ} (hn : 1 ≤ n) {Nr : ℝ} (hN : 0 < Nr) {a : ℝ} (ha : 0 < a)
    (hx1 : a ≤ (n : ℝ) / Nr) (hx2 : (n : ℝ) / Nr ≤ 2 * a) {H : ℝ} (hH : 0 < H) (T τ : ℝ)
    {Mn L : ℂ} (hM : ‖Mn‖ ≤ 2) (hL : ‖L‖ ≤ 2) :
    ‖mrIntegralFactor n H T * Mn -
        Complex.exp (((τ * Real.log (max ((n : ℝ) / Nr) a) : ℝ) : ℂ) * Complex.I) * L‖ ≤
      2 * (|T| * H / n) + ‖Complex.exp (((T * Real.log Nr : ℝ) : ℂ) * Complex.I) * Mn - L‖ +
        2 * (|T - τ| * (|Real.log a| + 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [max_eq_left hx1]
  have hlog : Real.log n = Real.log ((n : ℝ) / Nr) + Real.log Nr := by
    rw [Real.log_div hn0.ne' hN.ne']; ring
  have hprod : Complex.exp (((T * Real.log n : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((T * Real.log ((n : ℝ) / Nr) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((T * Real.log Nr : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, hlog]; congr 1; push_cast; ring
  have e : mrIntegralFactor n H T * Mn -
      Complex.exp (((τ * Real.log ((n : ℝ) / Nr) : ℝ) : ℂ) * Complex.I) * L =
      (mrIntegralFactor n H T - Complex.exp (((T * Real.log n : ℝ) : ℂ) * Complex.I)) * Mn +
        Complex.exp (((T * Real.log ((n : ℝ) / Nr) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((T * Real.log Nr : ℝ) : ℂ) * Complex.I) * Mn - L) +
        (Complex.exp (((T * Real.log ((n : ℝ) / Nr) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((τ * Real.log ((n : ℝ) / Nr) : ℝ) : ℂ) * Complex.I)) * L := by
    rw [hprod]; ring
  rw [e]
  have h1 : ‖(mrIntegralFactor n H T - Complex.exp (((T * Real.log n : ℝ) : ℂ) * Complex.I)) *
      Mn‖ ≤ 2 * (|T| * H / n) := by
    rw [norm_mul, mul_comm 2]
    exact mul_le_mul (norm_mrIntegralFactor_sub_le hn0 hH T) hM (norm_nonneg _) (by positivity)
  have h2 : ‖Complex.exp (((T * Real.log ((n : ℝ) / Nr) : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (((T * Real.log Nr : ℝ) : ℂ) * Complex.I) * Mn - L)‖ =
      ‖Complex.exp (((T * Real.log Nr : ℝ) : ℂ) * Complex.I) * Mn - L‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h3 : ‖(Complex.exp (((T * Real.log ((n : ℝ) / Nr) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((τ * Real.log ((n : ℝ) / Nr) : ℝ) : ℂ) * Complex.I)) * L‖ ≤
      2 * (|T - τ| * (|Real.log a| + 1)) := by
    rw [norm_mul, mul_comm 2]
    refine mul_le_mul ?_ hL (norm_nonneg _) (by positivity)
    refine (norm_exp_sub_exp_le _ _).trans ?_
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_log_le_of_mem ha hx1 hx2) (abs_nonneg _)
  refine norm_add₃_le.trans ?_
  rw [h2]
  linarith

theorem band_sum_combine (s : Finset ℕ) (S A φ : ℕ → ℂ) {E X δ : ℝ}
    (hS : ∑ n ∈ s, ‖S n - A n‖ ^ 2 ≤ E * X) (hδ : ∀ n ∈ s, ‖A n - φ n‖ ≤ δ)
    (hcard : (s.card : ℝ) ≤ 2 * X) :
    ∑ n ∈ s, ‖S n - φ n‖ ^ 2 ≤ 2 * (E * X) + 4 * δ ^ 2 * X := by
  have hpt : ∀ n ∈ s, ‖S n - φ n‖ ^ 2 ≤ 2 * ‖S n - A n‖ ^ 2 + 2 * δ ^ 2 := by
    intro n hn
    have h1 : ‖S n - φ n‖ ≤ ‖S n - A n‖ + ‖A n - φ n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h0 := norm_nonneg (A n - φ n)
    have h0' := norm_nonneg (S n - φ n)
    have h3 : ‖A n - φ n‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ h0 (hδ n hn) 2
    nlinarith [sq_nonneg (‖S n - A n‖ - ‖A n - φ n‖), pow_le_pow_left₀ h0' h1 2]
  have hδ0 : 0 ≤ δ ^ 2 := sq_nonneg δ
  calc ∑ n ∈ s, ‖S n - φ n‖ ^ 2 ≤ ∑ n ∈ s, (2 * ‖S n - A n‖ ^ 2 + 2 * δ ^ 2) :=
        Finset.sum_le_sum hpt
    _ = 2 * ∑ n ∈ s, ‖S n - A n‖ ^ 2 + 2 * δ ^ 2 * s.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * (E * X) + 2 * δ ^ 2 * (2 * X) := by
        have := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ 2 * δ ^ 2)
        linarith
    _ = _ := by ring

theorem sum_grid_le {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∑ m ∈ Finset.range K, grid c (m + 1) ≤ 3 * c := by
  have h : ∀ K : ℕ, ∑ m ∈ Finset.range K, grid c (m + 1) = 3 * c - 3 * c * (3 / 4) ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih, grid]; ring
  rw [h]
  have : 0 ≤ 3 * c * (3 / 4 : ℝ) ^ K := by positivity
  linarith

/-! ### The majorant -/

/-- `φ = ∑_{m ≤ K} χ_m φ_m`. -/
def partFun (c : ℝ) (K : ℕ) (φm : ℕ → ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (K + 1), (chiPart c m x : ℂ) * φm m x

/-- `Ψ(x, F) = 2(1 − ρ_{K+1}(x))²|F|² + 2∑_{m ≤ K} χ_m(x)|F − φ_m(x)|²`. -/
def empPsi (c : ℝ) (K : ℕ) (φm : ℕ → ℝ → ℂ) (x : ℝ) (F : ℂ) : ℝ :=
  2 * (1 - rampSeq c (K + 1) x) ^ 2 * ‖F‖ ^ 2 +
    2 * ∑ m ∈ Finset.range (K + 1), chiPart c m x * ‖F - φm m x‖ ^ 2

theorem norm_sub_partFun_sq_le {c : ℝ} (hc : 0 < c) (K : ℕ) (φm : ℕ → ℝ → ℂ) (x : ℝ) (F : ℂ) :
    ‖F - partFun c K φm x‖ ^ 2 ≤ empPsi c K φm x F := by
  have h := norm_sub_partition_sq_le (Finset.range (K + 1)) (fun m => chiPart c m x)
    (fun m => chiPart_nonneg hc m x) (by rw [sum_chiPart]; exact rampSeq_le_one c (K + 1) x) F
    (fun m => φm m x)
  beta_reduce at h
  rw [sum_chiPart] at h
  exact h

theorem empPsi_bounds {c : ℝ} (hc : 0 < c) (K : ℕ) (φm : ℕ → ℝ → ℂ)
    (hφb : ∀ m x, ‖φm m x‖ ≤ 2) {F : ℂ} (hF : ‖F‖ ≤ 4) (x : ℝ) :
    0 ≤ empPsi c K φm x F ∧ empPsi c K φm x F ≤ 32 + 72 * (K + 1) := by
  have hρ0 := rampSeq_nonneg c (K + 1) x
  have hρ1 := rampSeq_le_one c (K + 1) x
  have hF0 := norm_nonneg F
  have h1 : (1 - rampSeq c (K + 1) x) ^ 2 ≤ 1 := by nlinarith
  have h2 : ‖F‖ ^ 2 ≤ 16 := by nlinarith
  have h6 : (1 - rampSeq c (K + 1) x) ^ 2 * ‖F‖ ^ 2 ≤ 16 := by
    nlinarith [mul_le_mul h1 h2 (sq_nonneg ‖F‖) zero_le_one]
  have h3 : ∀ m ∈ Finset.range (K + 1), chiPart c m x * ‖F - φm m x‖ ^ 2 ≤ 36 := by
    intro m _
    have hχ0 := chiPart_nonneg hc m x
    have hχ1 := chiPart_le_one hc m x
    have hd : ‖F - φm m x‖ ≤ 6 := (norm_sub_le _ _).trans (by linarith [hφb m x])
    have hd0 := norm_nonneg (F - φm m x)
    have : ‖F - φm m x‖ ^ 2 ≤ 36 := by nlinarith
    nlinarith [sq_nonneg ‖F - φm m x‖]
  have h4 : ∑ m ∈ Finset.range (K + 1), chiPart c m x * ‖F - φm m x‖ ^ 2 ≤ 36 * (K + 1) := by
    refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h5 : 0 ≤ ∑ m ∈ Finset.range (K + 1), chiPart c m x * ‖F - φm m x‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => mul_nonneg (chiPart_nonneg hc m x) (sq_nonneg _)
  have h7 : 0 ≤ (1 - rampSeq c (K + 1) x) ^ 2 * ‖F‖ ^ 2 := by positivity
  unfold empPsi
  constructor
  · linarith
  · linarith

/-- The empirical means of `Ψ` over `n ≤ M ≈ cN`, given the band bounds. -/
theorem empirical_partition_le {c' Nr : ℝ} (hc' : 0 < c') (hN : 0 < Nr) {M : ℕ}
    (hM : c' * Nr ≤ 2 * M) (hMle : (M : ℝ) ≤ c' * Nr) (K : ℕ) (S : ℕ → ℂ)
    (hS : ∀ n, ‖S n‖ ≤ 1) (φ : ℕ → ℝ → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (hband : ∀ m < K + 1,
      ∑ n ∈ Finset.Icc ⌈grid c' (m + 1) * Nr⌉₊ ⌊2 * (grid c' (m + 1) * Nr)⌋₊,
        ‖S n - φ m (n / Nr)‖ ^ 2 ≤ E * (grid c' (m + 1) * Nr)) :
    (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, empPsi c' K φ (n / Nr) (S n) ≤
      4 * (3 / 4) ^ K + 12 * E := by
  -- the part below the last band
  have hp1 : ∑ n ∈ Finset.Icc 1 M, (1 - rampSeq c' (K + 1) (n / Nr)) ^ 2 * ‖S n‖ ^ 2 ≤
      grid c' K * Nr := by
    have hterm : ∀ n ∈ Finset.Icc 1 M, (1 - rampSeq c' (K + 1) (n / Nr)) ^ 2 * ‖S n‖ ^ 2 ≤
        if (n : ℝ) < grid c' K * Nr then 1 else 0 := by
      intro n _
      split_ifs with h
      · have h0 := rampSeq_nonneg c' (K + 1) (n / Nr)
        have h1 := rampSeq_le_one c' (K + 1) (n / Nr)
        have h2 := hS n
        have h3 := norm_nonneg (S n)
        have h4 : (1 - rampSeq c' (K + 1) (n / Nr)) ^ 2 ≤ 1 := by nlinarith
        have h5 : ‖S n‖ ^ 2 ≤ 1 := by nlinarith
        calc _ ≤ 1 * 1 := mul_le_mul h4 h5 (sq_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · push Not at h
        have : grid c' K ≤ n / Nr := by rw [le_div_iff₀ hN]; exact h
        rw [one_sub_rampSeq hc' K this]; simp
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_boole]
    have hsub : (Finset.Icc 1 M).filter (fun n : ℕ => (n : ℝ) < grid c' K * Nr) ⊆
        Finset.Icc 1 ⌊grid c' K * Nr⌋₊ := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      exact ⟨hn.1.1, Nat.le_floor hn.2.le⟩
    have hg0 : 0 ≤ grid c' K * Nr := by have := grid_pos hc' K; positivity
    calc (((Finset.Icc 1 M).filter (fun n : ℕ => (n : ℝ) < grid c' K * Nr)).card : ℝ)
        ≤ (Finset.Icc 1 ⌊grid c' K * Nr⌋₊).card := by exact_mod_cast Finset.card_le_card hsub
      _ = ⌊grid c' K * Nr⌋₊ := by rw [Nat.card_Icc]; simp
      _ ≤ grid c' K * Nr := Nat.floor_le hg0
  -- the bands
  have hp2 : ∀ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.Icc 1 M,
      chiPart c' m (n / Nr) * ‖S n - φ m (n / Nr)‖ ^ 2 ≤ E * (grid c' (m + 1) * Nr) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hterm : ∀ n ∈ Finset.Icc 1 M, chiPart c' m (n / Nr) * ‖S n - φ m (n / Nr)‖ ^ 2 ≤
        if n ∈ Finset.Icc ⌈grid c' (m + 1) * Nr⌉₊ ⌊2 * (grid c' (m + 1) * Nr)⌋₊ then
          ‖S n - φ m (n / Nr)‖ ^ 2 else 0 := by
      intro n hn
      by_cases hχ : chiPart c' m (n / Nr) = 0
      · rw [hχ, zero_mul]
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
      · have hxc : (n : ℝ) / Nr ≤ c' := by
          rw [div_le_iff₀ hN]
          have : (n : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hn).2
          linarith
        obtain ⟨h1, h2⟩ := chiPart_support hc' hχ hxc
        have hnB : n ∈ Finset.Icc ⌈grid c' (m + 1) * Nr⌉₊ ⌊2 * (grid c' (m + 1) * Nr)⌋₊ := by
          rw [Finset.mem_Icc]
          constructor
          · exact Nat.ceil_le.mpr (by rw [le_div_iff₀ hN] at h1; exact h1)
          · exact Nat.le_floor (by rw [div_le_iff₀ hN] at h2; linarith)
        rw [if_pos hnB]
        have := chiPart_le_one hc' m (n / Nr)
        have h0 := sq_nonneg ‖S n - φ m (n / Nr)‖
        nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite_mem]
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun n _ _ => sq_nonneg _).trans ?_
    exact hband m hm
  have hP2 : ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.Icc 1 M,
      chiPart c' m (n / Nr) * ‖S n - φ m (n / Nr)‖ ^ 2 ≤ E * Nr * (3 * c') := by
    calc _ ≤ ∑ m ∈ Finset.range (K + 1), E * (grid c' (m + 1) * Nr) := Finset.sum_le_sum hp2
      _ = E * Nr * ∑ m ∈ Finset.range (K + 1), grid c' (m + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ E * Nr * (3 * c') :=
          mul_le_mul_of_nonneg_left (sum_grid_le hc' _) (mul_nonneg hE hN.le)
  have e1 : ∑ n ∈ Finset.Icc 1 M, empPsi c' K φ (n / Nr) (S n) =
      2 * ∑ n ∈ Finset.Icc 1 M, (1 - rampSeq c' (K + 1) (n / Nr)) ^ 2 * ‖S n‖ ^ 2 +
        2 * ∑ m ∈ Finset.range (K + 1), ∑ n ∈ Finset.Icc 1 M,
          chiPart c' m (n / Nr) * ‖S n - φ m (n / Nr)‖ ^ 2 := by
    unfold empPsi
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    · simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
  have hgK : grid c' K * Nr = c' * Nr * (3 / 4) ^ K := by unfold grid; ring
  have htot : ∑ n ∈ Finset.Icc 1 M, empPsi c' K φ (n / Nr) (S n) ≤
      c' * Nr * (2 * (3 / 4) ^ K + 6 * E) := by
    rw [e1]; nlinarith
  have hMpos : (0 : ℝ) < M := by have := mul_pos hc' hN; linarith
  have hpow : (0 : ℝ) ≤ (3 / 4) ^ K := by positivity
  calc (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 M, empPsi c' K φ (n / Nr) (S n)
      ≤ (M : ℝ)⁻¹ * (c' * Nr * (2 * (3 / 4) ^ K + 6 * E)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hMpos.le)
    _ = (c' * Nr / M) * (2 * (3 / 4) ^ K + 6 * E) := by ring
    _ ≤ 2 * (2 * (3 / 4) ^ K + 6 * E) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hMpos).mpr (by linarith)) (by linarith)
    _ = 4 * (3 / 4) ^ K + 12 * E := by ring

/-! ### From empirical means to the integral -/

/-- The function `L_{H,0}(g b_θ A)` with the coordinate `A` as a parameter. -/
def zfAvg (H Q : ℕ) (P : Finset ℕ) (θ : ℝ) (g : ℕ → ℂ) (A : ModelPt → ℂ) : ModelPt → ℂ :=
  shortAvg H 0 (fun ω => resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω * countTwist P θ ω * A ω)

theorem norm_zfAvg_modelA_le {P : Finset ℕ} (θ : ℝ) {H : ℕ} (hH : 1 ≤ H) (Q : ℕ) (g : ℕ → ℂ)
    (ω : ModelPt) : ‖zfAvg H Q P θ g modelA ω‖ ≤ 2 :=
  norm_shortAvg_le hH 0 fun i => by
    rw [norm_mul, norm_mul, norm_countTwist, mul_one]
    calc ‖resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) (modelShift^[i + 1] ω)‖ *
          ‖modelA (modelShift^[i + 1] ω)‖ ≤ 2 * 1 :=
          mul_le_mul (norm_resFun_le _ _ _) (norm_ballPart_le _) (norm_nonneg _) (by norm_num)
      _ = 2 := mul_one 2

/-- If the empirical means of the majorant `Ψ` are eventually at most `β` along a subsequence,
then `∫|L_{H,0}(g b_θ A) − φ(x)|² dξ ≤ β`. -/
theorem integral_le_of_empirical {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    (hu : ∀ j n, ‖u j n‖ ≤ 1) {c' : ℝ} (hc' : 0 < c') {ξ : Measure ModelPt}
    (hξ : IsPointLimit (fun j => ⌊c' * N j⌋₊) (modelPoint N u t) ξ)
    (hMt : Tendsto (fun j => ⌊c' * N j⌋₊) atTop atTop)
    (hS : MeasurePreserving modelShift ξ ξ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (θ : ℝ)
    {Q : ℕ} (hQ : 1 ≤ Q) {g : ℕ → ℂ} (hgb : ∀ n, ‖g n‖ ≤ 1)
    (hper : ∀ n, 1 ≤ n → g (n + Q) = g n) {H : ℕ} (hH : 1 ≤ H) (K : ℕ)
    (φm : ℕ → ℝ → ℂ) (hφc : ∀ m, Continuous (φm m)) (hφb : ∀ m x, ‖φm m x‖ ≤ 2)
    {β : ℝ} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hev : ∀ᶠ j in atTop, ((⌊c' * N (σ j)⌋₊ : ℕ) : ℝ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊c' * N (σ j)⌋₊, empPsi c' K φm ((n : ℝ) / N (σ j))
        (shortMean (fun m => aArr (u (σ j)) (t (σ j)) m * (g m * cntTwist P θ m)) H n) ≤ β) :
    ∫ ω, ‖zfAvg H Q P θ g modelA ω - partFun c' K φm ω.1‖ ^ 2 ∂ξ ≤ β := by
  have := hξ.1
  have hFac : Continuous (zfAvg H Q P θ g aCoord) :=
    continuous_shortAvg H 0
      (((continuous_resFun _ _).mul (continuous_countTwist_right P θ)).mul continuous_aCoord)
  have hFab : ∀ ω, ‖zfAvg H Q P θ g aCoord ω‖ ≤ 4 := fun ω => norm_shortAvg_sample_le θ hH g ω
  have hΨc : Continuous fun ω : ModelPt => empPsi c' K φm ω.1 (zfAvg H Q P θ g aCoord ω) := by
    unfold empPsi
    refine Continuous.add ?_ ?_
    · exact (continuous_const.mul ((continuous_const.sub
        ((continuous_rampSeq c' (K + 1)).comp continuous_fst)).pow 2)).mul (hFac.norm.pow 2)
    · exact continuous_const.mul (continuous_finsetSum _ fun m _ =>
        ((continuous_chiPart c' m).comp continuous_fst).mul
          ((hFac.sub ((hφc m).comp continuous_fst)).norm.pow 2))
  have hΨb : ∀ ω : ModelPt, 0 ≤ empPsi c' K φm ω.1 (zfAvg H Q P θ g aCoord ω) ∧
      empPsi c' K φm ω.1 (zfAvg H Q P θ g aCoord ω) ≤ 32 + 72 * (K + 1) := fun ω =>
    empPsi_bounds hc' K φm hφb (hFab ω) ω.1
  -- the limit of the empirical means
  have hΨC : Continuous fun ω : ModelPt =>
      ((empPsi c' K φm ω.1 (zfAvg H Q P θ g aCoord ω) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hΨc
  have hΨB : ∀ ω : ModelPt,
      ‖((empPsi c' K φm ω.1 (zfAvg H Q P θ g aCoord ω) : ℝ) : ℂ)‖ ≤ 32 + 72 * (K + 1) := by
    intro ω
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hΨb ω).1]
    exact (hΨb ω).2
  set G : BoundedContinuousFunction ModelPt ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hΨC _ hΨB with hG
  have hlim := hξ.2 G
  have hGint : ∫ x, G x ∂ξ =
      ((∫ ω, empPsi c' K φm ω.1 (zfAvg H Q P θ g aCoord ω) ∂ξ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    rfl
  set r : ℕ → ℝ := fun j => ((⌊c' * N j⌋₊ : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊c' * N j⌋₊,
    empPsi c' K φm (modelPoint N u t j n).1 (zfAvg H Q P θ g aCoord (modelPoint N u t j n))
    with hr
  have hseq : ∀ j, ((Finset.Icc 1 ⌊c' * N j⌋₊).card : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊c' * N j⌋₊, G (modelPoint N u t j n) = ((r j : ℝ) : ℂ) := by
    intro j
    rw [Nat.card_Icc, Nat.add_sub_cancel, hr]
    push_cast
    rfl
  simp_rw [hseq, hGint] at hlim
  have hlimr : Tendsto r atTop
      (𝓝 (∫ ω, empPsi c' K φm ω.1 (zfAvg H Q P θ g aCoord ω) ∂ξ)) := by
    have := (Complex.continuous_re.tendsto _).comp hlim
    simpa [Function.comp_def] using this
  have hΨint : ∫ ω, empPsi c' K φm ω.1 (zfAvg H Q P θ g aCoord ω) ∂ξ ≤ β := by
    refine le_of_tendsto (hlimr.comp hσ.tendsto_atTop) ?_
    filter_upwards [hev] with j hj
    have e : r (σ j) = ((⌊c' * N (σ j)⌋₊ : ℕ) : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊c' * N (σ j)⌋₊, empPsi c' K φm ((n : ℝ) / N (σ j))
          (shortMean (fun m => aArr (u (σ j)) (t (σ j)) m * (g m * cntTwist P θ m)) H n) := by
      rw [hr]
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hs := shortAvg_sample hP θ H N hu t (σ j) hQ hgb hper hn1
      show empPsi c' K φm (modelPoint N u t (σ j) n).1
        (shortAvg H 0 (fun ω => resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω *
          countTwist P θ ω * aCoord ω) (modelPoint N u t (σ j) n)) = _
      rw [hs]
      rfl
    show r (σ j) ≤ β
    rw [e]
    exact hj
  -- `A = A°` almost everywhere along the orbit
  have hMev : ∀ᶠ j in atTop, 1 ≤ ⌊c' * N j⌋₊ := hMt.eventually (eventually_ge_atTop 1)
  have hgood : ∀ᵐ ω ∂ξ, ω ∈ aGood :=
    hξ.ae_mem_of_eventually hMev isClosed_aGood (fun j n _ => modelPoint_mem_aGood _ hu j n)
  have hall : ∀ᵐ ω ∂ξ, ∀ k : ℕ, modelShift^[k] ω ∈ aGood :=
    ae_all_iff.mpr fun k => (hS.iterate k).quasiMeasurePreserving.tendsto_ae.eventually hgood
  have heq : (fun ω => ‖zfAvg H Q P θ g modelA ω - partFun c' K φm ω.1‖ ^ 2) =ᵐ[ξ]
      fun ω => ‖zfAvg H Q P θ g aCoord ω - partFun c' K φm ω.1‖ ^ 2 := by
    filter_upwards [hall] with ω hω
    have hω' : ∀ k, modelA (modelShift^[k] ω) = aCoord (modelShift^[k] ω) := fun k =>
      modelA_eq_aCoord (hω k)
    simp only [zfAvg, shortAvg, hω']
  rw [integral_congr_ae heq]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
    (Integrable.of_bound hΨc.aestronglyMeasurable (32 + 72 * (K + 1))
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΨb ω).1]; exact (hΨb ω).2))
    (Eventually.of_forall fun ω => norm_sub_partFun_sq_le hc' K φm ω.1 _)).trans hΨint

end

end GelfondSarnak.Morphic
