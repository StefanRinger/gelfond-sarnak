import GelfondSarnak.Morphic.RationalPairingSplit

/-!
# Proposition d:rational-pairing: summation with height weights

Abel summation with Lipschitz height weights `ψ(n/N)` turns uniform bounds for sums over
subintervals into bounds for weighted sums:

* `norm_sum_weighted_le`: `|∑_{a≤n≤b} w(n)c(n)| ≤ (|w(b)| + ∑_{a≤m<b}|w(m+1)−w(m)|)·E` when all
  partial sums `∑_{a≤n≤m} c(n)` have modulus at most `E`;
* `norm_sum_lipschitz_le`: for `w(n) = ψ(n/N)` with `ψ` `K`-Lipschitz and bounded by `C`, and
  `b ≤ N`, the factor is at most `C + K`;
* `progressionSum_uniform`: (master:D) gives `|∑_{n≤M, n≡r (Q)} g(n)| ≤ εN` for all `M ≤ N`,
  once `N` is large;
* `norm_sum_periodic_conj_le`: hence `|∑_{a≤n≤m} b(n) ḡ(n)| ≤ εN` for periodic `b`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology Finset
open scoped BigOperators ComplexConjugate NNReal

/-! ### Abel summation -/

theorem sum_by_parts (w c : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, w n * c n =
      w b * ∑ n ∈ Finset.Icc a b, c n -
        ∑ m ∈ Finset.Ico a b, (w (m + 1) - w m) * ∑ n ∈ Finset.Icc a m, c n := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Ico_succ_top hab]
    ring

theorem norm_sum_weighted_le (w c : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) {E : ℝ}
    (hE : ∀ m, a ≤ m → m ≤ b → ‖∑ n ∈ Finset.Icc a m, c n‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc a b, w n * c n‖ ≤
      (‖w b‖ + ∑ m ∈ Finset.Ico a b, ‖w (m + 1) - w m‖) * E := by
  rw [sum_by_parts w c hab]
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE a le_rfl hab)
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ?_ ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hE b hab le_rfl) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [Finset.mem_Ico] at hm
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hE m hm.1 hm.2.le) (norm_nonneg _)

theorem norm_sum_lipschitz_le {ψ : ℝ → ℂ} {K : ℝ≥0} (hψ : LipschitzWith K ψ) {C : ℝ}
    (hC : ∀ x, ‖ψ x‖ ≤ C) (c : ℕ → ℂ) {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) (hN : 0 < N)
    {E : ℝ} (hE : ∀ m, a ≤ m → m ≤ b → ‖∑ n ∈ Finset.Icc a m, c n‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc a b, ψ ((n : ℝ) / N) * c n‖ ≤ (C + K) * E := by
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE a le_rfl hab)
  refine (norm_sum_weighted_le (fun n => ψ ((n : ℝ) / N)) c hab hE).trans ?_
  refine mul_le_mul_of_nonneg_right (add_le_add (hC _) ?_) hE0
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  calc ∑ m ∈ Finset.Ico a b, ‖ψ (((m + 1 : ℕ) : ℝ) / N) - ψ ((m : ℝ) / N)‖
      ≤ ∑ m ∈ Finset.Ico a b, (K : ℝ) / N := Finset.sum_le_sum fun m _ => by
        have := hψ.dist_le_mul (((m + 1 : ℕ) : ℝ) / N) ((m : ℝ) / N)
        rw [dist_eq_norm, Real.dist_eq] at this
        refine this.trans (le_of_eq ?_)
        rw [show ((m + 1 : ℕ) : ℝ) / N - (m : ℝ) / N = 1 / N by push_cast; ring,
          abs_of_pos (by positivity)]
        ring
    _ = (b - a : ℕ) * ((K : ℝ) / N) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ K := by
        rw [mul_div_assoc', div_le_iff₀ hN0]
        have : ((b - a : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.sub_le b a).trans hbN
        have hK := K.coe_nonneg
        nlinarith

/-! ### Uniform progression sums -/

theorem progressionSum_uniform {g : ℕ → ℂ} (hap : ProgressionAperiodic g) {Q : ℕ} (hQ : 1 ≤ Q)
    (r : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ M, M ≤ N → ‖progressionSum g Q r M‖ ≤ ε * N := by
  obtain ⟨Cg, hCg⟩ := hap.1
  have hlim := hap.2 Q hQ r
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
  -- small `M`: the trivial bound
  have hsmall : ∀ M, M < M₀ + 1 → ‖progressionSum g Q r M‖ ≤ Cg * M₀ := by
    intro M hM
    unfold progressionSum
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ (Finset.Icc 1 M).filter (fun n : ℕ => (n : ℤ) ≡ r [ZMOD Q]), ‖g n‖
        ≤ ∑ n ∈ (Finset.Icc 1 M).filter (fun n : ℕ => (n : ℤ) ≡ r [ZMOD Q]), Cg :=
          Finset.sum_le_sum fun n _ => hCg n
      _ = ((Finset.Icc 1 M).filter (fun n : ℕ => (n : ℤ) ≡ r [ZMOD Q])).card * Cg := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M * Cg := by
          refine mul_le_mul_of_nonneg_right ?_ hCg0
          have := Finset.card_filter_le (Finset.Icc 1 M) (fun n : ℕ => (n : ℤ) ≡ r [ZMOD Q])
          rw [Nat.card_Icc, Nat.add_sub_cancel] at this
          exact_mod_cast this
      _ ≤ Cg * M₀ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : M ≤ M₀)) hCg0
  refine ⟨M₀ + 1 + ⌈Cg * M₀ / ε⌉₊, fun N hN M hMN => ?_⟩
  have hN1 : (Cg * M₀ / ε : ℝ) ≤ N := by
    have h1 := Nat.le_ceil (Cg * M₀ / ε)
    have h2 : ((M₀ + 1 + ⌈Cg * M₀ / ε⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith
  by_cases hM : M < M₀ + 1
  · refine (hsmall M hM).trans ?_
    rw [div_le_iff₀ hε] at hN1
    linarith
  · push Not at hM
    have h := hM₀ M (by omega)
    rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast] at h
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    rw [inv_mul_lt_iff₀ hMpos] at h
    have : (M : ℝ) ≤ N := by exact_mod_cast hMN
    nlinarith

/-- `∑_{a≤n≤m, n≡r (Q)} = ∑_{n≤m} − ∑_{n≤a−1}` over the progression. -/
theorem sum_Icc_filter_eq_sub (g : ℕ → ℂ) (Q : ℕ) (r : ℤ) {a m : ℕ} (ha : 1 ≤ a)
    (ham : a ≤ m + 1) :
    ∑ n ∈ (Finset.Icc a m).filter (fun n : ℕ => (n : ℤ) ≡ r [ZMOD Q]), g n =
      progressionSum g Q r m - progressionSum g Q r (a - 1) := by
  unfold progressionSum
  have hsplit : Finset.Icc 1 m = Finset.Icc 1 (a - 1) ∪ Finset.Icc a m := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a m) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
  ring

theorem natMod_eq_iff_modEq {n r Q : ℕ} (hr : r < Q) :
    n % Q = r ↔ (n : ℤ) ≡ (r : ℤ) [ZMOD Q] := by
  rw [Int.ModEq, ← Int.natCast_mod, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)]
  exact ⟨fun h => by rw [h], fun h => by exact_mod_cast h⟩

theorem periodic_mod_eq {Q : ℕ} (hQ : 1 ≤ Q) {b : ℕ → ℂ} (hb : ∀ n, b (n + Q) = b n) (n : ℕ) :
    b n = b (n % Q) := by
  have : ∀ k r : ℕ, b (r + Q * k) = b r := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, hb, ih]
  conv_lhs => rw [← Nat.mod_add_div n Q]
  exact this _ _

/-- For periodic `b` and (master:D) `g`, the sums `∑_{a≤n≤m} b(n) ḡ(n)` over subintervals of
`[1, N]` are `o(N)` uniformly. -/
theorem norm_sum_periodic_conj_le {g : ℕ → ℂ} (hap : ProgressionAperiodic g) {Q : ℕ}
    (hQ : 1 ≤ Q) (b : ℕ → ℂ) (hb : ∀ n, b (n + Q) = b n) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ a m, 1 ≤ a → m ≤ N →
      ‖∑ n ∈ Finset.Icc a m, b n * conj (g n)‖ ≤ ε * N := by
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, 0 < Cb ∧ ∀ n, ‖b n‖ ≤ Cb := by
    refine ⟨1 + ∑ r ∈ Finset.range Q, ‖b r‖, by positivity, fun n => ?_⟩
    rw [periodic_mod_eq hQ hb n]
    have := Finset.single_le_sum (f := fun r => ‖b r‖) (fun r _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt n (show 0 < Q by omega)))
    linarith
  obtain ⟨hCb0, hCb⟩ := hCb
  set ε' : ℝ := ε / (2 * Q * Cb) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hfin : ∀ r ∈ Finset.range Q, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ M, M ≤ N →
      ‖progressionSum g Q (r : ℤ) M‖ ≤ ε' * N :=
    fun r _ => progressionSum_uniform hap hQ (r : ℤ) hε'0
  choose! N₀ hN₀ using hfin
  refine ⟨∑ r ∈ Finset.range Q, N₀ r, fun N hN a m ha hmN => ?_⟩
  by_cases ham : a ≤ m
  · have hres : ∑ n ∈ Finset.Icc a m, b n * conj (g n) =
        ∑ r ∈ Finset.range Q, b r * conj (∑ n ∈ (Finset.Icc a m).filter
          (fun n : ℕ => (n : ℤ) ≡ (r : ℤ) [ZMOD Q]), g n) := by
      simp_rw [map_sum, Finset.mul_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % Q)
        (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n (show 0 < Q by omega)))]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r < Q := Finset.mem_range.mp hr
      have hset : (Finset.Icc a m).filter (fun n => n % Q = r) =
          (Finset.Icc a m).filter (fun n : ℕ => (n : ℤ) ≡ (r : ℤ) [ZMOD Q]) := by
        ext n
        simp only [Finset.mem_filter, natMod_eq_iff_modEq hr']
      rw [hset]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_filter, ← natMod_eq_iff_modEq hr'] at hn
      rw [periodic_mod_eq hQ hb n, hn.2]
    rw [hres]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.range Q, ‖b r * conj (∑ n ∈ (Finset.Icc a m).filter
          (fun n : ℕ => (n : ℤ) ≡ (r : ℤ) [ZMOD Q]), g n)‖
        ≤ ∑ r ∈ Finset.range Q, Cb * (2 * (ε' * N)) := Finset.sum_le_sum fun r hr => by
          rw [norm_mul, Complex.norm_conj, sum_Icc_filter_eq_sub g Q (r : ℤ) ha (by omega)]
          have hNr : N₀ r ≤ N :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr).trans hN
          have h1 := hN₀ r hr N hNr m hmN
          have h2 := hN₀ r hr N hNr (a - 1) (by omega)
          refine mul_le_mul (hCb r) ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)
            hCb0.le
      _ = Q * (Cb * (2 * (ε' * N))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ε * N := by
          rw [hε']
          have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
          field_simp
  · push Not at ham
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity

end

end GelfondSarnak.Morphic
