import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Weighted means of bounded sequences

Elementary summation tools for `cor:adm-densities`.

* `summation_by_parts`: the discrete partial summation identity.
* `weighted_mean_zero_of_antitone`, `weighted_mean_zero_of_monotone`: a weighted mean tending to
  zero still tends to zero after the weights are multiplied by an antitone factor, or by a
  monotone factor of controlled size.
* `powerWeight γ n = (n + 1) ^ γ - n ^ γ` and `mean_tendsto_iff_powerWeight_mean`: for
  `0 < γ ≤ 1` the ordinary means of a sequence converge exactly when its means with the weights
  `powerWeight γ` converge, with the same limit (`b:adm-weights`).
* `exists_tendsto_cesaro_of_near_periodic`: the Cesàro means of a sequence converge if the
  sequence is eventually within every `ε` of a sequence of one fixed period.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits.Densities

open Filter Topology Finset
open scoped BigOperators

/-! ### Partial summation -/

/-- Partial summation, with the partial sums of `s`. -/
theorem summation_by_parts (s r : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, s n * r n =
      (∑ n ∈ range N, s n) * r N +
        ∑ n ∈ range N, (∑ k ∈ range (n + 1), s k) * (r n - r (n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun n => (∑ k ∈ range (n + 1), s k) *
      (r n - r (n + 1))), sum_range_succ s]
    ring

/-- A sequence of partial sums that is `o` of the weight sums is bounded by a small multiple of
the weight sums plus a constant, for all indices. -/
theorem exists_affine_bound {S F : ℕ → ℝ} (hF : ∀ N, 0 ≤ F N) (hS0 : ∀ N, F N = 0 → S N = 0)
    (h : Tendsto (fun N => S N / F N) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, |S N| ≤ η * F N + C := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp h) η hη)
  refine ⟨∑ n ∈ range N₀, |S n|, sum_nonneg fun _ _ => abs_nonneg _, fun N => ?_⟩
  by_cases hN : N < N₀
  · have h1 : |S N| ≤ ∑ n ∈ range N₀, |S n| :=
      single_le_sum (f := fun n => |S n|) (fun _ _ => abs_nonneg _) (mem_range.mpr hN)
    have h2 : 0 ≤ η * F N := mul_nonneg hη.le (hF N)
    linarith
  · have h1 := hN₀ N (not_lt.mp hN)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (hF N)] at h1
    have h3 : 0 ≤ ∑ n ∈ range N₀, |S n| := sum_nonneg fun _ _ => abs_nonneg _
    rcases (hF N).eq_or_lt with h0 | hpos
    · rw [hS0 N h0.symm, ← h0]; simpa using h3
    · rw [div_lt_iff₀ hpos] at h1
      linarith

/-- If the means of `v` with weights `f` tend to zero, then so do the means with weights `f r`,
for every nonnegative antitone factor `r` for which the new weights have divergent sum. -/
theorem weighted_mean_zero_of_antitone {v f r : ℕ → ℝ} (hf : ∀ n, 0 < f n)
    (hr0 : ∀ n, 0 ≤ r n) (hr : Antitone r)
    (hG : Tendsto (fun N => ∑ n ∈ range N, f n * r n) atTop atTop)
    (h : Tendsto (fun N => (∑ n ∈ range N, v n * f n) / ∑ n ∈ range N, f n) atTop (𝓝 0)) :
    Tendsto (fun N => (∑ n ∈ range N, v n * (f n * r n)) / ∑ n ∈ range N, f n * r n) atTop
      (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hF : ∀ N, 0 ≤ ∑ n ∈ range N, f n := fun N => sum_nonneg fun n _ => (hf n).le
  have hS0 : ∀ N, ∑ n ∈ range N, f n = 0 → ∑ n ∈ range N, v n * f n = 0 := by
    intro N hN
    have h0 := (sum_eq_zero_iff_of_nonneg fun n _ => (hf n).le).mp hN
    exact sum_eq_zero fun n hn => absurd (h0 n hn) (hf n).ne'
  obtain ⟨C, hC, hbound⟩ := exists_affine_bound hF hS0 h (half_pos hη)
  filter_upwards [hG.eventually (eventually_gt_atTop (2 * (C * r 0) / η)),
    hG.eventually (eventually_gt_atTop 0)] with N hN hNpos
  set G := ∑ n ∈ range N, f n * r n with hGdef
  have hparts := summation_by_parts (fun n => v n * f n) r N
  have hpartsG := summation_by_parts f r N
  have hdiff : ∀ n, 0 ≤ r n - r (n + 1) := fun n => sub_nonneg.mpr (hr (Nat.le_succ n))
  have hkey : |∑ n ∈ range N, v n * (f n * r n)| ≤ η / 2 * G + C * r 0 := by
    have heq : ∑ n ∈ range N, v n * (f n * r n) = ∑ n ∈ range N, v n * f n * r n :=
      sum_congr rfl fun n _ => by ring
    rw [heq, hparts]
    have h1 : |(∑ n ∈ range N, v n * f n) * r N| ≤
        (η / 2 * (∑ n ∈ range N, f n) + C) * r N := by
      rw [abs_mul, abs_of_nonneg (hr0 N)]
      exact mul_le_mul_of_nonneg_right (hbound N) (hr0 N)
    have h2 : |∑ n ∈ range N, (∑ k ∈ range (n + 1), v k * f k) * (r n - r (n + 1))| ≤
        ∑ n ∈ range N, (η / 2 * (∑ k ∈ range (n + 1), f k) + C) * (r n - r (n + 1)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
      rw [abs_mul, abs_of_nonneg (hdiff n)]
      exact mul_le_mul_of_nonneg_right (hbound (n + 1)) (hdiff n)
    have h3 : ∑ n ∈ range N, (η / 2 * (∑ k ∈ range (n + 1), f k) + C) * (r n - r (n + 1)) =
        η / 2 * ∑ n ∈ range N, (∑ k ∈ range (n + 1), f k) * (r n - r (n + 1)) +
          C * (r 0 - r N) := by
      rw [← sum_range_sub', mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun n _ => by ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (η / 2 * (∑ n ∈ range N, f n) + C) * r N +
          (η / 2 * ∑ n ∈ range N, (∑ k ∈ range (n + 1), f k) * (r n - r (n + 1)) +
            C * (r 0 - r N)) := by rw [← h3]; exact add_le_add h1 h2
      _ = η / 2 * G + C * r 0 := by rw [hGdef, hpartsG]; ring
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
  rw [div_lt_iff₀ hη] at hN
  nlinarith

/-- If the means of `v` with weights `f` tend to zero, then so do the means with weights `f r`,
for every nonnegative monotone factor `r` with `(∑_{n<N} f n) r N ≤ K ∑_{n<N} f n r n`. -/
theorem weighted_mean_zero_of_monotone {v f r : ℕ → ℝ} {K : ℝ} (hf : ∀ n, 0 < f n)
    (hr0 : ∀ n, 0 ≤ r n) (hr : Monotone r) (hK : 0 < K)
    (hbig : ∀ N, (∑ n ∈ range N, f n) * r N ≤ K * ∑ n ∈ range N, f n * r n)
    (hFtop : Tendsto (fun N => ∑ n ∈ range N, f n) atTop atTop)
    (h : Tendsto (fun N => (∑ n ∈ range N, v n * f n) / ∑ n ∈ range N, f n) atTop (𝓝 0)) :
    Tendsto (fun N => (∑ n ∈ range N, v n * (f n * r n)) / ∑ n ∈ range N, f n * r n) atTop
      (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hF : ∀ N, 0 ≤ ∑ n ∈ range N, f n := fun N => sum_nonneg fun n _ => (hf n).le
  have hS0 : ∀ N, ∑ n ∈ range N, f n = 0 → ∑ n ∈ range N, v n * f n = 0 := by
    intro N hN
    have h0 := (sum_eq_zero_iff_of_nonneg fun n _ => (hf n).le).mp hN
    exact sum_eq_zero fun n hn => absurd (h0 n hn) (hf n).ne'
  have hη' : 0 < η / (4 * K) := by positivity
  obtain ⟨C, hC, hbound⟩ := exists_affine_bound hF hS0 h hη'
  filter_upwards [hFtop.eventually (eventually_gt_atTop (4 * C * K / η)),
    hFtop.eventually (eventually_gt_atTop 0)] with N hN hNpos
  set G := ∑ n ∈ range N, f n * r n with hGdef
  set Φ := ∑ n ∈ range N, f n with hΦ
  have hparts := summation_by_parts (fun n => v n * f n) r N
  have hpartsG := summation_by_parts f r N
  have hdiff : ∀ n, 0 ≤ r (n + 1) - r n := fun n => sub_nonneg.mpr (hr (Nat.le_succ n))
  have hG0 : 0 ≤ G := sum_nonneg fun n _ => mul_nonneg (hf n).le (hr0 n)
  have hkey : |∑ n ∈ range N, v n * (f n * r n)| ≤
      2 * (η / (4 * K)) * (Φ * r N) + 2 * C * r N := by
    have heq : ∑ n ∈ range N, v n * (f n * r n) = ∑ n ∈ range N, v n * f n * r n :=
      sum_congr rfl fun n _ => by ring
    rw [heq, hparts]
    have h1 : |(∑ n ∈ range N, v n * f n) * r N| ≤ (η / (4 * K) * Φ + C) * r N := by
      rw [abs_mul, abs_of_nonneg (hr0 N)]
      exact mul_le_mul_of_nonneg_right (hbound N) (hr0 N)
    have h2 : |∑ n ∈ range N, (∑ k ∈ range (n + 1), v k * f k) * (r n - r (n + 1))| ≤
        ∑ n ∈ range N, (η / (4 * K) * (∑ k ∈ range (n + 1), f k) + C) * (r (n + 1) - r n) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (hdiff n)]
      exact mul_le_mul_of_nonneg_right (hbound (n + 1)) (hdiff n)
    have h3 : ∑ n ∈ range N, (η / (4 * K) * (∑ k ∈ range (n + 1), f k) + C) *
          (r (n + 1) - r n) =
        -(η / (4 * K)) * ∑ n ∈ range N, (∑ k ∈ range (n + 1), f k) * (r n - r (n + 1)) +
          C * (r N - r 0) := by
      rw [← sum_range_sub, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun n _ => by ring
    have h4 : ∑ n ∈ range N, (∑ k ∈ range (n + 1), f k) * (r n - r (n + 1)) = G - Φ * r N := by
      rw [hGdef, hpartsG]; ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (η / (4 * K) * Φ + C) * r N + (-(η / (4 * K)) * (G - Φ * r N) + C * (r N - r 0)) := by
          rw [← h4, ← h3]; exact add_le_add h1 h2
      _ ≤ _ := by
          have h5 := mul_nonneg hη'.le hG0
          have h6 := mul_nonneg hC (hr0 0)
          nlinarith
  have hrpos : r N * Φ ≤ K * G := by rw [mul_comm]; exact hbig N
  have h7 : 2 * (η / (4 * K)) * (Φ * r N) ≤ η / 2 * G := by
    calc 2 * (η / (4 * K)) * (Φ * r N) ≤ 2 * (η / (4 * K)) * (K * G) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η / 2 * G := by field_simp; ring
  have h8 : 2 * C * r N ≤ 2 * C * K * G / Φ := by
    rw [le_div_iff₀ hNpos]
    nlinarith
  rcases hG0.eq_or_lt with hG00 | hGpos
  · rw [Real.dist_eq, sub_zero, ← hG00, div_zero, abs_zero]; exact hη
  · have h9 : 2 * C * K * G / Φ < η / 2 * G := by
      rw [div_lt_iff₀ hη] at hN
      rw [div_lt_iff₀ hNpos]
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hGpos, div_lt_iff₀ hGpos]
    linarith

/-- Means of `V` converge to `d` exactly when the means of `V - d` converge to zero. -/
theorem weighted_mean_tendsto_iff {V f : ℕ → ℝ} {d : ℝ} (hf : ∀ n, 0 < f n) :
    Tendsto (fun N => (∑ n ∈ range N, V n * f n) / ∑ n ∈ range N, f n) atTop (𝓝 d) ↔
      Tendsto (fun N => (∑ n ∈ range N, (V n - d) * f n) / ∑ n ∈ range N, f n) atTop (𝓝 0) := by
  have hev : (fun N => (∑ n ∈ range N, (V n - d) * f n) / ∑ n ∈ range N, f n) =ᶠ[atTop]
      fun N => (∑ n ∈ range N, V n * f n) / (∑ n ∈ range N, f n) - d := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos : 0 < ∑ n ∈ range N, f n :=
      sum_pos (fun n _ => hf n) (nonempty_range_iff.mpr (by omega))
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    field_simp
  rw [tendsto_congr' hev]
  constructor
  · intro h; simpa using h.sub_const d
  · intro h; simpa using h.add_const d

/-! ### The weights `(n + 1) ^ γ - n ^ γ` -/

/-- The increments of `x ^ γ` at the nonnegative integers. -/
def powerWeight (γ : ℝ) (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ γ - (n : ℝ) ^ γ

theorem powerWeight_pos {γ : ℝ} (hγ : 0 < γ) (n : ℕ) : 0 < powerWeight γ n :=
  sub_pos.mpr (Real.rpow_lt_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.lt_succ_self n) hγ)

theorem sum_powerWeight {γ : ℝ} (hγ : 0 < γ) (N : ℕ) :
    ∑ n ∈ range N, powerWeight γ n = (N : ℝ) ^ γ := by
  unfold powerWeight
  rw [sum_range_sub (fun n : ℕ => (n : ℝ) ^ γ)]
  simp [Real.zero_rpow hγ.ne']

theorem powerWeight_antitone {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) : Antitone (powerWeight γ) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hc := (Real.concaveOn_rpow hγ.le hγ1).slope_anti_adjacent (x := (n : ℝ))
    (y := ((n + 1 : ℕ) : ℝ)) (z := ((n + 2 : ℕ) : ℝ)) (Set.mem_Ici.mpr (by positivity))
    (Set.mem_Ici.mpr (by positivity)) (by push_cast; linarith) (by push_cast; linarith)
  unfold powerWeight
  have h1 : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  have h2 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [h1, h2, div_one, div_one] at hc
  exact hc

/-- `N ^ γ ≤ K N` times the increment at `N`, with `K = (2 ^ γ - 1)⁻¹`. -/
theorem rpow_le_mul_powerWeight {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (N : ℕ) :
    ((2 : ℝ) ^ γ - 1) * (N : ℝ) ^ γ ≤ N * powerWeight γ N := by
  have h1 : ((N + N : ℕ) : ℝ) ^ γ - (N : ℝ) ^ γ = ∑ n ∈ Ico N (N + N), powerWeight γ n := by
    unfold powerWeight
    rw [sum_Ico_sub (fun n : ℕ => (n : ℝ) ^ γ) (by omega)]
  have h2 : ∑ n ∈ Ico N (N + N), powerWeight γ n ≤ N * powerWeight γ N := by
    calc ∑ n ∈ Ico N (N + N), powerWeight γ n ≤ ∑ _n ∈ Ico N (N + N), powerWeight γ N :=
          sum_le_sum fun n hn => powerWeight_antitone hγ hγ1 (mem_Ico.mp hn).1
      _ = N * powerWeight γ N := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; congr 2; omega
  have h3 : ((N + N : ℕ) : ℝ) ^ γ = (2 : ℝ) ^ γ * (N : ℝ) ^ γ := by
    rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)]
    congr 1; push_cast; ring
  rw [h3] at h1
  linarith

/-- `b:adm-weights`. For `0 < γ ≤ 1` the ordinary means of `V` converge to
`d` if and only if the means with the weights `(n + 1) ^ γ - n ^ γ` converge to `d`. No
hypothesis on `V` is needed. -/
theorem mean_tendsto_iff_powerWeight_mean {V : ℕ → ℝ} {γ d : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, V n) / (N : ℝ)) atTop (𝓝 d) ↔
      Tendsto (fun N : ℕ => (∑ n ∈ range N, V n * powerWeight γ n) / (N : ℝ) ^ γ) atTop
        (𝓝 d) := by
  have hw := powerWeight_pos hγ
  have hrpowTop : Tendsto (fun N : ℕ => (N : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hone := weighted_mean_tendsto_iff (V := V) (f := fun _ => 1) (d := d) fun _ => one_pos
  have hpow := weighted_mean_tendsto_iff (V := V) (d := d) hw
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at hone
  simp only [sum_powerWeight hγ] at hpow
  rw [hone, hpow]
  constructor
  · intro h
    have := weighted_mean_zero_of_antitone (v := fun n => V n - d) (f := fun _ => 1)
      (r := powerWeight γ) (fun _ => one_pos) (fun n => (hw n).le) (powerWeight_antitone hγ hγ1)
      (by simpa only [one_mul, sum_powerWeight hγ] using hrpowTop)
      (by simpa only [mul_one, sum_const, card_range, nsmul_eq_mul] using h)
    simpa only [one_mul, sum_powerWeight hγ] using this
  · intro h
    have h2 : 0 < (2 : ℝ) ^ γ - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hγ)
    have hcancel : ∀ n, powerWeight γ n * (powerWeight γ n)⁻¹ = 1 :=
      fun n => mul_inv_cancel₀ (hw n).ne'
    have := weighted_mean_zero_of_monotone (v := fun n => V n - d) (f := powerWeight γ)
      (r := fun n => (powerWeight γ n)⁻¹) (K := ((2 : ℝ) ^ γ - 1)⁻¹) hw
      (fun n => (inv_pos.mpr (hw n)).le)
      (fun m n hmn => inv_anti₀ (hw n) (powerWeight_antitone hγ hγ1 hmn)) (inv_pos.mpr h2)
      (fun N => by
        simp only [hcancel, sum_powerWeight hγ, sum_const, card_range, nsmul_eq_mul, mul_one]
        rw [← div_eq_mul_inv, div_le_iff₀ (hw N), inv_mul_eq_div, div_mul_eq_mul_div,
          le_div_iff₀ h2, mul_comm]
        exact rpow_le_mul_powerWeight hγ hγ1 N)
      (by simpa only [sum_powerWeight hγ] using hrpowTop)
      (by simpa only [sum_powerWeight hγ] using h)
    simpa only [hcancel, mul_one, sum_const, card_range, nsmul_eq_mul] using this

/-! ### Cesàro means of nearly periodic sequences -/

/-- The Cesàro means of a periodic sequence converge. -/
theorem exists_tendsto_cesaro_of_periodic {P : ℕ → ℝ} {D : ℕ} (hD : 0 < D)
    (hP : Function.Periodic P D) :
    ∃ p : ℝ, Tendsto (fun N : ℕ => (∑ n ∈ range N, P n) / (N : ℝ)) atTop (𝓝 p) := by
  set T := ∑ n ∈ range D, P n with hT
  set A := ∑ n ∈ range D, |P n| with hA
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨T / D, ?_⟩
  have hblock : ∀ k : ℕ, ∑ n ∈ range (k * D), P n = k * T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih]
      have : ∑ x ∈ range D, P (k * D + x) = T :=
        sum_congr rfl fun x _ => by rw [add_comm]; exact hP.nat_mul k x
      rw [this]; push_cast; ring
  have hbound : ∀ N : ℕ, |∑ n ∈ range N, P n - N * (T / D)| ≤ 2 * A := by
    intro N
    have hsplit : N = N / D * D + N % D := (Nat.div_add_mod' N D).symm
    have h1 : ∑ n ∈ range N, P n = (N / D : ℕ) * T + ∑ x ∈ range (N % D), P x := by
      conv_lhs => rw [hsplit]
      rw [sum_range_add, hblock]
      congr 1
      exact sum_congr rfl fun x _ => by rw [add_comm]; exact hP.nat_mul (N / D) x
    have hmod : N % D < D := Nat.mod_lt _ hD
    have h2 : |∑ x ∈ range (N % D), P x| ≤ A :=
      (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono hmod.le) fun _ _ _ => abs_nonneg _)
    have h3 : |T| ≤ A := abs_sum_le_sum_abs _ _
    have h4 : (N : ℝ) = (N / D : ℕ) * D + (N % D : ℕ) := by exact_mod_cast hsplit
    have h5 : ((N % D : ℕ) : ℝ) / D ≤ 1 := by
      rw [div_le_one hDr]; exact_mod_cast hmod.le
    have h6 : 0 ≤ ((N % D : ℕ) : ℝ) / D := by positivity
    have h7 : ∑ n ∈ range N, P n - N * (T / D) =
        ∑ x ∈ range (N % D), P x - ((N % D : ℕ) : ℝ) / D * T := by
      rw [h1, h4]; field_simp; ring
    rw [h7]
    calc _ ≤ |∑ x ∈ range (N % D), P x| + |((N % D : ℕ) : ℝ) / D * T| := abs_sub _ _
      _ ≤ A + 1 * A := by
          rw [abs_mul, abs_of_nonneg h6]
          exact add_le_add h2 (mul_le_mul h5 h3 (abs_nonneg _) zero_le_one)
      _ = 2 * A := by ring
  have hlim : Tendsto (fun N : ℕ => 2 * A / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.dist_eq, le_div_iff₀ hNr, ← abs_of_pos hNr, ← abs_mul, abs_of_pos hNr]
  refine le_trans (le_of_eq ?_) (hbound N)
  congr 1
  field_simp

/-- Two sequences that are eventually `ε`-close have Cesàro means that are eventually `2 ε`-close.
-/
theorem eventually_cesaro_close {s t : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n in atTop, |s n - t n| ≤ ε) :
    ∀ᶠ N : ℕ in atTop,
      |(∑ n ∈ range N, s n) / (N : ℝ) - (∑ n ∈ range N, t n) / (N : ℝ)| ≤ 2 * ε := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h
  set C := ∑ n ∈ range N₀, |s n - t n| with hC
  have hC0 : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C / ε))] with N hN hNC
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : |∑ n ∈ range N, (s n - t n)| ≤ C + N * ε := by
    calc _ ≤ ∑ n ∈ range N, |s n - t n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ range N, ((if n < N₀ then |s n - t n| else 0) + ε) := by
          refine sum_le_sum fun n _ => ?_
          split_ifs with hn
          · linarith
          · linarith [hN₀ n (not_lt.mp hn)]
      _ = ∑ n ∈ range N with n < N₀, |s n - t n| + N * ε := by
          rw [sum_add_distrib, ← sum_filter, sum_const, card_range, nsmul_eq_mul]
      _ ≤ C + N * ε := by
          refine add_le_add (sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
            fun _ _ _ => abs_nonneg _) le_rfl
          exact mem_range.mpr (mem_filter.mp hn).2
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hNr, div_le_iff₀ hNr]
  rw [div_le_iff₀ hε] at hNC
  linarith

/-- If a real sequence is, for every `ε > 0`, eventually `ε`-close to some constant, then it
converges. -/
theorem exists_tendsto_of_eventually_near {c : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ p : ℝ, ∀ᶠ N in atTop, |c N - p| ≤ ε) :
    ∃ m : ℝ, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  obtain ⟨p, hp⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  calc |c n - c N| = |(c n - p) - (c N - p)| := by ring_nf
    _ ≤ |c n - p| + |c N - p| := abs_sub _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add (hN n hn) (hN N le_rfl)
    _ < ε := by linarith

/-- The Cesàro means of a sequence converge if, for every `ε > 0`, the sequence is eventually
within `ε` of a sequence of period `D`. -/
theorem exists_tendsto_cesaro_of_near_periodic {s : ℕ → ℝ} {D : ℕ} (hD : 0 < D)
    (h : ∀ ε : ℝ, 0 < ε → ∃ P : ℕ → ℝ, Function.Periodic P D ∧
      ∀ᶠ n in atTop, |s n - P n| ≤ ε) :
    ∃ m : ℝ, Tendsto (fun N : ℕ => (∑ n ∈ range N, s n) / (N : ℝ)) atTop (𝓝 m) := by
  refine exists_tendsto_of_eventually_near fun ε hε => ?_
  obtain ⟨P, hP, hclose⟩ := h (ε / 4) (by positivity)
  obtain ⟨p, hp⟩ := exists_tendsto_cesaro_of_periodic hD hP
  refine ⟨p, ?_⟩
  filter_upwards [eventually_cesaro_close (by positivity) hclose,
    (Metric.tendsto_nhds.mp hp) (ε / 2) (by positivity)] with N h1 h2
  rw [Real.dist_eq] at h2
  calc _ = |((∑ n ∈ range N, s n) / (N : ℝ) - (∑ n ∈ range N, P n) / (N : ℝ)) +
        ((∑ n ∈ range N, P n) / (N : ℝ) - p)| := by ring_nf
    _ ≤ 2 * (ε / 4) + ε / 2 := (abs_add_le _ _).trans (add_le_add h1 h2.le)
    _ = ε := by ring

end GelfondSarnak.AutomaticOrbits.Densities
