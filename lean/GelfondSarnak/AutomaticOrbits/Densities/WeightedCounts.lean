import GelfondSarnak.AutomaticOrbits.Densities.Main

/-!
# Counting letters along `⌊λ n ^ c⌋` by a weighted count

Part (iv) of `cor:adm-densities` and the complete corollary. For an automatic sequence `a`, a letter
`α`, `λ > 0` and nonintegral `c > 1`,

* `#{n ≤ N : a ⌊λ n ^ c⌋ = α} = S(N) + o(N)`,
* `#{p ≤ N : a ⌊λ p ^ c⌋ = α} = (π(N) / N) S(N) + o(π(N))`,

where `S(N) = (1 / (c λ ^ (1 / c))) ∑ m ^ (1 / c - 1)` over the `m` with `1 ≤ m ≤ λ N ^ c` and
`a m = α`. So the integer `m` is counted with the weight `m ^ (1 / c - 1) / (c λ ^ (1 / c))`, the
density of the values `λ n ^ c` at `m`.

* `abs_sum_rpow_sub_powerWeight_le`: the weights `γ m ^ (γ - 1)` and `(m + 1) ^ γ - m ^ γ` have the
  same sums up to a bounded error.
* `powerCut_floor_succ`: for large `N` the indices `n` with `⌊λ n ^ c⌋ ≤ λ N ^ c` are those with
  `n ≤ N`.
* `automatic_power_densities_full`: the four parts of the corollary.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits.Densities

open Classical Filter Topology Finset
open GelfondSarnak.Targets GelfondSarnak.Automata
open scoped BigOperators

/-! ### The two weights -/

/-- The increment of `t ^ γ` lies between the derivatives at the two end points. -/
theorem powerWeight_between {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    γ * ((n + 1 : ℕ) : ℝ) ^ (γ - 1) ≤ powerWeight γ n ∧
      powerWeight γ n ≤ γ * (n : ℝ) ^ (γ - 1) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold powerWeight
  constructor
  · have h1 := rpow_one_add_le_one_add_mul_self
      (s := -(1 / ((n + 1 : ℕ) : ℝ))) (p := γ) (by
        rw [neg_le_neg_iff, div_le_one hn1]; push_cast; linarith) hγ.le hγ1
    have h2 : (1 : ℝ) + -(1 / ((n + 1 : ℕ) : ℝ)) = n / ((n + 1 : ℕ) : ℝ) := by
      field_simp; push_cast; ring
    rw [h2, Real.div_rpow hnr.le hn1.le, div_le_iff₀ (Real.rpow_pos_of_pos hn1 γ)] at h1
    have h3 : ((n + 1 : ℕ) : ℝ) ^ (γ - 1) = ((n + 1 : ℕ) : ℝ) ^ γ / ((n + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_sub hn1, Real.rpow_one]
    rw [h3]
    have h4 : (1 + γ * -(1 / ((n + 1 : ℕ) : ℝ))) * ((n + 1 : ℕ) : ℝ) ^ γ =
        ((n + 1 : ℕ) : ℝ) ^ γ - γ * (((n + 1 : ℕ) : ℝ) ^ γ / ((n + 1 : ℕ) : ℝ)) := by ring
    linarith
  · have h1 := rpow_one_add_le_one_add_mul_self
      (s := 1 / (n : ℝ)) (p := γ) (by
        have : 0 < 1 / (n : ℝ) := by positivity
        linarith) hγ.le hγ1
    have h2 : (1 : ℝ) + 1 / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / n := by
      field_simp; push_cast; ring
    rw [h2, Real.div_rpow hn1.le hnr.le, div_le_iff₀ (Real.rpow_pos_of_pos hnr γ)] at h1
    have h3 : (n : ℝ) ^ (γ - 1) = (n : ℝ) ^ γ / n := by rw [Real.rpow_sub hnr, Real.rpow_one]
    rw [h3]
    have h4 : (1 + γ * (1 / (n : ℝ))) * (n : ℝ) ^ γ =
        (n : ℝ) ^ γ + γ * ((n : ℝ) ^ γ / n) := by ring
    linarith

/-- Replacing the weights `(m + 1) ^ γ - m ^ γ`, `0 ≤ m ≤ K`, by `γ m ^ (γ - 1)`, `1 ≤ m ≤ K`,
changes a sum with coefficients in `[-1, 1]` by at most `2`. -/
theorem abs_sum_rpow_sub_powerWeight_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {v : ℕ → ℝ}
    (hv : ∀ n, |v n| ≤ 1) (K : ℕ) :
    |∑ m ∈ range (K + 1), v m * powerWeight γ m - ∑ m ∈ Icc 1 K, v m * (γ * (m : ℝ) ^ (γ - 1))|
      ≤ 2 := by
  have h0 : powerWeight γ 0 = 1 := by simp [powerWeight, Real.zero_rpow hγ.ne']
  have hset : ∀ f : ℕ → ℝ, ∑ m ∈ Icc 1 K, f m = ∑ n ∈ range K, f (n + 1) := by
    intro f
    rw [show Icc 1 K = Ico 1 (K + 1) by ext; simp only [mem_Icc, mem_Ico]; omega,
      sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun n _ => by rw [Nat.add_comm]
  rw [sum_range_succ' (fun m => v m * powerWeight γ m), hset, h0, mul_one, add_sub_right_comm,
    ← sum_sub_distrib]
  have hterm : ∀ n ∈ range K, |v (n + 1) * powerWeight γ (n + 1) -
      v (n + 1) * (γ * ((n + 1 : ℕ) : ℝ) ^ (γ - 1))| ≤
      γ * ((n + 1 : ℕ) : ℝ) ^ (γ - 1) - γ * ((n + 1 + 1 : ℕ) : ℝ) ^ (γ - 1) := by
    intro n _
    obtain ⟨h1, h2⟩ := powerWeight_between hγ hγ1 (n := n + 1) (by omega)
    rw [← mul_sub, abs_mul]
    calc _ ≤ 1 * |powerWeight γ (n + 1) - γ * ((n + 1 : ℕ) : ℝ) ^ (γ - 1)| :=
          mul_le_mul_of_nonneg_right (hv _) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul, abs_of_nonpos (by linarith)]; linarith
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
  rw [sum_range_sub' (fun n : ℕ => γ * ((n + 1 : ℕ) : ℝ) ^ (γ - 1))] at hsum
  have h3 : 0 ≤ γ * ((K + 1 : ℕ) : ℝ) ^ (γ - 1) := by positivity
  have h4 : ((0 + 1 : ℕ) : ℝ) ^ (γ - 1) = 1 := by simp
  rw [h4] at hsum
  refine (abs_add_le _ _).trans ?_
  linarith [hv 0]

/-! ### The number of indices -/

/-- For large `N` one has `⌊λ n ^ c⌋ ≤ ⌊λ N ^ c⌋` exactly for `n ≤ N`. -/
theorem powerCut_floor_succ {scale c : ℝ} (hs : 0 < scale) (hc : 1 < c) :
    ∀ᶠ N : ℕ in atTop, powerCut scale c (⌊scale * (N : ℝ) ^ c⌋₊ + 1) = N + 1 := by
  have hc0 : 0 < c := by linarith
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (c - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop (1 / scale)), eventually_ge_atTop 1]
    with N hN hN1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 : ∀ n, n < powerCut scale c (⌊scale * (N : ℝ) ^ c⌋₊ + 1) ↔
      ⌊scale * (n : ℝ) ^ c⌋₊ < ⌊scale * (N : ℝ) ^ c⌋₊ + 1 :=
    fun n => (floor_power_lt_iff hs hc0 n _).symm
  have h2 : N < powerCut scale c (⌊scale * (N : ℝ) ^ c⌋₊ + 1) := (h1 N).mpr (Nat.lt_succ_self _)
  have h3 : ¬ N + 1 < powerCut scale c (⌊scale * (N : ℝ) ^ c⌋₊ + 1) := by
    rw [h1, not_lt]
    -- the step from `N` to `N + 1` increases `λ n ^ c` by at least one
    have h4 := one_add_mul_self_le_rpow_one_add (s := 1 / (N : ℝ)) (p := c) (by
      have : 0 < 1 / (N : ℝ) := by positivity
      linarith) hc.le
    have h5 : (1 : ℝ) + 1 / (N : ℝ) = ((N + 1 : ℕ) : ℝ) / N := by field_simp; push_cast; ring
    rw [h5, Real.div_rpow (by positivity) hNr.le, le_div_iff₀ (Real.rpow_pos_of_pos hNr c)] at h4
    have h6 : (N : ℝ) ^ (c - 1) = (N : ℝ) ^ c / N := by rw [Real.rpow_sub hNr, Real.rpow_one]
    rw [h6, div_le_iff₀ hs] at hN
    have h7 : 0 ≤ (N : ℝ) ^ c / N := by positivity
    have h8 : scale * (N : ℝ) ^ c + 1 ≤ scale * ((N + 1 : ℕ) : ℝ) ^ c := by
      have h9 : (1 + c * (1 / (N : ℝ))) * (N : ℝ) ^ c =
          (N : ℝ) ^ c + c * ((N : ℝ) ^ c / N) := by ring
      rw [h9] at h4
      have h10 := mul_le_mul_of_nonneg_left h4 hs.le
      have h11 : (N : ℝ) ^ c / N ≤ c * ((N : ℝ) ^ c / N) := le_mul_of_one_le_left h7 hc.le
      nlinarith [mul_le_mul_of_nonneg_left h11 hs.le]
    refine Nat.le_floor ?_
    push_cast at h8 ⊢
    exact (add_le_add (Nat.floor_le (by positivity)) le_rfl).trans h8
  omega

/-! ### Weighted counts -/

section

variable {q : ℕ} {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] (M : Automaton q S)

/-- The defect has mean zero over the initial segments of the nonnegative integers. -/
theorem letterDefect_mean_zero (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s) (letter : A) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, letterDefect M hq output letter n) / (N : ℝ)) atTop
      (𝓝 0) := by
  have h1 := letterDefect_mean_zero_integers M hq output hzero letter
  have h2 : Tendsto (fun N : ℕ => (∑ n ∈ range N, letterDefect M hq output letter n) / (N : ℝ) -
      (∑ n ∈ range N, letterDefect M hq output letter (n + 1)) / (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) (tendsto_const_div_atTop_nhds_zero_nat 2)
    have h3 := (sum_range_succ (fun n => letterDefect M hq output letter n) N).symm.trans
      (sum_range_succ' (fun n => letterDefect M hq output letter n) N)
    rw [← sub_div, norm_div, Real.norm_natCast, Real.norm_eq_abs]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    rw [show ∑ n ∈ range N, letterDefect M hq output letter n -
      ∑ n ∈ range N, letterDefect M hq output letter (n + 1) =
      letterDefect M hq output letter 0 - letterDefect M hq output letter N by linarith]
    refine (abs_sub _ _).trans ?_
    linarith [abs_letterDefect_le_one M hq output letter 0,
      abs_letterDefect_le_one M hq output letter N]
  simpa using h2.add h1

/-- `cor:adm-densities` (iv) for the elements of a set `{n : P n}` along which `⌊λ n ^ c⌋` is a
regular sampling with mean-zero defect: the mean of the indicator of a letter over the elements
`n ≤ N` is `N⁻¹ (c λ ^ (1 / c))⁻¹ ∑ m ^ (1 / c - 1) + o(1)`, the sum being over the
`1 ≤ m ≤ λ N ^ c` at which the letter occurs. -/
theorem weighted_count (hq : 2 ≤ q) (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s) (letter : A) {scale c : ℝ}
    (hs : 0 < scale) (hc : 1 < c) {P : ℕ → Prop} [DecidablePred P] (hinf : (Set.ofPred P).Infinite)
    (hy : IsRegularSampling (powerValue scale c P) (fun b => Nat.count P (powerCut scale c b)) c⁻¹)
    (hdefect : Tendsto (fun N : ℕ => (∑ n ∈ range N,
      letterDefect M hq output letter (powerValue scale c P n)) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ range (N + 1) with P n,
        if M.lsdOutput hq output ⌊scale * (n : ℝ) ^ c⌋₊ = letter then (1 : ℝ) else 0) /
          (Nat.count P (N + 1) : ℝ) -
      (1 / (c * scale ^ (1 / c)) * ∑ m ∈ Icc 1 ⌊scale * (N : ℝ) ^ c⌋₊,
        (if M.lsdOutput hq output m = letter then (1 : ℝ) else 0) * (m : ℝ) ^ (1 / c - 1)) / N)
      atTop (𝓝 0) := by
  have hc0 : 0 < c := by linarith
  have hγ : 0 < c⁻¹ := by positivity
  have hγ1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc.le
  set u : ℕ → ℝ := fun y => if M.lsdOutput hq output y = letter then (1 : ℝ) else 0 with hu
  have hu1 : ∀ y, |u y| ≤ 1 := by intro y; simp only [hu]; split_ifs <;> simp
  set V := structuredMass (M.resetFrame (by omega)) hq output letter with hV
  have huV : ∀ y, u y = letterDefect M hq output letter y + V y := by
    intro y; simp only [hu, hV, letterDefect]; ring
  set Q : ℕ → ℕ := fun b => Nat.count P (powerCut scale c b) with hQ
  set B : ℕ → ℝ := fun Y => (∑ j ∈ range Y, u j * powerWeight c⁻¹ j) / (Y : ℝ) ^ c⁻¹ with hB
  -- the comparison along the values `Q Y`
  have hcomp : Tendsto (fun Y : ℕ => (∑ n ∈ range (Q Y), u (powerValue scale c P n)) / (Q Y : ℝ) -
      B Y) atTop (𝓝 0) := by
    have h1 := natural_comparison hq (structuredMass_mem _ hq output letter)
      (structuredMass_digitCellApproximable (M.resetFrame (by omega)) hq output hzero letter)
      hy hγ hγ1
    have h2 := hdefect.comp hy.tendsto_count
    have h3 := (mean_tendsto_iff_powerWeight_mean hγ hγ1).mp
      (letterDefect_mean_zero M hq output hzero letter)
    have h4 := (h2.sub h3).add h1
    rw [sub_zero, zero_add] at h4
    refine h4.congr fun Y => ?_
    simp only [Function.comp_apply, hB, huV, sum_add_distrib, add_mul, add_div]
    ring
  -- the integer `Y = ⌊λ N ^ c⌋ + 1`
  set Y : ℕ → ℕ := fun N => ⌊scale * (N : ℝ) ^ c⌋₊ + 1 with hY
  have hpow : Tendsto (fun N : ℕ => scale * (N : ℝ) ^ c) atTop atTop :=
    ((tendsto_rpow_atTop hc0).comp tendsto_natCast_atTop_atTop).const_mul_atTop hs
  have hYtop : Tendsto Y atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp hpow)
  have hratio : Tendsto (fun N : ℕ => (Y N : ℝ) ^ c⁻¹ / (scale ^ c⁻¹ * N)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => (Y N : ℝ) / (scale * (N : ℝ) ^ c)) atTop (𝓝 1) := by
      have h2 := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hpow
      have h3 := h2.add (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hpow)
      rw [add_zero] at h3
      refine h3.congr fun N => ?_
      simp only [Function.comp_apply, hY]
      push_cast; ring
    have h4 := h1.rpow_const (p := c⁻¹) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h4
    refine h4.congr fun N => ?_
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hs.le (by positivity),
      Real.rpow_rpow_inv (Nat.cast_nonneg N) hc0.ne']
  have hsc : 0 < scale ^ c⁻¹ := Real.rpow_pos_of_pos hs _
  have hBle : ∀ Y, |B Y| ≤ 1 := by
    intro Y
    simp only [hB]
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Y : ℝ) ^ c⁻¹)]
    refine div_le_one_of_le₀ ?_ (by positivity)
    rw [← sum_powerWeight hγ]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_pos (powerWeight_pos hγ j)]
    exact mul_le_of_le_one_left (powerWeight_pos hγ j).le (hu1 j)
  -- the change of the weights
  have hweights : Tendsto (fun N : ℕ => B (Y N) -
      (1 / (c * scale ^ (1 / c)) * ∑ m ∈ Icc 1 ⌊scale * (N : ℝ) ^ c⌋₊,
        u m * (m : ℝ) ^ (1 / c - 1)) / N) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => |1 - (Y N : ℝ) ^ c⁻¹ / (scale ^ c⁻¹ * N)| +
        2 / scale ^ c⁻¹ / N) atTop (𝓝 0) := by
      have h1 := ((hratio.const_sub 1).abs).add
        (tendsto_const_div_atTop_nhds_zero_nat (2 / scale ^ c⁻¹))
      simpa using h1
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hYr : (0 : ℝ) < (Y N : ℝ) ^ c⁻¹ :=
      Real.rpow_pos_of_pos (by simp only [hY]; positivity) _
    set T := ∑ j ∈ range (Y N), u j * powerWeight c⁻¹ j with hT
    set T' := ∑ m ∈ Icc 1 ⌊scale * (N : ℝ) ^ c⌋₊, u m * (c⁻¹ * (m : ℝ) ^ (c⁻¹ - 1)) with hT'
    have hTT' : |T - T'| ≤ 2 := abs_sum_rpow_sub_powerWeight_le hγ hγ1 hu1 _
    have hsum : (1 / (c * scale ^ (1 / c)) * ∑ m ∈ Icc 1 ⌊scale * (N : ℝ) ^ c⌋₊,
        u m * (m : ℝ) ^ (1 / c - 1)) = T' / scale ^ c⁻¹ := by
      rw [hT', mul_sum, sum_div]
      refine sum_congr rfl fun m _ => ?_
      rw [one_div c]
      field_simp
    have hident : B (Y N) - T' / scale ^ c⁻¹ / N =
        B (Y N) * (1 - (Y N : ℝ) ^ c⁻¹ / (scale ^ c⁻¹ * N)) + (T - T') / scale ^ c⁻¹ / N := by
      have hBT : B (Y N) = T / (Y N : ℝ) ^ c⁻¹ := rfl
      have hYne := hYr.ne'
      have hsne := hsc.ne'
      have hNne := hNr.ne'
      rw [hBT]
      generalize (Y N : ℝ) ^ c⁻¹ = y₀ at hYne ⊢
      generalize scale ^ c⁻¹ = s₀ at hsne ⊢
      field_simp
      ring
    rw [hsum, hident, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hBle _)
    · rw [abs_div, abs_div, abs_of_pos hNr, abs_of_pos hsc]
      gcongr
  have hfinal := (hcomp.comp hYtop).add hweights
  rw [add_zero] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [powerCut_floor_succ hs hc] with N hN
  have hQN : Q (Y N) = Nat.count P (N + 1) := by simp only [hQ, hY, hN]
  have hsum := sum_filter_range_eq_sum_nth hinf (fun n => u ⌊scale * (n : ℝ) ^ c⌋₊) (N + 1)
  simp only [Function.comp_apply, hQN]
  rw [hsum]
  simp only [powerValue]
  ring

end

/-! ### The complete corollary -/

/-- **Corollary `cor:adm-densities`.** Let `a` be the output of a finite automaton (states `S`,
initial state `start`, transition `step`, output `out`) on the usual base-`q` digits of `n`, read
from the least significant or from the most significant end. Let `α` be a letter, `λ > 0`, `c > 1`
not an integer, and `p_ℓ = Nat.nth Nat.Prime (ℓ - 1)` the `ℓ`th prime. The conjuncts are

* (i) the logarithmic densities of `α` in `a n`, `a ⌊λ ℓ ^ c⌋` and `a ⌊λ p_ℓ ^ c⌋` exist and are
  equal;
* (ii) the density of `α` in `a ⌊λ ℓ ^ c⌋` is `d` if and only if that in `a` is `d`;
* (iii) the same for `a ⌊λ p_ℓ ^ c⌋`, as a density with respect to `ℓ` and as the limit of
  `#{p ≤ x : a ⌊λ p ^ c⌋ = α} / π(x)`;
* (iv) the counts of `α` up to `N` along `⌊λ n ^ c⌋` and along `⌊λ p ^ c⌋` are
  `S(N) + o(N)` and `(π(N) / N) S(N) + o(π(N))`, where `S(N)` is the sum of
  `m ^ (1 / c - 1) / (c λ ^ (1 / c))` over `1 ≤ m ≤ λ N ^ c` with `a m = α`. -/
theorem automatic_power_densities_full {A S : Type*} [Finite S] {q : ℕ} (hq : 2 ≤ q)
    (start : S) (step : S → ℕ → S) (out : S → A) (a : ℕ → A)
    (ha : (∀ n, a n = out ((Nat.digits q n).foldl step start)) ∨
      (∀ n, a n = out ((Nat.digits q n).reverse.foldl step start)))
    (α : A) {scale c : ℝ} (hs : 0 < scale) (hc : 1 < c) (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) :
    (∃ d : ℝ,
      Tendsto (fun x : ℝ => (∑ n ∈ (Icc 1 ⌊x⌋₊).filter fun n : ℕ => a n = α,
        1 / (n : ℝ)) / Real.log x) atTop (𝓝 d) ∧
      Tendsto (fun x : ℝ => (∑ ℓ ∈ (Icc 1 ⌊x⌋₊).filter fun ℓ : ℕ =>
          a ⌊scale * (ℓ : ℝ) ^ c⌋₊ = α,
        1 / (ℓ : ℝ)) / Real.log x) atTop (𝓝 d) ∧
      Tendsto (fun x : ℝ => (∑ ℓ ∈ (Icc 1 ⌊x⌋₊).filter fun ℓ : ℕ =>
          a ⌊scale * (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ c⌋₊ = α,
        1 / (ℓ : ℝ)) / Real.log x) atTop (𝓝 d)) ∧
    (∀ d : ℝ,
      Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun ℓ : ℕ =>
          a ⌊scale * (ℓ : ℝ) ^ c⌋₊ = α).card : ℝ) / x) atTop (𝓝 d) ↔
      Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
          a n = α).card : ℝ) / x) atTop (𝓝 d)) ∧
    (∀ d : ℝ,
      (Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun ℓ : ℕ =>
          a ⌊scale * (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ c⌋₊ = α).card : ℝ) / x) atTop (𝓝 d) ↔
        Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
          a n = α).card : ℝ) / x) atTop (𝓝 d)) ∧
      (Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun p : ℕ =>
          Nat.Prime p ∧ a ⌊scale * (p : ℝ) ^ c⌋₊ = α).card : ℝ) /
          Nat.primeCounting ⌊x⌋₊) atTop (𝓝 d) ↔
        Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter fun n : ℕ =>
          a n = α).card : ℝ) / x) atTop (𝓝 d))) ∧
    (Tendsto (fun N : ℕ => ((((Icc 1 N).filter fun n : ℕ =>
          a ⌊scale * (n : ℝ) ^ c⌋₊ = α).card : ℝ) -
        1 / (c * scale ^ (1 / c)) *
          ∑ m ∈ (Icc 1 ⌊scale * (N : ℝ) ^ c⌋₊).filter fun m : ℕ => a m = α,
            (m : ℝ) ^ (1 / c - 1)) / N) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ((((Icc 1 N).filter fun p : ℕ =>
          Nat.Prime p ∧ a ⌊scale * (p : ℝ) ^ c⌋₊ = α).card : ℝ) -
        (Nat.primeCounting N : ℝ) / N * (1 / (c * scale ^ (1 / c)) *
          ∑ m ∈ (Icc 1 ⌊scale * (N : ℝ) ^ c⌋₊).filter fun m : ℕ => a m = α,
            (m : ℝ) ^ (1 / c - 1))) / Nat.primeCounting N) atTop (𝓝 0)) := by
  obtain ⟨h1, h2, h3, h4⟩ := automatic_power_densities_explicit hq start step out a ha α hs hc hnot
  refine ⟨h1, h2, fun d => ⟨h3 d, h4 d⟩, ?_⟩
  clear h1 h2 h3 h4
  obtain ⟨p, hp⟩ := exists_autPres_letter_iff hq start step out a ha α
  obtain ⟨S', _, _, M, output, hzero, hout⟩ := exists_letter_automaton p 1
  have hletter : ∀ y, M.lsdOutput p.q_ge_two output y = true ↔ a y = α :=
    fun y => (hout y).trans (hp y)
  have hweight : ∀ K : ℕ, ∑ m ∈ (Icc 1 K).filter (fun m : ℕ => a m = α), (m : ℝ) ^ (1 / c - 1) =
      ∑ m ∈ Icc 1 K, (if a m = α then (1 : ℝ) else 0) * (m : ℝ) ^ (1 / c - 1) := by
    intro K
    rw [sum_filter]
    exact sum_congr rfl fun m _ => by split_ifs <;> simp
  constructor
  · have h := weighted_count M p.q_ge_two output hzero true hs hc positive_infinite
      (integer_powers_regular hs hc hnot)
      (letterDefect_mean_zero_powers M p.q_ge_two output hzero true hs hc hnot)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hset : ((range (N + 1)).filter fun n => 0 < n) = Icc 1 N := by
      ext n; simp only [mem_filter, mem_range, mem_Icc]; omega
    simp only [hletter]
    rw [hset, count_positive, sum_boole, hweight, sub_div]
  · have h := weighted_count M p.q_ge_two output hzero true hs hc Nat.infinite_setOfPred_prime
      (prime_powers_regular hs hc hnot)
      (letterDefect_mean_zero_prime_powers M p.q_ge_two output hzero true hs hc hnot)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hpi : (0 : ℝ) < Nat.primeCounting N := by
      have h5 : Nat.primeCounting N ≠ 0 := fun h6 => by
        have := Nat.primeCounting_eq_zero_iff.mp h6
        omega
      exact_mod_cast Nat.pos_of_ne_zero h5
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hset : ((range (N + 1)).filter Nat.Prime).filter
        (fun p : ℕ => a ⌊scale * (p : ℝ) ^ c⌋₊ = α) =
        (Icc 1 N).filter fun p : ℕ => Nat.Prime p ∧ a ⌊scale * (p : ℝ) ^ c⌋₊ = α := by
      ext n
      simp only [mem_filter, mem_range, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h2.one_le, by omega⟩, h2, h3⟩
      · rintro ⟨⟨_, h1⟩, h2, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
    have hcount : (Nat.count Nat.Prime (N + 1) : ℝ) = Nat.primeCounting N := rfl
    simp only [hletter]
    rw [sum_boole, hset, hcount, hweight, sub_div]
    congr 1
    field_simp

end GelfondSarnak.AutomaticOrbits.Densities
