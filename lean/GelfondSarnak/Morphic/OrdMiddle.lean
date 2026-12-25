import GelfondSarnak.Morphic.OrdMiddleFreq

/-!
# Ordered lists, case `0 < L < ∞`: averaging over translates

Paper, Appendix E, proof of Lemma `d:ordered-lists`, case `0 < L < ∞`: "On a piece the
relative phase at offset `r` is `exp(iω(k/K)r/l_{i_k}) + o(1)`. … Average
(`d:ordered-phase-average`) over its first `J` translates. Endpoints cost `O(J/K)`; the increment
formula and uniform continuity give upper limit at most
`∫_0^1 |F(u)| |J^{-1} ∑_{j<J} e^{ijω(u)}| du`. Take `J → ∞` and use dominated convergence away
from the finite resonance set."

The limiting profile measure of the paper is replaced by the closeness of consecutive normalized
Fourier sums of the complete words (`FourierCS`, `fourierCS_tileW`): the coefficients
`c_k = l_k Φ_{i_k}(t l_k / A_k)` of consecutive pieces differ by `o(l_k)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset Complex

theorem ord_sum_shift_le {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {K' i K : ℕ} (h : ∀ k < K', k + i < K) :
    ∑ k ∈ range K', f (k + i) ≤ ∑ k ∈ range K, f k := by
  calc ∑ k ∈ range K', f (k + i) = ∑ k ∈ (range K').image (· + i), f k :=
        (sum_image (fun a _ b _ hab => by simpa using hab)).symm
    _ ≤ ∑ k ∈ range K, f k := by
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun k _ _ => hf k)
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
        exact mem_range.mpr (h k (mem_range.mp hk))

/-- The increment terms of `svf_bound`. -/
theorem svf_T3_le (K J : ℕ) (hJ : 0 < J) (lk Θ y : ℕ → ℝ) (hlk : ∀ k, 0 ≤ lk k)
    (hy : ∀ k, y k = Θ (k + 1) - Θ k) {ε : ℝ} (hε : 0 ≤ ε)
    (hyy : ∀ k i, k + i < K → i < J → |y (k + i) - y k| ≤ ε) :
    ∑ k ∈ range (K - J), ∑ j ∈ range J, lk (k + j) * |Θ (k + j) - Θ k - j * y k| / J ≤
      ε * J * ∑ k ∈ range K, lk k := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hterm : ∀ k ∈ range (K - J), ∀ j ∈ range J,
      lk (k + j) * |Θ (k + j) - Θ k - j * y k| / J ≤ ε * lk (k + j) := by
    intro k hk j hj
    have hk' := mem_range.mp hk
    have hj' := mem_range.mp hj
    have htel : Θ (k + j) - Θ k - j * y k = ∑ i ∈ range j, (y (k + i) - y k) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have := sum_range_sub (fun i => Θ (k + i)) j
      simp only [Nat.add_zero] at this
      rw [← this]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [hy, Nat.add_assoc]
    have hb : |Θ (k + j) - Θ k - j * y k| ≤ J * ε := by
      rw [htel]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ range j, |y (k + i) - y k| ≤ ∑ i ∈ range j, ε :=
            sum_le_sum fun i hi => hyy k i (by have := mem_range.mp hi; omega)
              (by have := mem_range.mp hi; omega)
        _ = j * ε := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ J * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hj'.le) hε
    rw [div_le_iff₀ hJ0]
    calc lk (k + j) * |Θ (k + j) - Θ k - j * y k| ≤ lk (k + j) * (J * ε) :=
          mul_le_mul_of_nonneg_left hb (hlk _)
      _ = ε * lk (k + j) * J := by ring
  refine (sum_le_sum fun k hk => sum_le_sum fun j hj => hterm k hk j hj).trans ?_
  rw [sum_comm]
  calc ∑ j ∈ range J, ∑ k ∈ range (K - J), ε * lk (k + j)
      ≤ ∑ j ∈ range J, ε * ∑ k ∈ range K, lk k := by
        refine sum_le_sum fun j hj => ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (ord_sum_shift_le hlk fun k hk => ?_) hε
        have := mem_range.mp hj
        omega
    _ = ε * J * ∑ k ∈ range K, lk k := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The coefficient differences of `svf_bound`, by telescoping over consecutive pieces. -/
theorem svf_T4_le (K J : ℕ) (hJ : 0 < J) (c : ℕ → ℂ) (Δ : ℕ → ℝ) (hΔ0 : ∀ k, 0 ≤ Δ k)
    (hΔ : ∀ k, k + 1 < K → ‖c (k + 1) - c k‖ ≤ Δ k) :
    ∑ k ∈ range (K - J), ∑ j ∈ range J, ‖c (k + j) - c k‖ / J ≤
      J * ∑ k ∈ range (K - 1), Δ k := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hterm : ∀ k ∈ range (K - J), ∀ j ∈ range J,
      ‖c (k + j) - c k‖ / J ≤ (∑ i ∈ range J, Δ (k + i)) / J := by
    intro k hk j hj
    have hk' := mem_range.mp hk
    have hj' := mem_range.mp hj
    refine div_le_div_of_nonneg_right ?_ hJ0.le
    have htel : c (k + j) - c k = ∑ i ∈ range j, (c (k + i + 1) - c (k + i)) := by
      have := sum_range_sub (fun i => c (k + i)) j
      simp only [Nat.add_zero] at this
      rw [← this]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.add_assoc]
    rw [htel]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range j, ‖c (k + i + 1) - c (k + i)‖ ≤ ∑ i ∈ range j, Δ (k + i) :=
          sum_le_sum fun i hi => hΔ _ (by have := mem_range.mp hi; omega)
      _ ≤ ∑ i ∈ range J, Δ (k + i) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hj'.le) fun i _ _ => hΔ0 _
  refine (sum_le_sum fun k hk => sum_le_sum fun j hj => hterm k hk j hj).trans ?_
  have h1 : ∑ k ∈ range (K - J), ∑ j ∈ range J, (∑ i ∈ range J, Δ (k + i)) / J =
      ∑ i ∈ range J, ∑ k ∈ range (K - J), Δ (k + i) := by
    rw [sum_comm (s := range J) (t := range (K - J))]
    rw [show ∑ k ∈ range (K - J), ∑ j ∈ range J, (∑ i ∈ range J, Δ (k + i)) / (J : ℝ) =
      ∑ k ∈ range (K - J), ∑ i ∈ range J, Δ (k + i) by
        refine sum_congr rfl fun k _ => ?_
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp]
  rw [h1]
  calc ∑ i ∈ range J, ∑ k ∈ range (K - J), Δ (k + i)
      ≤ ∑ i ∈ range J, ∑ k ∈ range (K - 1), Δ k :=
        sum_le_sum fun i hi => ord_sum_shift_le hΔ0 fun k hk => by
          have := mem_range.mp hi; omega
    _ = J * ∑ k ∈ range (K - 1), Δ k := by rw [sum_const, card_range, nsmul_eq_mul]

theorem abs_sub_le_three' (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  have := abs_sub_le a b c; have := abs_sub_le a c d; linarith

theorem continuous_dirMean (J : ℕ) : Continuous (dirMean J) := by
  unfold dirMean; fun_prop

/-- Two consecutive complete words with large indices `i' = i ± 1` have close lengths and close
normalized Fourier sums. -/
theorem pair_close {l : ℕ → ℝ} {Φ : ℕ → ℝ → ℂ} {I : ℕ} {ε Y : ℝ}
    (hl : ∀ j ≥ I, |l (j + 1) - l j| ≤ ε * l j)
    (hΦ : ∀ j ≥ I, ∀ y : ℝ, |y| ≤ Y → ‖Φ (j + 1) y - Φ j y‖ ≤ ε) (hl0 : ∀ j, 0 ≤ l j) (hε : 0 ≤ ε)
    {i i' : ℕ} (hii : i' = i + 1 ∨ i = i' + 1) (hi : I ≤ i) (hi' : I ≤ i') :
    |l i' - l i| ≤ ε * (l i + l i') ∧ ∀ y : ℝ, |y| ≤ Y → ‖Φ i' y - Φ i y‖ ≤ ε := by
  rcases hii with rfl | rfl
  · refine ⟨(hl i hi).trans ?_, hΦ i hi⟩
    nlinarith [hl0 (i + 1)]
  · refine ⟨?_, fun y hy => by rw [norm_sub_rev]; exact hΦ i' hi' y hy⟩
    rw [abs_sub_comm]
    refine (hl i' hi').trans ?_
    nlinarith [hl0 (i' + 1)]

namespace OrdSeq

variable {Q : MorphicPresentation} {v : List Q.Letter} {δ : ℝ} (D : OrdSeq Q v δ)

open MorphicPresentation

/-- The start `A_k` of the `k`-th piece. -/
def pc (n k : ℕ) : ℝ := Q.ordStart D.dec v (D.b n) (D.K n) (D.A n) k

/-- The `k`-th piece. -/
def pw (n k : ℕ) : List ℂ := Q.tileW (ordIdx D.dec (D.b n) (D.K n) k) v

/-- The phase `Θ_k = t log A_k`. -/
def ph (n k : ℕ) : ℝ := D.t n * Real.log (D.pc n k)

/-- The increment `Θ_{k+1} - Θ_k`. -/
def fr (n k : ℕ) : ℝ := D.t n * (Real.log (D.pc n (k + 1)) - Real.log (D.pc n k))

/-- The coefficient `c_k = l_k Φ_{i_k}(t l_k / A_k)`. -/
def cf (n k : ℕ) : ℂ := ((D.pw n k).length : ℂ) * fourierMean (D.pw n k) (D.t n * D.len n k / D.pc n k)

variable {D} {p : MidParams}

theorem norm_cf_le (hob : Q.OneBounded) (n k : ℕ) : ‖D.cf n k‖ ≤ D.len n k := by
  unfold cf
  rw [norm_mul, Complex.norm_natCast]
  have := norm_fourierMean_le_one (Q.mem_tileW_norm_le hob (ordIdx D.dec (D.b n) (D.K n) k) v)
    (D.t n * D.len n k / D.pc n k)
  have h0 : (0 : ℝ) ≤ ((D.pw n k).length : ℝ) := Nat.cast_nonneg _
  calc ((D.pw n k).length : ℝ) * ‖fourierMean (D.pw n k) (D.t n * D.len n k / D.pc n k)‖
      ≤ ((D.pw n k).length : ℝ) * 1 := mul_le_mul_of_nonneg_left this h0
    _ = D.len n k := by rw [mul_one]; rfl

set_option maxHeartbeats 1000000 in
/-- Paper, Appendix E, proof of Lemma `d:ordered-lists`, case `0 < L < ∞`. -/
theorem tendsto_middle (hδ : 0 < δ) (hob : Q.OneBounded) (h : D.Middle p)
    (hCS : FourierCS fun i => Q.tileW i v) (hres : p.α ≠ 1 ∨ 0 < p.Y) :
    Tendsto (fun n => ‖D.S n‖ / D.H n) atTop (𝓝 0) := by
  refine tendsto_ratio_zero (fun n => norm_nonneg _) (fun η hη => ?_)
    (D.tendsto_H.eventually_gt_atTop 0)
  obtain ⟨hα0, hα1⟩ := α_mem h
  have hX := X_ge hδ h
  have hX0 : 0 < p.X := hδ.trans_le hX
  have hY := Y_nonneg h
  have hβ := MidParams.β_pos h.hκ h.hL hα0 hα1
  have hκL : 0 < p.κ * p.L := mul_pos h.hκ h.hL
  set C := p.κ * p.L + 1 with hC
  have hC0 : 0 < C := by positivity
  have hωc := MidParams.continuousOn_ω h.hκ h.hL hα0 hα1 hY hX0
  obtain ⟨Wm, hWm⟩ := isCompact_Icc.exists_bound_of_continuousOn hωc
  have hσ0 : p.σ ≠ 0 := by
    intro h0; have := h.hσ; rw [h0, abs_zero] at this; norm_num at this
  have hint := tendsto_integral_dirMean p.continuous_B.continuousOn hωc
    (MidParams.finite_res h.hd h.hκ h.hL hσ0 hX0 hα0 hα1 hY hres)
  obtain ⟨J, hJint, hJ1⟩ := ((hint.eventually (Iic_mem_nhds
    (show (0 : ℝ) < η * p.β / 64 by positivity))).and (eventually_ge_atTop 1)).exists
  have hJ : 0 < J := hJ1
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  -- Riemann sums of `|B| ‖D_J ∘ ω‖`
  have hfc : ContinuousOn (fun u => |p.B u| * ‖dirMean J (p.ω u)‖) (Set.Icc 0 1) :=
    (p.continuous_B.abs.continuousOn).mul ((continuous_dirMean J).norm.comp_continuousOn hωc)
  obtain ⟨K₁, hK₁⟩ := riemann_partial hfc (η * p.β / 64) (by positivity)
  -- parameters
  set ε₅ : ℝ := η / (8 * J) with hε₅
  set ε₈ : ℝ := min (1 / 2) (η / (96 * J)) with hε₈
  have hε₅0 : 0 < ε₅ := by positivity
  have hε₈0 : 0 < ε₈ := lt_min (by norm_num) (by positivity)
  have hε₈1 : ε₈ ≤ 1 / 2 := min_le_left _ _
  have hε₈J : ε₈ * J ≤ η / 96 := by
    have := min_le_right (1 / 2 : ℝ) (η / (96 * J))
    rw [← hε₈] at this
    calc ε₈ * J ≤ η / (96 * J) * J := mul_le_mul_of_nonneg_right this hJ0.le
      _ = η / 96 := by field_simp
  set ε₂ : ℝ := min (ε₅ / 3) (min (ε₈ / 3) (η / (32 * J))) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε₂5 : ε₂ ≤ ε₅ / 3 := min_le_left _ _
  have hε₂8 : ε₂ ≤ ε₈ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂J : ε₂ * J ≤ η / 32 := by
    have : ε₂ ≤ η / (32 * J) := (min_le_right _ _).trans (min_le_right _ _)
    calc ε₂ * J ≤ η / (32 * J) * J := mul_le_mul_of_nonneg_right this hJ0.le
      _ = η / 32 := by field_simp
  -- uniform continuity of `ω`
  obtain ⟨ρ, hρ, hUω⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hωc) (min (ε₅ / 3) (ε₈ / 3))
    (lt_min (by positivity) (by positivity))
  -- the index from which consecutive complete words are close
  have hratio := tendsto_succ_div_of_growthLim h.hκ h.growth
  obtain ⟨I₀, hI⟩ := eventually_atTop.mp ((hratio.eventually
    (Metric.closedBall_mem_nhds 1 hε₈0)).and (hCS (Wm + 1) ε₈ hε₈0))
  have hl0 : ∀ j, (0 : ℝ) ≤ ((Q.tileW j v).length : ℝ) := fun j => Nat.cast_nonneg _
  have hlI : ∀ j ≥ I₀, |((Q.tileW (j + 1) v).length : ℝ) - ((Q.tileW j v).length : ℝ)| ≤
      ε₈ * ((Q.tileW j v).length : ℝ) := by
    intro j hj
    have h1 := (hI j hj).1
    rw [Real.dist_eq] at h1
    have hne : ((Q.tileW j v).length : ℝ) ≠ 0 := by
      intro h0
      simp only [h0, div_zero, zero_sub, abs_neg, abs_one] at h1
      linarith
    have hpos : 0 < ((Q.tileW j v).length : ℝ) := lt_of_le_of_ne (hl0 j) (Ne.symm hne)
    have : ((Q.tileW (j + 1) v).length : ℝ) - ((Q.tileW j v).length : ℝ) =
        ((Q.tileW j v).length : ℝ) * (((Q.tileW (j + 1) v).length : ℝ) /
          ((Q.tileW j v).length : ℝ) - 1) := by field_simp
    rw [this, abs_mul, abs_of_pos hpos, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hpos.le
  have hΦI : ∀ j ≥ I₀, ∀ y : ℝ, |y| ≤ Wm + 1 →
      ‖fourierMean (Q.tileW (j + 1) v) y - fourierMean (Q.tileW j v) y‖ ≤ ε₈ :=
    fun j hj => (hI j hj).2
  set MI : ℝ := ∑ j ∈ range (I₀ + 2), ((Q.tileW j v).length : ℝ) with hMI
  have hMI0 : 0 ≤ MI := sum_nonneg fun _ _ => by positivity
  filter_upwards [len_approx h (η * p.β / 64) (by positivity), len_le h,
    freq_approx hδ h ε₂ hε₂0, partial_approx h (p.β / 2) (half_pos hβ),
    (tendsto_K h).eventually_ge_atTop (max K₁ (⌈J / ρ⌉₊ + J)),
    D.big.eventually_ge_atTop (8 * J * C / η),
    D.tendsto_H.eventually_ge_atTop (32 * J * ((I₀ + 2) * MI) / η),
    D.scale.2.1.eventually_ge_atTop (8 * C ^ 2 / (δ ^ 2 * η)),
    D.eventually_K_pos, D.tendsto_s.eventually_gt_atTop 0, D.eventually_N_pos,
    D.eventually_t_pos] with n hlen hle hfreq hpart hKbig hbig hHbig htbig hK hs hN ht
  rw [← hC] at hle
  have hK0 : (0 : ℝ) < D.K n := by exact_mod_cast hK
  have hK1 : K₁ ≤ D.K n := (le_max_left _ _).trans hKbig
  have hJK : (J : ℝ) / D.K n ≤ ρ := by
    have h1 : ⌈(J : ℝ) / ρ⌉₊ ≤ D.K n :=
      le_trans (Nat.le_add_right _ _) ((le_max_right _ _).trans hKbig)
    have h2 : (J : ℝ) / ρ ≤ D.K n := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hρ] at h2
    rw [div_le_iff₀ hK0]
    linarith
  have hts : |D.t n| * D.s n = D.N n := D.abs_t_mul_s ht
  have hpc : ∀ k, δ * D.N n ≤ D.pc n k := fun k => (D.lo n).trans (ordStart_ge _ _ _ _ _ _)
  have hpc0 : ∀ k, 0 < D.pc n k := fun k => lt_of_lt_of_le (by positivity) (hpc k)
  have hlen0 : ∀ k, 0 ≤ D.len n k := len_nonneg n
  have hHlen : D.H n = ∑ k ∈ range (D.K n), D.len n k := H_eq_len D n
  have hH0 : 0 ≤ D.H n := D.H_nonneg n
  have hmemk : ∀ k, k ≤ D.K n → (k : ℝ) / D.K n ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hK0).mpr (by exact_mod_cast hk)⟩
  -- step 1: the phase sums of the pieces are `exp(iΘ_k) c_k` up to the Taylor remainder
  have hE0k : ∀ k < D.K n, ‖phaseSum (D.t n) (D.pc n k) (D.pw n k) -
      exp ((D.ph n k : ℂ) * I) * D.cf n k‖ ≤ D.len n k * (C ^ 2 / (δ ^ 2 * |D.t n|)) := by
    intro k hk
    by_cases hw : D.pw n k = []
    · have hl : D.len n k = 0 := by
        show (((D.pw n k).length : ℕ) : ℝ) = 0
        rw [hw]; simp
      have hc : D.cf n k = 0 := by unfold cf; rw [hw]; simp
      rw [hc, hw, hl]
      simp
    · have h1 : ‖phaseSum (D.t n) (D.pc n k) (D.pw n k) - exp ((D.ph n k : ℂ) * I) * D.cf n k‖ ≤
          ((D.pw n k).length : ℝ) * (|D.t n| * (((D.pw n k).length : ℝ) / D.pc n k) ^ 2) :=
        norm_phaseSum_sub_fourier_le (D.t n) (D.pc n k) (hpc0 k) (w := D.pw n k)
          (Q.mem_tileW_norm_le hob (ordIdx D.dec (D.b n) (D.K n) k) v) hw
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (hlen0 k))
      have h2 : ((D.pw n k).length : ℝ) / D.pc n k ≤ C * D.s n / (δ * D.N n) :=
        div_le_div₀ (by positivity) (hle k hk) (by positivity) (hpc k)
      have h3 : (((D.pw n k).length : ℝ) / D.pc n k) ^ 2 ≤ (C * D.s n / (δ * D.N n)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (hpc0 k).le) h2 2
      have h4 : |D.t n| * (C * D.s n / (δ * D.N n)) ^ 2 = C ^ 2 / (δ ^ 2 * |D.t n|) := by
        rw [← hts]; field_simp
      rw [← h4]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have hE0 : ‖D.S n - ∑ k ∈ range (D.K n), exp ((D.ph n k : ℂ) * I) * D.cf n k‖ ≤
      η / 8 * D.H n := by
    have hS1 : D.S n = ∑ k ∈ range (D.K n), phaseSum (D.t n) (D.pc n k) (D.pw n k) :=
      phaseSum_ordList _ _ _ _ _ _
    rw [hS1, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk => hE0k k (mem_range.mp hk)).trans ?_)
    rw [← sum_mul, ← hHlen]
    have : C ^ 2 / (δ ^ 2 * |D.t n|) ≤ η / 8 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at htbig
      linarith
    have := mul_le_mul_of_nonneg_left this hH0
    linarith
  -- step 2: averaging over `J` translates
  have hsvf := svf_bound (D.K n) J hJ (D.ph n) (D.fr n) (D.len n) (D.cf n) (norm_cf_le hob n)
    (M := C * D.s n) (fun k hk => (norm_cf_le hob n k).trans (hle k hk)) (by positivity)
  -- the main term
  have hT1 : ∑ k ∈ range (D.K n), D.len n k * ‖dirMean J (D.fr n k)‖ ≤ η / 8 * D.H n := by
    have hkb : ∀ k < D.K n, D.len n k * ‖dirMean J (D.fr n k)‖ ≤
        D.s n * (|p.B (k / D.K n)| * ‖dirMean J (p.ω (k / D.K n))‖) +
          D.s n * (η * p.β / 64) + η / 32 * D.len n k := by
      intro k hk
      have h1 := hlen k hk
      have h2 : |D.fr n k - p.ω (k / D.K n)| ≤ ε₂ := (hfreq k hk).2
      have h3 : ‖dirMean J (D.fr n k)‖ ≤ ‖dirMean J (p.ω (k / D.K n))‖ + J * ε₂ := by
        have h4 := norm_dirMean_sub_le J (D.fr n k) (p.ω (k / D.K n))
        have h5 : ‖dirMean J (D.fr n k)‖ ≤ ‖dirMean J (p.ω (k / D.K n))‖ +
            ‖dirMean J (D.fr n k) - dirMean J (p.ω (k / D.K n))‖ := norm_le_insert' _ _
        have h6 : (J : ℝ) * |D.fr n k - p.ω (k / D.K n)| ≤ J * ε₂ :=
          mul_le_mul_of_nonneg_left h2 hJ0.le
        linarith
      have h6 : D.len n k ≤ D.s n * (p.B (k / D.K n) + η * p.β / 64) := by
        have := (abs_le.mp h1).2
        have h7 : D.len n k / D.s n ≤ p.B (k / D.K n) + η * p.β / 64 := by linarith
        rw [div_le_iff₀ hs] at h7
        linarith
      have hD1 : ‖dirMean J (p.ω (k / D.K n))‖ ≤ 1 := norm_dirMean_le_one _ _
      have hDn : 0 ≤ ‖dirMean J (p.ω (k / D.K n))‖ := norm_nonneg _
      have hx : 0 ≤ η * p.β / 64 := by positivity
      have e2 : p.B (k / D.K n) * ‖dirMean J (p.ω (k / D.K n))‖ ≤
          |p.B (k / D.K n)| * ‖dirMean J (p.ω (k / D.K n))‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hDn
      have e3 : η * p.β / 64 * ‖dirMean J (p.ω (k / D.K n))‖ ≤ η * p.β / 64 :=
        mul_le_of_le_one_right hx hD1
      have e4 := mul_le_mul_of_nonneg_left e2 hs.le
      have e5 := mul_le_mul_of_nonneg_left e3 hs.le
      have e6 : D.len n k * ‖dirMean J (D.fr n k)‖ ≤
          D.len n k * ‖dirMean J (p.ω (k / D.K n))‖ + J * ε₂ * D.len n k := by
        have := mul_le_mul_of_nonneg_left h3 (hlen0 k)
        linarith
      have e7 : D.len n k * ‖dirMean J (p.ω (k / D.K n))‖ ≤
          D.s n * (p.B (k / D.K n) + η * p.β / 64) * ‖dirMean J (p.ω (k / D.K n))‖ :=
        mul_le_mul_of_nonneg_right h6 hDn
      have e8 : J * ε₂ * D.len n k ≤ η / 32 * D.len n k := by
        have : (J : ℝ) * ε₂ ≤ η / 32 := by linarith
        exact mul_le_mul_of_nonneg_right this (hlen0 k)
      have e9 : D.s n * (p.B (k / D.K n) + η * p.β / 64) * ‖dirMean J (p.ω (k / D.K n))‖ =
          D.s n * (p.B (k / D.K n) * ‖dirMean J (p.ω (k / D.K n))‖) +
            D.s n * (η * p.β / 64 * ‖dirMean J (p.ω (k / D.K n))‖) := by ring
      linarith
    have hsum := sum_le_sum fun k hk => hkb k (mem_range.mp hk)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, ← hHlen] at hsum
    -- the Riemann sum of `|B| ‖D_J ∘ ω‖`
    have hR := hK₁ (D.K n) hK1 (D.K n) le_rfl
    rw [div_self hK0.ne'] at hR
    have hRint : ∫ u in (0 : ℝ)..1, |p.B u| * ‖dirMean J (p.ω u)‖ ≤ η * p.β / 64 := hJint
    have hRs : ∑ k ∈ range (D.K n), |p.B (k / D.K n)| * ‖dirMean J (p.ω (k / D.K n))‖ ≤
        D.K n * (η * p.β / 32) := by
      have := (abs_le.mp hR).2
      have h8 : (∑ k ∈ range (D.K n), |p.B (k / D.K n)| * ‖dirMean J (p.ω (k / D.K n))‖) /
          D.K n ≤ η * p.β / 32 := by linarith
      rwa [div_le_iff₀ hK0, mul_comm] at h8
    -- `sK ≤ 2H/β`
    have hP := hpart (D.K n) le_rfl
    rw [div_self hK0.ne'] at hP
    have hβdef : ∫ u in (0 : ℝ)..1, p.B u = p.β := rfl
    rw [hβdef] at hP
    have hsK : D.s n * D.K n * p.β ≤ 2 * D.H n := by
      have := (abs_le.mp hP).1
      have h9 : p.β / 2 ≤ (∑ k ∈ range (D.K n), D.len n k / D.s n) / D.K n := by linarith
      rw [le_div_iff₀ hK0, ← sum_div, ← hHlen, div_mul_eq_mul_div, le_div_iff₀ hs] at h9
      linarith
    have h10 := mul_le_mul_of_nonneg_left hRs hs.le
    have h11 : D.s n * (D.K n * (η * p.β / 32)) + D.K n * (D.s n * (η * p.β / 64)) =
        3 * η / 64 * (D.s n * D.K n * p.β) := by ring
    have h12 := mul_le_mul_of_nonneg_left hsK (show (0 : ℝ) ≤ 3 * η / 64 by positivity)
    linarith
  -- the endpoint term
  have hT2 : (J : ℝ) * (C * D.s n) ≤ η / 8 * D.H n := by
    have hbig' : 8 * J * C / η ≤ D.H n / D.s n := hbig
    rw [div_le_div_iff₀ hη hs] at hbig'
    linarith
  -- the increment terms
  have hT3 := svf_T3_le (D.K n) J hJ (D.len n) (D.ph n) (D.fr n) hlen0
    (fun k => by unfold fr ph; ring) hε₅0.le (by
      intro k i hki hiJ
      have h1 : |D.fr n (k + i) - p.ω (((k + i : ℕ) : ℝ) / D.K n)| ≤ ε₂ := (hfreq (k + i) hki).2
      have h2 : |D.fr n k - p.ω ((k : ℝ) / D.K n)| ≤ ε₂ := (hfreq k (by omega)).2
      have hd : dist (((k + i : ℕ) : ℝ) / D.K n) ((k : ℝ) / D.K n) ≤ ρ := by
        rw [Real.dist_eq, Nat.cast_add, add_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
        refine le_trans ?_ hJK
        exact div_le_div_of_nonneg_right (by exact_mod_cast hiJ.le) hK0.le
      have h3 := hUω _ (hmemk (k + i) hki.le) _ (hmemk k (by omega)) hd
      rw [Real.dist_eq] at h3
      have h4 : |p.ω (((k + i : ℕ) : ℝ) / D.K n) - p.ω ((k : ℝ) / D.K n)| ≤ ε₅ / 3 :=
        h3.trans (min_le_left _ _)
      calc |D.fr n (k + i) - D.fr n k|
          ≤ |D.fr n (k + i) - p.ω (((k + i : ℕ) : ℝ) / D.K n)| +
            |p.ω (((k + i : ℕ) : ℝ) / D.K n) - p.ω ((k : ℝ) / D.K n)| +
            |p.ω ((k : ℝ) / D.K n) - D.fr n k| := abs_sub_le_three' _ _ _ _
        _ ≤ ε₅ := by rw [abs_sub_comm (p.ω _) (D.fr n k)]; linarith)
  rw [← hHlen] at hT3
  have hT3' : ε₅ * J * D.H n = η / 8 * D.H n := by rw [hε₅]; field_simp
  -- the coefficient differences
  set G : ℕ → ℝ := fun k => if ordIdx D.dec (D.b n) (D.K n) k < I₀ + 2 then D.len n k else 0
    with hG
  have hG0 : ∀ k, 0 ≤ G k := fun k => by simp only [hG]; split_ifs <;> simp [hlen0]
  set Δ : ℕ → ℝ := fun k => 3 * ε₈ * (D.len n k + D.len n (k + 1)) + G k + G (k + 1) with hΔ
  have hΔ0 : ∀ k, 0 ≤ Δ k := fun k => by
    simp only [hΔ]; have := hG0 k; have := hG0 (k + 1); have := hlen0 k; have := hlen0 (k + 1)
    positivity
  have hΔk : ∀ k, k + 1 < D.K n → ‖D.cf n (k + 1) - D.cf n k‖ ≤ Δ k := by
    intro k hk
    have hii := ordIdx_succ D.dec (b := D.b n) hk
    by_cases hbad : ordIdx D.dec (D.b n) (D.K n) k < I₀ + 1 ∨
        ordIdx D.dec (D.b n) (D.K n) (k + 1) < I₀ + 1
    · have hG1 : G k = D.len n k := by
        simp only [hG]; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      have hG2 : G (k + 1) = D.len n (k + 1) := by
        simp only [hG]; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      calc ‖D.cf n (k + 1) - D.cf n k‖ ≤ ‖D.cf n (k + 1)‖ + ‖D.cf n k‖ := norm_sub_le _ _
        _ ≤ D.len n (k + 1) + D.len n k := add_le_add (norm_cf_le hob n _) (norm_cf_le hob n _)
        _ ≤ Δ k := by
            simp only [hΔ]; rw [hG1, hG2]
            have : 0 ≤ 3 * ε₈ * (D.len n k + D.len n (k + 1)) := by
              have := hlen0 k; have := hlen0 (k + 1); positivity
            linarith
    · push Not at hbad
      obtain ⟨hlc, hΦc⟩ := pair_close (l := fun j => ((Q.tileW j v).length : ℝ))
        (Φ := fun j => fourierMean (Q.tileW j v)) hlI hΦI hl0 hε₈0.le hii (by omega) (by omega)
      have hy1 : |D.t n * D.len n k / D.pc n k - p.ω ((k : ℝ) / D.K n)| ≤ ε₂ :=
        (hfreq k (by omega)).1
      have hy2 : |D.t n * D.len n (k + 1) / D.pc n (k + 1) - p.ω (((k + 1 : ℕ) : ℝ) / D.K n)| ≤ ε₂ :=
        (hfreq (k + 1) hk).1
      have hd : dist (((k + 1 : ℕ) : ℝ) / D.K n) ((k : ℝ) / D.K n) ≤ ρ := by
        rw [Real.dist_eq, Nat.cast_add, add_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
        refine le_trans ?_ hJK
        exact div_le_div_of_nonneg_right (by exact_mod_cast hJ1) hK0.le
      have h3 := hUω _ (hmemk (k + 1) hk.le) _ (hmemk k (by omega)) hd
      rw [Real.dist_eq] at h3
      have h4 : |p.ω (((k + 1 : ℕ) : ℝ) / D.K n) - p.ω ((k : ℝ) / D.K n)| ≤ ε₈ / 3 :=
        h3.trans (min_le_right _ _)
      set y1 := D.t n * D.len n k / D.pc n k with hy1def
      set y2 := D.t n * D.len n (k + 1) / D.pc n (k + 1) with hy2def
      have hy21 : |y2 - y1| ≤ ε₈ := by
        calc |y2 - y1| ≤ |y2 - p.ω (((k + 1 : ℕ) : ℝ) / D.K n)| +
              |p.ω (((k + 1 : ℕ) : ℝ) / D.K n) - p.ω ((k : ℝ) / D.K n)| +
              |p.ω ((k : ℝ) / D.K n) - y1| := abs_sub_le_three' _ _ _ _
          _ ≤ ε₈ := by rw [abs_sub_comm (p.ω _) y1]; linarith
      have hy2b : |y2| ≤ Wm + 1 := by
        have h5 := hWm _ (hmemk (k + 1) hk.le)
        rw [Real.norm_eq_abs] at h5
        have h6 : |y2| ≤ |p.ω (((k + 1 : ℕ) : ℝ) / D.K n)| +
            |y2 - p.ω (((k + 1 : ℕ) : ℝ) / D.K n)| := by
          have := abs_add_le (p.ω (((k + 1 : ℕ) : ℝ) / D.K n)) (y2 - p.ω (((k + 1 : ℕ) : ℝ) / D.K n))
          rwa [add_sub_cancel] at this
        linarith
      -- the expansion
      set Φ := fourierMean (D.pw n k) with hΦ
      set Φ' := fourierMean (D.pw n (k + 1)) with hΦ'
      have hl1 : ((D.len n k : ℝ) : ℂ) = ((D.pw n k).length : ℂ) := Complex.ofReal_natCast _
      have hl2 : ((D.len n (k + 1) : ℝ) : ℂ) = ((D.pw n (k + 1)).length : ℂ) :=
        Complex.ofReal_natCast _
      have hexp : D.cf n (k + 1) - D.cf n k =
          (((D.len n (k + 1) - D.len n k : ℝ)) : ℂ) * Φ' y2 + ((D.len n k : ℝ) : ℂ) * (Φ' y2 - Φ y2) +
            ((D.len n k : ℝ) : ℂ) * (Φ y2 - Φ y1) := by
        unfold cf
        rw [← hl1, ← hl2]
        push_cast
        ring
      rw [hexp]
      have hΦ'1 : ‖Φ' y2‖ ≤ 1 :=
        norm_fourierMean_le_one (Q.mem_tileW_norm_le hob _ v) y2
      have hΦd : ‖Φ' y2 - Φ y2‖ ≤ ε₈ := hΦc y2 hy2b
      have hΦl : ‖Φ y2 - Φ y1‖ ≤ |y2 - y1| :=
        norm_fourierMean_sub_le (Q.mem_tileW_norm_le hob _ v) y2 y1
      have hlc' : |D.len n (k + 1) - D.len n k| ≤ ε₈ * (D.len n k + D.len n (k + 1)) := hlc
      calc ‖(((D.len n (k + 1) - D.len n k : ℝ)) : ℂ) * Φ' y2 +
            ((D.len n k : ℝ) : ℂ) * (Φ' y2 - Φ y2) + ((D.len n k : ℝ) : ℂ) * (Φ y2 - Φ y1)‖
          ≤ ‖(((D.len n (k + 1) - D.len n k : ℝ)) : ℂ) * Φ' y2‖ +
            ‖((D.len n k : ℝ) : ℂ) * (Φ' y2 - Φ y2)‖ + ‖((D.len n k : ℝ) : ℂ) * (Φ y2 - Φ y1)‖ :=
            norm_add₃_le
        _ ≤ |D.len n (k + 1) - D.len n k| * 1 + D.len n k * ε₈ + D.len n k * ε₈ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hlen0 k)]
            refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hΦ'1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hΦd (hlen0 k)))
              (mul_le_mul_of_nonneg_left (hΦl.trans hy21) (hlen0 k))
        _ ≤ Δ k := by
            simp only [hΔ]
            have := hG0 k; have := hG0 (k + 1)
            have := mul_nonneg hε₈0.le (hlen0 (k + 1))
            linarith
  have hT4 := svf_T4_le (D.K n) J hJ (D.cf n) Δ hΔ0 hΔk
  have hΔsum : ∑ k ∈ range (D.K n - 1), Δ k ≤ 6 * ε₈ * D.H n + 2 * ((I₀ + 2) * MI) := by
    have hs1 : ∑ k ∈ range (D.K n - 1), D.len n k ≤ D.H n := by
      rw [hHlen]; exact ord_sum_shift_le (i := 0) hlen0 fun k hk => by omega
    have hs2 : ∑ k ∈ range (D.K n - 1), D.len n (k + 1) ≤ D.H n := by
      rw [hHlen]; exact ord_sum_shift_le (i := 1) hlen0 fun k hk => by omega
    have hGs : ∑ k ∈ range (D.K n), G k ≤ (I₀ + 2) * MI := by
      have := sum_ite_idx_lt_le (fun i => ((Q.tileW i v).length : ℝ)) hl0 D.dec (D.b n) (D.K n)
        (I₀ + 2)
      push_cast at this
      exact this
    have hG1 : ∑ k ∈ range (D.K n - 1), G k ≤ (I₀ + 2) * MI :=
      (ord_sum_shift_le (i := 0) hG0 fun k hk => by omega).trans hGs
    have hG2 : ∑ k ∈ range (D.K n - 1), G (k + 1) ≤ (I₀ + 2) * MI :=
      (ord_sum_shift_le (i := 1) hG0 fun k hk => by omega).trans hGs
    simp only [hΔ]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib]
    have := mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (show (0 : ℝ) ≤ 3 * ε₈ by positivity)
    linarith
  have hT4' : (J : ℝ) * ∑ k ∈ range (D.K n - 1), Δ k ≤ η / 8 * D.H n := by
    have h1 := mul_le_mul_of_nonneg_left hΔsum hJ0.le
    have h2 : 32 * J * ((I₀ + 2) * MI) ≤ η * D.H n := by
      rw [div_le_iff₀ hη] at hHbig; linarith
    have h3 : (J : ℝ) * (6 * ε₈ * D.H n) ≤ η / 16 * D.H n := by
      have : 6 * (ε₈ * J) ≤ η / 16 := by linarith
      have := mul_le_mul_of_nonneg_right this hH0
      linarith
    linarith
  -- assembly
  have hsplit : ∑ k ∈ range (D.K n - J), ∑ j ∈ range J, (D.len n (k + j) *
      |D.ph n (k + j) - D.ph n k - j * D.fr n k| + ‖D.cf n (k + j) - D.cf n k‖) / J =
      ∑ k ∈ range (D.K n - J), ∑ j ∈ range J, D.len n (k + j) *
        |D.ph n (k + j) - D.ph n k - j * D.fr n k| / J +
      ∑ k ∈ range (D.K n - J), ∑ j ∈ range J, ‖D.cf n (k + j) - D.cf n k‖ / J := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [add_div]
  rw [hsplit] at hsvf
  calc ‖D.S n‖ ≤ ‖∑ k ∈ range (D.K n), exp ((D.ph n k : ℂ) * I) * D.cf n k‖ +
        ‖D.S n - ∑ k ∈ range (D.K n), exp ((D.ph n k : ℂ) * I) * D.cf n k‖ := norm_le_insert' _ _
    _ ≤ η * D.H n := by
        have := mul_nonneg hη.le hH0
        linarith

end OrdSeq

end

end GelfondSarnak.Morphic
