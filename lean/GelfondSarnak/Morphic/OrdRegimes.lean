import GelfondSarnak.Morphic.OrdLists

/-!
# Ordered lists: sequences of placements, and the cases `L = 0` and `L = ∞`

Paper, Appendix E, proof of Lemma `d:ordered-lists`. A sequence of placed ordered lists
(`OrdSeq`) consists of scale data `N, t`, a direction, first indices `b`, numbers of pieces `K`
and admissible starts `A`, with `H/s → ∞`. With `e = b + K - 1` the largest index:

* `e^d/s → 0` (case `L = 0`, which contains the case `d = 0`): "all pieces have length `o(s)`.
  Replacing their letters by their piece means costs at most `2∑ l_i²/(δs) = o(H)` … Replace
  these means by their common limit, discarding finitely many small indices; then apply
  (`d:phase-derivative`) to the whole interval" (`OrdSeq.tendsto_short`);
* `e^d/s → ∞` (case `L = ∞`): "indices `i ≥ ξb` have `l_i/s → ∞` uniformly for fixed `ξ > 0`.
  The hypothesis applies there. The lower indices total `O(ξ^{d+1}b^{d+1}+1)`; if present,
  `K ≥ b/2`, so their relative cost is `O(ξ^{d+1})+o(1)`" (`OrdSeq.tendsto_long`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-! ### The counting estimate of the case `L = ∞` -/

/-- The pieces shorter than `Rs` carry at most `2^{d+5} ξ` of the total length. -/
theorem low_mass_le {l : ℕ → ℝ} (hl : ∀ i, 0 ≤ l i) {κ ε ξ Rs : ℝ} {d e b K : ℕ}
    (hK : b + K = e + 1) (he : 1 ≤ e) (hκ : 0 < κ) (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 2)
    (hε : ε ≤ κ * ξ ^ d / 4)
    (hU : ∀ i ≤ e, |l i / (e : ℝ) ^ d - κ * ((i : ℝ) / e) ^ d| ≤ ε)
    (heξ : 1 ≤ ξ * e) (hRs : Rs ≤ κ * ξ ^ d / 2 * (e : ℝ) ^ d) :
    ∑ i ∈ range K, (if l (b + i) < Rs then l (b + i) else 0) ≤
      2 ^ (d + 5) * ξ * ∑ i ∈ range K, l (b + i) := by
  set E : ℝ := (e : ℝ) with hE
  have hE0 : (0 : ℝ) < E := by rw [hE]; exact_mod_cast he
  have hEd : (0 : ℝ) < E ^ d := pow_pos hE0 d
  have hξd : 0 < ξ ^ d := pow_pos hξ0 d
  have hξ1 : ξ ≤ 1 := by linarith
  have hhalf : ξ ^ d ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ hξ0.le hξ d
  -- bounds from the uniform approximation
  have hUlo : ∀ i ≤ e, l i ≥ (κ * ((i : ℝ) / E) ^ d - ε) * E ^ d := by
    intro i hi
    have h := (abs_le.mp (hU i hi)).1
    have : l i / E ^ d ≥ κ * ((i : ℝ) / E) ^ d - ε := by linarith
    rwa [ge_iff_le, le_div_iff₀ hEd] at this
  have hUhi : ∀ i ≤ e, l i ≤ (κ * ((i : ℝ) / E) ^ d + ε) * E ^ d := by
    intro i hi
    have h := (abs_le.mp (hU i hi)).2
    have : l i / E ^ d ≤ κ * ((i : ℝ) / E) ^ d + ε := by linarith
    rwa [div_le_iff₀ hEd] at this
  -- short pieces have small index
  have hlow : ∀ i < K, l (b + i) < Rs → ((b + i : ℕ) : ℝ) < ξ * E := by
    intro i hi hlt
    by_contra hge
    push Not at hge
    have hbi : b + i ≤ e := by omega
    have h2 : ξ ^ d ≤ (((b + i : ℕ) : ℝ) / E) ^ d :=
      pow_le_pow_left₀ hξ0.le (by rw [le_div_iff₀ hE0]; linarith) d
    have h3 := hUlo (b + i) hbi
    have h4 : (κ * ξ ^ d - ε) * E ^ d ≤ (κ * (((b + i : ℕ) : ℝ) / E) ^ d - ε) * E ^ d :=
      mul_le_mul_of_nonneg_right (by nlinarith) hEd.le
    have h5 : 0 < κ * ξ ^ d * E ^ d := by positivity
    nlinarith
  have hsmall : ∀ i < K, ((b + i : ℕ) : ℝ) < ξ * E → l (b + i) ≤ 2 * κ * ξ ^ d * E ^ d := by
    intro i hi hlt
    have hbi : b + i ≤ e := by omega
    have h2 : (((b + i : ℕ) : ℝ) / E) ^ d ≤ ξ ^ d :=
      pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hE0]; linarith) d
    have h3 := hUhi (b + i) hbi
    have h4 : (κ * (((b + i : ℕ) : ℝ) / E) ^ d + ε) * E ^ d ≤ (κ * ξ ^ d + ε) * E ^ d :=
      mul_le_mul_of_nonneg_right (by nlinarith) hEd.le
    have h5 : ε * E ^ d ≤ κ * ξ ^ d / 4 * E ^ d := mul_le_mul_of_nonneg_right hε hEd.le
    have h6 : (κ * ξ ^ d + ε) * E ^ d = κ * ξ ^ d * E ^ d + ε * E ^ d := by ring
    have h7 : 0 ≤ κ * ξ ^ d * E ^ d := by positivity
    linarith
  -- the short mass
  set F := (range K).filter fun i => ((b + i : ℕ) : ℝ) < ξ * E with hF
  have hT : ∑ i ∈ range K, (if l (b + i) < Rs then l (b + i) else 0) ≤
      F.card * (2 * κ * ξ ^ d * E ^ d) := by
    have : ∑ i ∈ range K, (if l (b + i) < Rs then l (b + i) else 0) ≤
        ∑ i ∈ range K, (if ((b + i : ℕ) : ℝ) < ξ * E then 2 * κ * ξ ^ d * E ^ d else 0) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      by_cases h : l (b + i) < Rs
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
          ite_eq_left_of_eq_true _ _ (eq_true (hlow i hi' h))]
        exact hsmall i hi' (hlow i hi' h)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        split_ifs <;> positivity
    refine this.trans (le_of_eq ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases hFe : F = ∅
  · have : ∑ i ∈ range K, (if l (b + i) < Rs then l (b + i) else 0) ≤ 0 := by
      rw [hFe] at hT; simpa using hT
    refine this.trans ?_
    have := sum_nonneg fun i (_ : i ∈ range K) => hl (b + i)
    positivity
  obtain ⟨i₀, hi₀⟩ := nonempty_iff_ne_empty.mpr hFe
  have hi₀' := (mem_filter.mp hi₀)
  have hb : (b : ℝ) < ξ * E := by
    have : (b : ℝ) ≤ ((b + i₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right b i₀
    linarith [hi₀'.2]
  -- the number of short pieces
  have hcard : (F.card : ℝ) ≤ 2 * ξ * E := by
    have hsub : F ⊆ range ⌈ξ * E⌉₊ := by
      intro i hi
      have h := (mem_filter.mp hi).2
      rw [mem_range]
      have : (i : ℝ) < ⌈ξ * E⌉₊ := by
        have : (i : ℝ) ≤ ((b + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left i b
        linarith [Nat.le_ceil (ξ * E)]
      exact_mod_cast this
    have h1 : (F.card : ℝ) ≤ ⌈ξ * E⌉₊ := by
      have := card_le_card hsub
      rw [card_range] at this
      exact_mod_cast this
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ ξ * E by positivity)
    linarith
  -- the total length
  have hKE : E / 2 ≤ (K : ℝ) := by
    have : ((b + K : ℕ) : ℝ) = ((e + 1 : ℕ) : ℝ) := by rw [hK]
    push_cast at this
    have hξE : ξ * E ≤ E / 2 := by nlinarith
    linarith
  have hH : κ * (1 / 2 : ℝ) ^ d / 8 * E * E ^ d ≤ ∑ i ∈ range K, l (b + i) := by
    have hsub : Ico (K / 2) K ⊆ range K := fun i hi => mem_range.mpr (mem_Ico.mp hi).2
    have h1 : ∑ i ∈ Ico (K / 2) K, l (b + i) ≤ ∑ i ∈ range K, l (b + i) :=
      sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hl _
    have h2 : ∀ i ∈ Ico (K / 2) K, κ * (1 / 2 : ℝ) ^ d / 2 * E ^ d ≤ l (b + i) := by
      intro i hi
      have hi' := mem_Ico.mp hi
      have hbi : b + i ≤ e := by omega
      have h2i : e ≤ 2 * (b + i) := by omega
      have hr : (1 / 2 : ℝ) ≤ ((b + i : ℕ) : ℝ) / E := by
        rw [le_div_iff₀ hE0, hE]
        have : (e : ℝ) ≤ 2 * ((b + i : ℕ) : ℝ) := by exact_mod_cast h2i
        linarith
      have h3 : (1 / 2 : ℝ) ^ d ≤ (((b + i : ℕ) : ℝ) / E) ^ d := pow_le_pow_left₀ (by norm_num) hr d
      have h4 := hUlo (b + i) hbi
      have h5 : ε ≤ κ * (1 / 2 : ℝ) ^ d / 4 := by nlinarith
      have h6 : κ * (1 / 2 : ℝ) ^ d / 2 * E ^ d ≤
          (κ * (((b + i : ℕ) : ℝ) / E) ^ d - ε) * E ^ d :=
        mul_le_mul_of_nonneg_right (by nlinarith) hEd.le
      linarith
    have h3 : ((Ico (K / 2) K).card : ℝ) * (κ * (1 / 2 : ℝ) ^ d / 2 * E ^ d) ≤
        ∑ i ∈ Ico (K / 2) K, l (b + i) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum h2
    have h4 : E / 4 ≤ ((Ico (K / 2) K).card : ℝ) := by
      rw [Nat.card_Ico]
      have h5 : K ≤ 2 * (K - K / 2) := by omega
      have h6 : (K : ℝ) ≤ 2 * ((K - K / 2 : ℕ) : ℝ) := by exact_mod_cast h5
      linarith
    have h7 : 0 ≤ κ * (1 / 2 : ℝ) ^ d / 2 * E ^ d := by positivity
    have h8 : E / 4 * (κ * (1 / 2 : ℝ) ^ d / 2 * E ^ d) ≤
        ((Ico (K / 2) K).card : ℝ) * (κ * (1 / 2 : ℝ) ^ d / 2 * E ^ d) :=
      mul_le_mul_of_nonneg_right h4 h7
    nlinarith
  -- comparison
  have hpow2 : (2 : ℝ) ^ (d + 5) * (1 / 2 : ℝ) ^ d = 32 := by
    rw [pow_add, mul_comm, ← mul_assoc, ← mul_pow]; norm_num
  have hξξ : ξ ^ d * ξ ≤ ξ ^ d * 1 := mul_le_mul_of_nonneg_left hξ1 hξd.le
  have hfin : F.card * (2 * κ * ξ ^ d * E ^ d) ≤ 2 ^ (d + 5) * ξ * (κ * (1 / 2 : ℝ) ^ d / 8 * E *
      E ^ d) := by
    have h1 : (F.card : ℝ) * (2 * κ * ξ ^ d * E ^ d) ≤ (2 * ξ * E) * (2 * κ * ξ ^ d * E ^ d) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h2 : 2 ^ (d + 5) * ξ * (κ * (1 / 2 : ℝ) ^ d / 8 * E * E ^ d) =
        4 * ξ * κ * E * E ^ d * ((2 : ℝ) ^ (d + 5) * (1 / 2 : ℝ) ^ d / 32) := by ring
    rw [h2, hpow2, div_self (by norm_num : (32 : ℝ) ≠ 0), mul_one]
    have h3 : (2 * ξ * E) * (2 * κ * ξ ^ d * E ^ d) = 4 * ξ * κ * E * E ^ d * ξ ^ d := by ring
    have h4 : 0 ≤ 4 * ξ * κ * E * E ^ d := by positivity
    have h5 : ξ ^ d ≤ 1 := pow_le_one₀ hξ0.le hξ1
    nlinarith
  calc ∑ i ∈ range K, (if l (b + i) < Rs then l (b + i) else 0)
      ≤ F.card * (2 * κ * ξ ^ d * E ^ d) := hT
    _ ≤ 2 ^ (d + 5) * ξ * (κ * (1 / 2 : ℝ) ^ d / 8 * E * E ^ d) := hfin
    _ ≤ 2 ^ (d + 5) * ξ * ∑ i ∈ range K, l (b + i) :=
        mul_le_mul_of_nonneg_left hH (by positivity)

theorem tendsto_nat_of_pow {e : ℕ → ℕ} {d : ℕ} (hd : d ≠ 0)
    (h : Tendsto (fun n => (e n : ℝ) ^ d) atTop atTop) : Tendsto e atTop atTop := by
  refine tendsto_atTop.2 fun M => (h.eventually_ge_atTop ((M : ℝ) ^ d)).mono fun n hn => ?_
  have := (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd).mp hn
  exact_mod_cast this

/-- The counting estimate along a sequence with `e^d/s → ∞`. -/
theorem low_mass_eventually {l : ℕ → ℝ} (hl : ∀ i, 0 ≤ l i) {d : ℕ} {κ : ℝ} (hd : 1 ≤ d)
    (hκ : 0 < κ) (hg : GrowthLim l d 1 κ) {s : ℕ → ℝ} {b K : ℕ → ℕ} (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (he : Tendsto (fun n => ((b n + K n - 1 : ℕ) : ℝ) ^ d / s n) atTop atTop)
    (hs : Tendsto s atTop atTop) (R η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∑ i ∈ range (K n), (if l (b n + i) < R * s n then l (b n + i) else 0) ≤
      η * ∑ i ∈ range (K n), l (b n + i) := by
  set ξ : ℝ := min (1 / 2) (η / 2 ^ (d + 5)) with hξ
  have hξ0 : 0 < ξ := lt_min (by norm_num) (by positivity)
  have hξ2 : ξ ≤ 1 / 2 := min_le_left _ _
  have hξη : 2 ^ (d + 5) * ξ ≤ η := by
    have := min_le_right (1 / 2 : ℝ) (η / 2 ^ (d + 5))
    rw [← hξ, le_div_iff₀ (by positivity)] at this
    linarith
  have hξd : 0 < ξ ^ d := pow_pos hξ0 d
  have hU := growthLim_uniform hd hg (κ * ξ ^ d / 4) (by positivity)
  have hpow : Tendsto (fun n => ((b n + K n - 1 : ℕ) : ℝ) ^ d) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hs
    filter_upwards [he.eventually_ge_atTop 1, hs.eventually_gt_atTop 0] with n h1 h2
    rw [le_div_iff₀ h2, one_mul] at h1
    exact h1
  have heN := tendsto_nat_of_pow (by omega) hpow
  filter_upwards [heN.eventually hU, heN.eventually_ge_atTop 1,
    heN.eventually_ge_atTop ⌈1 / ξ⌉₊, hs.eventually_gt_atTop 0,
    he.eventually_ge_atTop (2 * |R| / (κ * ξ ^ d)), hK] with n hUn he1 heξ hs0 hRs hK1
  refine (low_mass_le hl (by omega) he1 hκ hξ0 hξ2 le_rfl hUn ?_ ?_).trans
    (mul_le_mul_of_nonneg_right hξη (sum_nonneg fun i _ => hl _))
  · have h1 : (1 / ξ : ℝ) ≤ ((b n + K n - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast heξ)
    rw [div_le_iff₀ hξ0] at h1
    linarith
  · rw [le_div_iff₀ hs0, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hRs
    have : R * s n ≤ |R| * s n := mul_le_mul_of_nonneg_right (le_abs_self R) hs0.le
    nlinarith

/-! ### Sequences of placed ordered lists -/

variable {Q : MorphicPresentation}

/-- A sequence of admissibly placed ordered lists `ordList dec v (b n) (K n)` at `A n`, with
scale data `N, t` and `H/s → ∞`. -/
structure OrdSeq (Q : MorphicPresentation) (v : List Q.Letter) (δ : ℝ) where
  N : ℕ → ℕ
  t : ℕ → ℝ
  b : ℕ → ℕ
  K : ℕ → ℕ
  A : ℕ → ℝ
  dec : Bool
  scale : ScaleSeq N t
  lo : ∀ n, δ * N n ≤ A n
  hi : ∀ n, A n + (Q.ordList dec v (b n) (K n)).length ≤ N n + 1
  big : Tendsto (fun n => ((Q.ordList dec v (b n) (K n)).length : ℝ) / ((N n : ℝ) / |t n|))
    atTop atTop

namespace OrdSeq

variable {v : List Q.Letter} {δ : ℝ} (D : OrdSeq Q v δ)

/-- The total length `H`. -/
def H (n : ℕ) : ℝ := (Q.ordList D.dec v (D.b n) (D.K n)).length

/-- The scale `s = N/|t|`. -/
def s (n : ℕ) : ℝ := (D.N n : ℝ) / |D.t n|

/-- The phase sum. -/
def S (n : ℕ) : ℂ := phaseSum (D.t n) (D.A n) (Q.ordList D.dec v (D.b n) (D.K n))

/-- The largest index `e = b + K - 1`. -/
def e (n : ℕ) : ℕ := D.b n + D.K n - 1

/-- The length of the `k`-th piece. -/
def len (n k : ℕ) : ℝ := ((Q.tileW (ordIdx D.dec (D.b n) (D.K n) k) v).length : ℝ)

/-- Passing to a subsequence. -/
def comp (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) : OrdSeq Q v δ where
  N := D.N ∘ φ
  t := D.t ∘ φ
  b := D.b ∘ φ
  K := D.K ∘ φ
  A := D.A ∘ φ
  dec := D.dec
  scale := ⟨D.scale.1.comp hφ, D.scale.2.1.comp hφ, D.scale.2.2.comp hφ⟩
  lo n := D.lo (φ n)
  hi n := D.hi (φ n)
  big := D.big.comp hφ

theorem tendsto_s : Tendsto D.s atTop atTop := D.scale.tendsto_s

theorem H_eq (n : ℕ) : D.H n = ∑ i ∈ range (D.K n), ((Q.tileW (D.b n + i) v).length : ℝ) :=
  MorphicPresentation.length_ordList _ _ _ _

theorem H_eq_len (n : ℕ) : D.H n = ∑ k ∈ range (D.K n), D.len n k := by
  rw [H, MorphicPresentation.ordList, length_flatMap_range]; rfl

theorem H_nonneg (n : ℕ) : 0 ≤ D.H n := Nat.cast_nonneg _

theorem tendsto_H : Tendsto D.H atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ D.tendsto_s
  filter_upwards [D.big.eventually_ge_atTop 1, D.tendsto_s.eventually_gt_atTop 0] with n h1 h2
  have h1' : 1 ≤ D.H n / D.s n := h1
  rw [le_div_iff₀ h2, one_mul] at h1'
  exact h1'

theorem eventually_K_pos : ∀ᶠ n in atTop, 1 ≤ D.K n := by
  filter_upwards [D.tendsto_H.eventually_gt_atTop 0] with n hn
  by_contra h
  have : D.K n = 0 := by omega
  rw [H_eq, this] at hn
  simp at hn

theorem eventually_N_pos : ∀ᶠ n in atTop, (0 : ℝ) < D.N n :=
  (tendsto_natCast_atTop_atTop.comp D.scale.1).eventually_gt_atTop 0

theorem eventually_t_pos : ∀ᶠ n in atTop, 0 < |D.t n| := D.scale.2.1.eventually_gt_atTop 0

theorem A_pos (hδ : 0 < δ) {n : ℕ} (hN : (0 : ℝ) < D.N n) : 0 < D.A n :=
  lt_of_lt_of_le (by positivity) (D.lo n)

/-- `|t| s = N`. -/
theorem abs_t_mul_s {n : ℕ} (ht : 0 < |D.t n|) : |D.t n| * D.s n = D.N n := by
  unfold s; field_simp

end OrdSeq

/-- A ratio tends to zero when it is eventually at most every `η`. -/
theorem tendsto_ratio_zero {x y : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, x n ≤ η * y n) (hy : ∀ᶠ n in atTop, 0 < y n) :
    Tendsto (fun n => x n / y n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((h (ε / 2) (half_pos hε)).and hy)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hx n) h2.le), div_lt_iff₀ h2]
  nlinarith

end

end GelfondSarnak.Morphic
