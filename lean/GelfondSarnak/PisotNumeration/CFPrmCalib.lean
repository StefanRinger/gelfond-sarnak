import GelfondSarnak.PisotNumeration.CFPrmTermStatement
import Mathlib.Data.Int.CardIntervalMod

/-!
# The terminal calibration `c:terminal-calibration`

Paper, Theorem `c:finite-state-primes`, proof of (`c:terminal-calibration`):
`|∫𝒯_{U,t,w} dν_{r,M} − b_{r,M}| ≤ 3δ_{r,M}`. Given the table and failure laws on integer
intervals `[N₁, N₂)` at comparable scales (the prescribed high words of the paper), the class-`r`
mean of the cylinder on these intervals tends to `b_{r,M}` "by subtraction of prefixes at
comparable scales" (`cfprm_avg_mean`); Proposition `c:finite-state-comparison` with `P(n) = n`,
weight one, zero twist and fixed `L` makes the normalized error between the central output and
its orbit expectation tend to zero (`cfprm_lin_cmp`); on lower success the cylinder equals its
central output, and on failure the replacement costs at most two (`cfprm_avg_off`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

/-! ### Counting along a class -/

theorem cfprm_filter_iff {M : ℕ} (hM : 1 ≤ M) (r : ZMod M) (n : ℕ) :
    (n : ZMod M) = r ↔ n ≡ r.val [MOD M] := by
  have : NeZero M := ⟨by omega⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val r]
  exact ZMod.natCast_eq_natCast_iff _ _ _

theorem cfprm_count_bounds {M : ℕ} (hM : 1 ≤ M) (r : ZMod M) (N : ℕ) :
    (N : ℝ) / M - 1 ≤ progressionCount M r N ∧ (progressionCount M r N : ℝ) ≤ N / M + 1 := by
  have h := Nat.count_modEq_card (b := N) (by omega : 0 < M) r.val
  rw [Nat.count_eq_card_filter_range] at h
  have he : progressionCount M r N = N / M + if r.val % M < N % M then 1 else 0 := by
    rw [← h]
    unfold progressionCount
    congr 1
    exact Finset.filter_congr fun n _ => cfprm_filter_iff hM r n
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hq1 : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := Nat.cast_div_le
  have hq2 : (N : ℝ) / M < ((N / M : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hMr]
    have h1 := Nat.div_add_mod N M
    have h2 := Nat.mod_lt N (by omega : 0 < M)
    have h3 : (N : ℝ) = M * ((N / M : ℕ) : ℝ) + ((N % M : ℕ) : ℝ) := by exact_mod_cast h1.symm
    have h4 : ((N % M : ℕ) : ℝ) < M := by exact_mod_cast h2
    nlinarith
  rw [he]
  constructor
  · split_ifs <;> push_cast <;> linarith
  · split_ifs <;> push_cast <;> linarith

/-- Splitting a filtered sum over `[0, N₂)` at `N₁`. -/
theorem cfprm_Ico_sum {α : Type} [AddCommGroup α] (p : ℕ → Prop) [DecidablePred p] (g : ℕ → α)
    {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    ∑ v ∈ (Finset.Ico N₁ N₂).filter p, g v =
      ∑ v ∈ (Finset.range N₂).filter p, g v - ∑ v ∈ (Finset.range N₁).filter p, g v := by
  rw [eq_sub_iff_add_eq, add_comm]
  simp only [Finset.sum_filter]
  exact Finset.sum_range_add_sum_Ico _ h

theorem cfprm_Ico_card {M : ℕ} (r : ZMod M) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    ((((Finset.Ico N₁ N₂).filter (fun v : ℕ => (v : ZMod M) = r)).card : ℕ) : ℝ) =
      (progressionCount M r N₂ : ℝ) - progressionCount M r N₁ := by
  have h1 := cfprm_Ico_sum (α := ℝ) (fun v : ℕ => (v : ZMod M) = r) (fun _ => 1) h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  unfold progressionCount
  exact h1

/-- The class count on `[N₁, N₂)` is at least `(N₂ − N₁)/M − 2`. -/
theorem cfprm_Ico_card_ge {M : ℕ} (hM : 1 ≤ M) (r : ZMod M) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    ((N₂ : ℝ) - N₁) / M - 2 ≤
      ((((Finset.Ico N₁ N₂).filter (fun v : ℕ => (v : ZMod M) = r)).card : ℕ) : ℝ) := by
  rw [cfprm_Ico_card r h]
  have h1 := (cfprm_count_bounds hM r N₂).1
  have h2 := (cfprm_count_bounds hM r N₁).2
  rw [sub_div]
  linarith

/-! ### Interval means -/

theorem cfprm_avg_sub (g₁ g₂ : ℕ → ℂ) (M : ℕ) (r : ZMod M) (N₁ N₂ : ℕ) :
    cfprmAvg g₁ M r N₁ N₂ - cfprmAvg g₂ M r N₁ N₂ =
      cfprmAvg (fun v => g₁ v - g₂ v) M r N₁ N₂ := by
  unfold cfprmAvg
  rw [← sub_div, ← Finset.sum_sub_distrib]

theorem cfprm_ind_eq (E : Set ℕ) (v : ℕ) : cfprmInd E v = (cfprmIndR E v : ℂ) := by
  unfold cfprmInd cfprmIndR
  split_ifs <;> simp

theorem cfprm_indR_nonneg (E : Set ℕ) (v : ℕ) : 0 ≤ cfprmIndR E v := by
  unfold cfprmIndR; split_ifs <;> norm_num

theorem cfprm_indR_le (E : Set ℕ) (v : ℕ) : cfprmIndR E v ≤ 1 := by
  unfold cfprmIndR; split_ifs <;> norm_num

/-- A function bounded by twice the failure indicator has interval mean at most twice the failure
mean. -/
theorem cfprm_avg_off {g : ℕ → ℂ} {E : Set ℕ} (hg : ∀ v, ‖g v‖ ≤ 2 * cfprmIndR E v) (M : ℕ)
    (r : ZMod M) (N₁ N₂ : ℕ) :
    ‖cfprmAvg g M r N₁ N₂‖ ≤ 2 * ‖cfprmAvg (cfprmInd E) M r N₁ N₂‖ := by
  unfold cfprmAvg
  set s := (Finset.Ico N₁ N₂).filter (fun v : ℕ => (v : ZMod M) = r)
  have hs : (∑ v ∈ s, cfprmInd E v) = ((∑ v ∈ s, cfprmIndR E v : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun v _ => cfprm_ind_eq E v
  rw [hs, norm_div, norm_div, Complex.norm_real, Complex.norm_natCast,
    Real.norm_of_nonneg (Finset.sum_nonneg fun v _ => cfprm_indR_nonneg E v), ← mul_div_assoc]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => hg v

/-- Paper, c:finite-state-primes (proof of `c:terminal-calibration`): the class mean on an
interval at comparable scales tends to the progression mean, "by subtraction of prefixes at
comparable scales". -/
theorem cfprm_avg_mean {f : ℕ → ℂ} {M : ℕ} (hM : 1 ≤ M) {r : ZMod M} {b : ℂ}
    (hb : Tendsto (progressionMean f M r) atTop (𝓝 b)) {θ : ℝ} (hθ : 0 < θ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N₁ N₂ : ℕ, N₀ ≤ N₁ → (N₁ : ℝ) + θ * N₂ ≤ N₂ →
      ‖cfprmAvg f M r N₁ N₂ - b‖ ≤ ε := by
  intro ε hε
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set ε' := ε * θ / 8 with hε'
  have hε'0 : 0 < ε' := by positivity
  have h1 : ∀ᶠ N : ℕ in atTop, ‖progressionMean f M r N - b‖ ≤ ε' :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hb).eventually (ge_mem_nhds hε'0)
  have h2 : ∀ᶠ N : ℕ in atTop, (2 * M : ℝ) ≤ N ∧ (M : ℝ) * (8 + θ) / (3 * θ) ≤ N :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨N₀, fun N₁ N₂ hN₁ hN => ?_⟩
  have hθN : 0 ≤ θ * (N₂ : ℝ) := by positivity
  have h12 : N₁ ≤ N₂ := by exact_mod_cast (show (N₁ : ℝ) ≤ N₂ by linarith)
  -- the prefix estimates
  have hpre : ∀ N, N₀ ≤ N → ‖(∑ v ∈ (Finset.range N).filter (fun v : ℕ => (v : ZMod M) = r),
      f v) - (progressionCount M r N : ℂ) * b‖ ≤ ε' * progressionCount M r N := by
    intro N hN
    obtain ⟨hm, hN2, -⟩ := hN₀ N hN
    have hc := (cfprm_count_bounds hM r N).1
    have hcpos : (0 : ℝ) < progressionCount M r N := by
      have : (N : ℝ) / M ≥ 2 := by rw [ge_iff_le, le_div_iff₀ hMr]; linarith
      linarith
    have hc0 : (progressionCount M r N : ℂ) ≠ 0 := by
      exact_mod_cast (show progressionCount M r N ≠ 0 by
        intro h0; rw [h0] at hcpos; simp at hcpos)
    have he : (∑ v ∈ (Finset.range N).filter (fun v : ℕ => (v : ZMod M) = r), f v) -
        (progressionCount M r N : ℂ) * b =
        (progressionMean f M r N - b) * (progressionCount M r N : ℂ) := by
      unfold progressionMean
      rw [sub_mul, div_mul_cancel₀ _ hc0, mul_comm]
    rw [he, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
  have hA := hpre N₂ (hN₁.trans h12)
  have hB := hpre N₁ hN₁
  -- the counts
  have hd := cfprm_Ico_card r (M := M) h12
  have hdge := cfprm_Ico_card_ge hM r h12
  have hc2 := (cfprm_count_bounds hM r N₂).2
  have hc1 : (0 : ℝ) ≤ progressionCount M r N₁ := Nat.cast_nonneg _
  have hN2big := (hN₀ N₂ (hN₁.trans h12)).2.2
  set d : ℕ := ((Finset.Ico N₁ N₂).filter (fun v : ℕ => (v : ZMod M) = r)).card with hdd
  have hθd : θ * (progressionCount M r N₂ : ℝ) ≤ 4 * d := by
    have : (8 + θ) ≤ 3 * θ * ((N₂ : ℝ) / M) := by
      rw [div_le_iff₀ (by positivity)] at hN2big
      rw [mul_div_assoc', le_div_iff₀ hMr]; nlinarith
    have hx : ((N₂ : ℝ) - N₁) / M ≥ θ * ((N₂ : ℝ) / M) := by
      rw [ge_iff_le, mul_div_assoc', div_le_div_iff_of_pos_right hMr]; linarith
    nlinarith
  have hc2pos : (0 : ℝ) < progressionCount M r N₂ := by
    have := (cfprm_count_bounds hM r N₂).1
    have h2M := (hN₀ N₂ (hN₁.trans h12)).2.1
    have : (N₂ : ℝ) / M ≥ 2 := by rw [ge_iff_le, le_div_iff₀ hMr]; linarith
    linarith
  have hdpos : (0 : ℝ) < d := by nlinarith
  -- the estimate
  unfold cfprmAvg
  rw [← hdd, cfprm_Ico_sum _ _ h12]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hdC : (d : ℂ) = (progressionCount M r N₂ : ℂ) - progressionCount M r N₁ := by
    exact_mod_cast hd
  have hrw : (∑ v ∈ (Finset.range N₂).filter (fun v : ℕ => (v : ZMod M) = r), f v -
      ∑ v ∈ (Finset.range N₁).filter (fun v : ℕ => (v : ZMod M) = r), f v) / (d : ℂ) - b =
      (((∑ v ∈ (Finset.range N₂).filter (fun v : ℕ => (v : ZMod M) = r), f v) -
        (progressionCount M r N₂ : ℂ) * b) -
       ((∑ v ∈ (Finset.range N₁).filter (fun v : ℕ => (v : ZMod M) = r), f v) -
        (progressionCount M r N₁ : ℂ) * b)) / (d : ℂ) := by
    field_simp
    rw [hdC]; ring
  rw [hrw, norm_div, Complex.norm_natCast, div_le_iff₀ hdpos]
  refine (norm_sub_le _ _).trans ?_
  have : ε' * (progressionCount M r N₂ : ℝ) + ε' * progressionCount M r N₁ ≤ ε * d := by
    have hc12 : (progressionCount M r N₁ : ℝ) ≤ progressionCount M r N₂ := by
      have : (0 : ℝ) ≤ d := hdpos.le
      linarith
    rw [hε']
    nlinarith
  linarith

/-! ### The comparison with `P(n) = n` -/

section Comparison

variable {β : ℝ}

theorem cfprm_X_integerValued : IntegerValued (Polynomial.X : Polynomial ℚ) :=
  fun n => ⟨n, by simp⟩

theorem cfprm_intEval_X (n : ℕ) : intEval Polynomial.X n = n := by
  simp [intEval]

/-- The progression cut `[N₁, N₂ − 1]`, `v ≡ r (M)`, has the indices `v ∈ [N₁, N₂)`, `v ≡ r`. -/
theorem cfprm_cut_indices {M : ℕ} (hM : 1 ≤ M) (r : ZMod M) {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) :
    (ProgressionCut.mk (N₁ : ℝ) ((N₂ : ℝ) - 1) ((r.val : ℕ) : ℤ) M hM).indices N₂ =
      (Finset.Ico N₁ N₂).filter (fun v : ℕ => (v : ZMod M) = r) := by
  ext n
  simp only [ProgressionCut.indices, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  rw [cfprm_filter_iff hM r n, ← Int.natCast_modEq_iff]
  constructor
  · rintro ⟨⟨-, -⟩, h3, h4, h5⟩
    refine ⟨⟨by exact_mod_cast h3, ?_⟩, h5⟩
    have : (n : ℝ) + 1 ≤ N₂ := by linarith
    exact_mod_cast this
  · rintro ⟨⟨h1, h2⟩, h5⟩
    refine ⟨⟨by omega, by omega⟩, by exact_mod_cast h1, ?_, h5⟩
    have h6 : n + 1 ≤ N₂ := h2
    have : (n : ℝ) + 1 ≤ N₂ := by exact_mod_cast h6
    linarith

/-- Paper, c:finite-state-primes (proof of `c:terminal-calibration`): Proposition
`c:finite-state-comparison` with `P(n) = n`, weight one, zero twist, the class `r` and a fixed
cut `L`: on intervals at comparable scales the normalized centred error tends to zero. -/
theorem cfprm_lin_cmp (hCmp : CFCmpStatement β) (hβ : 1 < β) {c : Fld β} (hc : 0 < (c : ℝ))
    {Q : Type} [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β)
    {nτ : ℕ} (τ : Fin nτ → ℕ) {D₁ : ℕ} (hD₁ : 1 ≤ D₁) (hint : IsIntegral ℤ ((D₁ : Fld β) * c))
    (L : ℕ) (ℛ : CFCmpRule nτ Q) (hℛ : ℛ.Bounded) {M : ℕ} (hM : 1 ≤ M) (r : ZMod M)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N₁ N₂ : ℕ, N₀ ≤ N₁ → (N₁ : ℝ) + θ * N₂ ≤ N₂ →
      ‖cfprmAvg (fun v => cfcmpDiff c Fr ℛ τ D₁ L (v : ℝ)) M r N₁ N₂‖ ≤ ε := by
  intro ε hε
  obtain ⟨ζ, η, C, hζ, hη, hC⟩ := hCmp c hc Q Nm Fr Polynomial.X cfprm_X_integerValued
    (by simp) (by simp) 0 nτ τ D₁ hD₁ hint
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set K' : ℝ := 2 * M * (|C| + 1) / θ with hK'
  have hlog : Tendsto (fun N : ℕ => ζ * Real.logb β N) atTop atTop :=
    ((Real.tendsto_logb_atTop hβ).comp tendsto_natCast_atTop_atTop).const_mul_atTop hζ
  have hpow : Tendsto (fun N : ℕ => K' * (N : ℝ) ^ (-η)) atTop (𝓝 (K' * 0)) :=
    ((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop).const_mul K'
  rw [mul_zero] at hpow
  have hev : ∀ᶠ N : ℕ in atTop, ((2 : ℝ) ≤ N ∧ (8 * M / θ : ℝ) ≤ N) ∧
      (L : ℝ) ≤ ζ * Real.logb β N ∧ K' * (N : ℝ) ^ (-η) ≤ ε :=
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)).and
      ((hlog.eventually_ge_atTop _).and (hpow.eventually (ge_mem_nhds hε)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨N₀, fun N₁ N₂ hN₁ hN => ?_⟩
  have hθN : 0 ≤ θ * (N₂ : ℝ) := by positivity
  have h12 : N₁ ≤ N₂ := by exact_mod_cast (show (N₁ : ℝ) ≤ N₂ by linarith)
  obtain ⟨⟨h2, h8⟩, hL, hK⟩ := hN₀ N₂ (hN₁.trans h12)
  have h1N₁ : 1 ≤ N₁ := by
    have := (hN₀ N₁ hN₁).1.1
    exact_mod_cast (show (1 : ℝ) ≤ N₁ by linarith)
  have hb := hC (N₂ : ℝ) h2 ArithmeticWeight.unit
    (ProgressionCut.mk (N₁ : ℝ) ((N₂ : ℝ) - 1) ((r.val : ℕ) : ℤ) M hM)
    (show (1 : ℝ) ≤ (N₁ : ℝ) by exact_mod_cast h1N₁) (show (N₂ : ℝ) - 1 ≤ (N₂ : ℝ) by linarith)
    L hL 0 ℛ hℛ 0 (by simp)
  rw [Nat.floor_natCast, cfprm_cut_indices hM r h1N₁] at hb
  have hsum : ∑ n ∈ (Finset.Ico N₁ N₂).filter (fun v : ℕ => (v : ZMod M) = r),
      ((ArithmeticWeight.unit.value n : ℝ) : ℂ) * cfcmpSummand c Fr ℛ τ D₁ L Polynomial.X 0 0 n =
      ∑ n ∈ (Finset.Ico N₁ N₂).filter (fun v : ℕ => (v : ZMod M) = r),
        cfcmpDiff c Fr ℛ τ D₁ L (n : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : n ≠ 0 := by
      have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hn).1).1; omega
    simp [ArithmeticWeight.value, hn1, cfcmpSummand, cfprm_intEval_X, eR]
  rw [hsum] at hb
  have hdge := cfprm_Ico_card_ge hM r h12
  set d : ℕ := ((Finset.Ico N₁ N₂).filter (fun v : ℕ => (v : ZMod M) = r)).card with hdd
  have hN2pos : (0 : ℝ) < N₂ := by linarith
  have hdlow : θ * N₂ / (2 * M) ≤ (d : ℝ) := by
    have hx : θ * (N₂ : ℝ) / M ≤ ((N₂ : ℝ) - N₁) / M :=
      div_le_div_of_nonneg_right (by linarith) hMr.le
    have h8' : 8 ≤ θ * N₂ / M := by
      rw [div_le_iff₀ hθ] at h8
      rw [le_div_iff₀ hMr]; nlinarith
    have : θ * N₂ / (2 * M) = (θ * N₂ / M) / 2 := by field_simp
    rw [this]; linarith
  have hdpos : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hdlow
  unfold cfprmAvg
  rw [← hdd, norm_div, Complex.norm_natCast, div_le_iff₀ hdpos]
  refine hb.trans ?_
  have hrp : (N₂ : ℝ) ^ (1 - η) = N₂ * (N₂ : ℝ) ^ (-η) := by
    rw [sub_eq_add_neg, Real.rpow_add hN2pos, Real.rpow_one]
  have hp0 : 0 ≤ (N₂ : ℝ) ^ (-η) := Real.rpow_nonneg hN2pos.le _
  rw [hrp]
  calc C * (N₂ * (N₂ : ℝ) ^ (-η)) ≤ (|C| + 1) * (N₂ * (N₂ : ℝ) ^ (-η)) := by
        gcongr; linarith [le_abs_self C]
    _ = (K' * (N₂ : ℝ) ^ (-η)) * (θ * N₂ / (2 * M)) := by
        rw [hK']; field_simp
    _ ≤ ε * d := mul_le_mul hK hdlow (by positivity) hε.le

/-- Paper: c:finite-state-primes, (`c:terminal-calibration`): if the orbit expectation and the
failure indicator satisfy the table and failure laws on intervals at comparable scales, with
target `I` and failure mass `δ` (up to the factor `K`), then `|b_{r,M} − I| ≤ 3Kδ`. -/
theorem cfprm_calibration (hCmp : CFCmpStatement β) (hβ : 1 < β) {c : Fld β} (hc : 0 < (c : ℝ))
    {Q : Type} [Fintype Q] [DecidableEq Q] (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β)
    {nτ : ℕ} (τ : Fin nτ → ℕ) {D₁ : ℕ} (hD₁ : 1 ≤ D₁) (hint : IsIntegral ℤ ((D₁ : Fld β) * c))
    {f : ℕ → ℂ} (hf : ∀ v, ‖f v‖ ≤ 1) {M : ℕ} (hM : 1 ≤ M) (r : ZMod M)
    (hmean : HasProgressionMean f M r) (L : ℕ) (ℛ : CFCmpRule nτ Q) (hℛ : ℛ.Bounded)
    (E : Set ℕ) (hrep : ∀ v : ℕ, v ∉ E → f v = cfcmpF c Nm ℛ τ D₁ L (v : ℝ))
    (Iv : ℂ) (δ K : ℝ)
    (hlin : ∃ θ : ℝ, 0 < θ ∧ ∀ (N₀ : ℕ) (ε : ℝ), 0 < ε → ∃ N₁ N₂ : ℕ, N₀ ≤ N₁ ∧
      (N₁ : ℝ) + θ * N₂ ≤ N₂ ∧
      ‖cfprmAvg (fun v => cfcmpOrb c Fr ℛ τ D₁ L (v : ℝ)) M r N₁ N₂ - Iv‖ ≤ K * δ + ε ∧
      ‖cfprmAvg (cfprmInd E) M r N₁ N₂‖ ≤ K * δ + ε) :
    ‖cfprmMean f M r - Iv‖ ≤ 3 * (K * δ) := by
  obtain ⟨θ, hθ, hlin⟩ := hlin
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε5 : 0 < ε / 5 := by positivity
  obtain ⟨NA, hA⟩ := cfprm_avg_mean hM (cfprm_mean_tendsto hmean) hθ (ε / 5) hε5
  obtain ⟨NC, hCm⟩ := cfprm_lin_cmp hCmp hβ hc Nm Fr τ hD₁ hint L ℛ hℛ hM r hθ (ε / 5) hε5
  obtain ⟨N₁, N₂, hN₁, hN, hI, hE⟩ := hlin (max NA NC) (ε / 5) hε5
  have h1 := hA N₁ N₂ (le_trans (le_max_left _ _) hN₁) hN
  have h2 := hCm N₁ N₂ (le_trans (le_max_right _ _) hN₁) hN
  have hoff : ‖cfprmAvg (fun v => f v - cfcmpF c Nm ℛ τ D₁ L (v : ℝ)) M r N₁ N₂‖ ≤
      2 * ‖cfprmAvg (cfprmInd E) M r N₁ N₂‖ := by
    refine cfprm_avg_off (fun v => ?_) M r N₁ N₂
    by_cases hv : v ∈ E
    · have : cfprmIndR E v = 1 := by unfold cfprmIndR; simp [hv]
      rw [this, mul_one]
      refine (norm_sub_le _ _).trans ?_
      have h3 : ‖cfcmpF c Nm ℛ τ D₁ L (v : ℝ)‖ ≤ 1 := by unfold cfcmpF; exact hℛ _ _ _
      linarith [hf v]
    · rw [hrep v hv, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (cfprm_indR_nonneg E v)
  have e1 := cfprm_avg_sub f (fun v => cfcmpF c Nm ℛ τ D₁ L (v : ℝ)) M r N₁ N₂
  have e2 : cfprmAvg (fun v => cfcmpDiff c Fr ℛ τ D₁ L (v : ℝ)) M r N₁ N₂ =
      cfprmAvg (fun v => cfcmpF c Nm ℛ τ D₁ L (v : ℝ)) M r N₁ N₂ -
        cfprmAvg (fun v => cfcmpOrb c Fr ℛ τ D₁ L (v : ℝ)) M r N₁ N₂ :=
    (cfprm_avg_sub _ _ M r N₁ N₂).symm
  have hsplit : cfprmMean f M r - Iv =
      -(cfprmAvg f M r N₁ N₂ - cfprmMean f M r) +
      cfprmAvg (fun v => f v - cfcmpF c Nm ℛ τ D₁ L (v : ℝ)) M r N₁ N₂ +
      cfprmAvg (fun v => cfcmpDiff c Fr ℛ τ D₁ L (v : ℝ)) M r N₁ N₂ +
      (cfprmAvg (fun v => cfcmpOrb c Fr ℛ τ D₁ L (v : ℝ)) M r N₁ N₂ - Iv) := by
    rw [← e1, e2]; ring
  rw [hsplit]
  refine norm_add₄_le.trans ?_
  rw [norm_neg]
  linarith

end Comparison

end GelfondSarnak.PisotNumeration
