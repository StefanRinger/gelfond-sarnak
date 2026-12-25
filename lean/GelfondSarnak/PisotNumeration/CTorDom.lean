import GelfondSarnak.PisotNumeration.CTorFourier
import GelfondSarnak.PisotNumeration.CAlgPow

/-!
# Domination of combined rows (proof of `c:separated-trials`)

"Move every frequency to level `R`. A nonzero combined row is `∑ k_h A^{R−h}`. Applying `ξ`, the
term at the smallest occupied `h` dominates the rest if the gap `G` satisfies
`β^{−G}/(1 − β^{−G}) max_{0<|k|≤B} |ξ(k)| < ½ min_{0<|k|≤B} |ξ(k)|`."

* `ctorTor_dom_real`: the real lacunary-sum lemma behind this;
* `ctorTor_dom_V`: for rows of size `≤ B` at depths `e_j` with gaps `≥ G₀(B)`,
  `∑_j κ_j A^{e_j} = 0` forces all `κ_j = 0` (via `ξ(kA^e) = β^e ξ(k)`, `c:trace-dual`);
* `ctorTor_dom_Vm`: the same on `V^m` for the diagonal action, independently in each coordinate;
* `ctorTor_growth_V`, `ctorTor_growth_Vm`: `‖k A^e‖ ≤ C β^e ‖k‖`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus Matrix

theorem ctorTor_partial_bound {r M : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hM : 0 ≤ M) {N : ℕ}
    (b x : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hgap : ∀ n, n + 1 < N → b n ≤ r * b (n + 1))
    (hx : ∀ n, |x n| ≤ M) :
    ∀ n, n < N → |∑ j ∈ Finset.range (n + 1), b j * x j| ≤ M * b n / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  intro n
  induction n with
  | zero =>
    intro _
    simp only [zero_add, Finset.sum_range_one]
    rw [abs_mul, abs_of_pos (hb 0), le_div_iff₀ h1r]
    have h0 := mul_le_mul (mul_le_mul_of_nonneg_left (hx 0) (hb 0).le)
      (show 1 - r ≤ 1 by linarith) h1r.le (mul_nonneg (hb 0).le hM)
    linarith
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ]
    refine (abs_add_le _ _).trans ?_
    have h1 := ih (by omega)
    have h2 : |b (n + 1) * x (n + 1)| ≤ M * b (n + 1) := by
      rw [abs_mul, abs_of_pos (hb _)]; nlinarith [hx (n + 1), hb (n + 1)]
    have h3 : M * b n / (1 - r) ≤ M * (r * b (n + 1)) / (1 - r) := by
      gcongr; exact hgap n hn
    have e : M * (r * b (n + 1)) / (1 - r) + M * b (n + 1) = M * b (n + 1) / (1 - r) := by
      field_simp; ring
    linarith

/-- The lacunary-sum lemma: if the coefficients `b_n` grow by a factor `≥ 1/r` and the nonzero
`x_n` are bounded below by `μ` and above by `M` with `Mr < μ(1 − r)`, then `∑ b_n x_n = 0`
forces all `x_n = 0`. -/
theorem ctorTor_dom_real {r μ M : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hμM : M * r < μ * (1 - r))
    {N : ℕ} (b x : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hgap : ∀ n, n + 1 < N → b n ≤ r * b (n + 1))
    (hx : ∀ n, |x n| ≤ M) (hμ : ∀ n, x n ≠ 0 → μ ≤ |x n|)
    (hsum : ∑ n ∈ Finset.range N, b n * x n = 0) : ∀ n, n < N → x n = 0 := by
  classical
  have hM : 0 ≤ M := (abs_nonneg _).trans (hx 0)
  have h1r : 0 < 1 - r := by linarith
  by_contra hne
  push Not at hne
  set T := (Finset.range N).filter fun n => x n ≠ 0 with hT
  have hTne : T.Nonempty := by
    obtain ⟨n, hn, hxn⟩ := hne
    exact ⟨n, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, hxn⟩⟩
  set n₀ := T.max' hTne
  have hn₀ := Finset.mem_filter.1 (T.max'_mem hTne)
  have hn₀N : n₀ < N := Finset.mem_range.1 hn₀.1
  have hzero : ∀ n, n₀ < n → n < N → x n = 0 := by
    intro n h1 h2
    by_contra hxn
    have := T.le_max' n (Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, hxn⟩)
    omega
  have hsplit : ∑ n ∈ Finset.range N, b n * x n = ∑ n ∈ Finset.range (n₀ + 1), b n * x n := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun n hn hn' => ?_
    rw [hzero n (by simp at hn'; omega) (Finset.mem_range.1 hn), mul_zero]
  rw [hsplit, Finset.sum_range_succ] at hsum
  have hlow : b n₀ * μ ≤ |b n₀ * x n₀| := by
    rw [abs_mul, abs_of_pos (hb _)]
    exact mul_le_mul_of_nonneg_left (hμ _ hn₀.2) (hb _).le
  have hrest : |∑ j ∈ Finset.range n₀, b j * x j| ≤ M * r * b n₀ / (1 - r) := by
    rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
    · rw [h0, Finset.sum_range_zero, abs_zero]
      exact div_nonneg (mul_nonneg (mul_nonneg hM hr0) (hb _).le) h1r.le
    · obtain ⟨m, hm⟩ : ∃ m, n₀ = m + 1 := ⟨n₀ - 1, by omega⟩
      have key : Finset.range n₀ = Finset.range (m + 1) := by rw [hm]
      rw [key]
      have := ctorTor_partial_bound hr0 hr1 hM b x hb hgap hx m (by omega)
      refine this.trans ?_
      have hg := hgap m (by omega)
      rw [← hm] at hg
      have : M * b m / (1 - r) ≤ M * (r * b n₀) / (1 - r) := by gcongr
      linarith [show M * (r * b n₀) / (1 - r) = M * r * b n₀ / (1 - r) by ring]
  have hpos : 0 < b n₀ * μ - M * r * b n₀ / (1 - r) := by
    have : M * r * b n₀ / (1 - r) < b n₀ * μ := by
      rw [div_lt_iff₀ h1r]
      nlinarith [hb n₀]
    linarith
  have : |b n₀ * x n₀| ≤ |∑ j ∈ Finset.range n₀, b j * x j| := by
    have h := congrArg abs (eq_neg_of_add_eq_zero_left hsum)
    rw [abs_neg] at h
    rw [h]
  linarith

/-! ### Rows on `V` -/

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem ctorTor_xiF_sum {α : Type*} (s : Finset α) (K : α → Fin (dimP β) → ℤ) :
    xiF β (∑ j ∈ s, K j) = ∑ j ∈ s, xiF β (K j) := by
  unfold xiF
  simp only [Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Depths with gaps `≥ G` grow linearly: `e_n ≥ e_0 + G n`. -/
theorem ctorTor_gap_linear {L G : ℕ} (e : Fin L → ℕ) (hgap : ∀ i j : Fin L, i < j → e i + G ≤ e j) :
    ∀ (n : ℕ) (hn : n < L), G * n ≤ e ⟨n, hn⟩ := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := hgap ⟨n, by omega⟩ ⟨n + 1, hn⟩ (by simp [Fin.lt_def])
    rw [Nat.mul_succ]
    omega

/-- Paper: c:separated-trials (proof, first paragraph). Rows of size `≤ B` at depths with
gaps `≥ G₀(B)`: `∑_j κ_j A^{e_j} = 0` forces all `κ_j = 0`. -/
theorem ctorTor_dom_V (hP : IsPisot β) (B : ℕ) : ∃ G₀ : ℕ, ∀ G : ℕ, G₀ ≤ G →
    ∀ (L : ℕ) (κ : Fin L → Fin (dimP β) → ℤ) (e : Fin L → ℕ), (∀ j i, |κ j i| ≤ B) →
      (∀ i j : Fin L, i < j → e i + G ≤ e j) →
      ∑ j, vecMul (κ j) (calgA β ^ e j) = 0 → ∀ j, κ j = 0 := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨μ, Mx, hμ, hMx, hb⟩ := exists_xiF_bounds (β := β) B
  set ε : ℝ := min (1 / 2) (μ / (2 * (Mx + 1))) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨G₀, hG₀⟩ := exists_pow_lt_of_lt_one hε0 (inv_lt_one_of_one_lt₀ hβ)
  refine ⟨G₀, fun G hG L κ e hκ hgap hsum => ?_⟩
  set r : ℝ := β⁻¹ ^ G with hr
  have hr0 : 0 ≤ r := by positivity
  have hrG : r ≤ β⁻¹ ^ G₀ :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hβ.le) hG
  have hrε : r < ε := hrG.trans_lt hG₀
  have hr1 : r < 1 := hrε.trans_le ((min_le_left _ _).trans (by norm_num))
  have hμM : Mx * r < μ * (1 - r) := by
    have h1 : r ≤ μ / (2 * (Mx + 1)) := hrε.le.trans (min_le_right _ _)
    have h2 : r ≤ 1 / 2 := hrε.le.trans (min_le_left _ _)
    have h3 : Mx * r ≤ Mx * (μ / (2 * (Mx + 1))) := mul_le_mul_of_nonneg_left h1 hMx
    have h4 : Mx * (μ / (2 * (Mx + 1))) < μ / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  set κ' : ℕ → Fin (dimP β) → ℤ := fun n => if h : n < L then κ ⟨n, h⟩ else 0 with hκ'
  set e' : ℕ → ℕ := fun n => if h : n < L then e ⟨n, h⟩ else 0 with he'
  have hreal := ctorTor_dom_real hr0 hr1 hμM (N := L) (fun n => β ^ e' n)
    (fun n => xiF β (κ' n)) (fun n => pow_pos hβ0 _)
    (fun n hn => by
      simp only [he', dif_pos (show n < L by omega), dif_pos hn]
      have hg := hgap ⟨n, by omega⟩ ⟨n + 1, hn⟩ (by simp [Fin.lt_def])
      rw [hr, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hβ0 _), ← pow_add]
      exact pow_le_pow_right₀ hβ.le (by omega))
    (fun n => by
      by_cases h : n < L
      · simp only [hκ', dif_pos h]; exact (hb _ (hκ _)).1
      · simp only [hκ', dif_neg h]; simpa [xiF] using hMx)
    (fun n hn => by
      by_cases h : n < L
      · simp only [hκ', dif_pos h] at hn ⊢
        exact (hb _ (hκ _)).2 fun h0 => hn (by rw [h0]; simp [xiF])
      · simp only [hκ', dif_neg h] at hn; simp [xiF] at hn)
    (by
      have h := congrArg (xiF β) hsum
      rw [ctorTor_xiF_sum] at h
      simp_rw [calg_xiF_vecMul_pow] at h
      have h0 : xiF β (0 : Fin (dimP β) → ℤ) = 0 := by simp [xiF]
      rw [h0] at h
      rw [← h, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hκ', he', j.2])
  intro j
  have := hreal j j.2
  simp only [hκ', dif_pos j.2] at this
  by_contra hj
  exact xiF_ne_zero hj this

/-- `‖k A^e‖ ≤ C β^e ‖k‖` entrywise. -/
theorem ctorTor_growth_V (hP : IsPisot β) : ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (k : Fin (dimP β) → ℤ)
    (B : ℝ), (∀ j, |(k j : ℝ)| ≤ B) → ∀ i, |((vecMul k (calgA β ^ e)) i : ℝ)| ≤ C * β ^ e * B := by
  obtain ⟨C₁, hC₁, hC⟩ := calgA_pow_entry_le hP
  refine ⟨dimP β * C₁ + 1, by positivity, fun e k B hk i => ?_⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hk ⟨0, by rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)⟩)
  have hβe : 0 ≤ β ^ e := pow_nonneg (by linarith [hP.2.1]) _
  simp only [vecMul, dotProduct]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ j ∈ (Finset.univ : Finset (Fin (dimP β))),
      |(k j : ℝ) * ((calgA β ^ e) j i : ℝ)| ≤ B * (C₁ * β ^ e) := fun j _ => by
    rw [abs_mul]; exact mul_le_mul (hk j) (hC e j i).1 (abs_nonneg _) hB
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_nonneg hβe hB, mul_nonneg (mul_nonneg hβe hB) hC₁.le]

/-! ### Rows on `V^m` -/

/-- The row of the `a`-th point. -/
def ctorRowAt {m : ℕ} (K : Fin m × Fin (dimP β) → ℤ) (a : Fin m) : Fin (dimP β) → ℤ :=
  fun i => K (a, i)

theorem ctorTor_vecMul_Am {m : ℕ} (K : Fin m × Fin (dimP β) → ℤ) (a : Fin m) :
    ctorRowAt (vecMul K (ctorAm β m)) a = vecMul (ctorRowAt K a) (calgA β) := by
  classical
  funext i
  simp only [ctorRowAt, vecMul, dotProduct, ctorAm, Fintype.sum_prod_type, mul_ite, mul_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem ctorTor_vecMul_Am_pow {m : ℕ} (K : Fin m × Fin (dimP β) → ℤ) (a : Fin m) (e : ℕ) :
    ctorRowAt (vecMul K (ctorAm β m ^ e)) a = vecMul (ctorRowAt K a) (calgA β ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← vecMul_vecMul, ctorTor_vecMul_Am, ih, pow_succ, vecMul_vecMul]

theorem ctorTor_rowAt_sum {m : ℕ} {α : Type*} (s : Finset α) (K : α → Fin m × Fin (dimP β) → ℤ)
    (a : Fin m) : ctorRowAt (∑ j ∈ s, K j) a = ∑ j ∈ s, ctorRowAt (K j) a := by
  funext i; simp [ctorRowAt, Finset.sum_apply]

theorem ctorTor_dom_Vm (hP : IsPisot β) (m B : ℕ) : ∃ G₀ : ℕ, ∀ G : ℕ, G₀ ≤ G →
    ∀ (L : ℕ) (κ : Fin L → Fin m × Fin (dimP β) → ℤ) (e : Fin L → ℕ), (∀ j p, |κ j p| ≤ B) →
      (∀ i j : Fin L, i < j → e i + G ≤ e j) →
      ∑ j, vecMul (κ j) (ctorAm β m ^ e j) = 0 → ∀ j, κ j = 0 := by
  obtain ⟨G₀, hG₀⟩ := ctorTor_dom_V hP B
  refine ⟨G₀, fun G hG L κ e hκ hgap hsum j => ?_⟩
  funext p
  have ha := hG₀ G hG L (fun j => ctorRowAt (κ j) p.1) e (fun j i => hκ j _) hgap (by
    have := congrArg (fun K => ctorRowAt K p.1) hsum
    simp only [ctorTor_rowAt_sum, ctorTor_vecMul_Am_pow] at this
    rw [this]; funext i; simp [ctorRowAt]) j
  have := congrFun ha p.2
  simpa [ctorRowAt] using this

theorem ctorTor_growth_Vm (hP : IsPisot β) (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℕ) (k : Fin m × Fin (dimP β) → ℤ) (B : ℝ), (∀ p, |(k p : ℝ)| ≤ B) →
      ∀ p, |((vecMul k (ctorAm β m ^ e)) p : ℝ)| ≤ C * β ^ e * B := by
  obtain ⟨C, hC, h⟩ := ctorTor_growth_V hP
  refine ⟨C, hC, fun e k B hk p => ?_⟩
  have := congrFun (ctorTor_vecMul_Am_pow k p.1 e) p.2
  simp only [ctorRowAt] at this
  rw [this]
  exact h e _ B (fun i => hk _) p.2

end GelfondSarnak.PisotNumeration
