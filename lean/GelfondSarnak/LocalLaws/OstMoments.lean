import GelfondSarnak.LocalLaws.OstCompare

/-!
# Moments of the selected digit sum

Paper, `cllt:o-llt`, proof, Paragraph "Completion of the local law": "Put
`Y(v) = ∑_{i∈𝓘} d_i(v) − M_L`. [...] For `0 ≤ l ≤ D` the coefficient mass of `Y^l` is at most
`(CL)^D`. Thus (cllt:o-compare) gives
`E[e(jz(V)/d)Y(V)^l] = ρ̂_X(j)EY(U)^l + O(exp(−c₄(log L)^4))`."

* `ost_moment_expand`: the multinomial expansion of `(∑_{i∈I} x_i − M)^l`;
* `ost_moment_err`: the comparison of the moments from the comparison of the products;
* `ostYV`, `ostYU`: the centred selected digit sums of both samples;
* `ost_moments_compare`: the moment comparison (`c₄ = c₂/2`, from the comparison).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

/-- `(∑_{i∈I} x_i)^m` as a sum over tuples. -/
theorem ost_pow_sum_tuples (I : Finset ℕ) (x : ℕ → ℂ) (m : ℕ) :
    (∑ i ∈ I, x i) ^ m = ∑ p ∈ Fintype.piFinset (fun _ : Fin m => I), ∏ k, x (p k) := by
  rw [← Finset.prod_univ_sum (fun _ : Fin m => I) (fun _ i => x i), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The multinomial expansion of the weighted mean of `(∑_{i∈I} x_i − M)^l`. -/
theorem ost_moment_expand (S : Finset ℕ) (N : ℂ) (I : Finset ℕ) (x : ℕ → ℕ → ℝ)
    (χ : ℕ → ℂ) (M : ℝ) (l : ℕ) :
    (∑ n ∈ S, χ n * ((((∑ i ∈ I, x i n) - M) ^ l : ℝ) : ℂ)) / N =
      ∑ m ∈ range (l + 1), (((l.choose m : ℝ) * (-M) ^ (l - m) : ℝ) : ℂ) *
        ∑ p ∈ Fintype.piFinset (fun _ : Fin m => I),
          (∑ n ∈ S, χ n * ∏ k, ((x (p k) n : ℝ) : ℂ)) / N := by
  have hpt : ∀ n, χ n * ((((∑ i ∈ I, x i n) - M) ^ l : ℝ) : ℂ) =
      ∑ m ∈ range (l + 1), (((l.choose m : ℝ) * (-M) ^ (l - m) : ℝ) : ℂ) *
        ∑ p ∈ Fintype.piFinset (fun _ : Fin m => I), χ n * ∏ k, ((x (p k) n : ℝ) : ℂ) := by
    intro n
    push_cast
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ost_pow_sum_tuples I (fun i => (x i n : ℂ)) m, ← Finset.mul_sum]
    ring
  simp_rw [hpt]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  congr 1
  rw [Finset.sum_comm, Finset.sum_div]

/-- The comparison of the moments from the comparison of the products. -/
theorem ost_moment_err (S T : Finset ℕ) (N₁ N₂ : ℂ) (I : Finset ℕ) (x u : ℕ → ℕ → ℝ)
    (χ : ℕ → ℂ) (ρ : ℂ) (M : ℝ) (l : ℕ) {E : ℝ}
    (hE : ∀ m ≤ l, ∀ p : Fin m → ℕ, (∀ k, p k ∈ I) →
      ‖(∑ n ∈ S, χ n * ∏ k, ((x (p k) n : ℝ) : ℂ)) / N₁ -
          ρ * ((∑ v ∈ T, ∏ k, ((u (p k) v : ℝ) : ℂ)) / N₂)‖ ≤ E) :
    ‖(∑ n ∈ S, χ n * ((((∑ i ∈ I, x i n) - M) ^ l : ℝ) : ℂ)) / N₁ -
        ρ * ((∑ v ∈ T, ((((∑ i ∈ I, u i v) - M) ^ l : ℝ) : ℂ)) / N₂)‖ ≤
      (|M| + I.card) ^ l * E := by
  have hU := ost_moment_expand T N₂ I u (fun _ => 1) M l
  simp only [one_mul] at hU
  rw [ost_moment_expand S N₁ I x χ M l, hU, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hE0 : 0 ≤ E := by
    have := hE 0 (Nat.zero_le _) Fin.elim0 (fun k => k.elim0)
    exact (norm_nonneg _).trans this
  have hterm : ∀ m ∈ range (l + 1),
      ‖(((l.choose m : ℝ) * (-M) ^ (l - m) : ℝ) : ℂ) *
          ∑ p ∈ Fintype.piFinset (fun _ : Fin m => I),
            (∑ n ∈ S, χ n * ∏ k, ((x (p k) n : ℝ) : ℂ)) / N₁ -
        ρ * ((((l.choose m : ℝ) * (-M) ^ (l - m) : ℝ) : ℂ) *
          ∑ p ∈ Fintype.piFinset (fun _ : Fin m => I),
            (∑ v ∈ T, ∏ k, ((u (p k) v : ℝ) : ℂ)) / N₂)‖ ≤
        (I.card : ℝ) ^ m * |M| ^ (l - m) * (l.choose m : ℝ) * E := by
    intro m hm
    have hml : m ≤ l := by have := Finset.mem_range.mp hm; omega
    have heq : (((l.choose m : ℝ) * (-M) ^ (l - m) : ℝ) : ℂ) *
          ∑ p ∈ Fintype.piFinset (fun _ : Fin m => I),
            (∑ n ∈ S, χ n * ∏ k, ((x (p k) n : ℝ) : ℂ)) / N₁ -
        ρ * ((((l.choose m : ℝ) * (-M) ^ (l - m) : ℝ) : ℂ) *
          ∑ p ∈ Fintype.piFinset (fun _ : Fin m => I),
            (∑ v ∈ T, ∏ k, ((u (p k) v : ℝ) : ℂ)) / N₂) =
        (((l.choose m : ℝ) * (-M) ^ (l - m) : ℝ) : ℂ) *
          ∑ p ∈ Fintype.piFinset (fun _ : Fin m => I),
            ((∑ n ∈ S, χ n * ∏ k, ((x (p k) n : ℝ) : ℂ)) / N₁ -
              ρ * ((∑ v ∈ T, ∏ k, ((u (p k) v : ℝ) : ℂ)) / N₂)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
      Nat.abs_cast]
    have hsum : ‖∑ p ∈ Fintype.piFinset (fun _ : Fin m => I),
          ((∑ n ∈ S, χ n * ∏ k, ((x (p k) n : ℝ) : ℂ)) / N₁ -
            ρ * ((∑ v ∈ T, ∏ k, ((u (p k) v : ℝ) : ℂ)) / N₂))‖ ≤ (I.card : ℝ) ^ m * E := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ Fintype.piFinset (fun _ : Fin m => I),
            ‖(∑ n ∈ S, χ n * ∏ k, ((x (p k) n : ℝ) : ℂ)) / N₁ -
              ρ * ((∑ v ∈ T, ∏ k, ((u (p k) v : ℝ) : ℂ)) / N₂)‖
          ≤ ∑ _p ∈ Fintype.piFinset (fun _ : Fin m => I), E :=
            Finset.sum_le_sum fun p hp => hE m hml p fun k => Fintype.mem_piFinset.mp hp k
        _ = (I.card : ℝ) ^ m * E := by
            rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    calc (l.choose m : ℝ) * |M| ^ (l - m) *
          ‖∑ p ∈ Fintype.piFinset (fun _ : Fin m => I),
            ((∑ n ∈ S, χ n * ∏ k, ((x (p k) n : ℝ) : ℂ)) / N₁ -
              ρ * ((∑ v ∈ T, ∏ k, ((u (p k) v : ℝ) : ℂ)) / N₂))‖
        ≤ (l.choose m : ℝ) * |M| ^ (l - m) * ((I.card : ℝ) ^ m * E) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  rw [add_comm (|M|), add_pow, Finset.sum_mul]

/-- The cut is large for large `X`. -/
theorem ost_cut_large {a : ℕ → ℕ} {A : ℕ} (hb : Bounded a A) {s : ℕ} (hs : 1 ≤ s) (L₀ : ℕ) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → L₀ ≤ ostCut a s X := by
  obtain ⟨c₁, C₁, X₁, hc₁, hcut⟩ := ostCutOrder_holds a A hb s hs
  refine ⟨max (max X₁ 3) (Real.exp (L₀ / c₁)), le_trans (le_max_right _ _) (le_max_left _ _),
    fun X hX => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXX₁ : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX0 : 0 < X := by linarith
  obtain ⟨-, -, hL1, -⟩ := hcut X hXX₁
  have h1 : L₀ / c₁ ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]; exact le_trans (le_max_right _ _) hX
  have h2 : (L₀ : ℝ) ≤ ostCut a s X := by
    rw [div_le_iff₀ hc₁] at h1; linarith
  exact_mod_cast h2

/-- `((A+1)L)^D C e^{−c₂(log L)^4} ≤ e^{−(log L)^3}` for large `L`. -/
theorem ost_mom_asymp (A : ℕ) {C c₂ : ℝ} (hC : 0 < C) (hc₂ : 0 < c₂) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      (((A : ℝ) + 1) * L) ^ ostDm L * C * Real.exp (-(c₂ * Real.log L ^ 4)) ≤
        Real.exp (-(Real.log L ^ 3)) := by
  set M := (4 * (Real.log ((A : ℝ) + 1) + 1) + |Real.log C| + 1) / c₂
  set y₀ := max 1 M
  refine ⟨⌈Real.exp y₀⌉₊ + 1, fun L hL => ?_⟩
  have hLe : Real.exp y₀ ≤ L := by
    have := Nat.le_ceil (Real.exp y₀)
    have h2 : ((⌈Real.exp y₀⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : ⌈Real.exp y₀⌉₊ ≤ L)
    linarith
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hLe
  have hy : y₀ ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
  set y := Real.log L
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
  have hyM : M ≤ y := le_trans (le_max_right _ _) hy
  have hA1 : (1 : ℝ) ≤ (A : ℝ) + 1 := by have : (0 : ℝ) ≤ A := Nat.cast_nonneg _; linarith
  have hlA : 0 ≤ Real.log ((A : ℝ) + 1) := Real.log_nonneg hA1
  have hAL : (0 : ℝ) < ((A : ℝ) + 1) * L := by positivity
  have hD := ost_D_le_sq (L := L)
  have hpow : (((A : ℝ) + 1) * L) ^ ostDm L =
      Real.exp (ostDm L * (Real.log ((A : ℝ) + 1) + y)) := by
    have hl : Real.log (((A : ℝ) + 1) * L) = Real.log ((A : ℝ) + 1) + y :=
      Real.log_mul (by positivity) hL0.ne'
    rw [← hl, Real.exp_nat_mul, Real.exp_log hAL]
  have hC' : C = Real.exp (Real.log C) := (Real.exp_log hC).symm
  rw [hpow, hC', ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
  have hy3 : y ^ 2 ≤ y ^ 3 := pow_le_pow_right₀ hy1 (by norm_num)
  have hy03 : 1 ≤ y ^ 3 := hy2.trans hy3
  have hD' : (ostDm L : ℝ) * (Real.log ((A : ℝ) + 1) + y) ≤
      4 * (Real.log ((A : ℝ) + 1) + 1) * y ^ 3 := by
    have h1 : (ostDm L : ℝ) ≤ 4 * y ^ 2 := by linarith
    have h2 : Real.log ((A : ℝ) + 1) + y ≤ (Real.log ((A : ℝ) + 1) + 1) * y := by nlinarith
    have h3 : 0 ≤ Real.log ((A : ℝ) + 1) + y := by linarith
    calc (ostDm L : ℝ) * (Real.log ((A : ℝ) + 1) + y)
        ≤ 4 * y ^ 2 * ((Real.log ((A : ℝ) + 1) + 1) * y) :=
          mul_le_mul h1 h2 h3 (by positivity)
      _ = 4 * (Real.log ((A : ℝ) + 1) + 1) * y ^ 3 := by ring
  have hlogC : Real.log C ≤ |Real.log C| * y ^ 3 := by
    nlinarith [abs_nonneg (Real.log C), le_abs_self (Real.log C)]
  have hMc : 4 * (Real.log ((A : ℝ) + 1) + 1) + |Real.log C| + 1 ≤ c₂ * y := by
    have := (div_le_iff₀ hc₂).mp hyM; linarith
  have h4 : (4 * (Real.log ((A : ℝ) + 1) + 1) + |Real.log C| + 1) * y ^ 3 ≤ c₂ * y ^ 4 := by
    have : c₂ * y ^ 4 = (c₂ * y) * y ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hMc (by positivity)
  nlinarith

variable {a : ℕ → ℕ} {A : ℕ}

/-- `Y(V) = ∑_{i∈𝓘} d_i(V) − M_L` (zero completion at negative inputs). -/
def ostYV (a : ℕ → ℕ) (L : ℕ) (P : Polynomial ℚ) (b n : ℕ) : ℝ :=
  (∑ i ∈ ostI L, (ostDigit a i (ostV P b n) : ℝ)) - ostWordMean a L

/-- `Y(U) = ∑_{i∈𝓘} d_i(U) − M_L`. -/
def ostYU (a : ℕ → ℕ) (L v : ℕ) : ℝ :=
  (∑ i ∈ ostI L, (digit a i v : ℝ)) - ostWordMean a L

theorem ost_mean_nonneg (a : ℕ → ℕ) (L : ℕ) : 0 ≤ ostWordMean a L := by
  unfold ostWordMean; positivity

theorem ost_mean_le (hb : Bounded a A) (L : ℕ) : ostWordMean a L ≤ A * L := by
  unfold ostWordMean
  have hq : (0 : ℝ) < q a L := cost_q_pos_real hb L
  rw [div_le_iff₀ hq]
  calc ∑ v ∈ range (q a L), (z a v : ℝ) ≤ ∑ _v ∈ range (q a L), (A * L : ℝ) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have := ost_z_le hb (Finset.mem_range.mp hv)
        exact_mod_cast this
    _ = A * L * q a L := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem ost_I_card (L : ℕ) : ((ostI L).card : ℝ) ≤ L := by
  unfold ostI
  rw [Nat.card_Ico]
  exact_mod_cast (by omega : L - ostW L - ostW L ≤ L)

/-- Paper: `cllt:o-llt`, proof, Paragraph "Completion of the local law": the moments of the
selected digit sums, `E[e(jz(V)/d)Y(V)^l] = ρ̂_X(j)EY(U)^l + O(exp(−(log L)^3))` for
`0 ≤ l ≤ D` (the paper's `O(exp(−c₄(log L)^4))`, weakened to the exponent `3` that the first
error regime of `a:central-comparison` needs). -/
theorem ost_moments_compare (hb : Bounded a A) (hdens : DensityCondition a A)
    {P : Polynomial ℚ} (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) {C₀ : ℝ} (hC₀ : 0 < C₀) {j₀ : ℕ} {rS sS : ℤ}
    (hRC : ResChoice a (dAlpha a A) j₀ rS sS) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ (prime : Bool) (X : ℝ), X₀ ≤ X →
      ∀ b : ℕ, (b : ℝ) ≤ C₀ * X ^ P.natDegree →
      ∀ l : ℕ, l ≤ ostDm (ostCut a P.natDegree X) → ∀ j : ℕ, j < dAlpha a A →
        ‖ostMeanC prime X (fun n =>
            eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A) *
              (((ostYV a (ostCut a P.natDegree X) P b n) ^ l : ℝ) : ℂ)) -
          ostRhoHat a A P b j₀ rS sS prime X j *
            ((∑ v ∈ range (q a (ostCut a P.natDegree X)),
                (((ostYU a (ostCut a P.natDegree X) v) ^ l : ℝ) : ℂ)) /
              (q a (ostCut a P.natDegree X) : ℂ))‖ ≤
          Real.exp (-(Real.log (ostCut a P.natDegree X) ^ 3)) := by
  obtain ⟨c₂, C, X₁, hc₂, hcmp⟩ := ostCompare_holds a A hb hdens P hPint hP1 hlead C₀ hC₀ j₀ rS sS hRC
  obtain ⟨L₀, hL₀⟩ := ost_mom_asymp A (C := max C 1) (lt_of_lt_of_le one_pos (le_max_right _ _)) hc₂
  obtain ⟨X₂, hX₂3, hX₂⟩ := ost_cut_large hb hP1 (max L₀ 1)
  refine ⟨max X₁ X₂, le_trans hX₂3 (le_max_right _ _), fun prime X hX b hbX l hl j hj => ?_⟩
  have hXX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hLL : max L₀ 1 ≤ ostCut a P.natDegree X := hX₂ X (le_trans (le_max_right _ _) hX)
  set L := ostCut a P.natDegree X with hLdef
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (le_max_right _ _) hLL
  have hE := ost_moment_err (ostSample prime X) (range (q a L))
    ((ostSample prime X).card : ℂ) (q a L : ℂ) (ostI L)
    (fun i n => (ostDigit a i (ostV P b n) : ℝ)) (fun i v => (digit a i v : ℝ))
    (fun n => eR ((j : ℝ) * (ostScore a (ostV P b n) : ℝ) / dAlpha a A))
    (ostRhoHat a A P b j₀ rS sS prime X j) (ostWordMean a L) l
    (E := max C 1 * Real.exp (-(c₂ * Real.log L ^ 4))) (fun m hm p hp => by
      have h := hcmp prime X hXX₁ b hbX m (le_trans hm hl) p hp j hj
      simp only [Complex.ofReal_natCast]
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  unfold ostMeanC ostYV ostYU
  refine hE.trans ?_
  have hM0 := ost_mean_nonneg a L
  have hMle := ost_mean_le hb L
  have hI := ost_I_card L
  have hbase : |ostWordMean a L| + (ostI L).card ≤ ((A : ℝ) + 1) * L := by
    rw [abs_of_nonneg hM0]; linarith
  have hbase1 : (1 : ℝ) ≤ ((A : ℝ) + 1) * L := by
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    nlinarith
  have hpow : (|ostWordMean a L| + (ostI L).card) ^ l ≤ (((A : ℝ) + 1) * L) ^ ostDm L :=
    (pow_le_pow_left₀ (by positivity) hbase l).trans (pow_le_pow_right₀ hbase1 hl)
  calc (|ostWordMean a L| + (ostI L).card) ^ l * (max C 1 * Real.exp (-(c₂ * Real.log L ^ 4)))
      ≤ (((A : ℝ) + 1) * L) ^ ostDm L * (max C 1 * Real.exp (-(c₂ * Real.log L ^ 4))) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (((A : ℝ) + 1) * L) ^ ostDm L * max C 1 * Real.exp (-(c₂ * Real.log L ^ 4)) := by ring
    _ ≤ _ := hL₀ L (le_trans (le_max_left _ _) hLL)

end GelfondSarnak.LocalLaws
