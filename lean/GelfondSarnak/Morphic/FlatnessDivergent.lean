import GelfondSarnak.Morphic.ModelResidues

/-!
# Divergent defect sums: the coordinate vanishes

Paper, proof of Proposition d:projected-flatness (first paragraph): "If
`∑_p (1 − |a(p)|)/p = ∞`, then `A = 0` almost surely. For a finite prime set, multiplicativity
bounds `|a_j(n)|` by the product of `|a_j(p)|` over its primes dividing `n` exactly once. Its
limiting mean is at most `∏_p (1 − (1 − |a(p)|)(1 − 1/p)/p)` on that set. Increasing the set
makes this zero."

Here `a(n) = lim_j a_j(n)` are pointwise limits of the arrays `a_j = u_j n^{-it_j}`. The majorant
is the continuous residue test of the periodic function
`r ↦ ∏_{p∈P} (1 − (1 − |a(p)|) 1_{p ∥ r})` modulo `∏_{p∈P} p²`; its integral is computed with the
Chinese remainder theorem (`sum_range_prod_sq`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate BoundedContinuousFunction

/-- The indicator of `p ∥ s`, as a function of `s mod p²`. -/
def exactDivInd (p s : ℕ) : ℝ := if p ∣ s % p ^ 2 ∧ s % p ^ 2 ≠ 0 then 1 else 0

theorem exactDivInd_nonneg (p s : ℕ) : 0 ≤ exactDivInd p s := by
  unfold exactDivInd; split_ifs <;> norm_num

theorem exactDivInd_le_one (p s : ℕ) : exactDivInd p s ≤ 1 := by
  unfold exactDivInd; split_ifs <;> norm_num

theorem exactDivInd_mod (p s : ℕ) {Q : ℕ} (hQ : p ^ 2 ∣ Q) :
    exactDivInd p (s % Q) = exactDivInd p s := by
  unfold exactDivInd; rw [Nat.mod_mod_of_dvd _ hQ]

theorem exactDivInd_eq_one_iff {p : ℕ} (hp : p.Prime) (n : ℕ) :
    exactDivInd p n = 1 ↔ p ∣ n ∧ ¬ p ^ 2 ∣ n := by
  have hdvd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  unfold exactDivInd
  have h1 : p ∣ n % p ^ 2 ↔ p ∣ n := Nat.dvd_mod_iff hdvd
  have h2 : n % p ^ 2 ≠ 0 ↔ ¬ p ^ 2 ∣ n := by rw [Nat.dvd_iff_mod_eq_zero]
  by_cases h : p ∣ n ∧ ¬ p ^ 2 ∣ n
  · rw [if_pos (by rw [h1, h2]; exact h)]; exact iff_of_true rfl h
  · rw [if_neg (by rw [h1, h2]; exact h)]; exact iff_of_false (by norm_num) h

theorem sum_exactDivInd {p : ℕ} (hp : p.Prime) :
    ∑ s ∈ Finset.range (p ^ 2), exactDivInd p s = p - 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hsplit : Finset.range (p ^ 2) = insert 0 (Finset.Icc 1 (p ^ 2 - 1)) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : exactDivInd p 0 = 0 := by simp [exactDivInd]
  have hval : ∀ s ∈ Finset.Icc 1 (p ^ 2 - 1),
      exactDivInd p s = if p ∣ s then 1 else 0 := by
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    have hlt : s < p ^ 2 := by have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos; omega
    unfold exactDivInd
    rw [Nat.mod_eq_of_lt hlt]
    by_cases h : p ∣ s
    · rw [if_pos ⟨h, by omega⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.1), if_neg h]
  rw [h0, zero_add, Finset.sum_congr rfl hval, ← Finset.sum_filter,
    sum_filter_dvd_Icc (by omega : 1 ≤ p)]
  have hdiv : (p ^ 2 - 1) / p = p - 1 := by
    have h1 : p ^ 2 - 1 = (p - 1) * p + (p - 1) := by
      have : p ^ 2 = p * p := by ring
      zify [show 1 ≤ p ^ 2 from Nat.one_le_pow _ _ hp.pos, show 1 ≤ p by omega]
      push_cast [this]
      ring
    rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (by omega),
      zero_add]
  rw [hdiv]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub (by omega : 1 ≤ p)]
  simp

/-! ### The majorant at the samples -/

theorem exactDiv_mul_iff {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p ∣ q * m ∧ ¬ p ^ 2 ∣ q * m) ↔ (p ∣ m ∧ ¬ p ^ 2 ∣ m) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop2 : Nat.Coprime (p ^ 2) q := Nat.Coprime.pow_left 2 hcop
  rw [hcop.dvd_mul_left, hcop2.dvd_mul_left]

/-- For a one-bounded multiplicative `b` and a finite set `P` of primes,
`|b(n)| ≤ ∏_{p∈P} (1 − (1 − |b(p)|) 1_{p∥n})`. -/
theorem norm_le_prod_exactDiv {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) (hmult : CoprimeMultiplicative b)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {n : ℕ} (hn : 0 < n) :
    ‖b n‖ ≤ ∏ p ∈ P, (1 - (1 - ‖b p‖) * exactDivInd p n) := by
  induction P using Finset.induction_on generalizing n with
  | empty => simpa using hb n
  | insert q P hqP ih =>
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hq : q.Prime := hP q (Finset.mem_insert_self q P)
    rw [Finset.prod_insert hqP]
    by_cases hqn : q ∣ n ∧ ¬ q ^ 2 ∣ n
    · obtain ⟨m, rfl⟩ := hqn.1
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      have hqm : ¬ q ∣ m := fun h => hqn.2 (by
        obtain ⟨k, rfl⟩ := h; exact ⟨k, by ring⟩)
      have hcop : Nat.Coprime q m := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqm
      rw [hmult q m hq.pos hm hcop, norm_mul, (exactDivInd_eq_one_iff hq _).mpr hqn, mul_one,
        sub_sub_cancel]
      have hrest : ∏ p ∈ P, (1 - (1 - ‖b p‖) * exactDivInd p (q * m)) =
          ∏ p ∈ P, (1 - (1 - ‖b p‖) * exactDivInd p m) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpq : p ≠ q := fun h => hqP (h ▸ hp)
        have hiff := exactDiv_mul_iff (m := m) (hP' p hp) hq hpq
        congr 2
        by_cases h1 : p ∣ m ∧ ¬ p ^ 2 ∣ m
        · rw [(exactDivInd_eq_one_iff (hP' p hp) _).mpr h1,
            (exactDivInd_eq_one_iff (hP' p hp) _).mpr (hiff.mpr h1)]
        · have h2 : ¬ (p ∣ q * m ∧ ¬ p ^ 2 ∣ q * m) := fun h => h1 (hiff.mp h)
          have e1 : exactDivInd p m = 0 := by
            have := (exactDivInd_eq_one_iff (hP' p hp) m).not.mpr h1
            unfold exactDivInd at this ⊢; split_ifs at this ⊢ <;> simp_all
          have e2 : exactDivInd p (q * m) = 0 := by
            have := (exactDivInd_eq_one_iff (hP' p hp) (q * m)).not.mpr h2
            unfold exactDivInd at this ⊢; split_ifs at this ⊢ <;> simp_all
          rw [e1, e2]
      rw [hrest]
      exact mul_le_mul_of_nonneg_left (ih hP' hm) (norm_nonneg _)
    · have e : exactDivInd q n = 0 := by
        have := (exactDivInd_eq_one_iff hq n).not.mpr hqn
        unfold exactDivInd at this ⊢; split_ifs at this ⊢ <;> simp_all
      rw [e, mul_zero, sub_zero, one_mul]
      exact ih hP' hn

theorem abs_prod_sub_prod_le (P : Finset ℕ) (x y : ℕ → ℝ) (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1)
    (hy : ∀ p ∈ P, 0 ≤ y p ∧ y p ≤ 1) :
    |∏ p ∈ P, x p - ∏ p ∈ P, y p| ≤ ∑ p ∈ P, |x p - y p| := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P hqP ih =>
    have hx' : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1 := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have hy' : ∀ p ∈ P, 0 ≤ y p ∧ y p ≤ 1 := fun p hp => hy p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqP, Finset.prod_insert hqP, Finset.sum_insert hqP]
    have hX0 : 0 ≤ ∏ p ∈ P, x p := Finset.prod_nonneg fun p hp => (hx' p hp).1
    have hX1 : ∏ p ∈ P, x p ≤ 1 := Finset.prod_le_one₀ (fun p hp => (hx' p hp).1)
      (fun p hp => (hx' p hp).2)
    have hyq := hy q (Finset.mem_insert_self q P)
    have e : x q * ∏ p ∈ P, x p - y q * ∏ p ∈ P, y p =
        (x q - y q) * ∏ p ∈ P, x p + y q * (∏ p ∈ P, x p - ∏ p ∈ P, y p) := by ring
    rw [e]
    calc |(x q - y q) * ∏ p ∈ P, x p + y q * (∏ p ∈ P, x p - ∏ p ∈ P, y p)|
        ≤ |x q - y q| * |∏ p ∈ P, x p| + |y q| * |∏ p ∈ P, x p - ∏ p ∈ P, y p| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |x q - y q| * 1 + 1 * ∑ p ∈ P, |x p - y p| := by
          gcongr
          · rw [abs_of_nonneg hX0]; exact hX1
          · rw [abs_of_nonneg hyq.1]; exact hyq.2
          · exact ih hx' hy'
      _ = _ := by ring

/-! ### The vanishing of the coordinate -/

/-- The period `∏_{p∈P} p²`. -/
def sqPeriod (P : Finset ℕ) : ℕ := ∏ p ∈ P, p ^ 2

theorem one_le_sqPeriod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : 1 ≤ sqPeriod P :=
  Finset.prod_pos fun p hp => pow_pos (hP p hp).pos 2

/-- The periodic majorant `r ↦ ∏_{p∈P} (1 − x(p) 1_{p∥r})`. -/
def majorant (P : Finset ℕ) (x : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∏ p ∈ P, (1 - x p * exactDivInd p r)

theorem majorant_mem_Icc (P : Finset ℕ) {x : ℕ → ℝ} (hx : ∀ p, 0 ≤ x p ∧ x p ≤ 1) (r : ℕ) :
    0 ≤ majorant P x r ∧ majorant P x r ≤ 1 := by
  have hf : ∀ p ∈ P, 0 ≤ 1 - x p * exactDivInd p r ∧ 1 - x p * exactDivInd p r ≤ 1 := by
    intro p _
    have h1 := exactDivInd_nonneg p r
    have h2 := exactDivInd_le_one p r
    constructor
    · nlinarith [(hx p).1, (hx p).2]
    · nlinarith [(hx p).1, (hx p).2]
  exact ⟨Finset.prod_nonneg fun p hp => (hf p hp).1,
    Finset.prod_le_one₀ (fun p hp => (hf p hp).1) (fun p hp => (hf p hp).2)⟩

theorem majorant_mod (P : Finset ℕ) (x : ℕ → ℝ) (r : ℕ) :
    majorant P x (r % sqPeriod P) = majorant P x r := by
  unfold majorant
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [exactDivInd_mod p r (Q := sqPeriod P) (Finset.dvd_prod_of_mem (fun q => q ^ 2) hp)]

/-- The mean of the majorant: `∏_{p∈P} (1 − x(p)(p − 1)/p²)`. -/
theorem sum_majorant (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : ℕ → ℝ) :
    ((sqPeriod P : ℝ))⁻¹ * ∑ r ∈ Finset.range (sqPeriod P), majorant P x r =
      ∏ p ∈ P, (1 - x p * ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
  have hC : ∑ r ∈ Finset.range (sqPeriod P), ((majorant P x r : ℝ) : ℂ) =
      ∏ p ∈ P, ∑ s ∈ Finset.range (p ^ 2), (((1 - x p * exactDivInd p s) : ℝ) : ℂ) := by
    rw [← sum_range_prod_sq P hP (fun p s => (((1 - x p * exactDivInd p s) : ℝ) : ℂ))]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold majorant
    push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [exactDivInd_mod p r (dvd_refl _)]
  have hR : ∑ r ∈ Finset.range (sqPeriod P), majorant P x r =
      ∏ p ∈ P, ∑ s ∈ Finset.range (p ^ 2), (1 - x p * exactDivInd p s) := by
    exact_mod_cast hC
  rw [hR]
  unfold sqPeriod
  push_cast
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp := hP p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_exactDivInd hp]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  field_simp

/-- The model majorant as a continuous residue test. -/
def majorantTest (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : ℕ → ℝ) : Fin (sqPeriod P) → ℂ :=
  fun r => ((majorant P x r : ℝ) : ℂ)

theorem norm_majorantTest_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {x : ℕ → ℝ}
    (hx : ∀ p, 0 ≤ x p ∧ x p ≤ 1) (r : Fin (sqPeriod P)) :
    ‖majorantTest P hP x r‖ ≤ 1 := by
  unfold majorantTest
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (majorant_mem_Icc P hx r).1]
  exact (majorant_mem_Icc P hx r).2

/-- Paper, proof of d:projected-flatness: if `∑_p (1 − |a(p)|)/p = ∞` then `A = 0` almost
surely, for every limit of the samples along windows `M_j → ∞`. -/
theorem ae_modelA_eq_zero_of_not_summable {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {ξ : Measure ModelPt}
    (hξ : IsPointLimit M (modelPoint N u t) ξ) (hu : ∀ j n, ‖u j n‖ ≤ 1)
    (hmult : ∀ j, CoprimeMultiplicative (u j)) {a : ℕ → ℂ}
    (ha : ∀ n, Tendsto (fun j => aArr (u j) (t j) n) atTop (𝓝 (a n)))
    (hns : ¬ Summable (fun p : Nat.Primes => (1 - ‖a p‖) / (p : ℝ))) :
    ∀ᵐ ω ∂ξ, modelA ω = 0 := by
  haveI := hξ.1
  have hMev : ∀ᶠ j in atTop, 1 ≤ M j := hM.eventually (eventually_ge_atTop 1)
  have hgood : ∀ᵐ ω ∂ξ, ω ∈ aGood :=
    hξ.ae_mem_of_eventually hMev isClosed_aGood (fun j n _ => modelPoint_mem_aGood t hu j n)
  have hamult : ∀ j, CoprimeMultiplicative (aArr (u j) (t j)) := fun j m n hm hn hmn =>
    aArr_mul_of_coprime (hmult j) (t j) hm hn hmn
  have hab : ∀ n, ‖a n‖ ≤ 1 := fun n =>
    le_of_tendsto' ((ha n).norm) fun j => norm_aArr_le (hu j) (t j) n
  set x : ℕ → ℝ := fun p => 1 - ‖a p‖ with hxdef
  have hx : ∀ p, 0 ≤ x p ∧ x p ≤ 1 := fun p => ⟨by simp [hxdef, hab p], by simp [hxdef]⟩
  -- the bound for every finite prime set
  have hbound : ∀ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime),
      ∫ ω, ‖modelA ω‖ ∂ξ ≤ ∏ p ∈ P, (1 - x p * ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
    intro P hP
    have hQ := one_le_sqPeriod hP
    set G := majorantTest P hP x with hGdef
    have hG : ∀ r, ‖G r‖ ≤ 1 := norm_majorantTest_le P hP hx
    set e : ModelPt → ℝ := fun ω => (resFun (sqPeriod P) G ω).re with hedef
    have hcont_e : Continuous e := Complex.continuous_re.comp (continuous_resFun _ G)
    set h : ModelPt → ℝ := fun ω => max 0 (‖clampC 1 (ω.2.2.1 (0, 0))‖ - e ω) with hhdef
    have hcont : Continuous h := continuous_const.max ((continuous_norm.comp
      ((continuous_clampC 1).comp ((continuous_apply _).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))).sub hcont_e)
    have hbd : ∀ ω, ‖h ω‖ ≤ 4 := by
      intro ω
      have h1 : ‖clampC 1 (ω.2.2.1 (0, 0))‖ ≤ 2 := (norm_clampC_le zero_le_one _).trans (by norm_num)
      have h2 : |e ω| ≤ 2 := (Complex.abs_re_le_norm _).trans (norm_resFun_le _ G ω)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      refine max_le (by norm_num) ?_
      have := neg_abs_le (e ω)
      linarith
    set H : ModelPt →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup h hcont 4 hbd
      with hHdef
    -- the uniform error at the samples
    set δ : ℕ → ℝ := fun j => ∑ p ∈ P, |‖aArr (u j) (t j) p‖ - ‖a p‖| with hδ
    have hsample : ∀ j, ∀ n ∈ Finset.Icc 1 (M j), H (modelPoint N u t j n) ≤ δ j := by
      intro j n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      show h (modelPoint N u t j n) ≤ δ j
      simp only [hhdef]
      refine max_le (Finset.sum_nonneg fun p _ => abs_nonneg _) ?_
      rw [modelPoint_a00 N u t j hn1, clampC_of_norm_le (norm_aArr_le (hu j) (t j) _)]
      have he : e (modelPoint N u t j n) = majorant P x n := by
        simp only [hedef]
        rw [resFun_modelPoint hQ hG]
        simp only [hGdef, majorantTest, Complex.ofReal_re]
        exact majorant_mod P x n
      rw [he]
      have hle := norm_le_prod_exactDiv (fun m => norm_aArr_le (hu j) (t j) m) (hamult j) P hP
        (show 0 < n by omega)
      have hdiff := abs_prod_sub_prod_le P
        (fun p => 1 - (1 - ‖aArr (u j) (t j) p‖) * exactDivInd p n)
        (fun p => 1 - x p * exactDivInd p n)
        (fun p _ => by
          have h1 := exactDivInd_nonneg p n
          have h2 := exactDivInd_le_one p n
          have h3 := norm_aArr_le (hu j) (t j) p
          constructor <;> nlinarith [norm_nonneg (aArr (u j) (t j) p)])
        (fun p _ => by
          have h1 := exactDivInd_nonneg p n
          have h2 := exactDivInd_le_one p n
          constructor <;> nlinarith [(hx p).1, (hx p).2])
      have hterm : ∀ p ∈ P, |(1 - (1 - ‖aArr (u j) (t j) p‖) * exactDivInd p n) -
          (1 - x p * exactDivInd p n)| ≤ |‖aArr (u j) (t j) p‖ - ‖a p‖| := by
        intro p _
        have h1 := exactDivInd_nonneg p n
        have h2 := exactDivInd_le_one p n
        have e : (1 - (1 - ‖aArr (u j) (t j) p‖) * exactDivInd p n) - (1 - x p * exactDivInd p n) =
            (‖aArr (u j) (t j) p‖ - ‖a p‖) * exactDivInd p n := by simp only [hxdef]; ring
        rw [e, abs_mul, abs_of_nonneg h1]
        exact mul_le_of_le_one_right (abs_nonneg _) h2
      have hsum := hdiff.trans (Finset.sum_le_sum hterm)
      unfold majorant
      have := (abs_sub_le_iff.mp hsum).1
      linarith
    have hav := hξ.tendsto_real H
    have hupper : ∀ j, ((Finset.Icc 1 (M j)).card : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (M j), H (modelPoint N u t j n) ≤ δ j := by
      intro j
      rcases Nat.eq_zero_or_pos (M j) with h0 | hpos
      · simp only [h0, Finset.Icc_eq_empty_of_lt one_pos, Finset.sum_empty, mul_zero]
        exact Finset.sum_nonneg fun p _ => abs_nonneg _
      · have hc : (0 : ℝ) < (Finset.Icc 1 (M j)).card := by
          rw [Nat.card_Icc]; exact_mod_cast (show 0 < M j + 1 - 1 by omega)
        rw [inv_mul_le_iff₀ hc]
        calc ∑ n ∈ Finset.Icc 1 (M j), H (modelPoint N u t j n)
            ≤ ∑ n ∈ Finset.Icc 1 (M j), δ j := Finset.sum_le_sum (hsample j)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hδ0 : Tendsto δ atTop (𝓝 0) := by
      have : Tendsto δ atTop (𝓝 (∑ p ∈ P, |‖a p‖ - ‖a p‖|)) :=
        tendsto_finsetSum _ fun p _ => (((ha p).norm).sub_const _).abs
      simpa using this
    have hH0 : ∀ ω, 0 ≤ H ω := fun ω => by show 0 ≤ h ω; exact le_max_left _ _
    have hint : ∫ ω, H ω ∂ξ = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' hav hδ0 hupper) (integral_nonneg hH0)
    have hae : (fun ω => H ω) =ᵐ[ξ] 0 :=
      (integral_eq_zero_iff_of_nonneg hH0 (H.integrable ξ)).mp hint
    have hle_ae : ∀ᵐ ω ∂ξ, ‖modelA ω‖ ≤ e ω := by
      filter_upwards [hae, hgood] with ω hω hωg
      have hz : h ω = 0 := hω
      simp only [hhdef] at hz
      have h1 : ‖clampC 1 (ω.2.2.1 (0, 0))‖ - e ω ≤ 0 := by
        have := le_max_right 0 (‖clampC 1 (ω.2.2.1 (0, 0))‖ - e ω); linarith
      rw [modelA, ballPart_of (hωg _)]
      rw [clampC_of_norm_le (hωg _)] at h1
      linarith
    have hint_e : ∫ ω, e ω ∂ξ = ∏ p ∈ P, (1 - x p * ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
      have h1 : ∫ ω, e ω ∂ξ = (∫ ω, resFun (sqPeriod P) G ω ∂ξ).re :=
        integral_re ((resTest (sqPeriod P) G).integrable ξ)
      rw [h1, hξ.integral_resFun hM hQ hG, ← sum_majorant P hP x]
      have h2 : ∑ r, G r = ((∑ r ∈ Finset.range (sqPeriod P), majorant P x r : ℝ) : ℂ) := by
        push_cast
        rw [← Fin.sum_univ_eq_sum_range (fun r => ((majorant P x r : ℝ) : ℂ))]
        rfl
      rw [h2]
      have h3 : ((sqPeriod P : ℂ))⁻¹ = (((sqPeriod P : ℝ))⁻¹ : ℝ) := by push_cast; rfl
      rw [h3, ← Complex.ofReal_mul, Complex.ofReal_re]
    calc ∫ ω, ‖modelA ω‖ ∂ξ ≤ ∫ ω, e ω ∂ξ :=
          integral_mono_ae (MemLp.integrable one_le_two (memLp_modelA_of ξ)).norm
            ((resTest (sqPeriod P) G).integrable ξ).re hle_ae
      _ = _ := hint_e
  -- the products tend to zero
  set y : ℕ → ℝ := fun n => if n.Prime then x n / n else 0 with hydef
  have hy0 : ∀ n, 0 ≤ y n := fun n => by
    simp only [hydef]; split_ifs
    · exact div_nonneg (hx n).1 (Nat.cast_nonneg _)
    · exact le_rfl
  have hns' : ¬ Summable y := by
    intro hs
    apply hns
    have : Summable ({p : ℕ | p.Prime}.indicator fun n => x n / n) := by
      refine hs.congr fun n => ?_
      simp only [hydef, Set.indicator, Set.mem_setOf_eq]
    exact (summable_subtype_iff_indicator.mpr this)
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg hy0).mp hns'
  have hprod_le : ∀ X : ℕ, ∫ ω, ‖modelA ω‖ ∂ξ ≤
      Real.exp (-(1 / 2) * ∑ n ∈ Finset.range X, y n) := by
    intro X
    set P := (Finset.range X).filter Nat.Prime with hPdef
    have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    refine (hbound P hP).trans ?_
    have hsum_eq : ∑ n ∈ Finset.range X, y n = ∑ p ∈ P, x p / p := by
      rw [hPdef, Finset.sum_filter]
    rw [hsum_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      have hxp := hx p
      have : x p * ((p : ℝ) - 1) / (p : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      linarith
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      have hxp := hx p
      have hlow : x p / p / 2 ≤ x p * ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_nonneg (mul_nonneg hxp.1 (by linarith : (0 : ℝ) ≤ p))
          (by linarith : (0 : ℝ) ≤ p - 2)
        nlinarith
      calc 1 - x p * ((p : ℝ) - 1) / (p : ℝ) ^ 2 ≤ 1 - x p / p / 2 := by linarith
        _ ≤ Real.exp (-(x p / p / 2)) := by
            have := Real.add_one_le_exp (-(x p / p / 2)); linarith
        _ = Real.exp (-(1 / 2) * (x p / p)) := by ring_nf
  have hlim0 : Tendsto (fun X : ℕ => Real.exp (-(1 / 2) * ∑ n ∈ Finset.range X, y n)) atTop
      (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_neg_atTop_atBot.comp (htend.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr
      fun X => by simp only [Function.comp_apply]; ring
  have hint0 : ∫ ω, ‖modelA ω‖ ∂ξ = 0 :=
    le_antisymm (ge_of_tendsto' hlim0 hprod_le) (integral_nonneg fun ω => norm_nonneg _)
  have := (integral_eq_zero_iff_of_nonneg (fun ω => norm_nonneg (modelA ω))
    (MemLp.integrable one_le_two (memLp_modelA_of ξ)).norm).mp hint0
  filter_upwards [this] with ω hω
  exact norm_eq_zero.mp hω

end

end GelfondSarnak.Morphic
