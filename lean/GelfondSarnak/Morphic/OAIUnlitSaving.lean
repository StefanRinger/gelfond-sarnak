import GelfondSarnak.Morphic.OAIKernelBound

/-!
# The saving from unlit repeated occurrences: OAI Lemma 13.6, second part

OAI, Lemma 13.6, proof: "If a repeated center prime has a lit occurrence, every unlit occurrence
supplies an additional reciprocal beyond the residue probability. If all its `m ≥ 2` line
occurrences are unlit, they supply `p^{−m}`, saving at least `p^{−(m−1)}` beyond the displayed
majorant ... At least `t₀` repeated-unlit occurrences therefore save `P₀^{−t₀/2}`."

Lean form. We use an exponential moment: `1_{t ≤ U} ≤ z^{U − t}` for `z ≥ 1`, where `U` is the
number of unlit occurrences of the primes of `P` (`unlitCount`). Each unlit occurrence of
`p ∈ P` carries the weight `z`, and `z/p ≤ 1` for `z² ≤ p`. Primewise, for `|I| ≥ 2`:
`(∏_{i∈I} λ_p(x + b_i)) z^{#unlit} ≤ A^{|I|} ∑_{i∈I} 1_{p ∣ x + b_i} + 1/p`
(`prod_lamW_zpow_unlit_le`): with a lit occurrence every factor is at most `A`, and with none
the product is at most `(z/p)^{|I|} ≤ (z/p)² ≤ 1/p`.

* `resAvg_kerMaj_unlit_le'`: `E[kerMaj 1_{t ≤ U}] ≤ z^{−t} ∏_{p∈U} A^{m_p}(m_p + 1)/p`;
* `resAvg_kerMaj_unlit_le`: the same with `m_p + 2`;
* `prod_occ_two_le`: `∏_p A^{m_p}(m_p + 2) ≤ (3A)^{∑_p m_p}` for `m_p ≥ 1`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-- The number of unlit occurrences of the primes in `P`. -/
def unlitCount (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) (P : Finset ℕ) (x : ℤ) : ℕ :=
  ∑ p ∈ P, ((occ n lab p).filter fun i => ¬ (p : ℤ) ∣ x + b i).card

/-- Pointwise: for `|I| ≥ 2`, `1 ≤ z` and `z² ≤ p`,
`(∏_{i∈I} λ_p(x + b_i)) z^{#unlit} ≤ A^{|I|} ∑_{i∈I} 1_{p ∣ x + b_i} + 1/p`. -/
theorem prod_lamW_zpow_unlit_le (B : ℝ) {p : ℕ} (hp : 0 < p) {I : Finset ℕ} (hI : 2 ≤ I.card)
    (b : ℕ → ℤ) {z : ℝ} (hz : 1 ≤ z) (hzp : z ^ 2 ≤ p) (x : ℤ) :
    (∏ i ∈ I, lamW B p (x + b i)) * z ^ (I.filter fun i => ¬ (p : ℤ) ∣ x + b i).card ≤
      oaiA ^ I.card * ∑ i ∈ I, (if (p : ℤ) ∣ x + b i then (1 : ℝ) else 0) + (p : ℝ)⁻¹ := by
  have hA := one_le_oaiA
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hzp' : z ≤ p := by nlinarith
  have hzp1 : z / p ≤ 1 := (div_le_one hp').2 hzp'
  have hzp0 : 0 ≤ z / p := div_nonneg (by linarith) hp'.le
  set ψ : ℕ → ℝ := fun i => lamW B p (x + b i) * (if ¬ (p : ℤ) ∣ x + b i then z else 1)
    with hψ
  have hprod : (∏ i ∈ I, lamW B p (x + b i)) *
      z ^ (I.filter fun i => ¬ (p : ℤ) ∣ x + b i).card = ∏ i ∈ I, ψ i := by
    rw [hψ, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]
  have hψ0 : ∀ i, 0 ≤ ψ i := fun i =>
    mul_nonneg (lamW_nonneg B p _) (by split_ifs <;> linarith)
  have hψu : ∀ i, ¬ (p : ℤ) ∣ x + b i → ψ i ≤ z / p := by
    intro i hi
    simp only [ψ, hi, not_false_eq_true, ↓reduceIte]
    calc lamW B p (x + b i) * z ≤ (p : ℝ)⁻¹ * z :=
          mul_le_mul_of_nonneg_right (lamW_unlit B hp hi) (by linarith)
      _ = z / p := by ring
  have hψA : ∀ i, ψ i ≤ oaiA := by
    intro i
    by_cases hi : (p : ℤ) ∣ x + b i
    · simp only [ψ, hi, not_true_eq_false, ↓reduceIte, mul_one]
      exact lamW_le B p _
    · linarith [hψu i hi]
  rw [hprod]
  have hsum0 : 0 ≤ ∑ i ∈ I, (if (p : ℤ) ∣ x + b i then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hpinv : 0 < (p : ℝ)⁻¹ := inv_pos.2 hp'
  have hApos : 0 < oaiA ^ I.card := pow_pos (by linarith) _
  by_cases hlit : ∃ i ∈ I, (p : ℤ) ∣ x + b i
  · obtain ⟨i₀, hi₀, hd⟩ := hlit
    have h1 : (1 : ℝ) ≤ ∑ i ∈ I, (if (p : ℤ) ∣ x + b i then (1 : ℝ) else 0) := by
      calc (1 : ℝ) = if (p : ℤ) ∣ x + b i₀ then 1 else 0 := by simp [hd]
        _ ≤ _ := Finset.single_le_sum (f := fun i => if (p : ℤ) ∣ x + b i then (1 : ℝ) else 0)
            (fun i _ => by split_ifs <;> norm_num) hi₀
    calc ∏ i ∈ I, ψ i ≤ ∏ i ∈ I, oaiA :=
          Finset.prod_le_prod₀ (fun i _ => hψ0 i) fun i _ => hψA i
      _ = oaiA ^ I.card := Finset.prod_const _
      _ ≤ _ := by nlinarith
  · push Not at hlit
    calc ∏ i ∈ I, ψ i ≤ ∏ i ∈ I, z / p :=
          Finset.prod_le_prod₀ (fun i _ => hψ0 i) fun i hi => hψu i (hlit i hi)
      _ = (z / p) ^ I.card := Finset.prod_const _
      _ ≤ (z / p) ^ 2 := pow_le_pow_of_le_one hzp0 hzp1 hI
      _ ≤ (p : ℝ)⁻¹ := by
          rw [div_pow, div_le_iff₀ (by positivity)]
          calc z ^ 2 ≤ p := hzp
            _ = (p : ℝ)⁻¹ * (p : ℝ) ^ 2 := by field_simp
      _ ≤ _ := by
          have : 0 ≤ oaiA ^ I.card * ∑ i ∈ I, (if (p : ℤ) ∣ x + b i then (1 : ℝ) else 0) :=
            mul_nonneg hApos.le hsum0
          linarith

/-- The primewise average with the unlit weights: for `|I| ≥ 2`, `1 ≤ z` and `z² ≤ p`,
`p⁻¹ ∑_{r<p} (∏_{i∈I} λ_p(r + b_i)) z^{#unlit} ≤ A^{|I|}(|I| + 1)/p`. -/
theorem avg_prod_lamW_zpow_le (B : ℝ) {p : ℕ} (hp : 0 < p) {I : Finset ℕ} (hI : 2 ≤ I.card)
    (b : ℕ → ℤ) {z : ℝ} (hz : 1 ≤ z) (hzp : z ^ 2 ≤ p) :
    (p : ℝ)⁻¹ * ∑ r ∈ Finset.range p, (∏ i ∈ I, lamW B p ((r : ℤ) + b i)) *
      z ^ (I.filter fun i => ¬ (p : ℤ) ∣ (r : ℤ) + b i).card ≤
      oaiA ^ I.card * (I.card + 1) / p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hA := one_le_oaiA
  have hA1 : 1 ≤ oaiA ^ I.card := one_le_pow₀ hA
  have hpt : ∀ r ∈ Finset.range p, (∏ i ∈ I, lamW B p ((r : ℤ) + b i)) *
      z ^ (I.filter fun i => ¬ (p : ℤ) ∣ (r : ℤ) + b i).card ≤
      oaiA ^ I.card * (∑ i ∈ I, (if (p : ℤ) ∣ (r : ℤ) + b i then (1 : ℝ) else 0) +
        (p : ℝ)⁻¹) := fun r _ => by
    have h := prod_lamW_zpow_unlit_le B hp hI b hz hzp r
    have h2 : (p : ℝ)⁻¹ ≤ oaiA ^ I.card * (p : ℝ)⁻¹ :=
      le_mul_of_one_le_left (inv_nonneg.2 hp'.le) hA1
    rw [mul_add]
    linarith
  have hsum : ∑ r ∈ Finset.range p, oaiA ^ I.card *
      (∑ i ∈ I, (if (p : ℤ) ∣ (r : ℤ) + b i then (1 : ℝ) else 0) + (p : ℝ)⁻¹) =
      oaiA ^ I.card * (I.card + 1) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun i _ => sum_range_ind_dvd_add hp (b i)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  calc (p : ℝ)⁻¹ * ∑ r ∈ Finset.range p, (∏ i ∈ I, lamW B p ((r : ℤ) + b i)) *
        z ^ (I.filter fun i => ¬ (p : ℤ) ∣ (r : ℤ) + b i).card
      ≤ (p : ℝ)⁻¹ * (oaiA ^ I.card * (I.card + 1)) := by
        rw [← hsum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = _ := by ring

/-- OAI Lemma 13.6, the saving for many unlit repeated occurrences, sharp primewise form: for
primes `p ∈ P` with at least two occurrences and `z² ≤ p`,
`E[kerMaj 1{t ≤ U}] ≤ z^{−t} ∏_{p∈U} A^{m_p}(m_p + 1)/p`, `U` the number of unlit occurrences
of the primes of `P`. -/
theorem resAvg_kerMaj_unlit_le' (B : ℝ) {n : ℕ} {lab : ℕ → ℕ} (hlab0 : ∀ i < n, lab i ≠ 0)
    (hS : ∀ i < n, (lab i).primeFactors ⊆ bandSet B) (b : ℕ → ℤ) (P : Finset ℕ)
    (hP : P ⊆ lineSupp n lab) (hP2 : ∀ p ∈ P, 2 ≤ (occ n lab p).card) {z : ℝ} (hz : 1 ≤ z)
    (hzp : ∀ p ∈ P, z ^ 2 ≤ p) (t : ℕ) :
    resAvg B (fun x => kerMaj B n lab b x * tInd (t ≤ unlitCount n lab b P x)) ≤
      (z ^ t)⁻¹ * ∏ p ∈ lineSupp n lab,
        oaiA ^ (occ n lab p).card * ((occ n lab p).card + 1) / p := by
  set U := lineSupp n lab with hU
  have hUS : U ⊆ bandSet B := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.1 hp
    exact hS i (Finset.mem_range.1 hi) hpi
  have hocc_ne : ∀ p ∈ U, (occ n lab p).Nonempty := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.1 hp
    exact ⟨i, Finset.mem_filter.2 ⟨hi, Nat.dvd_of_mem_primeFactors hpi⟩⟩
  set Φ : ℕ → ℤ → ℝ := fun p x =>
    (∏ i ∈ occ n lab p, lamW B p (x + b i)) *
      (if p ∈ P then z ^ ((occ n lab p).filter fun i => ¬ (p : ℤ) ∣ x + b i).card else 1)
    with hΦ
  have hzt : 0 < z ^ t := pow_pos (by linarith) t
  have hpt : ∀ x, kerMaj B n lab b x * tInd (t ≤ unlitCount n lab b P x) ≤
      (z ^ t)⁻¹ * ∏ p ∈ U, Φ p x := by
    intro x
    have hfac : ∏ p ∈ U, Φ p x = kerMaj B n lab b x * z ^ unlitCount n lab b P x := by
      rw [hΦ, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.2 hP,
        kerMaj_eq_prod_occ B hlab0 hS b x, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hfac]
    have hind : tInd (t ≤ unlitCount n lab b P x) ≤
        (z ^ t)⁻¹ * z ^ unlitCount n lab b P x := by
      unfold tInd
      split_ifs with h
      · rw [← div_eq_inv_mul, le_div_iff₀ hzt, one_mul]
        exact pow_le_pow_right₀ hz h
      · exact mul_nonneg (inv_nonneg.2 hzt.le) (pow_nonneg (by linarith) _)
    calc kerMaj B n lab b x * tInd (t ≤ unlitCount n lab b P x)
        ≤ kerMaj B n lab b x * ((z ^ t)⁻¹ * z ^ unlitCount n lab b P x) :=
          mul_le_mul_of_nonneg_left hind (kerMaj_nonneg B n lab b x)
      _ = (z ^ t)⁻¹ * (kerMaj B n lab b x * z ^ unlitCount n lab b P x) := by ring
  calc resAvg B (fun x => kerMaj B n lab b x * tInd (t ≤ unlitCount n lab b P x))
      ≤ resAvg B (fun x => (z ^ t)⁻¹ * ∏ p ∈ U, Φ p x) := resAvg_mono B hpt
    _ = (z ^ t)⁻¹ * resAvg B (fun x => ∏ p ∈ U, Φ p x) := resAvg_const_mul B _ _
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hzt.le)
      refine resAvg_prod_le B hUS Φ ?_ _ ?_ ?_
      · intro p hp x
        simp only [hΦ]
        have hdvd : ∀ i, ((p : ℤ) ∣ x + p + b i ↔ (p : ℤ) ∣ x + b i) := by
          intro i
          rw [show x + p + b i = (x + b i) + p by ring]
          exact dvd_add_self_right
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          rw [show x + p + b i = (x + b i) + p by ring, lamW_periodic]
        · split_ifs with hpP
          · congr 2
            exact Finset.filter_congr fun i _ => not_congr (hdvd i)
          · rfl
      · intro p hp
        have hp0 : 0 < p := (bandSet_prime (hUS hp)).pos
        by_cases hpP : p ∈ P
        · simp only [hΦ, hpP, ↓reduceIte]
          exact avg_prod_lamW_zpow_le B hp0 (hP2 p hpP) b hz (hzp p hpP)
        · simp only [hΦ, hpP, ↓reduceIte, mul_one]
          have h := avg_prod_lamW_le B hp0 (occ n lab p) b (fun _ => 1)
            (fun _ => zero_le_one) (fun _ => le_rfl) (Or.inl (hocc_ne p hp))
          simp only [mul_one] at h
          exact h
      · intro p hp x
        simp only [hΦ]
        refine mul_nonneg (Finset.prod_nonneg fun i _ => lamW_nonneg B p _) ?_
        split_ifs
        · exact pow_nonneg (by linarith) _
        · exact zero_le_one

/-- OAI Lemma 13.6, the saving for many unlit repeated occurrences: for primes `p ∈ P` with at
least two occurrences and `z² ≤ p`,
`E[kerMaj 1{t ≤ U}] ≤ z^{−t} ∏_{p∈U} A^{m_p}(m_p + 2)/p`, `U` the number of unlit occurrences
of the primes of `P`. -/
theorem resAvg_kerMaj_unlit_le (B : ℝ) {n : ℕ} {lab : ℕ → ℕ} (hlab0 : ∀ i < n, lab i ≠ 0)
    (hS : ∀ i < n, (lab i).primeFactors ⊆ bandSet B) (b : ℕ → ℤ) (P : Finset ℕ)
    (hP : P ⊆ lineSupp n lab) (hP2 : ∀ p ∈ P, 2 ≤ (occ n lab p).card) {z : ℝ} (hz : 1 ≤ z)
    (hzp : ∀ p ∈ P, z ^ 2 ≤ p) (t : ℕ) :
    resAvg B (fun x => kerMaj B n lab b x * tInd (t ≤ unlitCount n lab b P x)) ≤
      (z ^ t)⁻¹ * ∏ p ∈ lineSupp n lab,
        oaiA ^ (occ n lab p).card * ((occ n lab p).card + 2) / p := by
  refine (resAvg_kerMaj_unlit_le' B hlab0 hS b P hP hP2 hz hzp t).trans ?_
  have hzt : 0 < z ^ t := pow_pos (by linarith) t
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hzt.le)
  have hA := one_le_oaiA
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p _ => ?_
  gcongr
  norm_num

/-- `∏_{p∈P} A^{m_p}(m_p + 2) ≤ (3A)^{∑_{p∈P} m_p}` when every `m_p ≥ 1`. -/
theorem prod_occ_two_le (P : Finset ℕ) (m : ℕ → ℕ) (hm : ∀ p ∈ P, 1 ≤ m p) :
    ∏ p ∈ P, oaiA ^ m p * ((m p : ℝ) + 2) ≤ (3 * oaiA) ^ (∑ p ∈ P, m p) := by
  have hA := one_le_oaiA
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  rw [mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
  have key : ∀ k : ℕ, 1 ≤ k → k + 2 ≤ 3 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; norm_num
      · have := ih h
        rw [pow_succ]
        omega
  have h2 : ((m p + 2 : ℕ) : ℝ) ≤ ((3 ^ m p : ℕ) : ℝ) := by exact_mod_cast key (m p) (hm p hp)
  push_cast at h2
  exact h2

/-- `∏_{p∈U} A^{m_p}(m_p + 2) ≤ (3A)^{∑_{p∈U} m_p}` for the primes `U` of a line. -/
theorem prod_occ_two_le_lineSupp (n : ℕ) (lab : ℕ → ℕ) :
    ∏ p ∈ lineSupp n lab, oaiA ^ (occ n lab p).card * (((occ n lab p).card : ℝ) + 2) ≤
      (3 * oaiA) ^ (∑ p ∈ lineSupp n lab, (occ n lab p).card) := by
  refine prod_occ_two_le _ (fun p => (occ n lab p).card) fun p hp => ?_
  obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.1 hp
  exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, Nat.dvd_of_mem_primeFactors hpi⟩⟩

end

end GelfondSarnak.Morphic
