import GelfondSarnak.Morphic.OAITriangular

/-!
# Absolute reciprocal counting: the primewise majorant of OAI Lemma 13.6

OAI, Lemma 13.6, proof: "Drop the cutoffs and `W⁻¹`, which lie in `[0, 1]`. The powers of `A`
from core occurrences are at most `A^{ℓJ}`. A lit occurrence of `p`, or qualification of any
attached specification using `p`, fixes its residue and supplies at most `1/p`. ... An unlit core
occurrence vanishes; each unlit center occurrence supplies `θ/p` ... Independence of the prime
residue coordinates proves (13.5)."

Lean form. Lines are ℕ-indexed (`lab`, offsets `b`), with the bridge `lineOffset_eq_pathOff` to
the `Fin`-indexed lines of `OAIHighTrace`. The kernel is majorized by
`kerMaj = ∏_{i<n} γ_{e_i}(x + b_i)` (`abs_lineKernel_le_kerMaj`), which factors over the primes
of the labels (`kerMaj_eq_prod_occ`). Instead of recording lit/unlit statuses we use the pointwise
bound `∏_{i∈I} λ_p(x + b_i) ≤ A^{|I|} (∑_{i∈I} 1_{p ∣ x + b_i} + 1/p)`, whose average is
`A^{|I|}(|I| + 1)/p`; the statuses cost the factor `∏_p (|I_p| + 1) ≤ 2^{ℓJ}` instead of
`2^{ℓJ}` status patterns.

* `resAvg_kerMaj_mul_le`: `E[kerMaj ∏_{q∈T} χ_q] ≤ ∏_{p∈U∪T} A^{m_p}(m_p + 1)/p` for factors
  `0 ≤ χ_q ≤ 1_{q ∣ x + c_q}` (qualification of attached specifications);
* `prod_occ_le`: `∏_p A^{m_p}(m_p + 1) ≤ (2A)^{∑_p m_p}`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-! ### ℕ-indexed lines -/

/-- Extension of a `Fin n`-indexed label sequence to `ℕ` (by `1`). -/
def extLab {n : ℕ} {D : Finset ℕ} (e : Fin n → D) : ℕ → ℕ :=
  fun i => if hi : i < n then ((e ⟨i, hi⟩ : D) : ℕ) else 1

/-- Extension of a `Fin n`-indexed sign sequence to `ℕ`. -/
def extSgn {n : ℕ} (ε : Fin n → Bool) : ℕ → Bool :=
  fun i => if hi : i < n then ε ⟨i, hi⟩ else true

theorem lineOffset_eq_pathOff (h : ℕ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D)
    {j : ℕ} (hj : j ≤ n) : lineOffset h ε e j = pathOff h (extSgn ε) (extLab e) j := by
  set F : ℕ → ℤ := fun k => if k < j then oaiSgn (extSgn ε k) * (h : ℤ) * (extLab e k : ℤ) else 0
  have hF : ∀ i : Fin n, (if (i : ℕ) < j then lineStep h ε e i else 0) = F i := by
    intro i
    simp [F, lineStep, extSgn, extLab, i.2]
  unfold lineOffset pathOff
  rw [Finset.sum_filter, Finset.sum_congr rfl fun i _ => hF i, Fin.sum_univ_eq_sum_range F n,
    ← Finset.sum_range_add_sum_Ico _ hj]
  have e1 : ∑ k ∈ Finset.range j, F k =
      ∑ k ∈ Finset.range j, oaiSgn (extSgn ε k) * (h : ℤ) * (extLab e k : ℤ) :=
    Finset.sum_congr rfl fun k hk => by simp only [F, Finset.mem_range.1 hk, ↓reduceIte]
  have e2 : ∑ k ∈ Finset.Ico j n, F k = 0 := Finset.sum_eq_zero fun k hk => by
    have : ¬ k < j := by have := (Finset.mem_Ico.1 hk).1; omega
    simp only [F, this, ↓reduceIte]
  rw [e1, e2, add_zero]

theorem extLab_of_lt {n : ℕ} {D : Finset ℕ} (e : Fin n → D) {i : ℕ} (hi : i < n) :
    extLab e i = ((e ⟨i, hi⟩ : D) : ℕ) := by simp [extLab, hi]

theorem extLab_mem {n : ℕ} {D : Finset ℕ} (e : Fin n → D) {i : ℕ} (hi : i < n) :
    extLab e i ∈ D := by rw [extLab_of_lt e hi]; exact (e ⟨i, hi⟩).2

/-! ### The majorant of the kernel -/

theorem one_le_oaiA : 1 ≤ oaiA := by
  unfold oaiA; exact Real.one_le_exp (by unfold oaiKappa oaiEta oaiEps; norm_num)

theorem one_le_oaiW (B : ℝ) (x : ℤ) : 1 ≤ oaiW B x := by
  unfold oaiW
  have h1 : (1 : ℝ) ≤ ∏ p ∈ coreBand B, if (p : ℤ) ∣ x then 1 + oaiA else 1 := by
    calc (1 : ℝ) = ∏ p ∈ coreBand B, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p _ => by
        split_ifs
        · linarith [one_le_oaiA]
        · exact le_rfl
  have h2 : (1 : ℝ) ≤ ∏ p ∈ centerBand B, if (p : ℤ) ∣ x then (2 : ℝ) else 1 := by
    calc (1 : ℝ) = ∏ p ∈ centerBand B, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p _ => by
        split_ifs <;> norm_num
  nlinarith

/-- The majorant `∏_{i<n} γ_{e_i}(x + b_i)` of `|K_d(x)|`. -/
def kerMaj (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) (x : ℤ) : ℝ :=
  ∏ i ∈ Finset.range n, gammaW B (lab i) (x + b i)

theorem kerMaj_nonneg (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) (x : ℤ) :
    0 ≤ kerMaj B n lab b x :=
  Finset.prod_nonneg fun _ _ => gammaW_nonneg B _ _

/-- "Drop the cutoffs and `W⁻¹`, which lie in `[0, 1]`." -/
theorem abs_lineKernel_le_kerMaj (B : ℝ) (h : ℕ) {n : ℕ} {D : Finset ℕ} (w : ℕ → ℤ → ℝ)
    (hw : ∀ d, ∀ x, 0 ≤ w d x ∧ w d x ≤ 1) (ε : Fin n → Bool) (e : Fin n → D) (x : ℤ) :
    |lineKernel B h w ε e x| ≤ kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x := by
  unfold lineKernel kerMaj
  rw [Finset.abs_prod]
  set G : ℕ → ℝ := fun i => gammaW B (extLab e i) (x + pathOff h (extSgn ε) (extLab e) i)
  have hG : ∀ i : Fin n, gammaW B ((e i : D) : ℕ) (x + lineOffset h ε e i) = G i := by
    intro i
    simp only [G, extLab_of_lt e i.2, Fin.eta]
    rw [lineOffset_eq_pathOff h ε e i.2.le]
  rw [← Fin.prod_univ_eq_prod_range G n]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [← hG i, abs_div, abs_of_pos (oaiW_pos B _)]
  calc |edgeWeight B ((e i : D) : ℕ) (w (e i)) (x + lineOffset h ε e i)
        (x + lineOffset h ε e ((i : ℕ) + 1))| / oaiW B (x + lineOffset h ε e i)
      ≤ |edgeWeight B ((e i : D) : ℕ) (w (e i)) (x + lineOffset h ε e i)
        (x + lineOffset h ε e ((i : ℕ) + 1))| :=
        div_le_self (abs_nonneg _) (one_le_oaiW B _)
    _ ≤ _ := abs_edgeWeight_le_gammaW B _ (hw _) _ _

/-- The occurrences `{i < n : p ∣ e_i}` of a prime on a line. -/
def occ (n : ℕ) (lab : ℕ → ℕ) (p : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => p ∣ lab i)

/-- The primes of the labels of a line. -/
def lineSupp (n : ℕ) (lab : ℕ → ℕ) : Finset ℕ :=
  (Finset.range n).biUnion (fun i => (lab i).primeFactors)

theorem kerMaj_eq_prod_occ (B : ℝ) {n : ℕ} {lab : ℕ → ℕ} (hlab0 : ∀ i < n, lab i ≠ 0)
    (hS : ∀ i < n, (lab i).primeFactors ⊆ bandSet B) (b : ℕ → ℤ) (x : ℤ) :
    kerMaj B n lab b x =
      ∏ p ∈ lineSupp n lab, ∏ i ∈ occ n lab p, lamW B p (x + b i) := by
  unfold kerMaj
  rw [Finset.prod_congr rfl fun i hi => gammaW_eq_prod B
    (fun p hp => hS i (Finset.mem_range.1 hi) hp) (x + b i)]
  refine Finset.prod_comm' fun i p => ?_
  simp only [lineSupp, occ, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hp⟩
    exact ⟨⟨hi, Nat.dvd_of_mem_primeFactors hp⟩, ⟨i, hi, hp⟩⟩
  · rintro ⟨⟨hi, hpi⟩, ⟨i', hi', hp'⟩⟩
    exact ⟨hi, Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp', hpi, hlab0 i hi⟩⟩

/-! ### Primewise averages -/

theorem lamW_periodic (B : ℝ) (p : ℕ) (x : ℤ) : lamW B p (x + p) = lamW B p x := by
  unfold lamW
  have h : (p : ℤ) ∣ x + p ↔ (p : ℤ) ∣ x := by
    constructor
    · intro hd; have := dvd_sub hd (dvd_refl (p : ℤ)); simpa using this
    · intro hd; exact dvd_add hd (dvd_refl _)
  simp only [h]

theorem lamW_le (B : ℝ) (p : ℕ) (x : ℤ) : lamW B p x ≤ oaiA := by
  unfold lamW
  have hθ : 0 ≤ oaiTheta / p ∧ oaiTheta / p ≤ 1 / 4 := oaiTheta_div_le'
  have hA := one_le_oaiA
  split_ifs with h1 h2 h2
  · simp
  · simp; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [zero_sub, abs_neg, abs_of_nonneg hθ.1]; linarith

theorem lamW_unlit (B : ℝ) {p : ℕ} (hp : 0 < p) {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) :
    lamW B p x ≤ (p : ℝ)⁻¹ := by
  unfold lamW
  have hθ : 0 ≤ oaiTheta / p ∧ oaiTheta / p ≤ 1 / 4 := oaiTheta_div_le'
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  split_ifs
  · simp only [mul_zero]; positivity
  · simp only [zero_sub, abs_neg]
    rw [abs_of_nonneg hθ.1]
    unfold oaiTheta
    rw [div_eq_mul_inv]
    nlinarith [inv_pos.2 hp']

/-- The pointwise bound `∏_{i∈I} λ_p(x + b_i) ≤ A^{|I|} (∑_{i∈I} 1_{p ∣ x + b_i} + 1/p)`. -/
theorem prod_lamW_le (B : ℝ) {p : ℕ} (hp : 0 < p) {I : Finset ℕ} (hI : I.Nonempty)
    (b : ℕ → ℤ) (x : ℤ) :
    ∏ i ∈ I, lamW B p (x + b i) ≤
      oaiA ^ I.card * (∑ i ∈ I, (if (p : ℤ) ∣ x + b i then (1 : ℝ) else 0) + (p : ℝ)⁻¹) := by
  have hA := one_le_oaiA
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hprodA : ∏ i ∈ I, lamW B p (x + b i) ≤ oaiA ^ I.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => lamW_nonneg B p _) fun i _ => lamW_le B p _
  by_cases hlit : ∃ i ∈ I, (p : ℤ) ∣ x + b i
  · obtain ⟨i₀, hi₀, hd⟩ := hlit
    have h1 : (1 : ℝ) ≤ ∑ i ∈ I, (if (p : ℤ) ∣ x + b i then (1 : ℝ) else 0) := by
      calc (1 : ℝ) = if (p : ℤ) ∣ x + b i₀ then 1 else 0 := by simp [hd]
        _ ≤ _ := Finset.single_le_sum (f := fun i => if (p : ℤ) ∣ x + b i then (1 : ℝ) else 0)
            (fun i _ => by split_ifs <;> norm_num) hi₀
    have hApos : 0 < oaiA ^ I.card := pow_pos (by linarith) _
    calc ∏ i ∈ I, lamW B p (x + b i) ≤ oaiA ^ I.card := hprodA
      _ ≤ oaiA ^ I.card * (∑ i ∈ I, (if (p : ℤ) ∣ x + b i then (1 : ℝ) else 0) + (p : ℝ)⁻¹) := by
        have : (1 : ℝ) ≤ ∑ i ∈ I, (if (p : ℤ) ∣ x + b i then (1 : ℝ) else 0) + (p : ℝ)⁻¹ := by
          have := inv_pos.2 hp'; linarith
        nlinarith
  · push Not at hlit
    obtain ⟨i₀, hi₀⟩ := hI
    rw [← Finset.mul_prod_erase I _ hi₀]
    have h1 : lamW B p (x + b i₀) ≤ (p : ℝ)⁻¹ := lamW_unlit B hp (hlit i₀ hi₀)
    have h2 : ∏ i ∈ I.erase i₀, lamW B p (x + b i) ≤ oaiA ^ I.card := by
      calc ∏ i ∈ I.erase i₀, lamW B p (x + b i) ≤ ∏ i ∈ I.erase i₀, oaiA :=
            Finset.prod_le_prod₀ (fun i _ => lamW_nonneg B p _) fun i _ => lamW_le B p _
        _ = oaiA ^ (I.erase i₀).card := Finset.prod_const _
        _ ≤ oaiA ^ I.card := pow_le_pow_right₀ hA (Finset.card_erase_le)
    have hsum : ∑ i ∈ I, (if (p : ℤ) ∣ x + b i then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hlit i hi]
    rw [hsum, zero_add]
    calc lamW B p (x + b i₀) * ∏ i ∈ I.erase i₀, lamW B p (x + b i)
        ≤ (p : ℝ)⁻¹ * oaiA ^ I.card :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => lamW_nonneg B p _) (by positivity)
      _ = oaiA ^ I.card * (p : ℝ)⁻¹ := by ring

/-- The primewise average: `p⁻¹ ∑_{r<p} (∏_{i∈I} λ_p(r + b_i)) χ(r) ≤ A^{|I|}(|I| + 1)/p` when
`I ≠ ∅` or `χ ≤ 1_{p ∣ · + c}`. -/
theorem avg_prod_lamW_le (B : ℝ) {p : ℕ} (hp : 0 < p) (I : Finset ℕ) (b : ℕ → ℤ)
    (χ : ℤ → ℝ) (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hcase : I.Nonempty ∨ ∃ c : ℤ, ∀ x, χ x ≤ if (p : ℤ) ∣ x + c then 1 else 0) :
    (p : ℝ)⁻¹ * ∑ r ∈ Finset.range p, (∏ i ∈ I, lamW B p ((r : ℤ) + b i)) * χ r ≤
      oaiA ^ I.card * (I.card + 1) / p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hA := one_le_oaiA
  rcases hcase with hI | ⟨c, hc⟩
  · have hpt : ∀ r ∈ Finset.range p, (∏ i ∈ I, lamW B p ((r : ℤ) + b i)) * χ r ≤
        oaiA ^ I.card * (∑ i ∈ I, (if (p : ℤ) ∣ (r : ℤ) + b i then (1 : ℝ) else 0) +
          (p : ℝ)⁻¹) := fun r _ => by
      calc (∏ i ∈ I, lamW B p ((r : ℤ) + b i)) * χ r ≤ ∏ i ∈ I, lamW B p ((r : ℤ) + b i) :=
            mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => lamW_nonneg B p _) (hχ1 _)
        _ ≤ _ := prod_lamW_le B hp hI b r
    have hsum : ∑ r ∈ Finset.range p, oaiA ^ I.card *
        (∑ i ∈ I, (if (p : ℤ) ∣ (r : ℤ) + b i then (1 : ℝ) else 0) + (p : ℝ)⁻¹) =
        oaiA ^ I.card * (I.card + 1) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
      rw [Finset.sum_congr rfl fun i _ => sum_range_ind_dvd_add hp (b i)]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      field_simp
    calc (p : ℝ)⁻¹ * ∑ r ∈ Finset.range p, (∏ i ∈ I, lamW B p ((r : ℤ) + b i)) * χ r
        ≤ (p : ℝ)⁻¹ * (oaiA ^ I.card * (I.card + 1)) := by
          rw [← hsum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = _ := by ring
  · have hpt : ∀ r ∈ Finset.range p, (∏ i ∈ I, lamW B p ((r : ℤ) + b i)) * χ r ≤
        oaiA ^ I.card * (if (p : ℤ) ∣ (r : ℤ) + c then (1 : ℝ) else 0) := fun r _ => by
      have h1 : ∏ i ∈ I, lamW B p ((r : ℤ) + b i) ≤ oaiA ^ I.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => lamW_nonneg B p _) fun i _ => lamW_le B p _
      exact mul_le_mul h1 (hc r) (hχ0 r) (pow_nonneg (by linarith) _)
    calc (p : ℝ)⁻¹ * ∑ r ∈ Finset.range p, (∏ i ∈ I, lamW B p ((r : ℤ) + b i)) * χ r
        ≤ (p : ℝ)⁻¹ * ∑ r ∈ Finset.range p,
            oaiA ^ I.card * (if (p : ℤ) ∣ (r : ℤ) + c then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = oaiA ^ I.card / p := by
          rw [← Finset.mul_sum, sum_range_ind_dvd_add hp c]; field_simp
      _ ≤ oaiA ^ I.card * (I.card + 1) / p := by
          gcongr
          have : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
          nlinarith [pow_pos (show (0 : ℝ) < oaiA by linarith) I.card]

/-- `E ∏_{p∈T} φ_p ≤ ∏_{p∈T} c_p` for nonnegative factors of period `p` with primewise averages
`p⁻¹ ∑_{r<p} φ_p(r) ≤ c_p`. -/
theorem resAvg_prod_le (B : ℝ) {T : Finset ℕ} (hT : T ⊆ bandSet B) (φ : ℕ → ℤ → ℝ)
    (hφ : ∀ p ∈ T, ∀ n, φ p (n + p) = φ p n) (c : ℕ → ℝ)
    (hφc : ∀ p ∈ T, (p : ℝ)⁻¹ * ∑ r ∈ Finset.range p, φ p r ≤ c p)
    (hφ0 : ∀ p ∈ T, ∀ n, 0 ≤ φ p n) :
    resAvg B (fun n => ∏ p ∈ T, φ p n) ≤ ∏ p ∈ T, c p := by
  rw [resAvg_prod_periodic B hT φ hφ]
  exact Finset.prod_le_prod₀ (fun p hp => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun r _ => hφ0 p hp r)) hφc

/-- OAI Lemma 13.6, inequality (13.5), primewise form: for attached factors
`0 ≤ χ_q ≤ 1_{q ∣ x + c_q}` of period `q` (qualification conditions),
`E[kerMaj ∏_{q∈T} χ_q] ≤ ∏_{p∈U∪T} A^{m_p}(m_p + 1)/p`, `m_p = |occ p|`. -/
theorem resAvg_kerMaj_mul_le (B : ℝ) {n : ℕ} {lab : ℕ → ℕ} (hlab0 : ∀ i < n, lab i ≠ 0)
    (hS : ∀ i < n, (lab i).primeFactors ⊆ bandSet B) (b : ℕ → ℤ) {T : Finset ℕ}
    (hT : T ⊆ bandSet B) (χ : ℕ → ℤ → ℝ) (hχ0 : ∀ q ∈ T, ∀ x, 0 ≤ χ q x)
    (hχ1 : ∀ q ∈ T, ∀ x, χ q x ≤ 1) (hχper : ∀ q ∈ T, ∀ x, χ q (x + q) = χ q x)
    (hχc : ∀ q ∈ T, ∃ c : ℤ, ∀ x, χ q x ≤ if (q : ℤ) ∣ x + c then 1 else 0) :
    resAvg B (fun x => kerMaj B n lab b x * ∏ q ∈ T, χ q x) ≤
      ∏ p ∈ lineSupp n lab ∪ T,
        oaiA ^ (occ n lab p).card * ((occ n lab p).card + 1) / p := by
  set U := lineSupp n lab
  have hUS : U ⊆ bandSet B := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.1 hp
    exact hS i (Finset.mem_range.1 hi) hpi
  set Φ : ℕ → ℤ → ℝ := fun p x =>
    (∏ i ∈ occ n lab p, lamW B p (x + b i)) * (if p ∈ T then χ p x else 1)
  have hocc_empty : ∀ p ∈ T, p ∉ U → occ n lab p = ∅ := by
    intro p hpT hp
    ext i
    simp only [occ, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
      not_and]
    intro hi hpi
    exact hp (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi,
      Nat.mem_primeFactors.2 ⟨bandSet_prime (hT hpT), hpi, hlab0 i hi⟩⟩)
  have hocc_ne : ∀ p ∈ U, (occ n lab p).Nonempty := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.1 hp
    exact ⟨i, Finset.mem_filter.2 ⟨hi, Nat.dvd_of_mem_primeFactors hpi⟩⟩
  have hfac : ∀ x, kerMaj B n lab b x * ∏ q ∈ T, χ q x = ∏ p ∈ U ∪ T, Φ p x := by
    intro x
    simp only [Φ]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.union_inter_cancel_right,
      kerMaj_eq_prod_occ B hlab0 hS b x]
    congr 1
    refine Finset.prod_subset Finset.subset_union_left fun p hpUT hpU => ?_
    have hpT : p ∈ T := by
      rcases Finset.mem_union.1 hpUT with h | h
      · exact absurd h hpU
      · exact h
    rw [hocc_empty p hpT hpU, Finset.prod_empty]
  rw [show (fun x => kerMaj B n lab b x * ∏ q ∈ T, χ q x) = fun x => ∏ p ∈ U ∪ T, Φ p x from
    funext hfac]
  have hUT : U ∪ T ⊆ bandSet B := Finset.union_subset hUS hT
  refine resAvg_prod_le B hUT Φ ?_ _ ?_ ?_
  · intro p hp x
    simp only [Φ]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [show x + p + b i = (x + b i) + p by ring, lamW_periodic]
    · split_ifs with hpT
      · exact hχper p hpT x
      · rfl
  · intro p hp
    have hp0 : 0 < p := (bandSet_prime (hUT hp)).pos
    refine avg_prod_lamW_le B hp0 _ b (fun x => if p ∈ T then χ p x else 1) ?_ ?_ ?_
    · intro x; split_ifs with hpT
      · exact hχ0 p hpT x
      · exact zero_le_one
    · intro x; split_ifs with hpT
      · exact hχ1 p hpT x
      · exact le_rfl
    · by_cases hpU : p ∈ U
      · exact Or.inl (hocc_ne p hpU)
      · have hpT : p ∈ T := by
          rcases Finset.mem_union.1 hp with h | h
          · exact absurd h hpU
          · exact h
        obtain ⟨c, hc⟩ := hχc p hpT
        exact Or.inr ⟨c, fun x => by simp only [hpT, ↓reduceIte]; exact hc x⟩
  · intro p hp x
    simp only [Φ]
    refine mul_nonneg (Finset.prod_nonneg fun i _ => lamW_nonneg B p _) ?_
    split_ifs with hpT
    · exact hχ0 p hpT x
    · exact zero_le_one

/-- `∏_{p∈P} A^{m_p}(m_p + 1) ≤ (2A)^{∑_{p∈P} m_p}`. -/
theorem prod_occ_le (P : Finset ℕ) (m : ℕ → ℕ) :
    ∏ p ∈ P, oaiA ^ m p * ((m p : ℝ) + 1) ≤ (2 * oaiA) ^ (∑ p ∈ P, m p) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun p _ => by
    have := one_le_oaiA; positivity) fun p _ => ?_
  rw [mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith [one_le_oaiA]) _)
  have : ((m p : ℝ) + 1) ≤ 2 ^ m p := by
    have := Nat.lt_two_pow_self (n := m p)
    have h2 : (m p : ℝ) + 1 ≤ ((2 ^ m p : ℕ) : ℝ) := by exact_mod_cast this
    simpa using h2
  exact this

/-- `∑_{p∈U} m_p = ∑_{i<n} ω(e_i)` for the primes of the labels. -/
theorem sum_card_occ (n : ℕ) (lab : ℕ → ℕ) (hlab0 : ∀ i < n, lab i ≠ 0) :
    ∑ p ∈ lineSupp n lab, (occ n lab p).card =
      ∑ i ∈ Finset.range n, (lab i).primeFactors.card := by
  simp only [occ, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp only [lineSupp, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨a, -, hpa⟩, hpi⟩
    exact Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hpa, hpi,
      hlab0 i (Finset.mem_range.1 hi)⟩
  · intro hp
    exact ⟨⟨i, Finset.mem_range.1 hi, hp⟩, Nat.dvd_of_mem_primeFactors hp⟩

end

end GelfondSarnak.Morphic
