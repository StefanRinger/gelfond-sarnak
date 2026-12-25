import GelfondSarnak.Morphic.OAIExceptionalClass
import GelfondSarnak.Morphic.OAIUnlitSaving

/-!
# Many unlit repeated center occurrences: OAI Lemma 13.6 summed over all closed lines

OAI, Lemma 13.6, proof: "If all its `m ≥ 2` line occurrences are unlit, they supply `p^{−m}`,
saving at least `p^{−(m−1)}` beyond the displayed majorant ... At least `t₀` repeated-unlit
occurrences therefore save `P₀^{−t₀/2}`." OAI, Proposition 14.1 / Lemma 14.3, proof: "By
Lemma 13.6, those with at least `t₀` unlit repeated center occurrences have the asserted
negligible total."

Lean form. Here `t₀ = ⌈B^{4ε}⌉` (`oaiT0`) and the repeated center primes of a line are the center
primes with at least two occurrences (`repCenter`). With `z = exp(B^{1−ε}/2)`, so that
`z² = P₀ < p` for every band prime, the unlit saving `resAvg_kerMaj_unlit_le'` gives per line

`E[kerMaj 1{t₀ ≤ U}] ≤ z^{−t₀} (2A)^{nJ} ∏_{p used} 1/p` (`resAvg_kerMaj_unlit_line_le`),

and summing over signs and labels as in `sum_class_le` (`sum_lines_prod_inv_le`,
`sum_unlit_le`) gives `2^n (2A)^{nJ} (nJ+1)^{1+Jn} max(1,v)^{nJ} z^{−t₀}`. Since
`z^{−t₀} ≤ ((2 + B)/P₀)^{⌊t₀/2⌋}` and `⌊t₀/2⌋ ≥ B^{2ε}`, the numerics `class_bound_small` of
OAI Lemma 13.7 (with one description and `M = 0`) apply (`unlitClass_numerics`), and
`unlitClass_small` bounds the total by `exp(−B^{1+ε/2})` for large `B`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-- `t₀ = ⌈B^{4ε}⌉` (OAI (13.x)/(14.x)). -/
noncomputable def oaiT0 (B : ℝ) : ℕ := ⌈B ^ (4 * oaiEps)⌉₊

/-- Repeated center primes of a line: center primes occurring on at least two steps. -/
def repCenter (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) : Finset ℕ :=
  (lineSupp n lab).filter fun p => p ∈ centerBand B ∧ 2 ≤ (occ n lab p).card

/-- The primewise factors of a line: `∏_{p∈U} A^{m_p}(m_p + 1)/p ≤ (2A)^{nJ} ∏_{p used} 1/p`. -/
theorem prod_line_occ_le {B : ℝ} {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J) {n : ℕ}
    (e : Fin n → D) :
    ∏ p ∈ lineSupp n (extLab e),
        oaiA ^ (occ n (extLab e) p).card * ((occ n (extLab e) p).card + 1) / p ≤
      (2 * oaiA) ^ (n * J) * ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹ := by
  have hlab0 : ∀ i < n, extLab e i ≠ 0 := by
    intro i hi
    rw [extLab_of_lt e hi]
    exact (hD _ (e ⟨i, hi⟩).2).1.ne_zero
  set U := lineSupp n (extLab e)
  set m : ℕ → ℕ := fun p => (occ n (extLab e) p).card
  have hsplit : ∏ p ∈ U, oaiA ^ m p * ((m p : ℝ) + 1) / p =
      (∏ p ∈ U, oaiA ^ m p * ((m p : ℝ) + 1)) * ∏ p ∈ U, (p : ℝ)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [div_eq_mul_inv]
  have hsum : ∑ p ∈ U, m p ≤ n * J := by
    rw [sum_card_occ n (extLab e) hlab0]
    calc ∑ i ∈ Finset.range n, (extLab e i).primeFactors.card ≤ ∑ _i ∈ Finset.range n, J := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [extLab_of_lt e (Finset.mem_range.1 hi)]
          exact (hD _ (e ⟨i, Finset.mem_range.1 hi⟩).2).2.2
      _ = n * J := by simp
  have hA : (1 : ℝ) ≤ 2 * oaiA := by linarith [one_le_oaiA]
  rw [hsplit, ← lineSupp_extLab]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun p _ => by positivity)
  exact (prod_occ_le U m).trans (pow_le_pow_right₀ hA hsum)

/-- OAI Lemma 13.6 for one line, with `z = exp(B^{1−ε}/2)` and the repeated center primes:
`E[kerMaj 1{t ≤ U}] ≤ z^{−t} (2A)^{nJ} ∏_{p used} 1/p`. -/
theorem resAvg_kerMaj_unlit_line_le {B : ℝ} (hB : 1 ≤ B) {D : Finset ℕ} {J : ℕ}
    (hD : LabelsOK B D J) {n : ℕ} (e : Fin n → D) (b : ℕ → ℤ) (t : ℕ) :
    resAvg B (fun x => kerMaj B n (extLab e) b x *
        tInd (t ≤ unlitCount n (extLab e) b (repCenter B n (extLab e)) x)) ≤
      (Real.exp (B ^ (1 - oaiEps) / 2) ^ t)⁻¹ *
        ((2 * oaiA) ^ (n * J) * ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹) := by
  have hlab0 : ∀ i < n, extLab e i ≠ 0 := by
    intro i hi
    rw [extLab_of_lt e hi]
    exact (hD _ (e ⟨i, hi⟩).2).1.ne_zero
  have hS : ∀ i < n, (extLab e i).primeFactors ⊆ bandSet B := by
    intro i hi
    rw [extLab_of_lt e hi]
    exact (hD _ (e ⟨i, hi⟩).2).2.1
  have hX0 : 0 ≤ B ^ (1 - oaiEps) := Real.rpow_nonneg (by linarith) _
  have hz1 : 1 ≤ Real.exp (B ^ (1 - oaiEps) / 2) := Real.one_le_exp (by linarith)
  have hz2 : Real.exp (B ^ (1 - oaiEps) / 2) ^ 2 = oaiP0 B := by
    rw [sq, ← Real.exp_add]
    unfold oaiP0
    congr 1
    ring
  have hzp : ∀ p ∈ repCenter B n (extLab e), Real.exp (B ^ (1 - oaiEps) / 2) ^ 2 ≤ p := by
    intro p hp
    have hpc : p ∈ centerBand B := (Finset.mem_filter.1 hp).2.1
    rw [hz2]
    exact (oaiP0_lt_of_mem_bandSet' hB (Finset.mem_union_right _ hpc)).le
  have hP : repCenter B n (extLab e) ⊆ lineSupp n (extLab e) := Finset.filter_subset _ _
  have hP2 : ∀ p ∈ repCenter B n (extLab e), 2 ≤ (occ n (extLab e) p).card :=
    fun p hp => (Finset.mem_filter.1 hp).2.2
  refine (resAvg_kerMaj_unlit_le' B hlab0 hS b _ hP hP2 hz1 hzp t).trans ?_
  exact mul_le_mul_of_nonneg_left (prod_line_occ_le hD e) (by positivity)

/-- Counting closed lines as in `sum_class_le` without tests:
`∑_e ∏_{p used} 1/p ≤ (nJ+1)^{1+Jn} max(1,v)^{nJ}`, `v = ∑_{q∈S} 1/q`. -/
theorem sum_lines_prod_inv_le {B : ℝ} {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J) (n : ℕ) :
    ∑ e : Fin n → D, ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹ ≤
      (((n * J : ℕ) : ℝ) + 1) ^ (1 + J * n) *
        (max 1 (∑ q ∈ bandSet B, (q : ℝ)⁻¹)) ^ (n * J) := by
  set v := ∑ q ∈ bandSet B, (q : ℝ)⁻¹ with hv_def
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun q _ => by positivity
  have hV1 : (1 : ℝ) ≤ max 1 v := le_max_left _ _
  have hE : ∀ lab ∈ (Finset.univ : Finset (Fin n → D)).image labTup, ∀ k,
      Squarefree (lab k) ∧ (lab k).primeFactors ⊆ bandSet B ∧ (lab k).primeFactors.card ≤ J := by
    intro lab hlab k
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hlab
    exact hD _ (e k).2
  have hstep2 : ∑ e : Fin n → D, (1 : ℝ) * ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹ ≤
      ∑ x ∈ encSpace B n J, (1 : ℝ) * ∏ j, (x.2.2 j : ℝ)⁻¹ := by
    rw [← Finset.sum_image (f := fun lab => (1 : ℝ) * ∏ p ∈ tupSupp lab, (p : ℝ)⁻¹)
      (fun a _ b _ hab => labTup_injective hab)]
    exact sum_tuple_enc_le B J _ hE (fun _ => 1) (fun _ => zero_le_one)
  have hinner : ∀ r ∈ Finset.range (n * J + 1),
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B), (1 : ℝ) * ∏ j, (f j : ℝ)⁻¹ ≤
        (max 1 v) ^ (n * J) := by
    intro r hr
    have hrn : r ≤ n * J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    have heq : ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B),
        (1 : ℝ) * ∏ j, (f j : ℝ)⁻¹ = v ^ r := by
      simp only [one_mul]
      exact (Finset.sum_pow' (bandSet B) (fun q : ℕ => (q : ℝ)⁻¹) r).symm
    rw [heq]
    calc v ^ r ≤ (max 1 v) ^ r := pow_le_pow_left₀ hv0 (le_max_right _ _) _
      _ ≤ (max 1 v) ^ (n * J) := pow_le_pow_right₀ hV1 hrn
  calc ∑ e : Fin n → D, ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹
      = ∑ e : Fin n → D, (1 : ℝ) * ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹ := by
        simp only [one_mul]
    _ ≤ ∑ x ∈ encSpace B n J, (1 : ℝ) * ∏ j, (x.2.2 j : ℝ)⁻¹ := hstep2
    _ = ∑ r ∈ Finset.range (n * J + 1), ∑ s ∈ shapes (N := n) r J,
          ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B), (1 : ℝ) * ∏ j, (f j : ℝ)⁻¹ :=
        sum_encSpace_eq B n J _
    _ ≤ ∑ r ∈ Finset.range (n * J + 1), ∑ _s ∈ shapes (N := n) r J, (max 1 v) ^ (n * J) :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun _ _ => hinner r hr
    _ ≤ ∑ _r ∈ Finset.range (n * J + 1),
          (((n * J : ℕ) : ℝ) + 1) ^ (J * n) * (max 1 v) ^ (n * J) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hrn : r ≤ n * J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
        have hc := card_shapes_le (N := n) r J
        have hc' : ((shapes (N := n) r J).card : ℝ) ≤ (((n * J : ℕ) : ℝ) + 1) ^ (J * n) := by
          refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ _)
          have : (r : ℝ) ≤ ((n * J : ℕ) : ℝ) := by exact_mod_cast hrn
          linarith
        exact mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = (((n * J : ℕ) : ℝ) + 1) ^ (1 + J * n) * (max 1 v) ^ (n * J) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_add, pow_one]
        push_cast
        ring

/-- OAI Lemma 13.6 summed over all closed lines: with `z = exp(B^{1−ε}/2)`,
`∑_{ε,e} E[kerMaj 1{t ≤ U}] ≤ 2^n (2A)^{nJ} (nJ+1)^{1+Jn} max(1,v)^{nJ} z^{−t}`, `U` the number
of unlit occurrences of the repeated center primes. -/
theorem sum_unlit_le {B : ℝ} (hB : 1 ≤ B) (h : ℕ) {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J)
    (n t : ℕ) :
    ∑ ε : Fin n → Bool, ∑ e : Fin n → D,
        resAvg B (fun x => kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
          tInd (t ≤ unlitCount n (extLab e) (pathOff h (extSgn ε) (extLab e))
            (repCenter B n (extLab e)) x)) ≤
      2 ^ n * ((2 * oaiA) ^ (n * J) * (((n * J : ℕ) : ℝ) + 1) ^ (1 + J * n) *
        (max 1 (∑ q ∈ bandSet B, (q : ℝ)⁻¹)) ^ (n * J) *
          (Real.exp (B ^ (1 - oaiEps) / 2) ^ t)⁻¹) := by
  set Z := (Real.exp (B ^ (1 - oaiEps) / 2) ^ t)⁻¹ with hZ_def
  have hZ0 : 0 ≤ Z := by positivity
  have hA : (0 : ℝ) ≤ 2 * oaiA := by linarith [one_le_oaiA]
  rw [show (2 : ℝ) ^ n = ∑ _ε : Fin n → Bool, (1 : ℝ) by simp [Finset.card_univ]]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ε _ => ?_
  rw [one_mul]
  calc ∑ e : Fin n → D,
        resAvg B (fun x => kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
          tInd (t ≤ unlitCount n (extLab e) (pathOff h (extSgn ε) (extLab e))
            (repCenter B n (extLab e)) x))
      ≤ ∑ e : Fin n → D,
          Z * ((2 * oaiA) ^ (n * J) * ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹) :=
        Finset.sum_le_sum fun e _ => resAvg_kerMaj_unlit_line_le hB hD e _ t
    _ = Z * (2 * oaiA) ^ (n * J) * ∑ e : Fin n → D, ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
    _ ≤ Z * (2 * oaiA) ^ (n * J) * ((((n * J : ℕ) : ℝ) + 1) ^ (1 + J * n) *
          (max 1 (∑ q ∈ bandSet B, (q : ℝ)⁻¹)) ^ (n * J)) :=
        mul_le_mul_of_nonneg_left (sum_lines_prod_inv_le hD n)
          (mul_nonneg hZ0 (pow_nonneg hA _))
    _ = _ := by ring

/-- Numerics for the unlit class: once `n ≤ 3B` and `J ≤ C log B`, the bound of `sum_unlit_le`
with `t = t₀` is at most `exp(−B^{1+ε/2})`. Reduced to `class_bound_small` with one description,
`M = 0` and `K = ⌊t₀/2⌋ ≥ B^{2ε}`, using `z^{−t₀} ≤ ((2 + B)/P₀)^K`. -/
theorem unlitClass_numerics (C : ℝ) (hC : 1 ≤ C) : ∀ᶠ B : ℝ in atTop, ∀ n J : ℕ,
    (n : ℝ) ≤ 3 * B → (J : ℝ) ≤ C * Real.log B →
    2 ^ n * ((2 * oaiA) ^ (n * J) * (((n * J : ℕ) : ℝ) + 1) ^ (1 + J * n) *
        (max 1 (∑ q ∈ bandSet B, (q : ℝ)⁻¹)) ^ (n * J) *
          (Real.exp (B ^ (1 - oaiEps) / 2) ^ oaiT0 B)⁻¹) ≤
      Real.exp (-B ^ (1 + oaiEps / 2)) := by
  have hε0 : 0 < oaiEps := by unfold oaiEps; norm_num
  filter_upwards [class_bound_small C hC,
    (tendsto_rpow_atTop (by positivity : 0 < 2 * oaiEps)).eventually_ge_atTop (3 : ℝ),
    eventually_ge_atTop (1 : ℝ)] with B hnum hB3 hB1
  intro n J hn hJ
  have hB0 : 0 < B := by linarith
  have hX0 : 0 ≤ B ^ (1 - oaiEps) := Real.rpow_nonneg hB0.le _
  have hL0 : 0 ≤ Real.log B := Real.log_nonneg hB1
  -- `K = ⌊t₀/2⌋ ≥ B^{2ε}`
  have ht1 : B ^ (4 * oaiEps) ≤ (oaiT0 B : ℝ) := Nat.le_ceil _
  have htK : oaiT0 B ≤ 2 * (oaiT0 B / 2) + 1 := by omega
  have htK' : 2 * (oaiT0 B / 2) ≤ oaiT0 B := by omega
  have hK : B ^ (2 * oaiEps) ≤ ((oaiT0 B / 2 : ℕ) : ℝ) := by
    have h4 : B ^ (4 * oaiEps) = (B ^ (2 * oaiEps)) ^ 2 := by
      rw [sq, ← Real.rpow_add hB0]; congr 1; ring
    have h5 : (oaiT0 B : ℝ) ≤ 2 * ((oaiT0 B / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast htK
    nlinarith
  -- the saving: `z^{−t₀} ≤ ((0 + 2 + B)/P₀)^K`
  have hsave : (Real.exp (B ^ (1 - oaiEps) / 2) ^ oaiT0 B)⁻¹ ≤
      ((0 + 2 + B) / oaiP0 B) ^ (oaiT0 B / 2) := by
    have h1 : Real.exp (-B ^ (1 - oaiEps)) ≤ (0 + 2 + B) / oaiP0 B := by
      unfold oaiP0
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h2 : (2 * ((oaiT0 B / 2 : ℕ) : ℝ)) ≤ (oaiT0 B : ℝ) := by exact_mod_cast htK'
    calc (Real.exp (B ^ (1 - oaiEps) / 2) ^ oaiT0 B)⁻¹
        = Real.exp (-((oaiT0 B : ℝ) * (B ^ (1 - oaiEps) / 2))) := by
          rw [← Real.exp_nat_mul, Real.exp_neg]
      _ ≤ Real.exp (((oaiT0 B / 2 : ℕ) : ℝ) * (-B ^ (1 - oaiEps))) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = Real.exp (-B ^ (1 - oaiEps)) ^ (oaiT0 B / 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
  have hD1 : ((1 : ℕ) : ℝ) ≤ Real.exp (C * B * Real.log B ^ 2) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (mul_nonneg (mul_nonneg (by linarith) hB0.le) (sq_nonneg _))
  have hM : (0 : ℝ) ≤ C * B * Real.log B :=
    mul_nonneg (mul_nonneg (by linarith) hB0.le) hL0
  have hfin := hnum n J 1 (oaiT0 B / 2) 0 hn hJ hD1 hK le_rfl hM
  refine le_trans ?_ hfin
  rw [Nat.cast_one, mul_one]
  have hA : (0 : ℝ) ≤ 2 * oaiA := by linarith [one_le_oaiA]
  have hV0 : (0 : ℝ) ≤ max 1 (∑ q ∈ bandSet B, (q : ℝ)⁻¹) :=
    le_trans zero_le_one (le_max_left _ _)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsave ?_) (by positivity)
  exact mul_nonneg (mul_nonneg (pow_nonneg hA _) (by positivity)) (pow_nonneg hV0 _)

/-- OAI Lemma 14.3, first step: lines with at least `t₀` unlit repeated center occurrences have
total contribution at most `exp(-B^{1+ε/2})`. -/
theorem unlitClass_small (h : ℕ) (τ C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      ∑ ε : Fin (oaiEll B) → Bool, ∑ e : Fin (oaiEll B) → D,
        resAvg B (fun x => kerMaj B (oaiEll B) (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
          tInd (oaiT0 B ≤ unlitCount (oaiEll B) (extLab e) (pathOff h (extSgn ε) (extLab e))
            (repCenter B (oaiEll B) (extLab e)) x)) ≤
        Real.exp (-B ^ (1 + oaiEps / 2)) := by
  have hC'1 : 1 ≤ 2 * C₀ := by linarith
  filter_upwards [unlitClass_numerics (2 * C₀) hC'1, eventually_ge_atTop (Real.exp 1)]
    with B hnum hBe
  intro H D hD
  have hB1 : 1 ≤ B := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hBe
  have hL1 : 1 ≤ Real.log B := by
    have := Real.log_le_log (Real.exp_pos 1) hBe
    rwa [Real.log_exp] at this
  have hDok := labelsOK_of_admissible hD
  refine (sum_unlit_le hB1 h hDok (oaiEll B) (oaiT0 B)).trans
    (hnum (oaiEll B) (oaiJ C₀ B) ?_ ?_)
  · unfold oaiEll
    push_cast
    have := Nat.floor_le (show 0 ≤ B by linarith)
    linarith
  · have := oaiJ_le (by linarith : (0 : ℝ) ≤ C₀) hB1
    nlinarith

end

end GelfondSarnak.Morphic
