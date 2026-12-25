import GelfondSarnak.PisotNumeration.CQuadLegal

/-!
# Lemma `c:quadratic-reflection` for positive norm

Paper, Appendix `pisot.tex`, Lemma `c:quadratic-reflection`: "For positive norm,
`e_{−i}(v) = e_i(v)`, `S(v) = ∑_i e_i(v) = 2Z(v) − e_0(v)`, `Z(v) = ∑_{i ≥ 0} e_i(v)`."
Proof: "conjugating a finite expansion reverses its indices and preserves its value `v`. The
forbidden words are palindromes, so the reversed padded word is legal. Uniqueness of the finite
greedy expansion gives `e_{−i}(v) = e_i(v)`."

* `cquad_reflect`: `e_{−i}(v) = e_i(v)` for every integer `v ≥ 0` and `σ = 1`;
* `cquad_S_eq`: `S(v) = 2Z(v) − e_0(v)`;
* `cquad_lift`: the remainder at height `1` is `r_1(v) = m + kβ ∈ ℤ[β]` with
  `vβ − (m + kγ) = βr_0(v)` (the lift `(−r_1, y_1)` of `p_1(v)` in the coding rectangles of
  Lemma `c:quadratic-finiteness`, `y_1 = ∑_{i ≥ 1} e_iγ^{i−1} = βr_0`);
* `cquad_lift_valid`: this lift lies in the reflected rectangles with the half-open conventions
  `0 ≤ r_1 < 1`, `0 ≤ y_1 < β`, `y_1 ≠ β − 1`, `¬(r_1 ≥ c ∧ y_1 > β − 1)`, and
  `e_0(v) = ⌊βr_1(v)⌋`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Polynomial Finset

/-- Reindexing a window below `0`: `∑_{i<N} F(−N + i) = ∑_{k<N} F(−(k+1))`. -/
theorem cq_sum_neg_reflect (F : ℤ → ℝ) (N : ℕ) :
    ∑ i ∈ range N, F (-(N : ℤ) + i) = ∑ k ∈ range N, F (-((k : ℤ) + 1)) := by
  rw [← sum_range_reflect (fun k => F (-((k : ℤ) + 1))) N]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

theorem cqTail_mul {β : ℝ} (hb : 0 < β) (f : ℤ → ℕ) (lo hi : ℤ) :
    cqTail β f lo hi * β ^ hi = ∑ i ∈ range (hi - lo).toNat, (f (lo + i) : ℝ) * β ^ (lo + i) := by
  unfold cqTail
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← zpow_add₀ hb.ne']; congr 2; ring

namespace CQuadData

variable (q : CQuadData)

theorem pos_gamma_pow (h : q.σ = 1) (n : ℕ) : q.γ ^ n = q.β ^ (-(n : ℤ)) := by
  rw [q.pos_gamma h, zpow_neg, zpow_natCast, one_div, inv_pow]

/-- Paper: c:quadratic-reflection. For positive norm and an integer `v ≥ 0`, the greedy digits
are symmetric: `e_{−i}(v) = e_i(v)`. -/
theorem cquad_reflect (h : q.σ = 1) (v : ℕ) (i : ℤ) : cqDig q.β v (-i) = cqDig q.β v i := by
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  obtain ⟨m, hm⟩ := q.cquad_finite v
  set t := topPlace q.β (v : ℝ) with ht
  set N : ℕ := max m t with hN
  set f : ℤ → ℕ := cqDig q.β v with hf
  set g : ℤ → ℕ := fun i => f (-i) with hg
  have hzero : ∀ l : ℤ, l ≤ -(N : ℤ) → cqRem q.β v l = 0 := fun l hl => hm l (by omega)
  have hfz : ∀ i : ℤ, (i < -(N : ℤ) ∨ (N : ℤ) + 1 ≤ i) → f i = 0 := by
    intro i hi
    rcases hi with hi | hi
    · show cqDig q.β v i = 0
      unfold cqDig; rw [hzero (i + 1) (by omega), mul_zero, Nat.floor_zero]
    · exact cqDig_high hβ hv0 (by omega)
  have hgz : ∀ i : ℤ, (i < -(N : ℤ) ∨ (N : ℤ) + 1 ≤ i) → g i = 0 := by
    intro i hi; exact hfz (-i) (by omega)
  -- the value of the window
  have hval : (v : ℝ) = ∑ i ∈ range (2 * N + 1), (f (-(N : ℤ) + i) : ℝ) * q.β ^ (-(N : ℤ) + i) := by
    have h1 := cq_value hβ hv0 (-(N : ℤ)) (2 * N + 1)
    rw [hzero _ le_rfl, zero_mul, add_zero,
      show -(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) = (N + 1 : ℕ) by push_cast; ring,
      cqRem_high (by omega), div_mul_cancel₀ _ (zpow_pos hb0 _).ne'] at h1
    exact h1
  -- conjugation: the reversed window has the same value
  have hvalg : (v : ℝ) = ∑ i ∈ range (2 * N + 1), (g (-(N : ℤ) + i) : ℝ) * q.β ^ (-(N : ℤ) + i) := by
    set p : ℤ[X] := ∑ i ∈ range (2 * N + 1), C ((f (-(N : ℤ) + i) : ℕ) : ℤ) * X ^ i -
      C (v : ℤ) * X ^ N with hp
    have hpβ : aeval q.β p = 0 := by
      rw [hp]
      simp only [map_sub, map_sum, map_mul, aeval_C, map_pow, aeval_X, algebraMap_int_eq,
        eq_intCast, Int.cast_natCast, map_natCast]
      have : ∑ i ∈ range (2 * N + 1), (f (-(N : ℤ) + i) : ℝ) * q.β ^ i =
          q.β ^ N * ∑ i ∈ range (2 * N + 1), (f (-(N : ℤ) + i) : ℝ) * q.β ^ (-(N : ℤ) + i) := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [zpow_add₀ hb0.ne', zpow_neg, zpow_natCast, zpow_natCast]
        field_simp
      rw [this, ← hval]; ring
    have hpγ := q.conj p hpβ
    rw [hp] at hpγ
    simp only [map_sub, map_sum, map_mul, aeval_C, map_pow, aeval_X, algebraMap_int_eq,
      eq_intCast, Int.cast_natCast, map_natCast] at hpγ
    have hγ : ∑ i ∈ range (2 * N + 1), (f (-(N : ℤ) + i) : ℝ) * q.γ ^ i = v * q.γ ^ N := by
      linarith
    rw [← sum_range_reflect]
    have e : ∀ i ∈ range (2 * N + 1),
        (g (-(N : ℤ) + ((2 * N + 1 - 1 - i : ℕ) : ℤ)) : ℝ) *
          q.β ^ (-(N : ℤ) + ((2 * N + 1 - 1 - i : ℕ) : ℤ)) =
        q.β ^ N * ((f (-(N : ℤ) + i) : ℝ) * q.γ ^ i) := by
      intro i hi
      have hi' := mem_range.1 hi
      have e1 : -(-(N : ℤ) + ((2 * N + 1 - 1 - i : ℕ) : ℤ)) = -(N : ℤ) + i := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      simp only [hg]
      rw [e1, q.pos_gamma_pow h, show -(N : ℤ) + ((2 * N + 1 - 1 - i : ℕ) : ℤ) = (N : ℤ) + -(i : ℤ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, zpow_add₀ hb0.ne', zpow_natCast]
      ring
    rw [sum_congr rfl e, ← mul_sum, hγ, q.pos_gamma_pow h, ← zpow_natCast, mul_comm (v : ℝ),
      ← mul_assoc, ← zpow_add₀ hb0.ne']
    simp
  -- the reversed string is legal, hence greedy
  have hleg := cq_legal_reflect (q.cq_greedy_legal h hv0)
  have htails := q.cq_legal_tails h g hleg (-(N : ℤ))
  have hx : (v : ℝ) = cqTail q.β g (-(N : ℤ)) ((N : ℤ) + 1) * q.β ^ ((N : ℤ) + 1) := by
    rw [cqTail_mul hb0, show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega]
    exact hvalg
  have hgreedy := cq_greedy_of_tails hβ g (-(N : ℤ)) ((N : ℤ) + 1) (by omega) (by omega) hgz hx
    (fun l hl _ => by
      have := (htails (l + N).toNat).1
      rwa [show -(N : ℤ) + ((l + N).toNat : ℤ) = l by omega] at this)
  exact (hgreedy.1 i).symm

/-- Paper: c:quadratic-reflection. For positive norm, `S(v) = 2Z(v) − e_0(v)`. -/
theorem cquad_S_eq (h : q.σ = 1) (v : ℕ) :
    cquadS q.β v = 2 * cquadZ q.β v - digitAt q.β v 0 := by
  have hβ := q.one_lt
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  set t := topPlace q.β (v : ℝ) with ht
  unfold cquadS cquadZ
  rw [if_pos (Nat.cast_nonneg v), if_pos (Nat.cast_nonneg v)]
  push_cast
  have hneg : ∀ i : ℕ, ccharNegDigit q.β v i = cqDig q.β v ((i : ℤ) + 1) := by
    intro i
    rw [← cqDig_neg_eq hβ hv0, q.cquad_reflect h]
  have hfin : (∑ᶠ i : ℕ, ccharNegDigit q.β v i) = ∑ i ∈ range t, cqDig q.β v ((i : ℤ) + 1) := by
    rw [finsum_eq_sum_of_support_subset _ (s := range t)]
    · exact sum_congr rfl fun i _ => hneg i
    · intro i hi
      by_contra hc
      rw [coe_range, Set.mem_Iio, not_lt] at hc
      exact hi (by rw [hneg]; exact cqDig_high hβ hv0 (by omega))
  rw [hfin, posDigitSum_eq_cq hβ hv0]
  have hshift : ∑ i ∈ range t, cqDig q.β v ((i : ℤ) + 1) + cqDig q.β v 0 =
      ∑ i ∈ range t, cqDig q.β v i + cqDig q.β v t := by
    have h1 := sum_range_succ' (fun i : ℕ => cqDig q.β v (i : ℤ)) t
    have h2 := sum_range_succ (fun i : ℕ => cqDig q.β v (i : ℤ)) t
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h1 h2
    rw [← h1, h2]
  rw [cqDig_high hβ hv0 le_rfl, add_zero] at hshift
  have hd0 : cqDig q.β v 0 = digitAt q.β v 0 := by
    have := cqDig_eq_digitAt hβ hv0 0; simpa using this
  rw [← hd0]
  have : ((∑ i ∈ range t, cqDig q.β v ((i : ℤ) + 1) : ℕ) : ℤ) =
      ((∑ i ∈ range t, cqDig q.β v i : ℕ) : ℤ) - cqDig q.β v 0 := by
    rw [← hshift]; push_cast; ring
  push_cast at this ⊢
  linarith

/-- Paper: c:quadratic-finiteness, c:quadratic-reflection. The remainder at height `1` lies in
`ℤ[β]`: `r_1(v) = m + kβ` with `vβ − (m + kγ) = βr_0(v)`. -/
theorem cquad_lift (h : q.σ = 1) (v : ℕ) :
    ∃ m k : ℤ, cqRem q.β v 1 = m + k * q.β ∧
      (v : ℝ) * q.β - (m + k * q.γ) = q.β * cqRem q.β v 0 := by
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  obtain ⟨m₀, hm₀⟩ := q.cquad_finite v
  set t := topPlace q.β (v : ℝ) with ht
  set M : ℕ := max m₀ t with hM
  set f : ℤ → ℕ := cqDig q.β v with hf
  -- `r_0 = ∑_{k<M} e_{k+1}γ^{k+1}`
  have hr0 : cqRem q.β v 0 = ∑ k ∈ range M, (f ((k : ℤ) + 1) : ℝ) * q.γ ^ (k + 1) := by
    have h1 := cq_value hβ hv0 (-(M : ℤ)) M
    rw [show -(M : ℤ) + (M : ℤ) = 0 by ring, zpow_zero, mul_one, hm₀ (-(M : ℤ)) (by omega),
      zero_mul, add_zero] at h1
    rw [h1, cq_sum_neg_reflect (fun j => (f j : ℝ) * q.β ^ j) M]
    refine sum_congr rfl fun k _ => ?_
    simp only [hf]
    rw [q.cquad_reflect h, q.pos_gamma_pow h]; push_cast; rfl
  -- `r_1 = ∑_{k<M+1} e_kγ^{k+1}`
  have hr1 : cqRem q.β v 1 = ∑ k ∈ range (M + 1), (f k : ℝ) * q.γ ^ (k + 1) := by
    have hs := cqRem_succ hβ hv0 0
    rw [zero_add] at hs
    have hg := q.pos_gamma h
    rw [sum_range_succ', pow_one]
    have e1 : ∑ k ∈ range M, (f ((k + 1 : ℕ) : ℤ) : ℝ) * q.γ ^ (k + 1 + 1) =
        q.γ * cqRem q.β v 0 := by
      rw [hr0, mul_sum]; refine sum_congr rfl fun k _ => ?_; push_cast; ring
    rw [e1]
    have : cqRem q.β v 1 = q.γ * (q.β * cqRem q.β v 1) := by
      rw [hg]; field_simp
    rw [this, hs, hf]; simp only [Nat.cast_zero]; ring
  -- the conjugate: `∑_{k<M+1} e_kβ^{k+1} = β(v − r_0)`
  have hupper : (v : ℝ) = ∑ k ∈ range (M + 1), (f k : ℝ) * q.β ^ k + cqRem q.β v 0 := by
    have h1 := cq_value hβ hv0 0 (M + 1)
    rw [zero_add, cqRem_high (by omega), zpow_zero, mul_one,
      div_mul_cancel₀ _ (zpow_pos hb0 _).ne'] at h1
    have hsum : ∑ i ∈ range (M + 1), (cqDig q.β v ((0 : ℤ) + i) : ℝ) * q.β ^ ((0 : ℤ) + i) =
        ∑ k ∈ range (M + 1), (f k : ℝ) * q.β ^ k := by
      refine sum_congr rfl fun k _ => ?_; simp [hf]
    rw [hsum] at h1; exact h1
  obtain ⟨m, k, hmk, hmk'⟩ := q.pair (∑ k ∈ range (M + 1), C ((f k : ℕ) : ℤ) * (C q.a - X) ^ (k + 1))
  have hβa : (q.a : ℝ) - q.β = q.γ := rfl
  have hγa : (q.a : ℝ) - q.γ = q.β := by have := q.sum_eq; linarith
  simp only [map_sum, map_mul, aeval_C, map_pow, map_sub, aeval_X, algebraMap_int_eq,
    eq_intCast, Int.cast_natCast, map_natCast, map_intCast, hβa, hγa] at hmk hmk'
  refine ⟨m, k, by rw [hr1, hmk], ?_⟩
  rw [← hmk']
  have : ∑ k ∈ range (M + 1), (f k : ℝ) * q.β ^ (k + 1) =
      q.β * ∑ k ∈ range (M + 1), (f k : ℝ) * q.β ^ k := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; ring
  rw [this]
  have hu := hupper
  linarith [show q.β * (v : ℝ) = q.β * (∑ k ∈ range (M + 1), (f k : ℝ) * q.β ^ k) +
    q.β * cqRem q.β v 0 by rw [← mul_add, ← hu]]

theorem cap_eq (h : q.σ = 1) : q.β * q.cap = q.β - 1 := by
  obtain ⟨hA, -, -, -, -, hβc, hAc, hA1⟩ := q.pos_facts h
  rw [hβc, hA1]; linarith

/-- Paper: c:quadratic-finiteness (the coding rectangles). The lift `(r_1, y_1)`,
`y_1 = βr_0`, of an integer `v ≥ 0` satisfies the half-open rectangle conditions, and
`e_0(v) = ⌊βr_1⌋`. -/
theorem cquad_lift_valid (h : q.σ = 1) (v : ℕ) :
    0 ≤ cqRem q.β v 1 ∧ cqRem q.β v 1 < 1 ∧ 0 ≤ q.β * cqRem q.β v 0 ∧
      q.β * cqRem q.β v 0 < q.β ∧ q.β * cqRem q.β v 0 ≠ q.β - 1 ∧
      ¬ (q.cap ≤ cqRem q.β v 1 ∧ q.β - 1 < q.β * cqRem q.β v 0) ∧
      digitAt q.β v 0 = ⌊q.β * cqRem q.β v 1⌋₊ := by
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  obtain ⟨hA, hA2, -, hc0, hc1, hβc, hAc, hA1⟩ := q.pos_facts h
  have hcap := q.cap_eq h
  obtain ⟨m₀, hm₀⟩ := q.cquad_finite v
  have h1 := cqRem_mem hβ hv0 1
  have h0 := cqRem_mem hβ hv0 0
  refine ⟨h1.1, h1.2, mul_nonneg hb0.le h0.1, by nlinarith, ?_, ?_, ?_⟩
  · -- `r_0 = c` would be a fixed point of the greedy map, contradicting finiteness
    intro hc
    have hr0 : cqRem q.β v 0 = q.cap := by
      have : q.β * cqRem q.β v 0 = q.β * q.cap := by rw [hc, hcap]
      exact mul_left_cancel₀ hb0.ne' this
    have hfix : betaMap q.β q.cap = q.cap := by
      unfold betaMap
      rw [hβc]
      have : ⌊(((q.A - 1 : ℕ) : ℕ) : ℝ) + q.cap⌋ = ((q.A - 1 : ℕ) : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [this]; push_cast; ring
    have hall : ∀ n : ℕ, cqRem q.β v (-(n : ℤ)) = q.cap := by
      intro n
      induction n with
      | zero => simpa using hr0
      | succ n ih =>
        rw [cqRem_step hβ hv0, show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring, ih,
          hfix]
    have := hall m₀
    rw [hm₀ _ le_rfl] at this
    linarith
  · rintro ⟨hc, hy⟩
    have hr0 : q.cap < cqRem q.β v 0 := by
      have : q.β * q.cap < q.β * cqRem q.β v 0 := by rw [hcap]; exact hy
      exact lt_of_mul_lt_mul_left this hb0.le
    have hbelow : cqBelowRst q.A (cqDig q.β v) 0 := by
      by_contra hn
      have := q.cq_greedy_below h hv0 (m := -(m₀ : ℤ)) hm₀ 0 hn
      linarith
    obtain ⟨j, hj1, hj2⟩ := hbelow
    have hrst := q.cq_greedy_cap h hv0 j 1 (fun i hi => by
      have := hj1 i hi
      rwa [show (0 : ℤ) - 1 - i = -(1 + i) by ring, q.cquad_reflect h] at this)
      (by rwa [show (0 : ℤ) - 1 - j = -(1 + j) by ring, q.cquad_reflect h] at hj2)
    linarith
  · have := cqDig_eq_digitAt hβ hv0 0
    simp only [Nat.cast_zero] at this
    rw [← this]; rfl

end CQuadData

end GelfondSarnak.PisotNumeration
