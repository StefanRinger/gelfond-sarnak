import GelfondSarnak.LocalLaws.BergmanMainC

/-!
# The golden expansion of an integer

Paper, `pisot-laws.tex`, `cllt:bergman-statement`. Facts on the greedy golden digits
`bgDigit v i` of an integer `v ≥ 0`:

* the digits are `0` or `1`, with no two adjacent ones (`c:quadratic-finiteness` for negative
  norm, `PisotNumeration.CQuadData.cquad_neg_legal`);
* legal digit strings have tails in `[0, 1)` (`bg_legal_tail_lt`);
* the conjugation `φ ↦ ψ` preserves integer relations between powers of `φ` (`bg_conj_sum`);
* the depth bound: the negative digits vanish below `−(t + 4)`, `t` the leading place
  (`bg_depth_le`), by evaluating the finite expansion at the conjugate `ψ`;
* `bergmanExpansion_holds : BergmanExpansionStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Real

/-! ## Basic facts -/

theorem bg_floor_phi : ⌊goldenRatio⌋₊ = 1 := by
  rw [Nat.floor_eq_iff (by linarith [one_lt_goldenRatio])]
  constructor
  · push_cast; exact one_lt_goldenRatio.le
  · push_cast; linarith [goldenRatio_lt_two]

theorem bg_digit_le_one (v : ℕ) (i : ℤ) : bgDigit v i ≤ 1 := by
  have := cqDig_le one_lt_goldenRatio (Nat.cast_nonneg (α := ℝ) v) i
  rwa [bg_floor_phi] at this

/-- No two adjacent ones (reading high to low, a one is followed by a zero). -/
theorem bg_digit_adj (v : ℕ) (i : ℤ) (h : bgDigit v (i + 1) = 1) : bgDigit v i = 0 := by
  have h' : cqDig bgQuad.β v (i + 1) = ⌊bgQuad.β⌋₊ := by
    show cqDig goldenRatio v (i + 1) = ⌊goldenRatio⌋₊
    rw [bg_floor_phi]; exact h
  have := bgQuad.cquad_neg_legal rfl v (i + 1) h'
  rw [show i + 1 - 1 = i by ring] at this
  exact this

theorem bg_digit_adj' (v : ℕ) (i : ℤ) (h : bgDigit v i = 1) : bgDigit v (i + 1) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bg_digit_le_one v (i + 1)) with h0 | h1
  · exact h0
  · rw [bg_digit_adj v i h1] at h; exact absurd h (by norm_num)

theorem bg_digit_high (v : ℕ) {i : ℤ} (hi : (topPlace goldenRatio v : ℤ) ≤ i) :
    bgDigit v i = 0 :=
  cqDig_high one_lt_goldenRatio (Nat.cast_nonneg v) hi

theorem bg_inv_phi_pos : 0 < goldenRatio⁻¹ := inv_pos.2 goldenRatio_pos

theorem bg_inv_phi_lt_one : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio

/-- `φ⁻¹ + φ⁻² = 1`. -/
theorem bg_inv_phi_eq : goldenRatio⁻¹ = goldenRatio - 1 := by
  have h := goldenRatio_sq
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  nlinarith

theorem bg_inv_phi_add_sq : goldenRatio⁻¹ + goldenRatio⁻¹ ^ 2 = 1 := by
  have h := goldenRatio_sq
  rw [bg_inv_phi_eq]
  nlinarith

/-! ## Legal strings -/

/-- Tails of legal strings: `∑_{k<n} g_k φ^{−(k+1)} < 1` if `g_k ∈ {0, 1}` and a one is followed
by a zero. -/
theorem bg_legal_tail_lt (n : ℕ) : ∀ g : ℕ → ℕ, (∀ k, g k ≤ 1) → (∀ k, g k = 1 → g (k + 1) = 0) →
    ∑ k ∈ Finset.range n, (g k : ℝ) * goldenRatio⁻¹ ^ (k + 1) < 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg1 hg
    have hq := bg_inv_phi_pos
    have hq1 := bg_inv_phi_lt_one
    have hqq := bg_inv_phi_add_sq
    rcases n with _ | n
    · simp
    rw [Finset.sum_range_succ']
    have hshift : ∀ (h : ℕ → ℕ) (n' : ℕ), ∑ k ∈ Finset.range n', (h (k + 1) : ℝ) *
        goldenRatio⁻¹ ^ (k + 1 + 1) = goldenRatio⁻¹ * ∑ k ∈ Finset.range n', (h (k + 1) : ℝ) *
          goldenRatio⁻¹ ^ (k + 1) := by
      intro h n'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hshift g n]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hg1 0) with h0 | h0
    · have hS := ih n (by omega) (fun k => g (k + 1)) (fun k => hg1 _) (fun k hk => hg _ hk)
      rw [h0]
      push_cast
      nlinarith
    · have h1 := hg 0 h0
      rcases n with _ | n
      · simp only [Finset.sum_range_zero, mul_zero, zero_add, h0, Nat.cast_one, one_mul,
          pow_one]
        exact hq1
      rw [Finset.sum_range_succ', h1]
      have hS := ih n (by omega) (fun k => g (k + 2)) (fun k => hg1 _) (fun k hk => hg _ hk)
      have e2 : ∑ k ∈ Finset.range n, (g (k + 1 + 1) : ℝ) * goldenRatio⁻¹ ^ (k + 1 + 1) =
          goldenRatio⁻¹ * ∑ k ∈ Finset.range n, (g (k + 2) : ℝ) * goldenRatio⁻¹ ^ (k + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [e2, h0]
      push_cast
      nlinarith

/-! ## Conjugation -/

/-- `x^{i+1} = F_{i+1} x + F_i` for `x² = x + 1`. -/
theorem bg_pow_fib (x : ℝ) (hx : x ^ 2 = x + 1) (i : ℕ) :
    x ^ (i + 1) = (Nat.fib (i + 1) : ℝ) * x + Nat.fib i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ih, Nat.fib_add_two]
    push_cast
    nlinarith

/-- The coefficient pair of `x^i` in the basis `x, 1`. -/
def bgPowA (i : ℕ) : ℤ := if i = 0 then 0 else Nat.fib i

def bgPowB (i : ℕ) : ℤ := if i = 0 then 1 else Nat.fib (i - 1)

theorem bg_pow_lin (x : ℝ) (hx : x ^ 2 = x + 1) (i : ℕ) :
    x ^ i = (bgPowA i : ℝ) * x + bgPowB i := by
  rcases i with _ | i
  · simp [bgPowA, bgPowB]
  · rw [bg_pow_fib x hx i]
    simp [bgPowA, bgPowB]

/-- Integer relations between powers of `φ` hold for `ψ`. -/
theorem bg_conj_sum (c : ℕ → ℤ) (N : ℕ) (a : ℤ) (M : ℕ)
    (h : ∑ i ∈ Finset.range N, (c i : ℝ) * goldenRatio ^ i = a * goldenRatio ^ M) :
    ∑ i ∈ Finset.range N, (c i : ℝ) * goldenConj ^ i = a * goldenConj ^ M := by
  set α : ℤ := ∑ i ∈ Finset.range N, c i * bgPowA i - a * bgPowA M
  set β : ℤ := ∑ i ∈ Finset.range N, c i * bgPowB i - a * bgPowB M
  have hlin : ∀ x : ℝ, x ^ 2 = x + 1 →
      ∑ i ∈ Finset.range N, (c i : ℝ) * x ^ i - a * x ^ M = (α : ℝ) * x + β := by
    intro x hx
    simp only [bg_pow_lin x hx, α, β]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib, sub_mul, Finset.sum_mul, mul_assoc]
    ring
  have hφ := hlin goldenRatio goldenRatio_sq
  have hψ := hlin goldenConj goldenConj_sq
  rw [h, sub_self] at hφ
  have hα : α = 0 := by
    by_contra hα
    have hαR : (α : ℝ) ≠ 0 := by exact_mod_cast hα
    apply goldenRatio_irrational
    refine ⟨-(β : ℚ) / α, ?_⟩
    push_cast
    rw [div_eq_iff hαR]
    linarith
  rw [hα] at hφ
  push_cast at hφ
  have hβ : (β : ℝ) = 0 := by linarith
  rw [hα, hβ] at hψ
  push_cast at hψ
  linarith

/-! ## The depth of the expansion -/

theorem bg_rem_mem (v : ℕ) (l : ℤ) : 0 ≤ cqRem goldenRatio v l ∧ cqRem goldenRatio v l < 1 :=
  cqRem_mem one_lt_goldenRatio (Nat.cast_nonneg v) l

theorem bg_rem_succ (v : ℕ) (l : ℤ) :
    goldenRatio * cqRem goldenRatio v (l + 1) = (bgDigit v l : ℝ) + cqRem goldenRatio v l :=
  cqRem_succ one_lt_goldenRatio (Nat.cast_nonneg v) l

theorem bg_rem_eventually (v : ℕ) : ∃ k : ℕ, cqRem goldenRatio v (-(k : ℤ)) = 0 := by
  obtain ⟨m, hm⟩ := bgQuad.cquad_finite v
  exact ⟨m, hm _ le_rfl⟩

/-- The depth of the expansion: the least `K` with `r_{−K}(v) = 0`. -/
def bgDepth (v : ℕ) : ℕ := Nat.find (bg_rem_eventually v)

theorem bg_rem_depth (v : ℕ) : cqRem goldenRatio v (-(bgDepth v : ℤ)) = 0 :=
  Nat.find_spec (bg_rem_eventually v)

theorem bg_rem_zero_sub (v : ℕ) {l : ℤ} (hl : cqRem goldenRatio v l = 0) (n : ℕ) :
    cqRem goldenRatio v (l - n) = 0 := by
  induction n with
  | zero => simpa using hl
  | succ n ih =>
    have h := bg_rem_succ v (l - ((n + 1 : ℕ) : ℤ))
    rw [show l - ((n + 1 : ℕ) : ℤ) + 1 = l - n by push_cast; ring, ih, mul_zero] at h
    have h1 := (bg_rem_mem v (l - ((n + 1 : ℕ) : ℤ))).1
    have h2 : (0 : ℝ) ≤ bgDigit v (l - ((n + 1 : ℕ) : ℤ)) := Nat.cast_nonneg _
    linarith

theorem bg_rem_zero_of_le (v : ℕ) {l : ℤ} (hl : l ≤ -(bgDepth v : ℤ)) :
    cqRem goldenRatio v l = 0 := by
  have h := bg_rem_zero_sub v (bg_rem_depth v) (-(bgDepth v : ℤ) - l).toNat
  rwa [show -(bgDepth v : ℤ) - ((-(bgDepth v : ℤ) - l).toNat : ℤ) = l by omega] at h

theorem bg_digit_zero_of_rem (v : ℕ) {l : ℤ} (h : cqRem goldenRatio v (l + 1) = 0) :
    bgDigit v l = 0 :=
  bgQuad.cq_dig_zero_of_rem h

/-- The digits vanish below the depth. -/
theorem bg_digit_low (v : ℕ) {l : ℤ} (hl : l < -(bgDepth v : ℤ)) : bgDigit v l = 0 :=
  bg_digit_zero_of_rem v (bg_rem_zero_of_le v (by omega))

/-- The lowest digit is one. -/
theorem bg_digit_depth (v : ℕ) (hK : 1 ≤ bgDepth v) : bgDigit v (-(bgDepth v : ℤ)) = 1 := by
  set K := bgDepth v with hKdef
  have hne : cqRem goldenRatio v (-((K - 1 : ℕ) : ℤ)) ≠ 0 :=
    Nat.find_min (bg_rem_eventually v) (show K - 1 < K by omega)
  have h := bg_rem_succ v (-(K : ℤ))
  rw [show -(K : ℤ) + 1 = -((K - 1 : ℕ) : ℤ) by omega, hKdef, bg_rem_depth v, add_zero] at h
  rw [← hKdef] at h
  have hm := bg_rem_mem v (-((K - 1 : ℕ) : ℤ))
  have hpos : 0 < cqRem goldenRatio v (-((K - 1 : ℕ) : ℤ)) := lt_of_le_of_ne hm.1 (Ne.symm hne)
  have h1 : (0 : ℝ) < bgDigit v (-(K : ℤ)) := by rw [← h]; exact mul_pos goldenRatio_pos hpos
  have h2 : (bgDigit v (-(K : ℤ)) : ℝ) < 2 := by
    rw [← h]; nlinarith [goldenRatio_lt_two, goldenRatio_pos]
  have h1' : 0 < bgDigit v (-(K : ℤ)) := by exact_mod_cast h1
  have h2' : bgDigit v (-(K : ℤ)) < 2 := by exact_mod_cast h2
  omega

theorem bg_abs_conj : |goldenConj| = goldenRatio⁻¹ := by
  rw [abs_of_neg goldenConj_neg, inv_goldenRatio]

theorem bg_geom_le (t : ℕ) : ∑ i ∈ Finset.range t, goldenRatio⁻¹ ^ i ≤ goldenRatio ^ 2 := by
  have hq := bg_inv_phi_pos
  have hq1 := bg_inv_phi_lt_one
  have hqq := bg_inv_phi_add_sq
  rw [geom_sum_eq hq1.ne]
  have hqt : 0 ≤ goldenRatio⁻¹ ^ t := pow_nonneg hq.le t
  have h2 : goldenRatio ^ 2 * goldenRatio⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ goldenRatio_ne_zero, one_pow]
  rw [div_le_iff_of_neg (by linarith)]
  nlinarith

/-- Paper: `cllt:bgtrans` ("the Bergman expansion of `n` lives in `[−H, H]`"). The depth of
the expansion is at most `t + 4`, `t` the leading place: evaluate the finite expansion at the
conjugate `ψ`, where the lowest digit dominates. -/
theorem bg_depth_le (v : ℕ) : bgDepth v ≤ topPlace goldenRatio v + 4 := by
  by_contra hcon
  push Not at hcon
  set K := bgDepth v with hKdef
  set t := topPlace goldenRatio (v : ℝ) with ht
  obtain ⟨N, hN⟩ : ∃ N, K = N + 2 := ⟨K - 2, by omega⟩
  have hK1 : 1 ≤ K := by omega
  have hrem : ∀ l : ℤ, l ≤ -(K : ℤ) → cqRem bgQuad.β v l = 0 :=
    fun l hl => bg_rem_zero_of_le v hl
  have hexp := bgQuad.cquad_expansion v K hrem
  change (v : ℝ) * goldenRatio ^ K = ∑ i ∈ Finset.range (t + K),
    (bgDigit v (-(K : ℤ) + i) : ℝ) * goldenRatio ^ i at hexp
  have hconj := bg_conj_sum (fun i => (bgDigit v (-(K : ℤ) + i) : ℤ)) (t + K) v K
    (by push_cast; rw [← hexp])
  push_cast at hconj
  rw [show t + K = (N + t) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_add] at hconj
  have hd0 : bgDigit v (-(K : ℤ) + ((0 : ℕ) : ℤ)) = 1 := by
    rw [Nat.cast_zero, add_zero]; exact bg_digit_depth v hK1
  have hd1 : bgDigit v (-(K : ℤ) + ((0 + 1 : ℕ) : ℤ)) = 0 := by
    have := bg_digit_adj' v _ (bg_digit_depth v hK1)
    rw [show -(K : ℤ) + ((0 + 1 : ℕ) : ℤ) = -(bgDepth v : ℤ) + 1 by push_cast; ring]
    exact this
  rw [hd0, hd1] at hconj
  simp only [Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul] at hconj
  set q := goldenRatio⁻¹ with hqdef
  have hq := bg_inv_phi_pos
  have hq1 := bg_inv_phi_lt_one
  have hqq := bg_inv_phi_add_sq
  -- the middle (negative) part
  set A := ∑ i ∈ Finset.range N, (bgDigit v (-(K : ℤ) + ((i + 1 + 1 : ℕ) : ℤ)) : ℝ) *
    goldenConj ^ (i + 1 + 1) with hA
  set B := ∑ i ∈ Finset.range t, (bgDigit v (-(K : ℤ) + ((N + i + 1 + 1 : ℕ) : ℤ)) : ℝ) *
    goldenConj ^ (N + i + 1 + 1) with hB
  have hAb : |A| < q := by
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ i ∈ Finset.range N, |(bgDigit v (-(K : ℤ) + ((i + 1 + 1 : ℕ) : ℤ)) : ℝ) *
        goldenConj ^ (i + 1 + 1)| = q * ((bgDigit v (-(N : ℤ) + i) : ℝ) * q ^ (i + 1)) := by
      intro i _
      rw [abs_mul, abs_pow, bg_abs_conj, Nat.abs_cast,
        show -(K : ℤ) + ((i + 1 + 1 : ℕ) : ℤ) = -(N : ℤ) + i by push_cast; omega]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hT := bg_legal_tail_lt N (fun i => bgDigit v (-(N : ℤ) + i))
      (fun k => bg_digit_le_one v _)
      (fun k hk => by
        have := bg_digit_adj' v _ hk
        rwa [show -(N : ℤ) + (k : ℤ) + 1 = -(N : ℤ) + ((k + 1 : ℕ) : ℤ) by push_cast; ring]
          at this)
    calc q * ∑ i ∈ Finset.range N, (bgDigit v (-(N : ℤ) + i) : ℝ) * q ^ (i + 1)
        < q * 1 := mul_lt_mul_of_pos_left hT hq
      _ = q := mul_one q
  have hBb : |B| ≤ q ^ N := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ i ∈ Finset.range t,
        |(bgDigit v (-(K : ℤ) + ((N + i + 1 + 1 : ℕ) : ℤ)) : ℝ) * goldenConj ^ (N + i + 1 + 1)| ≤
          q ^ (N + 2) * q ^ i := by
      intro i _
      rw [abs_mul, abs_pow, bg_abs_conj, Nat.abs_cast, ← pow_add]
      have hle : (bgDigit v (-(K : ℤ) + ((N + i + 1 + 1 : ℕ) : ℤ)) : ℝ) ≤ 1 := by
        exact_mod_cast bg_digit_le_one v _
      have hp : 0 ≤ q ^ (N + i + 1 + 1) := pow_nonneg hq.le _
      calc (bgDigit v (-(K : ℤ) + ((N + i + 1 + 1 : ℕ) : ℤ)) : ℝ) * q ^ (N + i + 1 + 1)
          ≤ 1 * q ^ (N + i + 1 + 1) := mul_le_mul_of_nonneg_right hle hp
        _ = q ^ (N + 2 + i) := by rw [one_mul]; ring_nf
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    have hg := bg_geom_le t
    have h2 : q ^ (N + 2) * goldenRatio ^ 2 = q ^ N := by
      rw [pow_add, mul_assoc, ← mul_pow, hqdef, inv_mul_cancel₀ goldenRatio_ne_zero, one_pow,
        mul_one]
    calc q ^ (N + 2) * ∑ i ∈ Finset.range t, q ^ i ≤ q ^ (N + 2) * goldenRatio ^ 2 :=
          mul_le_mul_of_nonneg_left hg (pow_nonneg hq.le _)
      _ = q ^ N := h2
  -- the size of `vψ^K`
  have hV : |(v : ℝ) * goldenConj ^ K| < q ^ 5 := by
    rw [abs_mul, abs_pow, bg_abs_conj, Nat.abs_cast]
    have hv := lt_pow_topPlace one_lt_goldenRatio (v : ℝ)
    rw [← ht] at hv
    have hKt : K = t + (K - t) := by omega
    have h1 : goldenRatio ^ t * q ^ K = q ^ (K - t) := by
      rw [hKt, pow_add, ← mul_assoc, ← mul_pow, hqdef, mul_inv_cancel₀ goldenRatio_ne_zero,
        one_pow, one_mul]
      congr 1; omega
    have h5 : q ^ (K - t) ≤ q ^ 5 := pow_le_pow_of_le_one hq.le hq1.le (by omega)
    have hqK : 0 < q ^ K := pow_pos hq K
    calc (v : ℝ) * q ^ K < goldenRatio ^ t * q ^ K := mul_lt_mul_of_pos_right hv hqK
      _ = q ^ (K - t) := h1
      _ ≤ q ^ 5 := h5
  have hN3 : q ^ N ≤ q ^ 3 := pow_le_pow_of_le_one hq.le hq1.le (by omega)
  have hsum : q + q ^ 3 + q ^ 5 < 1 := by
    have hq2 : q ^ 2 = 1 - q := by linarith
    have hq3 : q ^ 3 = 2 * q - 1 := by
      calc q ^ 3 = q * q ^ 2 := by ring
        _ = 2 * q - 1 := by rw [hq2]; nlinarith
    have hq5 : q ^ 5 = 5 * q - 3 := by
      calc q ^ 5 = q ^ 2 * q ^ 3 := by ring
        _ = (1 - q) * (2 * q - 1) := by rw [hq2, hq3]
        _ = 5 * q - 3 := by nlinarith
    have hqv : q = goldenRatio - 1 := bg_inv_phi_eq
    have hφ := goldenRatio_sq
    have hφ1 := one_lt_goldenRatio
    have hlt : goldenRatio < 13 / 8 := by nlinarith
    rw [hq3, hq5]
    linarith
  have hfin : (1 : ℝ) = (v : ℝ) * goldenConj ^ K - A - B := by
    rw [← hconj]; ring
  have key : (1 : ℝ) ≤ |(v : ℝ) * goldenConj ^ K - A - B| := by
    rw [← hfin]; simp
  have t1 := abs_sub ((v : ℝ) * goldenConj ^ K - A) B
  have t2 := abs_sub ((v : ℝ) * goldenConj ^ K) A
  linarith

/-! ## Support and the expansion -/

theorem bg_digit_support (v : ℕ) {i : ℤ} (hi : bgDigit v i ≠ 0) :
    -(bgDepth v : ℤ) ≤ i ∧ i < topPlace goldenRatio v := by
  constructor
  · by_contra h; push Not at h; exact hi (bg_digit_low v h)
  · by_contra h; push Not at h; exact hi (bg_digit_high v h)

/-- A finitely supported sum over `ℤ` as a sum over a range. -/
theorem bg_finsum_range {M : Type} [AddCommMonoid M] (f : ℤ → M) (lo : ℤ) (len : ℕ)
    (hf : ∀ i, f i ≠ 0 → lo ≤ i ∧ i < lo + len) :
    ∑ᶠ i, f i = ∑ i ∈ Finset.range len, f (lo + i) := by
  classical
  have hinj : Set.InjOn (fun i : ℕ => lo + (i : ℤ)) (Finset.range len : Set ℕ) := by
    intro a _ b _ hab
    simp only at hab
    omega
  rw [finsum_eq_sum_of_support_subset f (s := (Finset.range len).image fun i : ℕ => lo + i),
    Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
  intro i hi
  have h := hf i hi
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  exact ⟨(i - lo).toNat, by omega, by omega⟩

theorem bg_finsum_digits {M : Type} [AddCommMonoid M] (v : ℕ) (f : ℤ → M)
    (hf : ∀ i, bgDigit v i = 0 → f i = 0) :
    ∑ᶠ i, f i = ∑ i ∈ Finset.range (topPlace goldenRatio v + bgDepth v),
      f (-(bgDepth v : ℤ) + i) := by
  refine bg_finsum_range f _ _ fun i hi => ?_
  have h := bg_digit_support v (fun h0 => hi (hf i h0))
  constructor <;> omega

theorem bg_expansion_value (v : ℕ) :
    ∑ᶠ i : ℤ, (bgDigit v i : ℝ) * goldenRatio ^ i = v := by
  rw [bg_finsum_digits v _ (fun i h => by rw [h]; simp)]
  have hrem : ∀ l : ℤ, l ≤ -(bgDepth v : ℤ) → cqRem bgQuad.β v l = 0 :=
    fun l hl => bg_rem_zero_of_le v hl
  have hexp := bgQuad.cquad_expansion v (bgDepth v) hrem
  change (v : ℝ) * goldenRatio ^ bgDepth v = ∑ i ∈ Finset.range (topPlace goldenRatio v +
    bgDepth v), (bgDigit v (-(bgDepth v : ℤ) + i) : ℝ) * goldenRatio ^ i at hexp
  have hφ0 := goldenRatio_ne_zero
  have e : ∀ i : ℕ, goldenRatio ^ (-(bgDepth v : ℤ) + i) =
      goldenRatio ^ i * (goldenRatio ^ bgDepth v)⁻¹ := by
    intro i
    rw [zpow_add₀ hφ0, zpow_neg, zpow_natCast, zpow_natCast, mul_comm]
  simp_rw [e, ← mul_assoc, ← Finset.sum_mul, ← hexp]
  field_simp

theorem bg_expansion_sum (v : ℕ) : bergmanSum v = ∑ᶠ i : ℤ, (bgDigit v i : ℤ) := by
  rw [bg_finsum_digits v _ (fun i h => by rw [h]; simp)]
  have hrem : ∀ l : ℤ, l ≤ -(bgDepth v : ℤ) → cqRem bgQuad.β v l = 0 :=
    fun l hl => bg_rem_zero_of_le v hl
  have h := bgQuad.cquadS_eq_sum v (bgDepth v) hrem
  unfold bergmanSum
  change cquadS goldenRatio v = _
  rw [show cquadS goldenRatio v = cquadS bgQuad.β v from rfl, h]
  push_cast
  rfl

/-- Tails of a legal digit string are in `[0, 1)`. -/
theorem bg_cqTail_lt (e : ℤ → ℕ) (he : BgLegalDigits e) (lo l : ℤ) :
    cqTail goldenRatio e lo l < 1 := by
  unfold cqTail
  set n := (l - lo).toNat
  rcases lt_or_ge l lo with hl | hl
  · have : n = 0 := by omega
    rw [this]; simp
  have hlo : lo + n = l := by omega
  rw [← Finset.sum_range_reflect]
  have hterm : ∀ k ∈ Finset.range n, (e (lo + ((n - 1 - k : ℕ) : ℤ)) : ℝ) *
      goldenRatio ^ ((lo + ((n - 1 - k : ℕ) : ℤ)) - l) =
        (e (l - 1 - k) : ℝ) * goldenRatio⁻¹ ^ (k + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have e1 : lo + ((n - 1 - k : ℕ) : ℤ) = l - 1 - k := by omega
    rw [e1, show l - 1 - (k : ℤ) - l = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, inv_pow]
  rw [Finset.sum_congr rfl hterm]
  refine bg_legal_tail_lt n (fun k => e (l - 1 - k)) (fun k => he.1 _) (fun k hk => ?_)
  show e (l - 1 - ((k + 1 : ℕ) : ℤ)) = 0
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (he.1 (l - 1 - ((k + 1 : ℕ) : ℤ))) with h0 | h1
  · exact h0
  · have := he.2.1 _ h1
    rw [show l - 1 - ((k + 1 : ℕ) : ℤ) + 1 = l - 1 - k by push_cast; ring] at this
    change e (l - 1 - (k : ℤ)) = 1 at hk
    rw [this] at hk
    exact absurd hk (by norm_num)

/-- Paper: `cllt:bergman-statement` ("Existence and uniqueness follow [...]"). -/
theorem bergmanExpansion_holds : BergmanExpansionStatement := by
  intro n
  refine ⟨⟨bg_digit_le_one n, fun i h => bg_digit_adj' n i h, ?_⟩, bg_expansion_value n,
    bg_expansion_sum n, ?_⟩
  · apply (Finset.Ico (-(bgDepth n : ℤ)) (topPlace goldenRatio n)).finite_toSet.subset
    intro i hi
    have h := bg_digit_support n hi
    simp only [Finset.coe_Ico, Set.mem_Ico]
    exact h
  · intro e he hval
    obtain ⟨b, hb⟩ := he.2.2.bddAbove
    obtain ⟨a, ha⟩ := he.2.2.bddBelow
    set N : ℕ := max (b + 1).toNat (-a).toNat with hN
    have hsupp : ∀ i, (i < -(N : ℤ) ∨ (N : ℤ) ≤ i) → e i = 0 := by
      intro i hi
      by_contra h
      have h1 := hb (show i ∈ Function.support e from h)
      have h2 := ha (show i ∈ Function.support e from h)
      omega
    have hval' : (n : ℝ) = cqTail goldenRatio e (-(N : ℤ)) N * goldenRatio ^ (N : ℤ) := by
      rw [← hval, bg_finsum_range _ (-(N : ℤ)) (2 * N) (fun i hi => by
        have : e i ≠ 0 := fun h => hi (by rw [h]; simp)
        by_contra hc
        apply this
        apply hsupp
        omega)]
      unfold cqTail
      rw [show ((N : ℤ) - -(N : ℤ)).toNat = 2 * N by omega, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← zpow_add₀ goldenRatio_ne_zero]
      congr 2
      ring
    have hg := cq_greedy_of_tails one_lt_goldenRatio e (-(N : ℤ)) N (by omega) (by omega) hsupp
      hval' (fun l _ _ => bg_cqTail_lt e he _ _)
    funext i
    exact (hg.1 i).symm

end GelfondSarnak.LocalLaws
