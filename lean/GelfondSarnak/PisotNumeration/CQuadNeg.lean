import GelfondSarnak.PisotNumeration.CQuadFinite
import GelfondSarnak.PisotNumeration.CQuadReflect

/-!
# Quadratic units: the congruence `S ≡ v (mod D)` and negative-norm legality

Paper, Appendix `pisot.tex`:

* Lemma `c:quadratic-reflection`, last sentence: "In both norms `S(v) ≡ v (mod D)`, including
  all negative powers." Proof: evaluation `β ↦ 1` is a ring homomorphism `𝒪 → ℤ/Dℤ`, since
  `1 − a + σ = −D`; apply it to the finite expansion of `v` (`cquad_S_modD`).
* Lemma `c:quadratic-finiteness`, legality for negative norm: "`A` is followed by `0`" when
  read from high to low (`cquad_neg_legal`): for `σ = −1`, `A = a`, `c = β − A = 1/β` and
  `βc = 1` resets the restricted cap after a zero.

These are the arithmetic facts behind the negative-norm part of Theorem `c:quadratic-character`
that do not need the paired local construction.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial

namespace CQuadData

variable (q : CQuadData)

/-- Digits below a vanishing remainder vanish. -/
theorem cq_dig_zero_of_rem {v : ℕ} {l : ℤ} (h0 : cqRem q.β v (l + 1) = 0) : cqDig q.β v l = 0 := by
  unfold cqDig; rw [h0, mul_zero]; simp

/-- The finite two-sided expansion: `vβ^m = ∑_{i < t + m} e_{i−m}(v)β^i`. -/
theorem cquad_expansion (v : ℕ) (m : ℕ) (hm : ∀ l : ℤ, l ≤ -(m : ℤ) → cqRem q.β v l = 0) :
    (v : ℝ) * q.β ^ m = ∑ i ∈ range (topPlace q.β (v : ℝ) + m),
      (cqDig q.β v (-(m : ℤ) + i) : ℝ) * q.β ^ i := by
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  set t := topPlace q.β (v : ℝ) with ht
  have h := cq_value hβ hv0 (-(m : ℤ)) (t + m)
  rw [hm _ le_rfl, zero_mul, add_zero,
    show -(m : ℤ) + ((t + m : ℕ) : ℤ) = t by push_cast; ring, cqRem_top, zpow_natCast,
    div_mul_cancel₀ _ (pow_pos hb0 _).ne'] at h
  conv_lhs => rw [h]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← zpow_natCast q.β m, ← zpow_add₀ hb0.ne',
    show -(m : ℤ) + i + m = i by ring, zpow_natCast]

/-- `S(v)` as a finite sum: `S(v) = ∑_{i < t + m} e_{i−m}(v)`. -/
theorem cquadS_eq_sum (v : ℕ) (m : ℕ) (hm : ∀ l : ℤ, l ≤ -(m : ℤ) → cqRem q.β v l = 0) :
    cquadS q.β v = ((∑ i ∈ range (topPlace q.β (v : ℝ) + m), cqDig q.β v (-(m : ℤ) + i) : ℕ) : ℤ) := by
  have hβ := q.one_lt
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  set t := topPlace q.β (v : ℝ) with ht
  unfold cquadS
  rw [if_pos (Nat.cast_nonneg v)]
  simp only [Int.cast_natCast]
  have hfin : (∑ᶠ i : ℕ, ccharNegDigit q.β v i) = ∑ i ∈ range m, cqDig q.β v (-((i : ℤ) + 1)) := by
    rw [finsum_eq_sum_of_support_subset _ (s := range m)]
    · refine sum_congr rfl fun i _ => ?_
      rw [← cqDig_neg_eq hβ hv0]
    · intro i hi
      by_contra hc
      rw [coe_range, Set.mem_Iio, not_lt] at hc
      apply hi
      rw [← cqDig_neg_eq hβ hv0]
      exact q.cq_dig_zero_of_rem (hm _ (by omega))
  rw [hfin, posDigitSum_eq_cq hβ hv0, Nat.add_comm t m, sum_range_add]
  have hrefl : ∑ i ∈ range m, cqDig q.β v (-(m : ℤ) + i) =
      ∑ i ∈ range m, cqDig q.β v (-((i : ℤ) + 1)) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    congr 1
    omega
  have hpos : ∑ i ∈ range t, cqDig q.β v (-(m : ℤ) + ((m + i : ℕ) : ℤ)) =
      ∑ i ∈ range t, cqDig q.β v (i : ℤ) := by
    refine sum_congr rfl fun i _ => ?_
    congr 1; push_cast; ring
  rw [hpos, hrefl]
  push_cast; ring

/-- Paper: c:quadratic-reflection. In both norms `S(v) ≡ v (mod D)`, `D = a − 1 − σ`,
including all negative powers. -/
theorem cquad_S_modD (v : ℕ) : (cquadD q : ℤ) ∣ cquadS q.β v - v := by
  obtain ⟨m, hm⟩ := q.cquad_finite v
  set t := topPlace q.β (v : ℝ) with ht
  set e : ℕ → ℕ := fun i => cqDig q.β v (-(m : ℤ) + i) with he
  set p : ℤ[X] := ∑ i ∈ range (t + m), C (e i : ℤ) * X ^ i - C (v : ℤ) * X ^ m with hp
  have hp0 : aeval q.β p = 0 := by
    have h := q.cquad_expansion v m hm
    have hC : ∀ n : ℕ, aeval q.β (C (n : ℤ)) = (n : ℝ) := fun n => by simp
    rw [hp]
    simp only [map_sub, map_sum, map_mul, hC, aeval_X_pow]
    rw [sub_eq_zero, h]
  obtain ⟨r, hr⟩ := minpoly.isIntegrallyClosed_dvd q.isIntegral hp0
  rw [q.minpoly_eq] at hr
  have h1 := congrArg (eval 1) hr
  have hpoly1 : eval 1 q.poly = 1 - q.a + q.σ := by
    unfold poly; simp
  rw [eval_mul, hpoly1] at h1
  have hp1 : eval 1 p = ((∑ i ∈ range (t + m), e i : ℕ) : ℤ) - v := by
    rw [hp]; simp [eval_finset_sum]
  rw [hp1] at h1
  rw [q.cquadS_eq_sum v m hm]
  have hD : ((cquadD q : ℕ) : ℤ) = q.a - 1 - q.σ := by
    unfold cquadD; exact Int.toNat_of_nonneg q.D_nonneg
  rw [hD]
  refine ⟨-(eval 1 r), ?_⟩
  rw [show ((∑ i ∈ range (t + m), cqDig q.β v (-(m : ℤ) + i) : ℕ) : ℤ) =
    ((∑ i ∈ range (t + m), e i : ℕ) : ℤ) from rfl, h1]
  ring

/-- For negative norm `⌊β⌋ = a`. -/
theorem neg_floor (h : q.σ = -1) : ⌊q.β⌋₊ = q.a.toNat := by
  obtain ⟨ha1, hb1, hb2, -⟩ := q.neg_range h
  rw [Nat.floor_eq_iff q.beta_pos.le]
  have e : ((q.a.toNat : ℕ) : ℝ) = (q.a : ℝ) := by
    have : ((q.a.toNat : ℕ) : ℤ) = q.a := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [e]
  exact ⟨hb1.le, hb2⟩

/-- Paper: c:quadratic-finiteness (legality for negative norm). For `σ = −1`, a greedy digit
`A = ⌊β⌋` is followed (reading from high to low) by `0`. -/
theorem cquad_neg_legal (h : q.σ = -1) (v : ℕ) (l : ℤ) (hl : cqDig q.β v l = ⌊q.β⌋₊) :
    cqDig q.β v (l - 1) = 0 := by
  have hβ := q.one_lt
  have hb0 := q.beta_pos
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hsucc := cqRem_succ hβ hv0 l
  have hmem := cqRem_mem hβ hv0 (l + 1)
  have hA : ((⌊q.β⌋₊ : ℕ) : ℝ) = q.a := by
    rw [q.neg_floor h]
    have : ((q.a.toNat : ℕ) : ℤ) = q.a := Int.toNat_of_nonneg (by have := (q.neg_range h).1; omega)
    exact_mod_cast this
  rw [hl, hA] at hsucc
  -- `β − a = 1/β`
  have hsq := q.sq_eq
  rw [h] at hsq
  have hc : (q.β - q.a) * q.β = 1 := by push_cast at hsq; nlinarith
  have hr : q.β * cqRem q.β v l < 1 := by
    have h1 : cqRem q.β v l < q.β - q.a := by nlinarith [hmem.2]
    have h2 : q.β * cqRem q.β v l < q.β * (q.β - q.a) := mul_lt_mul_of_pos_left h1 hb0
    linarith
  unfold cqDig
  rw [show l - 1 + 1 = l by ring]
  exact Nat.floor_eq_zero.2 hr

end CQuadData

end GelfondSarnak.PisotNumeration
