import GelfondSarnak.PisotNumeration.CTermHyperCard
import GelfondSarnak.PisotNumeration.CTermRay
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The hyperplane statement of Lemma `c:ray-tori`

Paper, Lemma `c:ray-tori`: "the tables `𝒯_{U,t,w}` pull back to functions on the common torus
that are constant off at most `H^C` affine hyperplanes", `H = β^w`, for a fixed `C`.

The representation `(a, U)` and the coefficients `a_{jl}` are unique (linear independence of
`1, β, …, β^{d−1}`, resp. of the monomials), so their sizes are `O(β^{2R})`, resp. `O(1)`; the
arrangement of `CTermHyperTable.lean` then has `O(Λ^w)` members.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Polynomial

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]

/-- The representation `x = (a + Uα)/M` is unique. -/
theorem cterm_rep_unique {M : ℕ} (hM : 0 < M) (x : Fin (dimP β) → ℝ)
    (a a' : Fin (dimP β) → ℤ) (U U' : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (h : ∀ k, x k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M)
    (h' : ∀ k, x k = ((a' k : ℝ) + ∑ p, (U' k p : ℝ) * β ^ ((p : ℕ) + 1)) / M) :
    U = U' := by
  have hd : 0 < dimP β := by
    rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  funext k p
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : ((a k : ℝ) - a' k) + ∑ p, ((U k p : ℝ) - U' k p) * β ^ ((p : ℕ) + 1) = 0 := by
    have := (h k).symm.trans (h' k)
    rw [div_left_inj' hM'] at this
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  set c : Fin (dimP β) → ℤ := fun j =>
    if hj : (j : ℕ) = 0 then a k - a' k
    else U k ⟨(j : ℕ) - 1, by have := j.2; omega⟩ - U' k ⟨(j : ℕ) - 1, by have := j.2; omega⟩
    with hc
  set f : ℕ → ℝ := fun j => if hj : j < dimP β then (c ⟨j, hj⟩ : ℝ) * β ^ j else 0 with hf
  have hsum : ∑ j, (c j : ℝ) * β ^ (j : ℕ) = 0 := by
    have e1 : ∑ j, (c j : ℝ) * β ^ (j : ℕ) = ∑ j : Fin (dimP β), f j :=
      Finset.sum_congr rfl fun j _ => by rw [hf]; simp only [j.2, dite_true]
    rw [e1, sum_fin_dimP_split f, hf]
    simp only [hd, dite_true, pow_zero, mul_one]
    rw [← hk]
    congr 1
    · simp [hc]
    · refine Finset.sum_congr rfl fun q _ => ?_
      have hq : (q : ℕ) + 1 < dimP β := by have := q.2; omega
      simp only [hq, dite_true, hc, Nat.add_one_ne_zero, Nat.add_sub_cancel]
      push_cast
      rfl
  have hc0 := congrFun (int_coords_eq_zero c hsum) (succI p)
  simp only [hc, succI, Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel, Pi.zero_apply] at hc0
  have : U k ⟨p, by have := p.2; omega⟩ = U' k ⟨p, by have := p.2; omega⟩ := by linarith
  simpa using this

/-- The coefficients of a polynomial identity on `ℕ` are unique. -/
theorem cterm_coeffs_unique {s : ℕ} (A A' : Fin s → ℤ)
    (h : ∀ n : ℕ, ∑ l : Fin s, (A l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1) =
      ∑ l : Fin s, (A' l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1)) : A = A' := by
  set Q : Polynomial ℚ := ∑ l : Fin s, C ((A l : ℚ) - A' l) * X ^ ((l : ℕ) + 1) with hQ
  have hroot : ∀ n : ℕ, Q.IsRoot (n : ℚ) := by
    intro n
    rw [IsRoot, hQ, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, sub_mul, Finset.sum_sub_distrib]
    rw [h n, sub_self]
  have hQ0 : Q = 0 := by
    refine eq_zero_of_infinite_isRoot Q (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective fun n => hroot n)
  funext l
  have := congrArg (fun q : Polynomial ℚ => q.coeff ((l : ℕ) + 1)) hQ0
  simp only [hQ, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single l (fun l' _ hl' => by
    rw [ite_eq_right_iff.2]; intro he; exact absurd he (by intro he'; exact hl' (Fin.ext (by omega)))) (by simp)] at this
  simp only [ite_true] at this
  exact_mod_cast sub_eq_zero.1 this

omit [Fact (IsIntegral ℤ β)] in
/-- `K Λ^w ≤ (β^w)^C` for `w ≥ 1`. -/
theorem cterm_geo_bound (hβ : 1 < β) {K Λ : ℝ} (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → K * Λ ^ w ≤ (β ^ w) ^ C := by
  refine ⟨Real.logb β (K * Λ), fun w hw => ?_⟩
  have hβ0 : 0 < β := by linarith
  have e : (β ^ w) ^ Real.logb β (K * Λ) = (K * Λ) ^ w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le, mul_comm, Real.rpow_mul hβ0.le,
      Real.rpow_logb hβ0 hβ.ne' (by positivity), Real.rpow_natCast]
  rw [e, mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by omega)) (by positivity)

/-- `n ≤ 2^n` over `ℝ`. -/
theorem cterm_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self).le

omit [Fact (IsIntegral ℤ β)] in
/-- The numeric bound of the arrangement size. -/
theorem cterm_card_bound (hβ : 1 < β) (d h₀ A3 b : ℕ) (hd : 1 ≤ d) {G K0 : ℝ} (hG : 1 ≤ G)
    (hK0 : 0 ≤ K0) :
    ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w →
      ((A3 * w + w + 1 : ℕ) : ℝ) * (d * (4 * (2 * (K0 * G ^ ((A3 + 1) * w)) + 7))) +
        ((A3 * w + w + 1 : ℕ) : ℝ) * ((2 * (K0 * G ^ ((A3 + 1) * w)) + 7) ^ d *
          ((h₀ + 1) * ((b + 3 : ℝ) ^ (A3 * w + w + 1) + 2))) ≤ (β ^ w) ^ C := by
  set Λ1 : ℝ := 2 ^ (A3 + 2) * G ^ (A3 + 1) with hΛ1
  set Λ2 : ℝ := 2 ^ (A3 + 2) * (G ^ (A3 + 1)) ^ d * (b + 3 : ℝ) ^ (A3 + 2) with hΛ2
  set K1 : ℝ := d * (4 * (2 * K0 + 7)) with hK1
  set K2 : ℝ := (2 * K0 + 7) ^ d * ((h₀ + 1) * 3) with hK2
  have hG1 : 1 ≤ G ^ (A3 + 1) := one_le_pow₀ hG
  have hb3 : (1 : ℝ) ≤ b + 3 := by have := b.cast_nonneg (α := ℝ); linarith
  have hΛ1' : 1 ≤ Λ1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hG1
  have hΛ2' : 1 ≤ Λ2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hG1))
    (one_le_pow₀ hb3)
  have hK1' : 1 ≤ K1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [hK1]; nlinarith
  have hK2' : 1 ≤ K2 := by
    rw [hK2]
    have : (1 : ℝ) ≤ (2 * K0 + 7) ^ d := one_le_pow₀ (by linarith)
    have : (0 : ℝ) ≤ h₀ := h₀.cast_nonneg
    nlinarith
  obtain ⟨C, hC⟩ := cterm_geo_bound hβ (K := K1 + K2) (Λ := Λ1 * Λ2) (by linarith)
    (one_le_mul_of_one_le_of_one_le hΛ1' hΛ2')
  refine ⟨C, fun w hw => le_trans ?_ (hC w hw)⟩
  have hL : ((A3 * w + w + 1 : ℕ) : ℝ) ≤ (2 ^ (A3 + 2)) ^ w := by
    refine (cterm_le_two_pow _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hGw : G ^ ((A3 + 1) * w) = (G ^ (A3 + 1)) ^ w := pow_mul _ _ _
  have hW1 : 2 * (K0 * G ^ ((A3 + 1) * w)) + 7 ≤ (2 * K0 + 7) * (G ^ (A3 + 1)) ^ w := by
    rw [hGw]
    have : 1 ≤ (G ^ (A3 + 1)) ^ w := one_le_pow₀ hG1
    nlinarith
  have hW2 : 0 ≤ 2 * (K0 * G ^ ((A3 + 1) * w)) + 7 := by positivity
  have hB : (b + 3 : ℝ) ^ (A3 * w + w + 1) + 2 ≤ 3 * ((b + 3 : ℝ) ^ (A3 + 2)) ^ w := by
    rw [← pow_mul]
    have h1 : (b + 3 : ℝ) ^ (A3 * w + w + 1) ≤ (b + 3 : ℝ) ^ ((A3 + 2) * w) :=
      pow_le_pow_right₀ hb3 (by nlinarith)
    have h2 : (1 : ℝ) ≤ (b + 3 : ℝ) ^ ((A3 + 2) * w) := one_le_pow₀ hb3
    linarith
  have hLnn : (0 : ℝ) ≤ ((A3 * w + w + 1 : ℕ) : ℝ) := by positivity
  have hpow1 : 1 ≤ (Λ1) ^ w := one_le_pow₀ hΛ1'
  have hpow2 : 1 ≤ (Λ2) ^ w := one_le_pow₀ hΛ2'
  have t1 : ((A3 * w + w + 1 : ℕ) : ℝ) * (d * (4 * (2 * (K0 * G ^ ((A3 + 1) * w)) + 7))) ≤
      K1 * Λ1 ^ w := by
    calc _ ≤ (2 ^ (A3 + 2)) ^ w * (d * (4 * ((2 * K0 + 7) * (G ^ (A3 + 1)) ^ w))) := by
          gcongr
      _ = K1 * Λ1 ^ w := by rw [hK1, hΛ1, mul_pow]; ring
  have t2 : ((A3 * w + w + 1 : ℕ) : ℝ) * ((2 * (K0 * G ^ ((A3 + 1) * w)) + 7) ^ d *
        ((h₀ + 1) * ((b + 3 : ℝ) ^ (A3 * w + w + 1) + 2))) ≤ K2 * Λ2 ^ w := by
    calc _ ≤ (2 ^ (A3 + 2)) ^ w * (((2 * K0 + 7) * (G ^ (A3 + 1)) ^ w) ^ d *
          ((h₀ + 1) * (3 * ((b + 3 : ℝ) ^ (A3 + 2)) ^ w))) := by gcongr
      _ = K2 * Λ2 ^ w := by
          rw [hK2, hΛ2, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm w d]; ring
  calc _ ≤ K1 * Λ1 ^ w + K2 * Λ2 ^ w := add_le_add t1 t2
    _ ≤ (K1 + K2) * (Λ1 * Λ2) ^ w := by
        rw [show (Λ1 * Λ2) ^ w = Λ1 ^ w * Λ2 ^ w from mul_pow _ _ _]
        have h1 : Λ1 ^ w ≤ Λ1 ^ w * Λ2 ^ w := le_mul_of_one_le_right (by positivity) hpow2
        have h2 : Λ2 ^ w ≤ Λ1 ^ w * Λ2 ^ w := le_mul_of_one_le_left (by positivity) hpow1
        nlinarith

end GelfondSarnak.PisotNumeration
