import GelfondSarnak.PisotNumeration.CAperWeyl

/-!
# Weyl sums whose highest irrational coefficient is not the leading one

Paper, proof of `ccost:aperiodic-phase`: "let `j` be the highest irrational degree …
Split into a fixed number of residue classes to remove all higher rational-degree phases. On
each class, iterating the estimate `a:weyl` … proves uniform `o(X)` interval sums."

For a real polynomial `∑_{i ≤ d} c_i m^i` with `c_j` irrational (`j ≥ 1`) and `c_i ∈ ℚ` for
`j < i ≤ d`, let `D` be a common denominator of the rational coefficients. On the class
`m = Dk + s` the phases of degree `> j` are constant modulo `1`, and the remaining polynomial in
`k` has degree `≤ j` with irrational `j`-th coefficient `c_j D^j`. Hence the interval sums of
`e(∑ c_i m^i)` are negligible (`caperH_negl_high`).
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open Finset Polynomial
open scoped BigOperators

noncomputable section

/-- The part of degree `≤ j` on the residue class `m = Dk + s`, as a polynomial in `k`. -/
def caperH_low (c : ℕ → ℝ) (j D s : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (j + 1), C (c i) * (C (D : ℝ) * X + C (s : ℝ)) ^ i

theorem caperH_low_eval (c : ℕ → ℝ) (j D s k : ℕ) :
    (caperH_low c j D s).eval (k : ℝ) =
      ∑ i ∈ Finset.range (j + 1), c i * ((D : ℝ) * k + s) ^ i := by
  simp [caperH_low, eval_finsetSum]

theorem caperH_low_natDegree (c : ℕ → ℝ) (j D s : ℕ) : (caperH_low c j D s).natDegree ≤ j := by
  unfold caperH_low
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
  calc i * (C (D : ℝ) * X + C (s : ℝ)).natDegree ≤ i * 1 :=
        Nat.mul_le_mul_left i natDegree_linear_le
    _ ≤ j := by omega

theorem caperH_low_coeff (c : ℕ → ℝ) (j D s : ℕ) :
    (caperH_low c j D s).coeff j = c j * (D : ℝ) ^ j := by
  unfold caperH_low
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_C_mul]
    congr 1
    have h := coeff_pow_of_natDegree_le (m := j)
      (natDegree_linear_le (a := (D : ℝ)) (b := (s : ℝ)))
    rw [mul_one] at h
    rw [h]
    simp
  · intro i hi hij
    have hi' : i < j := by
      have := Finset.mem_range.mp hi; omega
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    calc ((C (D : ℝ) * X + C (s : ℝ)) ^ i).natDegree ≤
          i * (C (D : ℝ) * X + C (s : ℝ)).natDegree := natDegree_pow_le
      _ ≤ i * 1 := Nat.mul_le_mul_left i natDegree_linear_le
      _ < j := by omega
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) h

/-- A rational coefficient whose denominator divides `D` changes `c_i (Dk+s)^i` from
`c_i s^i` by an integer. -/
theorem caperH_int_shift {q : ℚ} {D : ℕ} (hq : q.den ∣ D) (i s k : ℕ) :
    ∃ z : ℤ, (q : ℝ) * ((D : ℝ) * k + s) ^ i = (q : ℝ) * (s : ℝ) ^ i + z := by
  obtain ⟨D', hD'⟩ := hq
  obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow ((D : ℤ) * k + s) (s : ℤ) i
  refine ⟨q.num * D' * k * t, ?_⟩
  have hqd : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have ht' : (((D : ℝ) * k + s) ^ i - (s : ℝ) ^ i) = (D : ℝ) * k * t := by
    have := congrArg (fun z : ℤ => (z : ℝ)) ht
    push_cast at this
    rw [this]; ring
  have hDr : (D : ℝ) = q.den * D' := by exact_mod_cast hD'
  have : (q : ℝ) * ((D : ℝ) * k + s) ^ i - (q : ℝ) * (s : ℝ) ^ i = q.num * D' * k * t := by
    rw [← mul_sub, ht', hDr]
    calc (q : ℝ) * (q.den * D' * k * t) = ((q : ℝ) * q.den) * D' * k * t := by ring
      _ = _ := by rw [hqd]
  push_cast
  linarith

/-- Paper: proof of ccost:aperiodic-phase (Weyl step). If `c_j` is irrational for some
`1 ≤ j ≤ d` and `c_i` is rational for `j < i ≤ d`, then `m ↦ e(∑_{i ≤ d} c_i m^i)` has
negligible interval sums. -/
theorem caperH_negl_high (c : ℕ → ℝ) {d j : ℕ} (hj : 1 ≤ j) (hjd : j ≤ d)
    (hirr : Irrational (c j)) (hrat : ∀ i, j < i → i ≤ d → ∃ q : ℚ, c i = q) :
    CAperNegl (fun m => e (∑ i ∈ Finset.range (d + 1), c i * (m : ℝ) ^ i)) := by
  choose! qf hqf using hrat
  obtain ⟨D, hD0, hdvd⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i ∈ Finset.Ico (j + 1) (d + 1), (qf i).den ∣ D :=
    ⟨∏ i ∈ Finset.Ico (j + 1) (d + 1), (qf i).den, Finset.prod_pos fun i _ => (qf i).den_pos,
      fun i hi => Finset.dvd_prod_of_mem _ hi⟩
  refine caperW_negl_of_residues (f := fun m : ℕ =>
    e (∑ i ∈ Finset.range (d + 1), c i * (m : ℝ) ^ i)) hD0 fun s _ => ?_
  -- the constant phase of the high part on the class `s`
  set a : ℝ := ∑ i ∈ Finset.Ico (j + 1) (d + 1), c i * (s : ℝ) ^ i with ha
  have hpoly := caperW_negl_poly (caperH_low c j D s) hj (caperH_low_natDegree c j D s)
    (by
      rw [caperH_low_coeff]
      have : ((D : ℝ) ^ j) = ((D ^ j : ℕ) : ℝ) := by push_cast; rfl
      rw [this]
      exact hirr.mul_natCast (pow_ne_zero _ hD0.ne'))
  refine caperW_negl_congr (caperW_negl_const_mul hpoly (e a)) fun k => ?_
  -- the identity `e(∑ c_i (Dk+s)^i) = e(a) e(low(k))`
  have hshift : ∀ i ∈ Finset.Ico (j + 1) (d + 1), ∃ z : ℤ,
      c i * ((D : ℝ) * k + s) ^ i = c i * (s : ℝ) ^ i + z := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    rw [hqf i (by omega) (by omega)]
    exact caperH_int_shift (hdvd i hi) i s k
  choose! z hz using hshift
  have hsplit : ∑ i ∈ Finset.range (d + 1), c i * (((D * k + s : ℕ) : ℝ)) ^ i =
      (caperH_low c j D s).eval (k : ℝ) + (a + ((∑ i ∈ Finset.Ico (j + 1) (d + 1), z i : ℤ) : ℝ)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ d + 1 by omega), caperH_low_eval, ha]
    push_cast
    rw [← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i hi => hz i hi
  show _ = e (∑ i ∈ Finset.range (d + 1), c i * (((D * k + s : ℕ) : ℝ)) ^ i)
  rw [hsplit, add_comm, e_add, e_add_int, mul_comm]

end

end GelfondSarnak.PisotNumeration
