import GelfondSarnak.PisotNumeration.CSmp2AffAlg

/-!
# The offset polynomial and its leading coefficient

Paper, proof of Proposition `c:arithmetic-sampling`, the original offsets: "For `j ≠ j_*` we
have `s ≥ 2` and the leading coefficient of `ℓα_*(R_{gj}(y) − R_{gj_*}(y))`, of degree `s − 1`,
is `sA_0(j − j_*)m_g^{s−1}β^{−R_*}ℓω_c`."

`csmp3OffP s a B_p m j j' b b'`: the real polynomial
`z ↦ P(mz + j) + b − P(mz + j') − b'` with `P = B_p^{−1}∑_{l ≤ s} a_l X^l`
(`csmp3OffP_eval`); for `s ≥ 2` it has degree at most `s − 1` and
`(s−1)`-st coefficient `(a_s/B_p) s m^{s−1}(j − j')` (`csmp3OffP_natDegree`,
`csmp3OffP_coeff`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Polynomial Finset

/-- Coefficients of a power of a linear polynomial. -/
theorem csmp3_coeff_lin_pow (m j : ℝ) (l n : ℕ) :
    ((C m * X + C j) ^ l).coeff n =
      if n ≤ l then (l.choose n : ℝ) * m ^ n * j ^ (l - n) else 0 := by
  rw [add_pow]
  have hterm : ∀ k ∈ range (l + 1), (C m * X) ^ k * (C j) ^ (l - k) * (l.choose k : ℝ[X]) =
      C (m ^ k * j ^ (l - k) * (l.choose k : ℝ)) * X ^ k := fun k _ => by
    rw [mul_pow, ← C_pow, ← C_pow, ← map_natCast C, C_mul, C_mul]
    ring
  rw [Finset.sum_congr rfl hterm, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff]
  split_ifs <;> ring

/-- The offset polynomial `z ↦ P(mz + j) + b − P(mz + j') − b'`. -/
def csmp3OffP (s : ℕ) (a : ℕ → ℤ) (Bp : ℕ) (m j j' b b' : ℝ) : ℝ[X] :=
  ∑ l ∈ range (s + 1), C ((a l : ℝ) / Bp) * ((C m * X + C j) ^ l - (C m * X + C j') ^ l) +
    C (b - b')

theorem csmp3OffP_eval (s : ℕ) (a : ℕ → ℤ) (Bp : ℕ) (m j j' b b' z : ℝ) :
    (csmp3OffP s a Bp m j j' b b').eval z =
      (csmp2PolyR s a Bp (m * z + j) + b) - (csmp2PolyR s a Bp (m * z + j') + b') := by
  unfold csmp3OffP csmp2PolyR
  rw [eval_add, eval_finsetSum, eval_C]
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_add, eval_X]
  rw [Finset.sum_div, Finset.sum_div]
  have : ∑ l ∈ range (s + 1), (a l : ℝ) / Bp * ((m * z + j) ^ l - (m * z + j') ^ l) =
      ∑ l ∈ range (s + 1), (a l : ℝ) * (m * z + j) ^ l / Bp -
        ∑ l ∈ range (s + 1), (a l : ℝ) * (m * z + j') ^ l / Bp := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [this]
  ring

theorem csmp3OffP_coeff_gen (s : ℕ) (a : ℕ → ℤ) (Bp : ℕ) (m j j' b b' : ℝ) {n : ℕ}
    (hn : n ≠ 0) :
    (csmp3OffP s a Bp m j j' b b').coeff n = ∑ l ∈ range (s + 1), (a l : ℝ) / Bp *
      (if n ≤ l then (l.choose n : ℝ) * m ^ n * (j ^ (l - n) - j' ^ (l - n)) else 0) := by
  unfold csmp3OffP
  rw [coeff_add, coeff_C, if_neg hn, add_zero, finsetSum_coeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_C_mul, coeff_sub, csmp3_coeff_lin_pow, csmp3_coeff_lin_pow]
  split_ifs <;> ring

theorem csmp3OffP_natDegree {s : ℕ} (hs : 2 ≤ s) (a : ℕ → ℤ) (Bp : ℕ) (m j j' b b' : ℝ) :
    (csmp3OffP s a Bp m j j' b b').natDegree ≤ s - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  have hn' : s ≤ n := by
    have : (s - 1 : ℕ) < n := by exact_mod_cast hn
    omega
  rw [csmp3OffP_coeff_gen s a Bp m j j' b b' (by omega)]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hl' : l ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hl)
  split_ifs with h
  · have : l - n = 0 := by omega
    rw [this]; simp
  · simp

theorem csmp3OffP_coeff {s : ℕ} (hs : 2 ≤ s) (a : ℕ → ℤ) (Bp : ℕ) (m j j' b b' : ℝ) :
    (csmp3OffP s a Bp m j j' b b').coeff (s - 1) =
      (a s : ℝ) / Bp * s * m ^ (s - 1) * (j - j') := by
  rw [csmp3OffP_coeff_gen s a Bp m j j' b b' (by omega)]
  rw [Finset.sum_eq_single s]
  · rw [if_pos (by omega), show s - (s - 1) = 1 by omega, Nat.choose_symm (by omega : 1 ≤ s),
      Nat.choose_one_right]
    ring
  · intro l hl hls
    have hl' : l ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hl)
    split_ifs with h
    · have : l - (s - 1) = 0 := by omega
      rw [this]; simp
    · simp
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self s)) h

end GelfondSarnak.PisotNumeration
