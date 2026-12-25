import GelfondSarnak.PisotNumeration.CSmp2Qb
import GelfondSarnak.PisotNumeration.CSmp2AffBound
import GelfondSarnak.PisotNumeration.CSampTypeI

/-!
# The data map `(y, u) ↦` datum of the local theorem

Paper, proof of Proposition `c:arithmetic-sampling`: "For the local theorem put
`P_ij(z) = R_ij(y+z)` and `v_i = sB_0A_0m_i^sαy^{s−1}u (mod 1)`", with
`R_ij(y) = P(m_iy + j) + b_j`, `C_i = A_0m_i^s`, `d_st = D_*u`.

Here the polynomial is `P(x) = B_p^{−1} ∑_{l ≤ s} a_l x^l` with integers `a_l`, `a_s ≠ 0`
(for an integer-valued `P` one may take `B_p = s!`, as in the paper; any common denominator
works), `A_0 = a_s / B_p`; the copies `j ∈ S` are `jj : Fin nS → ℕ`, the shifts `b_j` are
`bsh j`. The velocity is not reduced modulo one (the tests only read it modulo one).

* `csmp2PolyX s a Bp m j b y`: the real polynomial `z ↦ P(m(y+z) + j) + b`;
* `csmp2Datum`: the datum of `(y, u)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Polynomial GelfondSarnak.Pisot

/-- The real polynomial `B_p^{−1} ∑_{l ≤ s} a_l X^l`. -/
def csmp2PolyP (s : ℕ) (a : ℕ → ℤ) (Bp : ℕ) : ℝ[X] :=
  ∑ l ∈ Finset.range (s + 1), C ((a l : ℝ) / Bp) * X ^ l

theorem csmp2PolyP_eval (s : ℕ) (a : ℕ → ℤ) (Bp : ℕ) (x : ℝ) :
    (csmp2PolyP s a Bp).eval x = csmp2PolyR s a Bp x := by
  unfold csmp2PolyP csmp2PolyR
  rw [eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem csmp2PolyP_coeff (s : ℕ) (a : ℕ → ℤ) (Bp : ℕ) (n : ℕ) :
    (csmp2PolyP s a Bp).coeff n = if n ≤ s then (a n : ℝ) / Bp else 0 := by
  unfold csmp2PolyP
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem csmp2PolyP_natDegree {s : ℕ} {a : ℕ → ℤ} {Bp : ℕ} (hBp : Bp ≠ 0) (has : a s ≠ 0) :
    (csmp2PolyP s a Bp).natDegree = s ∧ (csmp2PolyP s a Bp).leadingCoeff = (a s : ℝ) / Bp := by
  have hc : (csmp2PolyP s a Bp).coeff s = (a s : ℝ) / Bp := by
    rw [csmp2PolyP_coeff]; simp
  have hne : (a s : ℝ) / Bp ≠ 0 := div_ne_zero (by exact_mod_cast has) (by exact_mod_cast hBp)
  have hle : (csmp2PolyP s a Bp).natDegree ≤ s := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [csmp2PolyP_coeff]; simp [not_le.mpr hn]
  have hd : (csmp2PolyP s a Bp).natDegree = s :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact hne)
  exact ⟨hd, by rw [leadingCoeff, hd, hc]⟩

/-- The real polynomial `z ↦ P(m(y + z) + j) + b`. -/
def csmp2PolyX (s : ℕ) (a : ℕ → ℤ) (Bp : ℕ) (m : ℤ) (j b : ℕ) (y : ℤ) : ℝ[X] :=
  (csmp2PolyP s a Bp).comp (C (m : ℝ) * X + C ((m : ℝ) * y + j)) + C (b : ℝ)

theorem csmp2PolyX_eval (s : ℕ) (a : ℕ → ℤ) (Bp : ℕ) (m : ℤ) (j b : ℕ) (y : ℤ) (z : ℝ) :
    (csmp2PolyX s a Bp m j b y).eval z = csmp2PolyR s a Bp ((m : ℝ) * ((y : ℝ) + z) + j) + b := by
  unfold csmp2PolyX
  rw [eval_add, eval_comp, csmp2PolyP_eval]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  congr 2
  ring

theorem csmp2PolyX_natDegree {s : ℕ} (hs : 1 ≤ s) {a : ℕ → ℤ} {Bp : ℕ} (hBp : Bp ≠ 0)
    (has : a s ≠ 0) {m : ℤ} (hm : m ≠ 0) (j b : ℕ) (y : ℤ) :
    (csmp2PolyX s a Bp m j b y).natDegree = s ∧
      (csmp2PolyX s a Bp m j b y).leadingCoeff = (a s : ℝ) / Bp * (m : ℝ) ^ s := by
  obtain ⟨hd, hl⟩ := csmp2PolyP_natDegree hBp has
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hq : (C (m : ℝ) * X + C ((m : ℝ) * y + j)).natDegree = 1 := natDegree_linear hm'
  have hql : (C (m : ℝ) * X + C ((m : ℝ) * y + j)).leadingCoeff = (m : ℝ) := leadingCoeff_linear hm'
  have hcd : ((csmp2PolyP s a Bp).comp (C (m : ℝ) * X + C ((m : ℝ) * y + j))).natDegree = s := by
    rw [natDegree_comp, hd, hq, mul_one]
  unfold csmp2PolyX
  refine ⟨by rw [natDegree_add_C, hcd], ?_⟩
  rw [leadingCoeff, natDegree_add_C, hcd, coeff_add, coeff_C, if_neg (by omega), add_zero]
  have := leadingCoeff_comp (p := csmp2PolyP s a Bp) (q := C (m : ℝ) * X + C ((m : ℝ) * y + j))
    (by rw [hq]; norm_num)
  rw [leadingCoeff, hcd] at this
  rw [this, hl, hql, hd]

/-- The parameters of the polynomial sampling which do not depend on the sample point:
`B_p P = ∑_{l ≤ s} a_l X^l` (`a_s ≠ 0`), the copies `jj`, the shifts `bsh`, the multipliers
`mm` (nonzero) and the step factor `D_*`. -/
structure CSmp2Poly {β : ℝ} [Fact (IsIntegral ℤ β)] (sh : CSampLocalShape β) where
  a : ℕ → ℤ
  Bp : ℕ
  Bp_pos : Bp ≠ 0
  lead_ne : a sh.s ≠ 0
  jj : Fin sh.nS → ℕ
  bsh : ℕ → ℕ
  mm : Fin sh.ng → ℤ
  mm_ne : ∀ i, mm i ≠ 0
  Dst : ℕ
  Dst_pos : 1 ≤ Dst

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:arithmetic-sampling. The datum of the local theorem at the sample point `y` and
the step parameter `u ≥ 1`: `P_ij(z) = P(m_i(y+z) + j) + b_j`, `C_i = A_0 m_i^s`,
`d_st = D_* u`, `v_i = s a_s m_i^s y^{s−1} u α` (`α = (β, …, β^{d−1})`). -/
def csmp2Datum {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (y : ℤ) (u : ℕ) (hu : 1 ≤ u) :
    CSampLocalDatum sh where
  P i j := csmp2PolyX sh.s pp.a pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y
  lead i := (pp.a sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s
  degree_eq i j := (csmp2PolyX_natDegree sh.s_pos pp.Bp_pos pp.lead_ne (pp.mm_ne i) _ _ y).1
  lead_eq i j := (csmp2PolyX_natDegree sh.s_pos pp.Bp_pos pp.lead_ne (pp.mm_ne i) _ _ y).2
  step := pp.Dst * u
  step_pos := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := pp.Dst_pos; omega)
    (by omega))
  vel i k := (sh.s : ℝ) * pp.a sh.s * (pp.mm i : ℝ) ^ sh.s * (y : ℝ) ^ (sh.s - 1) * u *
    csampAlpha β k

end GelfondSarnak.PisotNumeration
