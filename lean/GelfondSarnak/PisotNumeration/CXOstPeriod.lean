import GelfondSarnak.PisotNumeration.COstDigits
import GelfondSarnak.PisotNumeration.CQuadBasic
import GelfondSarnak.Pisot.TraceForm
import GelfondSarnak.PisotNumeration.CXStmtSystems
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The period matrix of an Ostrowski system

Paper, Appendix `pisot.tex`, proof of Corollary `c:ostrowski-automata`: "Delete the finite
preperiod for the moment and group a period of length `p` into one letter. The convergent
transfer matrix over a period is a product of `[[a, 1], [1, 0]]`. [...] it has a Perron root
`β > 1`, determinant `±1` [...] Thus `β` is a nonintegral quadratic Pisot unit. For each residue
index `r` within the grouped period, the sequence `q_{pi+r+i₀}` satisfies this quadratic
recurrence. The trace pairing on `ℚ(β)` is nonsingular, so its first two rational values
determine `c_r ∈ ℚ(β)` with `q_{pi+r+i₀} = Tr(c_r β^i)` (`i ≥ 0`)."

* `cxostT a k = [[a_k, 1], [1, 0]]`, `cxostQv a j = (q_j, q_{j-1})`, `cxostQv_succ`:
  `(q_{j+1}, q_j) = T_{j+1} (q_j, q_{j-1})`.
* `cxostPm a j k = T_{j+k} ⋯ T_{j+1}`: the transfer matrix of `k` steps from `j`; determinant
  `(−1)^k` (`cxostPm_det`), trace `≥ 3` for `k ≥ 2` (`cxostPm_trace_ge`).
* `cxost_mat_sq`: Cayley–Hamilton for `2 × 2` matrices.
* `cxostQuad t σ`: the root `β = (t + √(t² − 4σ))/2 > 1` of `x² − t x + σ` as a `CQuadData`
  (a nonintegral quadratic Pisot unit by `CQuadData.isPisot`, `CQuadData.nonint`).
* `cxost_period_data`: for eventually periodic bounded partial quotients there are a quadratic
  unit `β`, a period `p ≥ 1`, a start `j₀ ≥ 1` beyond the preperiod and `c_r ∈ ℚ(β)` with
  `q_{j₀+pi+r} = Tr(c_r β^i)` for all `i, r` (exact traces from `i = 0`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {a : ℕ → ℕ}

/-- Iterated periodicity of the partial quotients beyond the preperiod. -/
theorem cxost_periodic_mul {p N : ℕ} (hper : ∀ i, N ≤ i → a (i + p) = a i) :
    ∀ k j, N ≤ j → a (j + p * k) = a j
  | 0, j, _ => by simp
  | k + 1, j, hj => by
    rw [show j + p * (k + 1) = (j + p * k) + p by ring, hper _ (by omega),
      cxost_periodic_mul hper k j hj]

/-- The step matrix `[[a_k, 1], [1, 0]]`. -/
def cxostT (a : ℕ → ℕ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![(a k : ℤ), 1; 1, 0]

/-- The vector `(q_j, q_{j-1})`. -/
def cxostQv (a : ℕ → ℕ) (j : ℕ) : Fin 2 → ℤ := ![(COst.q a j : ℤ), (COst.qPrev a j : ℤ)]

theorem cxostQv_succ (j : ℕ) : cxostQv a (j + 1) = cxostT a (j + 1) *ᵥ cxostQv a j := by
  ext i
  fin_cases i
  · simp [cxostQv, cxostT, Matrix.mulVec, dotProduct, Fin.sum_univ_two, COst.q_succ]
  · simp [cxostQv, cxostT, Matrix.mulVec, dotProduct, Fin.sum_univ_two, COst.qPrev]

/-- The transfer matrix `T_{j+k} ⋯ T_{j+1}` of `k` steps from `j`. -/
def cxostPm (a : ℕ → ℕ) (j : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | k + 1 => cxostT a (j + k + 1) * cxostPm a j k

theorem cxostQv_add (j : ℕ) : ∀ k, cxostQv a (j + k) = cxostPm a j k *ᵥ cxostQv a j
  | 0 => by simp [cxostPm]
  | k + 1 => by
    rw [← add_assoc, cxostQv_succ, cxostQv_add j k, cxostPm, Matrix.mulVec_mulVec]

/-- The transfer matrices are periodic beyond the preperiod. -/
theorem cxostPm_periodic {p N : ℕ} (hper : ∀ i, N ≤ i → a (i + p) = a i) {j : ℕ} (hj : N ≤ j) :
    ∀ k, cxostPm a (j + p) k = cxostPm a j k
  | 0 => rfl
  | k + 1 => by
    rw [cxostPm, cxostPm, cxostPm_periodic hper hj k]
    congr 1
    unfold cxostT
    rw [show j + p + k + 1 = (j + k + 1) + p by ring, hper _ (by omega)]

theorem cxostPm_periodic_mul {p N : ℕ} (hper : ∀ i, N ≤ i → a (i + p) = a i) {j : ℕ}
    (hj : N ≤ j) (k : ℕ) : ∀ i, cxostPm a (j + p * i) k = cxostPm a j k
  | 0 => by simp
  | i + 1 => by
    rw [show j + p * (i + 1) = (j + p * i) + p by ring,
      cxostPm_periodic hper (by omega : N ≤ j + p * i), cxostPm_periodic_mul hper hj k i]

/-- The determinant of the transfer matrix of `k` steps is `(−1)^k`. -/
theorem cxostPm_det (j : ℕ) : ∀ k, (cxostPm a j k).det = (-1) ^ k
  | 0 => by simp [cxostPm]
  | k + 1 => by
    rw [cxostPm, Matrix.det_mul, cxostPm_det j k, cxostT, Matrix.det_fin_two_of]
    ring

theorem cxostT_mul_apply (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (cxostT a k * M) 0 0 = a k * M 0 0 + M 1 0 ∧ (cxostT a k * M) 0 1 = a k * M 0 1 + M 1 1 ∧
      (cxostT a k * M) 1 0 = M 0 0 ∧ (cxostT a k * M) 1 1 = M 0 1 := by
  simp [cxostT, Matrix.mul_apply, Fin.sum_univ_two]

/-- The entries of a transfer matrix of `k + 1` steps (partial quotients `≥ 1`). -/
theorem cxostPm_entries {A : ℕ} (hb : COst.Bounded a A) (j : ℕ) :
    ∀ k, 1 ≤ cxostPm a j (k + 1) 0 0 ∧ 1 ≤ cxostPm a j (k + 1) 0 1 ∧
      1 ≤ cxostPm a j (k + 1) 1 0 ∧ 0 ≤ cxostPm a j (k + 1) 1 1
  | 0 => by
    have h1 : (1 : ℤ) ≤ a (j + 0 + 1) := by exact_mod_cast hb.pos _ (by omega)
    simp only [cxostPm, mul_one, cxostT]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    exact ⟨h1, le_rfl, le_rfl, le_rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := cxostPm_entries hb j k
    have ha : (1 : ℤ) ≤ a (j + (k + 1) + 1) := by exact_mod_cast hb.pos _ (by omega)
    rw [cxostPm]
    obtain ⟨e1, e2, e3, e4⟩ := cxostT_mul_apply (a := a) (j + (k + 1) + 1) (cxostPm a j (k + 1))
    rw [e1, e2, e3, e4]
    refine ⟨by nlinarith, by nlinarith, h1, by linarith⟩

/-- The trace of a transfer matrix of at least two steps is at least `3`. -/
theorem cxostPm_trace_ge {A : ℕ} (hb : COst.Bounded a A) (j k : ℕ) :
    3 ≤ (cxostPm a j (k + 2)).trace := by
  obtain ⟨h1, h2, h3, h4⟩ := cxostPm_entries hb j k
  have ha : (1 : ℤ) ≤ a (j + (k + 1) + 1) := by exact_mod_cast hb.pos _ (by omega)
  rw [Matrix.trace_fin_two, cxostPm]
  obtain ⟨e1, e2, e3, e4⟩ := cxostT_mul_apply (a := a) (j + (k + 1) + 1) (cxostPm a j (k + 1))
  rw [e1, e4]
  nlinarith

theorem cxostPm_one_trace (j : ℕ) : (cxostPm a j 1).trace = a (j + 1) := by
  simp [cxostPm, cxostT, Matrix.trace_fin_two]

/-- Cayley–Hamilton for `2 × 2` matrices. -/
theorem cxost_mat_sq (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply] <;> simp <;> ring

/-! ### The quadratic unit -/

/-- The larger root `(t + √(t² − 4σ))/2` of `x² − t x + σ`. -/
def cxostRoot (t σ : ℤ) : ℝ := ((t : ℝ) + Real.sqrt ((t : ℝ) ^ 2 - 4 * σ)) / 2

theorem cxostRoot_spec (t σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (ht : 3 ≤ t ∨ (σ = -1 ∧ 1 ≤ t)) :
    cxostRoot t σ ^ 2 - t * cxostRoot t σ + σ = 0 ∧ 1 < cxostRoot t σ := by
  have hd : 0 ≤ (t : ℝ) ^ 2 - 4 * σ := by
    rcases hσ with h | h <;> rcases ht with h' | ⟨h', h''⟩ <;> subst h
    · have : (3 : ℝ) ≤ t := by exact_mod_cast h'
      push_cast; nlinarith
    · norm_num at h'
    all_goals (push_cast; nlinarith [sq_nonneg (t : ℝ)])
  have hs := Real.sq_sqrt hd
  have hs0 := Real.sqrt_nonneg ((t : ℝ) ^ 2 - 4 * σ)
  set s := Real.sqrt ((t : ℝ) ^ 2 - 4 * σ)
  refine ⟨by unfold cxostRoot; linear_combination hs / 4, ?_⟩
  unfold cxostRoot
  rcases ht with h' | ⟨h', h''⟩
  · have : (3 : ℝ) ≤ t := by exact_mod_cast h'
    linarith
  · have h1 : (1 : ℝ) ≤ t := by exact_mod_cast h''
    have hσ' : (σ : ℝ) = -1 := by exact_mod_cast h'
    rw [hσ'] at hs
    nlinarith

/-- Paper: c:ostrowski-automata ("a nonintegral quadratic Pisot unit"): the root `β > 1` of
`x² − t x + σ` as quadratic-unit data. -/
def cxostQuad (t σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (ht : 3 ≤ t ∨ (σ = -1 ∧ 1 ≤ t)) : CQuadData where
  β := cxostRoot t σ
  a := t
  σ := σ
  hσ := hσ
  root := (cxostRoot_spec t σ hσ ht).1
  one_lt := (cxostRoot_spec t σ hσ ht).2

/-- The recurrence of the minimal polynomial `x² − ax + σ` of a quadratic unit, in the form of
`Pisot.exists_trace_coeff`. -/
theorem cxost_minpoly_sum (q : CQuadData) (s : ℕ → ℚ) (i : ℕ) :
    ∑ k ∈ Finset.range ((minpoly ℤ q.β).natDegree + 1),
      ((minpoly ℤ q.β).coeff k : ℚ) * s (i + k) = q.σ * s i - q.a * s (i + 1) + s (i + 2) := by
  rw [q.minpoly_eq, q.poly_natDegree]
  simp only [CQuadData.poly, Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  simp
  ring

/-! ### The period data -/

/-- Paper: proof of c:ostrowski-automata. For bounded eventually periodic partial quotients
there are a quadratic unit `β` (from the trace and determinant `(−1)^p` of the period matrix),
a period `p ≥ 1`, a start `j₀ ≥ 1` beyond the preperiod (so that `a_{j₀+pi+r+1} = a_{j₀+r+1}`),
and `c_r ∈ ℚ(β)` with `q_{j₀+pi+r} = Tr(c_r β^i)` for all `i ≥ 0` and all `r`. -/
theorem cxost_period_data {A : ℕ} (hb : COst.Bounded a A) (hper : CXStmtEventuallyPeriodic a) :
    ∃ (q : CQuadData) (p j0 : ℕ), 1 ≤ p ∧ 1 ≤ j0 ∧
      (∀ i r, a (j0 + p * i + r + 1) = a (j0 + r + 1)) ∧
      ∃ c : ℕ → Fld q.β, ∀ r i, ((COst.q a (j0 + p * i + r) : ℕ) : ℚ) =
        Algebra.trace ℚ (Fld q.β) (c r * gen q.β ^ i) := by
  obtain ⟨p, N, hp, hper⟩ := hper
  have hj : N ≤ N + 1 := by omega
  set j0 := N + 1 with hj0
  set P := cxostPm a j0 p with hP
  have hσ : P.det = 1 ∨ P.det = -1 := by rw [hP, cxostPm_det]; exact neg_one_pow_eq_or ℤ p
  have ht : 3 ≤ P.trace ∨ (P.det = -1 ∧ 1 ≤ P.trace) := by
    rcases Nat.lt_or_ge p 2 with h1 | h2
    · right
      rw [hP, show p = 1 by omega, cxostPm_one_trace, cxostPm_det]
      exact ⟨by norm_num, by exact_mod_cast hb.pos _ (by omega)⟩
    · left
      obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
      rw [hP, hk]; exact cxostPm_trace_ge hb j0 k
  set q := cxostQuad P.trace P.det hσ ht with hq
  refine ⟨q, p, j0, hp, by omega, fun i r => ?_, ?_⟩
  · rw [show j0 + p * i + r + 1 = (j0 + r + 1) + p * i by ring]
    exact cxost_periodic_mul hper i _ (by omega)
  -- the vector recurrence along the residues
  have hres : ∀ i r, cxostQv a (j0 + p * i + r) = cxostPm a j0 r *ᵥ cxostQv a (j0 + p * i) := by
    intro i r
    rw [cxostQv_add (j0 + p * i) r, cxostPm_periodic_mul hper hj r i]
  have hstep : ∀ i, cxostQv a (j0 + p * (i + 1)) = P *ᵥ cxostQv a (j0 + p * i) := by
    intro i
    rw [show j0 + p * (i + 1) = j0 + p * i + p by ring, hres i p]
  have hrec : ∀ i r, cxostQv a (j0 + p * (i + 2) + r) =
      P.trace • cxostQv a (j0 + p * (i + 1) + r) - P.det • cxostQv a (j0 + p * i + r) := by
    intro i r
    have h2 : cxostQv a (j0 + p * (i + 2)) =
        P.trace • cxostQv a (j0 + p * (i + 1)) - P.det • cxostQv a (j0 + p * i) := by
      rw [show i + 2 = (i + 1) + 1 by ring, hstep (i + 1), hstep i, Matrix.mulVec_mulVec,
        cxost_mat_sq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    rw [hres (i + 2), hres (i + 1), hres i, h2, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
  have hrec0 : ∀ r i, ((COst.q a (j0 + p * (i + 2) + r) : ℕ) : ℚ) =
      (q.a : ℚ) * (COst.q a (j0 + p * (i + 1) + r) : ℕ) -
        (q.σ : ℚ) * (COst.q a (j0 + p * i + r) : ℕ) := by
    intro r i
    have h := congrFun (hrec i r) 0
    simp only [cxostQv, Matrix.cons_val_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    have h' : ((COst.q a (j0 + p * (i + 2) + r) : ℤ) : ℚ) = ((q.a * COst.q a
        (j0 + p * (i + 1) + r) - q.σ * COst.q a (j0 + p * i + r) : ℤ) : ℚ) := by rw [h]; rfl
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h'
    exact h'
  have hex : ∀ r, ∃ c : Fld q.β, ∀ i, 0 ≤ i → ((COst.q a (j0 + p * i + r) : ℕ) : ℚ) =
      Algebra.trace ℚ (Fld q.β) (c * gen q.β ^ i) := fun r =>
    exists_trace_coeff q.beta_pos.ne' (fun i => ((COst.q a (j0 + p * i + r) : ℕ) : ℚ)) 0
      (fun i _ => (cxost_minpoly_sum q (fun i => ((COst.q a (j0 + p * i + r) : ℕ) : ℚ)) i).trans
        (by rw [hrec0]; ring))
  choose c hc using hex
  exact ⟨c, fun r i => hc r i (Nat.zero_le i)⟩

end GelfondSarnak.PisotNumeration
