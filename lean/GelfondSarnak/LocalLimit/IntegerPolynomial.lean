import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Newton expansion and periodicity for integer-valued real polynomials

For a real polynomial `P` of degree `g ≥ 1` taking integer values on `ℕ`:
- its forward differences at `0` are integers;
- `P` equals its finite Newton expansion in the binomial basis;
- `g! • P` has exact integer coefficients, so `g! * P.leadingCoeff` is an integer;
- the integer sequence `n ↦ ⌊P(n)⌋` is periodic modulo `G` with period `g! * G`;
- `P(n)` obeys an explicit `C_P * N^g` upper bound on `n ≤ N`.

These are the algebraic preliminaries of the paper `b:thm-llt-statement`
(`appendices/integer-laws.tex`).
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLimit

open Polynomial
open scoped BigOperators

noncomputable section

/-- Forward difference operator on sequences `ℕ → ℝ`. -/
def fwdDiff (f : ℕ → ℝ) (n : ℕ) : ℝ := f (n + 1) - f n

/-- Iterated forward difference operator. -/
def fwdDiffIter : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | j + 1, f => fwdDiff (fwdDiffIter j f)

/-- A real polynomial is integer-valued on the nonnegative integers. -/
def IsIntValuedOnNat (P : Polynomial ℝ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, P.eval (n : ℝ) = (z : ℝ)

/-- Every iterated forward difference of an integer-valued sequence is integer-valued. -/
theorem fwdDiffIter_int {f : ℕ → ℝ} (hf : ∀ n : ℕ, ∃ z : ℤ, f n = (z : ℝ)) :
    ∀ j n : ℕ, ∃ z : ℤ, fwdDiffIter j f n = (z : ℝ)
  | 0, n => hf n
  | j + 1, n => by
    obtain ⟨z₁, hz₁⟩ := fwdDiffIter_int hf j (n + 1)
    obtain ⟨z₂, hz₂⟩ := fwdDiffIter_int hf j n
    refine ⟨z₁ - z₂, ?_⟩
    simp only [fwdDiffIter, fwdDiff, hz₁, hz₂, Int.cast_sub]

/-- Discrete Taylor / Newton inversion identity on `ℕ`:
`f n = ∑_{j ≤ n} (Δ^j f)(0) * C(n, j)`. -/
theorem newton_sum_eq (f : ℕ → ℝ) :
    ∀ n : ℕ, f n = ∑ j ∈ Finset.range (n + 1), fwdDiffIter j f 0 * (Nat.choose n j : ℝ)
  | 0 => by simp [fwdDiffIter]
  | n + 1 => by
    have ih1 := newton_sum_eq f n
    have ih2 := newton_sum_eq (fwdDiff f) n
    have hcomm : ∀ j : ℕ, fwdDiffIter j (fwdDiff f) 0 = fwdDiffIter (j + 1) f 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        have hfun : fwdDiffIter j (fwdDiff f) = fwdDiffIter (j + 1) f := by
          clear ih
          induction j with
          | zero => rfl
          | succ k ihk => simp only [fwdDiffIter, ihk]
        simp only [fwdDiffIter, hfun]
    have hstep : f (n + 1) = f n + fwdDiff f n := by simp [fwdDiff]
    rw [hstep, ih1, ih2]
    simp_rw [hcomm]
    -- Rewrite LHS as sum over range (n + 1) + tail, and RHS by Pascal's rule
    rw [Finset.sum_range_succ' (f := fun j => fwdDiffIter j f 0 * (Nat.choose (n + 1) j : ℝ))]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hsplit : ∑ j ∈ Finset.range (n + 1),
        fwdDiffIter (j + 1) f 0 * (Nat.choose (n + 1) (j + 1) : ℝ) =
        ∑ j ∈ Finset.range (n + 1),
          (fwdDiffIter (j + 1) f 0 * (Nat.choose n j : ℝ) +
           fwdDiffIter (j + 1) f 0 * (Nat.choose n (j + 1) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (f := fun j => fwdDiffIter j f 0 * (Nat.choose n j : ℝ))]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hzero : ∑ j ∈ Finset.range (n + 1), fwdDiffIter (j + 1) f 0 * (Nat.choose n (j + 1) : ℝ) =
        ∑ j ∈ Finset.range n, fwdDiffIter (j + 1) f 0 * (Nat.choose n (j + 1) : ℝ) := by
      rw [Finset.sum_range_succ]
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    rw [hzero]
    ring

/-- Integer falling-factorial polynomial `∏_{i=0}^{j-1} (X - i) ∈ ℤ[X]`. -/
def intFallingPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | j + 1 => intFallingPoly j * (X - C (j : ℤ))

/-- Evaluating `intFallingPoly j` at `n : ℕ` yields `j! * C(n, j)`. -/
theorem intFallingPoly_eval_nat (j n : ℕ) :
    (intFallingPoly j).eval (n : ℤ) = (j.factorial * Nat.choose n j : ℕ) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction j with
  | zero => simp [intFallingPoly]
  | succ j ih =>
    simp only [intFallingPoly, eval_mul, eval_sub, eval_X, eval_C, ih, Nat.descFactorial_succ]
    by_cases h : j ≤ n
    · push_cast [h]
      ring
    · have hlt : n < j := Nat.lt_of_not_ge h
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]

theorem intFallingPoly_natDegree_le : ∀ j : ℕ, (intFallingPoly j).natDegree ≤ j
  | 0 => by simp [intFallingPoly]
  | j + 1 => by
    unfold intFallingPoly
    refine (natDegree_mul_le).trans ?_
    have h1 := intFallingPoly_natDegree_le j
    have h2 : (X - C (j : ℤ)).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp
    omega

/-- Real binomial basis polynomial `C(X, j) = (intFallingPoly j) / j!`. -/
def binomPoly (j : ℕ) : Polynomial ℝ :=
  C ((j.factorial : ℝ)⁻¹) * (intFallingPoly j).map (Int.castRingHom ℝ)

theorem binomPoly_eval_nat (j n : ℕ) :
    (binomPoly j).eval (n : ℝ) = (Nat.choose n j : ℝ) := by
  have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  simp only [binomPoly, eval_mul, eval_C]
  have heval : ((intFallingPoly j).map (Int.castRingHom ℝ)).eval (n : ℝ) =
      (((intFallingPoly j).eval (n : ℤ) : ℤ) : ℝ) := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using
      Polynomial.eval_map_apply (p := intFallingPoly j) (f := Int.castRingHom ℝ) (n : ℤ)
  rw [heval, intFallingPoly_eval_nat]
  push_cast
  field_simp [hfac]

theorem binomPoly_natDegree_le (j : ℕ) : (binomPoly j).natDegree ≤ j := by
  unfold binomPoly
  refine (natDegree_mul_le).trans ?_
  simpa [natDegree_C] using (natDegree_map_le (p := intFallingPoly j) (f := Int.castRingHom ℝ)).trans
    (intFallingPoly_natDegree_le j)

/-- Paper: `b:thm-llt-statement` (`appendices/integer-laws.tex`). Every real polynomial `P` of degree
`g` taking integer values on `ℕ` admits an exact integer polynomial `Q ∈ ℤ[X]` with `Q = g! * P` and
`Q.natDegree ≤ g`. -/
theorem exists_int_poly_factorial_mul (P : Polynomial ℝ) (hP : IsIntValuedOnNat P) :
    ∃ Q : Polynomial ℤ,
      Q.map (Int.castRingHom ℝ) = C (P.natDegree.factorial : ℝ) * P ∧
      Q.natDegree ≤ P.natDegree := by
  let g := P.natDegree
  have hdiff : ∀ j : ℕ, ∃ z : ℤ, fwdDiffIter j (fun n => P.eval (n : ℝ)) 0 = (z : ℝ) :=
    fun j => fwdDiffIter_int hP j 0
  choose z hz using hdiff
  let Npoly : Polynomial ℝ :=
    ∑ j ∈ Finset.range (g + 1), C (z j : ℝ) * binomPoly j
  have hNdeg : Npoly.natDegree ≤ g := by
    refine (natDegree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro j hj
    have hj' : j ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine (natDegree_mul_le).trans ?_
    simpa [natDegree_C] using (binomPoly_natDegree_le j).trans hj'
  have hPeq : P = Npoly := by
    let R := P - Npoly
    by_contra hne
    have hRne : R ≠ 0 := sub_ne_zero.mpr hne
    have hRdeg : R.natDegree ≤ g := (natDegree_sub_le _ _).trans (max_le le_rfl hNdeg)
    let S : Finset ℝ := (Finset.range (g + 1)).image (fun n : ℕ => (n : ℝ))
    have hScard : S.card = g + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hroots : ∀ x ∈ S, R.eval x = 0 := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      have hnle : n ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hNeval : Npoly.eval (n : ℝ) = P.eval (n : ℝ) := by
        simp only [Npoly, eval_finset_sum, eval_mul, eval_C, binomPoly_eval_nat]
        have hsub : ∑ j ∈ Finset.range (g + 1), (z j : ℝ) * (Nat.choose n j : ℝ) =
            ∑ j ∈ Finset.range (n + 1), (z j : ℝ) * (Nat.choose n j : ℝ) := by
          symm
          apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ g + 1))
          intro j _ hjnot
          have hlt : n < j := by
            simp only [Finset.mem_range, not_lt] at hjnot
            omega
          simp [Nat.choose_eq_zero_of_lt hlt]
        rw [hsub]
        have hnewt := newton_sum_eq (fun m => P.eval (m : ℝ)) n
        rw [hnewt]
        apply Finset.sum_congr rfl
        intro j _
        rw [hz j]
      simp [R, hNeval]
    have hsub : S.val ⊆ R.roots := by
      intro x hx
      rw [Polynomial.mem_roots hRne]
      exact hroots x (Finset.mem_val.mp hx)
    have hcard : S.card ≤ R.roots.card := Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hsub)
    have hbound : R.roots.card ≤ R.natDegree := Polynomial.card_roots' R
    omega
  let Q : Polynomial ℤ :=
    ∑ j ∈ Finset.range (g + 1),
      C (z j * ((g.factorial / j.factorial : ℕ) : ℤ)) * intFallingPoly j
  refine ⟨Q, ?_, ?_⟩
  · conv_rhs => arg 2; rw [hPeq]
    simp only [Q, Npoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdvd : j.factorial ∣ g.factorial := Nat.factorial_dvd_factorial hj'
    have hfacj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    have hmul : (j.factorial : ℝ) * ((g.factorial / j.factorial : ℕ) : ℝ) = (g.factorial : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hcast : ((g.factorial / j.factorial : ℕ) : ℝ) =
        (g.factorial : ℝ) / (j.factorial : ℝ) := by
      field_simp [hfacj]; linarith
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, hcast, binomPoly]
    have hC : C ((z j : ℝ) * ((g.factorial : ℝ) / (j.factorial : ℝ))) =
        C (g.factorial : ℝ) * C (z j : ℝ) * C ((j.factorial : ℝ)⁻¹) := by
      rw [← map_mul, ← map_mul]
      congr 1
      field_simp [hfacj]
    rw [hC]
    ring
  · refine (natDegree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro j hj
    have hj' : j ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_C, zero_add]
    exact (intFallingPoly_natDegree_le j).trans hj'

/-- For any integer polynomial `Q` and congruent integers `a ≡ b (mod m)`,
`Q(a) ≡ Q(b) (mod m)`. -/
theorem int_poly_eval_modEq (Q : Polynomial ℤ) {m a b : ℤ} (h : Int.ModEq m a b) :
    Int.ModEq m (Q.eval a) (Q.eval b) := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa only [eval_add] using ihp.add ihq
  | monomial n c =>
    simpa only [eval_monomial] using (Int.ModEq.refl c).mul (h.pow n)

/-- Paper: `b:thm-llt-statement` (`appendices/integer-laws.tex`). Periodicity of `⌊P(n)⌋` modulo `G`:
if `n ≡ r (mod g! * G)`, then `⌊P(n)⌋ ≡ ⌊P(r)⌋ (mod G)`. -/
theorem int_valued_poly_floor_modEq {P : Polynomial ℝ} (hP : IsIntValuedOnNat P)
    {G : ℕ} (hG : 1 ≤ G) {n r : ℕ}
    (hmod : Int.ModEq ((P.natDegree.factorial * G : ℕ) : ℤ) (n : ℤ) (r : ℤ)) :
    Int.ModEq (G : ℤ) (Int.floor (P.eval (n : ℝ))) (Int.floor (P.eval (r : ℝ))) := by
  obtain ⟨Q, hQ, _⟩ := exists_int_poly_factorial_mul P hP
  obtain ⟨zn, hzn⟩ := hP n
  obtain ⟨zr, hzr⟩ := hP r
  have hfn : Int.floor (P.eval (n : ℝ)) = zn := by rw [hzn, Int.floor_intCast]
  have hfr : Int.floor (P.eval (r : ℝ)) = zr := by rw [hzr, Int.floor_intCast]
  rw [hfn, hfr]
  have heval (k : ℕ) (zk : ℤ) (hzk : P.eval (k : ℝ) = (zk : ℝ)) :
      Q.eval (k : ℤ) = (P.natDegree.factorial : ℤ) * zk := by
    have h1 := congrArg (fun p : Polynomial ℝ => p.eval (k : ℝ)) hQ
    have hlhs : (Q.map (Int.castRingHom ℝ)).eval (k : ℝ) = ((Q.eval (k : ℤ) : ℤ) : ℝ) := by
      simpa only [Int.coe_castRingHom, Int.cast_natCast] using
        Polynomial.eval_map_apply (p := Q) (f := Int.castRingHom ℝ) (k : ℤ)
    rw [hlhs, eval_mul, eval_C, hzk] at h1
    exact_mod_cast h1
  have hQmod : Int.ModEq ((P.natDegree.factorial * G : ℕ) : ℤ)
      (Q.eval (n : ℤ)) (Q.eval (r : ℤ)) := int_poly_eval_modEq Q hmod
  rw [heval n zn hzn, heval r zr hzr] at hQmod
  rw [Int.modEq_iff_dvd] at hQmod ⊢
  obtain ⟨t, ht⟩ := hQmod
  refine ⟨t, ?_⟩
  have hfac : (P.natDegree.factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  apply mul_left_cancel₀ hfac
  push_cast at ht ⊢
  linarith

/-- For `Q ∈ ℤ[X]` with `Q.map = g! • P` and `0 < P.leadingCoeff`,
the leading integer coefficient `A_P = Q.coeff g` is strictly positive and
satisfies `(A_P : ℝ) = g! * P.leadingCoeff`. -/
theorem int_poly_leading_coeff_pos {P : Polynomial ℝ} {Q : Polynomial ℤ}
    (hQ : Q.map (Int.castRingHom ℝ) = C (P.natDegree.factorial : ℝ) * P)
    (hlead : 0 < P.leadingCoeff) :
    0 < Q.coeff P.natDegree ∧
      (Q.coeff P.natDegree : ℝ) = (P.natDegree.factorial : ℝ) * P.leadingCoeff := by
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff P.natDegree) hQ
  simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul] at hc
  have hPlead : P.coeff P.natDegree = P.leadingCoeff := rfl
  rw [hPlead] at hc
  refine ⟨?_, hc⟩
  have hpos : (0 : ℝ) < (Q.coeff P.natDegree : ℝ) := by
    rw [hc]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos _) hlead
  exact_mod_cast hpos

/-- Explicit polynomial growth upper bound `P(n) ≤ C_P * N^g` for `1 ≤ N`, `n ≤ N`. -/
theorem poly_eval_le_const_mul_pow (P : Polynomial ℝ) {n N : ℕ}
    (hN : 1 ≤ N) (hn : n ≤ N) :
    P.eval (n : ℝ) ≤
      (1 + ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * (N : ℝ) ^ P.natDegree := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNR : (0 : ℝ) ≤ N := by linarith
  have hnle : (n : ℝ) ≤ N := by exact_mod_cast hn
  calc
    P.eval (n : ℝ) = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (n : ℝ) ^ i := by
      rw [Polynomial.eval_eq_sum_range]
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (N : ℝ) ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      have hile : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc
        P.coeff i * (n : ℝ) ^ i ≤ |P.coeff i| * (n : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |P.coeff i| * (N : ℝ) ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hnle i) (abs_nonneg _)
        _ ≤ |P.coeff i| * (N : ℝ) ^ P.natDegree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 hile) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * (N : ℝ) ^ P.natDegree :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * (N : ℝ) ^ P.natDegree := by
      apply mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hNR _)

/-- Degree and leading coefficient of the shifted polynomial `u ↦ (a / D) * P(r + M * u)`. -/
theorem shifted_rational_poly_coeff (P : Polynomial ℝ) (r M : ℕ) (a : ℤ) (D : ℕ) :
    let Q := C ((a : ℝ) / (D : ℝ)) * (P.comp (C (r : ℝ) + C (M : ℝ) * X))
    Q.natDegree ≤ P.natDegree ∧
      Q.coeff P.natDegree =
        (a : ℝ) / (D : ℝ) * P.leadingCoeff * (M : ℝ) ^ P.natDegree := by
  intro Q
  have hlinDeg : (C (r : ℝ) + C (M : ℝ) * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hdeg : Q.natDegree ≤ P.natDegree := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_comp_le).trans ?_
    nlinarith
  have hcompCoeff : (P.comp (C (r : ℝ) + C (M : ℝ) * X)).coeff P.natDegree =
      P.leadingCoeff * (M : ℝ) ^ P.natDegree := by
    by_cases hP0 : P = 0
    · subst hP0; simp
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, finset_sum_coeff]
    rw [Finset.sum_eq_single P.natDegree]
    · simp only [coeff_C_mul]
      have hpow : ((C (r : ℝ) + C (M : ℝ) * X) ^ P.natDegree).coeff P.natDegree =
          (M : ℝ) ^ P.natDegree := by
        have hlc : (C (r : ℝ) + C (M : ℝ) * X).coeff 1 = (M : ℝ) := by
          simp
        by_cases hM : M = 0
        · subst hM
          simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, ← map_pow]
          by_cases hg : P.natDegree = 0
          · simp [hg]
          · rw [zero_pow hg, coeff_C, if_neg hg]
        · have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM
          have hlinDegEq : (C (r : ℝ) + C (M : ℝ) * X).natDegree = 1 := by
            rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ hMR]
          have hdegPow : ((C (r : ℝ) + C (M : ℝ) * X) ^ P.natDegree).natDegree = P.natDegree := by
            rw [natDegree_pow, hlinDegEq, mul_one]
          have hlhs : ((C (r : ℝ) + C (M : ℝ) * X) ^ P.natDegree).coeff P.natDegree =
              ((C (r : ℝ) + C (M : ℝ) * X) ^ P.natDegree).leadingCoeff := by
            rw [leadingCoeff, hdegPow]
          rw [hlhs, leadingCoeff_pow]
          have hlc' : (C (r : ℝ) + C (M : ℝ) * X).leadingCoeff = (M : ℝ) := by
            rw [leadingCoeff, hlinDegEq, hlc]
          rw [hlc']
      rw [hpow, leadingCoeff]
    · intro i hi hne
      have hilt : i < P.natDegree := by
        have hle : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
        omega
      rw [coeff_C_mul]
      have hpowDeg : ((C (r : ℝ) + C (M : ℝ) * X) ^ i).natDegree < P.natDegree := by
        calc
          ((C (r : ℝ) + C (M : ℝ) * X) ^ i).natDegree
              ≤ i * (C (r : ℝ) + C (M : ℝ) * X).natDegree := natDegree_pow_le
          _ ≤ i * 1 := Nat.mul_le_mul_left i hlinDeg
          _ = i := mul_one i
          _ < P.natDegree := hilt
      rw [coeff_eq_zero_of_natDegree_lt hpowDeg, mul_zero]
    · intro hnot
      exfalso
      exact hnot (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0))
  refine ⟨hdeg, ?_⟩
  simp only [Q, coeff_C_mul, hcompCoeff]
  ring

end

end GelfondSarnak.LocalLimit
