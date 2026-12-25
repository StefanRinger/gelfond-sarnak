import GelfondSarnak.PisotNumeration.CSmp4Core
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The integer-valued polynomial in the sampling coordinates

Paper, proof of Proposition `c:arithmetic-sampling`: "Fix a degree-`s` integer-valued
polynomial `P` with positive leading coefficient … Write `A_0` for the leading coefficient of
`P`." The local data use `P = B_p^{-1} ∑_{l ≤ s} a_l X^l` with integers `a_l`, `B_p ≥ 1`
(`csmp2PolyR`), and the affine test uses that `P` is integral on all of `ℤ`.

* `csmp4_intValued_int`: an integer-valued polynomial (on `ℕ`) is integral on `ℤ`
  (forward differences of order `deg P + 1` vanish);
* `csmp4Bp`, `csmp4A`: the common denominator and the integral numerators;
  `csmp4_eval_eq` (`P = csmp2PolyR`), `csmp4_hint` (`B_p ∣ ∑ a_l x^l`), `csmp4_A_pos`;
* `csmp4_intEval_eq`: `intEval P n = P(n)`;
* `csmp4_eventually_mono`: `P` is increasing and positive on a half line.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Polynomial Finset

open fwdDiff in
/-- An integer-valued polynomial is integral at every integer. -/
theorem csmp4_intValued_int {P : ℚ[X]} (hP : IntegerValued P) :
    ∀ x : ℤ, ∃ m : ℤ, P.eval (x : ℚ) = m := by
  have key : ∀ t : ℕ, ∀ x : ℤ, -(t : ℤ) ≤ x → ∃ m : ℤ, P.eval (x : ℚ) = m := by
    intro t
    induction t with
    | zero =>
      intro x hx
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by simpa using hx)
      obtain ⟨m, hm⟩ := hP n
      exact ⟨m, by simpa using hm⟩
    | succ t ih =>
      intro x hx
      rcases le_or_gt (-(t : ℤ)) x with h | h
      · exact ih x h
      · set n := P.natDegree + 1 with hn
        have hfd := fwdDiff_iter_eq_sum_shift (1 : ℚ) (fun r : ℚ => P.eval r) n (x : ℚ)
        rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_self _)] at hfd
        rw [Finset.sum_range_succ'] at hfd
        have hint : ∀ k ∈ range n, ∃ m : ℤ,
            ((-1 : ℤ) ^ (n - (k + 1)) * ((n.choose (k + 1) : ℕ) : ℤ)) •
              P.eval ((x : ℚ) + (k + 1) • (1 : ℚ)) = m := by
          intro k _
          obtain ⟨m, hm⟩ := ih (x + (k + 1)) (by omega)
          refine ⟨(-1 : ℤ) ^ (n - (k + 1)) * ((n.choose (k + 1) : ℕ) : ℤ) * m, ?_⟩
          rw [zsmul_eq_mul, nsmul_eq_mul, mul_one]
          push_cast at hm ⊢
          rw [hm]
        obtain ⟨M, hM⟩ : ∃ M : ℤ, ∑ k ∈ range n,
            ((-1 : ℤ) ^ (n - (k + 1)) * ((n.choose (k + 1) : ℕ) : ℤ)) •
              P.eval ((x : ℚ) + (k + 1) • (1 : ℚ)) = M :=
          Finset.sum_induction _ (fun q : ℚ => ∃ m : ℤ, q = m)
            (fun a b ⟨ma, ha⟩ ⟨mb, hb⟩ => ⟨ma + mb, by rw [ha, hb]; push_cast; ring⟩)
            ⟨0, by simp⟩ hint
        simp only [Pi.zero_apply, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          zero_smul, add_zero] at hfd
        rw [hM, zsmul_eq_mul] at hfd
        have hsq : ((-1 : ℚ) ^ n) * ((-1 : ℚ) ^ n) = 1 := by
          rw [← mul_pow]; norm_num
        refine ⟨(-1 : ℤ) ^ n * (-M), ?_⟩
        push_cast at hfd ⊢
        have : P.eval (x : ℚ) = (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n * P.eval (x : ℚ)) := by
          rw [← mul_assoc, hsq, one_mul]
        rw [this]
        congr 1
        linarith
  intro x
  exact key x.natAbs x (by omega)

/-! ### Numerators and the common denominator -/

/-- The common denominator `B_p = ∏_{l ≤ s} den(P_l)`. -/
def csmp4Bp (P : ℚ[X]) : ℕ := ∏ l ∈ range (P.natDegree + 1), (P.coeff l).den

/-- The integral numerators `a_l = B_p P_l`. -/
def csmp4A (P : ℚ[X]) (l : ℕ) : ℤ :=
  (P.coeff l).num * ∏ l' ∈ (range (P.natDegree + 1)).erase l, ((P.coeff l').den : ℤ)

theorem csmp4Bp_pos (P : ℚ[X]) : 0 < csmp4Bp P :=
  Finset.prod_pos fun l _ => (P.coeff l).den_pos

theorem csmp4A_eq (P : ℚ[X]) {l : ℕ} (hl : l ≤ P.natDegree) :
    (csmp4A P l : ℚ) = P.coeff l * csmp4Bp P := by
  unfold csmp4A csmp4Bp
  have hmem : l ∈ range (P.natDegree + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.mul_prod_erase _ _ hmem]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

theorem csmp4_eval_eq (P : ℚ[X]) (x : ℝ) :
    (P.map (algebraMap ℚ ℝ)).eval x = csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x := by
  have hB : (csmp4Bp P : ℝ) ≠ 0 := by exact_mod_cast (csmp4Bp_pos P).ne'
  unfold csmp2PolyR
  rw [eval_map, eval₂_eq_sum_range, eq_div_iff hB, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ P.natDegree := by rw [Finset.mem_range] at hl; omega
  have h := csmp4A_eq P hl'
  have h' : ((csmp4A P l : ℤ) : ℝ) = ((P.coeff l : ℚ) : ℝ) * (csmp4Bp P : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at this
    exact this
  rw [h']
  simp only [eq_ratCast]
  ring

/-- Integral values at integers, in the coordinates `csmp2PolyR`. -/
theorem csmp4_hint {P : ℚ[X]} (hP : IntegerValued P) (x : ℤ) :
    ((csmp4Bp P : ℕ) : ℤ) ∣ ∑ l ∈ range (P.natDegree + 1), csmp4A P l * x ^ l := by
  obtain ⟨m, hm⟩ := csmp4_intValued_int hP x
  refine ⟨m, ?_⟩
  have hq : ((∑ l ∈ range (P.natDegree + 1), csmp4A P l * x ^ l : ℤ) : ℚ) =
      (csmp4Bp P : ℚ) * P.eval (x : ℚ) := by
    push_cast
    rw [eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ P.natDegree := by rw [Finset.mem_range] at hl; omega
    rw [csmp4A_eq P hl']
    ring
  rw [hm] at hq
  exact_mod_cast hq

theorem csmp4_A_pos {P : ℚ[X]} (hlead : 0 < P.leadingCoeff) : 0 < csmp4A P P.natDegree := by
  have h := csmp4A_eq P le_rfl
  have h1 : (0 : ℚ) < P.coeff P.natDegree * csmp4Bp P :=
    mul_pos hlead (by exact_mod_cast csmp4Bp_pos P)
  rw [← h] at h1
  exact_mod_cast h1

theorem csmp4_A_abs_le (P : ℚ[X]) : ∃ Ca : ℝ, ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca :=
  ⟨∑ l ∈ range (P.natDegree + 1), |(csmp4A P l : ℝ)|, fun l hl =>
    Finset.single_le_sum (f := fun l => |(csmp4A P l : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))⟩

/-- `intEval P n = P(n)`. -/
theorem csmp4_intEval_eq {P : ℚ[X]} (hP : IntegerValued P) (n : ℕ) :
    ((intEval P n : ℤ) : ℝ) = csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) (n : ℝ) := by
  obtain ⟨m, hm⟩ := hP n
  have h1 : intEval P n = m := by unfold intEval; rw [hm, Int.floor_intCast]
  rw [h1, ← csmp4_eval_eq, eval_map, eval₂_at_natCast, hm, eq_ratCast]
  push_cast
  rfl

/-! ### Monotonicity on a half line -/

theorem csmp4_eventually_pos {q : ℝ[X]} (hq : 0 < q.leadingCoeff) :
    ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → 0 < q.eval x := by
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
  · refine ⟨0, fun x _ => ?_⟩
    rw [eq_C_of_natDegree_eq_zero h0, eval_C]
    rw [leadingCoeff, h0] at hq
    exact hq
  · have hdeg : 0 < q.degree := by
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt h0)]; exact_mod_cast h0
    have ht := q.tendsto_atTop_of_leadingCoeff_nonneg hdeg hq.le
    obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop 0)
    exact ⟨x₀, hx₀⟩

/-- A real polynomial of positive degree with positive leading coefficient is positive and
increasing on a half line. -/
theorem csmp4_poly_mono {p : ℝ[X]} (hd : 1 ≤ p.natDegree) (hp : 0 < p.leadingCoeff) :
    ∃ x₀ : ℝ, 0 ≤ x₀ ∧ ∀ x x', x₀ ≤ x → x ≤ x' → 0 ≤ p.eval x ∧ p.eval x ≤ p.eval x' := by
  obtain ⟨x₁, hx₁⟩ := csmp4_eventually_pos hp
  have hc : p.derivative.coeff (p.natDegree - 1) = p.leadingCoeff * (p.natDegree : ℝ) := by
    rw [coeff_derivative, Nat.sub_add_cancel hd, leadingCoeff]
    congr 1
    rw [Nat.cast_sub hd]
    ring
  have hdd : p.derivative.natDegree = p.natDegree - 1 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_derivative_le p) ?_
    rw [hc]
    exact mul_ne_zero hp.ne' (by exact_mod_cast (by omega : p.natDegree ≠ 0))
  have hdl : 0 < p.derivative.leadingCoeff := by
    rw [leadingCoeff, hdd, hc]
    exact mul_pos hp (by exact_mod_cast (by omega : 0 < p.natDegree))
  obtain ⟨x₂, hx₂⟩ := csmp4_eventually_pos hdl
  refine ⟨max (max x₁ x₂) 0, le_max_right _ _, fun x x' hx hxx' => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  refine ⟨(hx₁ x hx1).le, ?_⟩
  have hmono : MonotoneOn (fun z => p.eval z) (Set.Ici x₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x₂) p.continuous.continuousOn
      p.differentiable.differentiableOn fun z hz => ?_
    rw [interior_Ici, Set.mem_Ioi] at hz
    rw [Polynomial.deriv]
    exact (hx₂ z hz.le).le
  exact hmono (Set.mem_Ici.mpr hx2) (Set.mem_Ici.mpr (hx2.trans hxx')) hxx'

/-- `csmp2PolyR` is positive and increasing on a half line. -/
theorem csmp4_polyR_mono {s : ℕ} (hs : 1 ≤ s) {a : ℕ → ℤ} {Bp : ℕ} (hBp : 0 < Bp)
    (has : 0 < a s) :
    ∃ x₀ : ℝ, 0 ≤ x₀ ∧ ∀ x x', x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR s a Bp x ∧ csmp2PolyR s a Bp x ≤ csmp2PolyR s a Bp x' := by
  obtain ⟨hd, hl⟩ := csmp2PolyP_natDegree (s := s) (a := a) hBp.ne' has.ne'
  obtain ⟨x₀, hx₀, h⟩ := csmp4_poly_mono (p := csmp2PolyP s a Bp) (by omega)
    (by rw [hl]; exact div_pos (by exact_mod_cast has) (by exact_mod_cast hBp))
  refine ⟨x₀, hx₀, fun x x' hx hxx' => ?_⟩
  have := h x x' hx hxx'
  rwa [csmp2PolyP_eval, csmp2PolyP_eval] at this

end GelfondSarnak.PisotNumeration
