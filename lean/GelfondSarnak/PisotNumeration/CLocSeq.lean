import GelfondSarnak.PisotNumeration.CLocStatement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The history of the upper tree as a finite weighted family

Bookkeeping for the paper, c:pisot-local (proof): the iterated expectation `cupSeqMean` of the
history of `c:upper-tree` over `A` adaptively drawn pairs is a weighted sum over the finite
set of pair sequences `s : Fin A → Fin B × Fin B` (`clocSeq_mean_eq_sum`), with nonnegative
weights of total mass one. A function of the first `K + 1` pairs whose conditional mean in the
first draw of the `(K+1)`-st pair is small, uniformly in the earlier pairs and the companion
draw, has a small weighted mean (`clocSeq_norm_sum_le`). This is how the conditional draw
characters `c:upper-draw-character` give the marginal Fourier bounds of the offsets at the
nonzero vertices.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators

/-- The weight of a pair sequence `s` under the adaptive laws `κ`. -/
def clocSeqW {B : ℕ} : (A : ℕ) → (List (Fin B × Fin B) → FiniteLaw (Fin B)) →
    (Fin A → Fin B × Fin B) → ℝ
  | 0, _, _ => 1
  | A + 1, κ, s => (κ []).weight (s 0).1 * (κ []).weight (s 0).2 *
      clocSeqW A (fun l => κ (s 0 :: l)) (fun i => s i.succ)

theorem clocSeqW_nonneg {B : ℕ} (A : ℕ) (κ : List (Fin B × Fin B) → FiniteLaw (Fin B))
    (s : Fin A → Fin B × Fin B) : 0 ≤ clocSeqW A κ s := by
  induction A generalizing κ with
  | zero => simp [clocSeqW]
  | succ A ih =>
    simp only [clocSeqW]
    exact mul_nonneg (mul_nonneg ((κ []).nonneg _) ((κ []).nonneg _)) (ih _ _)

/-- Splitting a sum over `Fin (A+1) → X` into the first entry and the rest. -/
theorem cloc_sum_fin_succ {X M : Type} [Fintype X] [AddCommMonoid M] (A : ℕ)
    (f : (Fin (A + 1) → X) → M) :
    ∑ s, f s = ∑ x, ∑ s' : Fin A → X, f (Fin.cons x s') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => X) _ _ (fun _ => rfl)).symm

/-- The iterated mean is the weighted sum over pair sequences. -/
theorem clocSeq_mean_eq_sum {B : ℕ} (A : ℕ) (κ : List (Fin B × Fin B) → FiniteLaw (Fin B))
    (F : List (Fin B × Fin B) → ℝ) :
    cupSeqMean A κ F = ∑ s, clocSeqW A κ s * F (List.ofFn s) := by
  induction A generalizing κ F with
  | zero =>
    simp only [cupSeqMean, clocSeqW, one_mul, Fintype.sum_unique]
    simp
  | succ A ih =>
    rw [cloc_sum_fin_succ, Fintype.sum_prod_type]
    simp only [cupSeqMean, FiniteLaw.real, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ =>
      Finset.sum_congr rfl fun s' _ => ?_
    simp only [clocSeqW, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ]
    ring

/-- The weights have total mass one. -/
theorem clocSeqW_sum {B : ℕ} (A : ℕ) (κ : List (Fin B × Fin B) → FiniteLaw (Fin B)) :
    ∑ s, clocSeqW A κ s = 1 := by
  have h := clocSeq_mean_eq_sum A κ (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  clear h
  induction A generalizing κ with
  | zero => rfl
  | succ A ih =>
    show (κ []).real (fun p => (κ []).real fun p' => cupSeqMean A _ fun _ => 1) = 1
    simp only [ih, FiniteLaw.real_const]

/-- The weighted mean of a function which is constant in the pairs. -/
theorem clocSeq_sum_const {B : ℕ} {M : Type} [AddCommMonoid M] [Module ℝ M] (A : ℕ)
    (κ : List (Fin B × Fin B) → FiniteLaw (Fin B)) (z : M) :
    ∑ s, clocSeqW A κ s • z = z := by
  rw [← Finset.sum_smul, clocSeqW_sum, one_smul]

/-- A function of the first `K + 1` pairs whose conditional mean in the first draw of the
`(K+1)`-st pair is at most `δ`, uniformly in the earlier pairs `pre` and the companion draw
`p'`, has weighted mean at most `δ`. -/
theorem clocSeq_norm_sum_le {B : ℕ} (K : ℕ) (A : ℕ) (hKA : K < A)
    (κ : List (Fin B × Fin B) → FiniteLaw (Fin B)) (G : List (Fin B × Fin B) → ℂ) (δ : ℝ)
    (hG : ∀ l, G l = G (l.take (K + 1)))
    (hδ : ∀ pre : List (Fin B × Fin B), pre.length = K → ∀ p' : Fin B,
      ‖∑ p, ((κ pre).weight p : ℂ) * G (pre ++ [(p, p')])‖ ≤ δ) :
    ‖∑ s, (clocSeqW A κ s : ℂ) * G (List.ofFn s)‖ ≤ δ := by
  induction K generalizing A κ G with
  | zero =>
    obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    rw [cloc_sum_fin_succ, Fintype.sum_prod_type]
    have e : ∀ (p p' : Fin B) (s' : Fin A' → Fin B × Fin B),
        (clocSeqW (A' + 1) κ (Fin.cons (p, p') s') : ℂ) * G (List.ofFn (Fin.cons (p, p') s')) =
        ((((κ []).weight p * (κ []).weight p' : ℝ) : ℂ) * G [(p, p')]) *
          (clocSeqW A' (fun l => κ ((p, p') :: l)) s' : ℂ) := by
      intro p p' s'
      simp only [clocSeqW, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ]
      rw [hG]
      simp only [List.take_succ_cons, List.take_zero]
      push_cast
      ring
    simp_rw [e, ← Finset.mul_sum]
    have h1 : ∀ p p' : Fin B, ∑ s' : Fin A' → Fin B × Fin B,
        (clocSeqW A' (fun l => κ ((p, p') :: l)) s' : ℂ) = 1 := by
      intro p p'
      exact_mod_cast clocSeqW_sum A' _
    simp_rw [h1, mul_one]
    rw [Finset.sum_comm]
    have h2 : ∀ p' : Fin B, ∑ p, (((κ []).weight p * (κ []).weight p' : ℝ) : ℂ) * G [(p, p')] =
        ((κ []).weight p' : ℂ) * ∑ p, ((κ []).weight p : ℂ) * G ([] ++ [(p, p')]) := by
      intro p'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast
      simp only [List.nil_append]
      ring
    simp_rw [h2]
    calc ‖∑ p', ((κ []).weight p' : ℂ) * ∑ p, ((κ []).weight p : ℂ) * G ([] ++ [(p, p')])‖
        ≤ ∑ p', ‖((κ []).weight p' : ℂ) * ∑ p, ((κ []).weight p : ℂ) * G ([] ++ [(p, p')])‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p', (κ []).weight p' * δ := by
          refine Finset.sum_le_sum fun p' _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((κ []).nonneg _)]
          exact mul_le_mul_of_nonneg_left (hδ [] rfl p') ((κ []).nonneg _)
      _ = δ := by rw [← Finset.sum_mul, (κ []).total, one_mul]
  | succ K ih =>
    obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    rw [cloc_sum_fin_succ, Fintype.sum_prod_type]
    have e : ∀ (p p' : Fin B) (s' : Fin A' → Fin B × Fin B),
        (clocSeqW (A' + 1) κ (Fin.cons (p, p') s') : ℂ) * G (List.ofFn (Fin.cons (p, p') s')) =
        (((κ []).weight p * (κ []).weight p' : ℝ) : ℂ) *
          ((clocSeqW A' (fun l => κ ((p, p') :: l)) s' : ℂ) * G ((p, p') :: List.ofFn s')) := by
      intro p p' s'
      simp only [clocSeqW, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ]
      push_cast
      ring
    simp_rw [e, ← Finset.mul_sum]
    have hin : ∀ p p' : Fin B, ‖∑ s' : Fin A' → Fin B × Fin B,
        (clocSeqW A' (fun l => κ ((p, p') :: l)) s' : ℂ) * G ((p, p') :: List.ofFn s')‖ ≤ δ := by
      intro p p'
      refine ih A' (by omega) (fun l => κ ((p, p') :: l)) (fun l => G ((p, p') :: l)) ?_ ?_
      · intro l
        rw [hG, hG ((p, p') :: l.take (K + 1))]
        simp only [List.take_succ_cons, List.take_take, min_self]
      · intro pre hpre q'
        have := hδ ((p, p') :: pre) (by simp [hpre]) q'
        simpa only [List.cons_append] using this
    calc ‖∑ p, ∑ p', (((κ []).weight p * (κ []).weight p' : ℝ) : ℂ) *
          ∑ s' : Fin A' → Fin B × Fin B,
            (clocSeqW A' (fun l => κ ((p, p') :: l)) s' : ℂ) * G ((p, p') :: List.ofFn s')‖
        ≤ ∑ p, ∑ p', ‖(((κ []).weight p * (κ []).weight p' : ℝ) : ℂ) *
          ∑ s' : Fin A' → Fin B × Fin B,
            (clocSeqW A' (fun l => κ ((p, p') :: l)) s' : ℂ) * G ((p, p') :: List.ofFn s')‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ p, ∑ p', (κ []).weight p * (κ []).weight p' * δ := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
            (mul_nonneg ((κ []).nonneg _) ((κ []).nonneg _))]
          exact mul_le_mul_of_nonneg_left (hin p p')
            (mul_nonneg ((κ []).nonneg _) ((κ []).nonneg _))
      _ = δ := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, (κ []).total, one_mul]

/-! ### The history -/

namespace CUpHistory

variable {A B : ℕ} (h : CUpHistory A B)

/-- The expectation over the history as a weighted sum over bases and pair sequences. -/
theorem cloc_mean_eq_sum (F : h.Base → List (Fin B × Fin B) → ℝ) :
    h.mean F = ∑ b, ∑ s, h.base.weight b * clocSeqW A (h.law b) s * F b (List.ofFn s) := by
  simp only [mean, FiniteLaw.real, clocSeq_mean_eq_sum, Finset.mul_sum, mul_assoc]

/-- An almost sure property holds at every base and pair sequence of positive weight. -/
theorem cloc_of_almostSurely {Prp : h.Base → List (Fin B × Fin B) → Prop}
    (hP : h.AlmostSurely Prp) (b : h.Base) (s : Fin A → Fin B × Fin B)
    (hw : 0 < h.base.weight b * clocSeqW A (h.law b) s) : Prp b (List.ofFn s) := by
  classical
  by_contra hn
  unfold AlmostSurely at hP
  rw [cloc_mean_eq_sum] at hP
  have hnn : ∀ b' s', 0 ≤ h.base.weight b' * clocSeqW A (h.law b') s' *
      (if Prp b' (List.ofFn s') then (0 : ℝ) else 1) := fun b' s' =>
    mul_nonneg (mul_nonneg (h.base.nonneg _) (clocSeqW_nonneg _ _ _)) (by split_ifs <;> norm_num)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ =>
    Finset.sum_nonneg fun s' _ => hnn b' s')).1 hP b (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ => hnn b s')).1 h1 s (Finset.mem_univ _)
  rw [ite_eq_right_iff.2 (fun h => absurd h hn), mul_one] at h2
  exact hw.ne' h2

end CUpHistory

/-- The pair differences of a pair sequence. -/
theorem cloc_pairDiff_ofFn {A B : ℕ} (s : Fin A → Fin B × Fin B) (k : Fin A) :
    CUpHistory.pairDiff (List.ofFn s) k = ((s k).1 : ℤ) - (s k).2 := by
  simp [CUpHistory.pairDiff, k.2]

end GelfondSarnak.PisotNumeration
