import GelfondSarnak.Power.DrawnDerivatives
import GelfondSarnak.Inverse.Packing

/-! # Small increments under the original independent draw law -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open scoped BigOperators

/-- Paper: b:sp-analytic. For a fixed draw there are at most `2K+1` companions at distance below
`K`. -/
theorem card_small_draw_fiber {B : ℕ} (i : Fin B) {K : ℝ} (hK : 0 ≤ K) :
    ((Finset.univ.filter (fun j : Fin B => |(drawDifference (i, j) : ℝ)| < K)).card : ℝ) ≤
      2 * K + 1 := by
  classical
  let S := Finset.univ.filter (fun j : Fin B => |(drawDifference (i, j) : ℝ)| < K)
  have heq (j : Fin B) : (drawDifference (i, j) : ℝ) = (i.val : ℝ) - j.val := by
    simp only [drawDifference, drawStep]
    push_cast
    ring
  have h := card_mul_gap_le S (fun j => (j.val : ℝ)) ((i.val : ℝ) - K)
    ((i.val : ℝ) + K) 1 (by norm_num) (by linarith)
    (fun j hj => by
      have hd := (Finset.mem_filter.mp hj).2
      rw [heq] at hd
      have h' := abs_lt.mp hd
      constructor <;> linarith [h'.1, h'.2])
    (fun j hj k hk hjk => by
      have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      have hzi : (j.val : ℤ) - k.val ≠ 0 := by omega
      have hp := abs_pos.mpr hzi
      have hz : (1 : ℤ) ≤ |(j.val : ℤ) - k.val| := by omega
      exact_mod_cast hz)
  dsimp only [S] at h
  nlinarith

/-- Paper: b:sp-analytic. Two original independent uniform draws have a small difference with
probability at most `(2K+1)/B`. -/
theorem uniform_small_difference_probability {B : ℕ} (hB : 0 < B) {K : ℝ} (hK : 0 ≤ K) :
    letI : NeZero B := ⟨hB.ne'⟩
    ((FiniteLaw.uniform (Fin B)).prod (FiniteLaw.uniform (Fin B))).real
      (fun t => if |(drawDifference t : ℝ)| < K then 1 else 0) ≤ (2 * K + 1) / B := by
  classical
  letI : NeZero B := ⟨hB.ne'⟩
  rw [FiniteLaw.prod_real]
  apply FiniteLaw.real_le_const
  intro i
  rw [FiniteLaw.uniform_real]
  simp only [Fintype.card_fin, Finset.sum_boole]
  rw [← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (card_small_draw_fiber i hK) (Nat.cast_nonneg B)

/-- Paper: b:sp-analytic. The original sample is bad if one of its increments is shorter than `K`.
-/
def drawHasSmall {B : ℕ} (K : ℝ) : {a : ℕ} → DrawSamples B a → Prop
  | 0, _ => False
  | _ + 1, t => drawHasSmall K t.1 ∨ |(drawDifference t.2 : ℝ)| < K

instance drawHasSmallDecidable {B a : ℕ} (K : ℝ) (t : DrawSamples B a) :
    Decidable (drawHasSmall K t) := Classical.propDecidable _

/-- Paper: b:sp-analytic. A good draw has no vanishing increment whenever `K` is positive. -/
theorem not_drawHasZero_of_not_small {B a : ℕ} {K : ℝ} (hK : 0 < K)
    (t : DrawSamples B a) (ht : ¬ drawHasSmall K t) : ¬ drawHasZero t := by
  induction a with
  | zero => exact not_false
  | succ a ih =>
    rintro (hz | hz)
    · exact ih t.1 (fun h => ht (Or.inl h)) hz
    · have he := (drawDifference_eq_zero_iff t.2).mpr hz
      exact ht (Or.inr (by simpa only [he, Int.cast_zero, abs_zero] using hK))

/-- Paper: b:sp-analytic. Every retained increment contributes its full lower size to the derivative
product. -/
theorem drawMagnitude_lower {B a : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (t : DrawSamples B a) (ht : ¬ drawHasSmall K t) : K ^ a ≤ drawMagnitude t := by
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    have hstep : K ≤ |(drawDifference t.2 : ℝ)| := le_of_not_gt (fun h => ht (Or.inr h))
    calc
      K ^ (a + 1) = K * K ^ a := by rw [pow_succ]; ring
      _ ≤ |(drawDifference t.2 : ℝ)| * drawMagnitude t.1 :=
        mul_le_mul hstep (ih t.1 (fun h => ht (Or.inl h))) (pow_nonneg hK a) (abs_nonneg _)
      _ = drawMagnitude t := rfl

/-- Paper: b:sp-analytic. All small-step failures cost at most `a(2K+1)/B` under the unchanged
product law. -/
theorem uniform_small_draw_probability {B : ℕ} (hB : 0 < B) {K : ℝ} (hK : 0 ≤ K) (a : ℕ) :
    letI : NeZero B := ⟨hB.ne'⟩
    (drawProductLaw (List.replicate a (FiniteLaw.uniform (Fin B)))).real
      (fun t => if drawHasSmall K t then 1 else 0) ≤ a * ((2 * K + 1) / B) := by
  classical
  letI : NeZero B := ⟨hB.ne'⟩
  induction a with
  | zero =>
    simp only [List.replicate_zero, drawProductLaw, drawHasSmall, ite_false, Nat.cast_zero, zero_mul]
    exact le_of_eq ((FiniteLaw.uniform PUnit).real_const 0)
  | succ a ih =>
    simp only [List.replicate_succ, List.length_cons, drawProductLaw, drawHasSmall]
    let P := drawProductLaw (List.replicate a (FiniteLaw.uniform (Fin B)))
    let p := FiniteLaw.uniform (Fin B)
    change (P.prod (p.prod p)).real
      (fun t => if drawHasSmall K t.1 ∨ |(drawDifference t.2 : ℝ)| < K then 1 else 0) ≤ _
    have hp := (P.prod (p.prod p)).real_mono
      (f := fun t => if drawHasSmall K t.1 ∨ |(drawDifference t.2 : ℝ)| < K then 1 else 0)
      (g := fun t => (if drawHasSmall K t.1 then 1 else 0) +
        (if |(drawDifference t.2 : ℝ)| < K then 1 else 0))
      (fun t => by split_ifs <;> norm_num <;> tauto)
    have hleft : (P.prod (p.prod p)).real (fun t => if drawHasSmall K t.1 then 1 else 0) =
        P.real (fun t => if drawHasSmall K t then 1 else 0) := by
      rw [FiniteLaw.prod_real]
      apply congrArg P.real
      funext i
      by_cases hi : drawHasSmall K i
      · simpa only [hi, ite_true] using (p.prod p).real_const (1 : ℝ)
      · simpa only [hi, ite_false] using (p.prod p).real_const (0 : ℝ)
    have hright : (P.prod (p.prod p)).real
        (fun t => if |(drawDifference t.2 : ℝ)| < K then 1 else 0) ≤ (2 * K + 1) / B := by
      rw [FiniteLaw.prod_real]
      apply P.real_le_const
      intro i
      exact uniform_small_difference_probability hB hK
    rw [FiniteLaw.real_add, hleft] at hp
    have he : (a + 1 : ℕ) * ((2 * K + 1) / B) = a * ((2 * K + 1) / B) + (2 * K + 1) / B := by
      push_cast
      ring
    rw [he]
    exact hp.trans (add_le_add ih hright)

end GelfondSarnak.PowerTransfer
