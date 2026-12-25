module

public import GelfondSarnak.Differencing.Cubes

@[expose] public section

/-!
# Uniform differences and their zero event

The probability of a vanishing increment is bounded on the original
product sample space, without conditioning the remaining coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open scoped BigOperators ComplexConjugate

/-- Paper: a:weyl. A sampled difference vanishes exactly on the diagonal pair. -/
theorem drawDifference_eq_zero_iff {B : ℕ} (t : Fin B × Fin B) :
    drawDifference t = 0 ↔ t.1 = t.2 := by
  unfold drawDifference drawStep
  constructor
  · intro h
    apply Fin.ext
    omega
  · rintro h
    simp [h]

/-- Paper: a:weyl. Every sampled difference has absolute value at most the draw range. -/
theorem drawDifference_natAbs_le {B : ℕ} (t : Fin B × Fin B) :
    (drawDifference t).natAbs ≤ B := by
  have h1 := t.1.isLt
  have h2 := t.2.isLt
  unfold drawDifference drawStep
  omega

/-- Paper: a:weyl. The event that some independently sampled difference is zero. -/
def drawHasZero {B : ℕ} : {a : ℕ} → DrawSamples B a → Prop
  | 0, _ => False
  | a + 1, t => drawHasZero t.1 ∨ t.2.1 = t.2.2

instance drawHasZeroDecidable {B a : ℕ} (t : DrawSamples B a) : Decidable (drawHasZero t) :=
  Classical.propDecidable _

/-- Paper: a:weyl. The recursive zero event is exactly a zero coordinate of the increment vector. -/
theorem drawHasZero_iff {B a : ℕ} (t : DrawSamples B a) :
    drawHasZero t ↔ ∃ i : Fin a, drawVector t i = 0 := by
  induction a with
  | zero => simp [drawHasZero]
  | succ a ih =>
    rw [drawHasZero, ih t.1]
    simp only [drawVector, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
      drawDifference_eq_zero_iff]
    exact or_comm

/-- Paper: a:weyl. Every coordinate of the increment vector satisfies the same range bound. -/
theorem drawVector_natAbs_le {B a : ℕ} (t : DrawSamples B a) (i : Fin a) :
    (drawVector t i).natAbs ≤ B := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · exact drawDifference_natAbs_le t.2
    · exact ih t.1 i

/-- Paper: a:weyl. Two independent uniform draws agree with probability exactly `1/B`. -/
theorem uniform_diagonal_probability {B : ℕ} (hB : 0 < B) :
    letI : NeZero B := ⟨hB.ne'⟩
    ((FiniteLaw.uniform (Fin B)).prod (FiniteLaw.uniform (Fin B))).real
      (fun t => if t.1 = t.2 then 1 else 0) = (B : ℝ)⁻¹ := by
  classical
  letI : NeZero B := ⟨hB.ne'⟩
  rw [FiniteLaw.prod_real]
  have he (i : Fin B) : (FiniteLaw.uniform (Fin B)).real
      (fun j => if i = j then 1 else 0) = (B : ℝ)⁻¹ := by
    rw [FiniteLaw.uniform_real]
    simp
  simp_rw [he]
  exact FiniteLaw.real_const _ _

/-- Paper: a:weyl. The union of all zero-difference events has probability at most `a/B`. -/
theorem uniform_zero_probability_le {B : ℕ} (hB : 0 < B) (a : ℕ) :
    letI : NeZero B := ⟨hB.ne'⟩
    (drawProductLaw (List.replicate a (FiniteLaw.uniform (Fin B)))).real
      (fun t => if drawHasZero t then 1 else 0) ≤ a / (B : ℝ) := by
  classical
  letI : NeZero B := ⟨hB.ne'⟩
  induction a with
  | zero =>
    simp only [List.replicate_zero, drawProductLaw, drawHasZero, if_false, Nat.cast_zero, zero_div]
    change (FiniteLaw.uniform PUnit).real (fun _ => (0 : ℝ)) ≤ 0
    rw [FiniteLaw.real_const]
  | succ a ih =>
    simp only [List.replicate_succ, List.length_cons, drawProductLaw, drawHasZero]
    let P := drawProductLaw (List.replicate a (FiniteLaw.uniform (Fin B)))
    let p := FiniteLaw.uniform (Fin B)
    change ((P.prod (p.prod p)).real
      (fun t => if drawHasZero t.1 ∨ t.2.1 = t.2.2 then 1 else 0)) ≤ (a + 1 : ℕ) / (B : ℝ)
    have hp := (P.prod (p.prod p)).real_mono
      (f := fun t => if drawHasZero t.1 ∨ t.2.1 = t.2.2 then 1 else 0)
      (g := fun t => (if drawHasZero t.1 then 1 else 0) + (if t.2.1 = t.2.2 then 1 else 0))
      (fun t => by split_ifs <;> norm_num at * <;> tauto)
    have hleft : (P.prod (p.prod p)).real (fun t => if drawHasZero t.1 then 1 else 0) =
        P.real (fun t => if drawHasZero t then 1 else 0) := by
      rw [FiniteLaw.prod_real]
      apply congrArg P.real
      funext i
      by_cases hi : drawHasZero i
      · simpa only [hi, ite_true] using (p.prod p).real_const (1 : ℝ)
      · simpa only [hi, ite_false] using (p.prod p).real_const (0 : ℝ)
    have hright : (P.prod (p.prod p)).real (fun t => if t.2.1 = t.2.2 then 1 else 0) =
        (B : ℝ)⁻¹ := by
      rw [FiniteLaw.prod_real]
      change P.real (fun _ => (p.prod p).real (fun t => if t.1 = t.2 then 1 else 0)) = _
      rw [show (p.prod p).real (fun t => if t.1 = t.2 then 1 else 0) = (B : ℝ)⁻¹ from
        uniform_diagonal_probability hB]
      exact P.real_const _
    rw [FiniteLaw.real_add, hleft, hright] at hp
    have he : (a + 1 : ℕ) / (B : ℝ) = a / (B : ℝ) + (B : ℝ)⁻¹ := by push_cast; ring
    rw [he]
    exact hp.trans (add_le_add ih le_rfl)

end GelfondSarnak
