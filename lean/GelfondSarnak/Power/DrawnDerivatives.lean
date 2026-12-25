import GelfondSarnak.Power.SignedDifferences

/-! # Exact derivative profiles of every sampled difference cube -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open Set
open scoped BigOperators ComplexConjugate

/-- Paper: b:sp-analytic. The actual forward-difference jet attached to the original independent
draw sample. -/
def drawJet {B : ℕ} : {a : ℕ} → DrawSamples B a → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ
  | 0, _, F => F
  | _ + 1, t, F => differenceJet (drawDifference t.2 : ℝ) (drawJet t.1 F)

/-- Paper: b:sp-analytic. The product of the absolute sizes of all sampled increments. -/
def drawMagnitude {B : ℕ} : {a : ℕ} → DrawSamples B a → ℝ
  | 0, _ => 1
  | _ + 1, t => |(drawDifference t.2 : ℝ)| * drawMagnitude t.1

/-- Paper: b:sp-analytic. Sampled increments obey their original finite draw range after casting to
the real line. -/
theorem drawDifference_abs_le {B : ℕ} (t : Fin B × Fin B) :
    |(drawDifference t : ℝ)| ≤ B := by
  have h := drawDifference_natAbs_le t
  have hr : ((drawDifference t).natAbs : ℝ) ≤ B := by exact_mod_cast h
  simpa only [Nat.cast_natAbs, Int.cast_abs] using hr

/-- Paper: b:sp-analytic. The multiplicative cube is exactly the character of the signed
forward-difference jet. -/
theorem drawCube_eq_drawJet {B a : ℕ} (t : DrawSamples B a) (F : ℕ → ℝ → ℝ) (y : ℤ) :
    drawCube t (fun n => e (F 0 (n : ℝ))) y =
      e ((-1 : ℝ) ^ a * drawJet t F 0 (y : ℝ)) := by
  induction a generalizing y with
  | zero => simp [drawCube, drawJet]
  | succ a ih =>
    simp only [drawCube, multiplicativeDifference, ih, drawJet, differenceJet]
    rw [← e_neg, ← e_add]
    apply congrArg e
    push_cast
    rw [pow_succ]
    ring

/-- Paper: b:sp-analytic. The entire derivative chain and its top signed profile survive every
nonzero draw, with all endpoint trims and every increment factor retained. -/
theorem drawJet_profile {B n r : ℕ} (t : DrawSamples B n) (F : ℕ → ℝ → ℝ)
    {a b lower upper : ℝ}
    (hF : DerivativeChainOn F (r + n) a b)
    (hbounds : SignedBoundsOn (F (r + n)) (Ioo a b) lower upper)
    (hmono : MonotoneOn (F (r + n)) (Ioo a b) ∨ AntitoneOn (F (r + n)) (Ioo a b))
    (ht : ¬ drawHasZero t) :
    DerivativeChainOn (drawJet t F) r (a + n * B) (b - n * B) ∧
      SignedBoundsOn (drawJet t F r) (Ioo (a + n * B) (b - n * B))
        (drawMagnitude t * lower) (drawMagnitude t * upper) ∧
      (MonotoneOn (drawJet t F r) (Ioo (a + n * B) (b - n * B)) ∨
        AntitoneOn (drawJet t F r) (Ioo (a + n * B) (b - n * B))) := by
  induction n generalizing r a b lower upper with
  | zero => simpa [drawJet, drawMagnitude] using And.intro hF (And.intro hbounds hmono)
  | succ n ih =>
    have ht' : ¬ drawHasZero t.1 := fun h => ht (Or.inl h)
    have hne : (drawDifference t.2 : ℝ) ≠ 0 := by
      exact_mod_cast (show drawDifference t.2 ≠ 0 from fun h => ht (Or.inr (drawDifference_eq_zero_iff t.2 |>.mp h)))
    have hr : r + (n + 1) = (r + 1) + n := by omega
    rw [hr] at hF hbounds hmono
    obtain ⟨hc, hb, hm⟩ := ih t.1 (r := r + 1) hF hbounds hmono ht'
    have hd := (hc.difference_bounded (Nat.cast_nonneg B) (drawDifference_abs_le t.2)).mono_order
      (show r ≤ r + 1 by omega)
    have hbd := differenceJet_signedBounds hc (Nat.cast_nonneg B) (drawDifference_abs_le t.2) hne hb
    have hmd := differenceJet_monotone_or_antitone hc (Nat.cast_nonneg B) (drawDifference_abs_le t.2) hm
    have haeq : a + (n : ℝ) * B + B = a + (n + 1 : ℕ) * B := by push_cast; ring
    have hbeq : b - (n : ℝ) * B - B = b - (n + 1 : ℕ) * B := by push_cast; ring
    rw [haeq, hbeq] at hd hbd hmd
    refine ⟨hd, ?_, ?_⟩
    · rcases hbd with hb | hb
      · left
        intro x hx
        simpa only [drawJet, drawMagnitude, mul_assoc] using hb x ⟨hx.1.le, hx.2.le⟩
      · right
        intro x hx
        simpa only [drawJet, drawMagnitude, mul_assoc] using hb x ⟨hx.1.le, hx.2.le⟩
    · rcases hmd with hm | hm
      · exact Or.inl (hm.mono Ioo_subset_Icc_self)
      · exact Or.inr (hm.mono Ioo_subset_Icc_self)

/-- Paper: b:sp-analytic. Nonzero sampled products have positive magnitude. -/
theorem drawMagnitude_pos {B a : ℕ} (t : DrawSamples B a) (ht : ¬ drawHasZero t) :
    0 < drawMagnitude t := by
  induction a with
  | zero => exact zero_lt_one
  | succ a ih =>
    apply mul_pos _ (ih t.1 (fun h => ht (Or.inl h)))
    apply abs_pos.mpr
    have hn : drawDifference t.2 ≠ 0 := fun h => ht (Or.inr ((drawDifference_eq_zero_iff t.2).mp h))
    exact_mod_cast hn

/-- Paper: b:sp-analytic. The absolute draw product never exceeds the full draw-range power. -/
theorem drawMagnitude_nonneg {B a : ℕ} (t : DrawSamples B a) : 0 ≤ drawMagnitude t := by
  induction a with
  | zero => exact zero_le_one
  | succ a ih => exact mul_nonneg (abs_nonneg _) (ih t.1)

/-- Paper: b:sp-analytic. The absolute draw product never exceeds the full draw-range power. -/
theorem drawMagnitude_le {B a : ℕ} (t : DrawSamples B a) : drawMagnitude t ≤ (B : ℝ) ^ a := by
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    have hnonneg : 0 ≤ drawMagnitude t.1 := drawMagnitude_nonneg t.1
    calc
      drawMagnitude t = |(drawDifference t.2 : ℝ)| * drawMagnitude t.1 := rfl
      _ ≤ (B : ℝ) * (B : ℝ) ^ a := mul_le_mul (drawDifference_abs_le t.2) (ih t.1) hnonneg (Nat.cast_nonneg B)
      _ = (B : ℝ) ^ (a + 1) := by rw [pow_succ]; ring

end GelfondSarnak.PowerTransfer
