import GelfondSarnak.Power.SmallDraws

/-! # A finite higher derivative estimate from the verified difference chain -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open Set
open scoped BigOperators ComplexConjugate

/-- Paper: b:sp-analytic. Negating the real phase conjugates its exact interval average and
preserves its norm. -/
theorem norm_intervalMean_neg_phase (A : ℤ) (L : ℕ) (f : ℝ → ℝ) :
    ‖intervalMean A L (fun n => e (-f (n : ℝ)))‖ =
      ‖intervalMean A L (fun n => e (f (n : ℝ)))‖ := by
  simp only [intervalMean, intervalSum, e_neg, ← map_sum, norm_mul, norm_inv,
    Complex.norm_natCast, RCLike.norm_conj]

/-- Paper: b:sp-analytic. A verified first derivative chain with a constant sign gives the exact
normalized interval estimate. -/
theorem first_derivative_intervalMean {F : ℕ → ℝ → ℝ} (A : ℤ) {L : ℕ} (hL : 0 < L)
    {gap : ℝ} (hgap : 0 < gap)
    (hF : DerivativeChainOn F 1 A ((A : ℝ) + L))
    (hb : SignedBoundsOn (F 1) (Ioo A ((A : ℝ) + L)) gap (1 / 2))
    (hm : MonotoneOn (F 1) (Ioo A ((A : ℝ) + L)) ∨
      AntitoneOn (F 1) (Ioo A ((A : ℝ) + L))) :
    ‖intervalMean A L (fun n => e (F 0 (n : ℝ)))‖ ≤ 1 / ((L : ℝ) * gap) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  have heq : (A : ℝ) + (M + 1 : ℕ) = A + M + 1 := by push_cast; ring
  rw [heq] at hF hb hm
  have hd : DifferentiableOn ℝ (F 0) (Ioo (A : ℝ) (A + M + 1)) :=
    fun x hx => (hF.derivative 0 (by omega) x hx).differentiableAt.differentiableWithinAt
  have hv : ∀ x ∈ Ioo (A : ℝ) (A + M + 1), deriv (F 0) x = F 1 x :=
    fun x hx => (hF.derivative 0 (by omega) x hx).deriv
  have hmd : MonotoneOn (deriv (F 0)) (Ioo (A : ℝ) (A + M + 1)) ∨
      AntitoneOn (deriv (F 0)) (Ioo (A : ℝ) (A + M + 1)) := by
    rcases hm with hm | hm
    · left
      intro x hx y hy hxy
      rw [hv x hx, hv y hy]
      exact hm hx hy hxy
    · right
      intro x hx y hy hxy
      rw [hv x hx, hv y hy]
      exact hm hx hy hxy
  have hsum : ‖∑ n ∈ Finset.range (M + 1), e (F 0 ((A : ℝ) + n))‖ ≤ 1 / gap := by
    rcases hb with hb | hb
    · exact first_derivative_sum_of_deriv (F 0) A M hgap (hF.continuous 0 (by omega)) hd
        (fun x hx => by rw [hv x hx]; exact hb x hx) hmd
    · exact first_derivative_sum_of_negative_deriv (F 0) A M hgap (hF.continuous 0 (by omega)) hd
        (fun x hx => by rw [hv x hx]; exact hb x hx) hmd
  rw [intervalMean, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum' : ‖intervalSum A (M + 1) (fun n => e (F 0 (n : ℝ)))‖ ≤ 1 / gap := by
    simpa only [intervalSum, Int.cast_add, Int.cast_natCast] using hsum
  calc
    ((M + 1 : ℕ) : ℝ)⁻¹ * ‖intervalSum A (M + 1) (fun n => e (F 0 (n : ℝ)))‖ ≤
        ((M + 1 : ℕ) : ℝ)⁻¹ * (1 / gap) :=
      mul_le_mul_of_nonneg_left hsum' (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 1 / (((M + 1 : ℕ) : ℝ) * gap) := by ring

/-- Paper: b:sp-analytic. Every retained sample cube satisfies the first derivative estimate with
the complete product lower bound. -/
theorem norm_drawCubeMean_le_of_derivative {B n L : ℕ} (t : DrawSamples B n)
    (F : ℕ → ℝ → ℝ) (A : ℤ) (hL : 0 < L) {K lower upper : ℝ}
    (hK : 0 < K) (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hsmall : (B : ℝ) ^ n * upper ≤ 1 / 2)
    (hF : DerivativeChainOn F (n + 1) ((A : ℝ) - n * B) ((A : ℝ) + L + n * B))
    (hb : SignedBoundsOn (F (n + 1))
      (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B)) lower upper)
    (hm : MonotoneOn (F (n + 1)) (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B)) ∨
      AntitoneOn (F (n + 1)) (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B)))
    (ht : ¬ drawHasSmall K t) :
    ‖intervalMean A L (drawCube t (fun y => e (F 0 (y : ℝ))))‖ ≤
      1 / ((L : ℝ) * (K ^ n * lower)) := by
  have hFn : DerivativeChainOn F (1 + n) ((A : ℝ) - n * B) ((A : ℝ) + L + n * B) := by
    simpa only [Nat.add_comm] using hF
  have hbn : SignedBoundsOn (F (1 + n))
      (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B)) lower upper := by
    simpa only [Nat.add_comm] using hb
  have hmn : MonotoneOn (F (1 + n)) (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B)) ∨
      AntitoneOn (F (1 + n)) (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B)) := by
    simpa only [Nat.add_comm] using hm
  obtain ⟨hc, hb', hm'⟩ := drawJet_profile t F hFn hbn hmn (not_drawHasZero_of_not_small hK t ht)
  have hae : (A : ℝ) - (n : ℝ) * B + n * B = A := by ring
  have hbe : (A : ℝ) + L + (n : ℝ) * B - n * B = A + L := by ring
  rw [hae, hbe] at hc hb' hm'
  have hlo : K ^ n * lower ≤ drawMagnitude t * lower :=
    mul_le_mul_of_nonneg_right (drawMagnitude_lower hK.le t ht) hlower.le
  have hup : drawMagnitude t * upper ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (drawMagnitude_le t) hupper).trans hsmall
  have hb'' : SignedBoundsOn (drawJet t F 1) (Ioo (A : ℝ) (A + L)) (K ^ n * lower) (1 / 2) := by
    rcases hb' with hb' | hb'
    · left
      intro x hx
      exact ⟨hlo.trans (hb' x hx).1, (hb' x hx).2.trans hup⟩
    · right
      intro x hx
      exact ⟨by linarith [(hb' x hx).1], by linarith [(hb' x hx).2]⟩
  have hh := first_derivative_intervalMean A hL (mul_pos (pow_pos hK _) hlower) hc hb'' hm'
  have he : drawCube t (fun y => e (F 0 (y : ℝ))) =
      fun y : ℤ => e ((-1 : ℝ) ^ n * drawJet t F 0 (y : ℝ)) := funext (drawCube_eq_drawJet t F)
  rw [he]
  rcases neg_one_pow_eq_or ℝ n with hs | hs
  · simpa only [hs, one_mul] using hh
  · simpa only [hs, neg_one_mul, norm_intervalMean_neg_phase] using hh

/-- Paper: b:sp-analytic. Higher derivative cancellation follows from actual derivative bounds,
small-step counting, and interval van der Corput, with all constants explicit. -/
theorem interval_higher_derivative {B n L : ℕ} (hn : 1 ≤ n) (hB : 0 < B) (hL : 0 < L)
    (F : ℕ → ℝ → ℝ) (A : ℤ) {K lower upper : ℝ}
    (hK : 0 < K) (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hsmall : (B : ℝ) ^ n * upper ≤ 1 / 2)
    (hF : DerivativeChainOn F (n + 1) ((A : ℝ) - n * B) ((A : ℝ) + L + n * B))
    (hb : SignedBoundsOn (F (n + 1))
      (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B)) lower upper)
    (hm : MonotoneOn (F (n + 1)) (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B)) ∨
      AntitoneOn (F (n + 1)) (Ioo ((A : ℝ) - n * B) ((A : ℝ) + L + n * B))) :
    ‖intervalMean A L (fun y => e (F 0 (y : ℝ)))‖ ^ (2 ^ n) ≤
      n * ((2 * K + 1) / B) + vdError n B L + 1 / ((L : ℝ) * (K ^ n * lower)) := by
  classical
  letI : NeZero B := ⟨hB.ne'⟩
  let p := FiniteLaw.uniform (Fin B)
  let ps := List.replicate n p
  have hlen : ps.length = n := List.length_replicate ..
  have hlist : p :: List.replicate (n - 1) p = ps := by
    dsimp only [ps]
    rw [← List.replicate_succ]
    congr 1
    omega
  have hv := interval_vanDerCorput p (List.replicate (n - 1) p) A hL
    (fun y => e (F 0 (y : ℝ))) (fun y => by simp)
  rw [hlist, hlen] at hv
  have herr : 0 ≤ 1 / ((L : ℝ) * (K ^ n * lower)) := by positivity
  have hpoint (t : DrawSamples B ps.length) :
      (intervalMean A L (drawCube t (fun y => e (F 0 (y : ℝ))))).re ≤
        (if drawHasSmall K t then 1 else 0) + 1 / ((L : ℝ) * (K ^ n * lower)) := by
    apply (Complex.re_le_norm _).trans
    by_cases ht : drawHasSmall K t
    · rw [if_pos ht]
      exact (norm_intervalMean_le A L _ (norm_drawCube_le t _ (fun y => by simp))).trans (by linarith)
    · rw [if_neg ht, zero_add]
      have hnF : DerivativeChainOn F (ps.length + 1)
          ((A : ℝ) - ps.length * B) ((A : ℝ) + L + ps.length * B) := by
        simpa only [hlen] using hF
      have hh := norm_drawCubeMean_le_of_derivative t F A hL hK hlower hupper
        (by simpa only [hlen] using hsmall) hnF
        (by simpa only [hlen] using hb) (by simpa only [hlen] using hm) ht
      simpa only [hlen] using hh
  have havg := (drawProductLaw ps).real_mono hpoint
  rw [FiniteLaw.real_add, FiniteLaw.real_const] at havg
  have hbad := uniform_small_draw_probability hB hK.le n
  have hcorr : (drawnCubeMean A L ps (fun y => e (F 0 (y : ℝ)))).re ≤
      n * ((2 * K + 1) / B) + 1 / ((L : ℝ) * (K ^ n * lower)) := by
    rw [drawnCubeMean, FiniteLaw.complex_re]
    exact havg.trans (add_le_add hbad le_rfl)
  linarith

end GelfondSarnak.PowerTransfer
