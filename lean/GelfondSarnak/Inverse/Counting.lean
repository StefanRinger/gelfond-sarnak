module

public import GelfondSarnak.Inverse.Packing

@[expose] public section

/-! # Finite counting for the simultaneous inverse polynomial estimate -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak

open scoped BigOperators

/-- Paper: a:weyl-inverse, a:grid-stability. Circle distance is at most the absolute value of any
real representative. -/
theorem circleNorm_le_abs (x : ℝ) : circleNorm x ≤ |x| := by
  rw [circleNorm_eq_abs_sub_round]
  simpa only [Int.cast_zero, sub_zero] using round_le x (0 : ℤ)

/-- Paper: a:weyl-inverse. Distinct integer points have real separation at least one. -/
theorem integer_separation {n m : ℤ} (h : n ≠ m) : (1 : ℝ) ≤ |(n : ℝ) - m| := by
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)

/-- Paper: a:weyl-inverse. A uniform real bound on every fiber bounds the size of the original
finite set. -/
theorem card_le_image_card_mul {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (f : ι → κ) (C : ℝ)
    (hf : ∀ b ∈ s.image f, ((s.filter (fun a => f a = b)).card : ℝ) ≤ C) :
    (s.card : ℝ) ≤ ((s.image f).card : ℝ) * C := by
  classical
  rw [Finset.card_eq_sum_card_image f s, Nat.cast_sum]
  calc
    (∑ b ∈ s.image f, ((s.filter (fun a => f a = b)).card : ℝ)) ≤ ∑ _b ∈ s.image f, C :=
      Finset.sum_le_sum hf
    _ = _ := by simp

/-- Paper: a:weyl-inverse. Integer points at which a nonconstant affine phase is nearly integral
satisfy the explicit neighborhood count. -/
theorem card_nearInteger_linear_le (A : Finset ℤ) (Y theta c eps : ℝ)
    (hY : 0 ≤ Y) (htheta : theta ≠ 0) (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hA : ∀ n ∈ A, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)
    (hnear : ∀ n ∈ A, circleNorm (theta * n + c) ≤ eps) :
    (A.card : ℝ) ≤ (3 + 2 * Y * |theta|) * (1 + 2 * eps / |theta|) := by
  classical
  let center := c + Y * theta
  let x := Y * |theta|
  let nearest : ℤ → ℤ := fun n => round (theta * n + c)
  have hx : 0 ≤ x := mul_nonneg hY (abs_nonneg _)
  have habs : 0 < |theta| := abs_pos.2 htheta
  have hphase (n : ℤ) (hn : n ∈ A) : |theta * n + c - center| ≤ x := by
    have hb := hA n hn
    have hn' : |(n : ℝ) - Y| ≤ Y := abs_le.2 ⟨by linarith, by linarith⟩
    calc
      |theta * n + c - center| = |theta| * |(n : ℝ) - Y| := by
        rw [← abs_mul]
        congr 1
        dsimp [center]
        ring
      _ ≤ |theta| * Y := mul_le_mul_of_nonneg_left hn' (abs_nonneg _)
      _ = x := by dsimp [x]; ring
  have hround (n : ℤ) (hn : n ∈ A) : |(nearest n : ℝ) - center| ≤ eps + x := by
    have hh := hnear n hn
    rw [circleNorm_eq_abs_sub_round, abs_sub_comm] at hh
    exact (abs_sub_le (nearest n : ℝ) (theta * n + c) center).trans
      (add_le_add hh (hphase n hn))
  have hT := card_le_length_div_gap (A.image nearest) (fun z : ℤ => (z : ℝ))
    (center - x - eps) (center + x + eps) 1 (by norm_num) (by linarith)
    (fun z hz => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hz
      have hh := abs_le.1 (hround n hn)
      constructor <;> linarith)
    (fun n hn m hm hnm => integer_separation hnm)
  have hT' : ((A.image nearest).card : ℝ) ≤ 3 + 2 * x := by
    norm_num only [div_one] at hT
    linarith
  have hfiber (z : ℤ) (hz : z ∈ A.image nearest) :
      ((A.filter (fun n => nearest n = z)).card : ℝ) ≤ 1 + 2 * eps / |theta| := by
    have hf := card_le_length_div_gap (A.filter (fun n => nearest n = z))
      (fun n : ℤ => theta * n + c) ((z : ℝ) - eps) ((z : ℝ) + eps) |theta| habs
      (by linarith)
      (fun n hn => by
        obtain ⟨hnA, hnz⟩ := Finset.mem_filter.1 hn
        have hh := hnear n hnA
        rw [circleNorm_eq_abs_sub_round] at hh
        change |theta * n + c - nearest n| ≤ eps at hh
        rw [hnz] at hh
        have hh' := abs_le.1 hh
        constructor <;> linarith)
      (fun n hn m hm hnm => by
        have hi := mul_le_mul_of_nonneg_left (integer_separation hnm) (abs_nonneg theta)
        rw [show theta * n + c - (theta * m + c) = theta * ((n : ℝ) - m) by ring, abs_mul]
        simpa only [mul_one] using hi)
    convert hf using 1 <;> ring
  have hc := card_le_image_card_mul A nearest (1 + 2 * eps / |theta|) hfiber
  have hpos : 0 ≤ 1 + 2 * eps / |theta| := by positivity
  exact hc.trans (by
    convert mul_le_mul_of_nonneg_right hT' hpos using 1 <;> dsimp [x] <;> ring)

/-- Paper: a:weyl-inverse. Positive density forces a short positive integer difference. -/
theorem exists_short_difference (A : Finset ℤ) (delta Y : ℝ) (hdelta : 0 < delta)
    (hY : 0 ≤ Y) (hdense : delta * Y ≤ A.card) (hlarge : 2 < delta * Y)
    (hA : ∀ n ∈ A, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y) :
    ∃ n ∈ A, ∃ m ∈ A, n < m ∧ ((m - n : ℤ) : ℝ) ≤ 4 / delta := by
  classical
  by_contra hn
  push_neg at hn
  have hs : ∀ n ∈ A, ∀ m ∈ A, n ≠ m → 4 / delta ≤ |(n : ℝ) - m| := by
    intro n hnA m hmA hnm
    rcases lt_or_gt_of_ne hnm with h | h
    · have hh := hn n hnA m hmA h
      rw [abs_of_nonpos (sub_nonpos.2 (by exact_mod_cast h.le))]
      push_cast at hh
      linarith
    · have hh := hn m hmA n hnA h
      rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h.le))]
      push_cast at hh
      linarith
  have hp := card_mul_gap_le A (fun n : ℤ => (n : ℝ)) 0 (2 * Y) (4 / delta)
    (by positivity) (by positivity) hA hs
  have hd := mul_le_mul_of_nonneg_right hdense (by positivity : 0 ≤ 4 / delta)
  have he : delta * Y * (4 / delta) = 4 * Y := by field_simp [hdelta.ne']
  rw [he] at hd
  have hh : 2 * Y ≤ 4 / delta := by linarith
  have hmul := (le_div_iff₀ hdelta).1 hh
  nlinarith

end GelfondSarnak
