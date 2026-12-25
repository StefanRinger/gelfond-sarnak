import GelfondSarnak.Power.Taylor
import GelfondSarnak.Stability.Crossings
import GelfondSarnak.Inverse.Packing

/-! # Exact level counting and preservation of the actual integer floors -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open scoped BigOperators
open Set Classical

/-- Paper: b:sp-analytic. A separated finite image meets a short neighborhood of one integer only a
bounded number of times. -/
theorem card_near_level_le {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    {gap eta : ℝ} (hgap : 0 < gap) (heta : 0 ≤ eta)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → gap ≤ |f i - f j|) (k : ℤ) :
    ((S.filter (fun i => |f i - k| ≤ eta)).card : ℝ) ≤ 2 * eta / gap + 1 := by
  have h := card_le_length_div_gap (S.filter (fun i => |f i - k| ≤ eta)) f
    ((k : ℝ) - eta) ((k : ℝ) + eta) gap hgap (by linarith)
    (fun i hi => by
      have hh := abs_le.mp (Finset.mem_filter.mp hi).2
      exact ⟨by linarith, by linarith⟩)
    (fun i hi j hj hij => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
  convert h using 1 <;> ring

/-- Paper: b:sp-analytic. Counting integer levels gives an explicit bound for any separated finite
image. -/
theorem card_near_integer_le {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    {A B gap eta : ℝ} (hAB : A ≤ B) (hgap : 0 < gap) (heta : 0 ≤ eta)
    (hbound : ∀ i ∈ S, A ≤ f i ∧ f i ≤ B)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → gap ≤ |f i - f j|) :
    ((S.filter (fun i => circleNorm (f i) ≤ eta)).card : ℝ) ≤
      (B - A + 2 * eta + 1) * (2 * eta / gap + 1) := by
  let levels := Finset.Icc ⌈A - eta⌉ ⌊B + eta⌋
  let C := fun k : ℤ => S.filter (fun i => |f i - k| ≤ eta)
  have hsub : S.filter (fun i => circleNorm (f i) ≤ eta) ⊆ levels.biUnion C := by
    intro i hi
    obtain ⟨hiS, hi⟩ := Finset.mem_filter.mp hi
    rw [circleNorm_eq_abs_sub_round] at hi
    have hb := hbound i hiS
    have ha := abs_le.mp hi
    have hk : round (f i) ∈ levels := by
      apply Finset.mem_Icc.mpr
      constructor
      · exact Int.ceil_le.mpr (by linarith)
      · exact Int.le_floor.mpr (by linarith)
    exact Finset.mem_biUnion.mpr ⟨round (f i), hk, Finset.mem_filter.mpr ⟨hiS, hi⟩⟩
  have hcard : ((S.filter (fun i => circleNorm (f i) ≤ eta)).card : ℝ) ≤
      ∑ k ∈ levels, ((C k).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hlevels : (levels.card : ℝ) ≤ B - A + 2 * eta + 1 := by
    have h := Stability.card_integerLevels_le (A := A - eta) (B := B + eta) (by linarith)
    convert h using 1 <;> ring
  calc
    ((S.filter (fun i => circleNorm (f i) ≤ eta)).card : ℝ) ≤ ∑ k ∈ levels, ((C k).card : ℝ) := hcard
    _ ≤ ∑ _k ∈ levels, (2 * eta / gap + 1) :=
      Finset.sum_le_sum (fun k _ => card_near_level_le S f hgap heta hsep k)
    _ = (levels.card : ℝ) * (2 * eta / gap + 1) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (B - A + 2 * eta + 1) * (2 * eta / gap + 1) :=
      mul_le_mul_of_nonneg_right hlevels (by positivity)

/-- Paper: b:sp-analytic. A positive derivative lower bound separates the actual values at distinct
integers. -/
theorem integer_values_separated_of_deriv {f : ℝ → ℝ} {a b gap : ℝ}
    (hgap : 0 ≤ gap) (hcont : ContinuousOn f (Icc a b))
    (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, gap ≤ deriv f x)
    {n m : ℤ} (hn : (n : ℝ) ∈ Icc a b) (hm : (m : ℝ) ∈ Icc a b) (hne : n ≠ m) :
    gap ≤ |f n - f m| := by
  have hdiff' : DifferentiableOn ℝ f (interior (Icc a b)) := by simpa only [interior_Icc] using hdiff
  have hderiv' : ∀ x ∈ interior (Icc a b), gap ≤ deriv f x := by simpa only [interior_Icc] using hderiv
  rcases lt_or_gt_of_ne hne with hnm | hmn
  · have hstep : (1 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast (show (1 : ℤ) ≤ m - n by omega)
    have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hdiff' hderiv'
      n hn m hm (by exact_mod_cast hnm.le)
    have habs : f m - f n ≤ |f n - f m| := by
      have hh := neg_le_abs (f n - f m)
      linarith
    nlinarith
  · have hstep : (1 : ℝ) ≤ (n : ℝ) - m := by exact_mod_cast (show (1 : ℤ) ≤ n - m by omega)
    have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hdiff' hderiv'
      m hm n hn (by exact_mod_cast hmn.le)
    have habs := le_abs_self (f n - f m)
    nlinarith

/-- Paper: b:sp-analytic. The elementary small-amplitude counting bound follows from actual
derivative bounds, not a discrepancy assumption. -/
theorem card_near_integer_of_deriv_bounds (S : Finset ℤ) {f : ℝ → ℝ} {a b lower upper eta : ℝ}
    (hab : a ≤ b) (hlower : 0 < lower) (heta : 0 ≤ eta)
    (hS : ∀ n ∈ S, (n : ℝ) ∈ Icc a b)
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, lower ≤ deriv f x ∧ deriv f x ≤ upper) :
    ((S.filter (fun n : ℤ => circleNorm (f n) ≤ eta)).card : ℝ) ≤
      (upper * (b - a) + 2 * eta + 1) * (2 * eta / lower + 1) := by
  have hdiff' : DifferentiableOn ℝ f (interior (Icc a b)) := by simpa only [interior_Icc] using hdiff
  have hlow : ∀ x ∈ interior (Icc a b), lower ≤ deriv f x := by
    simpa only [interior_Icc] using fun x hx => (hderiv x hx).1
  have hupp : ∀ x ∈ interior (Icc a b), deriv f x ≤ upper := by
    simpa only [interior_Icc] using fun x hx => (hderiv x hx).2
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff'
    (fun x hx => hlower.le.trans (hlow x hx))
  have hfAB := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hlen := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hdiff' hupp
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  have hcount := card_near_integer_le S (fun n : ℤ => f n) hfAB hlower heta
    (fun n hn => ⟨hmono (left_mem_Icc.mpr hab) (hS n hn) (hS n hn).1,
      hmono (hS n hn) (right_mem_Icc.mpr hab) (hS n hn).2⟩)
    (fun n hn m hm hne => integer_values_separated_of_deriv hlower.le hcont hdiff
      (fun x hx => (hderiv x hx).1) (hS n hn) (hS m hm) hne)
  exact hcount.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Paper: b:sp-pbox. Any changed actual floor forces proximity to an integer, measured before digit
pairing. -/
theorem circleNorm_le_of_floor_ne {x y : ℝ} (hfloor : Int.floor x ≠ Int.floor y) :
    circleNorm x ≤ |x - y| := by
  obtain ⟨k, hk⟩ := Stability.integer_between_of_floor_ne hfloor
  have hnearest : circleNorm x ≤ |x - k| := by
    rw [circleNorm_eq_abs_sub_round]
    exact round_le x k
  have hdist : |x - (k : ℝ)| ≤ |x - y| := by
    rcases le_total x y with hxy | hyx
    · rw [uIcc_of_le hxy] at hk
      obtain ⟨hklo, hkhi⟩ := hk
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [uIcc_of_ge hyx] at hk
      obtain ⟨hklo, hkhi⟩ := hk
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  exact hnearest.trans hdist

/-- Paper: b:sp-pbox. The model and true input have identical integer floors away from the
explicitly counted boundary event. -/
theorem floor_eq_of_circleNorm_gt {x y error : ℝ} (herror : |x - y| ≤ error)
    (hboundary : error < circleNorm x) : Int.floor x = Int.floor y := by
  by_contra hn
  exact (not_le_of_gt hboundary) ((circleNorm_le_of_floor_ne hn).trans herror)

end GelfondSarnak.PowerTransfer
