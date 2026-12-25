import GelfondSarnak.Morphic.LetterMeans
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Profiles of words and their Fourier coefficients

Paper, Appendix E, subsection "Growth types and limiting profiles of complete words": the
profile measure `ρ_{j,v} = l_j^{-1} ∑_{r<l_j} U_j(v)[r] δ_{r/l_j}`; "These converge weakly to a
measure with bounded density"; "Profile convergence is uniform on the family `exp(iyx)` for `y`
in a fixed compact interval"; the Riemann–Lebesgue lemma for the limit.

Here a profile is handled through its distribution function `G_W(x) = |W|^{-1} ∑_{r<⌊x|W|⌋} W_r`
(`partialMean`) and the normalized Fourier sum `Φ_W(y) = |W|^{-1} ∑_r W_r e^{iyr/|W|}`
(`fourierMean`). If `G_{W_k} → G` pointwise, then `G` is `1`-Lipschitz (in real and imaginary
part), `Φ_{W_k}(y) → Ĝ(y) = ∫_0^1 e^{iyx} G'(x) dx` uniformly on compact `y`-sets, and
`Ĝ(y) → 0` as `|y| → ∞` (Riemann–Lebesgue).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset Complex

/-- The normalized distribution function `G_W(x) = |W|^{-1} ∑_{r<⌊x|W|⌋} W_r` of a word. -/
def partialMean (w : List ℂ) (x : ℝ) : ℂ :=
  (∑ r ∈ range ⌊x * w.length⌋₊, w.getD r 0) / w.length

/-- The normalized Fourier sum `Φ_W(y) = |W|^{-1} ∑_{r<|W|} W_r e^{iyr/|W|}`. -/
def fourierMean (w : List ℂ) (y : ℝ) : ℂ :=
  (∑ r ∈ range w.length, w.getD r 0 * exp (((y * r / w.length : ℝ) : ℂ) * I)) / w.length

theorem norm_cexp_sub_le (a b : ℝ) :
    ‖exp ((a : ℂ) * I) - exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have h : exp ((a : ℂ) * I) - exp ((b : ℂ) * I) =
      exp ((b : ℂ) * I) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))

theorem norm_getD_le {w : List ℂ} (hw : ∀ z ∈ w, ‖z‖ ≤ 1) (r : ℕ) : ‖w.getD r 0‖ ≤ 1 := by
  rcases lt_or_ge r w.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact hw _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]
    simp

theorem natFloor_sub_le (a b : ℝ) : |(⌊a⌋₊ : ℝ) - ⌊b⌋₊| ≤ |a - b| + 1 := by
  have key : ∀ a b : ℝ, (⌊a⌋₊ : ℝ) - ⌊b⌋₊ ≤ |a - b| + 1 := by
    intro a b
    rcases le_or_gt a 0 with ha | ha
    · rw [Nat.floor_eq_zero.mpr (show a < 1 by linarith)]
      simp only [Nat.cast_zero, zero_sub]
      have := abs_nonneg (a - b)
      have : (0 : ℝ) ≤ ⌊b⌋₊ := Nat.cast_nonneg _
      linarith
    · have h1 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha.le
      rcases le_or_gt b 0 with hb | hb
      · rw [Nat.floor_eq_zero.mpr (show b < 1 by linarith)]
        simp only [Nat.cast_zero, sub_zero]
        have := le_abs_self (a - b)
        linarith
      · have h2 : b < ⌊b⌋₊ + 1 := Nat.lt_floor_add_one b
        have := le_abs_self (a - b)
        linarith
  rw [abs_le]
  constructor
  · have := key b a
    rw [abs_sub_comm] at this
    linarith
  · exact key a b

theorem norm_sum_range_sub_le {w : List ℂ} (hw : ∀ z ∈ w, ‖z‖ ≤ 1) (m n : ℕ) :
    ‖∑ r ∈ range m, w.getD r 0 - ∑ r ∈ range n, w.getD r 0‖ ≤ |(m : ℝ) - n| := by
  rcases le_total m n with h | h
  · rw [← Finset.sum_range_add_sum_Ico _ h, sub_add_cancel_left, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun r _ => norm_getD_le hw r).trans ?_
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun r _ => norm_getD_le hw r).trans ?_
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

/-- `G_W` is `1`-Lipschitz up to `1/|W|`. -/
theorem norm_partialMean_sub_le {w : List ℂ} (hw : ∀ z ∈ w, ‖z‖ ≤ 1) (hl : w ≠ []) (x x' : ℝ) :
    ‖partialMean w x - partialMean w x'‖ ≤ |x - x'| + 1 / w.length := by
  have hl' : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_iff.mpr hl
  unfold partialMean
  rw [← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ hl']
  refine (norm_sum_range_sub_le hw _ _).trans ((natFloor_sub_le _ _).trans (le_of_eq ?_))
  rw [← sub_mul, abs_mul, abs_of_pos hl']
  field_simp

/-- Mesh approximation of `Φ_W` by Riemann–Stieltjes sums of `G_W`. -/
theorem norm_fourierMean_sub_mesh_le {w : List ℂ} (hw : ∀ z ∈ w, ‖z‖ ≤ 1) (hl : w ≠ [])
    (P : ℕ) (hP : 0 < P) (y : ℝ) :
    ‖fourierMean w y - ∑ p ∈ range P, exp (((y * p / P : ℝ) : ℂ) * I) *
        (partialMean w ((p + 1 : ℝ) / P) - partialMean w ((p : ℝ) / P))‖ ≤
      |y| * (1 / P + 1 / w.length) := by
  set l := w.length with hldef
  have hl' : (0 : ℝ) < l := by exact_mod_cast List.length_pos_iff.mpr hl
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  set n : ℕ → ℕ := fun p => ⌊((p : ℝ) / P) * l⌋₊ with hn
  have hn0 : n 0 = 0 := by simp [hn]
  have hnP : n P = l := by
    simp only [hn]
    rw [div_self hP'.ne', one_mul, Nat.floor_natCast]
  have hmono : ∀ p, n p ≤ n (p + 1) := fun p => by
    simp only [hn]
    refine Nat.floor_le_floor (mul_le_mul_of_nonneg_right ?_ hl'.le)
    push_cast
    exact div_le_div_of_nonneg_right (by linarith) hP'.le
  set e : ℕ → ℂ := fun r => w.getD r 0 * exp (((y * r / l : ℝ) : ℂ) * I) with he
  have htel : ∀ {M : Type} [AddCommGroup M] (f : ℕ → M),
      ∑ r ∈ range l, f r = ∑ p ∈ range P, ∑ r ∈ Ico (n p) (n (p + 1)), f r := by
    intro M _ f
    have h1 : ∀ p, ∑ r ∈ Ico (n p) (n (p + 1)), f r =
        ∑ r ∈ range (n (p + 1)), f r - ∑ r ∈ range (n p), f r := fun p =>
      Finset.sum_Ico_eq_sub _ (hmono p)
    simp only [h1]
    rw [Finset.sum_range_sub (fun p => ∑ r ∈ range (n p), f r), hnP, hn0]
    simp
  have hpm : ∀ p : ℕ, partialMean w ((p + 1 : ℝ) / P) - partialMean w ((p : ℝ) / P) =
      (∑ r ∈ Ico (n p) (n (p + 1)), w.getD r 0) / l := by
    intro p
    unfold partialMean
    rw [← sub_div, Finset.sum_Ico_eq_sub _ (hmono p)]
    simp only [hn]
    push_cast
    rfl
  have hmain : fourierMean w y - ∑ p ∈ range P, exp (((y * p / P : ℝ) : ℂ) * I) *
      (partialMean w ((p + 1 : ℝ) / P) - partialMean w ((p : ℝ) / P)) =
      (∑ p ∈ range P, ∑ r ∈ Ico (n p) (n (p + 1)), w.getD r 0 *
        (exp (((y * r / l : ℝ) : ℂ) * I) - exp (((y * p / P : ℝ) : ℂ) * I))) / l := by
    have h1 : fourierMean w y = (∑ p ∈ range P, ∑ r ∈ Ico (n p) (n (p + 1)),
        w.getD r 0 * exp (((y * r / l : ℝ) : ℂ) * I)) / l := by
      unfold fourierMean
      rw [← hldef, htel]
    have h2 : ∑ p ∈ range P, exp (((y * p / P : ℝ) : ℂ) * I) *
        (partialMean w ((p + 1 : ℝ) / P) - partialMean w ((p : ℝ) / P)) =
        (∑ p ∈ range P, ∑ r ∈ Ico (n p) (n (p + 1)),
          w.getD r 0 * exp (((y * p / P : ℝ) : ℂ) * I)) / l := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hpm p, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [h1, h2, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hmain, norm_div, Complex.norm_natCast, div_le_iff₀ hl']
  -- each term
  have hterm : ∀ p ∈ range P, ∀ r ∈ Ico (n p) (n (p + 1)),
      ‖w.getD r 0 * (exp (((y * r / l : ℝ) : ℂ) * I) - exp (((y * p / P : ℝ) : ℂ) * I))‖ ≤
        |y| * (1 / P + 1 / l) := by
    intro p _ r hr
    rw [Finset.mem_Ico] at hr
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_getD_le hw r)).trans ?_
    refine (norm_cexp_sub_le _ _).trans ?_
    have hr1 : ((p : ℝ) / P) * l - 1 < r := by
      have := Nat.lt_floor_add_one (((p : ℝ) / P) * l)
      have h2 : ((⌊((p : ℝ) / P) * l⌋₊ : ℕ) : ℝ) ≤ r := by exact_mod_cast hr.1
      linarith
    have hr2 : (r : ℝ) < ((p + 1 : ℝ) / P) * l := by
      have h2 : (r : ℝ) < ⌊((((p + 1 : ℕ) : ℝ)) / P) * l⌋₊ := by exact_mod_cast hr.2
      have h3 := Nat.floor_le (show (0 : ℝ) ≤ (((p + 1 : ℕ) : ℝ) / P) * l by positivity)
      push_cast at h2 h3
      linarith
    have hd : |(r : ℝ) / l - p / P| ≤ 1 / P + 1 / l := by
      rw [abs_le]
      constructor
      · have : (p : ℝ) / P - 1 / l < r / l := by
          rw [lt_div_iff₀ hl']
          have : ((p : ℝ) / P - 1 / l) * l = (p : ℝ) / P * l - 1 := by field_simp
          linarith
        have : (0 : ℝ) ≤ 1 / P := by positivity
        linarith
      · have : (r : ℝ) / l < (p + 1 : ℝ) / P := by
          rw [div_lt_iff₀ hl']
          linarith
        have h4 : (p + 1 : ℝ) / P = p / P + 1 / P := by ring
        have : (0 : ℝ) ≤ 1 / l := by positivity
        linarith
    calc |y * r / l - y * p / P| = |y| * |(r : ℝ) / l - p / P| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ |y| * (1 / P + 1 / l) := mul_le_mul_of_nonneg_left hd (abs_nonneg y)
  calc ‖∑ p ∈ range P, ∑ r ∈ Ico (n p) (n (p + 1)), w.getD r 0 *
        (exp (((y * r / l : ℝ) : ℂ) * I) - exp (((y * p / P : ℝ) : ℂ) * I))‖
      ≤ ∑ p ∈ range P, ∑ r ∈ Ico (n p) (n (p + 1)), |y| * (1 / P + 1 / l) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => hterm p hp r hr))
    _ = |y| * (1 / P + 1 / l) * l := by
        rw [← htel (fun _ => (|y| * (1 / P + 1 / l) : ℝ))]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ### The limit profile -/

/-- Real part of a profile. -/
def profileRe (G : ℝ → ℂ) (x : ℝ) : ℝ := (G x).re

/-- Imaginary part of a profile. -/
def profileIm (G : ℝ → ℂ) (x : ℝ) : ℝ := (G x).im

/-- The density `G' = (Re G)' + i (Im G)'` of a profile with Lipschitz parts. -/
def profileDensity (G : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.ofReal (deriv (profileRe G) x) + Complex.ofReal (deriv (profileIm G) x) * I

/-- `Ĝ(y) = ∫_0^1 e^{iyx} G'(x) dx`. -/
def profileFourier (G : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, exp (((y * x : ℝ) : ℂ) * I) * profileDensity G x

/-- Lipschitz real and imaginary parts with constant one. -/
def LipProfile (G : ℝ → ℂ) : Prop :=
  LipschitzWith 1 (profileRe G) ∧ LipschitzWith 1 (profileIm G)

theorem intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (h : IntervalIntegrable f MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => (f x : ℂ)) MeasureTheory.volume a b :=
  ⟨h.1.ofReal, h.2.ofReal⟩

theorem LipProfile.norm_density_le {G : ℝ → ℂ} (hG : LipProfile G) (x : ℝ) :
    ‖profileDensity G x‖ ≤ 2 := by
  unfold profileDensity
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
  have h1 := norm_deriv_le_of_lipschitz (x₀ := x) hG.1
  have h2 := norm_deriv_le_of_lipschitz (x₀ := x) hG.2
  push_cast at h1 h2
  linarith

theorem LipProfile.intervalIntegrable {G : ℝ → ℂ} (hG : LipProfile G) (a b : ℝ) :
    IntervalIntegrable (profileDensity G) MeasureTheory.volume a b := by
  have h1 := (hG.1.lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval
  have h2 := (hG.2.lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval
  unfold profileDensity
  exact (intervalIntegrable_ofReal h1.intervalIntegrable_deriv).add
    ((intervalIntegrable_ofReal h2.intervalIntegrable_deriv).mul_const I)

/-- Fundamental theorem of calculus for a Lipschitz profile. -/
theorem LipProfile.integral_density {G : ℝ → ℂ} (hG : LipProfile G) (a b : ℝ) :
    ∫ x in a..b, profileDensity G x = G b - G a := by
  have h1 := (hG.1.lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval
  have h2 := (hG.2.lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval
  unfold profileDensity
  rw [intervalIntegral.integral_add (intervalIntegrable_ofReal h1.intervalIntegrable_deriv)
    ((intervalIntegrable_ofReal h2.intervalIntegrable_deriv).mul_const I),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    h1.integral_deriv_eq_sub, h2.integral_deriv_eq_sub]
  apply Complex.ext <;> simp [profileRe, profileIm]

/-- Mesh approximation of `Ĝ` by Riemann–Stieltjes sums of `G`. -/
theorem norm_profileFourier_sub_mesh_le {G : ℝ → ℂ} (hG : LipProfile G) (P : ℕ) (hP : 0 < P)
    (y : ℝ) :
    ‖profileFourier G y - ∑ p ∈ range P, exp (((y * p / P : ℝ) : ℂ) * I) *
        (G ((p + 1 : ℝ) / P) - G ((p : ℝ) / P))‖ ≤ 2 * |y| / P := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  set e : ℝ → ℂ := fun x => exp (((y * x : ℝ) : ℂ) * I) with he
  have hec : Continuous e := by
    simp only [he]; fun_prop
  set a : ℕ → ℝ := fun k => (k : ℝ) / P with ha
  have hsplit : profileFourier G y =
      ∑ p ∈ range P, ∫ x in a p..a (p + 1), e x * profileDensity G x := by
    unfold profileFourier
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
      (hG.intervalIntegrable _ _).continuousOn_mul hec.continuousOn]
    simp only [ha, Nat.cast_zero, zero_div, div_self hP'.ne']
    rfl
  have hpiece : ∀ p : ℕ, exp (((y * p / P : ℝ) : ℂ) * I) *
      (G ((p + 1 : ℝ) / P) - G ((p : ℝ) / P)) =
      ∫ x in a p..a (p + 1), exp (((y * p / P : ℝ) : ℂ) * I) * profileDensity G x := by
    intro p
    rw [intervalIntegral.integral_const_mul, hG.integral_density]
    simp [ha]
  rw [hsplit, Finset.sum_congr rfl fun p _ => hpiece p, ← Finset.sum_sub_distrib]
  calc ‖∑ p ∈ range P, ((∫ x in a p..a (p + 1), e x * profileDensity G x) -
        ∫ x in a p..a (p + 1), exp (((y * p / P : ℝ) : ℂ) * I) * profileDensity G x)‖
      ≤ ∑ p ∈ range P, (|y| / P * 2) * |a (p + 1) - a p| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [← intervalIntegral.integral_sub
          ((hG.intervalIntegrable _ _).continuousOn_mul hec.continuousOn)
          ((hG.intervalIntegrable _ _).const_mul _)]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
        rw [← sub_mul, norm_mul]
        have hx' : x ∈ Set.uIcc (a p) (a (p + 1)) := Set.uIoc_subset_uIcc hx
        have hap : a p ≤ a (p + 1) := by
          simp only [ha]; push_cast
          exact div_le_div_of_nonneg_right (by linarith) hP'.le
        rw [Set.uIcc_of_le hap] at hx'
        refine mul_le_mul ?_ (hG.norm_density_le x) (norm_nonneg _) (by positivity)
        simp only [he]
        refine (norm_cexp_sub_le _ _).trans ?_
        rw [show y * x - y * p / P = y * (x - p / P) by ring, abs_mul]
        have h1 : |x - p / P| ≤ 1 / P := by
          simp only [ha] at hx'
          push_cast at hx'
          rw [abs_le]
          have e1 : ((p : ℝ) + 1) / P = p / P + 1 / P := by ring
          have : (0 : ℝ) ≤ 1 / P := by positivity
          constructor <;> linarith [hx'.1, hx'.2]
        calc |y| * |x - p / P| ≤ |y| * (1 / P) := mul_le_mul_of_nonneg_left h1 (abs_nonneg y)
          _ = |y| / P := by ring
    _ = 2 * |y| / P := by
        have : ∀ p : ℕ, |a (p + 1) - a p| = 1 / P := fun p => by
          simp only [ha]; push_cast
          rw [show ((p : ℝ) + 1) / P - p / P = 1 / P by ring, abs_of_pos (by positivity)]
        simp only [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

open Real in
/-- Riemann–Lebesgue for a Lipschitz profile: `Ĝ(y) → 0` as `|y| → ∞`. -/
theorem LipProfile.decay {G : ℝ → ℂ} (_hG : LipProfile G) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y, R ≤ |y| → ‖profileFourier G y‖ ≤ ε := by
  set f : ℝ → ℂ := Set.indicator (Set.Ioc 0 1) (profileDensity G) with hf
  have hRL := Real.tendsto_integral_exp_smul_cocompact f
  have key : ∀ y : ℝ, profileFourier G y = ∫ v, Real.fourierChar (-(v * (-y / (2 * π)))) • f v := by
    intro y
    have h1 : (fun v => Real.fourierChar (-(v * (-y / (2 * π)))) • f v) =
        Set.indicator (Set.Ioc 0 1) (fun v => exp (((y * v : ℝ) : ℂ) * I) * profileDensity G v) := by
      funext v
      by_cases hv : v ∈ Set.Ioc (0 : ℝ) 1
      · simp only [hf, Set.indicator_of_mem hv, Circle.smul_def, Real.fourierChar_apply,
          smul_eq_mul]
        congr 3
        field_simp
      · simp [hf, Set.indicator_of_notMem hv]
    rw [h1, MeasureTheory.integral_indicator measurableSet_Ioc, profileFourier,
      intervalIntegral.integral_of_le zero_le_one]
  have hmap : Tendsto (fun y : ℝ => -y / (2 * π)) (cocompact ℝ) (cocompact ℝ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    have h := (tendsto_dist_right_cocompact_atTop (0 : ℝ)).atTop_div_const (by positivity : (0:ℝ) < 2 * π)
    refine h.congr fun y => ?_
    simp only [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
  have hT : Tendsto (fun y => profileFourier G y) (cocompact ℝ) (𝓝 0) := by
    refine (hRL.comp hmap).congr fun y => ?_
    exact (key y).symm
  intro ε hε
  have h := hT.eventually (Metric.closedBall_mem_nhds (0 : ℂ) hε)
  rw [← Metric.cobounded_eq_cocompact,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ)).eventually_iff] at h
  obtain ⟨R, -, hR⟩ := h
  refine ⟨R + 1, fun y hy => ?_⟩
  have hy' : y ∈ (Metric.closedBall (0 : ℝ) R)ᶜ := by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le]
    linarith
  have := hR hy'
  simpa [Metric.mem_closedBall, dist_zero_right] using this

/-- Pointwise convergence of the distribution functions gives a Lipschitz limit profile and
convergence of the Fourier sums, uniformly on compact frequency sets. -/
theorem profile_limit {W : ℕ → List ℂ} (hW : ∀ k, ∀ z ∈ W k, ‖z‖ ≤ 1) (hne : ∀ k, W k ≠ [])
    (hlen : Tendsto (fun k => ((W k).length : ℝ)) atTop atTop) {G : ℝ → ℂ}
    (hG : ∀ x, Tendsto (fun k => partialMean (W k) x) atTop (𝓝 (G x))) :
    LipProfile G ∧ ∀ Y ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ y, |y| ≤ Y →
      ‖fourierMean (W k) y - profileFourier G y‖ ≤ ε := by
  have hinv : Tendsto (fun k => 1 / ((W k).length : ℝ)) atTop (𝓝 0) :=
    (hlen.inv_tendsto_atTop).congr fun k => (one_div _).symm
  have hlip : ∀ x x', ‖G x - G x'‖ ≤ |x - x'| := by
    intro x x'
    have h1 := ((hG x).sub (hG x')).norm
    have h2 : Tendsto (fun k => |x - x'| + 1 / ((W k).length : ℝ)) atTop (𝓝 (|x - x'| + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => norm_partialMean_sub_le (hW k) (hne k) x x'
  have hLip : LipProfile G := by
    constructor
    · refine LipschitzWith.of_dist_le_mul fun x x' => ?_
      simp only [profileRe, Real.dist_eq, NNReal.coe_one, one_mul]
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hlip x x')
    · refine LipschitzWith.of_dist_le_mul fun x x' => ?_
      simp only [profileIm, Real.dist_eq, NNReal.coe_one, one_mul]
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hlip x x')
  refine ⟨hLip, fun Y ε hε => ?_⟩
  -- mesh size
  obtain ⟨P, hP⟩ := exists_nat_gt (12 * |Y| / ε)
  have hP0 : 0 < P := by
    have : (0 : ℝ) ≤ 12 * |Y| / ε := by positivity
    exact_mod_cast (lt_of_le_of_lt this hP)
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP0
  have hYP : |Y| / P ≤ ε / 12 := by
    rw [div_le_iff₀ hP']
    rw [div_lt_iff₀ hε] at hP
    nlinarith
  -- convergence at the mesh points
  have hmesh : Tendsto (fun k => ∑ p ∈ range P, (‖partialMean (W k) ((p + 1 : ℝ) / P) -
      G ((p + 1 : ℝ) / P)‖ + ‖partialMean (W k) ((p : ℝ) / P) - G ((p : ℝ) / P)‖)) atTop
      (𝓝 (∑ p ∈ range P, ((0 : ℝ) + 0))) := by
    refine tendsto_finsetSum _ fun p _ => ?_
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (hG _)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp (hG _))
  simp only [add_zero, Finset.sum_const_zero] at hmesh
  filter_upwards [hmesh.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity)),
    (hinv.const_mul |Y|).eventually (gt_mem_nhds (show (|Y| * 0 : ℝ) < ε / 12 + |Y| * 0 by
      simp; positivity))] with k hk1 hk2
  intro y hy
  simp only [mul_zero, add_zero] at hk2
  have hA := norm_fourierMean_sub_mesh_le (hW k) (hne k) P hP0 y
  have hB := norm_profileFourier_sub_mesh_le hLip P hP0 y
  have hC : ‖∑ p ∈ range P, exp (((y * p / P : ℝ) : ℂ) * I) *
      (partialMean (W k) ((p + 1 : ℝ) / P) - partialMean (W k) ((p : ℝ) / P)) -
      ∑ p ∈ range P, exp (((y * p / P : ℝ) : ℂ) * I) * (G ((p + 1 : ℝ) / P) - G ((p : ℝ) / P))‖
      ≤ ε / 3 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ hk1.le)
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have : partialMean (W k) ((p + 1 : ℝ) / P) - partialMean (W k) ((p : ℝ) / P) -
        (G ((p + 1 : ℝ) / P) - G ((p : ℝ) / P)) =
        (partialMean (W k) ((p + 1 : ℝ) / P) - G ((p + 1 : ℝ) / P)) -
        (partialMean (W k) ((p : ℝ) / P) - G ((p : ℝ) / P)) := by ring
    rw [this]
    exact norm_sub_le _ _
  have hyY : |y| / P ≤ ε / 12 :=
    le_trans (div_le_div_of_nonneg_right (hy.trans (le_abs_self Y)) hP'.le) hYP
  have hyl : |y| * (1 / ((W k).length : ℝ)) ≤ ε / 12 := by
    have : (0 : ℝ) ≤ 1 / ((W k).length : ℝ) := by positivity
    calc |y| * (1 / ((W k).length : ℝ)) ≤ |Y| * (1 / ((W k).length : ℝ)) :=
          mul_le_mul_of_nonneg_right (hy.trans (le_abs_self Y)) this
      _ ≤ ε / 12 := hk2.le
  have hA' : |y| * (1 / P + 1 / ((W k).length : ℝ)) ≤ ε / 6 := by
    rw [mul_add]
    have : |y| * (1 / P) = |y| / P := by ring
    linarith
  have hB' : 2 * |y| / P ≤ ε / 6 := by
    have : 2 * |y| / P = 2 * (|y| / P) := by ring
    linarith
  have t1 := norm_sub_le_norm_sub_add_norm_sub (fourierMean (W k) y)
    (∑ p ∈ range P, exp (((y * p / P : ℝ) : ℂ) * I) *
      (partialMean (W k) ((p + 1 : ℝ) / P) - partialMean (W k) ((p : ℝ) / P)))
    (profileFourier G y)
  have t2 := norm_sub_le_norm_sub_add_norm_sub
    (∑ p ∈ range P, exp (((y * p / P : ℝ) : ℂ) * I) *
      (partialMean (W k) ((p + 1 : ℝ) / P) - partialMean (W k) ((p : ℝ) / P)))
    (∑ p ∈ range P, exp (((y * p / P : ℝ) : ℂ) * I) * (G ((p + 1 : ℝ) / P) - G ((p : ℝ) / P)))
    (profileFourier G y)
  rw [norm_sub_rev (∑ p ∈ range P, exp (((y * p / P : ℝ) : ℂ) * I) *
    (G ((p + 1 : ℝ) / P) - G ((p : ℝ) / P)))] at t2
  linarith

end

end GelfondSarnak.Morphic
