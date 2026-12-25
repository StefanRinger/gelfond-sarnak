import GelfondSarnak.PisotNumeration.CTermModesSum

/-!
# Smoothing a piecewise constant table against arbitrary weights

Paper, proof of Theorem `c:finite-state-orbit`: "For `μ, λ`, smooth the table at `H ≍ X^ε`.
Each mode, including constants, is a real polynomial twist on an interval and a progression".
The smoothing is the one of Lemma `c:table-modes` (proof), with `ρ = H^{−7C}`,
`K = ⌈H^{20C+m}⌉`, `G = K + 1`; here it is stated for an arbitrary index set and arbitrary
weights, with the mode sums as hypotheses, so that it applies to the twisted weights
`1_𝒫(n)u(n)e(Q₀(n))` (whose modes are polynomial twists, `a:polynomial-twist`) and, at fixed
`H`, to bounded multiplicative weights (whose modes are handled by `ccost:aperiodic-phase`).

* `cfOrb_class_smooth`: real weights `|w| ≤ w'`;
* `cfOrb_class_smooth_complex`: complex weights `|W| ≤ w'`, through `Re W` and `Im W`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Fejér degree `K = ⌈H^{20C+m}⌉` of the smoothing. -/
def cfOrbK (H : ℝ) (C m : ℕ) : ℕ := ⌈H ^ (20 * C + m)⌉₊

/-- The smoothing constant `c_H(m)`. -/
def cfOrbCH (m : ℕ) : ℝ := 1 / 2 + 4 * ((2 * m + 1) * (4 * m + 1)) + 2 * (2 * m + 1)

theorem cfOrbCH_pos (m : ℕ) : 0 < cfOrbCH m := by unfold cfOrbCH; positivity

open Classical in
/-- Paper: c:table-modes (proof), per class, for arbitrary real weights `|w| ≤ w'` on an
arbitrary finite index set: a function bounded by one and constant off at most `H^C` affine
hyperplanes, sampled at points of the cube, is its Haar average up to
`c_H H^{−6C} ∑ w' + 5((K+1)²)^m M`, where `M` bounds all nonzero modes of degree `≤ K` against
`w` and `w'`. -/
theorem cfOrb_class_smooth {H : ℝ} (hH : 2 ≤ H) (C : ℕ) (hC : 1 ≤ C)
    (hm : 1 ≤ Fintype.card ι) {f : (ι → ℝ) → ℂ} (hf1 : ∀ t, ‖f t‖ ≤ 1)
    (hpw : CTermPiecewise f (H ^ C)) (I : Finset ℕ) (w w' : ℕ → ℝ) (hww : ∀ n, |w n| ≤ w' n)
    (y : ℕ → ι → ℝ) (hy : ∀ n, y n ∈ cTermCube ι) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j : ι → Fin (cfOrbK H C (Fintype.card ι) + 1) × Fin (cfOrbK H C (Fintype.card ι) + 1),
      freqF j ≠ 0 → ‖∑ n ∈ I, (w n : ℂ) * ePhase (dotR (freqF j) (y n))‖ ≤ M)
    (hM' : ∀ j : ι → Fin (cfOrbK H C (Fintype.card ι) + 1) × Fin (cfOrbK H C (Fintype.card ι) + 1),
      freqF j ≠ 0 → ‖∑ n ∈ I, (w' n : ℂ) * ePhase (dotR (freqF j) (y n))‖ ≤ M) :
    ‖∑ n ∈ I, (w n : ℂ) * f (y n) - cTermHaar f * ∑ n ∈ I, (w n : ℂ)‖ ≤
      cfOrbCH (Fintype.card ι) * (H ^ (6 * C))⁻¹ * ∑ n ∈ I, w' n +
        5 * ((((cfOrbK H C (Fintype.card ι) : ℝ) + 1) ^ 2) ^ Fintype.card ι * M) := by
  set m := Fintype.card ι with hmdef
  set KF := cfOrbK H C m with hKFdef
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hK1 : H ^ (20 * C + m) ≤ KF := Nat.le_ceil _
  have hK2 : (KF : ℝ) < H ^ (20 * C + m) + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨-, hτb, hNb⟩ := cterm_param_bounds hH C m hC hm KF hK1 hK2
  set ρ : ℝ := (H ^ (7 * C))⁻¹ with hρdef
  have hp7 : 2 ≤ H ^ (7 * C) := by
    calc (2 : ℝ) ≤ H := hH
      _ = H ^ 1 := (pow_one H).symm
      _ ≤ _ := pow_le_pow_right₀ hH1 (by omega)
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρ2 : ρ ≤ 1 / 2 := by
    rw [hρdef]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have hp6 : 0 < H ^ (6 * C) := by positivity
  have hτ : (Fintype.card ι : ℝ) / (4 * (KF + 1) * ρ ^ 2) ≤ 1 / 2 := by
    have hp6' : (H ^ (6 * C))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hH1)
    linarith
  obtain ⟨F, hFc, hF0, hFf⟩ := hpw
  have hcore := cterm_class_core (lt_add_one KF) hρ hρ2 hτ hf1 F hF0 hFf I w w' hww y hy hM0
    hM hM'
  have hw'0 : 0 ≤ ∑ n ∈ I, w' n := sum_nonneg fun n _ => (abs_nonneg _).trans (hww n)
  have hNJ : (Fintype.card (ι → Fin (KF + 1) × Fin (KF + 1)) : ℝ) =
      (((KF : ℝ) + 1) ^ 2) ^ m := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  rw [hNJ] at hcore
  refine hcore.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hw'0) le_rfl)
  have hδ := cterm_near_bad_card (KF + 1) (by omega) F hF0 hρ hρ2
  obtain ⟨hN1, hN2⟩ := hNb F.card (Nat.cast_nonneg _) hFc
  have hG : (0 : ℝ) < ((KF + 1 : ℕ) : ℝ) := by positivity
  have hGm : ((KF + 1 : ℕ) : ℝ) ^ m = ((KF + 1 : ℕ) : ℝ) ^ (m - 1) * ((KF + 1 : ℕ) : ℝ) := by
    rw [← pow_succ]; congr 1; omega
  have hδ' : ((((univ : Finset (ι → Fin (KF + 1))).filter
      (fun c => ∃ e ∈ cTermCube ι ∩ cTermBad F ρ,
        Near ρ e (gridPt (KF + 1) c))).card : ℕ) : ℝ) / ((KF + 1 : ℕ) : ℝ) ^ m ≤
      (2 * m + 1) * (4 * m + 1) * (H ^ (6 * C))⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    refine hδ.trans ?_
    rw [hGm]
    have hpos : (0 : ℝ) < ((KF + 1 : ℕ) : ℝ) ^ (m - 1) := by positivity
    have e : (2 * (m : ℝ) + F.card) * ((4 * ρ * m * ((KF + 1 : ℕ) : ℝ) + 1) *
        ((KF + 1 : ℕ) : ℝ) ^ (m - 1)) =
        ((2 * m + F.card) * (4 * ρ * m + 1 / ((KF : ℝ) + 1))) *
          (((KF + 1 : ℕ) : ℝ) ^ (m - 1) * ((KF + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 4 * ρ * m = 4 * (H ^ (7 * C))⁻¹ * m := by rw [hρdef]
    rw [this]
    exact hN1
  have hεH : 2 * (F.card * (2 * (m : ℝ) + 1)) / ((KF + 1 : ℕ) : ℝ) ≤
      2 * (2 * m + 1) * (H ^ (6 * C))⁻¹ := by
    push_cast; exact hN2
  have hτ' : (m : ℝ) / (4 * ((KF : ℝ) + 1) * ρ ^ 2) ≤ (H ^ (6 * C))⁻¹ / 4 := hτb
  unfold cfOrbCH
  linarith

/-- Real and imaginary parts as combinations of `W` and `conj W`. -/
theorem cfOrb_re_eq (z : ℂ) : ((z.re : ℝ) : ℂ) = (z + conj z) / 2 := by
  apply Complex.ext <;> simp

theorem cfOrb_im_eq (z : ℂ) : ((z.im : ℝ) : ℂ) = (z - conj z) / (2 * Complex.I) := by
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> ring

/-- Mode bounds for `Re W` and `Im W` from those of `W` and `conj W`. -/
theorem cfOrb_mode_re_im (I : Finset ℕ) (W : ℕ → ℂ) (φ : ℕ → ℂ) {M : ℝ}
    (h1 : ‖∑ n ∈ I, W n * φ n‖ ≤ M) (h2 : ‖∑ n ∈ I, conj (W n) * φ n‖ ≤ M) :
    ‖∑ n ∈ I, (((W n).re : ℝ) : ℂ) * φ n‖ ≤ M ∧ ‖∑ n ∈ I, (((W n).im : ℝ) : ℂ) * φ n‖ ≤ M := by
  have hre : ∑ n ∈ I, (((W n).re : ℝ) : ℂ) * φ n =
      (∑ n ∈ I, W n * φ n + ∑ n ∈ I, conj (W n) * φ n) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by rw [cfOrb_re_eq]; ring
  have him : ∑ n ∈ I, (((W n).im : ℝ) : ℂ) * φ n =
      (∑ n ∈ I, W n * φ n - ∑ n ∈ I, conj (W n) * φ n) / (2 * Complex.I) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by rw [cfOrb_im_eq]; ring
  have hM0 : 0 ≤ M := (norm_nonneg _).trans h1
  refine ⟨?_, ?_⟩
  · rw [hre, norm_div]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]
    have := norm_add_le (∑ n ∈ I, W n * φ n) (∑ n ∈ I, conj (W n) * φ n)
    linarith
  · rw [him, norm_div]
    have : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
    rw [this]
    have := norm_sub_le (∑ n ∈ I, W n * φ n) (∑ n ∈ I, conj (W n) * φ n)
    linarith

/-- Paper: c:table-modes (proof), per class, for complex weights `|W| ≤ w'`: the bound of
`cfOrb_class_smooth` doubled, with mode bounds for `W`, `conj W` and `w'`. -/
theorem cfOrb_class_smooth_complex {H : ℝ} (hH : 2 ≤ H) (C : ℕ) (hC : 1 ≤ C)
    (hm : 1 ≤ Fintype.card ι) {f : (ι → ℝ) → ℂ} (hf1 : ∀ t, ‖f t‖ ≤ 1)
    (hpw : CTermPiecewise f (H ^ C)) (I : Finset ℕ) (W : ℕ → ℂ) (w' : ℕ → ℝ)
    (hww : ∀ n, ‖W n‖ ≤ w' n) (y : ℕ → ι → ℝ) (hy : ∀ n, y n ∈ cTermCube ι) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ j : ι → Fin (cfOrbK H C (Fintype.card ι) + 1) × Fin (cfOrbK H C (Fintype.card ι) + 1),
      freqF j ≠ 0 → ‖∑ n ∈ I, W n * ePhase (dotR (freqF j) (y n))‖ ≤ M)
    (hMc : ∀ j : ι → Fin (cfOrbK H C (Fintype.card ι) + 1) × Fin (cfOrbK H C (Fintype.card ι) + 1),
      freqF j ≠ 0 → ‖∑ n ∈ I, conj (W n) * ePhase (dotR (freqF j) (y n))‖ ≤ M)
    (hM' : ∀ j : ι → Fin (cfOrbK H C (Fintype.card ι) + 1) × Fin (cfOrbK H C (Fintype.card ι) + 1),
      freqF j ≠ 0 → ‖∑ n ∈ I, (w' n : ℂ) * ePhase (dotR (freqF j) (y n))‖ ≤ M) :
    ‖∑ n ∈ I, W n * f (y n) - cTermHaar f * ∑ n ∈ I, W n‖ ≤
      2 * (cfOrbCH (Fintype.card ι) * (H ^ (6 * C))⁻¹ * ∑ n ∈ I, w' n +
        5 * ((((cfOrbK H C (Fintype.card ι) : ℝ) + 1) ^ 2) ^ Fintype.card ι * M)) := by
  have hre : ∀ n, |(W n).re| ≤ w' n := fun n => (Complex.abs_re_le_norm _).trans (hww n)
  have him : ∀ n, |(W n).im| ≤ w' n := fun n => (Complex.abs_im_le_norm _).trans (hww n)
  have hRe := cfOrb_class_smooth hH C hC hm hf1 hpw I (fun n => (W n).re) w' hre y hy hM0
    (fun j hj => (cfOrb_mode_re_im I W _ (hM j hj) (hMc j hj)).1) hM'
  have hIm := cfOrb_class_smooth hH C hC hm hf1 hpw I (fun n => (W n).im) w' him y hy hM0
    (fun j hj => (cfOrb_mode_re_im I W _ (hM j hj) (hMc j hj)).2) hM'
  have hsplit : ∑ n ∈ I, W n * f (y n) - cTermHaar f * ∑ n ∈ I, W n =
      (∑ n ∈ I, (((W n).re : ℝ) : ℂ) * f (y n) - cTermHaar f * ∑ n ∈ I, (((W n).re : ℝ) : ℂ)) +
        Complex.I * (∑ n ∈ I, (((W n).im : ℝ) : ℂ) * f (y n) -
          cTermHaar f * ∑ n ∈ I, (((W n).im : ℝ) : ℂ)) := by
    have e1 : ∀ n, W n * f (y n) = (((W n).re : ℝ) : ℂ) * f (y n) +
        Complex.I * ((((W n).im : ℝ) : ℂ) * f (y n)) := fun n => by
      conv_lhs => rw [← Complex.re_add_im (W n)]
      ring
    have e2 : ∀ n, W n = (((W n).re : ℝ) : ℂ) + Complex.I * (((W n).im : ℝ) : ℂ) := fun n => by
      conv_lhs => rw [← Complex.re_add_im (W n)]
      ring
    rw [Finset.sum_congr rfl fun n _ => e1 n, Finset.sum_congr rfl fun n _ => e2 n,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  linarith

end GelfondSarnak.PisotNumeration
