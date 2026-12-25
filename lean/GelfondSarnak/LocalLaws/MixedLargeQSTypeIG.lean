import GelfondSarnak.LocalLaws.MixedLargeQSTypeIF

/-!
# Mixed character bounds, case Q, Type I: one interval at the scale `Y`

Paper, Appendix `pisot-laws.tex`, proof of `cllt:jointlarge`, case Q, Type I
(`g = 1`, `1 ≤ m₁ ≤ X^{2b}`, `Y = X/m₁`, `N = Y^{ζ₁}`): every summation interval
`J ⊆ [Y, 2Y)` admits the local representation of case Q with error `C Y^{-c}`. Short intervals
(`#J ≤ Y^{1-c'} + 1`) take the empty data measure; long ones contain a box
(`csmp4_Jbox`) and are handled by `mixedQ_typeI_long`.

* `mixedQ_typeI_XY`: the relations between `X`, `Y`, `m₁` and `N`;
* `mixedQCerrI`, `mixedQcerrI`: the constants of the error;
* `mixedQ_typeI_short`: short intervals;
* `mixedQ_typeI_boxY`: one interval.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- The relations between `X`, `Y = X/m₁` and `m₁ ≤ X^{2b}`. -/
theorem mixedQ_typeI_XY {s : ℕ} (hs : 1 ≤ s) {X Y Y₀ : ℝ} {m₁ : ℕ} (hY₀ : 1 ≤ Y₀)
    (hX : Y₀ ^ 2 ≤ X) (hm₁ : 1 ≤ m₁) (hm₁X : (m₁ : ℝ) ≤ X ^ (2 * mixedQBexp s))
    (hYdef : Y = X / m₁) :
    X = m₁ * Y ∧ Y₀ ≤ Y ∧ 1 ≤ Y ∧ Y ≤ X ∧ X ≤ Y ^ (4 / 3 : ℝ) ∧
      (m₁ : ℝ) ^ s ≤ (Y ^ mixedQZeta1 s) ^ (1 / 2000 : ℝ) := by
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hm₁0 : (0 : ℝ) < m₁ := by linarith
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hY₀) hX
  have hX0 : 0 < X := by linarith
  have hb8 := mixedQBexp_le s
  have hb0 := mixedQBexp_pos hs
  have hζ0 := mixedQZeta1_pos s
  have hXY : X = m₁ * Y := by rw [hYdef]; field_simp
  have hY34 : X ^ (3 / 4 : ℝ) ≤ Y := by
    have h1 : X / X ^ (2 * mixedQBexp s) ≤ Y := by
      rw [hYdef]; exact div_le_div_of_nonneg_left hX0.le hm₁0 hm₁X
    have h2 : X / X ^ (2 * mixedQBexp s) = X ^ (1 - 2 * mixedQBexp s) := by
      rw [Real.rpow_sub hX0, Real.rpow_one]
    have h3 : X ^ (3 / 4 : ℝ) ≤ X ^ (1 - 2 * mixedQBexp s) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [h2] at h1; exact h3.trans h1
  have hY₀Y : Y₀ ≤ Y := by
    refine le_trans ?_ hY34
    refine csmp4_le_rpow_of (by linarith) (by norm_num) ?_
    calc Y₀ ^ (1 / (3 / 4) : ℝ) ≤ Y₀ ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY₀ (by norm_num)
      _ = Y₀ ^ 2 := Real.rpow_natCast _ _
      _ ≤ X := hX
  have hY1 : 1 ≤ Y := le_trans hY₀ hY₀Y
  have hY0 : 0 < Y := by linarith
  have hYX : Y ≤ X := by
    rw [hXY]; nlinarith
  have hX43 : X ≤ Y ^ (4 / 3 : ℝ) := by
    calc X = (X ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) := by
          rw [← Real.rpow_mul hX0.le]; norm_num
      _ ≤ Y ^ (4 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hY34 (by norm_num)
  refine ⟨hXY, hY₀Y, hY1, hYX, hX43, ?_⟩
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hbζ : mixedQBexp s * (8000 * s) ≤ mixedQZeta1 s := by
    have := min_le_right (1 / 8 : ℝ) (mixedQZeta1 s / (8000 * s))
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  calc (m₁ : ℝ) ^ s ≤ (X ^ (2 * mixedQBexp s)) ^ s := pow_le_pow_left₀ hm₁0.le hm₁X s
    _ = X ^ (2 * mixedQBexp s * s) := by rw [← Real.rpow_mul_natCast hX0.le]
    _ ≤ X ^ ((3 / 4 : ℝ) * (mixedQZeta1 s / 3000)) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
    _ = (X ^ (3 / 4 : ℝ)) ^ (mixedQZeta1 s / 3000) := Real.rpow_mul hX0.le _ _
    _ ≤ Y ^ (mixedQZeta1 s / 3000) := Real.rpow_le_rpow (by positivity) hY34 (by positivity)
    _ ≤ Y ^ (mixedQZeta1 s / 2000) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    _ = (Y ^ mixedQZeta1 s) ^ (1 / 2000 : ℝ) := by rw [← Real.rpow_mul hY0.le]; ring_nf

/-- The constant of the error of Type I. -/
def mixedQCerrI (s q : ℕ) (Ctr Lstar ε CA1 CR : ℝ) : ℝ :=
  Ctr + 4 * (2 * Lstar / ε + 1) * CA1 * ((q : ℝ) ^ 4 + 2) + 12 + (2 * CR * 3 ^ s + 5) + 1 + 2

/-- The exponent of the error of Type I: `min(ζ₁ ε, κ'/2, c')`, `κ' = min(κ, 1/2)`. -/
def mixedQcerrI (s : ℕ) (ε κ : ℝ) : ℝ :=
  min (min (mixedQZeta1 s * ε) (min κ (1 / 2) / 2)) (costsCut s)

theorem mixedQcerrI_pos (s : ℕ) {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) : 0 < mixedQcerrI s ε κ :=
  lt_min (lt_min (mul_pos (mixedQZeta1_pos s) hε) (by positivity)) (costsCut_pos s)

/-- Short intervals: the empty data measure. -/
theorem mixedQ_typeI_short {sh : MixedQShape} {ε N : ℝ} {k : ℕ} {α Y : ℝ} {G : ℕ → ℂ}
    {J : Finset ℕ} (fr : MixedFrame sh.ng sh.cs.nfam)
    (hfr : MixedFrameOK fr N (mixedQRadix sh.q ε N : ℝ) ε sh.cs.C₀ sh.cs.CA sh.cs.cgrid
      sh.cs.Lb)
    (hmB : 0 ≤ sh.massBound) (hsl : 0 ≤ sh.cs.slopeBound) (hN : 0 < N) (hY : 1 ≤ Y)
    (hG : ∀ n, ‖G n‖ ≤ 1) {c' cerr C : ℝ} (hcc : cerr ≤ c') (hc1 : cerr ≤ 1) (hC : 2 ≤ C)
    (hcard : (J.card : ℝ) ≤ Y ^ (1 - c') + 1) :
    MixedCharLocalRepQ sh ε N k α Y G J (C * Y ^ (-cerr)) := by
  have hY0 : 0 < Y := by linarith
  have hGz : MixedQZeckSmooth sh.s N (fun (_ : Fin sh.ng) (_ : ℝ) => (0 : ℂ)) := fun _ =>
    ⟨fun _ => 0, fun _ => rfl, fun _ => by simp, fun x x' => by
      rw [sub_self, norm_zero]
      have : 0 ≤ N ^ mixedAstar sh.s := Real.rpow_nonneg hN.le _
      positivity, fun _ => rfl⟩
  refine mixedQ_rep_mono (mixedQ_rep_empty fr hfr hmB hsl _ hGz hY0 hG) ?_
  have hYc : ∀ x : ℝ, cerr ≤ x → Y ^ (-x) ≤ Y ^ (-cerr) := fun x hx =>
    csmp4_rpow_le_rpow_neg hY hx
  have e1 : (Y ^ (1 - c') + 1) / Y = Y ^ (-c') + 1 / Y := by
    rw [add_div, Real.rpow_sub hY0, Real.rpow_one, Real.rpow_neg hY0.le]
    field_simp
  have h1 : (J.card : ℝ) / Y ≤ (Y ^ (1 - c') + 1) / Y := div_le_div_of_nonneg_right hcard hY0.le
  have h2 : Y ^ (-c') ≤ Y ^ (-cerr) := hYc _ hcc
  have h3 : 1 / Y ≤ Y ^ (-cerr) := by
    rw [one_div, ← Real.rpow_neg_one]; exact hYc _ hc1
  have h4 : 2 * Y ^ (-cerr) ≤ C * Y ^ (-cerr) :=
    mul_le_mul_of_nonneg_right hC (by positivity)
  linarith

end GelfondSarnak.LocalLaws
