import GelfondSarnak.LocalLaws.MixedLargeSIILong

/-!
# Case Z, Type II: the parameters and the scales

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Z, Type II
(`M, Y > X^b/2`, `X/4 < MY < 2X`, `N = Y^{ζ_2}`, `ζ_2 = b ζ_1`, `b = mixedsBexp`):

* `mixedsII_param_facts`: the inequalities between `b`, `ζ_2`, `ζ_1`, `τ`, `K = mixedK r s`
  and `L_*` used in the assembly;
* `mixedsII_readout`: `C_R (9 MY)^s < Y^{ζ_2 L_*} ≤ N^{L_*}` (all ordinary readings are exact);
* `mixedsII_ev`: the eventual scale conditions in `Y`.

Modelled on `PisotNumeration.COst.costs_typeII_ev` and `PisotNumeration.COst.costs_XL_bound` (file
`PisotNumeration/COstSTypeIIv.lean`), with the inner range `Y^{2τ + 2ζ + 2rζ}` of the step `B_p D_0 u`,
the readout bound and `Σ_a q_a ≤ N^{ε/2}` added.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Filter

/-- The parameter inequalities of Type II: `b = mixedsBexp`, `ζ = ζ_2 = b ζ_1`. -/
theorem mixedsII_param_facts (r : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    0 < mixedsBexp r s ∧ mixedsBexp r s ≤ 1 / 8 ∧ 0 < mixedsZeta2 r s ∧
    mixedsZeta2 r s ≤ mixedsZeta1 r s ∧
    mixedsZeta2 r s * ((mixedK r s : ℝ) + 2 * r + 3) ≤ csmp3Tau s ∧
    mixedsZeta2 r s ≤ 1 / 200 ∧
    mixedsZeta2 r s * (mixedK r s : ℝ) ^ 11 ≤ mixedsBexp r s / 200 ∧
    ((s : ℝ) + 1) / mixedsBexp r s ≤ mixedsZeta2 r s * mixedsLstar r s := by
  have hb0 := mixedsBexp_pos r hs
  have hb8 : mixedsBexp r s ≤ 1 / 8 := min_le_left _ _
  have hζ₁0 := mixedsZeta1_pos r s
  have hζ0 := mixedsZeta2_pos r hs
  have hζζ₁ : mixedsZeta2 r s ≤ mixedsZeta1 r s := by
    unfold mixedsZeta2; nlinarith
  have hτ1 := csmp3Tau_le hs
  have hτ0 := csmp3Tau_pos s
  have hK1 : (1 : ℝ) ≤ mixedK r s := by exact_mod_cast (mixeds_K_facts r s).2.1
  have hKr := mixedsII_zetaK hζ0 hζζ₁
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set x : ℝ := ((mixedK r s + 2 * r : ℕ) : ℝ) with hx
  have hxe : x = (mixedK r s : ℝ) + 2 * r := by rw [hx]; push_cast; ring
  have hx1 : 1 ≤ x := by rw [hxe]; linarith
  have hx11 : x + 3 ≤ x ^ 11 := by
    have h2 : (2 : ℝ) ≤ (mixedK r s : ℝ) := mixedsII_two_le_K r s
    have hx2 : 2 ≤ x := by rw [hxe]; linarith
    have h3 : x ^ 3 ≤ x ^ 11 := pow_le_pow_right₀ hx1 (by norm_num)
    have h4 : (4 : ℝ) ≤ x ^ 2 := by nlinarith
    have h5 : x * 4 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h6 : x ^ 3 = x * x ^ 2 := by ring
    linarith
  have hζKw : mixedsZeta2 r s * ((mixedK r s : ℝ) + 2 * r + 3) ≤ csmp3Tau s := by
    rw [← hxe]
    calc mixedsZeta2 r s * (x + 3) ≤ mixedsZeta2 r s * x ^ 11 :=
          mul_le_mul_of_nonneg_left hx11 hζ0.le
      _ ≤ csmp3Tau s := hKr
  have hζ1 : mixedsZeta2 r s ≤ 1 / 200 := by
    have : mixedsZeta2 r s ≤ mixedsZeta2 r s * ((mixedK r s : ℝ) + 2 * r + 3) := by
      have : (1 : ℝ) ≤ (mixedK r s : ℝ) + 2 * r + 3 := by linarith
      nlinarith
    linarith
  have hζ₁K : mixedsZeta1 r s * (mixedK r s : ℝ) ^ 11 ≤ csmp3Tau s := by
    have e : mixedsZeta1 r s * (mixedK r s : ℝ) ^ 12 = csmp3Tau s := by
      unfold mixedsZeta1
      have : (mixedK r s : ℝ) ^ 12 ≠ 0 := by positivity
      field_simp
    have h12 : (mixedK r s : ℝ) ^ 11 ≤ (mixedK r s : ℝ) ^ 12 :=
      pow_le_pow_right₀ hK1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h12 hζ₁0.le
    linarith
  have hζK : mixedsZeta2 r s * (mixedK r s : ℝ) ^ 11 ≤ mixedsBexp r s / 200 := by
    calc mixedsZeta2 r s * (mixedK r s : ℝ) ^ 11 =
          mixedsBexp r s * (mixedsZeta1 r s * (mixedK r s : ℝ) ^ 11) := by
          unfold mixedsZeta2; ring
      _ ≤ mixedsBexp r s * csmp3Tau s := mul_le_mul_of_nonneg_left hζ₁K hb0.le
      _ ≤ mixedsBexp r s / 200 := by nlinarith
  have hLs : ((s : ℝ) + 1) / mixedsBexp r s ≤ mixedsZeta2 r s * mixedsLstar r s := by
    have h1 : ((s : ℝ) + 3) / (mixedsBexp r s * mixedsZeta2 r s) ≤ mixedsLstar r s := by
      unfold mixedsLstar
      have := le_max_right (2 * ((s : ℝ) + 2) / mixedsZeta1 r s)
        (((s : ℝ) + 3) / (mixedsBexp r s * mixedsZeta2 r s))
      linarith
    rw [div_le_iff₀ (mul_pos hb0 hζ0)] at h1
    rw [div_le_iff₀ hb0]
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  exact ⟨hb0, hb8, hζ0, hζζ₁, hζKw, hζ1, hζK, hLs⟩

/-- The readout bound: `C_R (9Λ)^s < Y^{ζ L_*}` from `Λ ≤ 2 (2Y)^{1/b}` (adapted from
`PisotNumeration.COst.costs_XL_bound`). -/
theorem mixedsII_readout {Λ Y b ζ Lstar CR : ℝ} {s : ℕ} (hY1 : 1 ≤ Y)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 2 * (2 * Y) ^ (1 / b)) (hCR0 : 0 ≤ CR)
    (e : (CR * 9 ^ s + 1) * ((2 : ℝ) ^ s * 2 ^ ((s : ℝ) / b)) * Y ^ ((s : ℝ) / b) ≤
      Y ^ (((s : ℝ) + 1) / b))
    (hLs : ((s : ℝ) + 1) / b ≤ ζ * Lstar) : CR * (9 * Λ) ^ s < Y ^ (ζ * Lstar) := by
  have hY0 : 0 < Y := by linarith
  have h1 : Λ ^ s ≤ (2 * (2 * Y) ^ (1 / b)) ^ s := pow_le_pow_left₀ hΛ0 hΛ s
  have h2 : (2 * (2 * Y) ^ (1 / b)) ^ s =
      (2 : ℝ) ^ s * 2 ^ ((s : ℝ) / b) * Y ^ ((s : ℝ) / b) := by
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), Real.mul_rpow (by norm_num) hY0.le]
    have : 1 / b * (s : ℝ) = (s : ℝ) / b := by ring
    rw [this]; ring
  rw [h2] at h1
  set X : ℝ := (2 : ℝ) ^ s * 2 ^ ((s : ℝ) / b) * Y ^ ((s : ℝ) / b) with hX
  have hX0 : 0 < X := by positivity
  have h9 : (0 : ℝ) ≤ 9 ^ s := by positivity
  calc CR * (9 * Λ) ^ s = CR * 9 ^ s * Λ ^ s := by rw [mul_pow]; ring
    _ ≤ CR * 9 ^ s * X := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ < (CR * 9 ^ s + 1) * X := by nlinarith
    _ = (CR * 9 ^ s + 1) * ((2 : ℝ) ^ s * 2 ^ ((s : ℝ) / b)) * Y ^ ((s : ℝ) / b) := by
        rw [hX]; ring
    _ ≤ Y ^ (((s : ℝ) + 1) / b) := e
    _ ≤ Y ^ (ζ * Lstar) := costs_rpow_le hY1 hLs

/-- The eventual scale conditions of Type II in case Z (adapted from
`PisotNumeration.COst.costs_typeII_ev`). -/
theorem mixedsII_ev {s : ℕ} (A Bp : ℕ) (L₀ x₀ JS Ca CR Sq : ℝ) {ε ζ b ρ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100000) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1 / 200)
    (hζτ : 2 * csmp3Tau s + 2 * ζ + ρ * ζ < 1) (hb0 : 0 < b) :
    ∃ Y₁ : ℝ, 1 ≤ Y₁ ∧ ∀ Y : ℝ, Y₁ ≤ Y →
      ((A : ℝ) + 2) * Y ^ (0 : ℝ) ≤ Y ^ (ζ * ε) ∧
      2 * (x₀ + JS + 2) * Y ^ (0 : ℝ) ≤ Y ^ (1 : ℝ) ∧
      (1 + (Bp : ℝ)) * Y ^ (2 * csmp3Tau s + 2 * ζ + ρ * ζ) ≤ Y ^ (1 : ℝ) ∧
      2 * Y ^ (ζ / 10) ≤ Y ^ ζ ∧
      L₀ * Y ^ (0 : ℝ) ≤ Y ^ (1 : ℝ) ∧
      6 * Ca * Y ^ (ζ * ε * 5) ≤ Y ^ (3 * ζ / 4) ∧
      8 * ((A : ℝ) + 1) ^ 2 * Bp * Y ^ (ζ * ε * 5 + ζ / 4) ≤ Y ^ (1 / 100 : ℝ) ∧
      4 * Y ^ (b / 200) ≤ Y ^ b ∧
      (CR * 9 ^ s + 1) * ((2 : ℝ) ^ s * 2 ^ ((s : ℝ) / b)) * Y ^ ((s : ℝ) / b) ≤
        Y ^ (((s : ℝ) + 1) / b) ∧
      Sq * Y ^ (0 : ℝ) ≤ Y ^ (ζ * ε / 2) := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have e1 := csamp_ev_mul_le ((A : ℝ) + 2) (show (0 : ℝ) < ζ * ε by positivity)
  have e2 := csamp_ev_mul_le (2 * (x₀ + JS + 2)) (show (0 : ℝ) < 1 by norm_num)
  have e3 := csamp_ev_mul_le (1 + (Bp : ℝ)) hζτ
  have e4 := csamp_ev_mul_le 2 (show ζ / 10 < ζ by linarith)
  have e5 := csamp_ev_mul_le L₀ (show (0 : ℝ) < 1 by norm_num)
  have e6 := csamp_ev_mul_le (6 * Ca) (show ζ * ε * 5 < 3 * ζ / 4 by nlinarith)
  have e7 := csamp_ev_mul_le (8 * ((A : ℝ) + 1) ^ 2 * Bp)
    (show ζ * ε * 5 + ζ / 4 < 1 / 100 by nlinarith)
  have e8 := csamp_ev_mul_le 4 (show b / 200 < b by linarith)
  have e9 := csamp_ev_mul_le ((CR * 9 ^ s + 1) * ((2 : ℝ) ^ s * 2 ^ ((s : ℝ) / b)))
    (show (s : ℝ) / b < ((s : ℝ) + 1) / b from div_lt_div_of_pos_right (by linarith) hb0)
  have e10 := csamp_ev_mul_le Sq (show (0 : ℝ) < ζ * ε / 2 by positivity)
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and (e9.and e10)))))))))
  exact ⟨max Y₁ 1, le_max_right _ _, fun Y hY => hY₁ Y (le_trans (le_max_left _ _) hY)⟩

end GelfondSarnak.LocalLaws
