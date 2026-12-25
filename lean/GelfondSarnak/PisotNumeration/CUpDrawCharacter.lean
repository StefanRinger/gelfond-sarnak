import GelfondSarnak.PisotNumeration.CUpTentDraw
import GelfondSarnak.Drawing.Upper.Polynomial
import GelfondSarnak.Geometry.UpperBudgets
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The conditional draw character at a leaf of degree `s ≥ 2`

Paper: c:upper-draw-character, degree `s ≥ 2`. At leaf `e` the draw `p ∈ [B_e]` has a law
dominated by `η^{-b'}` times the linear peak (c:tent-draw). For a real polynomial `H` of degree
at most `s` with `[p^s] H = a' α_* C_g D_e^s`, `0 < |a'| ≤ Q^6`, `a' ∈ ℤ^{d_*}`, the inherited
leading condition at the leaf (c:inherited-leading with `N^{ν_e} = Q^{2F_e}`, i.e. distance at
least `Q^{-F_e}` for rows up to `Q^{F_e/(50d)}`) and Weyl differences through
`Q^{F_e/(10^4 d s)}` give `|𝔼_p e(H(p))| ≤ Q^{-20}`, uniformly in the lower coefficients of
`H` and in the linear twist absorbed by the peak.

* `cup_draw_character_of_dom`: the general Weyl transfer with explicit budgets;
* `cup_leaf_draw_character`: the paper's parameters
  `F_e = 10^{10} (d+1)^2 s^2 2^s (K'+s+5)^s (E_{e+1} + 100)`, `b' ≤ d (K'+s+5)^s`,
  `U = Y_{e+1} ≤ Q^{E_{e+1}}`, `B_e ≥ Q^{2F_e - 1}` (e.g. `B_e = ⌊Q^{2F_e}⌋`);
* `cup_inherited_leading_leaf`: the logarithmic form c:inherited-leading at `ν_e = 2 F_e log_N Q`
  implies the radix form used above.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Drawing Polynomial Filter
open scoped BigOperators

theorem cupRow_smul {n : ℕ} (k : ℤ) (a : Fin n → ℤ) (v : Fin n → ℝ) :
    cupRow (k • a) v = (k : ℝ) * cupRow a v := by
  simp only [cupRow, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem cup_smul_ne_zero {n : ℕ} {k : ℤ} (hk : k ≠ 0) {a : Fin n → ℤ} (ha : a ≠ 0) :
    k • a ≠ 0 := by
  intro h
  apply ha
  funext m
  have := congrFun h m
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  rcases this with h1 | h1
  · exact absurd h1 hk
  · simpa using h1

/-- Paper: c:upper-draw-character (degree `s ≥ 2`), the Weyl transfer with explicit budgets:
an inherited leading condition on all rows `|a| ≤ Mrow` gives the bound for every polynomial
whose leading coefficient is `a' α_* C_g D^s` with `|a'| ≤ A6`. -/
theorem cup_draw_character_of_dom {s B Hs dstar : ℕ} (hs : 2 ≤ s) (hB : 0 < B) (hHs : 0 < Hs)
    (law : FiniteLaw (Fin B)) {loss : ℝ} (hloss : 0 ≤ loss)
    (hdom : ∀ f : Fin B → ℂ, ‖law.complex f‖ ≤ loss * linearPeak f)
    (αC : Fin dstar → ℝ) (D : ℤ) {gap Mrow A6 E : ℝ} (hgap : 0 < gap) (hE : 0 ≤ E)
    (hinherit : ∀ a : Fin dstar → ℤ, a ≠ 0 → (∀ m, |(a m : ℝ)| ≤ Mrow) →
      gap ≤ circleNorm (cupRow a αC * (D : ℝ) ^ s))
    (a' : Fin dstar → ℤ) (ha' : a' ≠ 0) (ha'b : ∀ m, |(a' m : ℝ)| ≤ A6)
    (hbudget : (s.factorial : ℝ) * A6 * (Hs : ℝ) ^ (s - 1) ≤ Mrow)
    (herror : (s - 1 : ℕ) / (Hs : ℝ) + vdError (s - 1) Hs B + 1 / (2 * B * gap) ≤
      E ^ (2 ^ (s - 1)))
    (H : ℝ[X]) (hH : H.natDegree ≤ s) (hlead : H.coeff s = cupRow a' αC * (D : ℝ) ^ s) :
    ‖law.complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤ loss * E := by
  have hsep : ∀ k : ℤ, 1 ≤ |(k : ℝ)| →
      |(k : ℝ)| ≤ (s.factorial : ℝ) * 1 * (Hs : ℝ) ^ (s - 1) →
      gap ≤ circleNorm ((k : ℝ) * H.coeff s) := by
    intro k hk hkb
    have hk0 : k ≠ 0 := by
      rintro rfl; norm_num at hk
    rw [hlead, ← mul_assoc, ← cupRow_smul]
    apply hinherit _ (cup_smul_ne_zero hk0 ha')
    intro m
    have hA6 : 0 ≤ A6 := (abs_nonneg _).trans (ha'b m)
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
    calc |(k : ℝ)| * |(a' m : ℝ)| ≤ ((s.factorial : ℝ) * 1 * (Hs : ℝ) ^ (s - 1)) * A6 :=
          mul_le_mul hkb (ha'b m) (abs_nonneg _) (by positivity)
      _ = (s.factorial : ℝ) * A6 * (Hs : ℝ) ^ (s - 1) := by ring
      _ ≤ Mrow := hbudget
  have h := upper_law_polynomial_mode hs hB hHs law hloss hdom H hH (frequency := 1)
    one_ne_zero hgap hE (cutoff := 1) (by simp) le_rfl hsep herror
  simpa only [Int.cast_one, one_mul] using h

/-- The leaf exponent `F_e` of the paper, as a function of `E_{e+1}`. -/
def cupLeafF (d s K' E' : ℕ) : ℕ :=
  10 ^ 10 * (d + 1) ^ 2 * s ^ 2 * 2 ^ s * (K' + s + 5) ^ s * (E' + 100)

/-- The exponent of the normalization loss `η^{-b'} ≤ Q^{cupLeafLoss}`. -/
def cupLeafLoss (d s K' E' : ℕ) : ℕ := d * (K' + s + 5) ^ s * (24 + E' * (s - 1))

theorem cupLeaf_loss_margin {d s K' E' : ℕ} (hs : 2 ≤ s) (hd : 1 ≤ d) :
    (cupLeafLoss d s K' E' + 20) * 2 ^ (s - 1) * (10 ^ 4 * d * s) < cupLeafF d s K' E' := by
  set M := (K' + s + 5) ^ s with hM
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have h1 : cupLeafLoss d s K' E' + 20 ≤ d * M * s * (E' + 100) := by
    unfold cupLeafLoss
    rw [← hM]
    have hdM : 1 ≤ d * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hE : E' * (s - 1) ≤ E' * s := Nat.mul_le_mul_left _ (by omega)
    calc d * M * (24 + E' * (s - 1)) + 20 ≤ d * M * (24 + E' * s) + 20 * (d * M) := by
          gcongr; omega
      _ = d * M * (E' * s + 44) := by ring
      _ ≤ d * M * (E' * s + 100 * s) := by gcongr; omega
      _ = d * M * s * (E' + 100) := by ring
  have h2 : 2 ^ (s - 1) * 2 = 2 ^ s := by
    rw [← pow_succ]; congr 1; omega
  calc (cupLeafLoss d s K' E' + 20) * 2 ^ (s - 1) * (10 ^ 4 * d * s)
      ≤ d * M * s * (E' + 100) * 2 ^ (s - 1) * (10 ^ 4 * d * s) := by gcongr
    _ = 10 ^ 4 * (d * d) * s ^ 2 * 2 ^ (s - 1) * M * (E' + 100) := by ring
    _ < 10 ^ 10 * (d + 1) ^ 2 * s ^ 2 * (2 ^ (s - 1) * 2) * M * (E' + 100) := by
        have hpos : 0 < s ^ 2 * 2 ^ (s - 1) * M * (E' + 100) := by positivity
        have hdd : d * d ≤ (d + 1) ^ 2 := by nlinarith
        have : 10 ^ 4 * (d * d) < 10 ^ 10 * (d + 1) ^ 2 * 2 := by
          have : 1 ≤ d * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
          nlinarith
        calc 10 ^ 4 * (d * d) * s ^ 2 * 2 ^ (s - 1) * M * (E' + 100)
            = (10 ^ 4 * (d * d)) * (s ^ 2 * 2 ^ (s - 1) * M * (E' + 100)) := by ring
          _ < (10 ^ 10 * (d + 1) ^ 2 * 2) * (s ^ 2 * 2 ^ (s - 1) * M * (E' + 100)) :=
            Nat.mul_lt_mul_of_pos_right this hpos
          _ = _ := by ring
    _ = cupLeafF d s K' E' := by rw [h2]; unfold cupLeafF; rw [← hM]

theorem cupLeafF_ge (d s K' E' : ℕ) (hs : 2 ≤ s) : 10 ^ 10 * (d + 1) ≤ cupLeafF d s K' E' := by
  unfold cupLeafF
  have : 1 ≤ s ^ 2 * 2 ^ s * (K' + s + 5) ^ s * (E' + 100) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hd : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
  calc 10 ^ 10 * (d + 1) ≤ 10 ^ 10 * (d + 1) ^ 2 * 1 := by rw [mul_one]; gcongr
    _ ≤ 10 ^ 10 * (d + 1) ^ 2 * (s ^ 2 * 2 ^ s * (K' + s + 5) ^ s * (E' + 100)) := by gcongr
    _ = _ := by ring

/-- Paper: c:upper-draw-character at a leaf of degree `s ≥ 2`, with the paper's leaf
parameters. Uniform in the leaf law (any law dominated as in c:tent-draw), the data `α_* C_g`,
the step `D_e`, the row `a'` and all lower coefficients of `H`. -/
theorem cup_leaf_draw_character {d s K' E' : ℕ} (hs : 2 ≤ s) (hd : 1 ≤ d) :
    ∀ᶠ Q : ℝ in atTop, ∀ (b' B dstar : ℕ), b' ≤ d * (K' + s + 5) ^ s →
      Q ^ (2 * (cupLeafF d s K' E' : ℝ) - 1) ≤ B →
      ∀ U : ℝ, 1 ≤ U → U ≤ Q ^ E' →
      ∀ law : FiniteLaw (Fin B),
        (∀ f : Fin B → ℂ, ‖law.complex f‖ ≤ (cupLeafRadius Q U s ^ b')⁻¹ * linearPeak f) →
      ∀ (αC : Fin dstar → ℝ) (D : ℤ),
        (∀ a : Fin dstar → ℤ, a ≠ 0 →
          (∀ m, |(a m : ℝ)| ≤ Q ^ ((cupLeafF d s K' E' : ℝ) / (50 * d))) →
          Q ^ (-(cupLeafF d s K' E' : ℝ)) ≤ circleNorm (cupRow a αC * (D : ℝ) ^ s)) →
      ∀ a' : Fin dstar → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ Q ^ 6) →
      ∀ H : ℝ[X], H.natDegree ≤ s → H.coeff s = cupRow a' αC * (D : ℝ) ^ s →
        ‖law.complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤ Q ^ (-(20 : ℝ)) := by
  set F : ℝ := (cupLeafF d s K' E' : ℝ) with hF
  set L : ℝ := (cupLeafLoss d s K' E' : ℝ) with hL
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hF10d : (10 : ℝ) ^ 10 * (d + 1) ≤ F := by rw [hF]; exact_mod_cast cupLeafF_ge d s K' E' hs
  have hF10 : (10 : ℝ) ^ 10 ≤ F := by nlinarith
  have hmarginN := cupLeaf_loss_margin (K' := K') (E' := E') hs hd
  have hmargin : (L + 20) * ((2 ^ (s - 1) : ℕ) : ℝ) < F / (10 ^ 4 * d * s) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [hL, hF]
    exact_mod_cast hmarginN
  have hsmallF : F / (10 ^ 4 * d * s) ≤ F / 20000 := by
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    nlinarith
  set ρ : ℝ := F / (1000 * d * s) with hρ
  have hρ10 : ρ / 10 = F / (10 ^ 4 * d * s) := by rw [hρ]; field_simp; ring
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  have h20 : 20 * ((L + 20) / 20) = L + 20 := by ring
  have hweyl := TestGeometry.eventual_upper_weyl_error (rho := ρ) (nu := (L + 20) / 20)
    (C := F / 2) (K := 2 * F - 1) s hρpos
    (by rw [h20, hρ10]; exact hmargin)
    (by rw [h20, hρ10]; linarith)
    (by rw [h20]; linarith)
  have hmult : 6 + ((s - 1 : ℕ) : ℝ) * (ρ / 10) < F / (50 * d) := by
    rw [hρ10]
    have hs1 : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
    have h1 : ((s - 1 : ℕ) : ℝ) * (F / (10 ^ 4 * d * s)) ≤ F / (10 ^ 4 * d) := by
      rw [show F / (10 ^ 4 * d * s) = F / (10 ^ 4 * d) / s by field_simp]
      rw [mul_div_assoc']
      apply div_le_of_le_mul₀ (by positivity) (by positivity)
      nlinarith [show 0 ≤ F / (10 ^ 4 * d) by positivity]
    have h2 : F / (10 ^ 4 * d) + 6 < F / (50 * d) := by
      rw [div_add' _ _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ), hweyl,
    Parameters.eventually_const_mul_rpow_le (s.factorial : ℝ) hmult,
    Parameters.eventually_constant_le_rpow (show 0 < ρ / 10 by positivity) 1]
    with Q hQ2 hW hbud hstep
  intro b' B dstar hb' hB U hU1 hUQ law hdom αC D hinh a' ha' ha'b H hH hlead
  have hQpos : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hBpos : 0 < B := by
    have : (1 : ℝ) ≤ Q ^ (2 * F - 1) := Real.one_le_rpow hQ1 (by linarith)
    exact_mod_cast (show (0 : ℝ) < B by linarith)
  set Hs : ℕ := ⌊Q ^ (ρ / 10)⌋₊ with hHs
  have hHspos : 0 < Hs := Nat.floor_pos.mpr hstep
  have hHsle : (Hs : ℝ) ≤ Q ^ (ρ / 10) := Nat.floor_le (by positivity)
  -- the normalization loss
  have hloss : (cupLeafRadius Q U s ^ b')⁻¹ ≤ Q ^ L := by
    have hU0 : 0 < U := by linarith
    have heq : (cupLeafRadius Q U s ^ b')⁻¹ = (Q ^ 24 * U ^ (s - 1)) ^ b' := by
      unfold cupLeafRadius
      rw [← mul_inv, inv_pow, inv_inv]
    rw [heq]
    have hbase : Q ^ 24 * U ^ (s - 1) ≤ Q ^ (24 + E' * (s - 1)) := by
      rw [pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hUQ _) (by positivity)
    calc (Q ^ 24 * U ^ (s - 1)) ^ b' ≤ (Q ^ (24 + E' * (s - 1))) ^ b' :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = Q ^ ((24 + E' * (s - 1)) * b') := by rw [← pow_mul]
      _ ≤ Q ^ cupLeafLoss d s K' E' := by
          apply pow_le_pow_right₀ hQ1
          unfold cupLeafLoss
          calc (24 + E' * (s - 1)) * b' ≤ (24 + E' * (s - 1)) * (d * (K' + s + 5) ^ s) :=
                Nat.mul_le_mul_left _ hb'
            _ = _ := by ring
      _ = Q ^ L := by rw [hL, Real.rpow_natCast]
  have hgap : 0 < Q ^ (-F) := Real.rpow_pos_of_pos hQpos _
  have herror := hW B hB
  have hC2 : -2 * (F / 2) = -F := by ring
  have h20' : -20 * ((L + 20) / 20) = -(L + 20) := by ring
  rw [hC2, h20'] at herror
  have hmain := cup_draw_character_of_dom hs hBpos hHspos law (inv_nonneg.mpr (pow_nonneg (cupLeafRadius_pos hQpos hU1 s).le _)) hdom αC D hgap
    (Real.rpow_nonneg hQpos.le (-(L + 20))) hinh a' ha' ha'b (A6 := Q ^ 6)
    (by
      calc (s.factorial : ℝ) * Q ^ 6 * (Hs : ℝ) ^ (s - 1)
          ≤ (s.factorial : ℝ) * Q ^ 6 * (Q ^ (ρ / 10)) ^ (s - 1) := by
            gcongr
        _ = (s.factorial : ℝ) * Q ^ (6 + ((s - 1 : ℕ) : ℝ) * (ρ / 10)) := by
            rw [Parameters.rpow_nat_power hQpos.le, Real.rpow_add hQpos,
              ← Real.rpow_natCast Q 6]
            push_cast; ring_nf
        _ ≤ Q ^ (F / (50 * d)) := hbud)
    (by simpa only [neg_mul, neg_div, mul_comm] using herror) H hH hlead
  calc ‖law.complex (fun p => e (H.eval (p.val : ℝ)))‖
      ≤ (cupLeafRadius Q U s ^ b')⁻¹ * Q ^ (-(L + 20)) := hmain
    _ ≤ Q ^ L * Q ^ (-(L + 20)) :=
        mul_le_mul_of_nonneg_right hloss (Real.rpow_nonneg hQpos.le _)
    _ = Q ^ (-(20 : ℝ)) := by rw [← Real.rpow_add hQpos]; ring_nf

/-- A logarithmic exponent converts exactly into a power of the radix. -/
theorem cup_rpow_logb_power {N Q : ℝ} (hN : 1 < N) (hQ : 0 < Q) (F : ℕ) (c : ℝ) :
    N ^ (Real.logb N (Q ^ F) * c) = Q ^ ((F : ℝ) * c) := by
  rw [Real.rpow_mul (by linarith : 0 ≤ N),
    Real.rpow_logb (by linarith) (ne_of_gt hN) (pow_pos hQ F),
    ← Real.rpow_natCast Q F, ← Real.rpow_mul hQ.le]

/-- Paper: c:inherited-leading at a leaf. With `ν_e = 2 F_e log_N Q` the logarithmic form
`CUpInheritedLeading` is exactly the radix form used in `cup_leaf_draw_character`. -/
theorem cup_inherited_leading_leaf {dstar d s F : ℕ} {N Q : ℝ} (hN : 1 < N) (hQ : 0 < Q)
    (αC : Fin dstar → ℝ) (D : ℤ)
    (h : CUpInheritedLeading d s N (Real.logb N (Q ^ (2 * F))) αC D) :
    ∀ a : Fin dstar → ℤ, a ≠ 0 → (∀ m, |(a m : ℝ)| ≤ Q ^ ((F : ℝ) / (50 * d))) →
      Q ^ (-(F : ℝ)) ≤ circleNorm (cupRow a αC * (D : ℝ) ^ s) := by
  have hrange : N ^ (Real.logb N (Q ^ (2 * F)) / (100 * d)) = Q ^ ((F : ℝ) / (50 * d)) := by
    rw [div_eq_mul_one_div, cup_rpow_logb_power hN hQ]
    congr 1; push_cast; ring
  have hgap : N ^ (-(Real.logb N (Q ^ (2 * F)) / 2)) = Q ^ (-(F : ℝ)) := by
    rw [show -(Real.logb N (Q ^ (2 * F)) / 2) = Real.logb N (Q ^ (2 * F)) * (-(1 / 2)) by ring,
      cup_rpow_logb_power hN hQ]
    congr 1; push_cast; ring
  intro a ha hab
  rw [← hgap]
  exact h a ha (fun m => (hab m).trans hrange.ge)

end GelfondSarnak.PisotNumeration
