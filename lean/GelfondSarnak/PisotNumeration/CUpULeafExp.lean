import GelfondSarnak.PisotNumeration.CUpDrawCharacter

/-!
# The leaf exponents and the leaf draw character with a fixed leaf scale

Paper: c:upper-tree, "Number its leaves ... choose backwards `E_{K'+1} = F_0 + 1`,
`F_e = 10^{10}(d+1)^2 s^2 2^s (K'+s+5)^s (E_{e+1}+100)`, `E_e = 10 F_e`", and
c:upper-draw-character at a leaf. The paper's leaf scale `ν_e = 2 F_e log_N Q` depends on `Q`;
here the scale of the leaf is the fixed `2 F_e ε` (with `N^ε ≍ Q`), which gives the radix
form of c:inherited-leading with rows `|a| ≤ Q^{F/(100 d)}` and distance `Q^{-3F/2}`;
`cupU_leaf_draw_character` is `cup_leaf_draw_character` with these budgets.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Drawing Polynomial Filter
open scoped BigOperators

/-- Paper: c:upper-draw-character at a leaf of degree `s ≥ 2`, with the inherited condition
on rows `|a| ≤ Q^{F_e/(100 d)}` and distance `Q^{-3 F_e/2}`. -/
theorem cupU_leaf_draw_character {d s K' E' : ℕ} (hs : 2 ≤ s) (hd : 1 ≤ d) :
    ∀ᶠ Q : ℝ in atTop, ∀ (b' B dstar : ℕ), b' ≤ d * (K' + s + 5) ^ s →
      Q ^ (2 * (cupLeafF d s K' E' : ℝ) - 1) ≤ B →
      ∀ U : ℝ, 1 ≤ U → U ≤ Q ^ E' →
      ∀ law : FiniteLaw (Fin B),
        (∀ f : Fin B → ℂ, ‖law.complex f‖ ≤ (cupLeafRadius Q U s ^ b')⁻¹ * linearPeak f) →
      ∀ (αC : Fin dstar → ℝ) (D : ℤ),
        (∀ a : Fin dstar → ℤ, a ≠ 0 →
          (∀ m, |(a m : ℝ)| ≤ Q ^ ((cupLeafF d s K' E' : ℝ) / (100 * d))) →
          Q ^ (-(3 * (cupLeafF d s K' E' : ℝ) / 2)) ≤ circleNorm (cupRow a αC * (D : ℝ) ^ s)) →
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
    (C := 3 * F / 4) (K := 2 * F - 1) s hρpos
    (by rw [h20, hρ10]; exact hmargin)
    (by rw [h20, hρ10]; linarith)
    (by rw [h20]; linarith)
  have hmult : 6 + ((s - 1 : ℕ) : ℝ) * (ρ / 10) < F / (100 * d) := by
    rw [hρ10]
    have hs1 : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
    have h1 : ((s - 1 : ℕ) : ℝ) * (F / (10 ^ 4 * d * s)) ≤ F / (10 ^ 4 * d) := by
      rw [show F / (10 ^ 4 * d * s) = F / (10 ^ 4 * d) / s by field_simp]
      rw [mul_div_assoc']
      apply div_le_of_le_mul₀ (by positivity) (by positivity)
      nlinarith [show 0 ≤ F / (10 ^ 4 * d) by positivity]
    have h2 : F / (10 ^ 4 * d) + 6 < F / (100 * d) := by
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
  have hgap : 0 < Q ^ (-(3 * F / 2)) := Real.rpow_pos_of_pos hQpos _
  have herror := hW B hB
  have hC2 : -2 * (3 * F / 4) = -(3 * F / 2) := by ring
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
        _ ≤ Q ^ (F / (100 * d)) := hbud)
    (by simpa only [neg_mul, neg_div, mul_comm] using herror) H hH hlead
  calc ‖law.complex (fun p => e (H.eval (p.val : ℝ)))‖
      ≤ (cupLeafRadius Q U s ^ b')⁻¹ * Q ^ (-(L + 20)) := hmain
    _ ≤ Q ^ L * Q ^ (-(L + 20)) :=
        mul_le_mul_of_nonneg_right hloss (Real.rpow_nonneg hQpos.le _)
    _ = Q ^ (-(20 : ℝ)) := by rw [← Real.rpow_add hQpos]; ring_nf


/-- The leaf exponents in reverse creation order: `rev 0 = E_top`, `rev (j+1) = 10 F(rev j)`. -/
def cupURev (d s K Etop : ℕ) : ℕ → ℕ
  | 0 => Etop
  | j + 1 => 10 * cupLeafF d s K (cupURev d s K Etop j)

theorem cupURev_succ_ge (d s K Etop j : ℕ) (hs : 2 ≤ s) :
    cupURev d s K Etop j + 100 ≤ cupURev d s K Etop (j + 1) := by
  show _ ≤ 10 * cupLeafF d s K (cupURev d s K Etop j)
  unfold cupLeafF
  have : 1 ≤ 10 ^ 10 * (d + 1) ^ 2 * s ^ 2 * 2 ^ s * (K + s + 5) ^ s :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

theorem cupURev_mono (d s K Etop : ℕ) (hs : 2 ≤ s) {j j' : ℕ} (h : j ≤ j') :
    cupURev d s K Etop j ≤ cupURev d s K Etop j' := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact ih.trans (le_trans (Nat.le_add_right _ 100) (cupURev_succ_ge d s K Etop m hs))

end GelfondSarnak.PisotNumeration
