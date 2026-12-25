import GelfondSarnak.Automata.PolynomialPullbackRate
import GelfondSarnak.Automata.ResetPowerSaving

/-!
# The original base-power form of the uniform low pullback

The geometric block estimate is converted to a power of the original
modulus. Target translation is an exact bijection, so the saving and all
constants are independent of the integer shift in the polynomial value.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: b:z1-pull. The actual incomplete block count yields
a power of the original base scale, with its exact fixed prefactor. -/
theorem half_block_count_power_bound (base block length : ℕ)
    (hbase : 2 ≤ base) (hblock : 0 < block) :
    (1 / 2 : ℝ) ^ (length / block) ≤ Real.exp (1 / 2) *
      ((base : ℝ) ^ length) ^ (-(1 / (2 * (block : ℝ) * Real.log base))) := by
  have hgeometric : (1 / 2 : ℝ) ^ (length / block) ≤
      Real.exp (-(1 / 2 : ℝ) * (length / block : ℕ)) := by
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      one_sub_pow_le_exp_neg_mul (1 / 2) (by norm_num) (length / block)
  have hscale := exp_powerRadixBlockCount_le_rpow (q := base) (B := block)
    (Q := (base : ℝ) ^ length) (g := 4 / 3) (by positivity) (by norm_num)
  rw [radixBlockCount_powers hbase hblock length, Real.rpow_eq_pow] at hscale
  have hexponent : -3 * (4 / 3 : ℝ) / (8 * (block : ℝ) * Real.log base) =
      -(1 / (2 * (block : ℝ) * Real.log base)) := by ring
  have hleft : -3 * (4 / 3 : ℝ) * (length / block : ℕ) / 8 =
      -(1 / 2 : ℝ) * (length / block : ℕ) := by ring
  have hconstant : 3 * (4 / 3 : ℝ) / 8 = 1 / 2 := by norm_num
  rw [hexponent, hleft, hconstant] at hscale
  exact hgeometric.trans hscale

/-- Paper: b:z1-pull. Translation preserves the exact size of
every original target residue set; no averaging over shifts is used. -/
theorem residueTargetDensity_translate (base length : ℕ)
    (target : ZMod (base ^ length) → Prop) (shift : ZMod (base ^ length)) :
    residueTargetDensity base length (fun value => target (value + shift)) =
      residueTargetDensity base length target := by
  let equivalence : {value : ZMod (base ^ length) // target (value + shift)} ≃
      {value : ZMod (base ^ length) // target value} :=
    { toFun := fun value => ⟨value.val + shift, value.property⟩
      invFun := fun value => ⟨value.val - shift, by simpa only [sub_add_cancel] using value.property⟩
      left_inv := fun value => Subtype.ext (add_sub_cancel_right value.val shift)
      right_inv := fun value => Subtype.ext (sub_add_cancel value.val shift) }
  unfold residueTargetDensity
  rw [Nat.card_congr equivalence]

/-- Paper: b:z1-pull. A size bound on the original target set
is exactly the geometric density bound required by the proved pullback. -/
theorem residueTargetDensity_le_of_card (base length : ℕ) (hbase : 0 < base)
    (saving constant : ℝ) (target : ZMod (base ^ length) → Prop)
    (hcard : (Nat.card {value : ZMod (base ^ length) // target value} : ℝ) ≤
      constant * (base : ℝ) ^ ((1 - saving) * (length : ℝ))) :
    residueTargetDensity base length target ≤ constant * ((base : ℝ) ^ (-saving)) ^ length := by
  have hb : (0 : ℝ) < base := by exact_mod_cast hbase
  unfold residueTargetDensity
  calc
    _ ≤ (constant * (base : ℝ) ^ ((1 - saving) * (length : ℝ))) / (base : ℝ) ^ length :=
      div_le_div_of_nonneg_right hcard (pow_pos hb length).le
    _ = constant * ((base : ℝ) ^ ((1 - saving) * (length : ℝ)) / (base : ℝ) ^ length) := by ring
    _ = constant * (base : ℝ) ^ (-saving * (length : ℝ)) := by
      rw [← Real.rpow_natCast (base : ℝ) length, ← Real.rpow_sub hb]
      congr 1
      congr 1
      ring
    _ = _ := by rw [Real.rpow_mul hb.le, Real.rpow_natCast]

/-- Paper: b:z1-pull. Every geometrically small original
residue set has a polynomial pullback saving, uniform over every integer
shift. The positive saving and constants depend only on the fixed
polynomial, the base and the prescribed target exponent. -/
theorem polynomial_shifted_pullback_power (polynomial : Polynomial ℤ)
    (hdegree : 1 ≤ polynomial.natDegree) (base : ℕ) (hbase : 2 ≤ base)
    (targetSaving : ℝ) (htargetSaving : 0 < targetSaving) :
    ∃ saving constant : ℝ, ∃ cutoff : ℕ, 0 < saving ∧ 0 < constant ∧
      ∀ length : ℕ, cutoff ≤ length → ∀ targetConstant : ℝ, 0 ≤ targetConstant →
        ∀ (shift : ℤ) (target : ZMod (base ^ length) → Prop),
          (Nat.card {value : ZMod (base ^ length) // target value} : ℝ) ≤
            targetConstant * (base : ℝ) ^ ((1 - targetSaving) * (length : ℝ)) →
          polynomialPreimageDensity polynomial base length
              (fun value => target (value + (shift : ZMod (base ^ length)))) ≤
            constant * (targetConstant + 1) * ((base : ℝ) ^ length) ^ (-saving) := by
  have hb : (1 : ℝ) < base := by exact_mod_cast (show 1 < base by omega)
  have hderivative : polynomial.derivative ≠ 0 :=
    Polynomial.derivative_ne_zero.mpr (by omega)
  have hdecay0 : 0 ≤ (base : ℝ) ^ (-targetSaving) := Real.rpow_nonneg (by positivity) _
  have hdecay1 : (base : ℝ) ^ (-targetSaving) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  obtain ⟨block, cutoff, factor, hblock, hfactor, hbound⟩ :=
    polynomial_preimage_geometric_rate polynomial hderivative base hbase
      ((base : ℝ) ^ (-targetSaving)) hdecay0 hdecay1
  let saving : ℝ := 1 / (2 * (block : ℝ) * Real.log base)
  have hsaving : 0 < saving := by
    have hlog := Real.log_pos hb
    have hblockR : (0 : ℝ) < block := by exact_mod_cast hblock
    dsimp only [saving]
    positivity
  refine ⟨saving, (factor : ℝ) * Real.exp (1 / 2), cutoff, hsaving, by positivity, ?_⟩
  intro length hlength targetConstant htargetConstant shift target hcard
  have htarget := residueTargetDensity_le_of_card base length (by omega)
    targetSaving targetConstant target hcard
  have hshifted : residueTargetDensity base length
      (fun value => target (value + (shift : ZMod (base ^ length)))) ≤
        targetConstant * ((base : ℝ) ^ (-targetSaving)) ^ length := by
    rw [residueTargetDensity_translate]
    exact htarget
  have h := hbound length hlength targetConstant htargetConstant
    (fun value => target (value + (shift : ZMod (base ^ length)))) hshifted
  calc
    _ ≤ (factor : ℝ) * (targetConstant + 1) * (1 / 2 : ℝ) ^ (length / block) := h
    _ ≤ (factor : ℝ) * (targetConstant + 1) *
        (Real.exp (1 / 2) * ((base : ℝ) ^ length) ^ (-saving)) :=
      mul_le_mul_of_nonneg_left (half_block_count_power_bound base block length hbase hblock)
        (by positivity)
    _ = _ := by ring

end
end GelfondSarnak.Automata
