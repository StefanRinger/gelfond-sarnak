import GelfondSarnak.Baker.Plan

/-!
# Parameter arithmetic for three logarithms

Paper: `cllt:sparse`, eq. `cllt:jointbaker`. Cijsouw–Waldschmidt, Compositio Math. 34 (1977),
§4, parameter choice p. 184, adapted to `tripleParameters`. Proves the statement
`tripleParameterArithmetic` of `GelfondSarnak/Baker/Plan.lean` with
`ν = N₀ + 48 d + ⌈1000 g⌉ + 4`.

The two balances:
* terminal stage: `R M = 12 d ν⁸ H W < 2^last S / 2`, since `2 · 2^last ≥ T = ν⁸ H ℓ` and
  `ν² ℓ ≥ ν ≥ 48 d + 4`;
* gap versus analytic bound: `g ν⁹ H ℓ W < ν¹⁰ H ℓ W / 1000`, since `1000 g < ν`.
Structure follows `LambertDigits/Transcendence/LinearForms/Parameter.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Baker

/-- `2^last ≤ T - 1` and `T ≤ 2 · 2^last` for `last = log₂ (T - 1)`, `T ≥ 2`. -/
theorem pow_natLog_pred_bounds (T : ℕ) (hT : 2 ≤ T) :
    2 ^ Nat.log 2 (T - 1) < T ∧ T ≤ 2 * 2 ^ Nat.log 2 (T - 1) := by
  have h1 : 2 ^ Nat.log 2 (T - 1) ≤ T - 1 := Nat.pow_log_le_self 2 (by omega)
  have h2 : T - 1 < 2 ^ (Nat.log 2 (T - 1)).succ := Nat.lt_pow_succ_log_self (by norm_num) _
  rw [Nat.pow_succ] at h2
  constructor <;> omega

/-- `TripleParameterFacts` for `ν ≥ 48 d + 4`. -/
theorem tripleParameterFacts_of_large (d ν H ℓ W : ℕ) (hν : 48 * d + 4 ≤ ν) (hd : 1 ≤ d)
    (hH : 2 ≤ H) (hℓ : 1 ≤ ℓ) (hW : 1 ≤ W) :
    TripleParameterFacts (tripleParameters d ν H ℓ W) := by
  have hν2 : 2 ≤ ν := by omega
  have hνpos : 0 < ν := by omega
  have hHpos : 0 < H := by omega
  have hν6 : 0 < ν ^ 6 := pow_pos hνpos 6
  have hν7 : 0 < ν ^ 7 := pow_pos hνpos 7
  have hν8 : 0 < ν ^ 8 := pow_pos hνpos 8
  have hνsq : 4 ≤ ν ^ 2 := by nlinarith
  have hT2 : 2 ≤ ν ^ 8 * H * ℓ := by
    have h1 : 1 ≤ ν ^ 8 := hν8
    have : 1 * 2 * 1 ≤ ν ^ 8 * H * ℓ := Nat.mul_le_mul (Nat.mul_le_mul h1 hH) hℓ
    omega
  obtain ⟨hlast, hTle⟩ := pow_natLog_pred_bounds _ hT2
  set p := 2 ^ Nat.log 2 (ν ^ 8 * H * ℓ - 1) with hp
  -- `L₁ = ν⁶ H ℓ < p`
  have hT8 : ν ^ 8 * H * ℓ = ν ^ 2 * (ν ^ 6 * H * ℓ) := by ring
  have hL1pos : 0 < ν ^ 6 * H * ℓ := Nat.mul_pos (Nat.mul_pos hν6 hHpos) (by omega)
  have hL1 : ν ^ 6 * H * ℓ < p := by
    have : 4 * (ν ^ 6 * H * ℓ) ≤ ν ^ 2 * (ν ^ 6 * H * ℓ) := Nat.mul_le_mul_right _ hνsq
    omega
  have hL3 : ν ^ 6 * ℓ ≤ ν ^ 6 * H * ℓ := by
    have : ν ^ 6 * 1 * ℓ ≤ ν ^ 6 * H * ℓ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    simpa using this
  -- terminal balance
  set a := ν ^ 8 * H * W with ha
  have hapos : 1 ≤ a := Nat.mul_pos (Nat.mul_pos hν8 hHpos) (by omega)
  have hRM : ν * W * (12 * d * ν ^ 7 * H) = 12 * d * a := by rw [ha]; ring
  have hXS : ν ^ 8 * H * ℓ * (ν ^ 2 * W) = ν ^ 2 * ℓ * a := by rw [ha]; ring
  have hbal : 4 * (12 * d * a + 1) ≤ ν ^ 2 * ℓ * a := by
    have h1 : 4 * (12 * d * a + 1) ≤ (48 * d + 4) * a := by nlinarith
    have h2 : (48 * d + 4) * a ≤ ν * a := Nat.mul_le_mul_right _ hν
    have h3 : ν ≤ ν ^ 2 * ℓ := by
      have : ν * 1 ≤ ν * ν := Nat.mul_le_mul_left _ (by omega)
      have : ν ^ 2 * 1 ≤ ν ^ 2 * ℓ := Nat.mul_le_mul_left _ hℓ
      nlinarith
    have h4 : ν * a ≤ ν ^ 2 * ℓ * a := Nat.mul_le_mul_right _ h3
    omega
  have hpS : ν ^ 8 * H * ℓ * (ν ^ 2 * W) ≤ 2 * p * (ν ^ 2 * W) := Nat.mul_le_mul_right _ hTle
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 < ν * W
    exact Nat.mul_pos hνpos (by omega)
  · show 0 < 12 * d * ν ^ 7 * H
    exact Nat.mul_pos (Nat.mul_pos (by omega) hν7) hHpos
  · show 0 < ν ^ 2 * W
    exact Nat.mul_pos (pow_pos hνpos 2) (by omega)
  · show 0 < ν ^ 8 * H * ℓ
    omega
  · show p < ν ^ 8 * H * ℓ
    exact hlast
  · show ν ^ 6 * H * ℓ < p ∧ ν ^ 6 * H * ℓ < p ∧ ν ^ 6 * ℓ < p
    exact ⟨hL1, hL1, lt_of_le_of_lt hL3 hL1⟩
  · show ν * W * (12 * d * ν ^ 7 * H) < p * (ν ^ 2 * W) / 2
    rw [hRM]
    apply Nat.lt_of_succ_le
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : 2 * p * (ν ^ 2 * W) = 2 * (p * (ν ^ 2 * W)) := by ring
    omega

/-- **Parameter arithmetic** (CW §4, p. 184, for three logarithms). -/
theorem tripleParameterArithmetic_holds : tripleParameterArithmetic := by
  intro d hd g hg N₀ hN₀
  refine ⟨N₀ + 48 * d + ⌈1000 * g⌉₊ + 4, by omega, ?_⟩
  intro H ℓ W hH hℓ hW
  set ν := N₀ + 48 * d + ⌈1000 * g⌉₊ + 4 with hνdef
  refine ⟨tripleParameterFacts_of_large d ν H ℓ W (by omega) hd hH hℓ hW, ?_⟩
  have hνpos : (0 : ℝ) < ν := by exact_mod_cast (show 0 < ν by omega)
  have hceil : 1000 * g ≤ (⌈1000 * g⌉₊ : ℝ) := Nat.le_ceil _
  have hceilν : ⌈1000 * g⌉₊ < ν := by omega
  have hgν : 1000 * g < (ν : ℝ) := hceil.trans_lt (by exact_mod_cast hceilν)
  have hscale : 0 < tripleScale ν 9 H ℓ W := by
    unfold tripleScale
    have : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
    have : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
    positivity
  have hstep : tripleScale ν 10 H ℓ W = (ν : ℝ) * tripleScale ν 9 H ℓ W := by
    unfold tripleScale
    ring
  have hmul := mul_lt_mul_of_pos_right hgν hscale
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000), hstep]
  nlinarith

end GelfondSarnak.Baker
