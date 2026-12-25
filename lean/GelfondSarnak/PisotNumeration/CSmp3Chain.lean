import GelfondSarnak.PisotNumeration.CSepGood
import GelfondSarnak.PisotNumeration.CSampReserved

/-!
# The parameter chain

Paper, proof of Proposition `c:arithmetic-sampling` and Table `c:row-parameter-table`,
row Pisot (P): `A_2 = 1000 A_1 (s+1)`, `K_0 = 10^8 (d+1)^3 A_2 (s+1)^6 4^s`,
`τ = 1/(100(s+1))`, `ζ_1 = τ K_0^{-12}`, `B = 20 A_1`, `N = Y^{ζ_g}`, `U = ⌊Y^{2τ}⌋`.

* `csmp3_chain_AK`: `20 ≤ A_2` and the threshold
  `10^6 (r+1)(A+B+s+1)(s+1)^3 4^s ≤ K` of `csamp_typeI_translation`,
  `csmp2_typeII_translation` and `csmp2_rowWeight_law` with `r = d − 1`.
* `csmp3_chain_scale`: for every `0 < ζ` with `ζ K^{11} ≤ τ ≤ 1/200`, eventually in `Y`:
  `N ≥ N_1`, `Y^τ ≥ N^{K^{11}}`, `U ≥ N^{K^{11}}`, `U ≤ Y^{2τ}`, the translation budget
  `N^K (N² + DUT) ≤ C_t N^{−2} Y` for `D ≤ N²`, `T ≤ N`, the room
  `C_0 + 2N² + 3DuT ≤ Y/2` for `u ≤ U` (nonnegativity of the affine arguments) and
  `2N³ ≤ Y` (the offset-test boundary term).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Parameters Filter

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- Paper: c:arithmetic-sampling, `A_2 = 1000 A_1 (s+1)`. -/
def csmp3A2 (s : ℕ) : ℕ := 1000 * csampA1 β * (s + 1)

/-- Paper: c:arithmetic-sampling, `K_0 = 10^8 (d+1)^3 A_2 (s+1)^6 4^s`. -/
def csmp3K0 (s : ℕ) : ℕ := 10 ^ 8 * (dimP β + 1) ^ 3 * csmp3A2 β s * (s + 1) ^ 6 * 4 ^ s

/-- Paper: c:arithmetic-sampling, `τ = 1/(100(s+1))`. -/
def csmp3Tau (s : ℕ) : ℝ := 1 / (100 * ((s : ℝ) + 1))

/-- Paper: c:arithmetic-sampling, `ζ_1 = τ K_0^{-12}`. -/
def csmp3Zeta1 (s : ℕ) : ℝ := csmp3Tau s / (csmp3K0 β s : ℝ) ^ 12

variable {β}

theorem csmp3Tau_pos (s : ℕ) : 0 < csmp3Tau s := by unfold csmp3Tau; positivity

theorem csmp3Tau_le {s : ℕ} (hs : 1 ≤ s) : csmp3Tau s ≤ 1 / 200 := by
  unfold csmp3Tau
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  nlinarith

/-- Paper: Table c:row-parameter-table, row (P): the numerical thresholds. -/
theorem csmp3_chain_AK (hP : IsPisot β) (hd : 2 ≤ dimP β) (s : ℕ) :
    20 ≤ csmp3A2 β s ∧ 1 ≤ csmp3K0 β s ∧
      10 ^ 6 * (dimP β - 1 + 1) * (csmp3A2 β s + 20 * csampA1 β + s + 1) * (s + 1) ^ 3 *
        4 ^ s ≤ csmp3K0 β s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hA1, -⟩ := csep_exponents hP hd
  have hA1' : 1 ≤ csampA1 β := by
    have : 4 ≤ dimP β * dimP β := Nat.mul_le_mul hd hd
    have h200 : 200 * dimP β * dimP β = 200 * (dimP β * dimP β) := by ring
    omega
  have hA2 : 20 ≤ csmp3A2 β s := by
    unfold csmp3A2
    have : 1000 ≤ 1000 * csampA1 β * (s + 1) :=
      le_trans (by omega) (Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hA1') (by omega : 1 ≤ s + 1))
    omega
  have hsum : csmp3A2 β s + 20 * csampA1 β + s + 1 ≤ 3 * csmp3A2 β s := by
    unfold csmp3A2
    have h1 : 20 * csampA1 β ≤ 1000 * csampA1 β * (s + 1) :=
      calc 20 * csampA1 β ≤ 1000 * csampA1 β * 1 := by omega
        _ ≤ 1000 * csampA1 β * (s + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : s + 1 ≤ 1000 * csampA1 β * (s + 1) :=
      calc s + 1 = 1 * (s + 1) := (one_mul _).symm
        _ ≤ 1000 * csampA1 β * (s + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hd1 : dimP β - 1 + 1 = dimP β := by omega
  rw [hd1]
  have hK1 : 1 ≤ csmp3K0 β s := by
    unfold csmp3K0
    have := Nat.pos_of_ne_zero (show csmp3A2 β s ≠ 0 by omega)
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨hA2, hK1, ?_⟩
  unfold csmp3K0
  set A := csmp3A2 β s
  set d := dimP β
  have hdd : d ≤ (d + 1) ^ 3 :=
    calc d ≤ (d + 1) ^ 1 := by rw [pow_one]; omega
      _ ≤ (d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hss : (s + 1) ^ 3 ≤ (s + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  calc 10 ^ 6 * d * (A + 20 * csampA1 β + s + 1) * (s + 1) ^ 3 * 4 ^ s
      ≤ 10 ^ 6 * d * (3 * A) * (s + 1) ^ 3 * 4 ^ s := by gcongr
    _ = 3 * 10 ^ 6 * (d * A * (s + 1) ^ 3 * 4 ^ s) := by ring
    _ ≤ 10 ^ 8 * ((d + 1) ^ 3 * A * (s + 1) ^ 6 * 4 ^ s) := by
        gcongr; norm_num
    _ = 10 ^ 8 * (d + 1) ^ 3 * A * (s + 1) ^ 6 * 4 ^ s := by ring

/-- Paper: c:arithmetic-sampling: every `0 < ζ ≤ ζ_1` (in particular `ζ_1` and
`ζ_2 = bζ_1`) satisfies `ζ K_0^{11} ≤ τ`. -/
theorem csmp3_zeta_chain (hP : IsPisot β) (hd : 2 ≤ dimP β) (s : ℕ) {ζ : ℝ}
    (hζ : ζ ≤ csmp3Zeta1 β s) :
    0 < csmp3Zeta1 β s ∧ ζ * (csmp3K0 β s : ℝ) ^ 11 ≤ csmp3Tau s := by
  obtain ⟨-, hK1, -⟩ := csmp3_chain_AK hP hd s
  have hK : (1 : ℝ) ≤ csmp3K0 β s := by exact_mod_cast hK1
  have hτ := csmp3Tau_pos s
  have hK0 : (0 : ℝ) < (csmp3K0 β s : ℝ) ^ 11 := by positivity
  refine ⟨by unfold csmp3Zeta1; positivity, ?_⟩
  calc ζ * (csmp3K0 β s : ℝ) ^ 11 ≤ csmp3Zeta1 β s * (csmp3K0 β s : ℝ) ^ 11 :=
        mul_le_mul_of_nonneg_right hζ hK0.le
    _ = csmp3Tau s / (csmp3K0 β s : ℝ) := by
        unfold csmp3Zeta1
        field_simp
    _ ≤ csmp3Tau s := div_le_self hτ.le hK

/-- Paper: c:arithmetic-sampling, "Then `Y^τ, U ≥ N^{K_0^{11}}`" and the scale budgets. -/
theorem csmp3_chain_scale {ζ τ : ℝ} (hζ : 0 < ζ) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 200) {K : ℕ}
    (hK : 1 ≤ K) (hζK : ζ * (K : ℝ) ^ 11 ≤ τ) {Ct : ℝ} (hCt : 0 < Ct) (N₁ C₀ : ℝ) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      N₁ ≤ Y ^ ζ ∧ 1 ≤ Y ^ ζ ∧
      (Y ^ ζ) ^ ((K : ℝ) ^ 11) ≤ Y ^ τ ∧
      (Y ^ ζ) ^ ((K : ℝ) ^ 11) ≤ (⌊Y ^ (2 * τ)⌋₊ : ℝ) ∧
      (⌊Y ^ (2 * τ)⌋₊ : ℝ) ≤ Y ^ (2 * τ) ∧
      2 * (Y ^ ζ) ^ (3 : ℝ) ≤ Y ∧
      ∀ D T : ℕ, (D : ℝ) ≤ (Y ^ ζ) ^ 2 → (T : ℝ) ≤ Y ^ ζ →
        (Y ^ ζ) ^ (K : ℝ) * ((Y ^ ζ) ^ 2 + D * ⌊Y ^ (2 * τ)⌋₊ * T) ≤
          Ct * (Y ^ ζ) ^ (-2 : ℝ) * Y ∧
        ∀ u : ℕ, u ≤ ⌊Y ^ (2 * τ)⌋₊ →
          C₀ + 2 * (Y ^ ζ) ^ 2 + 3 * ((D * u : ℕ) : ℝ) * T ≤ Y / 2 := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKK : (K : ℝ) ≤ (K : ℝ) ^ 11 := by
    calc (K : ℝ) = (K : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (K : ℝ) ^ 11 := pow_le_pow_right₀ hK1 (by norm_num)
  have hζK' : ζ * (K + 5 : ℝ) ≤ 6 * τ := by nlinarith
  have hζ3 : 3 * ζ ≤ 3 * τ := by nlinarith
  have ev := (eventually_ge_atTop (max N₁ 1 : ℝ)).and <|
    (eventually_constant_le_rpow hζ (max N₁ 1)).and <|
    (csamp_ev_mul_le 2 (p := τ) (q := 2 * τ) (by linarith)).and <|
    (csamp_ev_mul_le 2 (p := 3 * ζ) (q := 1) (by linarith)).and <|
    (csamp_ev_mul_le (2 / Ct) (p := ζ * (K + 5 : ℝ) + 2 * τ) (q := 1) (by linarith)).and <|
    (csamp_ev_mul_le 16 (p := 3 * ζ + 2 * τ) (q := 1) (by linarith)).and
    (csamp_ev_mul_le (8 * |C₀| + 8) (p := 0) (q := 1) (by norm_num))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp ev
  refine ⟨max Y₀ 1, le_max_right _ _, fun Y hY => ?_⟩
  obtain ⟨hY1, hNN, e1, e2, e3, e4, e5⟩ := hY₀ Y (le_trans (le_max_left _ _) hY)
  have hY1' : 1 ≤ Y := le_trans (le_max_right _ _) hY1
  have hY0 : 0 < Y := by linarith
  set N := Y ^ ζ with hNdef
  have hN1 : 1 ≤ N := Real.one_le_rpow hY1' hζ.le
  have hN0 : 0 < N := by linarith
  have hNr : ∀ p : ℝ, N ^ p = Y ^ (ζ * p) := fun p => by
    rw [hNdef, ← Real.rpow_mul hY0.le]
  have hU2 : 2 ≤ Y ^ (2 * τ) := by
    have : 2 * Y ^ τ ≤ Y ^ (2 * τ) := e1
    have : 1 ≤ Y ^ τ := Real.one_le_rpow hY1' hτ.le
    linarith
  have hUle : (⌊Y ^ (2 * τ)⌋₊ : ℝ) ≤ Y ^ (2 * τ) := Nat.floor_le (by positivity)
  have hNK : N ^ ((K : ℝ) ^ 11) ≤ Y ^ τ := by
    rw [hNr]; exact Real.rpow_le_rpow_of_exponent_le hY1' hζK
  have hN3 : 2 * N ^ (3 : ℝ) ≤ Y := by
    rw [hNr, mul_comm ζ 3]; have := e2; rw [Real.rpow_one] at this
    exact this
  refine ⟨le_trans (le_max_left _ _) hNN, hN1, hNK, ?_, hUle, hN3, fun D T hD hT => ?_⟩
  · refine hNK.trans ?_
    have := half_le_floor hU2
    linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hN2 : N ^ 2 = N ^ (2 : ℝ) := (Real.rpow_natCast N 2).symm
  have hYτ1 : 1 ≤ Y ^ (2 * τ) := by linarith
  have hDUT : ∀ u : ℝ, 0 ≤ u → u ≤ Y ^ (2 * τ) →
      (D : ℝ) * u * T ≤ N ^ (3 : ℝ) * Y ^ (2 * τ) := by
    intro u hu0 hu
    have h3 : N ^ (3 : ℝ) = N ^ 2 * N := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.rpow_add_one hN0.ne', Real.rpow_natCast]
    rw [h3]
    calc (D : ℝ) * u * T = (D : ℝ) * T * u := by ring
      _ ≤ N ^ 2 * N * Y ^ (2 * τ) :=
        mul_le_mul (mul_le_mul hD hT hT0 (by positivity)) hu hu0 (by positivity)
  refine ⟨?_, fun u hu => ?_⟩
  · have hu := hDUT _ (Nat.cast_nonneg _) hUle
    have h23 : N ^ (2 : ℝ) ≤ N ^ (3 : ℝ) * Y ^ (2 * τ) := by
      calc N ^ (2 : ℝ) ≤ N ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ ≤ N ^ (3 : ℝ) * Y ^ (2 * τ) := le_mul_of_one_le_right (by positivity) hYτ1
    have hsum : N ^ 2 + (D : ℝ) * ⌊Y ^ (2 * τ)⌋₊ * T ≤ 2 * (N ^ (3 : ℝ) * Y ^ (2 * τ)) := by
      rw [hN2]; linarith
    have hKpos : 0 ≤ N ^ (K : ℝ) := by positivity
    calc N ^ (K : ℝ) * (N ^ 2 + D * ⌊Y ^ (2 * τ)⌋₊ * T)
        ≤ N ^ (K : ℝ) * (2 * (N ^ (3 : ℝ) * Y ^ (2 * τ))) :=
          mul_le_mul_of_nonneg_left hsum hKpos
      _ = Ct * N ^ (-2 : ℝ) * ((2 / Ct) * Y ^ (ζ * (K + 5 : ℝ) + 2 * τ)) := by
          have hA : N ^ (K : ℝ) * N ^ (3 : ℝ) = N ^ (-2 : ℝ) * N ^ ((K : ℝ) + 5) := by
            rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
          have hB : N ^ ((K : ℝ) + 5) * Y ^ (2 * τ) = Y ^ (ζ * (K + 5 : ℝ) + 2 * τ) := by
            rw [hNr, ← Real.rpow_add hY0]
          calc N ^ (K : ℝ) * (2 * (N ^ (3 : ℝ) * Y ^ (2 * τ)))
              = 2 * (N ^ (K : ℝ) * N ^ (3 : ℝ)) * Y ^ (2 * τ) := by ring
            _ = 2 * N ^ (-2 : ℝ) * (N ^ ((K : ℝ) + 5) * Y ^ (2 * τ)) := by rw [hA]; ring
            _ = Ct * N ^ (-2 : ℝ) * ((2 / Ct) * Y ^ (ζ * (K + 5 : ℝ) + 2 * τ)) := by
                rw [hB]; field_simp
      _ ≤ Ct * N ^ (-2 : ℝ) * Y := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := e3; rw [Real.rpow_one] at this; exact this
  · have hu' : ((D * u : ℕ) : ℝ) * T ≤ N ^ (3 : ℝ) * Y ^ (2 * τ) := by
      have := hDUT u (Nat.cast_nonneg _) (le_trans (by exact_mod_cast hu) hUle)
      push_cast; exact this
    have h8 : 16 * (N ^ (3 : ℝ) * Y ^ (2 * τ)) ≤ Y := by
      have := e4; rw [Real.rpow_one] at this
      rw [hNr, ← Real.rpow_add hY0, mul_comm ζ 3]
      exact this
    have hN23 : 2 * N ^ 2 ≤ 2 * (N ^ (3 : ℝ) * Y ^ (2 * τ)) := by
      rw [hN2]
      have : N ^ (2 : ℝ) ≤ N ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have : N ^ (3 : ℝ) ≤ N ^ (3 : ℝ) * Y ^ (2 * τ) := le_mul_of_one_le_right (by positivity) hYτ1
      linarith
    have hC : 8 * C₀ ≤ Y := by
      have := e5; rw [Real.rpow_zero, Real.rpow_one] at this
      have h := le_abs_self C₀
      have h' : 8 * C₀ ≤ (8 * |C₀| + 8) * 1 := by linarith
      exact h'.trans this
    linarith

end GelfondSarnak.PisotNumeration
