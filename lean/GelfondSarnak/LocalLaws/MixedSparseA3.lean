import GelfondSarnak.LocalLaws.MixedSparseA2
import GelfondSarnak.Baker.MainFinal

/-!
# Mixed laws: eqs. `cllt:jointheight` and `cllt:jointbaker`

Paper, proof of Lemma `cllt:sparse` (`appendices/pisot-laws.tex`).
`mixedSparseBaker_holds : MixedSparseBakerStatement`, with Baker's theorem inserted as the
proved statement `GelfondSarnak.Baker.bakerGoldenWeak_holds`. The constants are
`C = 2 + C_B 2^{a+b+1}` and `κ = a + b + 1`, where `C_B, a, b` are the constants of
`BakerGoldenWeakStatement` for the given `q`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset Filter

/-! ### Real inequalities -/

theorem mixed_sp_mono (G E Hmin Hmax Hmin' Hmax' : ℝ) (hG : 1 ≤ G) (h1 : Hmin ≤ Hmin')
    (h2 : Hmax' ≤ Hmax) :
    Real.exp (-Hmin) * Real.exp (-(G * ((Hmax - Hmin) + E))) ≤
      Real.exp (-Hmin') * Real.exp (-(G * ((Hmax' - Hmin') + E))) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith

theorem mixed_sp_T1 (n D : ℕ) (hn : 1 ≤ n) (hD : 18 * n ≤ D) (G B' Hmin' ld : ℝ)
    (hld : ld = Real.log D) (hB' : 0 ≤ B') (hG : 2 ≤ G) :
    Real.exp (-Hmin') * Real.exp (-(G * (B' + ld))) ≤
      Real.exp (-(Hmin' + B')) / (2 * mixedPhi ^ 2 * (3 * n * D * Real.exp B')) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD18 : (18 : ℝ) * n ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hld0 : 0 ≤ ld := by rw [hld]; exact Real.log_nonneg (by linarith)
  have hp := mixedPhi_pos
  have hφ2 : mixedPhi ^ 2 < 3 := by
    rw [mixedPhi_eq_goldenRatio, Real.goldenRatio_sq]; linarith [Real.goldenRatio_lt_two]
  have hden : 2 * mixedPhi ^ 2 * (3 * n * D) ≤ (D : ℝ) ^ 2 := by
    have : 2 * mixedPhi ^ 2 * (3 * n * D) ≤ 18 * n * D := by
      have : (0 : ℝ) ≤ n * D := by positivity
      nlinarith
    nlinarith
  have hDexp : (D : ℝ) ^ 2 = Real.exp (2 * ld) := by
    rw [hld, show 2 * Real.log D = Real.log ((D : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
  rw [le_div_iff₀ (by positivity)]
  calc Real.exp (-Hmin') * Real.exp (-(G * (B' + ld))) *
        (2 * mixedPhi ^ 2 * (3 * n * D * Real.exp B'))
      ≤ Real.exp (-Hmin') * Real.exp (-(2 * B' + 2 * ld)) * (Real.exp (2 * ld) * Real.exp B') := by
        have e1 : Real.exp (-(G * (B' + ld))) ≤ Real.exp (-(2 * B' + 2 * ld)) :=
          Real.exp_le_exp.2 (by nlinarith)
        have e2 : 2 * mixedPhi ^ 2 * (3 * n * D * Real.exp B') ≤
            Real.exp (2 * ld) * Real.exp B' := by
          rw [← hDexp, show 2 * mixedPhi ^ 2 * (3 * n * D * Real.exp B') =
            2 * mixedPhi ^ 2 * (3 * n * D) * Real.exp B' by ring]
          exact mul_le_mul_of_nonneg_right hden (Real.exp_pos _).le
        have := Real.exp_pos (-Hmin')
        gcongr
    _ = Real.exp (-(Hmin' + B')) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf

theorem mixed_sp_T2 (G B' Hmin' ld Q K ℓ : ℝ) (κ : ℕ) (hB' : 0 ≤ B') (hℓ : 1 ≤ ℓ)
    (hld : Real.log 2 ≤ ld) (hK : 0 ≤ K) (hQ : Q ≤ K * (B' + ld) * ℓ ^ κ)
    (hG : G = (2 + K) * ℓ ^ (κ + 1)) :
    Real.exp (-Hmin') * Real.exp (-(G * (B' + ld))) ≤
      Real.exp (-(Hmin' + B')) * Real.exp (-Q) / 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hld0 : 0 ≤ ld := by linarith
  have hpk : 1 ≤ ℓ ^ κ := one_le_pow₀ hℓ
  have hpk1 : ℓ ^ κ ≤ ℓ ^ (κ + 1) := pow_le_pow_right₀ hℓ (by omega)
  have hBl : 0 ≤ B' + ld := by linarith
  have key : B' + Q + Real.log 2 ≤ G * (B' + ld) := by
    rw [hG]
    have h1 : K * (B' + ld) * ℓ ^ κ ≤ K * (B' + ld) * ℓ ^ (κ + 1) :=
      mul_le_mul_of_nonneg_left hpk1 (mul_nonneg hK hBl)
    have h2 : 2 * (B' + ld) ≤ 2 * (B' + ld) * ℓ ^ (κ + 1) := by
      have : 1 ≤ ℓ ^ (κ + 1) := one_le_pow₀ hℓ
      nlinarith
    nlinarith
  rw [le_div_iff₀ (by norm_num)]
  calc Real.exp (-Hmin') * Real.exp (-(G * (B' + ld))) * 2
      ≤ Real.exp (-Hmin') * Real.exp (-(B' + Q + Real.log 2)) * 2 := by
        have := Real.exp_le_exp.2 (neg_le_neg key)
        have := Real.exp_pos (-Hmin')
        gcongr
    _ = Real.exp (-(Hmin' + B')) * Real.exp (-Q) := by
        rw [show -(B' + Q + Real.log 2) = -B' + -Q + -Real.log 2 by ring, Real.exp_add,
          Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num),
          show -(Hmin' + B') = -Hmin' + -B' by ring, Real.exp_add]
        field_simp

theorem mixed_sp_Q (CB u v w' B' ld ℓ : ℝ) (a b : ℕ) (hCB : 0 < CB) (hu0 : 0 ≤ u)
    (hu : u ≤ B' + 2 * ld) (hv0 : 0 ≤ v) (hv : v ≤ 2 * ℓ) (hw0 : 0 ≤ w') (hw : w' ≤ 2 * ℓ)
    (hB' : 0 ≤ B') (hld : 0 ≤ ld) :
    CB * u * v ^ a * w' ^ b ≤ CB * 2 ^ (a + b + 1) * (B' + ld) * ℓ ^ (a + b) := by
  have hva : v ^ a ≤ (2 * ℓ) ^ a := pow_le_pow_left₀ hv0 hv a
  have hwb : w' ^ b ≤ (2 * ℓ) ^ b := pow_le_pow_left₀ hw0 hw b
  have hu' : u ≤ 2 * (B' + ld) := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  calc CB * u * v ^ a * w' ^ b ≤ CB * (2 * (B' + ld)) * (2 * ℓ) ^ a * (2 * ℓ) ^ b := by
        gcongr
    _ = CB * 2 ^ (a + b + 1) * (B' + ld) * ℓ ^ (a + b) := by
        rw [mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring

/-! ### The statement -/

set_option maxHeartbeats 1000000 in
/-- Paper: proof of Lemma `cllt:sparse`, eqs. `cllt:jointheight` and `cllt:jointbaker`,
with Baker's theorem (`GelfondSarnak.Baker.bakerGoldenWeak_holds`) inserted. -/
theorem mixedSparseBaker_holds : MixedSparseBakerStatement := by
  intro q hq η hη hη4
  obtain ⟨CB, a, b, hCB, hBk⟩ := GelfondSarnak.Baker.bakerGoldenWeak_holds q hq
  set K : ℝ := CB * 2 ^ (a + b + 1) with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 + K, ((a + b + 1 : ℕ) : ℝ), by positivity, by positivity, fun C₀ hC₀ => ?_⟩
  have hlp := mixed_log_phi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev : ∀ᶠ L : ℝ in atTop, 18 * C₀ + 19 ≤ Real.log L ∧ Real.log L ^ 3 ≤ 1 * L ^ (1 : ℝ) ∧
      1 / Real.log mixedPhi + 1 / Real.log 2 + 4 ≤ L ∧ 4 ≤ L :=
    (Real.tendsto_log_atTop.eventually_ge_atTop _).and ((mixed_ev_logcube 1 1 one_pos one_pos).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hL₀ L hL
  rw [one_mul, Real.rpow_one] at e2
  set ℓ := Real.log L with hℓ
  set D := mixedD1 L with hDdef
  have hLpos : 0 < L := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  -- the size of `D`
  have hDlow : 18 * C₀ * ℓ + 18 ≤ (D : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.exp (ℓ ^ 3))
    have h2 := Real.add_one_le_exp (ℓ ^ 3)
    have h3 : ℓ ^ 3 ≥ (18 * C₀ + 19) * ℓ := by
      have : ℓ ^ 3 = ℓ ^ 2 * ℓ := by ring
      have : ℓ ^ 2 ≥ 18 * C₀ + 19 := by nlinarith
      nlinarith
    have : (D : ℝ) = (⌊Real.exp (ℓ ^ 3)⌋₊ : ℝ) := rfl
    nlinarith
  have hD4 : 4 ≤ D := by
    have : (4 : ℝ) ≤ D := by nlinarith
    exact_mod_cast this
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlogD : Real.log D ≤ ℓ ^ 3 := by
    rw [← Real.log_exp (ℓ ^ 3)]
    exact Real.log_le_log hDpos (Nat.floor_le (Real.exp_pos _).le)
  have hlogD2 : Real.log 2 ≤ Real.log D :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ D))
  have hL2 : Real.log (L ^ 2) = 2 * ℓ := by rw [Real.log_pow]; push_cast; ring
  refine ⟨fun μ hμ => mixed_sp_height q hq D hD4 μ hμ.2.2, ?_⟩
  intro n μ hn hnC hadm Hmin Hmax hH hV
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h18n : 18 * n ≤ D := by
    have : (18 : ℝ) * n ≤ D := by nlinarith
    exact_mod_cast this
  -- the reduced height window `[max H_min 0, min H_max L]`
  set Hmin' := max Hmin 0 with hHmin'
  set Hmax' := min Hmax L with hHmax'
  have hw0 : 0 ≤ mixedW η L := Real.rpow_nonneg hLpos.le _
  have hH' : ∀ i, Hmin' ≤ (μ i).height q ∧ (μ i).height q ≤ Hmax' := by
    intro i
    obtain ⟨h1, h2⟩ := hH i
    obtain ⟨h3, h4, -⟩ := hadm i
    exact ⟨max_le h1 (hw0.trans h3), le_min h2 (by linarith)⟩
  have hHH' : Hmin' ≤ Hmax' := (hH' ⟨0, by omega⟩).1.trans (hH' ⟨0, by omega⟩).2
  set B' := Hmax' - Hmin' with hB'
  have hB'0 : 0 ≤ B' := by linarith
  have hB'L : B' ≤ L := by
    have : Hmax' ≤ L := min_le_right _ _
    have : 0 ≤ Hmin' := le_max_right _ _
    linarith
  set M := 3 * n * D * Real.exp B' with hM
  set h0 := ⌊Hmax' / Real.log mixedPhi⌋₊ with hh0
  set j0 := ⌊Hmax' / Real.log q⌋₊ with hj0
  have hA2 := mixed_sp_partial_lower q hq CB a b hCB hBk D hD1 n μ hn (fun i => (hadm i).2.2)
    Hmin' Hmax' hH' (le_max_right _ _) hV M hM h0 j0 hh0 hj0
  set G := (2 + K) * ℓ ^ (a + b + 1) with hG
  have hG2 : 2 ≤ G := by
    have : 1 ≤ ℓ ^ (a + b + 1) := one_le_pow₀ hℓ1
    nlinarith
  have hrpow : Real.log L ^ ((a + b + 1 : ℕ) : ℝ) = ℓ ^ (a + b + 1) := Real.rpow_natCast _ _
  rw [hrpow]
  have hHmax'eq : Hmax' = Hmin' + B' := by ring
  -- reduce to the window
  rw [mul_right_comm (2 + K)]
  refine le_trans (mixed_sp_mono ((2 + K) * ℓ ^ (a + b + 1)) (Real.log D) Hmin Hmax Hmin' Hmax'
    (by linarith) (le_max_left _ _) (min_le_left _ _)) ?_
  rw [show (2 + K) * ℓ ^ (a + b + 1) * (Hmax' - Hmin' + Real.log D) = G * (B' + Real.log D) by
    rw [hG, hB']]
  refine le_trans (le_min ?_ ?_) hA2
  · rw [hHmax'eq]
    exact mixed_sp_T1 n D hn h18n G B' Hmin' (Real.log D) rfl hB'0 hG2
  · rw [hHmax'eq]
    refine mixed_sp_T2 G B' Hmin' (Real.log D) _ K ℓ (a + b) hB'0 hℓ1 hlogD2 hK0 ?_ hG
    -- the size of the Baker exponent
    have hMpos : 0 < M := by rw [hM]; positivity
    have hlogM : Real.log (M + 2) ≤ B' + 2 * Real.log D := by
      have hM2 : M + 2 ≤ (D : ℝ) ^ 2 * Real.exp B' := by
        have heB : 1 ≤ Real.exp B' := Real.one_le_exp hB'0
        have h4n : (4 : ℝ) * n ≤ D := by nlinarith
        have : (2 : ℝ) ≤ n * D * Real.exp B' := by
          have : (2 : ℝ) ≤ n * D := by nlinarith
          nlinarith
        calc M + 2 ≤ 4 * n * D * Real.exp B' := by rw [hM]; linarith
          _ = (4 * n) * D * Real.exp B' := by ring
          _ ≤ D * D * Real.exp B' := by
              have := Real.exp_pos B'
              gcongr
          _ = (D : ℝ) ^ 2 * Real.exp B' := by ring
      calc Real.log (M + 2) ≤ Real.log ((D : ℝ) ^ 2 * Real.exp B') :=
            Real.log_le_log (by linarith) hM2
        _ = B' + 2 * Real.log D := by
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
            push_cast; ring
    have hlogM0 : 0 ≤ Real.log (M + 2) := Real.log_nonneg (by linarith)
    have hv : Real.log (Real.log (M + 2) + 2) ≤ 2 * ℓ := by
      rw [← hL2]
      refine Real.log_le_log (by linarith) ?_
      nlinarith
    have hv0 : 0 ≤ Real.log (Real.log (M + 2) + 2) := Real.log_nonneg (by linarith)
    have hh0le : (h0 : ℝ) ≤ L / Real.log mixedPhi := by
      have := Nat.floor_le (div_nonneg (le_max_right Hmin 0 |>.trans hHH') hlp.le)
      refine this.trans (div_le_div_of_nonneg_right (min_le_right _ _) hlp.le)
    have hlq : Real.log 2 ≤ Real.log (q : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    have hj0le : (j0 : ℝ) ≤ L / Real.log 2 := by
      have := Nat.floor_le (div_nonneg (le_max_right Hmin 0 |>.trans hHH')
        (hl2.trans_le hlq).le)
      refine this.trans ?_
      calc Hmax' / Real.log q ≤ L / Real.log q :=
            div_le_div_of_nonneg_right (min_le_right _ _) (hl2.trans_le hlq).le
        _ ≤ L / Real.log 2 := div_le_div_of_nonneg_left hLpos.le hl2 hlq
    have habs : |((-((h0 : ℤ) + 2) : ℤ) : ℝ)| + |((j0 : ℤ) : ℝ)| + 2 = (h0 : ℝ) + 2 + j0 + 2 := by
      push_cast
      have hneg : -((h0 : ℝ) + 2) < 0 := by
        have : (0 : ℝ) ≤ h0 := Nat.cast_nonneg _
        linarith
      rw [abs_of_neg hneg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j0)]
      ring
    have hw : Real.log (|((-((h0 : ℤ) + 2) : ℤ) : ℝ)| + |((j0 : ℤ) : ℝ)| + 2) ≤ 2 * ℓ := by
      rw [habs, ← hL2]
      refine Real.log_le_log (by positivity) ?_
      have h1 : L / Real.log mixedPhi = 1 / Real.log mixedPhi * L := by ring
      have h2 : L / Real.log 2 = 1 / Real.log 2 * L := by ring
      have h3 : (1 / Real.log mixedPhi + 1 / Real.log 2 + 4) * L ≤ L ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right e3 hLpos.le
      nlinarith
    have hw0 : 0 ≤ Real.log (|((-((h0 : ℤ) + 2) : ℤ) : ℝ)| + |((j0 : ℤ) : ℝ)| + 2) := by
      rw [habs]
      have : (0 : ℝ) ≤ h0 := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ j0 := Nat.cast_nonneg _
      exact Real.log_nonneg (by linarith)
    have := mixed_sp_Q CB _ _ _ B' (Real.log D) ℓ a b hCB hlogM0 hlogM hv0 hv hw0 hw hB'0
      (by linarith)
    rw [hKdef]
    linarith

end GelfondSarnak.LocalLaws
