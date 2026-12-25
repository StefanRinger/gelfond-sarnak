import GelfondSarnak.LocalLaws.MixedStatements
import GelfondSarnak.PisotNumeration.CNegCharA

/-!
# Mixed character bounds: the arithmetic transfer

Paper, Appendix `pisot-laws.tex`, Section `cllt:jointtree`, paragraph "Arithmetic transfer":
"Lemma `a:l2-bilinear` and Proposition `a:weight-transfer` apply in either orientation with
`U_ar = X^b` and `E = X^{-bζ_2ρ/8}`. The pair bound gives `E²` since `N ≥ X^{bζ_2/2}`, Type I
goes to `U_ar²`, and `X^{-1/4} ≤ E ≤ 1`. Hence the dyadic bound is
`O(X log⁶(2X) exp(−c D_*² log X))` for fixed `c > 0`. One may take `c ≤ 1` since `D_* ≤ 1/2`.
This permits uniform geometric summation to the full interval, with a bounded initial piece.
Expand the progression by finite Fourier inversion, with absolute coefficient sum one, using the
arbitrary twist with degree bound enlarged to at least one."

`mixedTransfer_holds : MixedTransferStatement`.

The proof is the assembly for an arbitrary score (`PisotNumeration.cneg_scale_bound`,
`PisotNumeration.cneg_bound_of_box`, file `PisotNumeration/CNegCharA.lean`), copied and adapted to the mixed phase
`f(n) = e(D(n) + ∑ θ_j z(P(n+j)) + ∑ α_{aj} s_{q_a}(P(n+j)))` and an arbitrary defect `D_*`
(names `mixed_…` instead of `cneg_…`). The linear phase of the Fourier expansion is absorbed into
the twist, whose degree bound goes from `d₀` to `d₀ + 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.Arithmetic GelfondSarnak.Transfer Finset

open scoped ComplexConjugate

/-- `‖f(n)‖ = 1`. -/
theorem mixed_norm_phase (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ) (n : ℕ) :
    ‖mixedPhase P q Sz S θ α D n‖ = 1 :=
  cchar_norm_eR _

/-- A linear phase is absorbed into the twist (copy of `PisotNumeration.cneg_cnegF_linear`). -/
theorem mixed_phase_linear (P : Polynomial ℚ) {r : ℕ} (q : Fin r → ℕ) (Sz : Finset ℕ)
    (S : Fin r → Finset ℕ) (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ) (θ' : ℝ) :
    (fun n => mixedPhase P q Sz S θ α D n * GelfondSarnak.e (θ' * (n : ℝ))) =
      mixedPhase P q Sz S θ α (D + Polynomial.C θ' * Polynomial.X) := by
  funext n
  unfold mixedPhase
  rw [cneg_eR_eq_e, cneg_eR_eq_e, ← GelfondSarnak.e_add]
  congr 1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem mixed_natDegree_linear (D : Polynomial ℝ) (θ' : ℝ) {d₀ : ℕ} (hD : D.natDegree ≤ d₀) :
    (D + Polynomial.C θ' * Polynomial.X).natDegree ≤ d₀ + 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega))

/-- Monotonicity of the box bounds in the constants (`C_b ≤ C_b'`, `κ' ≤ κ`, `Z_0 ≤ Z_0'`,
`Z_0' ≥ 1`, `C_b' ≥ 0`). -/
theorem mixedBoxBounds_mono {P : Polynomial ℚ} {r : ℕ} {q : Fin r → ℕ} {Sz : Finset ℕ}
    {S : Fin r → Finset ℕ} {d₀ : ℕ} {defect : (ℕ → ℝ) → (Fin r → ℕ → ℝ) → ℝ}
    {bexp κ κ' Cb Cb' Z₀ Z₀' : ℝ} (h : MixedBoxBounds P q Sz S d₀ defect bexp κ Cb Z₀)
    (hCb : Cb ≤ Cb') (hCb' : 0 ≤ Cb') (hκ : κ' ≤ κ) (hZ : Z₀ ≤ Z₀') (hZ1 : 1 ≤ Z₀') :
    MixedBoxBounds P q Sz S d₀ defect bexp κ' Cb' Z₀' := by
  intro Z hZ' θ α D hD
  have hZ1' : 1 ≤ Z := hZ1.trans hZ'
  have hZ0 : 0 < Z := by linarith
  obtain ⟨hI, hII⟩ := h Z (hZ.trans hZ') θ α D hD
  have hpow : Z ^ (-(κ * defect θ α ^ 2)) ≤ Z ^ (-(κ' * defect θ α ^ 2)) :=
    cchar_rpow_neg_mono hZ1' (mul_le_mul_of_nonneg_right hκ (sq_nonneg _))
  have hp0 : 0 ≤ Z ^ (-(κ * defect θ α ^ 2)) := Real.rpow_nonneg hZ0.le _
  refine ⟨fun m hm1 hm J => (hI m hm1 hm J).trans ?_, fun interval M Y hM hY hMb hYb h1 h2 =>
    (hII interval M Y hM hY hMb hYb h1 h2).trans ?_⟩
  · have hzm : 0 ≤ Z / m := div_nonneg hZ0.le (Nat.cast_nonneg _)
    calc Cb * (Z / m) * Z ^ (-(κ * defect θ α ^ 2))
        ≤ Cb' * (Z / m) * Z ^ (-(κ * defect θ α ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hzm) hp0
      _ ≤ Cb' * (Z / m) * Z ^ (-(κ' * defect θ α ^ 2)) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hCb' hzm)
  · have hzm : 0 ≤ (M : ℝ) ^ 2 * Y := by positivity
    calc Cb * (M : ℝ) ^ 2 * Y * Z ^ (-(κ * defect θ α ^ 2))
        ≤ Cb' * (M : ℝ) ^ 2 * Y * Z ^ (-(κ * defect θ α ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ hp0
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right hCb hzm
      _ ≤ Cb' * (M : ℝ) ^ 2 * Y * Z ^ (-(κ' * defect θ α ^ 2)) :=
          mul_le_mul_of_nonneg_left hpow (by rw [mul_assoc]; exact mul_nonneg hCb' hzm)

/-- Paper: `cllt:jointtree`, "Arithmetic transfer", one dyadic scale (copy of
`PisotNumeration.cneg_scale_bound` for the mixed phase): from the box bounds (twist degree `d₀ + 1`), all
five weights on every progression of a dyadic interval `[Z, 2Z)` are
`≤ 204800 C Z E log^6(2Z)` with `E = Z^{-κΘ/2}`, `Θ = D_*²`. -/
theorem mixed_scale_bound {P : Polynomial ℚ} {r : ℕ} {q : Fin r → ℕ} {Sz : Finset ℕ}
    {S : Fin r → Finset ℕ} {d₀ : ℕ} {defect : (ℕ → ℝ) → (Fin r → ℕ → ℝ) → ℝ}
    {bexp κ Cb Z₀ : ℝ} (hb0 : 0 < bexp) (hb1 : bexp ≤ 1 / 4) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hbb : MixedBoxBounds P q Sz S (d₀ + 1) defect bexp κ Cb Z₀) (Z : ℝ) (hZ₀ : Z₀ ≤ Z)
    (hZ3 : 3 ≤ Z) (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ) (hD : D.natDegree ≤ d₀)
    (hdef : 0 ≤ defect θ α ∧ defect θ α ≤ 1 / 2)
    (interval : SummationInterval Z) (weight : Targets.ArithmeticWeight) (d : ℕ) [NeZero d]
    (a : ZMod d) :
    ‖progressionWeightedIntervalSum (mixedPhase P q Sz S θ α D) interval weight d a‖ ≤
      204800 * max 1 Cb * Z * Z ^ (-(κ * defect θ α ^ 2 / 2)) * Real.log (2 * Z) ^ 6 := by
  set Θ := defect θ α ^ 2 with hΘ
  have hΘ0 : 0 ≤ Θ := sq_nonneg _
  have hΘ1 : Θ ≤ 1 / 4 := by rw [hΘ]; nlinarith [hdef.1, hdef.2]
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  set E := Z ^ (-(κ * Θ / 2)) with hE
  set C := max 1 Cb with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCb : Cb ≤ C := le_max_right _ _
  have hE0 : 0 ≤ E := Real.rpow_nonneg hZ0.le _
  have hE2 : E ^ 2 = Z ^ (-(κ * Θ)) := by
    rw [hE, ← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]; congr 1; push_cast; ring
  have hEZ : Z ^ (-(κ * Θ)) ≤ E := cchar_rpow_neg_mono hZ1 (by nlinarith)
  have hU1 : 1 ≤ Z ^ bexp := Real.one_le_rpow hZ1 hb0.le
  have hUZ : Z ^ bexp ≤ Z ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 hb1
  have hElow : Z ^ (-1 / 4 : ℝ) ≤ E := Real.rpow_le_rpow_of_exponent_le hZ1 (by nlinarith)
  have hEup : E ≤ 1 := by
    rw [hE]; exact Real.rpow_le_one_of_one_le_of_nonpos hZ1 (by nlinarith)
  have hU2 : (Z ^ bexp) ^ 2 = Z ^ (2 * bexp) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]; congr 1; push_cast; ring
  have htypes : ∀ θ' : ℝ,
      TypeIEstimate Z (Z ^ bexp) E C
        (fun n => mixedPhase P q Sz S θ α D n * GelfondSarnak.e (θ' * (n : ℝ))) ∧
      TypeIIEstimate Z (Z ^ bexp) E C
        (fun n => mixedPhase P q Sz S θ α D n * GelfondSarnak.e (θ' * (n : ℝ))) := by
    intro θ'
    rw [mixed_phase_linear]
    obtain ⟨hI, hII⟩ := hbb Z hZ₀ θ α _ (mixed_natDegree_linear D θ' hD)
    refine ⟨cchar_typeI fun m hm hmU J => ?_, cchar_typeII hE0 (by linarith) fun interval M Y
      hM hY hMU hYU hXY hYX => ?_⟩
    · refine (hI m hm (by rwa [← hU2]) J).trans ?_
      have hzm : 0 ≤ Z / m := div_nonneg hZ0.le (Nat.cast_nonneg _)
      have hz : 0 ≤ Z ^ (-(κ * Θ)) := Real.rpow_nonneg hZ0.le _
      calc Cb * (Z / m) * Z ^ (-(κ * Θ)) ≤ C * (Z / m) * Z ^ (-(κ * Θ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hzm) hz
        _ ≤ C * (Z / m) * E := mul_le_mul_of_nonneg_left hEZ (by positivity)
    · refine (hII interval M Y hM hY hMU hYU hXY hYX).trans ?_
      rw [hE2]
      have hz : 0 ≤ Z ^ (-(κ * Θ)) := Real.rpow_nonneg hZ0.le _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCb (by positivity)) (Nat.cast_nonneg _)) hz
  have hbd : ∀ n : ℕ, ‖mixedPhase P q Sz S θ α D n‖ ≤ 1 :=
    fun n => (mixed_norm_phase P q Sz S θ α D n).le
  have hmain := common_weight_transfer_progressions hZ3 hU1 hUZ hElow hEup hC1 hbd
    (fun θ' => (htypes θ').1) (fun θ' => (htypes θ').2) interval d a
  have hlog : 1 ≤ Real.log (2 * Z) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  by_cases hw : weight = .unit
  · subst hw
    refine hmain.1.trans ?_
    have h6 : 1 ≤ Real.log (2 * Z) ^ 6 := one_le_pow₀ hlog
    have h0 : 0 ≤ C * Z * E := by positivity
    nlinarith
  · exact (hmain.2 weight hw).trans (le_of_eq (by ring))

set_option maxHeartbeats 1000000 in
/-- Paper: `cllt:jointtree`, "Arithmetic transfer": uniform box bounds (twist degree `d₀ + 1`,
`κ ≤ 1`) give the bound `C X log⁶(2X) X^{-c_2 D_*²}` for all five weights, intervals
`I ⊂ [1, X]` and progressions (copy of `PisotNumeration.cneg_bound_of_box` for the mixed phase). -/
theorem mixed_bound_of_box {P : Polynomial ℚ} {r : ℕ} {q : Fin r → ℕ} {Sz : Finset ℕ}
    {S : Fin r → Finset ℕ} {d₀ : ℕ} {defect : (ℕ → ℝ) → (Fin r → ℕ → ℝ) → ℝ}
    (hdef : ∀ θ α, 0 ≤ defect θ α ∧ defect θ α ≤ 1 / 2)
    {bexp κ Cb Z₀ : ℝ} (hb0 : 0 < bexp) (hb1 : bexp ≤ 1 / 4) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hbb : MixedBoxBounds P q Sz S (d₀ + 1) defect bexp κ Cb Z₀) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ X : ℝ, 2 ≤ X → ∀ (w : Targets.ArithmeticWeight) (cut : Targets.ProgressionCut),
        1 ≤ cut.lower → cut.upper ≤ X →
      ∀ (θ : ℕ → ℝ) (α : Fin r → ℕ → ℝ) (D : Polynomial ℝ), D.natDegree ≤ d₀ →
        ‖mixedCharSum P q Sz S θ α D w cut X‖ ≤
          C * X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * defect θ α ^ 2)) := by
  classical
  set Z₁ : ℝ := max Z₀ 3 with hZ₁
  set X₁ : ℝ := Z₁ ^ 2 with hX₁
  set c₂ : ℝ := κ / 4 with hc₂
  set K : ℝ := 204800 * max 1 Cb with hK
  have hK0 : 0 ≤ K := by have : (0 : ℝ) ≤ max 1 Cb := le_trans zero_le_one (le_max_left _ _)
                         positivity
  have hZ₁3 : 3 ≤ Z₁ := le_max_right _ _
  have hX₁0 : 0 < X₁ := by positivity
  set C : ℝ := 4 + 2 * K + 2 * X₁ ^ (c₂ / 4) with hC
  have hX₁c : 0 ≤ X₁ ^ (c₂ / 4) := Real.rpow_nonneg hX₁0.le _
  refine ⟨c₂, by positivity, C, by positivity, ?_⟩
  intro X hX w cut hl hu θ α D hD
  set Θ : ℝ := defect θ α ^ 2 with hΘ
  have hΘ0 : 0 ≤ Θ := sq_nonneg _
  have hΘ1 : Θ ≤ 1 / 4 := by rw [hΘ]; nlinarith [(hdef θ α).1, (hdef θ α).2]
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hlog := cneg_log_ge_one hX
  have hlog6 : 1 + Real.log (2 * X) ≤ 2 * Real.log (2 * X) ^ 6 := by
    have : Real.log (2 * X) ≤ Real.log (2 * X) ^ 6 := by
      calc Real.log (2 * X) = Real.log (2 * X) ^ 1 := (pow_one _).symm
        _ ≤ Real.log (2 * X) ^ 6 := pow_le_pow_right₀ hlog (by norm_num)
    linarith
  have hL6 : 0 ≤ Real.log (2 * X) ^ 6 := by positivity
  have hXc : 0 ≤ X ^ (-(c₂ * Θ)) := Real.rpow_nonneg hX0.le _
  have hwb : ∀ n ∈ cut.indices ⌊X⌋₊, ‖(w.value n : ℂ) * mixedPhase P q Sz S θ α D n‖ ≤
      1 + Real.log (2 * X) := by
    intro n hn
    rw [norm_mul, mixed_norm_phase, mul_one]
    have : n ≤ ⌊X⌋₊ := (mem_Icc.mp (mem_filter.mp hn).1).2
    have : (n : ℝ) ≤ X := (Nat.cast_le.mpr this).trans (Nat.floor_le hX0.le)
    exact cchar_weight_norm_le hX1 w n (by linarith)
  change ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * mixedPhase P q Sz S θ α D n‖ ≤ _
  by_cases hXs : X < X₁
  · -- small `X`: the trivial bound
    have hcard : ((cut.indices ⌊X⌋₊).card : ℝ) ≤ X := by
      have h1 : (cut.indices ⌊X⌋₊).card ≤ ⌊X⌋₊ := by
        have hsub : cut.indices ⌊X⌋₊ ⊆ Icc 1 ⌊X⌋₊ := fun n hn => (mem_filter.mp hn).1
        have := card_le_card hsub
        simpa using this
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hX0.le)
    have htriv : ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * mixedPhase P q Sz S θ α D n‖ ≤
        X * (1 + Real.log (2 * X)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ cut.indices ⌊X⌋₊, ‖(w.value n : ℂ) * mixedPhase P q Sz S θ α D n‖
          ≤ ∑ _n ∈ cut.indices ⌊X⌋₊, (1 + Real.log (2 * X)) := sum_le_sum hwb
        _ = (cut.indices ⌊X⌋₊).card * (1 + Real.log (2 * X)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ X * (1 + Real.log (2 * X)) :=
          mul_le_mul_of_nonneg_right hcard (by linarith)
    have hone : 1 ≤ X₁ ^ (c₂ / 4) * X ^ (-(c₂ * Θ)) := by
      have h1 : X ^ (-(c₂ / 4)) ≤ X ^ (-(c₂ * Θ)) := cchar_rpow_neg_mono hX1 (by nlinarith)
      have h2 : X₁ ^ (-(c₂ / 4)) ≤ X ^ (-(c₂ / 4)) :=
        Real.rpow_le_rpow_of_nonpos hX0 hXs.le (by nlinarith)
      have h3 : X₁ ^ (c₂ / 4) * X₁ ^ (-(c₂ / 4)) = 1 := by
        rw [← Real.rpow_add hX₁0]; simp
      calc (1 : ℝ) = X₁ ^ (c₂ / 4) * X₁ ^ (-(c₂ / 4)) := h3.symm
        _ ≤ X₁ ^ (c₂ / 4) * X ^ (-(c₂ * Θ)) :=
          mul_le_mul_of_nonneg_left (h2.trans h1) hX₁c
    refine htriv.trans ?_
    calc X * (1 + Real.log (2 * X)) ≤ X * (2 * Real.log (2 * X) ^ 6) :=
          mul_le_mul_of_nonneg_left hlog6 hX0.le
      _ = 2 * X * Real.log (2 * X) ^ 6 * 1 := by ring
      _ ≤ 2 * X * Real.log (2 * X) ^ 6 * (X₁ ^ (c₂ / 4) * X ^ (-(c₂ * Θ))) :=
          mul_le_mul_of_nonneg_left hone (by positivity)
      _ = (2 * X₁ ^ (c₂ / 4)) * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by ring
      _ ≤ C * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hC]; linarith
      _ = C * X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ)) := by ring
  · -- large `X`: the dyadic blocks above `X^{1/2}`
    push Not at hXs
    set Y0 : ℝ := X ^ (1 / 2 : ℝ) with hY0
    have hY0Z : Z₁ ≤ Y0 := by
      have h := Real.rpow_le_rpow hX₁0.le hXs (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [hX₁, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show
        ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h
    have hY00 : 0 < Y0 := by linarith
    have hY0X : Y0 ≤ X := by
      rw [hY0]
      calc X ^ (1 / 2 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one X
    set d := cut.modulus with hd
    have : NeZero d := ⟨by have := cut.modulus_pos; omega⟩
    set a : ZMod d := (cut.residue : ZMod d) with ha
    set l := ⌈cut.lower⌉₊ with hl'
    set u := ⌊cut.upper⌋₊ with hu'
    set g : ℕ → ℂ := fun n => if (n : ZMod d) = a then
      (w.value n : ℂ) * mixedPhase P q Sz S θ α D n else 0 with hg
    have hsum : ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * mixedPhase P q Sz S θ α D n =
        ∑ n ∈ Icc l u, g n := by
      rw [cchar_cut_indices cut hl hu, sum_filter]
    have hIcc : ∀ n ∈ Icc l u, (n : ℝ) ≤ X := by
      intro n hn
      have h2 := (mem_Icc.mp hn).2
      have hu0 : 0 ≤ cut.upper := by
        by_contra hneg; push Not at hneg
        have h0 : u = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have h1 := (mem_Icc.mp hn).1
        have : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (by
          rw [hl']; exact (Nat.ceil_pos.mpr (by linarith)).ne')
        omega
      exact ((Nat.le_floor_iff hu0).mp h2).trans hu
    have hgb : ∀ n ∈ Icc l u, ‖g n‖ ≤ 1 + Real.log (2 * X) := by
      intro n hn
      have hlogn : 0 ≤ Real.log (2 * X) := by linarith
      rw [hg]; dsimp only
      split_ifs
      · rw [norm_mul, mixed_norm_phase, mul_one]
        exact cchar_weight_norm_le hX1 w n (by linarith [hIcc n hn])
      · simp; linarith
    rw [hsum, ← sum_filter_add_sum_filter_not (Icc l u) (fun n : ℕ => (n : ℝ) < Y0)]
    refine (norm_add_le _ _).trans ?_
    -- the initial range
    have hinit : ‖∑ n ∈ (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0), g n‖ ≤
        4 * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by
      refine (norm_sum_le _ _).trans ?_
      have hsub : (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0) ⊆ range (⌊Y0⌋₊ + 1) := by
        intro n hn
        rw [mem_range]
        have := Nat.le_floor (mem_filter.1 hn).2.le
        omega
      have hcard : (((Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0)).card : ℝ) ≤ Y0 + 1 := by
        have h1 := card_le_card hsub
        rw [card_range] at h1
        have h2 : ((⌊Y0⌋₊ + 1 : ℕ) : ℝ) ≤ Y0 + 1 := by
          push_cast; linarith [Nat.floor_le hY00.le]
        exact (by exact_mod_cast h1 : (_ : ℝ) ≤ ((⌊Y0⌋₊ + 1 : ℕ) : ℝ)).trans h2
      have hYX : Y0 ≤ X * X ^ (-(c₂ * Θ)) := by
        rw [hY0]
        calc X ^ (1 / 2 : ℝ) ≤ X ^ (1 - c₂ * Θ) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
          _ = X * X ^ (-(c₂ * Θ)) := by
              rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
      calc ∑ n ∈ (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0), ‖g n‖
          ≤ ∑ _n ∈ (Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0), (1 + Real.log (2 * X)) :=
            sum_le_sum fun n hn => hgb n (mem_filter.mp hn).1
        _ = (((Icc l u).filter (fun n : ℕ => (n : ℝ) < Y0)).card : ℝ) *
            (1 + Real.log (2 * X)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (Y0 + 1) * (2 * Real.log (2 * X) ^ 6) :=
            mul_le_mul hcard hlog6 (by linarith) (by linarith)
        _ ≤ (2 * Y0) * (2 * Real.log (2 * X) ^ 6) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * (Y0 * Real.log (2 * X) ^ 6) := by ring
        _ ≤ 4 * ((X * X ^ (-(c₂ * Θ))) * Real.log (2 * X) ^ 6) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYX hL6) (by norm_num)
        _ = 4 * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by ring
    -- the blocks
    set Nb := Nat.log 2 ⌊X / Y0⌋₊ + 1 with hNb
    have hmaps : ∀ n ∈ (Icc l u).filter (fun n : ℕ => ¬ (n : ℝ) < Y0),
        Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ ∈ range Nb := by
      intro n hn
      rw [mem_range, hNb, Nat.lt_succ_iff]
      refine Nat.log_mono_right (Nat.floor_le_floor ?_)
      exact div_le_div_of_nonneg_right (hIcc n (mem_filter.mp hn).1) hY00.le
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hblock : ∀ i ∈ range Nb,
        ‖∑ n ∈ ((Icc l u).filter (fun n : ℕ => ¬ (n : ℝ) < Y0)).filter
            (fun n : ℕ => Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ = i), g n‖ ≤
          K * (Y0 * 2 ^ i) * X ^ (-(c₂ * Θ)) * Real.log (2 * X) ^ 6 := by
      intro i hi
      rw [cchar_block_fiber hY00]
      set Z := Y0 * 2 ^ i with hZ
      have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      have hZY : Y0 ≤ Z := by rw [hZ]; nlinarith
      have hZX : Z ≤ X := cchar_block_le hY00 hY0X (by rw [mem_range] at hi; omega)
      have hZ₀ : Z₀ ≤ Z := (le_max_left _ _).trans (hY0Z.trans hZY)
      have hZ3 : 3 ≤ Z := hZ₁3.trans (hY0Z.trans hZY)
      have heq : ∑ n ∈ (ccharBlock Y0 l u i).indices, g n =
          progressionWeightedIntervalSum (mixedPhase P q Sz S θ α D) (ccharBlock Y0 l u i) w
            d a := by
        unfold progressionWeightedIntervalSum
        rw [hg, sum_filter]
      rw [heq]
      have hb := mixed_scale_bound hb0 hb1 hκ0 hκ1 hbb Z hZ₀ hZ3 θ α D hD (hdef θ α)
        (ccharBlock Y0 l u i) w d a
      refine hb.trans ?_
      have hZ0 : 0 < Z := by linarith
      have hpow : Z ^ (-(κ * Θ / 2)) ≤ X ^ (-(c₂ * Θ)) := by
        have h1 : Z ^ (-(κ * Θ / 2)) ≤ Y0 ^ (-(κ * Θ / 2)) :=
          Real.rpow_le_rpow_of_nonpos hY00 hZY (by nlinarith)
        have h2 : Y0 ^ (-(κ * Θ / 2)) = X ^ (-(c₂ * Θ)) := by
          rw [hY0, ← Real.rpow_mul hX0.le, hc₂]; congr 1; ring
        linarith
      have hlogZ : Real.log (2 * Z) ^ 6 ≤ Real.log (2 * X) ^ 6 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith))
          (Real.log_le_log (by linarith) (by linarith)) 6
      have hZc : 0 ≤ Z ^ (-(κ * Θ / 2)) := Real.rpow_nonneg hZ0.le _
      calc 204800 * max 1 Cb * Z * Z ^ (-(κ * Θ / 2)) * Real.log (2 * Z) ^ 6
          = K * Z * Z ^ (-(κ * Θ / 2)) * Real.log (2 * Z) ^ 6 := by rw [hK]
        _ ≤ K * Z * X ^ (-(c₂ * Θ)) * Real.log (2 * Z) ^ 6 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ K * Z * X ^ (-(c₂ * Θ)) * Real.log (2 * X) ^ 6 :=
            mul_le_mul_of_nonneg_left hlogZ (by positivity)
    have hblocks : ‖∑ i ∈ range Nb, ∑ n ∈ ((Icc l u).filter (fun n : ℕ => ¬ (n : ℝ) < Y0)).filter
          (fun n : ℕ => Nat.log 2 ⌊(n : ℝ) / Y0⌋₊ = i), g n‖ ≤
        2 * K * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum hblock).trans ?_)
      have hgeom := cchar_block_geom hY00 hY0X
      have : ∑ i ∈ range Nb, K * (Y0 * 2 ^ i) * X ^ (-(c₂ * Θ)) * Real.log (2 * X) ^ 6 =
          (∑ i ∈ range Nb, Y0 * 2 ^ i) * (K * X ^ (-(c₂ * Θ)) * Real.log (2 * X) ^ 6) := by
        rw [sum_mul]; refine sum_congr rfl fun i _ => by ring
      rw [this]
      calc (∑ i ∈ range Nb, Y0 * 2 ^ i) * (K * X ^ (-(c₂ * Θ)) * Real.log (2 * X) ^ 6)
          ≤ (2 * X) * (K * X ^ (-(c₂ * Θ)) * Real.log (2 * X) ^ 6) :=
            mul_le_mul_of_nonneg_right hgeom (by positivity)
        _ = 2 * K * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by ring
    have hpos : 0 ≤ X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ)) := by positivity
    calc _ ≤ 4 * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) +
          2 * K * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := add_le_add hinit hblocks
      _ ≤ C * (X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ))) := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hpos
          rw [hC]; linarith
      _ = C * X * Real.log (2 * X) ^ 6 * X ^ (-(c₂ * Θ)) := by ring

/-- Paper: `cllt:jointtree`, paragraph "Arithmetic transfer" (`MixedTransferStatement`): box
bounds with twist degree `d₀ + 1` give eq. `cllt:jointbound` for every defect `0 ≤ D_* ≤ 1/2`,
all five weights, intervals `I ⊂ [1, X]` and progressions. No hypothesis. -/
theorem mixedTransfer_holds : MixedTransferStatement := by
  intro P _ _ _ r q _ Sz S d₀ defect hdef bexp κ Cb Z₀ hb0 hb1 hκ0 hbb
  have hbb' := mixedBoxBounds_mono (κ' := min κ 1) (Cb' := max Cb 0) (Z₀' := max Z₀ 1) hbb
    (le_max_left _ _) (le_max_right _ _) (min_le_left _ _) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨c₂, hc₂, C, hC, hbd⟩ := mixed_bound_of_box hdef hb0 (by linarith) (lt_min hκ0 one_pos)
    (min_le_right _ _) hbb'
  refine ⟨c₂, hc₂, C, hC, fun X hX w cut hl hu θ α D hD => (hbd X hX w cut hl hu θ α D hD).trans
    (le_of_eq ?_)⟩
  have hX0 : 0 < X := by linarith
  rw [Real.rpow_def_of_pos hX0]
  congr 2
  ring

end GelfondSarnak.LocalLaws
