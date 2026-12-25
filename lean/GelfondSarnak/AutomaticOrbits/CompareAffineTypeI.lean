import GelfondSarnak.AutomaticOrbits.CompareAffineSetup

/-!
# The Type-I model family in degree one

Paper, §`b:affine-models`: "In Type I choose `L ∈ [X^{1/4}, 2X^{1/4})` below … The normalized
translation cost `L(Z + T)/Y` has a fixed power saving. The data mass is `1/Y` per retained
origin and is not renormalized. … For the remaining tests vary `v = L`, `a₀ = α m₁` in Type I …
Thus a Type-I choice of `L` exists for every multiplier."

`cmp_affine_typeI_family` gives `CmpTypeIModelFamily` for the one-group template of the
rescaled affine parameters, with `b = 10⁻⁵`, `τ_I = 10⁻³`, scale `X^{τ_I/λ}` and error
`8 X^{-1/2}`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Polynomial Transfer Targets Parameters Local Filter PisotNumeration

/-- The elementary bound `2αX + |β| + X^{B₀} < X^{B₀ + 2}` for `X ≥ 2α + |β| + 2`. -/
theorem cmp_affine_input_lt {X alpha beta B₀ : ℝ} (hX1 : 1 ≤ X) (halpha : 0 < alpha)
    (hB₀ : 0 ≤ B₀) (hXK : 2 * alpha + |beta| + 2 ≤ X) :
    2 * alpha * X + |beta| + X ^ B₀ < X ^ (B₀ + 2) := by
  have hXpos : 0 < X := by linarith
  have hXB : 1 ≤ X ^ B₀ := Real.one_le_rpow hX1 hB₀
  have hpow : X ^ (B₀ + 2) = X ^ B₀ * X ^ 2 := by
    rw [Real.rpow_add hXpos]
    norm_cast
  rw [hpow]
  have hb := abs_nonneg beta
  nlinarith [mul_nonneg (sub_nonneg.mpr hXB) (by nlinarith : (0 : ℝ) ≤ X ^ 2 - 1),
    mul_nonneg hb (sub_nonneg.mpr hX1)]

/-- Paper: §`b:affine-models`, Type I. The Type-I model family of the comparison in degree
one: the one-group template of the rescaled affine parameters, with the selected base as
reference base, cutoff exponent `b = 10⁻⁵`. -/
theorem cmp_affine_typeI_family {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
    (hind : MulIndependentBases q) (sel : Fin t) (P : Polynomial ℚ) (hdeg : P.natDegree = 1)
    (hlc : 0 < P.leadingCoeff) (B₀ : ℝ) (hB₀ : 0 < B₀) (k : ℕ) :
    ∃ (fixed : LocalFixed (globalLocalShape (cmpGlobalData q hq hind sel k) 1 1 le_rfl
        (Or.inl rfl)))
      (scalePower errorConstant errorPower X₀ : ℝ),
      0 < scalePower ∧ 0 ≤ errorConstant ∧ 0 < errorPower ∧
      fixed.retained = {fixed.reference} ∧ fixed.reference.2.1 = sel ∧
      CmpTypeIModelFamily ⟨_, fixed⟩ (fun a => a) P B₀ k cmpAffineC scalePower errorConstant
        errorPower X₀ := by
  let data := cmpGlobalData q hq hind sel k
  let shape := globalLocalShape data 1 1 le_rfl (Or.inl rfl)
  have hs : shape.degree = 1 := rfl
  have hpositions : ∀ a, shape.positionCount a = 1 := fun _ => rfl
  let w := cmpAffineWindow B₀
  have hw : 11 < w := cmpAffineWindow_gt hB₀.le
  have hA : 0 < P.leadingCoeff.num := Rat.num_pos.mpr hlc
  have hB : 1 ≤ P.leadingCoeff.den := P.leadingCoeff.den_pos
  obtain ⟨ε₀, lam, hlam, hε₀, hε₀small, hlamEq, hev⟩ :=
    cmp_affine_setup (shape := shape) sel (cmp_shape_independent hind) hw hA hB
  let fixed₁ := cmpAffineFixed shape sel w hw lam hlam
  let alpha : ℝ := (P.leadingCoeff : ℝ)
  have halpha : 0 < alpha := Rat.cast_pos.mpr hlc
  have halphaEq : alpha = (P.leadingCoeff.num : ℝ) / (P.leadingCoeff.den : ℝ) := Rat.cast_def _
  let β₀ : ℝ := (P.coeff 0 : ℝ)
  let τ : ℝ := 1 / 1000
  have hτ : 0 < τ := by norm_num
  have hlampos : 0 < lam := by linarith
  let K : ℝ := 2 * alpha + |β₀| + 2
  have hN_tend : Tendsto (fun X : ℝ => X ^ τ) atTop atTop := tendsto_rpow_atTop hτ
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((hN_tend.eventually hev).and
    ((eventually_ge_atTop (16 : ℝ)).and ((eventually_ge_atTop K).and
      (((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 20 by norm_num)).eventually
        (eventually_ge_atTop 2)).and
        ((tendsto_rpow_atTop (show 0 < τ * lam⁻¹ by positivity)).eventually
          (eventually_ge_atTop 2))))))
  refine ⟨fixed₁, τ * lam⁻¹, 8, 1 / 2, X₀, by positivity, by norm_num, by norm_num, rfl, rfl, ?_⟩
  intro X hX m hm hmc b hb Q hQ A L hint
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = X ^ τ := ⟨_, rfl⟩
  have hXX := hX₀ X hX
  beta_reduce at hXX
  rw [← hNdef] at hXX
  obtain ⟨⟨hN1, grid, hQub, _, hQa2, hbadProp⟩, hX16, hXK, hX320, hXscale⟩ := hXX
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- the multiplier is below `N^{1/10}`
  have hmX : (m : ℝ) ≤ X ^ (2 * cmpAffineC) := by
    rw [mul_comm, Real.rpow_mul hXpos.le]
    simpa only [Real.rpow_two] using hmc
  have hm_r : (m : ℝ) ≤ N ^ (1 / 10 : ℝ) := by
    rw [hNdef, ← Real.rpow_mul hXpos.le]
    exact hmX.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num [cmpAffineC, τ]))
  -- the dilation parameter `L_d ∈ [W, 2W)`, `W = ⌊X^{1/4}⌋`
  let W : ℕ := Nat.floor (X ^ (1 / 4 : ℝ))
  have hX14 : 2 ≤ X ^ (1 / 4 : ℝ) := hX320.trans
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hW_lb : X ^ (1 / 4 : ℝ) / 2 ≤ (W : ℝ) := by
    have := Nat.lt_floor_add_one (X ^ (1 / 4 : ℝ))
    linarith
  have hW_ub : (W : ℝ) ≤ X ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hW1 : 1 ≤ W := by
    have : (1 : ℝ) ≤ W := by linarith
    exact_mod_cast this
  have hWlb : N ^ (100 : ℝ) ≤ (W : ℝ) := by
    calc N ^ (100 : ℝ) = X ^ (1 / 10 : ℝ) := by
          rw [hNdef, ← Real.rpow_mul hXpos.le]
          norm_num [τ]
      _ = X ^ (1 / 10 : ℝ) * 2 / 2 := by ring
      _ ≤ X ^ (1 / 10 : ℝ) * X ^ (3 / 20 : ℝ) / 2 := by gcongr
      _ = X ^ (1 / 4 : ℝ) / 2 := by
          rw [← Real.rpow_add hXpos]
          norm_num
      _ ≤ (W : ℝ) := hW_lb
  have hprop := hbadProp m hm hm_r (fun _ => 1) W W hW1 hWlb
  set Qr : ℕ := localRadix (rationalAffineLocalFixed shape sel w hw) ε₀ N
  have hQ2 : 2 ≤ Qr := by
    have h := hQa2 (rationalAffineLocalFixed shape sel w hw).reference.2.1
    rwa [Drawing.localBaseRadix_reference] at h
  have hQ_inv_lt1 : ((Qr : ℝ))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < Qr by omega))
  have hexL : ∃ Ld ∈ Finset.Ico W (W + W),
      ¬ rationalAffineBadParam (shape := shape) sel w hw grid P.leadingCoeff.num P.leadingCoeff.den m
        (fun _ => 1) Ld := by
    by_contra hnone
    push Not at hnone
    have hfull : (Finset.Ico W (W + W)).filter (fun v =>
        rationalAffineBadParam (shape := shape) sel w hw grid P.leadingCoeff.num P.leadingCoeff.den m
          (fun _ => 1) v) = Finset.Ico W (W + W) :=
      Finset.filter_eq_self.mpr hnone
    rw [hfull, Nat.card_Ico, show W + W - W = W by omega,
      div_self (by exact_mod_cast (show W ≠ 0 by omega))] at hprop
    linarith
  obtain ⟨Ld, hLdmem, hLdgood⟩ := hexL
  have hLd1 : 1 ≤ Ld := by have := (Finset.mem_Ico.mp hLdmem).1; omega
  have hLd_ub : (Ld : ℝ) ≤ 2 * X ^ (1 / 4 : ℝ) := by
    have hLt : Ld < W + W := (Finset.mem_Ico.mp hLdmem).2
    have hLt' : (Ld : ℝ) < ((W + W : ℕ) : ℝ) := Nat.cast_lt.mpr hLt
    push_cast at hLt'
    linarith
  -- normalization `Y = X/m`
  set Y : ℝ := X / (m : ℝ) with hYdef
  have hY : 0 < Y := div_pos hXpos hmR
  have hmX1 : (m : ℝ) ≤ X := hmX.trans (by
    calc X ^ (2 * cmpAffineC) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num [cmpAffineC])
      _ = X := Real.rpow_one X)
  have hY1 : 1 ≤ Y := by
    rw [hYdef, le_div_iff₀ hmR, one_mul]
    exact hmX1
  have hL : (L : ℝ) ≤ 6 * Y := by
    rcases Nat.eq_zero_or_pos L with hL0 | hL0
    · rw [hL0, Nat.cast_zero]
      positivity
    · have h0 := (hint 0 (Finset.mem_range.mpr hL0)).1
      have h1 := (hint (L - 1) (Finset.mem_range.mpr (by omega))).2
      push_cast at h0 h1
      have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at h1
      linarith
  -- the scale
  have hNscale : N ^ lam⁻¹ = X ^ (τ * lam⁻¹) := by
    rw [hNdef, ← Real.rpow_mul hXpos.le]
  have hN'2 : 2 ≤ N ^ lam⁻¹ := by rw [hNscale]; exact hXscale
  have hscale : X ^ (τ * lam⁻¹) ≤ N ^ lam⁻¹ := hNscale.ge
  -- lengths and the error
  obtain ⟨hZ, hT⟩ := cmp_affine_lengths_le hs sel hw hlam hlamEq hN1 hε₀small hQub
  have hN2 : N ^ 2 = X ^ (1 / 500 : ℝ) := by
    rw [hNdef, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num [τ]
  have herror : 2 * ((Ld * (localOuterLength (N ^ lam⁻¹) +
      localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹)) : ℕ) : ℝ) / Y ≤
      8 * X ^ (-(1 / 2 : ℝ)) := by
    push_cast
    have hsum : (localOuterLength (N ^ lam⁻¹) : ℝ) +
        (localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ) ≤
        2 * X ^ (1 / 500 : ℝ) := by
      rw [← hN2]
      linarith
    have hm' : (m : ℝ) ≤ X ^ (1 / 50000 : ℝ) := by
      have : X ^ (2 * cmpAffineC) = X ^ (1 / 50000 : ℝ) := by norm_num [cmpAffineC]
      rw [← this]
      exact hmX
    calc 2 * ((Ld : ℝ) * ((localOuterLength (N ^ lam⁻¹) : ℝ) +
          (localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ))) / Y
        = 2 * ((Ld : ℝ) * ((localOuterLength (N ^ lam⁻¹) : ℝ) +
          (localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ))) * (m : ℝ) / X := by
          rw [hYdef]
          field_simp
      _ ≤ 2 * ((2 * X ^ (1 / 4 : ℝ)) * (2 * X ^ (1 / 500 : ℝ))) * X ^ (1 / 50000 : ℝ) / X := by
          gcongr
      _ = 8 * (X ^ (1 / 4 : ℝ) * X ^ (1 / 500 : ℝ) * X ^ (1 / 50000 : ℝ) / X) := by ring
      _ = 8 * X ^ ((1 / 4 : ℝ) + 1 / 500 + 1 / 50000 - 1) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, Real.rpow_sub_one hXpos.ne']
      _ ≤ 8 * X ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
            (by norm_num)
  -- the inputs, the twist and the model
  have hinput : ∀ (label : LocalLabel shape) (n : ℤ),
      cmpLabelInput (fun a => a) P (fun _ => m) b label n =
        alpha * (((fun _ => m) label.1 : ℕ) : ℝ) * (n : ℝ) + (β₀ + ((b label.2.1 : ℤ) : ℝ)) := by
    intro label n
    simp only [cmpLabelInput, cmp_affine_eval P hdeg, alpha, β₀]
    ring
  let twistAt : ℤ → Polynomial ℝ := fun n =>
    Q.comp (C (((m * Ld : ℕ) : ℝ)) * Polynomial.X + C ((m : ℝ) * (n : ℝ)))
  have htwistDeg : ∀ n, (twistAt n).natDegree ≤ shape.twistDegree := by
    intro n
    have hlin : (C (((m * Ld : ℕ) : ℝ)) * Polynomial.X + C ((m : ℝ) * (n : ℝ))).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
        (by rw [natDegree_C]; omega))
    refine natDegree_comp_le.trans ((Nat.mul_le_mul hQ hlin).trans ?_)
    change k * 1 ≤ max k 1
    omega
  have htwistEval : ∀ (n : ℤ) (x t : ℕ),
      (twistAt n).eval ((x : ℝ) + (t : ℝ)) =
        (fun n : ℤ => Q.eval ((m : ℝ) * (n : ℝ))) (n + ((Ld * (x + t) : ℕ) : ℤ)) := by
    intro n x t
    simp only [twistAt, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    congr 1
    push_cast
    ring
  have hlead : ∀ g : Fin shape.groups, alpha * (((fun _ => m) g : ℕ) : ℝ) * (Ld : ℝ) =
      (P.leadingCoeff.num : ℝ) / (P.leadingCoeff.den : ℝ) *
        (if g = (rationalAffineLocalFixed shape sel w hw).reference.1 then
          ((m : ℝ) * (Ld : ℝ)) else (((fun _ => 1) g : ℕ) : ℝ)) := by
    intro g
    rw [ite_eq_left (Subsingleton.elim (α := Fin 1) _ _), ← halphaEq]
    ring
  obtain ⟨model, hmodelScale⟩ := cmp_affine_model hs hpositions sel hw hlam hlamEq hN1 hN'2 grid
    hLdgood alpha halpha (fun _ => m) (fun _ => hm) Ld hLd1 hlead
    (fun a => β₀ + ((b a : ℤ) : ℝ)) (cmpLabelInput (fun a => a) P (fun _ => m) b) hinput
    twistAt htwistDeg (fun n : ℤ => Q.eval ((m : ℝ) * (n : ℝ))) htwistEval hscale A L hY hL
    herror
  refine ⟨model, ?_⟩
  -- truncation on the interval
  intro n hn label
  rw [hmodelScale]
  have hrange := cmp_affine_upper_range hs sel hw hlam hlamEq hN1 hQa2 label.2.1
  have hNw : X ^ (B₀ + 2) ≤ N ^ w := by
    rw [hNdef, ← Real.rpow_mul hXpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by
      simp only [τ, w, cmpAffineWindow]
      nlinarith)
  have hval : cmpLabelInput (fun a => a) P (fun _ => m) b label (A + (n : ℤ)) < N ^ w := by
    rw [hinput]
    have hAn := (hint n hn).2
    have hmA : (m : ℝ) * (((A + (n : ℤ) : ℤ) : ℝ)) ≤ 2 * X := by
      have := mul_le_mul_of_nonneg_left hAn hmR.le
      rw [show (m : ℝ) * (2 * (X / (m : ℝ))) = 2 * X by field_simp] at this
      exact this
    have hb' : ((b label.2.1 : ℤ) : ℝ) ≤ X ^ B₀ := (le_abs_self _).trans (hb label.2.1)
    have hβ : β₀ ≤ |β₀| := le_abs_self _
    have hlt := cmp_affine_input_lt hX1 halpha hB₀.le hXK
    have h2 : alpha * (((fun _ => m) label.1 : ℕ) : ℝ) * (((A + (n : ℤ) : ℤ) : ℝ)) ≤
        2 * alpha * X := by
      calc alpha * (((fun _ => m) label.1 : ℕ) : ℝ) * (((A + (n : ℤ) : ℤ) : ℝ))
          = alpha * ((m : ℝ) * (((A + (n : ℤ) : ℤ) : ℝ))) := by ring
        _ ≤ alpha * (2 * X) := mul_le_mul_of_nonneg_left hmA halpha.le
        _ = 2 * alpha * X := by ring
    linarith
  have hcast : (((localBaseRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) label.2.1 : ℤ) ^
        localUpperHeight fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) label.2.1 : ℤ) : ℝ) =
      (localBaseRadix fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) label.2.1 : ℝ) ^
        localUpperHeight fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) label.2.1 := by
    rw [Int.cast_pow, Int.cast_natCast]
  apply Int.floor_lt.mpr
  rw [hcast]
  exact hval.trans_le hrange

end GelfondSarnak.AutomaticOrbits
