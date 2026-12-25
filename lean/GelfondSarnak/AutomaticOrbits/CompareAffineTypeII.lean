import GelfondSarnak.AutomaticOrbits.CompareAffineTypeI

/-!
# The Type-II model family in degree one

Paper, §`b:affine-models`: "in Type II set `L = 1`. … For the remaining tests vary … `v = m_g`,
`a₀ = α` in Type II, keeping `m₁` fixed. … Type II excludes only `O(M² Q⁻¹)` pairs. All four
tests hold everywhere on the resulting data."

`cmp_affine_typeII_family` gives `CmpTypeIIModelFamily` for the two-group template of the
rescaled affine parameters, with `b = 10⁻⁵`, `τ_{II} = 10⁻⁸`, `N = Y^{τ_{II}}`, scale
`N^{1/λ}`; the bad pairs are those for which `v = m₂` fails a test, at most `M² X^{-ρ}`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Polynomial Transfer Targets Parameters Local Filter PisotNumeration

/-- Paper: §`b:affine-models`, Type II. The Type-II model family of the comparison in degree
one: the two-group template of the rescaled affine parameters, with the selected base as
reference base, cutoff exponent `b = 10⁻⁵`. -/
theorem cmp_affine_typeII_family {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
    (hind : MulIndependentBases q) (sel : Fin t) (P : Polynomial ℚ) (hdeg : P.natDegree = 1)
    (hlc : 0 < P.leadingCoeff) (B₀ : ℝ) (hB₀ : 0 < B₀) (k : ℕ) :
    ∃ (fixed : LocalFixed (globalLocalShape (cmpGlobalData q hq hind sel k) 1 2 le_rfl
        (Or.inr rfl)))
      (scalePower errorConstant errorPower D ρ X₀ : ℝ),
      0 < scalePower ∧ 0 ≤ errorConstant ∧ 0 < errorPower ∧ 0 ≤ D ∧ 0 < ρ ∧
      fixed.retained = {fixed.reference} ∧ fixed.reference.2.1 = sel ∧
      CmpTypeIIModelFamily ⟨_, fixed⟩ (fun g => g) (fun a => a) P B₀ k cmpAffineC scalePower
        errorConstant errorPower D ρ X₀ := by
  let data := cmpGlobalData q hq hind sel k
  let shape := globalLocalShape data 1 2 le_rfl (Or.inr rfl)
  have hs : shape.degree = 1 := rfl
  have hpositions : ∀ a, shape.positionCount a = 1 := fun _ => rfl
  let w := cmpAffineWindow B₀
  have hw : 11 < w := cmpAffineWindow_gt hB₀.le
  have hA : 0 < P.leadingCoeff.num := Rat.num_pos.mpr hlc
  have hB : 1 ≤ P.leadingCoeff.den := P.leadingCoeff.den_pos
  obtain ⟨ε₀, lam, hlam, hε₀, hε₀small, hlamEq, hev⟩ :=
    cmp_affine_setup (shape := shape) sel (cmp_shape_independent hind) hw hA hB
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  let fixed₁ := cmpAffineFixed shape sel w hw lam hlam
  let alpha : ℝ := (P.leadingCoeff : ℝ)
  have halpha : 0 < alpha := Rat.cast_pos.mpr hlc
  have halphaEq : alpha = (P.leadingCoeff.num : ℝ) / (P.leadingCoeff.den : ℝ) := Rat.cast_def _
  let β₀ : ℝ := (P.coeff 0 : ℝ)
  let τ : ℝ := 1 / 100000000
  have hτ : 0 < τ := by norm_num
  have hlampos : 0 < lam := by linarith
  let c : ℝ := cmpAffineC
  have hc : 0 < c := by norm_num [c, cmpAffineC]
  let K : ℝ := 2 * (4 * alpha) + |β₀| + 2
  let sp : ℝ := c / 2 * τ * lam⁻¹
  have hsp : 0 < sp := by positivity
  let errP : ℝ := c / 2 * (1 - 2 * τ)
  have herrP : 0 < errP := by norm_num [errP, c, cmpAffineC, τ]
  let ρ : ℝ := c / 2 * τ * (ε₀ / 2)
  have hρ : 0 < ρ := by positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (16 : ℝ)).and
    ((eventually_ge_atTop K).and
      (((tendsto_rpow_atTop (show 0 < c / 2 by positivity)).eventually
        (eventually_ge_atTop 2)).and
      (((tendsto_rpow_atTop (show 0 < c / 2 * τ by positivity)).eventually
        (eventually_ge_atTop N₁)).and
        ((tendsto_rpow_atTop hsp).eventually (eventually_ge_atTop 2))))))
  refine ⟨fixed₁, sp, 4, errP, 1, ρ, X₀, hsp, by norm_num, herrP, by norm_num, hρ, rfl, rfl, ?_⟩
  intro X hX b hb Mb Y hMb hY hMbc hYc hlow hup
  obtain ⟨hX16, hXK, hXc2, hXN₁, hXsp⟩ := hX₀ X hX
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hYR1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hMbR : (0 : ℝ) < Mb := by exact_mod_cast hMb
  -- `X^{c/2} ≤ X^c / 2`
  have hXcc : X ^ (c / 2) ≤ X ^ c / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc X ^ (c / 2) * 2 ≤ X ^ (c / 2) * X ^ (c / 2) :=
          mul_le_mul_of_nonneg_left hXc2 (by positivity)
      _ = X ^ c := by rw [← Real.rpow_add hXpos]; congr 1; ring
  have hYlow : X ^ (c / 2) ≤ (Y : ℝ) := hXcc.trans hYc.le
  have hMblow : X ^ (c / 2) ≤ (Mb : ℝ) := hXcc.trans hMbc.le
  have hY2X : (Y : ℝ) < 2 * X := by
    have hMb1 : (1 : ℝ) ≤ Mb := by exact_mod_cast hMb
    nlinarith
  -- the paper's scale `N = Y^{τ_{II}}`
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (Y : ℝ) ^ τ := ⟨_, rfl⟩
  have hNlow : X ^ (c / 2 * τ) ≤ N := by
    rw [hNdef, Real.rpow_mul hXpos.le]
    exact Real.rpow_le_rpow (by positivity) hYlow hτ.le
  obtain ⟨hN1, grid, hQub, hQlb, hQa2, hbadProp⟩ := hN₁ N (hXN₁.trans hNlow)
  have hN0 : 0 < N := by linarith
  set Qr : ℕ := localRadix (rationalAffineLocalFixed shape sel w hw) ε₀ N
  have hMbN : N ^ (100 : ℝ) ≤ (Mb : ℝ) := by
    calc N ^ (100 : ℝ) = (Y : ℝ) ^ (100 * τ) := by
          rw [hNdef, ← Real.rpow_mul hYR.le]
          ring_nf
      _ ≤ (X ^ (2 : ℝ)) ^ (100 * τ) := by
          apply Real.rpow_le_rpow hYR.le _ (by positivity)
          have : 2 * X ≤ X ^ (2 : ℝ) := by
            rw [Real.rpow_two]
            nlinarith
          linarith
      _ = X ^ (2 * (100 * τ)) := by rw [← Real.rpow_mul hXpos.le]
      _ ≤ X ^ (c / 2) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num [c, cmpAffineC, τ])
      _ ≤ (Mb : ℝ) := hMblow
  -- the bad pairs
  let bad : Finset (ℕ × ℕ) :=
    ((Finset.Ico Mb (2 * Mb)) ×ˢ (Finset.Ico Mb (2 * Mb))).filter fun p =>
      rationalAffineBadParam (shape := shape) sel w hw grid P.leadingCoeff.num
        P.leadingCoeff.den 1 (fun _ => p.1) p.2
  refine ⟨bad, ?_, ?_⟩
  · have hQ_lb : X ^ ρ ≤ (Qr : ℝ) := by
      calc X ^ ρ = (X ^ (c / 2 * τ)) ^ (ε₀ / 2) := by
            rw [← Real.rpow_mul hXpos.le]
          _ ≤ N ^ (ε₀ / 2) := Real.rpow_le_rpow (by positivity) hNlow (by positivity)
          _ ≤ (Qr : ℝ) := hQlb
    have hQ_inv : ((Qr : ℝ))⁻¹ ≤ X ^ (-ρ) := by
      rw [Real.rpow_neg hXpos.le]
      exact inv_anti₀ (by positivity) hQ_lb
    have hrow (m1 : ℕ) : (((Finset.Ico Mb (Mb + Mb)).filter fun m2 =>
        rationalAffineBadParam (shape := shape) sel w hw grid P.leadingCoeff.num
          P.leadingCoeff.den 1 (fun _ => m1) m2).card : ℝ) ≤ (Mb : ℝ) * ((Qr : ℝ))⁻¹ := by
      have hp := hbadProp 1 le_rfl
        (by simpa using Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 1 / 10))
        (fun _ => m1) Mb Mb hMb hMbN
      have := (div_le_iff₀ hMbR).mp hp
      linarith
    have hsum_eq : (bad.card : ℝ) = ∑ m1 ∈ Finset.Ico Mb (2 * Mb),
        (((Finset.Ico Mb (Mb + Mb)).filter fun m2 =>
          rationalAffineBadParam (shape := shape) sel w hw grid P.leadingCoeff.num
            P.leadingCoeff.den 1 (fun _ => m1) m2).card : ℝ) := by
      have heq_nat : bad.card = ∑ m1 ∈ Finset.Ico Mb (2 * Mb),
          ((Finset.Ico Mb (Mb + Mb)).filter fun m2 =>
            rationalAffineBadParam (shape := shape) sel w hw grid P.leadingCoeff.num
              P.leadingCoeff.den 1 (fun _ => m1) m2).card := by
        simp only [bad, Finset.card_filter, Finset.sum_product, two_mul]
      exact_mod_cast heq_nat
    rw [hsum_eq]
    calc _ ≤ ∑ _m1 ∈ Finset.Ico Mb (2 * Mb), (Mb : ℝ) * ((Qr : ℝ))⁻¹ :=
          Finset.sum_le_sum fun m1 _ => hrow m1
      _ = (Mb : ℝ) * ((Mb : ℝ) * ((Qr : ℝ))⁻¹) := by
          simp [Nat.card_Ico, show 2 * Mb - Mb = Mb by omega]
      _ ≤ (Mb : ℝ) * ((Mb : ℝ) * X ^ (-ρ)) := by gcongr
      _ = 1 * (Mb : ℝ) ^ 2 * X ^ (-ρ) := by ring
  · intro m₁ hm₁ m₂ hm₂ hgood Q hQ A L hint
    have hnotBad : ¬ rationalAffineBadParam (shape := shape) sel w hw grid P.leadingCoeff.num
        P.leadingCoeff.den 1 (fun _ => m₁) m₂ := fun hbad' =>
      hgood (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁, hm₂⟩, hbad'⟩)
    have hm₁1 : 1 ≤ m₁ := by have := (Finset.mem_Ico.mp hm₁).1; omega
    have hm₂1 : 1 ≤ m₂ := by have := (Finset.mem_Ico.mp hm₂).1; omega
    let mult : Fin 2 → ℕ := fun g => twoGroupMultiplier m₁ m₂ ((fun g => g) g)
    have hmult : ∀ g, 1 ≤ mult g := by
      intro g
      simp only [mult, twoGroupMultiplier]
      split_ifs <;> assumption
    have hmult_lt : ∀ g, (mult g : ℝ) ≤ 2 * Mb := by
      intro g
      have h1 := (Finset.mem_Ico.mp hm₁).2
      have h2 := (Finset.mem_Ico.mp hm₂).2
      have : mult g ≤ 2 * Mb := by
        simp only [mult, twoGroupMultiplier]
        split_ifs <;> omega
      exact_mod_cast this
    have href : (rationalAffineLocalFixed shape sel w hw).reference.1 = (1 : Fin 2) := rfl
    have hlead : ∀ g : Fin shape.groups, alpha * (mult g : ℝ) * ((1 : ℕ) : ℝ) =
        (P.leadingCoeff.num : ℝ) / (P.leadingCoeff.den : ℝ) *
          (if g = (rationalAffineLocalFixed shape sel w hw).reference.1 then
            (((1 : ℕ) : ℝ) * (m₂ : ℝ)) else (((fun _ => m₁) g : ℕ) : ℝ)) := by
      intro g
      rw [href, ← halphaEq]
      fin_cases g <;> simp [mult, twoGroupMultiplier]
    -- the normalization and the interval
    have hL : (L : ℝ) ≤ 6 * (Y : ℝ) := by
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
    have hNscale : X ^ sp ≤ N ^ lam⁻¹ := by
      calc X ^ sp = (X ^ (c / 2 * τ)) ^ lam⁻¹ := by rw [← Real.rpow_mul hXpos.le]
        _ ≤ N ^ lam⁻¹ := Real.rpow_le_rpow (by positivity) hNlow (by positivity)
    have hN'2 : 2 ≤ N ^ lam⁻¹ := hXsp.trans hNscale
    -- lengths and the error
    obtain ⟨hZ, hT⟩ := cmp_affine_lengths_le hs sel hw hlam hlamEq hN1 hε₀small hQub
    have herror : 2 * ((1 * (localOuterLength (N ^ lam⁻¹) +
        localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹)) : ℕ) : ℝ) / (Y : ℝ) ≤
        4 * X ^ (-errP) := by
      push_cast
      have hN2 : N ^ 2 = (Y : ℝ) ^ (2 * τ) := by
        rw [hNdef, ← Real.rpow_natCast, ← Real.rpow_mul hYR.le]
        norm_num
      have hsum : (localOuterLength (N ^ lam⁻¹) : ℝ) +
          (localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ) ≤
          2 * (Y : ℝ) ^ (2 * τ) := by
        rw [← hN2]
        linarith
      calc 2 * (1 * ((localOuterLength (N ^ lam⁻¹) : ℝ) +
            (localInnerLength fixed₁ (localEpsilon fixed₁) (N ^ lam⁻¹) : ℝ))) / (Y : ℝ)
          ≤ 2 * (1 * (2 * (Y : ℝ) ^ (2 * τ))) / (Y : ℝ) := by gcongr
        _ = 4 * (Y : ℝ) ^ (2 * τ - 1) := by
            rw [Real.rpow_sub_one hYR.ne']
            ring
        _ ≤ 4 * (X ^ (c / 2)) ^ (2 * τ - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hYlow
              (by norm_num [τ])) (by norm_num)
        _ = 4 * X ^ (-errP) := by
            rw [← Real.rpow_mul hXpos.le]
            have he : c / 2 * (2 * τ - 1) = -errP := by
              simp only [errP]
              ring
            rw [he]
    -- the inputs, the twist and the model
    have hinput : ∀ (label : LocalLabel shape) (n : ℤ),
        cmpLabelInput (fun a => a) P (fun g => twoGroupMultiplier m₁ m₂ ((fun g => g) g)) b
          label n =
          alpha * (mult label.1 : ℝ) * (n : ℝ) + (β₀ + ((b label.2.1 : ℤ) : ℝ)) := by
      intro label n
      simp only [cmpLabelInput, cmp_affine_eval P hdeg, alpha, β₀, mult]
      ring
    let twistAt : ℤ → Polynomial ℝ := fun n =>
      Q.comp (C ((m₁ : ℝ)) * Polynomial.X + C ((m₁ : ℝ) * (n : ℝ))) -
        Q.comp (C ((m₂ : ℝ)) * Polynomial.X + C ((m₂ : ℝ) * (n : ℝ)))
    have htwistDeg : ∀ n, (twistAt n).natDegree ≤ shape.twistDegree := by
      intro n
      have hlin (m : ℕ) : (C ((m : ℝ)) * Polynomial.X + C ((m : ℝ) * (n : ℝ))).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
          (by rw [natDegree_C]; omega))
      have hcomp (m : ℕ) :
          (Q.comp (C ((m : ℝ)) * Polynomial.X + C ((m : ℝ) * (n : ℝ)))).natDegree ≤ k :=
        natDegree_comp_le.trans ((Nat.mul_le_mul hQ (hlin m)).trans (by omega))
      refine (natDegree_sub_le _ _).trans ((max_le (hcomp m₁) (hcomp m₂)).trans ?_)
      change k ≤ max k 1
      omega
    have htwistEval : ∀ (n : ℤ) (x t : ℕ),
        (twistAt n).eval ((x : ℝ) + (t : ℝ)) =
          (fun n : ℤ => Q.eval ((m₁ : ℝ) * (n : ℝ)) - Q.eval ((m₂ : ℝ) * (n : ℝ)))
            (n + ((1 * (x + t) : ℕ) : ℤ)) := by
      intro n x t
      simp only [twistAt, eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X]
      push_cast
      ring_nf
    obtain ⟨model, hmodelScale⟩ := cmp_affine_model hs hpositions sel hw hlam hlamEq hN1 hN'2
      grid hnotBad alpha halpha mult hmult 1 le_rfl hlead
      (fun a => β₀ + ((b a : ℤ) : ℝ))
      (cmpLabelInput (fun a => a) P (fun g => twoGroupMultiplier m₁ m₂ ((fun g => g) g)) b)
      hinput twistAt htwistDeg
      (fun n : ℤ => Q.eval ((m₁ : ℝ) * (n : ℝ)) - Q.eval ((m₂ : ℝ) * (n : ℝ))) htwistEval
      hNscale A L hYR hL herror
    refine ⟨model, ?_⟩
    -- truncation on the interval
    intro n hn label
    rw [hmodelScale]
    have hrange := cmp_affine_upper_range hs sel hw hlam hlamEq hN1 hQa2 label.2.1
    have hNw : X ^ (B₀ + 2) ≤ N ^ w := by
      calc X ^ (B₀ + 2) ≤ X ^ (c / 2 * τ * w) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by
              simp only [c, τ, w, cmpAffineWindow, cmpAffineC]
              norm_num
              linarith)
        _ = (X ^ (c / 2 * τ)) ^ w := by rw [← Real.rpow_mul hXpos.le]
        _ ≤ N ^ w := Real.rpow_le_rpow (by positivity) hNlow (by linarith)
    have hval : cmpLabelInput (fun a => a) P (fun g => twoGroupMultiplier m₁ m₂ ((fun g => g) g))
        b label (A + (n : ℤ)) < N ^ w := by
      rw [hinput]
      have hAn := (hint n hn).2
      have hAn0 : (0 : ℝ) ≤ (((A + (n : ℤ) : ℤ) : ℝ)) := by
        have := (hint n hn).1
        linarith
      have hmA : (mult label.1 : ℝ) * (((A + (n : ℤ) : ℤ) : ℝ)) ≤ 8 * X := by
        calc (mult label.1 : ℝ) * (((A + (n : ℤ) : ℤ) : ℝ)) ≤ (2 * Mb) * (2 * (Y : ℝ)) :=
              mul_le_mul (hmult_lt _) hAn hAn0 (by positivity)
          _ = 4 * ((Mb : ℝ) * (Y : ℝ)) := by ring
          _ ≤ 8 * X := by linarith
      have hb' : ((b label.2.1 : ℤ) : ℝ) ≤ X ^ B₀ := (le_abs_self _).trans (hb label.2.1)
      have hβ : β₀ ≤ |β₀| := le_abs_self _
      have hlt := cmp_affine_input_lt hX1 (by positivity : 0 < 4 * alpha) hB₀.le hXK
      have h2 : alpha * (mult label.1 : ℝ) * (((A + (n : ℤ) : ℤ) : ℝ)) ≤
          2 * (4 * alpha) * X := by
        calc alpha * (mult label.1 : ℝ) * (((A + (n : ℤ) : ℤ) : ℝ))
            = alpha * ((mult label.1 : ℝ) * (((A + (n : ℤ) : ℤ) : ℝ))) := by ring
          _ ≤ alpha * (8 * X) := mul_le_mul_of_nonneg_left hmA halpha.le
          _ = 2 * (4 * alpha) * X := by ring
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
