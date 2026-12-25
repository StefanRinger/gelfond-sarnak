import GelfondSarnak.PisotNumeration.CSmp4TypeI
import GelfondSarnak.PisotNumeration.CSmp4TypeII
import GelfondSarnak.PisotNumeration.CTorMain
import GelfondSarnak.PisotNumeration.CCharSampling
import GelfondSarnak.Pisot.ParamCount

/-!
# Arithmetic sampling for Theorem C, case (P)

Paper, Proposition `c:arithmetic-sampling`: for a Pisot number `β` of degree at least `2`
(assuming the weak finiteness property of Barge), the character `f(n) = e(Q₀(n) + ∑_j θ_j
z_+((P(n + j) + b_j)/c))` admits the local representations of `CArithSamplingStatement` on
Type I boxes (`csmp4_typeI`) and Type II boxes (`csmp4_typeII`).

Parameters: `ζ₁ = csmp3Zeta1 β s`, `b = ζ₁ / (10⁴ (s + 1))`, `ζ₂ = b ζ₁`,
`υ = κ_s / (100 (d + 1))`, slope bound `1`, `Cdom = 2`, `C₁ = CF = 1`, and
`L* = 3 + |1/ν| + 3s/(ζ₂ b) + 2s/ζ₁`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

open scoped ComplexConjugate

theorem csmp4_err_mono {C C' c c' Y A : ℝ} (hY : 1 ≤ Y) (hC0 : 0 ≤ C) (hCC : C ≤ C')
    (hcc : c' ≤ c) (hA : 0 ≤ A) : C * A * Y ^ (-c) ≤ C' * A * Y ^ (-c') := by
  have h1 : Y ^ (-c) ≤ Y ^ (-c') := csmp4_rpow_le_rpow_neg hY hcc
  have h2 : 0 ≤ Y ^ (-c) := Real.rpow_nonneg (by linarith) _
  have h3 : C * A ≤ C' * A := mul_le_mul_of_nonneg_right hCC hA
  exact mul_le_mul h3 h1 h2 (mul_nonneg (hC0.trans hCC) hA)

/-- Paper: c:arithmetic-sampling (Theorem C, case (P)), assuming the weak finiteness
property of Barge. -/
theorem csmp4_arith_sampling (hW : WeakFiniteness) :
    ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CArithSamplingStatement β := by
  intro β _ hP hint c hc P hPI hP1 hlead S hS hS1 k
  have hd := two_le_dimP (β := β) hint
  have hcode := ctor_code_statement hP
  have hwin := ctor_window hW hP
  obtain ⟨hζ10, -, -, -⟩ := csmp4_K0_facts hP hd P.natDegree
  have hτ1 := csmp3Tau_le hP1
  obtain ⟨-, hζK5', -, hK02⟩ := csmp4_K0_facts hP hd P.natDegree
  have hκs0 := csmp3Kappa_pos hP1
  have hκs1 := csmp3Kappa_le hP1
  set s := P.natDegree with hs_def
  set ζ₁ := csmp3Zeta1 β s with hζ₁_def
  set d := dimP β with hd_def
  set κs := csmp3Kappa s with hκs_def
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hζ₁τ : ζ₁ ≤ csmp3Tau s :=
    le_trans (le_mul_of_one_le_right hζ10.le (by linarith)) hζK5'
  have hζ₁1 : ζ₁ ≤ 1 / 100 := by linarith
  set bexp : ℝ := ζ₁ / (10000 * ((s : ℝ) + 1)) with hbexp
  have hb0 : 0 < bexp := by positivity
  have hb4 : bexp ≤ 1 / 4 := by
    rw [hbexp, div_le_iff₀ (by positivity)]; nlinarith
  have hbζ : 4000 * (s : ℝ) * bexp ≤ ζ₁ := by
    rw [hbexp, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  set ζ₂ : ℝ := bexp * ζ₁ with hζ₂
  have hζ₂0 : 0 < ζ₂ := by positivity
  set υ : ℝ := κs / (100 * ((d : ℝ) + 1)) with hυ_def
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hυ0 : 0 < υ := by positivity
  have hdυ : (d : ℝ) * υ ≤ κs / 100 := by
    rw [hυ_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hυ : 0 < υ ∧ υ ≤ 1 / 10 := by
    refine ⟨hυ0, ?_⟩
    rw [hυ_def, div_le_iff₀ (by positivity)]; nlinarith
  set Lstar : ℝ := 3 + |1 / csampNu β| + 3 * s / (ζ₂ * bexp) + 2 * s / ζ₁ with hLstar
  have hL1 : 0 ≤ 3 * (s : ℝ) / (ζ₂ * bexp) := by positivity
  have hL2 : 0 ≤ 2 * (s : ℝ) / ζ₁ := by positivity
  have hL : 2 + 1 / csampNu β < Lstar := by
    have := le_abs_self (1 / csampNu β)
    rw [hLstar]; linarith
  have hLsI : 2 * (s : ℝ) ≤ Lstar * ζ₁ := by
    have h1 : 2 * (s : ℝ) / ζ₁ * ζ₁ = 2 * s := by field_simp
    have h2 : (2 * (s : ℝ) / ζ₁) * ζ₁ ≤ Lstar * ζ₁ := by
      apply mul_le_mul_of_nonneg_right _ hζ10.le
      rw [hLstar]
      have := abs_nonneg (1 / csampNu β)
      linarith
    linarith
  have hLsII : 3 * (s : ℝ) ≤ Lstar * ζ₂ * bexp := by
    have h1 : 3 * (s : ℝ) / (ζ₂ * bexp) * (ζ₂ * bexp) = 3 * s := by field_simp
    have h2 : (3 * (s : ℝ) / (ζ₂ * bexp)) * (ζ₂ * bexp) ≤ Lstar * (ζ₂ * bexp) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hLstar]
      have := abs_nonneg (1 / csampNu β)
      linarith
    rw [mul_assoc]; linarith
  refine ⟨bexp, hb0, hb4, ζ₁, ζ₂, hζ10, hζ₂0, υ, Lstar, 1, 2, 1, 1, hυ, hL, ?_⟩
  obtain ⟨ε₁, hε₁, hI⟩ := csmp4_typeI hP hd hcode hwin c hc P hPI hP1 hlead S hS hS1 k hυ hL
    hb0 hb4 hbζ (by linarith only [hdυ, hκs1]) hLsI
  obtain ⟨ε₂, hε₂, hII⟩ := csmp4_typeII hP hd hcode hwin c hc P hPI hP1 hlead S hS hS1 k
    (ζ := ζ₂) hυ hL hb0 hb4 hζ₂0 le_rfl (by linarith only [hdυ, hκs0]) hLsII
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεlt => ?_⟩
  obtain ⟨C₁', c₁', X₁, hC₁', hc₁', hX₁, hI'⟩ := hI ε hε (lt_of_lt_of_le hεlt (min_le_left _ _))
  obtain ⟨C₂', c₂', X₂, hC₂', hc₂', hX₂, hII'⟩ :=
    hII ε hε (lt_of_lt_of_le hεlt (min_le_right _ _))
  refine ⟨max C₁' C₂', min c₁' c₂', max X₁ X₂, lt_min hc₁' hc₂',
    fun X hX b θ Q₀ hQ₀ jstar => ⟨fun m₁ hm₁ hm₁X J => ?_, fun M Y hM hY hMX hYX hMY1 hMY2 => ?_⟩⟩
  · have hX1 : 1 ≤ X := le_trans hX₁ (le_trans (le_max_left _ _) hX)
    have hm₁0 : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
    have hmX : (m₁ : ℝ) ≤ X := by
      refine hm₁X.trans ?_
      calc X ^ (2 * bexp) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X := Real.rpow_one X
    have hY1 : 1 ≤ X / m₁ := by rw [le_div_iff₀ hm₁0]; linarith
    refine csmp4_rep_mono (hI' X (le_trans (le_max_left _ _) hX) b θ Q₀ hQ₀ jstar m₁ hm₁ hm₁X J)
      ?_
    have := csmp4_err_mono (A := 1) hY1 hC₁' (le_max_left C₁' C₂') (min_le_left c₁' c₂')
      zero_le_one
    simpa using this
  · obtain ⟨bad, hbad, e, he0, hesum, hrep⟩ :=
      hII' X (le_trans (le_max_right _ _) hX) b θ Q₀ hQ₀ jstar M Y hM hY hMX hYX hMY1 hMY2
    have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hmono := csmp4_err_mono (A := (M : ℝ) ^ 2) hY1 hC₂' (le_max_right C₁' C₂')
      (min_le_right c₁' c₂') (sq_nonneg _)
    exact ⟨bad, hbad.trans hmono, e, he0, hesum.trans hmono, hrep⟩

end GelfondSarnak.PisotNumeration
