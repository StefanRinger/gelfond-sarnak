import GelfondSarnak.PisotOrbits.Statements
import GelfondSarnak.PisotNumeration.CNegUFinal
import GelfondSarnak.PisotNumeration.CNegCharB
import GelfondSarnak.Barge.Main
import GelfondSarnak.MainTheorems.SmallCoefficients

/-!
# Theorem `c:pisot-character`, case (B), with the exponent chosen before the entry table

Paper, Theorem `c:pisot-character`, case (B): "The exponent is independent of the entry table
`λ`; its values only affect terminal factors of modulus one." (`CCharCaseBUniformStatement`:
`∃ c₂` before `∀ λ`; here in fact also the constant `C` is chosen before `λ`.)

In the proof `PisotNumeration.caseB_holds` all exponents and constants of the case-(B) arithmetic sampling
are chosen before the entry table is used: `λ` enters only through the bounded integer score `z_λ`
in the final applications of `PisotNumeration.cnegT_typeI_short`, `cnegT_typeI_long` and
`cnegU4_typeII_pairs`. This file repeats the chain with `λ` quantified after the constants. The
proofs are the same, with `λ` moved inward:

* `cuni_typeI`, `cuni_typeII`: copies of `PisotNumeration.cnegU4_typeI`, `PisotNumeration.cnegU4_typeII`
  (`PisotNumeration/CNegUTypeI.lean`, `PisotNumeration/CNegUTypeII.lean`);
* `CUniSamplingStatement`, `cuni_sampling`: copies of `PisotNumeration.CNegSamplingStatement`
  (`PisotNumeration/CNegDefs.lean`) and `PisotNumeration.cneg_sampling` (`PisotNumeration/CNegUFinal.lean`);
* `cuni_box_bounds`: copy of `PisotNumeration.cneg_box_bounds` (`PisotNumeration/CNegCharB.lean`);
* `cuni_bound_of_box`: copy of `PisotNumeration.cneg_bound_of_box` (`PisotNumeration/CNegCharA.lean`), with the
  exponent `c₂ = κ/4` of that proof made explicit;
* `cCharCaseBUniform_holds`: the statement, with Barge's weak finiteness, c:small-coefficients
  and part 2 of c:pisot-separation inserted (`Barge.weakFiniteness_holds`,
  `MainTheorems.cSmallCoefficientsStatement_holds`, `PisotNumeration.cnegSepTwo_holds`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open GelfondSarnak.PisotNumeration

section Sampling

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic MeasureTheory UnitAddTorus Matrix

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- Paper: c:arithmetic-sampling (Proposition "Arithmetic realization of the local tests"), with the
entry table `λ` quantified after all exponents and constants (copy of
`PisotNumeration.CNegSamplingStatement`),
case (B), for the full preperiod score `z_λ` (`ccharPreperiodScore`), in the form used by the
proof of c:pisot-character: the quantifiers of `CArithSamplingStatement` (Type I boxes, and
Type II boxes outside a power-small set of pairs with power-small average error), with the
local representation of case (B). -/
def CUniSamplingStatement : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → ∀ hP1 : 1 ≤ P.natDegree, 0 < P.leadingCoeff →
  ∀ S : Finset ℕ, S.Nonempty → (P.natDegree = 1 → S.card = 1) → ∀ k : ℕ,
  ∃ bexp : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ ∃ ζ₁ ζ₂ : ℝ, 0 < ζ₁ ∧ 0 < ζ₂ ∧
  ∃ (υ Lstar slopeBound Cdom C₁ CF : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar),
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
  ∃ Cerr cerr X₀ : ℝ, 0 < cerr ∧ ∀ lam : ℝ → ℤ, lam 0 = 0 → ∀ X : ℝ, X₀ ≤ X →
  ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k → ∀ jstar : Fin S.card,
    -- Type I boxes
    (∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      CNegLocalRep
        (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar slopeBound Cdom C₁ CF
          hυ hL)
        ε ((X / m₁) ^ ζ₁) k θ (ccharEnum S) (X / m₁)
        (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y)) J.indices
        (Cerr * (X / m₁) ^ (-cerr))) ∧
    -- Type II boxes
    (∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            CNegLocalRep
              (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar slopeBound Cdom
                C₁ CF hυ hL)
              ε ((Y : ℝ) ^ ζ₂) k θ (ccharEnum S) Y
              (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y) *
                (starRingEnd ℂ) (cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₂ * y)))
              J.indices (e m₁ m₂))

end Sampling

section TypeI

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:arithmetic-sampling, case (B), Type I boxes, given part 2 of
`c:pisot-separation` in case (B) (`hsep`) and `c:negative-frequency` (`hF`) for `β`. -/
theorem cuni_typeI (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    (hwin : CTorWindowStatement β)
    (hsep : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CNegSepTwoAtScale β ε N)
    (hF : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Real.exp (η * j) →
        csampRho β ^ j * Real.exp (-(δ * j)) ≤ ‖cnegFreq β k j‖)
    (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (hS : S.Nonempty) (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ)
    {bexp υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar)
    (_hb0 : 0 < bexp) (hb4 : bexp ≤ 1 / 4)
    (hbζ : 4000 * (P.natDegree : ℝ) * bexp ≤ csmp3Zeta1 β P.natDegree)
    (hdυ : (dimP β : ℝ) * υ ≤ 1 / 100)
    (hLsν : 2 * (P.natDegree : ℝ) ≤ Lstar * csampNu β * csmp3Zeta1 β P.natDegree) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
    ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ lam : ℝ → ℤ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k → ∀ jstar : Fin S.card,
    ∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      CNegLocalRep (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
          hυ hL)
        ε ((X / m₁) ^ csmp3Zeta1 β P.natDegree) k θ (ccharEnum S) (X / m₁)
        (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y)) J.indices
        (Cerr * (X / m₁) ^ (-cerr)) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set c : Fld β := 1 with hcdef
  have hc1 : ((c : Fld β) : ℝ) = 1 := by simp [hcdef]
  have hc : 0 < (c : ℝ) := by rw [hc1]; exact one_pos
  have hc0 : c ≠ 0 := one_ne_zero
  have hν := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
  obtain ⟨hζ0, hζK5, hζK11, hK2⟩ := csmp4_K0_facts hP hd P.natDegree
  have hτ0 := csmp3Tau_pos P.natDegree
  have hτ1 := csmp3Tau_le hP1
  set s := P.natDegree with hs_def
  set ζ := csmp3Zeta1 β s with hζ_def
  set τ := csmp3Tau s with hτ_def
  set K0 : ℝ := (csmp3K0 β s : ℝ) with hK0_def
  set d := dimP β with hd_def
  have hζτ : ζ ≤ τ := le_trans (le_mul_of_one_le_right hζ0.le (by linarith)) hζK5
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hLs : 2 * (s : ℝ) ≤ Lstar * ζ := by
    have hLs0' : 0 ≤ Lstar * ζ := by
      have : 0 ≤ Lstar * csampNu β * ζ := le_trans (by positivity) hLsν
      have h' : 0 ≤ Lstar * ζ * csampNu β := by linarith [mul_right_comm Lstar (csampNu β) ζ]
      exact nonneg_of_mul_nonneg_left h' hν
    have : Lstar * csampNu β * ζ ≤ Lstar * ζ := by
      rw [mul_right_comm]; exact mul_le_of_le_one_right hLs0' hν1
    linarith
  -- polynomial data
  have hBp := csmp4Bp_pos P
  have has := csmp4_A_pos hlead
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  obtain ⟨x₀, hx₀, hRmono⟩ := csmp4_polyR_mono hP1 hBp has
  obtain ⟨CR, hCR0, hCR⟩ := csmp4_polyR_le s (csmp4A P) hBp
  set JS : ℝ := (S.max' hS : ℝ) + 1 with hJS_def
  have hJS1 : 1 ≤ JS := by have := Nat.cast_nonneg (α := ℝ) (S.max' hS); linarith
  have hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS := fun j => by
    have h1 := S.le_max' _ (csmp4_ccharEnum_mem S j)
    have : (ccharEnum S j : ℝ) ≤ (S.max' hS : ℝ) := by exact_mod_cast h1
    linarith
  -- constants
  obtain ⟨δsp, hδsp, hsp⟩ := exists_spacing hP
  obtain ⟨cw, Cw, hcw, W₀, hwin'⟩ := csmp4_window hwin
  have hη0 : 0 < ζ / 4 := by positivity
  have hη1 : ζ / 4 ≤ 1 := by linarith
  obtain ⟨κ, L₀, cξ, Cξ, hκ, hcξ, hCξ, hcell⟩ := csmp4_cell_count (β := β) hP1 hη0 hη1
  obtain ⟨ε₀, hε₀, hbox⟩ := cnegU4_typeI_box hP hd hsep hP1 (csmp4Bp P) hBp (Ca := Ca) hJS1
  obtain ⟨κN, L₀N, hκN, hcellN⟩ := cnegT_neg_cell_count (β := β) hP1 hη0 hη1
  obtain ⟨εf, hεf, hfl⟩ := cnegU4_freq_low hP hd hF (A := 2 * (s : ℝ)) (by positivity)
  set κ' := min κ 1 with hκ'
  have hκ'0 : 0 < κ' := lt_min hκ one_pos
  set κN' := min κN 1 with hκN'
  have hκN'0 : 0 < κN' := lt_min hκN one_pos
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA10 : (0 : ℝ) ≤ csampA1 β := Nat.cast_nonneg _
  refine ⟨min (min (min ε₀ (1 / 100)) (min (1 / (10 * ((csampA1 β : ℝ) + 1)))
      (min (1 / (2 * ((csampF2 β : ℝ) + 1))) (min (κ' / (20 * ((d : ℝ) + 1)))
        (1 / (1000 * ((d : ℝ) + 1)))))))
      (min εf (κN' / (20 * ((d : ℝ) + 1)))), by positivity, fun ε hε hεε₁ => ?_⟩
  simp only [lt_min_iff] at hεε₁
  obtain ⟨⟨⟨hεε₀, hε1⟩, hεA', hεF', hεκ', hεd'⟩, hεf', hεκN''⟩ := hεε₁
  have hεA : ε * (10 * ((csampA1 β : ℝ) + 1)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hεA'; linarith
  have hεF : ε * csampF2 β ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεF'
    linarith
  have hζ1 : ζ ≤ 1 := by linarith
  have hεκ : 10 * ε * d * ζ ≤ κ' / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεκ'
    have h1 : ε * d * ζ ≤ ε * d := mul_le_of_le_one_right (by positivity) hζ1
    linarith
  have hεκN : 10 * ε * d * ζ ≤ κN' / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεκN''
    have h1 : ε * d * ζ ≤ ε * d := mul_le_of_le_one_right (by positivity) hζ1
    linarith
  have hεd : 10 * ε * d * ζ ≤ ζ / 100 := by
    rw [lt_div_iff₀ (by positivity)] at hεd'
    have h2 : ε * (1000 * ((d : ℝ) + 1)) * ζ ≤ 1 * ζ :=
      mul_le_mul_of_nonneg_right hεd'.le hζ0.le
    linarith [mul_nonneg hε.le hζ0.le]
  -- scale facts
  obtain ⟨Cbox, Y₀b, hCbox, hY₀b, hbox'⟩ := hbox ε hε hεε₀.le ζ hζ0 le_rfl
  obtain ⟨N₁, hN₁, hDT⟩ := csmp4_DT_le hP hd c hε hεF hε1.le (csmp4Bp P)
  obtain ⟨N₂, hN₂, hr0⟩ := csmp4_window_r0 hP hε hεA
  obtain ⟨N₃, hN₃, hcs⟩ := cloc_scale hP hε 2 (by norm_num)
  obtain ⟨N₄, hN₄, hpf⟩ := csmp3_pow_facts hP hε W₀
  obtain ⟨N₅, hN₅, hsc⟩ := csmp3_scale hP hε 0
  set Nthr := max (max N₁ N₂) (max N₃ (max N₄ N₅)) with hNthr_def
  have hNthr1 : 1 ≤ Nthr := le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  -- scale facts of case (B)
  obtain ⟨N₆, hfreqN⟩ := hfl ε hε hεf'.le
  obtain ⟨N₇, hN₇, hrhoHm⟩ := cnegS_rho_pow_le hP hd hε
  obtain ⟨N₈, hWdecN⟩ := cnegU4_Wdec hP hε
  obtain ⟨N₉, hAmN⟩ := cnegU4_Am hP hd hε hεA
  obtain ⟨N₁₀, hJmN⟩ := cnegU4_Jm hP hd hε Lstar
  set lc1 : ℝ := (csmp4A P s : ℝ) / csmp4Bp P with hlc1_def
  have hlc1 : 0 < lc1 := by
    have : (0 : ℝ) < csmp4A P s := by exact_mod_cast has
    have : (0 : ℝ) < csmp4Bp P := by exact_mod_cast hBp
    positivity
  set N₁₁ : ℝ := (4 * cnegSDualM β * lc1) ^ 2 with hN₁₁
  set NthrB := max (max N₆ N₇) (max (max N₈ N₉) (max N₁₀ N₁₁)) with hNthrB_def
  have hNthrB1 : 1 ≤ NthrB := le_trans hN₇ (le_trans (le_max_right _ _) (le_max_left _ _))
  -- constants of the error
  set lc0 : ℝ := (csmp4A P s : ℝ) / (csmp4Bp P * (c : ℝ)) with hlc0_def
  have hlc0 : 0 < lc0 := by
    have : (0 : ℝ) < csmp4A P s := by exact_mod_cast has
    have : (0 : ℝ) < csmp4Bp P := by exact_mod_cast hBp
    positivity
  have hLs0 : 0 < Lstar := by
    have : 0 < Lstar * ζ := by linarith
    exact pos_of_mul_pos_left this hζ0.le
  set Cw' := |Cw| with hCw'
  set Ccnt : ℝ := Lstar * (2 / ε) + 1 with hCcnt
  set C2 : ℝ := 2 * (S.card : ℝ) * Ccnt * 64 ^ d * Cw' * (2 * β ^ cw + 2 ^ (d + 1)) with hC2
  set CG : ℝ := 2 * CR * 5 ^ s / (c : ℝ) with hCG
  set C3 : ℝ := 3 * (S.card : ℝ) * ((CG + 1 + δsp) / δsp) with hC3
  have hC2 : 0 ≤ C2 := by positivity
  have hCG0 : 0 ≤ CG := by positivity
  have hC3 : 0 ≤ C3 := by positivity
  set CcntN : ℝ := Lstar * (2 / ε) + 2 with hCcntN
  set C2N : ℝ := 2 * (S.card : ℝ) * CcntN * 64 ^ d * Cw' * (2 * β ^ cw + 2 ^ (d + 1)) with hC2N
  have hC2N : 0 ≤ C2N := by positivity
  have hdM := cnegS_dualM_nonneg (β := β)
  set C4 : ℝ := 3 * (S.card : ℝ) * (d : ℝ) * (2 * CR * 5 ^ s * cnegSDualM β + 1) with hC4
  have hC4 : 0 ≤ C4 := by positivity
  set cerr : ℝ := min (min (2 * ζ) (ζ * ε * cw)) (min (min (κ' / 2) (κN' / 2)) (1 / 2))
    with hcerr
  have hcerr0 : 0 < cerr := by positivity
  have hζ8 : 0 < 1 / 8 - ζ / 4 := by linarith only [hζτ, hτ1]
  set Fβ : ℝ := (⌊β⌋₊ : ℝ) / (1 - csampRho β) with hFβ
  have hFβ0 : 0 ≤ Fβ := div_nonneg (Nat.cast_nonneg _) (by linarith)
  set Y₀P : ℝ := max (max (max Y₀b (Nthr ^ (1 / ζ))) (max (x₀ + 1) JS))
    (max (max L₀ 9) (max ((16 * lc0 * Cξ) ^ (1 / (ζ / 4)))
      ((2 ^ d / (lc0 * cξ)) ^ (1 / (ζ / 4))))) with hY₀P_def
  set Y₀B : ℝ := max (max (NthrB ^ (1 / ζ)) L₀N) (max (max (1 + 2 * s * Ca)
    (lc1⁻¹ ^ (1 / (1 / 8 - ζ / 4)))) ((4 * csmp4Bp P * Fβ + 1) ^ (1 / (1 / 4 : ℝ))))
    with hY₀B_def
  set Y₀ : ℝ := max Y₀P Y₀B with hY₀_def
  have hY₀1 : 1 ≤ Y₀ := le_trans hY₀b (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))))
  refine ⟨Cbox + 2 * C2 + 2 * C2N + C3 + C4 + 3, cerr, Y₀ ^ 2, by positivity, hcerr0,
    one_le_pow₀ hY₀1,
    fun lam X hX b θ Q₀ hQ₀ jstar m₁ hm₁ hm₁X J => ?_⟩
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hY₀1) hX
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX1
  have hlogX : 0 ≤ Real.logb β X := Real.logb_nonneg hβ hX1
  suffices key : ∀ Y : ℝ, Y = X / m₁ → ∀ Jf : Finset ℕ, Set.OrdConnected (Jf : Set ℕ) →
      (∀ n ∈ Jf, Y ≤ n) → (∀ n ∈ Jf, (n : ℝ) < 2 * Y) →
      CNegLocalRep (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        ε (Y ^ ζ) k θ (ccharEnum S) Y
        (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y)) Jf
        ((Cbox + 2 * C2 + 2 * C2N + C3 + C4 + 3) * Y ^ (-cerr)) by
    exact key _ rfl J.indices J.orderConnected J.lower J.upper
  intro Y hYdef Jf hJo hJl hJu
  -- the scale `Y`
  have hm₁0 : (0 : ℝ) < m₁ := lt_of_lt_of_le one_pos hm₁r
  have hXY : X = m₁ * Y := by rw [hYdef]; field_simp
  have hYX12 : X ^ (1 / 2 : ℝ) ≤ Y := by
    have h1 : X / X ^ (2 * bexp) ≤ Y := by
      rw [hYdef]; exact div_le_div_of_nonneg_left hX0.le hm₁0 hm₁X
    have h2 : X / X ^ (2 * bexp) = X ^ (1 - 2 * bexp) := by
      rw [Real.rpow_sub hX0, Real.rpow_one]
    have h3 : X ^ (1 / 2 : ℝ) ≤ X ^ (1 - 2 * bexp) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hb4])
    rw [h2] at h1; exact h3.trans h1
  have hY₀Y : Y₀ ≤ Y := by
    refine le_trans ?_ hYX12
    refine csmp4_le_rpow_of (by linarith only [hY₀1]) (by norm_num) ?_
    rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hX
  have hY1 : 1 ≤ Y := le_trans hY₀1 hY₀Y
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hXY2 : X ≤ Y ^ 2 := by
    have h1 : (X ^ (1 / 2 : ℝ)) ^ 2 = X := by
      rw [← Real.rpow_mul_natCast hX0.le]; norm_num
    have h2 : (X ^ (1 / 2 : ℝ)) ^ 2 ≤ Y ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hX0.le _) hYX12 2
    rw [h1] at h2; exact h2
  have hYX : Y ≤ X := by rw [hXY]; exact le_mul_of_one_le_left hY0.le hm₁r
  have hYge : ∀ T : ℝ, T ≤ Y₀P → T ≤ Y := fun T hT =>
    le_trans (le_trans hT (le_max_left _ _)) hY₀Y
  have hYgeB : ∀ T : ℝ, T ≤ Y₀B → T ≤ Y := fun T hT =>
    le_trans (le_trans hT (le_max_right _ _)) hY₀Y
  have hYNB : NthrB ^ (1 / ζ) ≤ Y := hYgeB _ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hYL₀N : L₀N ≤ Y := hYgeB _ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hYCa : 1 + 2 * s * Ca ≤ Y := hYgeB _ (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hYlc1 : lc1⁻¹ ^ (1 / (1 / 8 - ζ / 4)) ≤ Y := hYgeB _ (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hYent : (4 * csmp4Bp P * Fβ + 1) ^ (1 / (1 / 4 : ℝ)) ≤ Y :=
    hYgeB _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have hYb : Y₀b ≤ Y := hYge _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _)))
  have hYN : Nthr ^ (1 / ζ) ≤ Y := hYge _ (le_trans (le_max_right _ _) (le_trans
    (le_max_left _ _) (le_max_left _ _)))
  have hYx₀ : x₀ + 1 ≤ Y := hYge _ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _)))
  have hYJS : JS ≤ Y := hYge _ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _)))
  have hYL₀ : L₀ ≤ Y := hYge _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _)))
  have hY9 : 9 ≤ Y := hYge _ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _)))
  have hYb1 : (16 * lc0 * Cξ) ^ (1 / (ζ / 4)) ≤ Y := hYge _ (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hYb2 : (2 ^ d / (lc0 * cξ)) ^ (1 / (ζ / 4)) ≤ Y := hYge _ (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  -- the scale `N = Y^ζ`
  have hNthr : Nthr ≤ Y ^ ζ := csmp4_le_rpow_of (by linarith only [hNthr1]) hζ0 hYN
  have hNi : ∀ T : ℝ, T ≤ Nthr → T ≤ Y ^ ζ := fun T hT => le_trans hT hNthr
  have hNthrB : NthrB ≤ Y ^ ζ := csmp4_le_rpow_of (by linarith only [hNthrB1]) hζ0 hYNB
  have hNiB : ∀ T : ℝ, T ≤ NthrB → T ≤ Y ^ ζ := fun T hT => le_trans hT hNthrB
  obtain ⟨hT1, hTN, hDstN, -, -⟩ := hDT _ (hNi _ (le_trans (le_max_left _ _)
    (le_max_left _ _)))
  obtain ⟨hA1H, hW0, hr₀⟩ := hr0 _ (hNi _ (le_trans (le_max_right _ _) (le_max_left _ _)))
  obtain ⟨hN1, hW1, hWle, -, hQ2, hQN, hNQ, hlogQlo, hlogQ⟩ := hcs _ (hNi _ (le_trans
    (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨hW₀, -, hNHW, -⟩ := hpf _ (hNi _ (le_trans (le_max_left _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))))
  obtain ⟨-, -, -, -, -, hHWlt, -⟩ := hsc _ (hNi _ (le_trans (le_max_right _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))))
  -- the error exponents
  have hYc : ∀ a : ℝ, cerr ≤ a → Y ^ (-a) ≤ Y ^ (-cerr) := fun a ha =>
    csmp4_rpow_le_rpow_neg hY1 ha
  have hcerr_half : cerr ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hYh : Y ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-cerr) := hYc _ hcerr_half
  have hYpos : 0 ≤ Y ^ (-cerr) := Real.rpow_nonneg hY0.le _
  -- short intervals
  have hshort : (Jf.card : ℝ) ≤ (Y ^ ζ) ^ (K0 ^ 11) + 1 →
      CNegLocalRep (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
        ε (Y ^ ζ) k θ (ccharEnum S) Y
        (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y)) Jf
        ((Cbox + 2 * C2 + 2 * C2N + C3 + C4 + 3) * Y ^ (-cerr)) := fun hcard =>
    cnegT_typeI_short lam P hP1 S k hυ hL (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) jstar b θ Q₀ m₁ rfl hY1 (by linarith only [hQ2]) Jf hcard (by positivity)
      hζ0.le (by linarith only [hζK11, hτ1])
      (by linarith only [hCbox, hC2, hC3, hC2N, hC4]) hcerr_half
  by_cases hne : Jf.Nonempty
  swap
  · apply hshort
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (Y ^ ζ) ^ (K0 ^ 11) := Real.rpow_nonneg (Real.rpow_nonneg hY0.le _) _
    linarith only [this]
  obtain ⟨Anat, L, hAY, hLY, hAL, hJcard, hsub, hdiff⟩ := csmp4_Jbox Jf hJo hJl hJu hne
  by_cases hlong : (Y ^ ζ) ^ (K0 ^ 11) ≤ L
  swap
  · apply hshort
    have : (Jf.card : ℝ) ≤ L + 1 := by exact_mod_cast hJcard
    linarith only [this, not_le.mp hlong]
  -- the long box
  have hY0' : (0 : ℝ) ≤ Y := hY0.le
  have hA₀ : Y / 2 ≤ ((Anat : ℤ) : ℝ) := by push_cast; linarith only [hAY, hY0]
  have hDst1 : 1 ≤ csmp4Bp P * (calgL0 c * calgNβ β ^ csampM0 β ε (Y ^ ζ)) :=
    Nat.mul_pos hBp (Nat.mul_pos (calgL0_pos c) (pow_pos (calgNβ_pos hβ0.ne') _))
  have hms : (m₁ : ℝ) ^ s ≤ (Y ^ ζ) ^ (1 / 1000 : ℝ) := by
    have h1 : (m₁ : ℝ) ^ s ≤ (X ^ (2 * bexp)) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) hm₁X s
    have h2 : (X ^ (2 * bexp)) ^ s = X ^ (2 * bexp * s) := by
      rw [← Real.rpow_mul_natCast hX0.le]
    have h3 : X ^ (2 * bexp * s) ≤ X ^ ((1 / 2 : ℝ) * (ζ / 1000)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hbζ])
    have h4 : X ^ ((1 / 2 : ℝ) * (ζ / 1000)) = (X ^ (1 / 2 : ℝ)) ^ (ζ / 1000) :=
      Real.rpow_mul hX0.le _ _
    have h5 : (X ^ (1 / 2 : ℝ)) ^ (ζ / 1000) ≤ Y ^ (ζ / 1000) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hYX12 (by positivity)
    have h6 : (Y ^ ζ) ^ (1 / 1000 : ℝ) = Y ^ (ζ / 1000) := by
      rw [← Real.rpow_mul hY0.le]; ring_nf
    rw [h6]; rw [h2] at h1; rw [h4] at h3; exact h1.trans (h3.trans h5)
  obtain ⟨bad, -, htr, hYnn, hw, hPLH⟩ := hbox' Y hYb
    (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) rfl rfl
    (fun h => hS1 h) hdυ (show (2 : ℝ) ≤ 2 from le_rfl) (show (1 : ℝ) ≤ 1 from le_rfl)
    (show (2 : ℝ) ≤ 2 from le_rfl) (show (1 : ℝ) ≤ 1 from le_rfl)
    (show (1 : ℝ) ≤ 1 from le_rfl)
    (cnegTPPI P hP1 hlead S jstar υ Lstar 1 2 1 1 hυ hL b m₁ hm₁ _ hDst1) rfl rfl
    (fun l hl => hCa l hl) hjjJ (csmp4_ccharEnum_injective S) (csmp4_hint hPI) has
    (fun i => by show (1 : ℤ) ≤ m₁; exact_mod_cast hm₁)
    (fun i => by
      show |((m₁ : ℤ) : ℝ)| ^ s ≤ _
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hms)
    (Anat : ℤ) L hA₀ hlong hLY
  obtain ⟨read, cellBad, hvol, hread⟩ := hwin' ε (Y ^ ζ) hW₀
  have hvol' : volume (⋃ g ∈ cellBad, ctorCell ⌈csampQ β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (|Cw| * csampQ β ε (Y ^ ζ) ^ (-cw)) :=
    hvol.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self Cw)
      (Real.rpow_nonneg (by linarith only [hQ2]) _)))
  -- the logarithmic window facts
  have hlogN : Real.logb β (Y ^ ζ) = ζ * Real.logb β Y := Real.logb_rpow_eq_mul_logb_of_pos hY0
  have hlogY0 : 0 ≤ Real.logb β Y := Real.logb_nonneg hβ hY1
  have hlogYX : Real.logb β Y ≤ Real.logb β X := Real.logb_le_logb_of_le hβ hY0 hYX
  have hlogX2 : Real.logb β X ≤ 2 * Real.logb β Y := by
    have h1 := Real.logb_le_logb_of_le hβ hX0 hXY2
    rw [Real.logb_pow] at h1; push_cast at h1; exact h1
  have hHW : (((csampH β ε (Y ^ ζ) + 1) * csampW β ε (Y ^ ζ) : ℕ) : ℝ) ≤
      ((s : ℝ) - 1 / 100) * Real.logb β X := by
    have e1 : (((csampH β ε (Y ^ ζ) + 1) * csampW β ε (Y ^ ζ) : ℕ) : ℝ) =
        (csampH β ε (Y ^ ζ) : ℝ) * csampW β ε (Y ^ ζ) + csampW β ε (Y ^ ζ) := by
      push_cast; ring
    rw [e1]
    have h0 : (1 + 2 * ε) * ζ ≤ 2 * ζ := mul_le_mul_of_nonneg_right
      (by linarith only [hε1]) hζ0.le
    have h1 : ((1 + 2 * ε) * ζ) * Real.logb β Y ≤ ((s : ℝ) - 1 / 100) * Real.logb β Y :=
      mul_le_mul_of_nonneg_right (by linarith only [h0, hζτ, hτ1, hs1]) hlogY0
    have h2 : ((s : ℝ) - 1 / 100) * Real.logb β Y ≤ ((s : ℝ) - 1 / 100) * Real.logb β X :=
      mul_le_mul_of_nonneg_left hlogYX (by linarith only [hs1])
    rw [hlogN] at hHWlt hWle
    linarith only [hHWlt, hWle, h1, h2]
  have hUW : ((s : ℝ) - 1 / 100) * Real.logb β X ≤
      ((csampUpperCount β Lstar ε (Y ^ ζ) * csampW β ε (Y ^ ζ) : ℕ) : ℝ) := by
    have hW0r : (0 : ℝ) < csampW β ε (Y ^ ζ) := by exact_mod_cast hW1
    have hU : Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ) ≤
        (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) := Nat.le_ceil _
    rw [csmp3_logb_Q hP hW1, hlogN] at hU
    have e1 : ((csampUpperCount β Lstar ε (Y ^ ζ) * csampW β ε (Y ^ ζ) : ℕ) : ℝ) =
        (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) * csampW β ε (Y ^ ζ) := by push_cast; ring
    rw [e1]
    have h1 : Lstar * (ζ * Real.logb β Y / csampW β ε (Y ^ ζ)) * csampW β ε (Y ^ ζ) =
        Lstar * ζ * Real.logb β Y := by field_simp
    have h2 := mul_le_mul_of_nonneg_right hU hW0r.le
    have h3 : 2 * (s : ℝ) * Real.logb β Y ≤ Lstar * ζ * Real.logb β Y :=
      mul_le_mul_of_nonneg_right hLs hlogY0
    have h4 : (s : ℝ) * Real.logb β X ≤ s * (2 * Real.logb β Y) :=
      mul_le_mul_of_nonneg_left hlogX2 (by linarith only [hs1])
    linarith only [h1, h2, h3, h4, hlogX]
  have hUC : (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) ≤ Lstar * (2 / ε) + 1 := by
    have hlq0 : 0 ≤ Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ) :=
      mul_nonneg hLs0.le (le_trans (by positivity) hlogQlo)
    have h2 := Nat.ceil_lt_add_one hlq0
    have h3 : Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ) ≤ Lstar * (2 / ε) :=
      mul_le_mul_of_nonneg_left hlogQ hLs0.le
    have h4 : (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) =
        (⌈Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ)⌉₊ : ℝ) := rfl
    linarith only [h2, h3, h4]
  have hcnt : ((clocUpperCount (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
      hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ Lstar * (2 / ε) + 1 := by
    have h1 : clocUpperCount (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) ≤ csampUpperCount β Lstar ε (Y ^ ζ) := Nat.sub_le _ _
    have h1' : ((clocUpperCount (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) := by
      exact_mod_cast h1
    linarith only [h1', hUC]
  have hcntN : ((cnegUpperCount (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
      hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ Lstar * (2 / ε) + 2 := by
    have h1 : cnegUpperCount (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) ≤ csampUpperCount β Lstar ε (Y ^ ζ) + 1 := Nat.sub_le _ _
    have h1' : ((cnegUpperCount (ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) + 1 := by
      exact_mod_cast h1
    linarith only [h1', hUC]
  have hbig1 : 8 * (2 * ((csmp4A P s : ℝ) / (csmp4Bp P * (c : ℝ)))) * Cξ ≤ Y ^ (ζ / 4) := by
    have h := csmp4_le_rpow_of (mul_nonneg (mul_nonneg (by norm_num) hlc0.le) hCξ.le)
      (by positivity) hYb1
    have e : 8 * (2 * ((csmp4A P s : ℝ) / (csmp4Bp P * (c : ℝ)))) * Cξ = 16 * lc0 * Cξ := by
      rw [hlc0_def]; ring
    rw [e]; exact h
  have hbig2 : 1 ≤ (csmp4A P s : ℝ) / (csmp4Bp P * (c : ℝ)) / 2 ^ d * cξ * Y ^ (ζ / 4) := by
    have h := csmp4_le_rpow_of (div_nonneg (by positivity) (mul_pos hlc0 hcξ).le)
      (by positivity) hYb2
    have hp : 0 < lc0 / 2 ^ d * cξ := mul_pos (div_pos hlc0 (by positivity)) hcξ
    have e : (csmp4A P s : ℝ) / (csmp4Bp P * (c : ℝ)) = lc0 := rfl
    rw [e]
    calc (1 : ℝ) = lc0 / 2 ^ d * cξ * (2 ^ d / (lc0 * cξ)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le
  have hwmY : 3 * (Y ^ ζ) ^ (3 : ℝ) * Y ^ (2 * τ) ≤ Y := by
    have h3 : (3 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := csmp4_le_rpow_of (by norm_num) (by norm_num) (by
      rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith only [hY9])
    have h1 : (Y ^ ζ) ^ (3 : ℝ) * Y ^ (2 * τ) = Y ^ (3 * ζ + 2 * τ) := by
      rw [← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]; ring_nf
    have h2 : Y ^ (3 * ζ + 2 * τ) ≤ Y ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hζτ, hτ1])
    have h4 : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
      rw [← Real.rpow_add hY0]; norm_num
    have h5 : 0 ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hY0.le _
    calc 3 * (Y ^ ζ) ^ (3 : ℝ) * Y ^ (2 * τ) = 3 * Y ^ (3 * ζ + 2 * τ) := by rw [mul_assoc, h1]
      _ ≤ 3 * Y ^ (1 / 2 : ℝ) := by linarith only [h2]
      _ ≤ Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h3 h5
      _ = Y := h4
  -- the facts of case (B)
  have hNB : ∀ T : ℝ, T ≤ NthrB → T ≤ Y ^ ζ := hNiB
  have hWdec := hWdecN _ (hNB _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))))
  have hAm := hAmN _ (hNB _ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))))
  have hrhoH := hrhoHm _ (hNB _ (le_trans (le_max_right _ _) (le_max_left _ _)))
  obtain ⟨hlo, hup⟩ := cnegU4_Jm_logs (ε := ε) (Lν := Lstar * csampNu β) hP1 hY1 hYX hXY2 hζ0
    (by linarith only [hζτ, hτ1]) hε.le hε1.le hLsν
  have hXs0 : 0 < X ^ s := pow_pos hX0 _
  obtain ⟨Jm, hJm1, hJm2, hJm3, hJm4⟩ := hJmN _ (hNB _ (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) (X ^ s) (Y ^ (1 / 4 : ℝ))
    (Real.rpow_pos_of_pos hY0 _) hXs0 hlo hup
  have hρJ0 : 0 ≤ csampRho β ^ (Jm * csampW β ε (Y ^ ζ)) := pow_nonneg hρ0.le _
  have hYJ := cnegU4_rhoJ_low hY1 hX0 hXY2 hρJ0 hJm3
  have hfreq : ∀ jj : ℕ, (cnegHm β ε (Y ^ ζ) - 1) * csampW β ε (Y ^ ζ) ≤ jj →
      jj ≤ (Jm - 1) * csampW β ε (Y ^ ζ) → ∀ k : Fin (dimP β) → ℤ, k ≠ 0 →
        (‖k‖ : ℝ) ≤ (⌈csampQ β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ : ℕ) →
        csampRho β ^ (Jm * csampW β ε (Y ^ ζ)) * Y ^ (-(1 / 8 : ℝ)) ≤
          ‖cnegFreq β k jj‖ := fun jj h1 h2 =>
    hfreqN _ (hNB _ (le_trans (le_max_left _ _) (le_max_left _ _))) Y Jm hY1 hYJ jj h1
      (h2.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hRlow : ∀ x : ℝ, 1 + 2 * s * Ca ≤ x →
      x ^ s / (2 * csmp4Bp P) ≤ csmp2PolyR s (csmp4A P) (csmp4Bp P) x := fun x hx =>
    cnegT_polyR_ge hP1 hBp hCa has hx
  have hx₁ : 1 + 2 * s * Ca ≤ X := hYCa.trans hYX
  have hentry : 2 * Fβ < Y ^ (1 / 4 : ℝ) / (2 * csmp4Bp P) := by
    have h := csmp4_le_rpow_of (by positivity) (by norm_num) hYent
    have hB0 : (0 : ℝ) < csmp4Bp P := by exact_mod_cast hBp
    rw [lt_div_iff₀ (by positivity)]
    have e : 2 * Fβ * (2 * (csmp4Bp P : ℝ)) = 4 * csmp4Bp P * Fβ := by ring
    linarith only [h, e]
  have hbig3 : 1 ≤ (csmp4A P s : ℝ) / csmp4Bp P * Y ^ (1 / 8 - ζ / 4) := by
    have h := csmp4_le_rpow_of (inv_nonneg.mpr hlc1.le) hζ8 hYlc1
    have e : (csmp4A P s : ℝ) / csmp4Bp P = lc1 := rfl
    rw [e]
    calc (1 : ℝ) = lc1 * lc1⁻¹ := (mul_inv_cancel₀ hlc1.ne').symm
      _ ≤ lc1 * Y ^ (1 / 8 - ζ / 4) := mul_le_mul_of_nonneg_left h hlc1.le
  have hbig4 : 2 * csampQ β ε (Y ^ ζ) ^ 10 * cnegSDualM β * (Y ^ ζ) ^ (-1 : ℝ) *
      ((csmp4A P s : ℝ) / csmp4Bp P * (Y ^ ζ) ^ (1 / 1000 : ℝ)) ≤
        (2 * Y) ^ (-(ζ / 4)) :=
    cnegU4_big4 hY1 rfl hζ0 (by linarith only [hζτ, hτ1]) hε1.le (by linarith only [hQ2]) hQN
      hdM hlc1.le (by
        have e : (4 * cnegSDualM β * ((csmp4A P s : ℝ) / csmp4Bp P)) ^ 2 = N₁₁ := rfl
        rw [e]; exact hNB _ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_max_right _ _))))
  have hrep := cnegT_typeI_long hP hd hcode lam P hPI hP1 hlead S k hυ hL jstar b θ Q₀ hQ₀ m₁
    hm₁ (X := X) (Y := Y) (N := Y ^ ζ) rfl hε hε1.le hXY hY1 hXY2 Jf Anat L hAY hLY hAL hsub
    hdiff hDst1 bad htr hYnn hw hPLH (abs_nonneg Cw) hcw read cellBad hvol' hread hκ hcξ hCξ
    hcell hκN hcellN hδsp hsp hRmono (by linarith only [hYx₀]) hCR0 hCR hjjJ hYJS hTN hDstN
    hA1H hW0 hr₀ hQ2 hQN hNQ hNHW hHW hUW hcnt hYL₀ hYL₀N hbig1 hbig2 hwmY hζ0
    (by linarith only [hζτ, hτ1]) hζK5 hτ1 hεd hεκ hεκN hms hWdec hAm Jm hJm1 hJm2 hJm3 hJm4
    hRlow hx₁ hentry hfreq hrhoH hbig3 hbig4 hcntN
  refine cnegS_rep_mono hrep ?_
  exact cnegU4_final_I hY1 rfl hCbox hC2 hC2N hC3 hC4
    (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (min_le_left _ _) (min_le_right _ _))
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))) hcerr_half

end TypeI

section TypeII

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper: c:arithmetic-sampling, case (B), Type II boxes. -/
theorem cuni_typeII (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    (hwin : CTorWindowStatement β)
    (hsep : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → CNegSepTwoAtScale β ε N)
    (hF : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Real.exp (η * j) →
        csampRho β ^ j * Real.exp (-(δ * j)) ≤ ‖cnegFreq β k j‖)
    (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (hS : S.Nonempty) (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ)
    {bexp υ Lstar ζ : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar)
    (hb0 : 0 < bexp) (hb4 : bexp ≤ 1 / 4) (hζ0 : 0 < ζ)
    (hζb : ζ ≤ bexp * csmp3Zeta1 β P.natDegree)
    (hdυ : (dimP β : ℝ) * υ ≤ csmp3Kappa P.natDegree / 8)
    (hLsν : 3 * (P.natDegree : ℝ) ≤ Lstar * csampNu β * ζ * bexp) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
    ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ lam : ℝ → ℤ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k → ∀ jstar : Fin S.card,
    ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ),
            CNegLocalRep
              (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
              ε ((Y : ℝ) ^ ζ) k θ (ccharEnum S) Y
              (fun y => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y) *
                (starRingEnd ℂ) (cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₂ * y)))
              J.indices (e m₁ m₂) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set c : Fld β := 1 with hcdef
  have hc1 : ((c : Fld β) : ℝ) = 1 := by simp [hcdef]
  have hc : 0 < (c : ℝ) := by rw [hc1]; exact one_pos
  obtain ⟨hζ10, hζK5', hζK11', hK02⟩ := csmp4_K0_facts hP hd P.natDegree
  have hτ0 := csmp3Tau_pos P.natDegree
  have hτ1 := csmp3Tau_le hP1
  have hκs0 := csmp3Kappa_pos hP1
  have hρ0 := csep_rho_pos hP hd
  have hρ1 := csep_rho_lt_one hP hd
  have hν0 := csep_nu_pos hP hd
  have hν1 := csep_nu_le_one hP hd
  set s := P.natDegree with hs_def
  set ζ₁ := csmp3Zeta1 β s with hζ₁_def
  set τ := csmp3Tau s with hτ_def
  set K0 : ℝ := (csmp3K0 β s : ℝ) with hK0_def
  set d := dimP β with hd_def
  set κs := csmp3Kappa s with hκs_def
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hζ₁τ : ζ₁ ≤ τ := le_trans (le_mul_of_one_le_right hζ10.le (by linarith)) hζK5'
  have hζζ₁ : ζ ≤ ζ₁ := hζb.trans (mul_le_of_le_one_left hζ10.le (by linarith))
  have hζK5 : ζ * (K0 + 5) ≤ τ :=
    le_trans (mul_le_mul_of_nonneg_right hζζ₁ (by positivity)) hζK5'
  have hζK11 : ζ * K0 ^ 11 ≤ bexp / 200 := by
    calc ζ * K0 ^ 11 ≤ (bexp * ζ₁) * K0 ^ 11 := mul_le_mul_of_nonneg_right hζb (by positivity)
      _ = bexp * (ζ₁ * K0 ^ 11) := by ring
      _ ≤ bexp * τ := mul_le_mul_of_nonneg_left hζK11' hb0.le
      _ ≤ bexp * (1 / 200) := mul_le_mul_of_nonneg_left hτ1 hb0.le
      _ = bexp / 200 := by ring
  have hζbexp : ζ ≤ bexp / 100 := by
    calc ζ ≤ bexp * ζ₁ := hζb
      _ ≤ bexp * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hb0.le
      _ = bexp / 100 := by ring
  have hζ1 : ζ ≤ 1 / 100 := by linarith
  have hLs0 : 0 < Lstar := by
    have : 0 < 2 + 1 / csampNu β := by have := one_div_pos.mpr hν0; linarith
    linarith
  -- polynomial data
  have hBp := csmp4Bp_pos P
  have has := csmp4_A_pos hlead
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  obtain ⟨x₀, hx₀, hRmono⟩ := csmp4_polyR_mono hP1 hBp has
  obtain ⟨CR, hCR0, hCR⟩ := csmp4_polyR_le s (csmp4A P) hBp
  set JS : ℝ := (S.max' hS : ℝ) + 1 with hJS_def
  have hJS1 : 1 ≤ JS := by have := Nat.cast_nonneg (α := ℝ) (S.max' hS); linarith
  have hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS := fun j => by
    have h1 := S.le_max' _ (csmp4_ccharEnum_mem S j)
    have : (ccharEnum S j : ℝ) ≤ (S.max' hS : ℝ) := by exact_mod_cast h1
    linarith
  -- constants
  obtain ⟨δsp, hδsp, hsp⟩ := exists_spacing hP
  obtain ⟨cw, Cw, hcw, W₀, hwin'⟩ := csmp4_window hwin
  set η : ℝ := ζ * bexp / 12 with hη_def
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    have : ζ * bexp ≤ 1 := by
      have := mul_le_mul hζ1 hb4 hb0.le (by norm_num)
      linarith only [this]
    linarith
  set Aexp : ℝ := 3 / bexp with hAexp
  have hAexp0 : 0 < Aexp := by positivity
  have hAη : Aexp * η = ζ / 4 := by rw [hAexp, hη_def]; field_simp; ring
  obtain ⟨κ, L₀, cξ, Cξ, hκ, hcξ, hCξ, hcell⟩ := csmp4_cell_count (β := β) hP1 hη0 hη1
  obtain ⟨κN, L₀N, hκN, hcellN⟩ := cnegT_neg_cell_count (β := β) hP1 hη0 hη1
  obtain ⟨ε₀, hε₀, hbox⟩ := cnegU4_typeII_box hP hd hsep hP1 (csmp4Bp P) hBp (csmp4A P)
    (Ca := Ca) hJS1 (fun l hl => hCa l hl) (csmp4_hint hPI) has S.card Lstar
  obtain ⟨εf, hεf, hfl⟩ := cnegU4_freq_low hP hd hF (A := Aexp * (s : ℝ)) (by positivity)
  set κ' := min κ 1 with hκ'
  have hκ'0 : 0 < κ' := lt_min hκ one_pos
  have hκ'1 : κ' ≤ 1 := min_le_right _ _
  set κN' := min κN 1 with hκN'
  have hκN'0 : 0 < κN' := lt_min hκN one_pos
  have hκN'1 : κN' ≤ 1 := min_le_right _ _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA10 : (0 : ℝ) ≤ csampA1 β := Nat.cast_nonneg _
  refine ⟨min (min (min ε₀ (1 / 100)) (min (1 / (10 * ((csampA1 β : ℝ) + 1)))
      (min (1 / (2 * ((csampF2 β : ℝ) + 1))) (κ' / (40 * ((d : ℝ) + 1))))))
      (min εf (κN' / (40 * ((d : ℝ) + 1)))), by positivity, fun ε hε hεε₁ => ?_⟩
  simp only [lt_min_iff] at hεε₁
  obtain ⟨⟨⟨hεε₀, hε1⟩, hεA', hεF', hεκ'⟩, hεf', hεκN''⟩ := hεε₁
  have hεA : ε * (10 * ((csampA1 β : ℝ) + 1)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hεA'; linarith
  have hεF : ε * csampF2 β ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεF'
    linarith
  have hεd40 : ε * (40 * ((d : ℝ) + 1)) ≤ κ' := by
    rw [lt_div_iff₀ (by positivity)] at hεκ'; linarith
  have hεd40N : ε * (40 * ((d : ℝ) + 1)) ≤ κN' := by
    rw [lt_div_iff₀ (by positivity)] at hεκN''; linarith
  have hεκ : 10 * ε * d * ζ ≤ κ' / 4 := by
    have h1 : ε * d * ζ ≤ ε * d := mul_le_of_le_one_right (by positivity) (by linarith)
    linarith only [h1, hεd40, hε.le]
  have hεκN : 10 * ε * d * ζ ≤ κN' / 4 := by
    have h1 : ε * d * ζ ≤ ε * d := mul_le_of_le_one_right (by positivity) (by linarith)
    linarith only [h1, hεd40N, hε.le]
  have hεd : ε * d ≤ 1 / 40 := by linarith only [hεd40, hκ'1, hε.le]
  -- scale facts
  obtain ⟨Cbox, Y₀b, hCbox, hY₀b, hbox'⟩ := hbox ε hε hεε₀.le ζ hζ0 hζζ₁
  obtain ⟨N₁, hN₁, hDT⟩ := csmp4_DT_le hP hd c hε hεF hε1.le (csmp4Bp P)
  obtain ⟨N₂, hN₂, hr0⟩ := csmp4_window_r0 hP hε hεA
  obtain ⟨N₃, hN₃, hcs⟩ := cloc_scale hP hε 2 (by norm_num)
  obtain ⟨N₄, hN₄, hpf⟩ := csmp3_pow_facts hP hε W₀
  obtain ⟨N₅, hN₅, hsc⟩ := csmp3_scale hP hε 0
  set Nthr := max (max N₁ N₂) (max N₃ (max N₄ N₅)) with hNthr_def
  have hNthr1 : 1 ≤ Nthr := le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  -- scale facts of case (B)
  obtain ⟨N₆, hfreqN⟩ := hfl ε hε hεf'.le
  obtain ⟨N₇, hN₇, hrhoHm⟩ := cnegS_rho_pow_le hP hd hε
  obtain ⟨N₈, hWdecN⟩ := cnegU4_Wdec hP hε
  obtain ⟨N₉, hAmN⟩ := cnegU4_Am hP hd hε hεA
  obtain ⟨N₁₀, hJmN⟩ := cnegU4_Jm hP hd hε Lstar
  set lc1 : ℝ := (csmp4A P s : ℝ) / csmp4Bp P with hlc1_def
  have hlc1 : 0 < lc1 := by
    have : (0 : ℝ) < csmp4A P s := by exact_mod_cast has
    have : (0 : ℝ) < csmp4Bp P := by exact_mod_cast hBp
    positivity
  set N₁₁ : ℝ := (6 * cnegSDualM β * lc1) ^ 2 with hN₁₁
  set NthrB := max (max N₆ N₇) (max (max N₈ N₉) (max N₁₀ N₁₁)) with hNthrB_def
  have hNthrB1 : 1 ≤ NthrB := le_trans hN₇ (le_trans (le_max_right _ _) (le_max_left _ _))
  -- constants of the error
  set lc0 : ℝ := (csmp4A P s : ℝ) / (csmp4Bp P * (c : ℝ)) with hlc0_def
  have hlc0 : 0 < lc0 := by
    have : (0 : ℝ) < csmp4A P s := by exact_mod_cast has
    have : (0 : ℝ) < csmp4Bp P := by exact_mod_cast hBp
    positivity
  set Cw' := |Cw| with hCw'
  set Ccnt : ℝ := Lstar * (2 / ε) + 1 with hCcnt
  set CcntN : ℝ := Lstar * (2 / ε) + 2 with hCcntN
  set ξ : ℝ := min (ζ * ε * cw / 2) (min (κ' / 4) (κN' / 4)) / Aexp with hξ_def
  have hξ0 : 0 < ξ := by positivity
  have hAξ : Aexp * ξ = min (ζ * ε * cw / 2) (min (κ' / 4) (κN' / 4)) := by
    rw [hξ_def]; field_simp
  obtain ⟨Cdiv, hCdiv1, hCdiv⟩ := csamp_divisor_bound hξ0
  set K2 : ℝ := (S.card : ℝ) * Ccnt * 64 ^ d * Cw' * Cdiv * (β ^ cw + 2 ^ d) with hK2
  set K2N : ℝ := (S.card : ℝ) * CcntN * 64 ^ d * Cw' * Cdiv * (β ^ cw + 2 ^ d) with hK2N
  have hK20 : 0 ≤ K2 := by
    have : 0 ≤ Ccnt := by positivity
    have : 0 ≤ Cdiv := by linarith
    positivity
  have hK2N0 : 0 ≤ K2N := by
    have : 0 ≤ CcntN := by positivity
    have : 0 ≤ Cdiv := by linarith
    positivity
  have hdM := cnegS_dualM_nonneg (β := β)
  set C3 : ℝ := 3 * (2 * S.card : ℝ) * ((2 * CR * 9 ^ s + 1 + δsp) / δsp) with hC3
  set C4 : ℝ := 3 * (2 * S.card : ℝ) * (d : ℝ) * (2 * CR * 9 ^ s * cnegSDualM β + 1) with hC4
  have hC30 : 0 ≤ C3 := by positivity
  have hC40 : 0 ≤ C4 := by positivity
  set cerr : ℝ := min (min (2 * ζ) (ζ * ε * cw / 2))
    (min (min (κ' / 2) (κN' / 2)) (min (ζ * κs / 4) (1 / 2))) with hcerr
  have hcerr0 : 0 < cerr := by positivity
  have hζ8 : 0 < 1 / 8 - ζ / 4 := by linarith only [hζ1]
  set Fβ : ℝ := (⌊β⌋₊ : ℝ) / (1 - csampRho β) with hFβ
  have hFβ0 : 0 ≤ Fβ := div_nonneg (Nat.cast_nonneg _) (by linarith)
  set Y₀P : ℝ := max (max (max Y₀b (Nthr ^ (1 / ζ))) (max (x₀ + 1) JS))
    (max (max L₀ 9) (max ((16 * lc0 * Cξ) ^ (1 / η))
      ((2 ^ d / (lc0 * cξ)) ^ (1 / η)))) with hY₀P_def
  set Y₀B : ℝ := max (max (NthrB ^ (1 / ζ)) L₀N) (max (max (1 + 2 * s * Ca)
    (lc1⁻¹ ^ (1 / (1 / 8 - ζ / 4)))) ((4 * csmp4Bp P * Fβ + 1) ^ (1 / (1 / 4 : ℝ))))
    with hY₀B_def
  set Y₀ : ℝ := max Y₀P Y₀B with hY₀_def
  have hY₀1 : 1 ≤ Y₀ := le_trans hY₀b (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))))
  set X₀ : ℝ := (max 16 (2 * Y₀)) ^ (1 / bexp) with hX₀_def
  have hX₀1 : 1 ≤ X₀ := Real.one_le_rpow (le_trans (by norm_num) (le_max_left _ _))
    (by positivity)
  refine ⟨(Cbox + C3 + C4 + 3) + 24 * K2 + 24 * K2N + 6, cerr, X₀, by positivity, hcerr0, hX₀1,
    fun lam X hX b θ Q₀ hQ₀ jstar M Yn hM hYn hMX hYX hMY1 hMY2 => ?_⟩
  -- the scale `X`
  have hX1 : 1 ≤ X := le_trans hX₀1 hX
  have hXb : max 16 (2 * Y₀) ≤ X ^ bexp := by
    have h1 : X₀ ^ bexp ≤ X ^ bexp := Real.rpow_le_rpow (by linarith) hX hb0.le
    have h2 : X₀ ^ bexp = max 16 (2 * Y₀) := by
      rw [hX₀_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hb0.ne', Real.rpow_one]
    linarith
  have hv16 : 16 ≤ X ^ bexp := le_trans (le_max_left _ _) hXb
  set Y : ℝ := (Yn : ℝ) with hYdef
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hY₀Y : Y₀ ≤ Y := by
    have := le_trans (le_max_right _ _) hXb
    linarith
  have hYge : ∀ T : ℝ, T ≤ Y₀P → T ≤ Y := fun T hT =>
    le_trans (le_trans hT (le_max_left _ _)) hY₀Y
  have hYgeB : ∀ T : ℝ, T ≤ Y₀B → T ≤ Y := fun T hT =>
    le_trans (le_trans hT (le_max_right _ _)) hY₀Y
  have hY1 : 1 ≤ Y := le_trans hY₀1 hY₀Y
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hYb : Y₀b ≤ Y := hYge _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _)))
  have hYN : Nthr ^ (1 / ζ) ≤ Y := hYge _ (le_trans (le_max_right _ _) (le_trans
    (le_max_left _ _) (le_max_left _ _)))
  have hYx₀ : x₀ + 1 ≤ Y := hYge _ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _)))
  have hYJS : JS ≤ Y := hYge _ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _)))
  have hYL₀ : L₀ ≤ Y := hYge _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _)))
  have hY9 : 9 ≤ Y := hYge _ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _)))
  have hYb1 : (16 * lc0 * Cξ) ^ (1 / η) ≤ Y := hYge _ (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hYb2 : (2 ^ d / (lc0 * cξ)) ^ (1 / η) ≤ Y := hYge _ (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hYNB : NthrB ^ (1 / ζ) ≤ Y := hYgeB _ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hYL₀N : L₀N ≤ Y := hYgeB _ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hYCa : 1 + 2 * s * Ca ≤ Y := hYgeB _ (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hYlc1 : lc1⁻¹ ^ (1 / (1 / 8 - ζ / 4)) ≤ Y := hYgeB _ (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hYent : (4 * csmp4Bp P * Fβ + 1) ^ (1 / (1 / 4 : ℝ)) ≤ Y :=
    hYgeB _ (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hΛA, hMK⟩ := csmp4_scaleII hb0 hb4 hX1 (by linarith only [hY9]) hMr hYX hMX hMY2 hv16
    (mul_nonneg hζ0.le (by positivity)) hζK11
  set Λ : ℝ := (M : ℝ) * Y with hΛ
  have hYΛ : Y ≤ Λ := le_mul_of_one_le_left hY0.le hMr
  have hΛ1 : 1 ≤ Λ := le_trans hY1 hYΛ
  have hΛ0 : 0 < Λ := by linarith
  have hΛA' : Λ ≤ Y ^ Aexp := by linarith only [hΛA, hΛ0]
  -- the scale `N = Y^ζ`
  have hNthr : Nthr ≤ Y ^ ζ := csmp4_le_rpow_of (by linarith only [hNthr1]) hζ0 hYN
  have hNi : ∀ T : ℝ, T ≤ Nthr → T ≤ Y ^ ζ := fun T hT => le_trans hT hNthr
  have hNthrB : NthrB ≤ Y ^ ζ := csmp4_le_rpow_of (by linarith only [hNthrB1]) hζ0 hYNB
  have hNB : ∀ T : ℝ, T ≤ NthrB → T ≤ Y ^ ζ := fun T hT => le_trans hT hNthrB
  obtain ⟨-, hTN, hDstN, -, -⟩ := hDT _ (hNi _ (le_trans (le_max_left _ _)
    (le_max_left _ _)))
  obtain ⟨hA1H, hW0, hr₀⟩ := hr0 _ (hNi _ (le_trans (le_max_right _ _) (le_max_left _ _)))
  obtain ⟨hN1, hW1, hWle, -, hQ2, hQN, hNQ, hlogQlo, hlogQ⟩ := hcs _ (hNi _ (le_trans
    (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨hW₀, -, hNHW, -⟩ := hpf _ (hNi _ (le_trans (le_max_left _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))))
  obtain ⟨-, -, -, -, -, hHWlt, -⟩ := hsc _ (hNi _ (le_trans (le_max_right _ _) (le_trans
    (le_max_right _ _) (le_max_right _ _))))
  have hQ1 : 1 ≤ csampQ β ε (Y ^ ζ) := by linarith only [hQ2]
  have hQ0 : 0 < csampQ β ε (Y ^ ζ) := by linarith only [hQ2]
  -- the window
  obtain ⟨read, cellBad, hvol, hread⟩ := hwin' ε (Y ^ ζ) hW₀
  have hvol' : volume (⋃ g ∈ cellBad, ctorCell ⌈csampQ β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (Cw' * csampQ β ε (Y ^ ζ) ^ (-cw)) :=
    hvol.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self Cw)
      (Real.rpow_nonneg hQ0.le _)))
  -- the terminal label
  set δ : ℝ := bexp / 200 with hδ_def
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 800 := by rw [hδ_def]; linarith only [hb4]
  have hsA : (s : ℝ) * Aexp ≤ Lstar * csampNu β * ζ := by
    rw [hAexp, mul_div_assoc', div_le_iff₀ hb0]; linarith only [hLsν]
  have hsA' : (s : ℝ) * Aexp ≤ Lstar * ζ := by
    have : Lstar * csampNu β * ζ ≤ Lstar * ζ := by
      have := mul_le_mul_of_nonneg_left hν1 (mul_nonneg hLs0.le hζ0.le)
      linarith only [this]
    linarith only [hsA, this]
  obtain ⟨Jt, hHJ, hJU, hJt1, hJt2⟩ := cnegU4_JtII hP hs1 hY1 hYΛ hΛA' hζ0 hζ1 hε1.le hδ0 hδ1
    hLs0 hsA' hW1 hWle hHWlt
  have hJ' : Jt ≤ csampH β ε (Y ^ ζ) + clocUpperCount
      (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε (Y ^ ζ) := by
    show Jt ≤ _ + (csampUpperCount β Lstar ε (Y ^ ζ) - _)
    omega
  have hU2 : (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) ≤ Lstar * (2 / ε) + 1 := by
    have hlq0 : 0 ≤ Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ) :=
      mul_nonneg hLs0.le (le_trans (by positivity) hlogQlo)
    have h2 := Nat.ceil_lt_add_one hlq0
    have h3 : Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ) ≤ Lstar * (2 / ε) :=
      mul_le_mul_of_nonneg_left hlogQ hLs0.le
    have h4 : (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) =
        (⌈Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ)⌉₊ : ℝ) := rfl
    linarith only [h2, h3, h4]
  have hcnt : ((clocUpperCount (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
      hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ Ccnt := by
    have h1 : clocUpperCount (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) ≤ csampUpperCount β Lstar ε (Y ^ ζ) := Nat.sub_le _ _
    have h1' : ((clocUpperCount (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) := by
      exact_mod_cast h1
    linarith only [h1', hU2]
  have hcntN : ((cnegUpperCount (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
      hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ CcntN := by
    have h1 : cnegUpperCount (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) ≤ csampUpperCount β Lstar ε (Y ^ ζ) + 1 := Nat.sub_le _ _
    have h1' : ((cnegUpperCount (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (Y ^ ζ) : ℕ) : ℝ) ≤ (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) + 1 := by
      exact_mod_cast h1
    linarith only [h1', hU2]
  -- the grid denominator
  have hQ10 : (1024 : ℝ) ≤ csampQ β ε (Y ^ ζ) ^ (10 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ2 10
    norm_num at this ⊢; linarith only [this]
  have hR16 : 16 ≤ ⌈csampQ β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ := by
    have : (16 : ℝ) ≤ ⌈csampQ β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ :=
      le_trans (by linarith only [hQ10]) (Nat.le_ceil _)
    exact_mod_cast this
  have hRle : (⌈csampQ β ε (Y ^ ζ) ^ (10 : ℕ)⌉₊ : ℝ) ≤ 2 * csampQ β ε (Y ^ ζ) ^ 10 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ csampQ β ε (Y ^ ζ) ^ (10 : ℕ) by positivity)
    linarith only [this, hQ10]
  -- the positive grid-bad error
  have hηδ : 2 * η + 10 * ε * (d : ℝ) * ζ ≤ δ := by
    have e1 : 2 * η = ζ * bexp / 6 := by rw [hη_def]; ring
    have e2 : ζ * bexp ≤ bexp / 100 := by
      have := mul_le_mul_of_nonneg_right hζ1 hb0.le
      linarith only [this]
    have e3 : 10 * ε * d * ζ ≤ ζ / 4 := by
      have := mul_le_mul_of_nonneg_right hεd hζ0.le
      linarith only [this]
    rw [hδ_def]; linarith only [e1, e2, e3, hζbexp, hb0]
  have hξ1 : Aexp * ξ ≤ ζ * ε * cw / 2 := by rw [hAξ]; exact min_le_left _ _
  have hξ2 : Aexp * ξ ≤ κ' / 4 := by rw [hAξ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hξ2N : Aexp * ξ ≤ κN' / 4 := by
    rw [hAξ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hTpos := cnegU4_posPairs hP
    (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) (csmp4A P)
    (csmp4Bp P) hBp has (ccharEnum S) b hc Yn hζ0 hε hε1.le (csmp4_R0 hQ2) hR16 hRle cellBad
    (abs_nonneg Cw) hcw.le hvol' hκ hcξ hCξ hcell Jt M hM hYn hYL₀ hNHW hJt1 hQ1 hQN hNQ hAη
    hη0 hη1 (show η ≤ (s : ℝ) by linarith only [hη1, hs1]) hηδ hYb1 hYb2 hξ0 hCdiv1 hCdiv hεκ
    hΛA hξ1 hξ2 hcnt
  -- the facts of case (B)
  have hWdec := hWdecN _ (hNB _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))))
  have hAm := hAmN _ (hNB _ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))))
  have hrhoH := hrhoHm _ (hNB _ (le_trans (le_max_right _ _) (le_max_left _ _)))
  obtain ⟨hlo, hup⟩ := cnegU4_Jm_logsII (ε := ε) (Lν := Lstar * csampNu β) (A := Aexp) hP1 hY1
    hYΛ hΛA' hζ0 hζ1 hε1.le hsA
  obtain ⟨Jm, hJm1, hJm2, hJm3, hJm4⟩ := hJmN _ (hNB _ (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) (Λ ^ s) (Y ^ (1 / 4 : ℝ))
    (Real.rpow_pos_of_pos hY0 _) (pow_pos hΛ0 _) hlo hup
  have hRlow : ∀ x : ℝ, 1 + 2 * s * Ca ≤ x →
      x ^ s / (2 * csmp4Bp P) ≤ csmp2PolyR s (csmp4A P) (csmp4Bp P) x := fun x hx =>
    cnegT_polyR_ge hP1 hBp hCa has hx
  have hentry : 2 * Fβ < Y ^ (1 / 4 : ℝ) / (2 * csmp4Bp P) := by
    have h := csmp4_le_rpow_of (by positivity) (by norm_num) hYent
    have hB0 : (0 : ℝ) < csmp4Bp P := by exact_mod_cast hBp
    rw [lt_div_iff₀ (by positivity)]
    have e : 2 * Fβ * (2 * (csmp4Bp P : ℝ)) = 4 * csmp4Bp P * Fβ := by ring
    linarith only [h, e]
  have hbig3 : 1 ≤ lc1 * Y ^ (1 / 8 - ζ / 4) := by
    have h := csmp4_le_rpow_of (inv_nonneg.mpr hlc1.le) hζ8 hYlc1
    calc (1 : ℝ) = lc1 * lc1⁻¹ := (mul_inv_cancel₀ hlc1.ne').symm
      _ ≤ lc1 * Y ^ (1 / 8 - ζ / 4) := mul_le_mul_of_nonneg_left h hlc1.le
  have hbig6 : (6 * cnegSDualM β * lc1) ^ 2 ≤ Y ^ ζ :=
    hNB _ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hTneg := cnegU4_negPairs hP hd
    (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) (csmp4A P)
    (csmp4Bp P) hBp has (ccharEnum S) b (csmp4_hint hPI) Yn hζ0.le hε1.le (csmp4_R0 hQ2) hR16
    hRle cellBad (abs_nonneg Cw) hcw.le hvol' hκN hcellN Jm M hM hYn hYL₀N
    (hfreqN _ (hNB _ (le_trans (le_max_left _ _) (le_max_left _ _)))) hJm3 hrhoH hQ1 hQN hNQ
    hAη hη0 hη1 (show η ≤ (s : ℝ) by linarith only [hη1, hs1]) hbig3 hbig6 hξ0 hCdiv1 hCdiv
    hεκN hΛA hξ1 hξ2N hcntN hε.le
  -- the good pairs
  have hMK' : (Y ^ ζ) ^ (K0 ^ 11) ≤ (M : ℝ) := by
    rw [← Real.rpow_mul hY0.le]; exact hMK
  obtain ⟨good, -, hgcard, hgood⟩ := hbox' Y hYb
    (ccharShape β s hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) rfl rfl rfl rfl
    (fun h => hS1 h) hυ.1.le hdυ (show (2 : ℝ) ≤ 2 from le_rfl) (show (1 : ℝ) ≤ 1 from le_rfl)
    (show (2 : ℝ) ≤ 2 from le_rfl) (show (1 : ℝ) ≤ 1 from le_rfl)
    (show (1 : ℝ) ≤ 1 from le_rfl) (ccharEnum S) hjjJ (csmp4_ccharEnum_injective S) M (M : ℤ)
    hMK' (by exact_mod_cast hM)
  -- the long-box scale facts
  have hΛδ : ((M : ℝ) * Yn) ^ δ ≤ (Yn : ℝ) ^ (2 * (1 / 100 : ℝ)) := by
    have h1 : ((M : ℝ) * Y) ^ δ ≤ (Y ^ Aexp) ^ δ := Real.rpow_le_rpow hΛ0.le hΛA' hδ0
    have h2 : (Y ^ Aexp) ^ δ = Y ^ (3 / 200 : ℝ) := by
      rw [← Real.rpow_mul hY0.le, hAexp, hδ_def]; congr 1; field_simp
    have h3 : Y ^ (3 / 200 : ℝ) ≤ Y ^ (2 * (1 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    exact h1.trans (h2.le.trans h3)
  have hwmY : 3 * (Y ^ ζ) ^ (3 : ℝ) * Y ^ (2 * τ) ≤ Y := by
    have h3 : (3 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := csmp4_le_rpow_of (by norm_num) (by norm_num) (by
      rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith only [hY9])
    have h1 : (Y ^ ζ) ^ (3 : ℝ) * Y ^ (2 * τ) = Y ^ (3 * ζ + 2 * τ) := by
      rw [← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]; ring_nf
    have hζτ : ζ ≤ τ := le_trans (le_mul_of_one_le_right hζ0.le (by linarith only [hK02]))
      hζK5
    have h2 : Y ^ (3 * ζ + 2 * τ) ≤ Y ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hζτ, hτ1])
    have h4 : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
      rw [← Real.rpow_add hY0]; norm_num
    have h5 : 0 ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hY0.le _
    calc 3 * (Y ^ ζ) ^ (3 : ℝ) * Y ^ (2 * τ) = 3 * Y ^ (3 * ζ + 2 * τ) := by rw [mul_assoc, h1]
      _ ≤ 3 * Y ^ (1 / 2 : ℝ) := by linarith only [h2]
      _ ≤ Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h3 h5
      _ = Y := h4
  have hζK : ζ * K0 ^ 11 ≤ 1 / 2 := le_trans hζK11 (by linarith only [hb4, hδ1])
  exact cnegU4_typeII_pairs hP hd hcode lam P hPI hP1 hlead S k hυ hL jstar b θ Q₀ hQ₀ hε
    hε1.le hζ0.le M Yn hM hY1 good hgcard hgood hCbox read cellBad hread hδsp hsp hRmono
    (by linarith only [hYx₀]) hCR0 hCR hjjJ hYJS hTN hDstN hA1H hW0 hr₀ hQ2 hQN Jt hHJ hJ'
    hJt2 hΛδ hwmY hζK5 hζK hτ1 hWdec hAm Jm hJm1 hJm2 hJm3 hJm4 hRlow hYCa hentry hK20 hK2N0
    hTpos hTneg (le_trans (min_le_left _ _) (min_le_right _ _))
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))

end TypeII

section MainTheorems

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset

/-- Paper: c:arithmetic-sampling, case (B), for the full preperiod score, assuming the weak
finiteness property of Barge, c:small-coefficients, and part 2 of c:pisot-separation in
case (B) from c:small-coefficients. -/
theorem cuni_sampling (hW : WeakFiniteness) (hS : CSmallCoefficientsStatement)
    (hSep : CNegSepTwoFromSmallCoefficients) :
    ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CUniSamplingStatement β := by
  intro β _ hP hint hcase P hPI hP1 hlead S hSn hS1 k
  have hd := two_le_dimP (β := β) hint
  have hcode := ctor_code_statement hP
  have hwin := ctor_window hW hP
  have hsep := hSep hS.1 β hP hint hcase
  have hF := hS.2 β hP hint
  have hν0 := csep_nu_pos hP hd
  obtain ⟨hζ10, -, -, -⟩ := csmp4_K0_facts hP hd P.natDegree
  have hτ1 := csmp3Tau_le hP1
  obtain ⟨-, hζK5', -, -⟩ := csmp4_K0_facts hP hd P.natDegree
  have hκs0 := csmp3Kappa_pos hP1
  have hκs1 := csmp3Kappa_le hP1
  set s := P.natDegree with hs_def
  set ζ₁ := csmp3Zeta1 β s with hζ₁_def
  set d := dimP β with hd_def
  set κs := csmp3Kappa s with hκs_def
  set ν := csampNu β with hν_def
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
  set Lstar : ℝ := 3 + |1 / ν| + 3 * s / (ν * ζ₂ * bexp) + 2 * s / (ν * ζ₁) with hLstar
  have hL1 : 0 ≤ 3 * (s : ℝ) / (ν * ζ₂ * bexp) := by positivity
  have hL2 : 0 ≤ 2 * (s : ℝ) / (ν * ζ₁) := by positivity
  have hL : 2 + 1 / ν < Lstar := by
    have := le_abs_self (1 / ν)
    rw [hLstar]; linarith
  have hLsI : 2 * (s : ℝ) ≤ Lstar * ν * ζ₁ := by
    have h1 : 2 * (s : ℝ) / (ν * ζ₁) * (ν * ζ₁) = 2 * s := by field_simp
    have h2 : (2 * (s : ℝ) / (ν * ζ₁)) * (ν * ζ₁) ≤ Lstar * (ν * ζ₁) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hLstar]
      have := abs_nonneg (1 / ν)
      linarith
    rw [mul_assoc]; linarith
  have hLsII : 3 * (s : ℝ) ≤ Lstar * ν * ζ₂ * bexp := by
    have h1 : 3 * (s : ℝ) / (ν * ζ₂ * bexp) * (ν * ζ₂ * bexp) = 3 * s := by field_simp
    have h2 : (3 * (s : ℝ) / (ν * ζ₂ * bexp)) * (ν * ζ₂ * bexp) ≤
        Lstar * (ν * ζ₂ * bexp) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hLstar]
      have := abs_nonneg (1 / ν)
      linarith
    have e : Lstar * ν * ζ₂ * bexp = Lstar * (ν * ζ₂ * bexp) := by ring
    rw [e]; linarith
  refine ⟨bexp, hb0, hb4, ζ₁, ζ₂, hζ10, hζ₂0, υ, Lstar, 1, 2, 1, 1, hυ, hL, ?_⟩
  obtain ⟨ε₁, hε₁, hI⟩ := cuni_typeI hP hd hcode hwin hsep hF P hPI hP1 hlead S hSn hS1 k
    hυ hL hb0 hb4 hbζ (by linarith only [hdυ, hκs1]) hLsI
  obtain ⟨ε₂, hε₂, hII⟩ := cuni_typeII hP hd hcode hwin hsep hF P hPI hP1 hlead S hSn hS1
    k (ζ := ζ₂) hυ hL hb0 hb4 hζ₂0 le_rfl (by linarith only [hdυ, hκs0]) hLsII
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεlt => ?_⟩
  obtain ⟨C₁', c₁', X₁, hC₁', hc₁', hX₁, hI'⟩ := hI ε hε (lt_of_lt_of_le hεlt (min_le_left _ _))
  obtain ⟨C₂', c₂', X₂, hC₂', hc₂', hX₂, hII'⟩ :=
    hII ε hε (lt_of_lt_of_le hεlt (min_le_right _ _))
  refine ⟨max C₁' C₂', min c₁' c₂', max X₁ X₂, lt_min hc₁' hc₂',
    fun lam _ X hX b θ Q₀ hQ₀ jstar => ⟨fun m₁ hm₁ hm₁X J => ?_, fun M Y hM hY hMX hYX hMY1 hMY2 => ?_⟩⟩
  · have hX1 : 1 ≤ X := le_trans hX₁ (le_trans (le_max_left _ _) hX)
    have hm₁0 : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
    have hmX : (m₁ : ℝ) ≤ X := by
      refine hm₁X.trans ?_
      calc X ^ (2 * bexp) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X := Real.rpow_one X
    have hY1 : 1 ≤ X / m₁ := by rw [le_div_iff₀ hm₁0]; linarith
    refine cnegS_rep_mono (hI' lam X (le_trans (le_max_left _ _) hX) b θ Q₀ hQ₀ jstar m₁ hm₁ hm₁X J)
      ?_
    have := csmp4_err_mono (A := 1) hY1 hC₁' (le_max_left C₁' C₂') (min_le_left c₁' c₂')
      zero_le_one
    simpa using this
  · obtain ⟨bad, hbad, e, he0, hesum, hrep⟩ :=
      hII' lam X (le_trans (le_max_right _ _) hX) b θ Q₀ hQ₀ jstar M Y hM hY hMX hYX hMY1 hMY2
    have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hmono := csmp4_err_mono (A := (M : ℝ) ^ 2) hY1 hC₂' (le_max_right C₁' C₂')
      (min_le_right c₁' c₂') (sq_nonneg _)
    exact ⟨bad, hbad.trans hmono, e, he0, hesum.trans hmono, hrep⟩

end MainTheorems

section Box

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Transfer

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 1000000 in
/-- Paper: c:pisot-character (proof), the Type I and averaged Type II local savings, uniform
in the shifts, the frequencies, the twist and the distinguished copy. -/
theorem cuni_box_bounds (hβ : 1 < β) (hloc : CNegLocalStatement β)
    (hsamp : CUniSamplingStatement β) (P : Polynomial ℚ)
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (hS : S.Nonempty) (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ) :
    ∃ bexp κ Cb Z₀ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ 0 < κ ∧ κ ≤ 1 ∧ 1 ≤ Z₀ ∧
      ∀ lam : ℝ → ℤ, lam 0 = 0 →
      CNegBoxBounds (ccharPreperiodScore β lam) (resonanceD β) P S k bexp κ Cb Z₀ := by
  obtain ⟨bexp, hb0, hb1, ζ₁, ζ₂, hζ₁, hζ₂, υ, Lstar, sB, Cd, C1, CF, hυ, hL, ε₁, hε₁, hs⟩ :=
    hsamp P hPint hP1 hlead S hS hS1 k
  -- the local theorem for every shape
  have hlI := fun j : Fin S.card => cneg_box_of_local hloc
    (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card j υ Lstar sB Cd C1 CF hυ hL) k
  have hlII := fun j : Fin S.card => cneg_box_of_local hloc
    (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card j υ Lstar sB Cd C1 CF hυ hL) k
  choose ε₀I hε₀I hlocI using hlI
  choose ε₀II hε₀II hlocII using hlII
  -- the fixed exponent ε
  set a : Fin S.card → ℝ := fun j => min (ε₀I j) (ε₀II j) with ha
  have ha0 : ∀ j, 0 < a j := fun j => lt_min (hε₀I j) (hε₀II j)
  set ε : ℝ := 1 / (1 / ε₁ + ∑ j, 1 / a j) / 2 with hεdef
  have hε1' : 0 < 1 / ε₁ := one_div_pos.mpr hε₁
  have hεpos : 0 < ε := by
    have := cchar_inv_sum_pos a ha0 hε1'; rw [hεdef]; positivity
  have hεa : ∀ j, ε < a j := fun j => by
    have := cchar_inv_sum_le a ha0 hε1' j; rw [hεdef]; linarith [ha0 j]
  have hεI : ∀ j, ε < ε₀I j := fun j => (hεa j).trans_le (min_le_left _ _)
  have hεII : ∀ j, ε < ε₀II j := fun j => (hεa j).trans_le (min_le_right _ _)
  have hεε₁ : ε < ε₁ := by
    have := cchar_inv_sum_le_inv a ha0 hε1'
    rw [one_div_one_div] at this; rw [hεdef]; linarith
  choose CI c₄I N₀I hc₄I hbI using fun j => hlocI j ε hεpos (hεI j)
  choose CII c₄II N₀II hc₄II hbII using fun j => hlocII j ε hεpos (hεII j)
  obtain ⟨Cerr, cerr, X₀, hcerr, hsX⟩ := hs ε hεpos hεε₁
  -- uniform local constants
  set Cl : ℝ := ∑ j, |CI j| + ∑ j, |CII j| with hCl
  set cm : Fin S.card → ℝ := fun j => min (c₄I j) (c₄II j) with hcm
  have hcm0 : ∀ j, 0 < cm j := fun j => lt_min (hc₄I j) (hc₄II j)
  set cl : ℝ := 1 / (1 + ∑ j, 1 / cm j) with hcldef
  have hcl0 : 0 < cl := cchar_inv_sum_pos cm hcm0 one_pos
  have hclI : ∀ j, cl ≤ c₄I j := fun j => (cchar_inv_sum_le cm hcm0 one_pos j).trans (min_le_left _ _)
  have hclII : ∀ j, cl ≤ c₄II j :=
    fun j => (cchar_inv_sum_le cm hcm0 one_pos j).trans (min_le_right _ _)
  set Nl : ℝ := ∑ j, |N₀I j| + ∑ j, |N₀II j| with hNl
  have hCl0 : 0 ≤ Cl := add_nonneg (cchar_abs_sum_nonneg _) (cchar_abs_sum_nonneg _)
  have hCIl : ∀ j, CI j ≤ Cl := fun j => (cchar_le_abs_sum CI j).trans
    (le_add_of_nonneg_right (cchar_abs_sum_nonneg _))
  have hCIIl : ∀ j, CII j ≤ Cl := fun j => (cchar_le_abs_sum CII j).trans
    (le_add_of_nonneg_left (cchar_abs_sum_nonneg _))
  have hNIl : ∀ j, N₀I j ≤ Nl := fun j => (cchar_le_abs_sum N₀I j).trans
    (le_add_of_nonneg_right (cchar_abs_sum_nonneg _))
  have hNIIl : ∀ j, N₀II j ≤ Nl := fun j => (cchar_le_abs_sum N₀II j).trans
    (le_add_of_nonneg_left (cchar_abs_sum_nonneg _))
  -- exponents and constants
  set s : ℝ := min (ζ₁ * ε * cl) (min (ζ₂ * ε * cl) (4 * cerr)) with hsdef
  have hs0 : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hs1 : s ≤ ζ₁ * ε * cl := min_le_left _ _
  have hs2 : s ≤ ζ₂ * ε * cl := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ 4 * cerr := (min_le_right _ _).trans (min_le_right _ _)
  set κ : ℝ := min 1 (bexp / 2 * s) with hκdef
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκs : κ ≤ bexp / 2 * s := min_le_right _ _
  set Cb : ℝ := Cl * β ^ cl + 2 * |Cerr| with hCbdef
  set t : ℝ := min ζ₁ ζ₂ * (bexp / 2) with htdef
  have ht0 : 0 < t := by positivity
  set Z₀ : ℝ := max (max 1 X₀) (max ((2 : ℝ) ^ (2 / bexp)) (max 1 Nl ^ (1 / t))) with hZ₀def
  refine ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ0, hκ1, le_max_of_le_left (le_max_left _ _), fun lam hlam => ?_⟩
  intro Z hZ b θ Q₀ hQ₀ jstar
  have hZ1 : 1 ≤ Z := (le_max_left _ _).trans ((le_max_left _ _).trans hZ)
  have hZX : X₀ ≤ Z := (le_max_right _ _).trans ((le_max_left _ _).trans hZ)
  have hZ2 : (2 : ℝ) ^ (2 / bexp) ≤ Z := (le_max_left _ _).trans ((le_max_right _ _).trans hZ)
  have hZN : max 1 Nl ^ (1 / t) ≤ Z := (le_max_right _ _).trans ((le_max_right _ _).trans hZ)
  have hZ0 : 0 < Z := by linarith
  have hZb2 : (2 : ℝ) ≤ Z ^ (bexp / 2) := by
    have h := Real.rpow_le_rpow (by positivity) hZ2 (by positivity : (0 : ℝ) ≤ bexp / 2)
    rwa [← Real.rpow_mul (by norm_num), show 2 / bexp * (bexp / 2) = 1 by field_simp,
      Real.rpow_one] at h
  set Θ : ℝ := distZ ((resonanceD β : ℝ) * θ (ccharEnum S jstar)) ^ 2 with hΘdef
  have hΘ0 : 0 ≤ Θ := cchar_distZ_sq_nonneg _
  have hΘ1 : Θ ≤ 1 / 4 := cchar_distZ_sq_le _
  obtain ⟨hsI, hsII⟩ := hsX lam hlam Z hZX b θ Q₀ hQ₀ jstar
  -- from `Y ≥ Z^{b/2}` to the saving at scale `Z`
  have hscale : ∀ Y : ℝ, Z ^ (bexp / 2) ≤ Y → Y ^ (-(s * Θ)) ≤ Z ^ (-(κ * Θ)) := by
    intro Y hY
    refine (cchar_rpow_scale hZ0 hY (by positivity)).trans ?_
    exact cchar_rpow_neg_mono hZ1 (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκs hΘ0)
  have hZbge1 : 1 ≤ Z ^ (bexp / 2) := by linarith
  refine ⟨?_, ?_⟩
  · -- Type I
    intro m hm1 hm J
    have hY := cchar_typeI_length hZ1 hb0 hb1 hm1 hm
    have hY1 : 1 ≤ Z / m := hZbge1.trans hY
    have hN := cchar_N_large hZ1 hb0 hζ₁ ht0 (show t ≤ bexp / 2 * ζ₁ by
        rw [htdef, mul_comm (bexp / 2)]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hY hZN
    have hrep := hsI m hm1 hm J
    have hbox : ‖∑ y ∈ J.indices, cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m * y)‖ ≤
        Z / m * (CI jstar * csampQ β ε ((Z / m) ^ ζ₁) ^ (-(c₄I jstar * Θ)) +
          Cerr * (Z / m) ^ (-cerr)) :=
      hbI jstar ((Z / m) ^ ζ₁) ((hNIl jstar).trans ((le_max_right _ _).trans hN)) θ
        (ccharEnum S) (Z / m) _ J.indices _ (by linarith) hrep
    have hconv := cchar_box_convert hβ (ε := ε) hY1 ((le_max_left _ _).trans hN) hcl0
      (hclI jstar) (hCIl jstar) hCl0 hΘ0 hΘ1 hs0.le hs1
    have herr := cchar_err_convert hY1 hΘ0 hΘ1 hs0.le hs3
    have hsc := hscale _ hY
    have hcerr' : Cerr * (Z / m) ^ (-cerr) ≤ |Cerr| * (Z / m) ^ (-(s * Θ)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_left herr (abs_nonneg _))
    refine hbox.trans ?_
    have hCb0 : 0 ≤ Cl * β ^ cl + |Cerr| := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ β) cl; positivity
    have hzm : 0 ≤ Z / m := by linarith
    have hz : 0 ≤ Z ^ (-(κ * Θ)) := Real.rpow_nonneg hZ0.le _
    have hCbge : Cl * β ^ cl + |Cerr| ≤ Cb := by rw [hCbdef]; linarith [abs_nonneg Cerr]
    calc Z / m * (CI jstar * csampQ β ε ((Z / m) ^ ζ₁) ^ (-(c₄I jstar * Θ)) +
            Cerr * (Z / m) ^ (-cerr))
        ≤ Z / m * (Cl * β ^ cl * (Z / m) ^ (-(s * Θ)) + |Cerr| * (Z / m) ^ (-(s * Θ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hconv hcerr') hzm
      _ = Z / m * ((Cl * β ^ cl + |Cerr|) * (Z / m) ^ (-(s * Θ))) := by ring
      _ ≤ Z / m * ((Cl * β ^ cl + |Cerr|) * Z ^ (-(κ * Θ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc hCb0) hzm
      _ = (Cl * β ^ cl + |Cerr|) * (Z / m * Z ^ (-(κ * Θ))) := by ring
      _ ≤ Cb * (Z / m * Z ^ (-(κ * Θ))) := mul_le_mul_of_nonneg_right hCbge (mul_nonneg hzm hz)
      _ = Cb * (Z / m) * Z ^ (-(κ * Θ)) := by ring
  · -- Type II
    intro interval M Y hM1 hY1 hMb hYb hMY1 hMY2
    obtain ⟨bad, hbad, e, he0, hesum, hgood⟩ := hsII M Y hM1 hY1 hMb hYb hMY1 hMY2
    have hYr := cchar_typeII_length hZ1 hb0 hZb2 hYb
    have hYr1 : (1 : ℝ) ≤ Y := hZbge1.trans hYr
    have hN := cchar_N_large hZ1 hb0 hζ₂ ht0 (show t ≤ bexp / 2 * ζ₂ by
        rw [htdef, mul_comm (bexp / 2)]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hYr hZN
    have hconv := cchar_box_convert hβ (ε := ε) hYr1 ((le_max_left _ _).trans hN) hcl0
      (hclII jstar) (hCIIl jstar) hCl0 hΘ0 hΘ1 hs0.le hs2
    set Lb : ℝ := Cl * β ^ cl * (Y : ℝ) ^ (-(s * Θ)) with hLb
    have hLb0 : 0 ≤ Lb := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ β) cl
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) (-(s * Θ)); positivity
    have hY0 : (0 : ℝ) ≤ Y := by linarith
    have hpt : ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M),
        ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
          cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * n) * conj (cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₂ * n))‖ ≤
        Y * Lb + Y * e m₁ m₂ + (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) := by
      intro m₁ hm₁ m₂ hm₂
      by_cases hb : (m₁, m₂) ∈ bad
      · rw [ite_eq_left hb]
        have htriv := cchar_pair_trivial (fun n => cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * n) *
            conj (cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₂ * n)))
          (fun n => by rw [norm_mul, Complex.norm_conj, cneg_norm_cnegF, cneg_norm_cnegF,
            one_mul])
          (pairCutoffInterval interval Y m₁ m₂).indices (Finset.filter_subset _ _)
        have h1 := mul_nonneg hY0 hLb0
        have h2 := mul_nonneg hY0 (he0 m₁ m₂)
        linarith
      · rw [ite_eq_right hb, add_zero]
        have hrep := hgood m₁ hm₁ m₂ hm₂ hb (pairCutoffInterval interval Y m₁ m₂)
        have hbox : ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
            cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * n) * conj (cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₂ * n))‖ ≤
            (Y : ℝ) * (CII jstar * csampQ β ε ((Y : ℝ) ^ ζ₂) ^ (-(c₄II jstar * Θ)) + e m₁ m₂) :=
          hbII jstar ((Y : ℝ) ^ ζ₂) ((hNIIl jstar).trans ((le_max_right _ _).trans hN))
            θ (ccharEnum S) (Y : ℝ) _ _ _ (by linarith) hrep
        refine hbox.trans ?_
        rw [mul_add]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hconv hY0) _
    have hsum := Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ => hpt m₁ hm₁ m₂ hm₂
    refine hsum.trans ?_
    simp only [Finset.sum_add_distrib] at *
    have hbadsum := cchar_bad_sum (Finset.Ico M (2 * M)) bad (Y : ℝ) (by linarith)
    have hcard : ((Finset.Ico M (2 * M)).card : ℝ) = M := by simp; omega
    have hconst : ∑ _m₁ ∈ Finset.Ico M (2 * M), ∑ _m₂ ∈ Finset.Ico M (2 * M), (Y : ℝ) * Lb =
        (M : ℝ) ^ 2 * Y * Lb := by
      simp only [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    have hesum' : ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), (Y : ℝ) * e m₁ m₂ =
        Y * ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
    rw [hconst, hesum']
    have herr := cchar_err_convert hYr1 hΘ0 hΘ1 hs0.le hs3
    have hsc := hscale _ hYr
    have hYc : Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ≤
        |Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ)) := by
      have h1 : Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ≤
          |Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          (Real.rpow_nonneg (by linarith) _)
      exact h1.trans (mul_le_mul_of_nonneg_left herr (by positivity))
    have hYsΘ : 0 ≤ (Y : ℝ) ^ (-(s * Θ)) := Real.rpow_nonneg hY0 _
    have htot : (M : ℝ) ^ 2 * Y * Lb +
        Y * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) +
        ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
          (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) ≤
        (M : ℝ) ^ 2 * Y * (Cb * (Y : ℝ) ^ (-(s * Θ))) := by
      have h1 : Y * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Y * (|Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ))) :=
        mul_le_mul_of_nonneg_left (hesum.trans hYc) hY0
      have h2 : (Y : ℝ) * bad.card ≤ Y * (|Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ))) :=
        mul_le_mul_of_nonneg_left (hbad.trans hYc) hY0
      calc (M : ℝ) ^ 2 * Y * Lb +
            Y * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) +
            ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
              (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0)
          ≤ (M : ℝ) ^ 2 * Y * Lb + Y * (|Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ))) +
              Y * (|Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ))) := by linarith
        _ = (M : ℝ) ^ 2 * Y * (Cb * (Y : ℝ) ^ (-(s * Θ))) := by rw [hCbdef, hLb]; ring
    refine htot.trans ?_
    have hCb0 : 0 ≤ Cb := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ β) cl; rw [hCbdef]; positivity
    have : (M : ℝ) ^ 2 * Y * (Cb * (Y : ℝ) ^ (-(s * Θ))) ≤
        (M : ℝ) ^ 2 * Y * (Cb * Z ^ (-(κ * Θ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc hCb0) (by positivity)
    linarith

end Box

section Bound

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Transfer Finset

open scoped ComplexConjugate

set_option maxHeartbeats 1000000 in
/-- Paper: c:pisot-character, the dyadic and progression assembly: uniform box bounds (with
twist degree `max k 1`) give the character bound `CCharScoreBound z Dz P S k`. -/
theorem cuni_bound_of_box {z : ℤ → ℤ} {Dz : ℕ} {P : Polynomial ℚ} {S : Finset ℕ} {k : ℕ}
    {bexp κ Cb Z₀ : ℝ} (hb0 : 0 < bexp) (hb1 : bexp ≤ 1 / 4) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hbb : CNegBoxBounds z Dz P S (max k 1) bexp κ Cb Z₀) :
    CCharScoreBoundAt z Dz P S k (κ / 4) := by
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
  refine ⟨C, by positivity, ?_⟩
  intro X hX w cut hl hu b θ Q hQ j₀ hj₀
  set jstar : Fin S.card := S.equivFin ⟨j₀, hj₀⟩ with hjstar
  have hen : ccharEnum S jstar = j₀ := by simp [ccharEnum, jstar]
  set Θ : ℝ := distZ ((Dz : ℝ) * θ j₀) ^ 2 with hΘ
  have hΘ0 : 0 ≤ Θ := cchar_distZ_sq_nonneg _
  have hΘ1 : Θ ≤ 1 / 4 := cchar_distZ_sq_le _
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
  have hwb : ∀ n ∈ cut.indices ⌊X⌋₊, ‖(w.value n : ℂ) * cnegF z P S b θ Q n‖ ≤
      1 + Real.log (2 * X) := by
    intro n hn
    rw [norm_mul, cneg_norm_cnegF, mul_one]
    have : n ≤ ⌊X⌋₊ := (mem_Icc.mp (mem_filter.mp hn).1).2
    have : (n : ℝ) ≤ X := (Nat.cast_le.mpr this).trans (Nat.floor_le hX0.le)
    exact cchar_weight_norm_le hX1 w n (by linarith)
  change ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * cnegF z P S b θ Q n‖ ≤ _
  by_cases hXs : X < X₁
  · -- small `X`: the trivial bound
    have hcard : ((cut.indices ⌊X⌋₊).card : ℝ) ≤ X := by
      have h1 : (cut.indices ⌊X⌋₊).card ≤ ⌊X⌋₊ := by
        have hsub : cut.indices ⌊X⌋₊ ⊆ Icc 1 ⌊X⌋₊ := fun n hn => (mem_filter.mp hn).1
        have := card_le_card hsub
        simpa using this
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hX0.le)
    have htriv : ‖∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * cnegF z P S b θ Q n‖ ≤
        X * (1 + Real.log (2 * X)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ cut.indices ⌊X⌋₊, ‖(w.value n : ℂ) * cnegF z P S b θ Q n‖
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
    have hY01 : 1 ≤ Y0 := by linarith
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
      (w.value n : ℂ) * cnegF z P S b θ Q n else 0 with hg
    have hsum : ∑ n ∈ cut.indices ⌊X⌋₊, (w.value n : ℂ) * cnegF z P S b θ Q n =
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
      · rw [norm_mul, cneg_norm_cnegF, mul_one]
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
          progressionWeightedIntervalSum (cnegF z P S b θ Q) (ccharBlock Y0 l u i) w d a := by
        unfold progressionWeightedIntervalSum
        rw [hg, sum_filter]
      rw [heq]
      have hb := cneg_scale_bound hb0 hb1 hκ0 hκ1 hbb Z hZ₀ hZ3 b θ Q hQ jstar
        (ccharBlock Y0 l u i) w d a
      rw [hen] at hb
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

end Bound

open GelfondSarnak.Pisot in
/-- Paper: Theorem `c:pisot-character`, case (B), with the exponent chosen before the entry
table: "There is `c₂ > 0` such that [...] (c:pisot-character-bound). [...] The exponent is
independent of the entry table `λ`; its values only affect terminal factors of modulus one."
Here `c₂ = κ/4` with `κ` from the box bounds, chosen before `λ`. -/
theorem cCharCaseBUniform_holds : CCharCaseBUniformStatement := by
  intro β _ hP hint hB P hPint hP1 hlead S hS hS1 k
  obtain ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ0, hκ1, -, hbb⟩ :=
    cuni_box_bounds hP.2.1 (cnegLocal_holds GelfondSarnak.Barge.weakFiniteness_holds hP hint)
      (cuni_sampling GelfondSarnak.Barge.weakFiniteness_holds
        GelfondSarnak.MainTheorems.cSmallCoefficientsStatement_holds cnegSepTwo_holds β hP hint hB)
      P hPint hP1 hlead S hS hS1 (max k 1)
  exact ⟨κ / 4, by positivity, fun lam hlam => cuni_bound_of_box hb0 hb1 hκ0 hκ1 (hbb lam hlam)⟩

end GelfondSarnak.PisotOrbits
