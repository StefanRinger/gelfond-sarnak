import GelfondSarnak.LocalLaws.RankMnStructure
import GelfondSarnak.PisotResidues.RankCongruence
import GelfondSarnak.PisotResidues.ResWord
import GelfondSarnak.PisotNumeration.MasterCPartsTwoThree
import GelfondSarnak.Unconditional.GRHProved

/-!
# Corollary `c:multinacci`: characters, residues, automata

Paper: Corollary `c:multinacci` ("Multinacci ranks and finite-state outputs"). With the
structural part (`multinacciStructure_holds`: `β` a nonintegral Pisot unit, `D = k − 1`,
`G_i = Tr(cβ^i)` from `i = 0` with `c > 0`, rank counts `mnG`) the general rank theorems apply:

* `multinacciCharacter_holds`: Theorem `c:rank-character` (`PisotNumeration.rankCharacter_holds`, under
  Barge's weak finiteness `Barge.weakFiniteness_holds`) with `D = k − 1`;
* `multinacciResidue_of_rankCongruence`, `multinacciResidue_holds`: (c:rank-congruence) of
  Proposition `c:rank-resonance` (`PisotResidues.rankCongruenceInput_holds`) with
  `H₀ = 1` (since `G_1 − 1 = 1`), so `g₁ = 1` and the residue mass is `1/m`;
* `multinacciJointCoprime_holds`: the residue-word law of `c:rank-character`
  (`PisotResidues.crankResidueWord_holds`, Corollary `c:preperiod-residue`) with `g₀ = (m, k−1) = 1`,
  normalized by the baselines `⌊X⌋` and `π(X) ≫ X/log X`;
* `tribonacciParity_holds`: the case `k = 3`, `m = 2`;
* `multinacciAutomata_holds`: master:C (ii) and (iii) for the trace-rank system
  (`PisotNumeration.masterC_partTwo_withoutPreperiod`, `PisotNumeration.masterC_partThree_holds`, with Barge's weak
  finiteness and `Unconditional.grhDirichlet`), `N = N_β = 1`;
* `cMultinacci_holds : CMultinacciStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets

/-- An event that holds for every input has probability one (`X ≥ 2`). -/
theorem plawProb_of_forall (ps : Bool) {X : ℝ} (hX : 2 ≤ X) (E : ℕ → Prop) (hE : ∀ n, E n) :
    plawProb ps X E = 1 := by
  have hb := PisotResidues.rc_baseline_lower ps hX
  have hlow : 0 < Real.log 2 / 6 * X / Real.log X :=
    div_pos (mul_pos (div_pos (Real.log_pos one_lt_two) (by norm_num)) (by linarith))
      (Real.log_pos (by linarith))
  have hpos : 0 < (mainBaseline ⌊X⌋₊ ps : ℝ) := lt_of_lt_of_le hlow hb
  classical
  unfold plawProb plawCount
  have hsum : ∑ n ∈ Icc 1 ⌊X⌋₊, (if E n then (mainSamplingWeight ps).value n else 0) =
      (mainBaseline ⌊X⌋₊ ps : ℝ) := by
    simp only [hE, if_true]
    have h := mainSamplingWeight_sum ⌊X⌋₊ ps
    exact_mod_cast h
  rw [hsum, div_self hpos.ne']

section Laws

variable {k : ℕ} {β : ℝ}

/-- The rank data of the multinacci root, packaged for the rank theorems. -/
theorem mn_rankData (hk : 2 ≤ k) (hβ1 : 1 < β) (hβ : Polynomial.aeval β (mnPoly k) = 0) :
    ∃ (_ : Fact (IsIntegral ℤ β)), IsPisot β ∧ (∀ n : ℤ, (n : ℝ) ≠ β) ∧
      ∃ c : Fld β, 0 < (c : ℝ) ∧ ∀ i : ℕ, (crankG β (fun _ => 1) i : ℝ) =
        ((Algebra.trace ℚ (Fld β) (c * gen β ^ i) : ℚ) : ℝ) := by
  have : Fact (IsIntegral ℤ β) := ⟨mn_isIntegral hβ⟩
  have hR := mnRoot_of hk hβ1 hβ
  obtain ⟨c, hc, htr⟩ := mn_trace hk hβ1 hβ
  exact ⟨inferInstance, mn_isPisot hk hβ1 hβ, mn_not_int hβ1 hR.lt_two, c, hc,
    fun i => by rw [hR.crankG_eq]; exact htr i⟩

/-- `H₀ = 1` for the multinacci ranks: `G_1 − 1 = 1`. -/
theorem mn_rankH0 (hk : 2 ≤ k) (hβ1 : 1 < β) (hβ : Polynomial.aeval β (mnPoly k) = 0) :
    rankH0 β (fun _ => 1) = 1 := by
  have hR := mnRoot_of hk hβ1 hβ
  unfold rankH0
  rw [mn_minpoly hk hβ1 hβ, mnPoly_natDegree]
  have h2 : crankG β (fun _ => 1) 1 - 1 = 1 := by
    rw [hR.crankG_eq, mnG, dif_pos (by omega)]
    norm_num
  have h1 := Finset.gcd_dvd (s := Finset.Ico 1 k) (f := fun i => crankG β (fun _ => 1) i - 1)
    (Finset.mem_Ico.2 ⟨le_refl 1, by omega⟩)
  simp only [h2] at h1
  rw [Nat.dvd_one.1 h1, Nat.gcd_one_right]

end Laws

/-- Paper: Corollary `c:multinacci`, "the rank character [...] theorem[s] apply with
`D = k − 1`". -/
theorem multinacciCharacter_holds : MultinacciCharacterStatement := by
  intro k hk β hβ1 hβ P hPint hP1 hlead S hS hlin k'
  obtain ⟨_, hP, hint, c, hc, htr⟩ := mn_rankData hk hβ1 hβ
  have h := rankCharacter_holds Barge.weakFiniteness_holds β hP hint (fun _ => 1)
    (fun _ _ => Nat.one_pos) (fun _ _ => 0) c hc ⟨0, fun i _ => htr i⟩ P hPint hP1 hlead S hS
    hlin k'
  rw [mn_resonanceD hk hβ1 hβ] at h
  exact h

/-- Paper: Corollaries `c:multinacci` and `cllt:multinacci`, the single-input residue law,
from (c:rank-congruence) of Proposition `c:rank-resonance`. -/
theorem multinacciResidue_of_rankCongruence (H : RankCongruenceInput) :
    MultinacciResidueStatement := by
  intro k hk β hβ1 hβ P hPint hP1 hlead m hm
  obtain ⟨_, hP, hint, c, hc, htr⟩ := mn_rankData hk hβ1 hβ
  have hcop : Nat.Coprime (Nat.gcd m (resonanceD β)) (cfprmNβ β) := by
    rw [mn_cfprmNβ hk hβ1 hβ]
    exact Nat.coprime_one_right _
  obtain ⟨η, C, hη, hb⟩ := H β hP hint c hc htr m hm hcop P hPint hP1 hlead
  refine ⟨η, C, hη, fun ps X hX b r => ?_⟩
  have h := hb ps X hX b r
  rw [mn_rankH0 hk hβ1 hβ, Nat.gcd_one_right] at h
  simp only [Nat.cast_one] at h
  rw [plawProb_of_forall ps hX _ (fun n => Int.modEq_one), mul_one] at h
  exact h

/-- Paper: Corollaries `c:multinacci` and `cllt:multinacci`, the single-input residue law. -/
theorem multinacciResidue_holds : MultinacciResidueStatement :=
  multinacciResidue_of_rankCongruence PisotResidues.rankCongruenceInput_holds

/-- Paper: Corollary `c:multinacci`, "In particular the two single-input Tribonacci parity
masses are both `1/2`, including at polynomial prime inputs". -/
theorem tribonacciParity_holds : TribonacciParityStatement := by
  intro β hβ1 hβ P hPint hP1 hlead
  obtain ⟨η, C, hη, hb⟩ := multinacciResidue_holds 3 (by norm_num) β hβ1 hβ P hPint hP1 hlead 2
    (by norm_num)
  refine ⟨η, C, hη, fun ps X hX b r => ?_⟩
  have h := hb ps X hX b r
  norm_num at h ⊢
  exact h

/-- Paper: Corollary `c:multinacci`, the uniform joint law for moduli coprime to `k − 1`. -/
theorem multinacciJointCoprime_holds : MultinacciJointCoprimeStatement := by
  intro k hk β hβ1 hβ P hPint hP1 hlead S hS hlin m hm hcop
  obtain ⟨_, hP, hint, c, hc, htr⟩ := mn_rankData hk hβ1 hβ
  have hlaw : PisotResidues.ResidueWordLaw (mnScore β) (k - 1) P S := by
    have := PisotResidues.crankResidueWord_holds β hP hint (fun _ => 1) (fun _ _ => Nat.one_pos)
      (fun _ _ => 0) c hc ⟨0, fun i _ => htr i⟩ P hPint hP1 hlead S hS hlin
    rw [mn_resonanceD hk hβ1 hβ] at this
    exact this
  obtain ⟨cm, C, hcm, hb⟩ := hlaw m hm
  have hg : Nat.gcd m (k - 1) = 1 := hcop
  set η : ℝ := min (cm / 2) 1 with hη
  have hη0 : 0 < η := lt_min (by positivity) one_pos
  have hηc : η ≤ cm / 2 := min_le_left _ _
  obtain ⟨CA, hCA0, hCA⟩ := cterm_log_pow_bound 1 (b := η) hη0 (min_le_right _ _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨η, 6 * |C| * CA / Real.log 2, hη0, fun ps X hX b a => ?_⟩
  classical
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  set N := ⌊X⌋₊ with hN
  set wt := mainSamplingWeight ps with hwt
  set B : ℝ := (mainBaseline N ps : ℝ) with hB
  have hBlow := PisotResidues.rc_baseline_lower ps hX
  have hlow : 0 < Real.log 2 / 6 * X / Real.log X :=
    div_pos (mul_pos (div_pos hlog2 (by norm_num)) hX0) hlogX
  have hBpos : 0 < B := lt_of_lt_of_le hlow hBlow
  have hcut := hb X hX wt (fullProgressionCut N) (le_refl 1) (Nat.floor_le hX0.le) b a
  rw [fullProgressionCut_indices, hg, Nat.cast_one] at hcut
  set E : ℕ → Prop := fun n => ∀ j ∈ S, mnScore β (intEval P (n + j) + b j) ≡ a j [ZMOD (m : ℤ)]
    with hE
  have hRm : PisotResidues.resWordSum (mnScore β) P S b m a wt (Icc 1 N) = plawCount ps X E := by
    unfold PisotResidues.resWordSum plawCount
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hEn : E n
    · rw [Finset.prod_eq_one (fun j hj => if_pos (hEn j hj)), mul_one, if_pos hEn]
    · have hEn' := hEn
      simp only [hE, not_forall] at hEn'
      obtain ⟨j, hj, hne⟩ := hEn'
      rw [Finset.prod_eq_zero hj (if_neg hne), mul_zero, if_neg hEn]
  have hR1 : PisotResidues.resWordSum (mnScore β) P S b 1 a wt (Icc 1 N) = B := by
    unfold PisotResidues.resWordSum
    have h1 : ∀ n ∈ Icc 1 N, wt.value n * ∏ j ∈ S,
        (if mnScore β (intEval P (n + j) + b j) ≡ a j [ZMOD ((1 : ℕ) : ℤ)] then (1 : ℝ) else 0) =
          wt.value n := by
      intro n _
      rw [Finset.prod_eq_one (fun j _ => if_pos (by rw [Nat.cast_one]; exact Int.modEq_one)),
        mul_one]
    rw [Finset.sum_congr rfl h1]
    have h := mainSamplingWeight_sum N ps
    exact_mod_cast h
  rw [hRm, hR1] at hcut
  set q : ℝ := (1 / (m : ℝ)) ^ S.card with hq
  set D : ℝ := |plawCount ps X E - q * B| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  have hprob : plawProb ps X E - q = (plawCount ps X E - q * B) / B := by
    unfold plawProb
    rw [← hN, ← hB]
    field_simp
  show |plawProb ps X E - q| ≤ 6 * |C| * CA / Real.log 2 * X ^ (-η)
  rw [hprob, abs_div, abs_of_pos hBpos, ← hD]
  -- the power bound
  have hY : X ^ (1 - cm) = X * X ^ (-cm) := by
    rw [show 1 - cm = 1 + -cm by ring, Real.rpow_add hX0, Real.rpow_one]
  have hDle : D ≤ |C| * (X * X ^ (-cm)) := by
    rw [← hY]
    exact hcut.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hlogle : Real.log X ≤ CA * X ^ η := by
    have h1 := hCA X hX
    rw [pow_one] at h1
    have h2 : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hX0 (by linarith)
    have h3 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    linarith
  have hYZ : X ^ (-cm) * X ^ η ≤ X ^ (-η) := by
    rw [← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  calc D / B ≤ D / (Real.log 2 / 6 * X / Real.log X) := div_le_div_of_nonneg_left hD0 hlow hBlow
    _ = 6 * D * Real.log X / (Real.log 2 * X) := by field_simp
    _ ≤ 6 * (|C| * (X * X ^ (-cm))) * (CA * X ^ η) / (Real.log 2 * X) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (by linarith) hlogle hlogX.le (by positivity)
    _ = 6 * |C| * CA / Real.log 2 * (X ^ (-cm) * X ^ η) := by field_simp
    _ ≤ 6 * |C| * CA / Real.log 2 * X ^ (-η) :=
        mul_le_mul_of_nonneg_left hYZ (by positivity)

/-- Paper: Corollary `c:multinacci`, "Finite automata on these rank words satisfy Theorems
`c:finite-state-orbit` and `c:finite-state-primes`". -/
theorem multinacciAutomata_holds : MultinacciAutomataStatement := by
  intro k hk β hβ1 hβ S _ _ δ s₀ dir o z
  obtain ⟨_, hP, hint, c, hc, htr⟩ := mn_rankData hk hβ1 hβ
  have hIs : CXStmtIsRank (cxstmtPrescribe (cxstmtRankSeq β (fun _ => 1) δ s₀ dir o) z) 1 :=
    ⟨β, hP, hint, (mn_cfprmNβ hk hβ1 hβ).symm, fun _ => 1, fun _ _ => Nat.one_pos, c, hc,
      ⟨0, fun i _ => htr i⟩, S, inferInstance, inferInstance, δ, s₀, dir, o, z, rfl⟩
  exact ⟨(masterC_partTwo_withoutPreperiod Barge.weakFiniteness_holds
      Unconditional.grhDirichlet).2.2.1 _ _ hIs,
    (masterC_partThree_holds Barge.weakFiniteness_holds Unconditional.grhDirichlet).2.2.1 _ _ hIs⟩

/-- Paper: Corollary `c:multinacci` ("Multinacci ranks and finite-state outputs"), all
assertions. -/
theorem cMultinacci_holds : CMultinacciStatement :=
  ⟨multinacciStructure_holds, multinacciCharacter_holds, multinacciResidue_holds,
    multinacciJointCoprime_holds, tribonacciParity_holds, multinacciAutomata_holds⟩

end GelfondSarnak.LocalLaws
