import GelfondSarnak.PisotNumeration.CCharFinal
import GelfondSarnak.PisotNumeration.CCharUnifMain

/-!
# Theorem `c:pisot-character`, case (P), and the first row of master:C (i)

Paper, Appendix `pisot.tex`, Theorem `c:pisot-character` ("Uniform Pisot digit characters"),
case (P): `z(v) = z_+(v/c)`, `c ∈ ℚ(β)`, `c > 0`, bound `c:pisot-character-bound`
(`PisotCharacterBound`), and its export to master:C (i), first row of
Table `tab:numeration-scores` (`MasterCRowOne`).

Hypotheses (both are statements of the paper and proved in the library):
* `CLocLocalStatement β`: Theorem `c:pisot-local`, case (P), proved as `clocLocal_holds`
  in `PisotNumeration/CLowFFinal.lean`;
* `CArithSamplingStatement β`: Proposition `c:arithmetic-sampling`, case (P)
  (`CCharSampling.lean`), proved as `csmp4_arith_sampling` in `PisotNumeration/CSmp4Final.lean`.

Case (P) needs no condition beyond `PisotRowData` (a nonintegral Pisot `β`, `c ∈ ℚ(β)`,
`c > 0`); in particular no Subspace Theorem. The full-preperiod case (B) is stated separately
in `CCharCaseB.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- Paper: c:pisot-character, case (P), for one nonintegral Pisot number and one `c ∈ ℚ(β)`,
`c > 0`, from c:pisot-local and c:arithmetic-sampling. -/
theorem cchar_caseP_of (β : ℝ) [Fact (IsIntegral ℤ β)] (hP : IsPisot β)
    (hloc : CLocLocalStatement β) (hsamp : CArithSamplingStatement β) (c : Fld β)
    (hc : 0 < (c : ℝ)) (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (hS : S.Nonempty)
    (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ) :
    PisotCharacterBound β (c : ℝ) P S k := by
  obtain ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ0, hκ1, -, hbb⟩ :=
    cchar_box_bounds hP.2.1 hloc hsamp c hc P hPint hP1 hlead S hS hS1 (max k 1)
  exact cchar_bound_of_box hb0 hb1 hκ0 hκ1 hbb

/-- Paper: c:pisot-character, case (P) (Theorem "Uniform Pisot digit characters",
eq. c:pisot-character-bound with `D = |f_β(1)|`): for the data of the first row of
master:C (i) and every twist degree `k`, the bound `PisotCharacterBound` holds, uniformly over
the five weights, intervals `I ⊆ [1, X]`, progressions, shifts `b_j ≥ 0`, real `θ_j` and real
twists of degree `≤ k`, with exponent `c_2 ‖D θ_{j₀}‖²` for every `j₀ ∈ S`.
The inputs are the local theorem c:pisot-local and the arithmetic sampling
c:arithmetic-sampling, for every nonintegral Pisot number. -/
theorem cchar_caseP
    (hLoc : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CLocLocalStatement β)
    (hSamp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CArithSamplingStatement β) :
    ∀ (D : PisotRowData) (k : ℕ), PisotCharacterBound D.β D.c D.P D.S k := by
  intro D k
  have : Fact (IsIntegral ℤ D.β) := ⟨D.pisot.1⟩
  have hint : ∀ n : ℤ, (n : ℝ) ≠ D.β := fun n h => D.nonintegral n h.symm
  obtain ⟨x, hx⟩ := D.c_mem
  have h := cchar_caseP_of D.β D.pisot (hLoc D.β D.pisot hint) (hSamp D.β D.pisot hint) x
    (hx ▸ D.c_pos) D.P D.P_int D.P_deg D.P_lead D.S D.S_nonempty D.S_linear k
  rwa [hx] at h

/-- Paper: master:C (i), first row of Table tab:numeration-scores, from Theorem
c:pisot-character (P): the local theorem c:pisot-local and the arithmetic sampling
c:arithmetic-sampling, both under Barge's weak finiteness, give `MasterCRowOne`. -/
theorem cchar_masterCRowOne
    (hLoc : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
      (∀ n : ℤ, (n : ℝ) ≠ β) → CLocLocalStatement β)
    (hSamp : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
      (∀ n : ℤ, (n : ℝ) ≠ β) → CArithSamplingStatement β) :
    MasterCRowOne :=
  fun hW => cchar_caseP (hLoc hW) (hSamp hW)

end GelfondSarnak.PisotNumeration
