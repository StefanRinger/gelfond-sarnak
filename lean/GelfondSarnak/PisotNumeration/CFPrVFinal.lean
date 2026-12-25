import GelfondSarnak.PisotNumeration.MasterCPartsTwoThree
import GelfondSarnak.PisotNumeration.CFPrVTerminal
import GelfondSarnak.PisotNumeration.CFPrVLevel

/-!
# `c:finite-state-primes` and master:C (iii) with a uniform modulus constant `M₀`

Paper, Theorem `c:finite-state-primes` ("For the product machine reading `F`, take `D₀` as in
Section `c:terminal`, and put `M_R = C_{β,c}D₀N_β^R`") and Main Theorem `master:C` (iii)
(eq:main-pisot-prime-constant, "The finite quotient supplies a fixed positive integer `M₀`").

* `finiteStatePrimesCase1Unif_holds`: case 1 with `∃ M₀` before the cylinder and the
  polynomial, from `WeakFiniteness` and `GRHDirichlet`: the uniform terminal input
  (`cfprvTerminal_holds`), the comparison theorem (`cfcmp_comparison`), the uniform level
  estimate (`cfprvLevelHyp_of_terminal_pisot`) and `cfprm_cyl_of_level`.
* `masterC_partThreeUnif_holds`: every component of `MasterCPartThree` with the uniform
  cylinder clause. The reductions of the other systems to case 1 (`cxadr_of_hyp`, `cxrnk_of_rank`,
  `cxost_of_isOst`, `cxqud_isQuad` with `CQuadData.cxqud_reduce`) are identities of sequences
  `a = creadSeq β c A o dir z` in the same base `β` and are stated for an arbitrary predicate of
  sequences; they transfer `CXStmtPartThreeConclUnif · (cfprmNβ β)` unchanged (with
  `cfprmNβ β = 1` for the quadratic-unit bases). The constant `M₀` of a sequence `a` is the one
  of the case-1 reading that represents it.
* `masterC_morphicPrimesUnif_holds`: the same for primitive morphic words (c:pisot-morphic,
  `cxmor_of_trace`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-! ### Case 1 -/

/-- Paper: c:finite-state-primes, case 1, cylinder part, with `M₀ = C_{β,c}D₀` chosen before
the cylinder and the polynomial, from `WeakFiniteness` and `GRHDirichlet`. -/
theorem finiteStatePrimesCylCase1Unif_holds (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) :
    FiniteStatePrimesCylCase1Unif :=
  finiteStatePrimesCylUnif_of_level hGRH
    (cfprvLevelHyp_of_terminal_pisot (cfcmp_comparison hW) (cfprvTerminal_holds hW hGRH))

/-- Paper: c:finite-state-primes ("Prime limits of finite-state cylinders"), case 1, with the
modulus constant `M₀` of `M_R = M₀N_β^R` independent of the cylinder and of `P`, from
`WeakFiniteness` and `GRHDirichlet`. -/
theorem finiteStatePrimesCase1Unif_holds (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) :
    FiniteStatePrimesCase1Unif :=
  ⟨finiteStatePrimesCylCase1Unif_holds hW hGRH,
    finiteStatePrimesCont_of_cyl
      (finiteStatePrimesCylCase1_of_unif (finiteStatePrimesCylCase1Unif_holds hW hGRH)),
    finiteStatePrimesMeans_holds⟩

/-! ### Transfer through the reductions of master:C (iii) -/

/-- Paper: c:finite-state-primes, case 1, as the uniform conclusion of master:C (iii) for all
case-1 sequences in the base `β`. -/
theorem cfprv_allCase1_partThree (H : FiniteStatePrimesCase1Unif) {β : ℝ} (hβ : IsPisot β)
    (hnint : ∀ m : ℤ, β ≠ m) :
    CXRedAllCase1 β (fun a => CXStmtPartThreeConclUnif a (cfprmNβ β)) :=
  fun c hc S _ _ A o dir z =>
    ⟨H.1 β hβ hnint c hc S A o dir z, H.2.1 β hβ hnint c hc S A o dir z,
      cxstmt_prmMeans_holds _⟩

/-- Paper: master:C (iii) for positive genuine Pisot digits, uniform modulus constant. -/
theorem cfprv_digitsThree_of (H : FiniteStatePrimesCase1Unif) : CXStmtDigitsThreeUnif := by
  rintro a N ⟨β, hβ, hnint, rfl, c, hc, S, _, _, A, o, dir, z, rfl⟩
  exact cfprv_allCase1_partThree H hβ hnint c hc S A o dir z

/-- Paper: c:finite-state-primes for case 3 of c:finite-state-orbit (regular trace-address
systems), reduced by c:trace-address to case 1 with `c = 1/m`; uniform modulus constant. -/
theorem cfprv_addrThree_of (H : FiniteStatePrimesCase1Unif) : CXStmtAddrThreeUnif := by
  rintro a N ⟨β, hβ, hnint, rfl, L, A, S, _, _, s₀, δ, dir, out, a', z, hyp, rfl⟩
  exact cxadr_of_hyp hβ hnint (cfprv_allCase1_partThree H hβ hnint) hyp z

/-- Paper: master:C (iii) for trace-rank systems, uniform modulus constant. -/
theorem cfprv_rankThree_of (H : FiniteStatePrimesCase1Unif) : CXStmtRankThreeUnif := by
  rintro a N ⟨β, hβ, hnint, rfl, m, hm, c, -, htr, S, _, _, δ, s₀, dir, o, z, rfl⟩
  exact cxrnk_of_rank hβ hnint (cfprv_allCase1_partThree H hβ (fun n h => hnint n h.symm))
    hm c htr δ s₀ dir o z

/-- Paper: master:C (iii) and c:ostrowski-automata for eventually periodic Ostrowski systems
(`N = 1`), uniform modulus constant. -/
theorem cfprv_ostThree_of (H : FiniteStatePrimesCase1Unif) : CXStmtOstThreeUnif :=
  fun _ hu => cxost_of_isOst (Pred := fun u => CXStmtPartThreeConclUnif u 1) (fun q => by
    have h := cfprv_allCase1_partThree H q.isPisot (fun m h => q.nonint m h.symm)
    rwa [cxost_normOne q] at h) hu

/-- Paper: master:C (iii) for complete finite quadratic-unit expansions (`N = 1`), uniform
modulus constant. -/
theorem cfprv_quadThree_of (H : FiniteStatePrimesCase1Unif) : CXStmtQuadThreeUnif := by
  intro a ha
  obtain ⟨q, S, _, _, A, o, dir, z, rfl⟩ := cxqud_isQuad a ha
  obtain ⟨S', _, _, A', o', z', hseq⟩ := q.cxqud_reduce A o dir z
  have h := cfprv_allCase1_partThree H q.isPisot (cxqud_nonint q) 1 (cxqud_one_pos q) S' A' o'
    .highFirst z'
  rw [cxqud_normOne q] at h
  rw [hseq]
  exact h

/-- Paper: master:C (iii), all listed systems, with the uniform modulus constant, from case 1
of c:finite-state-primes in the uniform form. -/
theorem masterC_partThreeUnif_of (H : FiniteStatePrimesCase1Unif) : MasterCPartThreeUnif :=
  ⟨cfprv_digitsThree_of H, cfprv_addrThree_of H, cfprv_rankThree_of H, cfprv_ostThree_of H,
    cfprv_quadThree_of H⟩

/-- Paper: Main Theorem master:C, part (iii), for every listed system, with one modulus
constant `M₀` per sequence ("The finite quotient supplies a fixed positive integer `M₀` and
moduli `M_R = M₀N_β^R`", eq:main-pisot-prime-constant) for all cylinders and polynomials, under
Barge's weak finiteness and Dirichlet GRH. -/
theorem masterC_partThreeUnif_holds (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) : MasterCPartThreeUnif :=
  masterC_partThreeUnif_of (finiteStatePrimesCase1Unif_holds hW hGRH)

/-- Paper: c:pisot-morphic, primitive case (progression means and prime limits), with the
uniform modulus constant, from case 1 of c:finite-state-primes in the uniform form. -/
theorem cfprv_morThree_of (H : FiniteStatePrimesCase1Unif) : CXStmtMorThreeUnif := by
  rintro a N ⟨P, β, hβ, hnint, rfl, htr, hprim, rfl⟩
  exact ⟨cxmor_means P hprim, cxmor_of_trace P hβ hnint
    (cfprv_allCase1_partThree H hβ (fun n h => hnint n h.symm)) htr⟩

/-- Paper: c:pisot-morphic, primitive case, with the uniform modulus constant, under Barge's
weak finiteness and Dirichlet GRH. -/
theorem masterC_morphicPrimesUnif_holds (hW : WeakFiniteness)
    (hGRH : LambertDigits.PrimeInputs.Transcendence.GRHDirichlet) : CXStmtMorThreeUnif :=
  cfprv_morThree_of (finiteStatePrimesCase1Unif_holds hW hGRH)

end GelfondSarnak.PisotNumeration
