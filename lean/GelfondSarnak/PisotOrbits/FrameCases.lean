import GelfondSarnak.PisotOrbits.StatementsCases
import GelfondSarnak.PisotOrbits.FrameProduct
import GelfondSarnak.PisotNumeration.CXAdrMain
import GelfondSarnak.PisotNumeration.CXRnkMain
import GelfondSarnak.PisotNumeration.CXOstMain
import GelfondSarnak.PisotNumeration.CXQudBridge

/-!
# Theorem `c:finite-state-primes` with the literal modulus, cases 2 and 3

Paper, Theorem `c:finite-state-primes` ("Let `a` be any sequence in Theorem
c:finite-state-orbit"; "For the product machine reading `F`, take `D₀` as in Section c:terminal,
and put `M_R = C_{β,c}D₀N_β^R`"), for the sequences of cases 2 and 3 of `c:finite-state-orbit`,
the eventually periodic Ostrowski systems and the complete quadratic-unit expansions.

Every such sequence is a case-1 sequence `creadSeq β c A' o' .highFirst z'` for a reduced reading
machine `A'` (the reductions of `PisotNumeration`), and the literal case 1
(`cFinStatePrimesModulusLiteral_holds`) applies to it (`cflit_of_rep`):

* case 3: the body of `PisotNumeration.cxadr_of_hyp` (Theorem c:trace-address, then
  `cxred_eq_of_traceOutput`, `c = 1/m`), with the reduced machine kept;
* case 2: `PisotNumeration.cxrnk_hyp` makes a trace-rank system a trace-address system (route of
  `PisotNumeration.cxrnk_of_rank`). Deviation in the proof route: `D₀` is the one of the reduced machine,
  not of the unranking machine of the paper's proof;
* Ostrowski: `PisotNumeration.cxost_period_data`, `PisotNumeration.cxost_adrHyp` (route of
  `PisotNumeration.cxost_of_isOst`), base a quadratic unit, `N_β = 1`;
* quadratic units: the identity of `PisotNumeration.cxqud_isQuad` and `CQuadData.cxqud_reduce`, `c = 1`,
  `N_β = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotOrbits

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Automata

/-- A case-1 representation gives the literal modulus (`cFinStatePrimesModulusLiteral_holds`). -/
theorem cflit_of_rep {β : ℝ} (hP : IsPisot β) (hβZ : ∀ m : ℤ, β ≠ m) (c : Fld β)
    (hc : 0 < (c : ℝ)) {S : Type} [Fintype S] [DecidableEq S] (A : Automaton (⌊β⌋₊ + 1) S)
    (o : S → ℂ) (dir : CReadDir) (z : Option ℂ) {a : ℕ → ℂ}
    (ha : a = creadSeq β (c : ℝ) A o dir z) : CFinStateLitRep β a (cfprmNβ β) := by
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  obtain ⟨C, hC, hall⟩ := cFinStatePrimesModulusLiteral_holds β hP hβZ c hc
  subst ha
  exact ⟨c, hc, C, hC, S, inferInstance, inferInstance, A, o, dir, z, rfl,
    fun h Φ Fr => hall S A o dir z h Φ Fr⟩

/-- Paper: Theorem `c:finite-state-primes`, literal modulus, case 3 (regular trace-address
systems), "reduced by Theorem c:trace-address to the first case with `c = 1/m`". The proof is
the body of `PisotNumeration.cxadr_of_hyp` with the reduced machine kept. -/
theorem cFinStatePrimesModulusAddr_holds : CFinStatePrimesModulusAddrStatement := by
  intro β hβ hnint L A S _ _ s₀ δ dir out a z hyp
  obtain ⟨⟨i0, cE, hcost⟩, hcov, hcons⟩ := hyp
  obtain ⟨m, hm, S', hS', M, o, hM⟩ := traceAddressTheorem_holds β hβ
    (fun n h => hnint n h.symm) ℂ (cxadrProd A δ s₀ dir out) i0 (fun p => cE p.1)
    (fun p i hi => hcost p.1 i hi) a
    (fun v => by
      obtain ⟨l, y, b, h⟩ := hcov v
      exact ⟨_, _, _, cxadrProd_exists_address A δ s₀ dir out h⟩)
    (fun v l y b h => by
      obtain ⟨hA, hlab⟩ := cxadrProd_label_of_address A δ s₀ dir out h
      rw [hlab]
      exact hcons v _ _ _ hA)
  have : DecidableEq S' := Classical.decEq S'
  exact cflit_of_rep hβ hnint _ (cxred_inv_pos hm) M o .highFirst _
    (cxred_eq_of_traceOutput hβ.2.1 hm M o a hM z)

/-- Paper: Theorem `c:finite-state-primes`, literal modulus, case 2 (trace-rank systems),
through the trace-address system of the rank objects (`PisotNumeration.cxrnk_hyp`). -/
theorem cFinStatePrimesModulusRank_holds : CFinStatePrimesModulusRankStatement := by
  intro β hβ hnint m hm c _ htr S _ _ δ s₀ dir o z
  have : Fact (IsIntegral ℤ β) := ⟨hβ.1⟩
  have : Fintype ↥(caps β) := (caps_finite hβ).fintype
  exact cFinStatePrimesModulusAddr_holds β hβ (fun n h => hnint n h.symm) _ _ S s₀ _ dir _ _ z
    (cxrnk_hyp hβ.2.1 hm c htr δ s₀ dir o)

/-- Paper: Theorem `c:finite-state-primes`, literal modulus, for the eventually periodic
Ostrowski systems (Corollary `c:ostrowski-automata`), in the quadratic unit of the period. -/
theorem cFinStatePrimesModulusOst_holds : CFinStatePrimesModulusOstStatement := by
  intro u hu
  obtain ⟨a, A, hb, hper, S, _, _, δ, s₀, dir, o, z, rfl⟩ := hu
  obtain ⟨q, p, j0, hp, hj0, hperA, htr⟩ := cxost_period_data hb hper
  have h := cFinStatePrimesModulusAddr_holds q.β q.isPisot (fun m h => q.nonint m h.symm) _ _
    _ _ _ _ _ _ z (cxost_adrHyp hb hp hj0 hperA q.β htr δ s₀ dir o)
  rw [cxost_normOne q] at h
  exact ⟨q, h⟩

/-- Paper: Theorem `c:finite-state-primes`, literal modulus, for the complete finite
quadratic-unit expansions (`c = 1`, unit base). -/
theorem cFinStatePrimesModulusQuad_holds : CFinStatePrimesModulusQuadStatement := by
  intro q S _ _ δ s₀ dir o z
  -- the identity of `PisotNumeration.cxqud_isQuad`
  have e : cxstmtPrescribe (cxstmtQuadSeq q δ s₀ dir o) z =
      cxqudSeq q ⟨s₀, fun l s => δ (cxqudForget l) s⟩ o dir z := by
    funext v
    unfold cxstmtPrescribe cxstmtQuadSeq cxqudSeq
    simp only [q.cxqud_fullWord_eq, cxqud_read_map]
  obtain ⟨S', _, _, A', o', z', hseq⟩ := q.cxqud_reduce ⟨s₀, fun l s => δ (cxqudForget l) s⟩ o dir z
  have h := cflit_of_rep (a := cxstmtPrescribe (cxstmtQuadSeq q δ s₀ dir o) z) q.isPisot
    (cxqud_nonint q) 1 (cxqud_one_pos q) A' o' .highFirst z'
    (by rw [cxqud_one_coe]; exact e.trans hseq)
  rw [cxqud_normOne q] at h
  exact h

end GelfondSarnak.PisotOrbits
