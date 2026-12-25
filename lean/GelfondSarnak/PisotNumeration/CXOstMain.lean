import GelfondSarnak.PisotNumeration.CXOstPeriod
import GelfondSarnak.PisotNumeration.CXOstUniq
import GelfondSarnak.PisotNumeration.CXAdrMain
import GelfondSarnak.PisotNumeration.CXStmtMaster

/-!
# Eventually periodic Ostrowski automata

Paper, Appendix `pisot.tex`, Corollary `c:ostrowski-automata`: "Let `α = [0; a_1, a_2, …]`
have eventually periodic partial quotients. Every fixed finite-state output on its canonical
Ostrowski words, in either reading direction, is covered by Theorem `c:finite-state-orbit`. Its
prime-cylinder limits are given by Theorem `c:finite-state-primes` [...]". The proof: the
period matrix gives a nonintegral quadratic Pisot unit `β` (`CXOstPeriod.lean`), the blocks of
a period are the edges of a regular trace-address system with exact traces
`U_e(i) = Tr(c_e β^i)` (`CXOstSys.lean`), canonical uniqueness gives one label per address
(`CXOstUniq.lean`), and Theorem `c:trace-address` reduces to case 1 (`cxadr_of_hyp`).

* `cxostAdrStep`, `cxostAdrOut`: the automaton on the block addresses, the high-first machine
  ignoring leading zeros of Section `c:frames` (`creadHigh`, which handles both reading
  directions of the original automaton) run on the digits of each block, and at the end on the
  digits of the lower prefix (the terminal choice).
* `cxost_adrHyp`: the hypotheses `CXStmtAdrHyp` of case 3 (exact traces, existence of
  addresses, equal outputs on all addresses of `v`), with the output `cxstmtOstSeq`.
* `cxost_of_isOst`: every property of all case-1 sequences in all quadratic-unit bases holds
  for every eventually periodic Ostrowski system.
* `cxost_normOne`: `N_β = 1` for quadratic units.
* `cxost_ostTwo_of : FiniteStateOrbitCase1 → FiniteStateOrbitQualCase1 → CXStmtOstTwo`,
  `cxost_ostThree_of : FiniteStatePrimesCase1 → CXStmtOstThree`.

The paper's "after taking a fixed positive power if necessary" is not needed: the period matrix
itself has trace `≥ 1` (determinant `−1`, `p = 1`) or trace `≥ 3` (`p ≥ 2`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {a : ℕ → ℕ} {A p j0 : ℕ}

/-- The automaton on the block addresses: one step runs the high-first machine ignoring leading
zeros (Section `c:frames`) on the digits of the block, high first. -/
def cxostAdrStep {S : Type} (A p : ℕ) (δ : Fin (A + 1) → S → S) (s₀ : S) (dir : CReadDir)
    (e : Bool × (Fin p → Fin (A + 1))) (st : Option (S → S)) : Option (S → S) :=
  (creadHigh (⟨s₀, δ⟩ : Automaton (A + 1) S) dir).run (cxostSeg A (cxostBlk e.2) 0 p) st

/-- The output on the block addresses: run the machine on the digits of the lower prefix (the
terminal choice `b`), then take the output of the original reading convention. -/
def cxostAdrOut {S : Type} (a : ℕ → ℕ) (A j0 : ℕ) (δ : Fin (A + 1) → S → S) (s₀ : S)
    (dir : CReadDir) (o : S → ℂ) (st : Option (S → S)) (_y : Option Bool) (b : ℤ) : ℂ :=
  creadHighOut (⟨s₀, δ⟩ : Automaton (A + 1) S) o none
    ((creadHigh (⟨s₀, δ⟩ : Automaton (A + 1) S) dir).run
      (cxostSeg A (fun j => COst.digit a j b.toNat) 0 j0) st)

theorem cxost_read_flat {S : Type} (δ : Fin (A + 1) → S → S) (s₀ : S) (dir : CReadDir) :
    ∀ (l : List (Bool × (Fin p → Fin (A + 1)))) (st : Option (S → S)),
      cxstmtRead (cxostAdrStep A p δ s₀ dir) st .highFirst l =
        (creadHigh (⟨s₀, δ⟩ : Automaton (A + 1) S) dir).run
          (l.flatMap fun e => cxostSeg A (cxostBlk e.2) 0 p) st
  | [], _ => rfl
  | e :: l, st => by
    rw [List.flatMap_cons, Automaton.run_append, ← cxost_read_flat δ s₀ dir l]
    rfl

/-- Paper: c:ostrowski-automata. The block address system of an eventually periodic
Ostrowski system, with the automaton `cxostAdrStep`, `cxostAdrOut`, satisfies the hypotheses of
case 3 of c:finite-state-orbit (Theorem c:trace-address): exact traces `U_e(i) = Tr(c_e β^i)`
(`i ≥ 0`, `c_e = ∑_r d_r c_r`), existence of addresses, and the output of the original automaton
on the canonical Ostrowski word of `v` on every address of `v`. -/
theorem cxost_adrHyp (hb : COst.Bounded a A) (hp : 1 ≤ p) (hj0 : 1 ≤ j0)
    (hperA : ∀ i r, a (j0 + p * i + r + 1) = a (j0 + r + 1)) (β : ℝ)
    (htr : ∃ c : ℕ → Fld β, ∀ r i, ((COst.q a (j0 + p * i + r) : ℕ) : ℚ) =
      Algebra.trace ℚ (Fld β) (c r * gen β ^ i))
    {S : Type} (δ : Fin (A + 1) → S → S) (s₀ : S) (dir : CReadDir) (o : S → ℂ) :
    CXStmtAdrHyp β (cxostSys a A p j0) (none : Option (S → S)) (cxostAdrStep A p δ s₀ dir)
      .highFirst (cxostAdrOut a A j0 δ s₀ dir o) (cxstmtOstSeq a A δ s₀ dir o) := by
  obtain ⟨c, hc⟩ := htr
  refine ⟨⟨0, fun e => ∑ r ∈ Finset.range p, (cxostBlk e.2 r : ℚ) • c r, fun e i _ => ?_⟩,
    fun v => cxost_exists_address hb hp hj0 hperA v, fun v l y b h => ?_⟩
  · change (((cxostBlockVal a j0 e.2 i : ℕ) : ℤ) : ℚ) = _
    unfold cxostBlockVal
    rw [Finset.sum_mul, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul, hc r i]
  · obtain ⟨n, rfl, hnq, hD⟩ := cxost_address_digits hb hp hj0 hperA h
    have hsupp : ∀ j, j0 + p * l.length ≤ j → COst.digit a j v = 0 := by
      intro j hj
      rw [← congrFun hD j]
      exact cxostAddrDigits_supp hb hnq l j hj
    have hsupp' : ∀ j, min (j0 + p * l.length) (v + 1) ≤ j → COst.digit a j v = 0 := by
      intro j hj
      rcases le_total (j0 + p * l.length) (v + 1) with h1 | h1
      · exact hsupp j (by omega)
      · exact COst.cost_digit_ge hb (COst.cost_lt_q_succ hb v) (by omega)
    unfold cxostAdrOut
    erw [cxost_read_flat]
    rw [Int.toNat_natCast, ← Automaton.run_append, cxostAddrDigits_word n l, hD]
    change _ = o (cxstmtRead δ s₀ dir (cxstmtOstWord a A v))
    rw [cxost_ostWord_eq, cxostDrop_seg_stable hsupp' (min_le_right _ _)]
    exact cxost_high_seg δ s₀ dir o hsupp' (min_le_left _ _)

/-- Paper: c:ostrowski-automata. A property of all case-1 sequences in every quadratic-unit
base holds for every eventually periodic Ostrowski system (with any prescribed value at zero). -/
theorem cxost_of_isOst {Pred : (ℕ → ℂ) → Prop} (hP : ∀ q : CQuadData, CXRedAllCase1 q.β Pred)
    {u : ℕ → ℂ} (hu : CXStmtIsOst u) : Pred u := by
  obtain ⟨a, A, hb, hper, S, _, _, δ, s₀, dir, o, z, rfl⟩ := hu
  obtain ⟨q, p, j0, hp, hj0, hperA, htr⟩ := cxost_period_data hb hper
  exact cxadr_of_hyp q.isPisot (fun m h => q.nonint m h.symm) (hP q)
    (cxost_adrHyp hb hp hj0 hperA q.β htr δ s₀ dir o) z

/-- For a quadratic unit `|N(β)| = 1` ("When `β` is a unit, `M_R` is constant"). -/
theorem cxost_normOne (q : CQuadData) : cfprmNβ q.β = 1 := by
  unfold cfprmNβ
  rw [q.minpoly_eq]
  unfold CQuadData.poly
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]
  rcases q.hσ with h | h <;> simp [h]

/-- Paper: master:C (ii) and Corollary c:ostrowski-automata: the power estimate and the
qualitative clause for every finite-state output (either reading direction, prescribed value at
zero) on the canonical Ostrowski words of an eventually periodic `α` of bounded type, from case 1
of Theorem c:finite-state-orbit. -/
theorem cxost_ostTwo_of (h1 : FiniteStateOrbitCase1) (h1q : FiniteStateOrbitQualCase1) :
    CXStmtOstTwo :=
  fun _ hu => cxost_of_isOst
    (fun q => cxred_allCase1_partTwo q.isPisot (fun m h => q.nonint m h.symm) h1 h1q) hu

/-- Paper: master:C (iii) and Corollary c:ostrowski-automata ("Its prime-cylinder limits are
given by Theorem c:finite-state-primes"): the prime limits for the eventually periodic Ostrowski
systems, with `N = 1` (the base is a quadratic unit), from case 1 of
Theorem c:finite-state-primes. -/
theorem cxost_ostThree_of (h3 : FiniteStatePrimesCase1) : CXStmtOstThree :=
  fun _ hu => cxost_of_isOst (Pred := fun u => CXStmtPartThreeConcl u 1) (fun q => by
    have h := cxred_allCase1_partThree q.isPisot (fun m h => q.nonint m h.symm) h3
    rwa [cxost_normOne q] at h) hu

end GelfondSarnak.PisotNumeration
