import GelfondSarnak.PisotNumeration.CXAdrProd
import GelfondSarnak.PisotNumeration.CXRedTransfer
import GelfondSarnak.Pisot.TraceAddressProof

/-!
# Case 3 reduced to case 1

Paper, Appendix `pisot.tex`, proof of Theorem `c:finite-state-orbit`: "The trace-address case
is reduced by Theorem `c:trace-address` to the first case with `c = 1/m`."

For a regular trace-address system `A` with exact eventual traces in a nonintegral Pisot base
`β` and an automaton read in either direction on its addresses, the product system
`cxadrProd` (`CXAdrProd.lean`) carries the automaton output as its label. Theorem
`c:trace-address` (`Pisot.traceAddressTheorem_holds`) gives `m ≥ 1` and a machine on the
greedy digits of `mv`; the bridge `cxred_of_traceOutput` (`CXRedTransfer.lean`) identifies the
sequence, with any prescribed value at zero, with the case-1 sequence
`creadSeq β (1/m) M o .highFirst (some a₀)`.

* `cxadr_of_hyp`: every property of all case-1 sequences in the base `β` holds for the case-3
  sequences.
* `cxadr_orbitCase3_of : FiniteStateOrbitCase1 → CXStmtOrbitCase3`,
  `cxadr_orbitQualCase3_of : FiniteStateOrbitQualCase1 → CXStmtOrbitQualCase3`,
  `cxadr_primesCase3_of : FiniteStatePrimesCase1 → CXStmtPrimesCase3`.
* `cxadr_label_partTwo`, `cxadr_label_partThree`: the labels of the address system itself
  (the setting of Theorem `c:trace-address`), after a fixed map to `ℂ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ}

/-- Paper: proof of c:finite-state-orbit, case 3 ("reduced by Theorem c:trace-address to the
first case with `c = 1/m`"): a property of all case-1 sequences in the base `β` holds for every
case-3 sequence, with any prescribed value at zero. -/
theorem cxadr_of_hyp {Pred : (ℕ → ℂ) → Prop} (hβ : IsPisot β) (hnint : ∀ m : ℤ, β ≠ m)
    (hP : CXRedAllCase1 β Pred) {L : Type} {A : AddressSystem L} {S : Type} [Fintype S]
    [DecidableEq S] {s₀ : S} {δ : A.E → S → S} {dir : CReadDir} {out : S → A.V → ℤ → ℂ}
    {a : ℕ → ℂ} (hyp : CXStmtAdrHyp β A s₀ δ dir out a) (z : Option ℂ) :
    Pred (cxstmtPrescribe a z) := by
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
  exact cxred_of_traceOutput hβ.2.1 hP hm M o a (fun v K hK => hM v K hK) z

/-- Paper: c:finite-state-orbit, case 3 (power part), from case 1. -/
theorem cxadr_orbitCase3_of (h1 : FiniteStateOrbitCase1) : CXStmtOrbitCase3 :=
  fun _ hβ hnint _ _ _ _ _ _ _ _ _ _ hyp z =>
    cxadr_of_hyp hβ hnint (cxred_allCase1_orbPower hβ hnint h1) hyp z

/-- Paper: c:finite-state-orbit, case 3 (qualitative part), from case 1. -/
theorem cxadr_orbitQualCase3_of (h1q : FiniteStateOrbitQualCase1) : CXStmtOrbitQualCase3 :=
  fun _ hβ hnint _ _ _ _ _ _ _ _ _ _ hyp z =>
    cxadr_of_hyp hβ hnint (cxred_allCase1_orbQual hβ hnint h1q) hyp z

/-- Paper: c:finite-state-primes for case 3 of c:finite-state-orbit, from case 1. -/
theorem cxadr_primesCase3_of (h3 : FiniteStatePrimesCase1) : CXStmtPrimesCase3 :=
  fun _ hβ hnint _ _ _ _ _ _ _ _ _ _ hyp z =>
    cxadr_of_hyp hβ hnint (cxred_allCase1_partThree hβ hnint h3) hyp z

/-! ### The labels of the address system itself -/

/-- The hypotheses of case 3 for the labels of the address system (an automaton with one
state, output `g ∘ label`). -/
theorem cxadr_label_hyp {L : Type} (A : AddressSystem L) (g : L → ℂ) (lab : ℕ → L)
    (htr : ∃ (i0 : ℕ) (cE : A.E → Fld β), ∀ e i, i0 ≤ i →
      ((A.cost e i : ℤ) : ℚ) = Algebra.trace ℚ (Fld β) (cE e * gen β ^ i))
    (hcov : ∀ v : ℕ, ∃ l y b, A.IsAddress v l y b)
    (hcons : ∀ v : ℕ, ∀ l y b, A.IsAddress v l y b → A.label y b = lab v) :
    CXStmtAdrHyp β A () (fun _ _ => ()) .highFirst (fun _ y b => g (A.label y b))
      (fun v => g (lab v)) :=
  ⟨htr, hcov, fun v l y b h => by simp only [hcons v l y b h]⟩

/-- Paper: c:trace-address with c:finite-state-orbit: the labels of a regular trace-address
system in a nonintegral Pisot base, after a fixed map to `ℂ` and with any prescribed value at
zero, satisfy the conclusion of master:C (ii). -/
theorem cxadr_label_partTwo (h1 : FiniteStateOrbitCase1) (h1q : FiniteStateOrbitQualCase1)
    (hβ : IsPisot β) (hnint : ∀ m : ℤ, β ≠ m) {L : Type} (A : AddressSystem L) (g : L → ℂ)
    (lab : ℕ → L)
    (htr : ∃ (i0 : ℕ) (cE : A.E → Fld β), ∀ e i, i0 ≤ i →
      ((A.cost e i : ℤ) : ℚ) = Algebra.trace ℚ (Fld β) (cE e * gen β ^ i))
    (hcov : ∀ v : ℕ, ∃ l y b, A.IsAddress v l y b)
    (hcons : ∀ v : ℕ, ∀ l y b, A.IsAddress v l y b → A.label y b = lab v) (z : Option ℂ) :
    CXStmtPartTwoConcl (cxstmtPrescribe (fun v => g (lab v)) z) :=
  cxadr_of_hyp hβ hnint (cxred_allCase1_partTwo hβ hnint h1 h1q)
    (cxadr_label_hyp A g lab htr hcov hcons) z

/-- Paper: c:trace-address with c:finite-state-primes: the labels of a regular trace-address
system in a nonintegral Pisot base satisfy the conclusion of master:C (iii). -/
theorem cxadr_label_partThree (h3 : FiniteStatePrimesCase1) (hβ : IsPisot β)
    (hnint : ∀ m : ℤ, β ≠ m) {L : Type} (A : AddressSystem L) (g : L → ℂ) (lab : ℕ → L)
    (htr : ∃ (i0 : ℕ) (cE : A.E → Fld β), ∀ e i, i0 ≤ i →
      ((A.cost e i : ℤ) : ℚ) = Algebra.trace ℚ (Fld β) (cE e * gen β ^ i))
    (hcov : ∀ v : ℕ, ∃ l y b, A.IsAddress v l y b)
    (hcons : ∀ v : ℕ, ∀ l y b, A.IsAddress v l y b → A.label y b = lab v) (z : Option ℂ) :
    CXStmtPartThreeConcl (cxstmtPrescribe (fun v => g (lab v)) z) (cfprmNβ β) :=
  cxadr_of_hyp hβ hnint (cxred_allCase1_partThree hβ hnint h3)
    (cxadr_label_hyp A g lab htr hcov hcons) z

end GelfondSarnak.PisotNumeration
