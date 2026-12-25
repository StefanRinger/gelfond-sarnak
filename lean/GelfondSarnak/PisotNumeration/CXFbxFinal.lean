import GelfondSarnak.PisotNumeration.CXFbxAssemble
import GelfondSarnak.PisotNumeration.CXFnwPLocal
import GelfondSarnak.PisotNumeration.CXFsmPos

/-!
# The centred comparison from sampling, local savings and path bounds

Paper, proof of Theorem `c:full-automata` ("Theorem `c:matrix-cube` and weight transfer give,
uniformly in shifts, intervals, progressions and twists, (c:full-centred)"):

* `CXFbxPosPathStatement`, `CXFbxNegPathStatement`: the path bounds of one Type I box and of
  one Type II pair (`CXFbxPathI`, `CXFbxPathII`) for the positive centred half
  `D_+ = o (T_+ − T̄_+) T_− e_in` with the lower values `cxfcmPLowerValue` (positive retained
  entry) and for the negative centred half `D_− = o T̄_+ (T_− − T̄_−) e_in` with the lower values
  `cxfnwLowerValue` (negative retained entry of c:negative-window), for small `ε`;
* `cxfbx_posBox_of_paths`, `cxfbx_negBox_of_paths`: the box statements of the two halves from
  the case-(B) sampling for window systems, the local savings in one box
  (`cxfnwP_boxOfRep_theorem`, `cxfnw_boxOfRep_theorem`) and the path bounds;
* `cxfcm_comparison_of_paths`: the centred comparison `CXFcmStatement`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Automata
  GelfondSarnak.Transfer Finset

/-- Paper: proof of c:full-automata, the path bounds of the positive centred half
`D_+ = o (T_+ − T̄_+) T_− e_in` (positive retained entry): for fixed lower translates `τ`, every
Type I shape and every Type II shape, and every small `ε`, the box bound of one box resp. one
pair holds with a number `Pm` of paths depending only on `ε`. -/
def CXFbxPosPathStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S),
    M.step 0 M.initial = M.initial →
  ∀ (FrP : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ), (∀ s x, ‖o s x‖ ≤ 1) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) → ∀ k : ℕ,
  ∃ (nτ : ℕ) (τ : Fin nτ → ℕ),
    (∀ sh : CSampLocalShape β, sh.ng = 1 → sh.nS = 1 → ∃ ε₃ : ℝ, 0 < ε₃ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₃ → ∃ Pm : ℝ, 0 ≤ Pm ∧
        CXFbxPathI sh (lowFirst M) (cxfcmRepP sh k)
          (fun ε N i F => cxfcmPLowerValue FrP sh.g₀ ε N τ i F) (cxfcmPos FrP rad o) P
          (fun _ => 0) ε Pm) ∧
    (∀ sh : CSampLocalShape β, sh.ng = 2 → sh.nS = 1 → ∃ ε₃ : ℝ, 0 < ε₃ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₃ → ∃ Pm : ℝ, 0 ≤ Pm ∧
        CXFbxPathII sh (lowFirst M) (cxfcmRepP sh k)
          (fun ε N i F => cxfcmPLowerValue FrP sh.g₀ ε N τ i F) (cxfcmPos FrP rad o) P
          (fun _ => 0) ε Pm)

/-- Paper: proof of c:full-automata, the path bounds of the negative centred half
`D_− = o T̄_+ (T_− − T̄_−) e_in` (negative retained entry of c:negative-window), with the lower
values `cxfnwLowerValue` of the frame `FrN`. -/
def CXFbxNegPathStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
    (3 ≤ dimP β ∨ 1 < calgNβ β) →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (M : Automaton (⌊β⌋₊ + 1) S),
    M.step 0 M.initial = M.initial →
  ∀ (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ),
    (∀ s x, ‖o s x‖ ≤ 1) →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
    (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) → ∀ k : ℕ,
  ∃ (nτ : ℕ) (τ : Fin nτ → ℕ),
    (∀ sh : CSampLocalShape β, sh.ng = 1 → sh.nS = 1 → ∃ ε₃ : ℝ, 0 < ε₃ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₃ → ∃ Pm : ℝ, 0 ≤ Pm ∧
        CXFbxPathI sh (lowFirst M) (cxfcmRepN sh k)
          (fun ε N i F => cxfnwLowerValue FrN sh.g₀ ε N τ i F) (cxfcmNeg FrP FrN rad o) P
          (fun _ => 0) ε Pm) ∧
    (∀ sh : CSampLocalShape β, sh.ng = 2 → sh.nS = 1 → ∃ ε₃ : ℝ, 0 < ε₃ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₃ → ∃ Pm : ℝ, 0 ≤ Pm ∧
        CXFbxPathII sh (lowFirst M) (cxfcmRepN sh k)
          (fun ε N i F => cxfnwLowerValue FrN sh.g₀ ε N τ i F) (cxfcmNeg FrP FrN rad o) P
          (fun _ => 0) ε Pm)

/-- Paper: proof of c:full-automata, the first term of (c:full-centred): the box bounds of the
positive centred half from the case-(B) sampling with the positive target (`cxfcmRepP`), the
local saving with a positive retained entry and the path bounds. -/
theorem cxfbx_posBox_of_paths (hW : WeakFiniteness)
    (hSP : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CXFcmSampStatement β cxfcmRepP)
    (hpath : CXFbxPosPathStatement) : CXFcmPosBoxStatement := by
  intro β _ hP hβZ hB S _ _ M h0 FrP rad o ho P hPI hP1 hlead hPpos k
  obtain ⟨nτ, τ, hpI, hpII⟩ := hpath β hP hβZ hB S M h0 FrP rad o ho P hPI hP1 hlead hPpos k
  have hBR := cxfnwP_boxOfRep_theorem hW β hP hβZ (S → S) (lowFirst M) FrP
  exact cxfbx_box_of_samp hP (lowFirst M) cxfcmRepP
    (fun sh ε N i F => cxfcmPLowerValue FrP sh.g₀ ε N τ i F) (hSP β hP hβZ hB)
    (cxfcm_pos_norm_le FrP rad ho) P hPI hP1 hlead hPpos k
    (fun sh => hBR sh k nτ τ) hpI hpII

/-- Paper: proof of c:full-automata, the second term of (c:full-centred): the box bounds of
the negative centred half from the case-(B) sampling with the negative target (`cxfcmRepN`),
the local saving of c:negative-window and the path bounds. -/
theorem cxfbx_negBox_of_paths (hW : WeakFiniteness)
    (hSN : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CXFcmSampStatement β cxfcmRepN)
    (hpath : CXFbxNegPathStatement) : CXFcmNegBoxStatement := by
  intro β _ hP hβZ hB S _ _ M h0 FrP FrN rad o ho P hPI hP1 hlead hPpos k
  obtain ⟨nτ, τ, hpI, hpII⟩ :=
    hpath β hP hβZ hB S M h0 FrP FrN rad o ho P hPI hP1 hlead hPpos k
  have hBR := cxfnw_boxOfRep_theorem hW β hP hβZ (S → S) (lowFirst M) FrN
  exact cxfbx_box_of_samp hP (lowFirst M) cxfcmRepN
    (fun sh ε N i F => cxfnwLowerValue FrN sh.g₀ ε N τ i F) (hSN β hP hβZ hB)
    (cxfcm_neg_norm_le FrP FrN rad ho) P hPI hP1 hlead hPpos k
    (fun sh => hBR sh k nτ τ) hpI hpII

/-- Paper: Theorem `c:full-automata`, (c:full-centred), from the case-(B) sampling for window
systems with the two targets, the local savings in one box and the path bounds of the two
centred halves. -/
theorem cxfcm_comparison_of_paths (hW : WeakFiniteness)
    (hSP : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CXFcmSampStatement β cxfcmRepP)
    (hSN : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      (3 ≤ dimP β ∨ 1 < calgNβ β) → CXFcmSampStatement β cxfcmRepN)
    (hpP : CXFbxPosPathStatement) (hpN : CXFbxNegPathStatement) : CXFcmStatement :=
  cxfcm_comparison_of_boxes (cxfbx_posBox_of_paths hW hSP hpP) (cxfbx_negBox_of_paths hW hSN hpN)

end GelfondSarnak.PisotNumeration
