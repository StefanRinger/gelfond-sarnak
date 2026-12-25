import GelfondSarnak.PisotNumeration.CQuadBasic

/-!
# Theorem `c:quadratic-character` for `F = Z`

Paper, Appendix `pisot.tex`, proof of Theorem `c:quadratic-character`: "For `Z` use
Theorem `c:pisot-character`(P)." The score `Z(v) = ∑_{i ≥ 0} e_i(v)` is the case-(P) score
`z_+(v/c)` with `c = 1`, and `D_Z = D = a − 1 − σ = |f_β(1)|`. The proof is conditional on the
two inputs of case (P) (`CLocLocalStatement`, `CArithSamplingStatement`), exactly as
`cchar_masterCRowOne` and `crank_character`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

/-- `Z(v)` is the case-(P) score with `c = 1`. -/
theorem cquadZ_eq_pisotScore (β : ℝ) : cquadZ β = fun v => (pisotScore β 1 v : ℤ) := by
  funext v
  unfold cquadZ pisotScore
  split_ifs <;> simp

/-- Paper: c:quadratic-character for `F = Z` (both norms), from case (P) of
c:pisot-character with `c = 1`. -/
theorem cquad_charZ
    (hLoc : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CLocLocalStatement β)
    (hSamp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
      CArithSamplingStatement β)
    (q : CQuadData) (P : Polynomial ℚ) (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (J : Finset ℕ) (hJ : J.Nonempty)
    (hJ1 : P.natDegree = 1 → J.card = 1) (k : ℕ) :
    CCharScoreBound (cquadScore q.β .Z) (cquadDF q .Z) P J k := by
  have h := cchar_caseB_zplus hLoc hSamp q.β q.isPisot q.nonint P hPint hP1 hlead J hJ hJ1 k
  rw [cchar_pisotCharacterBound_iff, q.resonanceD_eq] at h
  show CCharScoreBound (cquadZ q.β) (cquadD q) P J k
  rw [cquadZ_eq_pisotScore]
  exact h

end GelfondSarnak.PisotNumeration
