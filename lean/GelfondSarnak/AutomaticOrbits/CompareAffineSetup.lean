import GelfondSarnak.AutomaticOrbits.CompareAffineModel

/-!
# Affine preparation: the fixed constants

Paper, §`b:affine-models`: "Let `Λ₀ > 0` be the minimum separation in the maximum norm of the
prime-proportion vectors of distinct representative bases … `0 < ε₀ ≤ 10⁻⁶ Λ₀`, …,
`L_* = 10(B₀ + 4)/τ`. … Increasing the fixed `L_*` is allowed when a larger fixed input-height
bound is required."

* `cmpAffineWindow B₀ = 10¹⁴ (B₀ + 4)`, the fixed window length (it dominates `10(B₀+4)/τ` for
  both `τ_I = 10⁻³` and `τ_{II} = 10⁻⁸`, and the full input range `X^{B₀ + 2}` below);
* `cmp_affine_setup`: `ε₀ = min(10⁻⁶, Λ₀/100)`, the rescaling factor `λ = 10⁻⁶/ε₀`, and, for all
  large `N`, the paper's grid at `(ε₀, N)` with the union bound of the test failures
  (`Transfer.eventually_rationalAffine_bad_proportion_le`);
* `cmp_affine_eval`: a rational polynomial of degree one is `α x + β₀`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Polynomial Transfer Targets Parameters Local Filter

/-- The fixed affine window length `10¹⁴ (B₀ + 4)`. -/
def cmpAffineWindow (B₀ : ℝ) : ℝ := (10 : ℝ) ^ 14 * (B₀ + 4)

theorem cmpAffineWindow_gt {B₀ : ℝ} (hB₀ : 0 ≤ B₀) : 11 < cmpAffineWindow B₀ := by
  unfold cmpAffineWindow
  nlinarith

/-- The affine Type-I exponent `b = 10⁻⁵`. -/
def cmpAffineC : ℝ := 1 / 100000

/-- Pairwise multiplicative independence of the comparison bases, in the form of the affine test
lemmas. -/
theorem cmp_shape_independent {t : ℕ} {q : Fin t → ℕ} (hind : MulIndependentBases q) :
    ∀ a b : Fin t, a ≠ b → ¬ MultiplicativelyDependent (q a) (q b) := by
  rintro a b hab ⟨m, n, hm, hn, h⟩
  have := hind a b hab m n h
  omega

/-- A rational polynomial of degree one evaluates as `lc(P) x + P(0)`. -/
theorem cmp_affine_eval (P : Polynomial ℚ) (hdeg : P.natDegree = 1) (y : ℝ) :
    (P.map (Rat.castHom ℝ)).eval y = (P.leadingCoeff : ℝ) * y + (P.coeff 0 : ℝ) := by
  have h := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hdeg]
  rw [hlc]
  conv_lhs => rw [h]
  simp

/-- Paper: §`b:affine-models`, the fixed constants. For pairwise independent bases there are
`0 < ε₀ ≤ 1/150` and `λ ≥ 1` with `λ ε₀ = 10⁻⁶` such that for all large `N` the paper's grid at
`(ε₀, N)` exists and, uniformly in `m_{fixed} ≤ N^{1/10}`, the constant multipliers, the
counting interval `[M, M + W)` with `W ≥ N^{100}`, the proportion of parameters failing an
upper, near or mixed test is at most `Q⁻¹`. -/
theorem cmp_affine_setup {shape : LocalShape} (star : Fin shape.baseCount)
    (hindep : ∀ a b, a ≠ b → ¬ MultiplicativelyDependent (shape.base a) (shape.base b))
    {w : ℝ} (hw : 11 < w) {As : ℤ} (hA : 0 < As) {Bs : ℕ} (hB : 1 ≤ Bs) :
    ∃ (ε₀ lam : ℝ) (_ : 1 ≤ lam), 0 < ε₀ ∧ ε₀ ≤ 1 / 150 ∧ lam * ε₀ = cmpAffineEps ∧
      ∀ᶠ N : ℝ in atTop, 1 ≤ N ∧
        ∃ grid : LocalGrid (rationalAffineLocalFixed shape star w hw) ε₀ N,
          (localRadix (rationalAffineLocalFixed shape star w hw) ε₀ N : ℝ) ≤ N ^ ε₀ ∧
          N ^ (ε₀ / 2) ≤ (localRadix (rationalAffineLocalFixed shape star w hw) ε₀ N : ℝ) ∧
          (∀ a, 2 ≤ localBaseRadix (rationalAffineLocalFixed shape star w hw) ε₀ N a) ∧
          ∀ (mFixed : ℕ), 1 ≤ mFixed → (mFixed : ℝ) ≤ N ^ (1 / 10 : ℝ) →
          ∀ (mConst : Fin shape.groups → ℕ) (M W : ℕ), 1 ≤ W → N ^ (100 : ℝ) ≤ (W : ℝ) →
            (((Finset.Ico M (M + W)).filter (fun v =>
              rationalAffineBadParam star w hw grid As Bs mFixed mConst v)).card : ℝ) /
                (W : ℝ) ≤
              ((localRadix (rationalAffineLocalFixed shape star w hw) ε₀ N : ℝ))⁻¹ := by
  let bases : DistinctBases := ⟨shape.baseCount, shape.baseCount_pos, shape.base,
    shape.base_ge_two, by
      intro a b heq
      by_contra hne
      exact hindep a b hne ⟨1, 1, by omega, by omega, by simp [heq]⟩⟩
  let Λ₀ : ℝ := baseSeparationGap bases
  have hΛ₀ : 0 < Λ₀ := baseSeparationGap_pos hindep
  let ε₀ : ℝ := min cmpAffineEps (Λ₀ / 100)
  have hε₀ : 0 < ε₀ := lt_min cmpAffineEps_pos (by positivity)
  have hε₀eps : ε₀ ≤ cmpAffineEps := min_le_left _ _
  have hε₀sep : ε₀ ≤ Λ₀ / 100 := min_le_right _ _
  have hε₀small : ε₀ ≤ 1 / 150 := hε₀eps.trans (by norm_num [cmpAffineEps])
  let lam : ℝ := cmpAffineEps / ε₀
  have hlam : 1 ≤ lam := by
    rw [le_div_iff₀ hε₀, one_mul]
    exact hε₀eps
  have hlamEq : lam * ε₀ = cmpAffineEps := div_mul_cancel₀ _ hε₀.ne'
  refine ⟨ε₀, lam, hlam, hε₀, hε₀small, hlamEq, ?_⟩
  have hgridEv := eventually_rationalAffineGrid (rationalAffineLocalFixed shape star w hw) hε₀
    (hε₀small.trans (by norm_num)) (fun _ => rfl)
  have hbadEv := eventually_rationalAffine_bad_proportion_le (shape := shape) star w hw hε₀
    (hε₀eps.trans (by norm_num [cmpAffineEps])) hindep hε₀sep hA hB
  filter_upwards [hgridEv, hbadEv, eventually_ge_atTop (1 : ℝ)] with N hgrid hbad hN1
  obtain ⟨grid, hlow, hTlb, hTub, hQub, hQlb, hQa2, _, _, hup_le⟩ := hgrid
  exact ⟨hN1, grid, hQub, hQlb, hQa2, fun mFixed hmFixed hmFixedUpper mConst M W hW hWlb =>
    hbad grid hlow hTlb hTub hQub hQlb hQa2 hup_le mFixed hmFixed hmFixedUpper mConst M W hW
      hWlb⟩

end GelfondSarnak.AutomaticOrbits
