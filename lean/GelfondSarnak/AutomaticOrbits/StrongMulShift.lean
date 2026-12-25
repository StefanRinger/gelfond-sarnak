import GelfondSarnak.AutomaticOrbits.AperiodicStatements
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# From genuine shifts to the orbit closure (strongly multiplicative case)

Paper: proof of `b:z1-one-a` ("We first work with any genuine shift `m ≥ 0`. … All estimates
are uniform over `m`. For fixed `X` and interval the sum is continuous on `X_g`, so its supremum
over the closure equals that over the original orbit.").

* `StrongMulShiftRateStatement`, `StrongMulShiftAperStatement`: the monomial estimates at the
  genuine shifts `T^m g`, uniformly in `m` (the analytic core of `b:z1-one-a`: contracting digits
  with `b:z1-pull`; unimodular digits with the carry decomposition, the inactive characters by the
  arithmetic input and the active ones by `b:z1-comparison` resp. `b:fixed-dilation-correlation`
  with Lemma `a:katai`).
* `sm_closure_bound`: a bound at all shifts holds on the closure (continuity at fixed `X`).
* `strongMulMonomialRate_of_shift`, `strongMulMonomialAper_of_shift`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open GelfondSarnak.PisotNumeration GelfondSarnak.Targets
open scoped ComplexConjugate

/-- Paper: proof of `b:z1-one-a` at the genuine shifts `T^m g`, quantitative part (power saving
for `μ, λ`), uniformly in `m`. -/
def StrongMulShiftRateStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ g : ℕ → ℂ, Morphic.BoundedSeq g → StronglyQMultiplicative q g →
    ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ (h : ℕ) (k : Fin h ⊕ Fin h →₀ ℕ),
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ m : ℕ,
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) * smObs (MvPolynomial.monomial k 1)
            (cfOrbShift (intEval P n).toNat (cfOrbShift m g))‖ ≤ C * X ^ (1 - η)

/-- Paper: proof of `b:aperiodic-orbit` (b) at the genuine shifts `T^m g` (fixed aperiodic
multiplicative `u`), uniformly in `m`. -/
def StrongMulShiftAperStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ g : ℕ → ℂ, Morphic.BoundedSeq g → StronglyQMultiplicative q g →
    ∀ P : Polynomial ℚ, IntegerValued P → (∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) →
    ∀ u : ℕ → ℂ, Morphic.CoprimeMultiplicative u → Morphic.ProgressionAperiodic u →
    ∀ (h : ℕ) (k : Fin h ⊕ Fin h →₀ ℕ), ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ m : ℕ,
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
        ‖∑ n ∈ Finset.Icc m₁ m₂, u n * smObs (MvPolynomial.monomial k 1)
            (cfOrbShift (intEval P n).toNat (cfOrbShift m g))‖ ≤ ε * X

/-- At fixed `X` the sum is a continuous function of the point. -/
theorem sm_sum_continuous {h : ℕ} (obs : MvPolynomial (Fin h ⊕ Fin h) ℂ) (S : Finset ℕ)
    (w : ℕ → ℂ) (p : ℕ → ℕ) :
    Continuous fun x : ℕ → ℂ => ∑ n ∈ S, w n * smObs obs (cfOrbShift (p n) x) := by
  refine continuous_finset_sum _ fun n _ => continuous_const.mul ?_
  unfold smObs cfOrbShift
  refine (MvPolynomial.continuous_eval obs).comp (continuous_pi fun v => ?_)
  cases v with
  | inl j => exact continuous_apply _
  | inr j => exact Complex.continuous_conj.comp (continuous_apply _)

/-- Paper: proof of `b:z1-one-a` ("its supremum over the closure equals that over the original
orbit"). -/
theorem sm_closure_bound {g : ℕ → ℂ} {h : ℕ} (obs : MvPolynomial (Fin h ⊕ Fin h) ℂ)
    (S : Finset ℕ) (w : ℕ → ℂ) (p : ℕ → ℕ) {B : ℝ}
    (hB : ∀ m : ℕ, ‖∑ n ∈ S, w n * smObs obs (cfOrbShift (p n) (cfOrbShift m g))‖ ≤ B) :
    ∀ x ∈ cfOrbClosure g, ‖∑ n ∈ S, w n * smObs obs (cfOrbShift (p n) x)‖ ≤ B := by
  intro x hx
  have hcl : IsClosed {x : ℕ → ℂ | ‖∑ n ∈ S, w n * smObs obs (cfOrbShift (p n) x)‖ ≤ B} :=
    isClosed_le (continuous_norm.comp (sm_sum_continuous obs S w p)) continuous_const
  have hsub : cfOrbClosure g ⊆
      {x : ℕ → ℂ | ‖∑ n ∈ S, w n * smObs obs (cfOrbShift (p n) x)‖ ≤ B} := by
    apply closure_minimal _ hcl
    rintro _ ⟨m, rfl⟩
    exact hB m
  exact hsub hx

/-- `b:z1-one-a`, monomials on the closure from the genuine shifts. -/
theorem strongMulMonomialRate_of_shift (h : StrongMulShiftRateStatement) :
    StrongMulMonomialRateStatement := by
  intro q hq g hg hsm P hP hPn hh k
  obtain ⟨η, C, hη, hb⟩ := h q hq g hg hsm P hP hPn hh k
  exact ⟨η, C, hη, fun X hX x hx u hu m₁ m₂ hm₁ hm₂ =>
    sm_closure_bound _ _ _ _ (fun m => hb X hX m u hu m₁ m₂ hm₁ hm₂) x hx⟩

/-- `b:aperiodic-orbit` (b), monomials on the closure from the genuine shifts. -/
theorem strongMulMonomialAper_of_shift (h : StrongMulShiftAperStatement) :
    StrongMulMonomialAperStatement := by
  intro q hq g hg hsm P hP hPn u hu hap hh k ε hε
  obtain ⟨X₀, hX₀⟩ := h q hq g hg hsm P hP hPn u hu hap hh k ε hε
  exact ⟨X₀, fun X hX x hx m₁ m₂ hm₁ hm₂ =>
    sm_closure_bound _ _ _ _ (fun m => hX₀ X hX m m₁ m₂ hm₁ hm₂) x hx⟩

end GelfondSarnak.AutomaticOrbits
