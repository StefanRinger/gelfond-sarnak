import GelfondSarnak.Unconditional.OpenAIStatements
import GelfondSarnak.PrimeInputs.GRHStatement
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bridge from primitive Dirichlet GRH to `GRHDirichlet`

Every Dirichlet character `χ` of modulus `N` is induced from its primitive
character `χ.primitiveCharacter` of conductor `χ.conductor ∣ N`.
By `DirichletCharacter.LFunction_changeLevel`, `χ.LFunction s` is the product of
`χ.primitiveCharacter.LFunction s` and finitely many Euler factors
`1 - χ.primitiveCharacter p * p ^ (-s)` for primes `p ∣ N`.
For `Re(s) > 1 / 2`, every trivial zero is non-positive so cannot equal `s`,
every Euler factor is nonzero because `‖χ₀ p * p ^ (-s)‖ ≤ p ^ (-Re(s)) < 1`,
and `PrimitiveDirichletGRH` rules out any zero of `χ.primitiveCharacter.LFunction`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Unconditional

open DirichletCharacter

private lemma mem_trivialZeros_nonpos {q : ℕ} {χ : DirichletCharacter ℂ q} {k : ℤ}
    (hk : k ∈ trivialZeros χ) : k ≤ 0 := by
  unfold trivialZeros at hk
  split_ifs at hk with hq hodd
  · rcases hk with ⟨n, rfl⟩
    omega
  · rcases hk with ⟨n, rfl⟩
    omega
  · rcases hk with ⟨n, rfl⟩
    omega

private lemma not_mem_trivialZeros_of_re_pos {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : s ∉ Int.cast '' trivialZeros χ := by
  rintro ⟨k, hk, rfl⟩
  have hle : k ≤ 0 := mem_trivialZeros_nonpos hk
  have hre : ((k : ℂ)).re ≤ 0 := by simpa using (Int.cast_nonpos.mpr hle : (k : ℝ) ≤ 0)
  linarith

private lemma eulerFactor_ne_zero {M : ℕ} (χ : DirichletCharacter ℂ M)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  have heq : χ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
  have hnorm_eq : ‖χ p * (p : ℂ) ^ (-s)‖ = 1 := by
    rw [heq, norm_one]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
  have hrpow_lt : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp_one (neg_lt_zero.mpr hs)
  have hnorm_le : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) := by
    rw [norm_mul, hcpow]
    calc ‖χ p‖ * (p : ℝ) ^ (-s.re)
        ≤ 1 * (p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (χ.norm_le_one (p : ZMod M)) (Real.rpow_nonneg hp_pos.le _)
      _ = (p : ℝ) ^ (-s.re) := one_mul _
  linarith

/-- `PrimitiveDirichletGRH` (in the exact form of
`OAI.NumberTheory.GRH.generalized_riemann_hypothesis`) implies
`LambertDigits.PrimeInputs.Transcendence.GRHDirichlet`. -/
theorem grhDirichlet_of_primitive (h : PrimitiveDirichletGRH) :
    LambertDigits.PrimeInputs.Transcendence.GRHDirichlet := by
  intro N hN χ s hs hχs
  have hM_ne : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let χ₀ : DirichletCharacter ℂ χ.conductor := χ.primitiveCharacter
  have hfactor : χ = changeLevel χ.conductor_dvd_level χ₀ :=
    χ.changeLevel_primitiveCharacter.symm
  have hχ₀s : χ₀ ≠ 1 ∨ s ≠ 1 := by
    rcases hχs with hχ1 | hs1
    · left
      intro h1
      apply hχ1
      rw [hfactor, h1, changeLevel_one]
    · exact Or.inr hs1
  rw [hfactor, DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ₀ hχ₀s]
  refine mul_ne_zero ?_ ?_
  · intro hzero
    have hs_pos : 0 < s.re := by linarith
    have hre : s.re = 1 / 2 :=
      h χ.conductor χ₀ χ.primitiveCharacter_isPrimitive s hzero
        (not_mem_trivialZeros_of_re_pos χ₀ hs_pos)
    linarith
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact eulerFactor_ne_zero χ₀ (Nat.prime_of_mem_primeFactors hp) (by linarith)

end GelfondSarnak.Unconditional
