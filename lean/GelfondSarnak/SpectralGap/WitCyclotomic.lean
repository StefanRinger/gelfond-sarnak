import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Ring

/-!
# Irreducibility over prime cyclotomic fields

Paper: e:pisot-witness. An irreducible rational polynomial stays irreducible over `ℚ(ζ_ℓ)` for
all but finitely many primes `ℓ`. The set of roots of the factor containing one fixed root is one
of finitely many sets, and two different primes with the same set would give a rational factor.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Polynomial IntermediateField Module

/-- The standard primitive root of unity. -/
def witZeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

theorem witZeta_primitive (n : ℕ) (hn : n ≠ 0) : IsPrimitiveRoot (witZeta n) n :=
  Complex.isPrimitiveRoot_exp n hn

/-- The cyclotomic field `ℚ(ζ_n)` inside `ℂ`. -/
def witCyc (n : ℕ) : IntermediateField ℚ ℂ := ℚ⟮witZeta n⟯

theorem witZeta_isIntegral (n : ℕ) (hn : n ≠ 0) : IsIntegral ℚ (witZeta n) :=
  (witZeta_primitive n hn).isIntegral (Nat.pos_of_ne_zero hn) |>.tower_top

theorem witCyc_finrank (n : ℕ) (hn : n ≠ 0) : finrank ℚ (witCyc n) = n.totient := by
  rw [witCyc, adjoin.finrank (witZeta_isIntegral n hn),
    ← cyclotomic_eq_minpoly_rat (witZeta_primitive n hn) (Nat.pos_of_ne_zero hn),
    natDegree_cyclotomic]

theorem witCyc_finite (n : ℕ) (hn : n ≠ 0) : FiniteDimensional ℚ (witCyc n) :=
  adjoin.finiteDimensional (witZeta_isIntegral n hn)

/-- Cyclotomic fields of coprime conductors intersect in `ℚ`. -/
theorem witCyc_inf (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) :
    witCyc m ⊓ witCyc n = ⊥ := by
  have := witCyc_finite m hm
  have := witCyc_finite n hn
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  have hle : witCyc (m * n) ≤ witCyc m ⊔ witCyc n := by
    rw [witCyc, adjoin_simple_le_iff]
    -- `ζ_{mn} = ζ_m ^ a * ζ_n ^ b` from Bezout
    have hbez := Nat.gcd_eq_gcd_ab m n
    rw [hmn] at hbez
    have hz : witZeta (m * n) = witZeta m ^ (m.gcdB n) * witZeta n ^ (m.gcdA n) := by
      unfold witZeta
      rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
      congr 1
      have h1 : (1 : ℂ) = m * (m.gcdA n : ℂ) + n * (m.gcdB n : ℂ) := by exact_mod_cast hbez
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      push_cast
      field_simp
      linear_combination h1
    rw [hz]
    refine mul_mem (zpow_mem ?_ _) (zpow_mem ?_ _)
    · exact (le_sup_left : witCyc m ≤ _) (mem_adjoin_simple_self ℚ _)
    · exact (le_sup_right : witCyc n ≤ _) (mem_adjoin_simple_self ℚ _)
  have h1 : finrank ℚ ↥(witCyc m ⊔ witCyc n) = finrank ℚ (witCyc m) * finrank ℚ (witCyc n) := by
    refine le_antisymm (finrank_sup_le _ _) ?_
    rw [witCyc_finrank m hm, witCyc_finrank n hn, ← Nat.totient_mul hmn,
      ← witCyc_finrank (m * n) hmn0]
    exact finrank_le_of_le_right hle
  exact (LinearDisjoint.of_finrank_sup h1).inf_eq_bot

/-- Polynomials over `ℂ` with coefficients in an intermediate field. -/
theorem witLift (K : IntermediateField ℚ ℂ) (f : ℂ[X]) (hf : ∀ n, f.coeff n ∈ K) :
    ∃ g : K[X], g.map (algebraMap K ℂ) = f := by
  have : f ∈ Polynomial.lifts (algebraMap K ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hf n⟩, rfl⟩
  exact (Polynomial.mem_lifts _).mp this

/-- For all but finitely many primes `ℓ`, a polynomial over `ℚ(ζ_ℓ)` vanishing at one root of an
irreducible rational polynomial vanishes at all its roots. -/
theorem witIrreducible_cyclotomic (P : ℚ[X]) (hP : Irreducible P) (θ : ℂ)
    (hθ : aeval θ P = 0) :
    {ℓ : ℕ | ℓ.Prime ∧ ¬ ∀ f : ℂ[X], (∀ n, f.coeff n ∈ witCyc ℓ) → f.eval θ = 0 →
      ∀ α : ℂ, aeval α P = 0 → f.eval α = 0}.Finite := by
  classical
  set Q : ℂ[X] := P.map (algebraMap ℚ ℂ) with hQ
  have hQ0 : Q ≠ 0 := Polynomial.map_ne_zero hP.ne_zero
  have hQsep : Q.Separable := hP.separable.map
  have hQeval : ∀ α : ℂ, Q.eval α = 0 ↔ aeval α P = 0 := fun α => by
    rw [hQ, eval_map_algebraMap]
  -- the factor over the cyclotomic field
  let g : ℕ → ℂ[X] := fun ℓ => (minpoly (witCyc ℓ) θ).map (algebraMap (witCyc ℓ) ℂ)
  let S : ℕ → Finset ℂ := fun ℓ => (g ℓ).roots.toFinset
  have hθint : IsIntegral ℚ θ := by
    rw [← isAlgebraic_iff_isIntegral]; exact ⟨P, hP.ne_zero, hθ⟩
  have hgmonic : ∀ ℓ, (g ℓ).Monic := fun ℓ =>
    (minpoly.monic (hθint.tower_top (A := witCyc ℓ))).map _
  have hgdvd : ∀ ℓ, g ℓ ∣ Q := by
    intro ℓ
    have h1 : minpoly (witCyc ℓ) θ ∣ P.map (algebraMap ℚ (witCyc ℓ)) := by
      apply minpoly.dvd
      rw [aeval_map_algebraMap]; exact hθ
    have h2 := Polynomial.map_dvd (algebraMap (witCyc ℓ) ℂ) h1
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h2
  have hgprod : ∀ ℓ, g ℓ = ∏ α ∈ S ℓ, (X - C α) := by
    intro ℓ
    have h1 : (g ℓ).roots.Nodup := nodup_roots (hQsep.of_dvd (hgdvd ℓ))
    have h2 := (IsAlgClosed.splits (g ℓ)).eq_prod_roots_of_monic (hgmonic ℓ)
    conv_lhs => rw [h2]
    rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr h1]
  have hgθ : ∀ ℓ, (g ℓ).eval θ = 0 := fun ℓ => by
    simp only [g]; rw [eval_map_algebraMap]; exact minpoly.aeval _ _
  have hbad : ∀ ℓ, (¬ ∀ f : ℂ[X], (∀ n, f.coeff n ∈ witCyc ℓ) → f.eval θ = 0 →
      ∀ α : ℂ, aeval α P = 0 → f.eval α = 0) → ¬ ∀ α : ℂ, aeval α P = 0 → (g ℓ).eval α = 0 := by
    intro ℓ hneg hall
    apply hneg
    intro f hf hfθ α hα
    obtain ⟨f', hf'⟩ := witLift _ f hf
    have h1 : minpoly (witCyc ℓ) θ ∣ f' := by
      apply minpoly.dvd
      rw [← eval_map_algebraMap, hf']; exact hfθ
    have h2 := Polynomial.map_dvd (algebraMap (witCyc ℓ) ℂ) h1
    rw [hf'] at h2
    exact eval_eq_zero_of_dvd_of_eval_eq_zero h2 (hall α hα)
  refine Set.Finite.of_finite_image (f := S) ?_ ?_
  · refine (Q.roots.toFinset.powerset.finite_toSet).subset ?_
    rintro _ ⟨ℓ, -, rfl⟩
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset, S]
    intro α hα
    rw [Multiset.mem_toFinset] at hα ⊢
    exact Multiset.mem_of_le (roots.le_of_dvd hQ0 (hgdvd ℓ)) hα
  · intro ℓ hℓ ℓ' hℓ' hS
    by_contra hne
    have hg : g ℓ = g ℓ' := by rw [hgprod ℓ, hgprod ℓ', hS]
    have hcop : ℓ.Coprime ℓ' := (Nat.coprime_primes hℓ.1 hℓ'.1).mpr hne
    have hinf := witCyc_inf ℓ ℓ' hℓ.1.ne_zero hℓ'.1.ne_zero hcop
    have hcoeff : ∀ n, (g ℓ).coeff n ∈ (⊥ : IntermediateField ℚ ℂ) := by
      intro n
      rw [← hinf, IntermediateField.mem_inf]
      refine ⟨?_, ?_⟩
      · simp only [g, coeff_map]; exact Subtype.coe_prop _
      · rw [hg]; simp only [g, coeff_map]; exact Subtype.coe_prop _
    have hrat : g ℓ ∈ Polynomial.lifts (algebraMap ℚ ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (hcoeff n)
      exact ⟨q, hq⟩
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp hrat
    apply hbad ℓ hℓ.2
    intro α hα
    have hqθ : aeval θ q = 0 := by rw [← eval_map_algebraMap, hq]; exact hgθ ℓ
    have hPq : P ∣ q := by
      by_contra hnd
      obtain ⟨a, b, hab⟩ := (hP.coprime_iff_not_dvd.mpr hnd)
      have := congrArg (aeval θ) hab
      simp [hθ, hqθ] at this
    rw [← hq, eval_map_algebraMap]
    obtain ⟨r, rfl⟩ := hPq
    rw [map_mul, hα, zero_mul]

end GelfondSarnak.Spectral
