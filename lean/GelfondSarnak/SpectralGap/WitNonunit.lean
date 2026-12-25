import GelfondSarnak.SpectralGap.Interface
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The zero-point test for irreducible nonunit incidence polynomials

Paper: e:irreducible-nonunit and e:nonunit-zero-test. All roots of an irreducible rational
polynomial have the same absolute norm in its splitting field. A failure of the zero-point test
would express `θ` as a product of roots with an even total exponent.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Polynomial IntermediateField Module
open scoped ComplexConjugate

/-- Paper: e:nonunit-zero-test. The absolute norm of a root of an irreducible monic rational
polynomial in a finite extension depends only on the polynomial. -/
theorem witNorm_root {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (P : ℚ[X]) (hPirr : Irreducible P) (hPmon : P.Monic) (x : E) (hx : aeval x P = 0) :
    |Algebra.norm ℚ x| = |P.coeff 0| ^ (finrank ℚ E / P.natDegree) := by
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hmin : minpoly ℚ x = P := (minpoly.eq_of_irreducible_of_monic hPirr hx hPmon).symm
  have hd : 0 < P.natDegree := hPirr.natDegree_pos
  have hk : finrank ℚ ℚ⟮x⟯ * finrank ℚ⟮x⟯ E = finrank ℚ E := finrank_mul_finrank ℚ ℚ⟮x⟯ E
  rw [adjoin.finrank hint, hmin] at hk
  have hk' : finrank ℚ E / P.natDegree = finrank ℚ⟮x⟯ E := by
    rw [← hk, Nat.mul_div_cancel_left _ hd]
  rw [hk', Algebra.norm_eq_norm_adjoin ℚ x, abs_pow]
  congr 1
  have h1 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hint)
  rw [adjoin.powerBasis_gen, minpoly_gen, hmin] at h1
  rw [h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Paper: e:nonunit-zero-test. -/
theorem witNonunit_obstruction (P : ℚ[X]) (hPirr : Irreducible P) (hPmon : P.Monic)
    (hdet : 2 ≤ |P.coeff 0|) (S : Finset ℂ) (hS : ∀ α ∈ S, aeval α P = 0)
    (ν θ : ℂ) (hν : aeval ν P = 0) (hθ : aeval θ P = 0) (m : ℂ → ℕ)
    (h : (ν * conj ν) * ∏ α ∈ S, (if ‖α‖ ≤ 1 then (α * conj α) ^ m α else 1) =
      θ * ∏ α ∈ S, (if ‖α‖ ≤ 1 then 1 else (α * conj α) ^ m α)) : False := by
  classical
  set E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ) with hE
  have : IsSplittingField ℚ E P :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ E := IsSplittingField.finiteDimensional E P
  have hmemE : ∀ x : ℂ, aeval x P = 0 → x ∈ E := fun x hx =>
    IntermediateField.subset_adjoin ℚ _ ((mem_rootSet).mpr ⟨hPirr.ne_zero, hx⟩)
  have hconjroot : ∀ x : ℂ, aeval x P = 0 → aeval (conj x) P = 0 := by
    intro x hx
    have := aeval_algHom_apply ((Complex.conjAe.toAlgHom).restrictScalars ℚ) x P
    rw [hx, map_zero] at this
    exact this
  let r : ℂ → E := fun x => if hx : x ∈ E then ⟨x, hx⟩ else 0
  have hr : ∀ x : ℂ, x ∈ E → ((r x : E) : ℂ) = x := fun x hx => by simp [r, hx]
  have hraeval : ∀ x : ℂ, aeval x P = 0 → aeval (r x) P = 0 := by
    intro x hx
    apply Subtype.ext
    rw [show ((aeval (r x) P : E) : ℂ) = aeval ((r x : E) : ℂ) P from
      (aeval_algHom_apply E.val (r x) P).symm, hr x (hmemE x hx), hx]
    rfl
  set Λ : ℚ := |P.coeff 0| ^ (finrank ℚ E / P.natDegree) with hΛ
  have hN : ∀ x : ℂ, aeval x P = 0 → |Algebra.norm ℚ (r x)| = Λ := fun x hx =>
    witNorm_root P hPirr hPmon (r x) (hraeval x hx)
  -- the identity inside `E`
  set A : ℂ → E := fun α => if ‖α‖ ≤ 1 then (r α * r (conj α)) ^ m α else 1 with hA
  set B : ℂ → E := fun α => if ‖α‖ ≤ 1 then 1 else (r α * r (conj α)) ^ m α with hB
  have hr' : ∀ x : ℂ, x ∈ E → E.val (r x) = x := fun x hx => hr x hx
  have hid : r ν * r (conj ν) * ∏ α ∈ S, A α = r θ * ∏ α ∈ S, B α := by
    suffices key : E.val (r ν * r (conj ν) * ∏ α ∈ S, A α) = E.val (r θ * ∏ α ∈ S, B α) from
      Subtype.val_injective key
    rw [map_mul, map_mul, map_mul, map_prod E.val, map_prod E.val, hr' ν (hmemE ν hν),
      hr' _ (hmemE _ (hconjroot ν hν)), hr' θ (hmemE θ hθ)]
    have hAv : ∀ α ∈ S, E.val (A α) = if ‖α‖ ≤ 1 then (α * conj α) ^ m α else 1 := by
      intro α hα
      simp only [hA]
      split_ifs <;> simp [map_pow, map_mul, hr' α (hmemE α (hS α hα)),
        hr' _ (hmemE _ (hconjroot α (hS α hα)))]
    have hBv : ∀ α ∈ S, E.val (B α) = if ‖α‖ ≤ 1 then 1 else (α * conj α) ^ m α := by
      intro α hα
      simp only [hB]
      split_ifs <;> simp [map_pow, map_mul, hr' α (hmemE α (hS α hα)),
        hr' _ (hmemE _ (hconjroot α (hS α hα)))]
    rw [Finset.prod_congr rfl hAv, Finset.prod_congr rfl hBv]
    exact h
  have hnA : ∀ α ∈ S, |Algebra.norm ℚ (A α)| =
      Λ ^ (if ‖α‖ ≤ 1 then 2 * m α else 0) := by
    intro α hα
    simp only [hA]
    split_ifs
    · rw [map_pow, map_mul, abs_pow, abs_mul, hN α (hS α hα), hN _ (hconjroot α (hS α hα)),
        ← sq, ← pow_mul]
    · simp
  have hnB : ∀ α ∈ S, |Algebra.norm ℚ (B α)| =
      Λ ^ (if ‖α‖ ≤ 1 then 0 else 2 * m α) := by
    intro α hα
    simp only [hB]
    split_ifs
    · simp
    · rw [map_pow, map_mul, abs_pow, abs_mul, hN α (hS α hα), hN _ (hconjroot α (hS α hα)),
        ← sq, ← pow_mul]
  have hnorm := congrArg (fun x => |Algebra.norm ℚ x|) hid
  simp only [map_mul, map_prod, abs_mul, Finset.abs_prod] at hnorm
  rw [hN ν hν, hN _ (hconjroot ν hν), hN θ hθ, Finset.prod_congr rfl hnA,
    Finset.prod_congr rfl hnB, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    ← sq, ← pow_add, ← pow_succ'] at hnorm
  -- `Λ > 1`
  have hd : 0 < P.natDegree := hPirr.natDegree_pos
  have hkpos : 0 < finrank ℚ E / P.natDegree := by
    have h1 := witNorm_root P hPirr hPmon (r θ) (hraeval θ hθ)
    have hmin : minpoly ℚ (r θ) = P :=
      (minpoly.eq_of_irreducible_of_monic hPirr (hraeval θ hθ) hPmon).symm
    have hk : finrank ℚ ℚ⟮r θ⟯ * finrank ℚ⟮r θ⟯ E = finrank ℚ E :=
      finrank_mul_finrank ℚ ℚ⟮r θ⟯ E
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral (r θ)), hmin] at hk
    rw [← hk, Nat.mul_div_cancel_left _ hd]
    exact finrank_pos
  have hΛ1 : 1 < Λ := by
    rw [hΛ]
    exact one_lt_pow₀ (by linarith) hkpos.ne'
  have hexp := pow_right_injective₀ (by linarith : (0 : ℚ) < Λ) hΛ1.ne' hnorm
  have hsplit : ∀ T : Finset ℂ, (∑ α ∈ T, (if ‖α‖ ≤ 1 then 2 * m α else 0)) % 2 = 0 ∧
      (∑ α ∈ T, (if ‖α‖ ≤ 1 then 0 else 2 * m α)) % 2 = 0 := by
    intro T
    constructor <;>
    · rw [Finset.sum_nat_mod]
      rw [Finset.sum_eq_zero fun α _ => by split_ifs <;> simp]
      rfl
  obtain ⟨h1, h2⟩ := hsplit S
  omega

/-- Paper: e:irreducible-nonunit. No root of an irreducible monic rational polynomial with
`|P(0)| ≥ 2` lies on the unit circle. -/
theorem witNonunit_hyperbolic (P : ℚ[X]) (hPirr : Irreducible P) (hPmon : P.Monic)
    (hdet : 2 ≤ |P.coeff 0|) (α : ℂ) (hα : aeval α P = 0) (h1 : ‖α‖ = 1) : False := by
  classical
  set E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ) with hE
  have : IsSplittingField ℚ E P :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ E := IsSplittingField.finiteDimensional E P
  have hmemE : ∀ x : ℂ, aeval x P = 0 → x ∈ E := fun x hx =>
    IntermediateField.subset_adjoin ℚ _ ((mem_rootSet).mpr ⟨hPirr.ne_zero, hx⟩)
  have hconjroot : ∀ x : ℂ, aeval x P = 0 → aeval (conj x) P = 0 := by
    intro x hx
    have := aeval_algHom_apply ((Complex.conjAe.toAlgHom).restrictScalars ℚ) x P
    rw [hx, map_zero] at this
    exact this
  let r : ℂ → E := fun x => if hx : x ∈ E then ⟨x, hx⟩ else 0
  have hr : ∀ x : ℂ, x ∈ E → ((r x : E) : ℂ) = x := fun x hx => by simp [r, hx]
  have hraeval : ∀ x : ℂ, aeval x P = 0 → aeval (r x) P = 0 := by
    intro x hx
    apply Subtype.ext
    rw [show ((aeval (r x) P : E) : ℂ) = aeval ((r x : E) : ℂ) P from
      (aeval_algHom_apply E.val (r x) P).symm, hr x (hmemE x hx), hx]
    rfl
  have hid : r α * r (conj α) = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_mul, hr α (hmemE α hα), hr _ (hmemE _ (hconjroot α hα)),
      Complex.mul_conj', h1]
    simp
  have hnorm := congrArg (fun x => |Algebra.norm ℚ x|) hid
  simp only [map_mul, abs_mul, map_one, abs_one] at hnorm
  rw [witNorm_root P hPirr hPmon _ (hraeval α hα),
    witNorm_root P hPirr hPmon _ (hraeval _ (hconjroot α hα)), ← sq] at hnorm
  have hd : 0 < P.natDegree := hPirr.natDegree_pos
  have hkpos : 0 < finrank ℚ E / P.natDegree := by
    have hmin : minpoly ℚ (r α) = P :=
      (minpoly.eq_of_irreducible_of_monic hPirr (hraeval α hα) hPmon).symm
    have hk : finrank ℚ ℚ⟮r α⟯ * finrank ℚ⟮r α⟯ E = finrank ℚ E :=
      finrank_mul_finrank ℚ ℚ⟮r α⟯ E
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral (r α)), hmin] at hk
    rw [← hk, Nat.mul_div_cancel_left _ hd]
    exact finrank_pos
  have hΛ1 : 1 < |P.coeff 0| ^ (finrank ℚ E / P.natDegree) :=
    one_lt_pow₀ (by linarith) hkpos.ne'
  nlinarith

end GelfondSarnak.Spectral
