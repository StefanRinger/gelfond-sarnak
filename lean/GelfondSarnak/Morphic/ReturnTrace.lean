import GelfondSarnak.Morphic.PairStatements
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The residual Pisot case: the algebra of (d:return-trace)

Paper, subsection d:returns, "The residual Pisot case and return-word recoding": "Suppose all
non-Perron roots of the return-length recurrence have modulus less than one. Its rational monic
polynomial divides an integral monic characteristic polynomial, so its irreducible factors are
integral by Gauss's lemma. The factor of `Λ` shows that `Λ` is Pisot, integers included. Every
other factor can only be `X`: a nonzero algebraic integer cannot have all conjugates strictly
inside the unit disk, by its nonzero integer norm."

* `eq_one_of_roots_small`: a monic rational divisor of a monic integral polynomial, prime to `X`,
  with all complex roots in the open unit disk, is `1` (the norm argument);
* `eq_X_pow_mul_minpoly`: the recurrence polynomial is `X^{i₀}` times the minimal polynomial of
  the simple root `Λ`;
* `isPisot_of_returnRecurrence`: `Λ > 1` is Pisot (integers included), and the recurrence polynomial
  is `X^{i₀} f_Λ` with `f_Λ` the integral minimal polynomial.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

open Polynomial

/-- `‖∏ z‖ ≤ 1` for a multiset of complex numbers of norm at most one. -/
theorem norm_multiset_prod_le_one (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := hs a (Multiset.mem_cons_self a s)
    have h2 := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    calc ‖a‖ * ‖s.prod‖ ≤ 1 * 1 := mul_le_mul ha h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- `‖∏ z‖ < 1` for a nonempty multiset of complex numbers of norm less than one. -/
theorem norm_multiset_prod_lt_one (s : Multiset ℂ) (hs0 : s ≠ 0) (hs : ∀ z ∈ s, ‖z‖ < 1) :
    ‖s.prod‖ < 1 := by
  obtain ⟨a, ha0⟩ := Multiset.exists_mem_of_ne_zero hs0
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha0
  rw [Multiset.prod_cons, norm_mul]
  have ha := hs _ (Multiset.mem_cons_self _ t)
  have h2 := norm_multiset_prod_le_one t fun z hz => (hs z (Multiset.mem_cons_of_mem hz)).le
  calc ‖_‖ * ‖t.prod‖ ≤ ‖_‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact ha

/-- A monic rational polynomial dividing a monic integral one, all of whose complex roots lie
strictly inside the unit disk and do not vanish, is constant. -/
theorem eq_one_of_roots_small {k : ℚ[X]} (hk : k.Monic) {g : ℤ[X]} (hg : g.Monic)
    (hdvd : k ∣ g.map (algebraMap ℤ ℚ)) (hX : ¬ X ∣ k)
    (hsmall : ∀ z : ℂ, aeval z k = 0 → ‖z‖ < 1) : k = 1 := by
  set kc := k.map (algebraMap ℚ ℂ) with hkc
  have hkcm : kc.Monic := hk.map _
  have hspl : kc.Splits := IsAlgClosed.splits kc
  have hc0 := hspl.coeff_zero_eq_prod_roots_of_monic hkcm
  have hroot : ∀ z ∈ kc.roots, aeval z k = 0 := by
    intro z hz
    rw [mem_roots_map hk.ne_zero] at hz
    rwa [aeval_def]
  have hint : ∀ z ∈ kc.roots, IsIntegral ℤ z := by
    intro z hz
    obtain ⟨r, hr⟩ := hdvd
    refine ⟨g, hg, ?_⟩
    have h1 : aeval z (g.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hr, map_mul, hroot z hz, zero_mul]
    rw [aeval_map_algebraMap] at h1
    rwa [aeval_def] at h1
  have hprod : IsIntegral ℤ kc.roots.prod := by
    refine Multiset.prod_induction (IsIntegral ℤ) _ (fun a b ha hb => ha.mul hb) isIntegral_one ?_
    exact hint
  have hcoeff : IsIntegral ℤ (algebraMap ℚ ℂ (k.coeff 0)) := by
    have : algebraMap ℚ ℂ (k.coeff 0) = (-1) ^ kc.natDegree * kc.roots.prod := by
      rw [← hc0, hkc, coeff_map]
    rw [this]
    exact (IsIntegral.pow (isIntegral_one.neg) _).mul hprod
  have hcoeffQ : IsIntegral ℤ (k.coeff 0) :=
    isIntegral_algebraMap_iff.mp hcoeff
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hcoeffQ
  have hne : k.coeff 0 ≠ 0 := fun h => hX (X_dvd_iff.mpr h)
  by_contra hk1
  have hdeg : kc.natDegree ≠ 0 := by
    intro h0
    rw [hkc, natDegree_map] at h0
    exact hk1 (Polynomial.eq_one_of_monic_natDegree_zero hk h0)
  have hrne : kc.roots ≠ 0 := by
    intro h
    have := hspl.natDegree_eq_card_roots
    rw [h, Multiset.card_zero] at this
    exact hdeg this
  have hlt : ‖kc.roots.prod‖ < 1 :=
    norm_multiset_prod_lt_one _ hrne fun z hz => hsmall z (hroot z hz)
  have hnorm : ‖algebraMap ℚ ℂ (k.coeff 0)‖ = ‖kc.roots.prod‖ := by
    rw [← coeff_map, ← hkc, hc0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [← hm] at hnorm hne
  have hm0 : m ≠ 0 := by rintro rfl; simp at hne
  have : (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (algebraMap ℤ ℚ m)‖ := by
    have e : algebraMap ℚ ℂ (algebraMap ℤ ℚ m) = (m : ℂ) := by simp
    rw [e, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm0
  linarith

/-- (d:return-trace), algebraic part: a monic rational recurrence polynomial dividing a monic
integral one, with a simple real root `Λ ≠ 0` and all other complex roots strictly inside the
unit disk, is `X^{i₀}` times the minimal polynomial of `Λ`. -/
theorem eq_X_pow_mul_minpoly {f : ℚ[X]} (hf : f.Monic) {g : ℤ[X]} (hg : g.Monic)
    (hdvd : f ∣ g.map (algebraMap ℤ ℚ)) {Λ : ℝ} (hΛ0 : Λ ≠ 0) (hroot : aeval Λ f = 0)
    (hsimple : ¬ (minpoly ℚ Λ) ^ 2 ∣ f)
    (hsmall : ∀ z : ℂ, aeval z f = 0 → z ≠ (Λ : ℂ) → ‖z‖ < 1) :
    ∃ i0 : ℕ, f = X ^ i0 * minpoly ℚ Λ := by
  obtain ⟨h, hfh, hXh⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf.ne_zero 0
  simp only [map_zero, sub_zero] at hfh hXh
  set i0 := rootMultiplicity 0 f
  have hhm : h.Monic := Monic.of_mul_monic_left (monic_X_pow i0) (hfh ▸ hf)
  have hΛh : aeval Λ h = 0 := by
    rw [hfh, map_mul, map_pow, aeval_X] at hroot
    exact (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero _ hΛ0)
  have hint : IsIntegral ℚ Λ := ⟨h, hhm, by rwa [aeval_def] at hΛh⟩
  obtain ⟨k, hk⟩ := minpoly.dvd ℚ Λ hΛh
  have hkm : k.Monic := Monic.of_mul_monic_left (minpoly.monic hint) (hk ▸ hhm)
  have hXk : ¬ X ∣ k := fun hd => hXh (hk ▸ dvd_mul_of_dvd_right hd _)
  have hkΛ : aeval Λ k ≠ 0 := by
    intro h0
    obtain ⟨k', hk'⟩ := minpoly.dvd ℚ Λ h0
    exact hsimple ⟨X ^ i0 * k', by rw [hfh, hk, hk']; ring⟩
  have hkf : k ∣ f := ⟨X ^ i0 * minpoly ℚ Λ, by rw [hfh, hk]; ring⟩
  have hk1 : k = 1 := by
    refine eq_one_of_roots_small hkm hg (hkf.trans hdvd) hXk fun z hz => ?_
    refine hsmall z ?_ ?_
    · obtain ⟨r, hr⟩ := hkf
      rw [hr, map_mul, hz, zero_mul]
    · intro hzΛ
      apply hkΛ
      rw [hzΛ] at hz
      have e := aeval_algebraMap_apply ℂ Λ k
      rw [Complex.coe_algebraMap] at e
      rw [e] at hz
      exact_mod_cast hz
  exact ⟨i0, by rw [hfh, hk, hk1, mul_one]⟩

/-- (d:return-trace): under the hypotheses of `eq_X_pow_mul_minpoly`, `Λ` is an algebraic
integer whose other conjugates lie strictly inside the unit disk. -/
theorem pisot_of_recurrence {f : ℚ[X]} (hf : f.Monic) {g : ℤ[X]} (hg : g.Monic)
    (hdvd : f ∣ g.map (algebraMap ℤ ℚ)) {Λ : ℝ} (hΛ0 : Λ ≠ 0) (hroot : aeval Λ f = 0)
    (hsimple : ¬ (minpoly ℚ Λ) ^ 2 ∣ f)
    (hsmall : ∀ z : ℂ, aeval z f = 0 → z ≠ (Λ : ℂ) → ‖z‖ < 1) :
    IsIntegral ℤ Λ ∧ (∀ z : ℂ, aeval z (minpoly ℤ Λ) = 0 → z ≠ (Λ : ℂ) → ‖z‖ < 1) ∧
      ∃ i0 : ℕ, f = X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ) := by
  have hZ : IsIntegral ℤ Λ := by
    refine ⟨g, hg, ?_⟩
    obtain ⟨r, hr⟩ := hdvd
    have h1 : aeval Λ (g.map (algebraMap ℤ ℚ)) = 0 := by rw [hr, map_mul, hroot, zero_mul]
    rw [aeval_map_algebraMap] at h1
    rwa [aeval_def] at h1
  have hmin : minpoly ℚ Λ = (minpoly ℤ Λ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hZ
  obtain ⟨i0, hi0⟩ := eq_X_pow_mul_minpoly hf hg hdvd hΛ0 hroot hsimple hsmall
  refine ⟨hZ, fun z hz hzΛ => hsmall z ?_ hzΛ, i0, by rw [hi0, hmin]⟩
  rw [hi0, map_mul, hmin, aeval_map_algebraMap, hz, mul_zero]

/-- Paper, (d:return-trace), algebraic part: if the return-length recurrence `f` (monic,
rational, dividing the integral characteristic polynomial `g`) has the simple Perron root
`Λ > 1` and all its other roots have modulus less than one, then `Λ` is Pisot (integers
included) and `f = X^{i₀} f_Λ`. -/
theorem isPisot_of_returnRecurrence {f : ℚ[X]} (hf : f.Monic) {g : ℤ[X]} (hg : g.Monic)
    (hdvd : f ∣ g.map (algebraMap ℤ ℚ)) {Λ : ℝ} (hΛ : 1 < Λ) (hroot : aeval Λ f = 0)
    (hsimple : ¬ (minpoly ℚ Λ) ^ 2 ∣ f)
    (hsmall : ∀ z : ℂ, aeval z f = 0 → z ≠ (Λ : ℂ) → ‖z‖ < 1) :
    IsPisot Λ ∧ ∃ i0 : ℕ, f = X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ) := by
  obtain ⟨h1, h2, h3⟩ :=
    pisot_of_recurrence hf hg hdvd (by linarith : Λ ≠ 0) hroot hsimple hsmall
  exact ⟨⟨h1, hΛ, h2⟩, h3⟩

end GelfondSarnak.Morphic
