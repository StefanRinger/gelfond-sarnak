import GelfondSarnak.Morphic.ReturnSpace
import GelfondSarnak.Morphic.ReturnTrace

/-!
# The case `ρ < 1`: the return-length recurrence is `X^{i₀} f_Λ`

Paper, subsection d:returns, "The residual Pisot case and return-word recoding": "Suppose all
non-Perron roots of the return-length recurrence have modulus less than one. Its rational monic
polynomial divides an integral monic characteristic polynomial … Hence for some `i₀`,
(d:return-trace) `VL_m = Tr_{ℚ(Λ)/ℚ}(Λ^m Vr)` (`m ≥ i₀`, `V ∈ 𝓡 ∩ ℚ^{|𝒜|}`)." Earlier: "Its
minimal polynomial, the return-length recurrence, is rational and divides `det(XI − M)`. It
contains the simple Perron root `Λ`, since some return has `Vr > 0`."

* `returnIdeal`: the annihilating polynomials form an ideal of `ℚ[X]`; it contains the
  characteristic polynomial (Cayley–Hamilton); `returnRec` is its monic generator, the
  return-length recurrence, and `returnRoots` are exactly its roots;
* `ReturnPerronSimple` (proved in `ReturnPerron.lean`): the Perron value is a root of the
  recurrence, simple in some annihilating polynomial;
* `ReturnRecoding` (proved in `ActiveGaps.lean`): d:active-gaps and d:return-recoding from
  the trace relation `𝓡 M^{i₀} f_Λ(M) u = 0`;
* `returnRecodingCase_of`: the case `ρ < 1` from these two, with the algebra of (d:return-trace)
  (`isPisot_of_returnRecurrence`) and the split into the integral and the nonintegral Pisot case.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Polynomial

namespace MorphicPresentation

variable (D : MorphicPresentation)

theorem returnAnnihilates_add {a₀ : D.Letter} {f g : ℚ[X]} (hf : D.ReturnAnnihilates a₀ f)
    (hg : D.ReturnAnnihilates a₀ g) : D.ReturnAnnihilates a₀ (f + g) := by
  intro V hV j
  rw [map_add, Matrix.mul_add, Matrix.add_mulVec, dotProduct_add, hf V hV j, hg V hV j, add_zero]

theorem returnAnnihilates_monomial_mul {a₀ : D.Letter} {f : ℚ[X]} (hf : D.ReturnAnnihilates a₀ f)
    (n : ℕ) (a : ℚ) : D.ReturnAnnihilates a₀ (monomial n a * f) := by
  intro V hV j
  have e : D.incidenceQ ^ j * aeval D.incidenceQ (monomial n a * f) =
      a • (D.incidenceQ ^ (j + n) * aeval D.incidenceQ f) := by
    rw [map_mul, aeval_monomial, pow_add, Algebra.algebraMap_eq_smul_one]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc]
  rw [e, Matrix.smul_mulVec, dotProduct_smul, hf V hV (j + n), smul_zero]

/-- The ideal of annihilating polynomials of the return-length sequences. -/
def returnIdeal (a₀ : D.Letter) : Ideal ℚ[X] where
  carrier := {f | D.ReturnAnnihilates a₀ f}
  add_mem' := fun hf hg => D.returnAnnihilates_add hf hg
  zero_mem' := by
    intro V _ j
    simp
  smul_mem' := by
    intro c f hf
    show D.ReturnAnnihilates a₀ (c * f)
    induction c using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul]; exact D.returnAnnihilates_add hp hq
    | monomial n a => exact D.returnAnnihilates_monomial_mul hf n a

theorem mem_returnIdeal {a₀ : D.Letter} {f : ℚ[X]} :
    f ∈ D.returnIdeal a₀ ↔ D.ReturnAnnihilates a₀ f := Iff.rfl

/-- Cayley–Hamilton: the characteristic polynomial annihilates. -/
theorem charpoly_mem_returnIdeal (a₀ : D.Letter) : D.incidenceQ.charpoly ∈ D.returnIdeal a₀ := by
  intro V _ j
  rw [Matrix.aeval_self_charpoly, Matrix.mul_zero, Matrix.zero_mulVec, dotProduct_zero]

theorem incidenceQ_charpoly : D.incidenceQ.charpoly = D.incidence.charpoly.map (algebraMap ℤ ℚ) := by
  have h : D.incidenceQ = D.incidence.map (algebraMap ℤ ℚ) := by
    ext b c
    simp [incidenceQ]
  rw [h, Matrix.charpoly_map]

/-- The return-length recurrence: the monic generator of `returnIdeal`. -/
def returnRec (a₀ : D.Letter) : ℚ[X] :=
  Submodule.IsPrincipal.generator (D.returnIdeal a₀) *
    C (leadingCoeff (Submodule.IsPrincipal.generator (D.returnIdeal a₀)))⁻¹

theorem generator_returnIdeal_ne_zero (a₀ : D.Letter) :
    Submodule.IsPrincipal.generator (D.returnIdeal a₀) ≠ 0 := by
  intro h
  have hbot := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero (D.returnIdeal a₀)).mpr h
  have hmem := D.charpoly_mem_returnIdeal a₀
  rw [hbot, Submodule.mem_bot] at hmem
  exact (Matrix.charpoly_monic D.incidenceQ).ne_zero hmem

theorem returnRec_monic (a₀ : D.Letter) : (D.returnRec a₀).Monic :=
  monic_mul_leadingCoeff_inv (D.generator_returnIdeal_ne_zero a₀)

theorem returnRec_dvd_iff (a₀ : D.Letter) (g : ℚ[X]) :
    g ∈ D.returnIdeal a₀ ↔ D.returnRec a₀ ∣ g := by
  rw [Submodule.IsPrincipal.mem_iff_generator_dvd, returnRec]
  have hu : IsUnit (C (leadingCoeff (Submodule.IsPrincipal.generator (D.returnIdeal a₀)))⁻¹) :=
    isUnit_C.mpr (IsUnit.inv (isUnit_iff_ne_zero.mpr
      (leadingCoeff_ne_zero.mpr (D.generator_returnIdeal_ne_zero a₀))))
  exact hu.mul_right_dvd.symm

theorem returnRec_mem (a₀ : D.Letter) : D.returnRec a₀ ∈ D.returnIdeal a₀ :=
  (D.returnRec_dvd_iff a₀ _).mpr dvd_rfl

theorem mem_returnRoots_iff (a₀ : D.Letter) (z : ℂ) :
    z ∈ D.returnRoots a₀ ↔ aeval z (D.returnRec a₀) = 0 := by
  constructor
  · intro hz
    exact hz _ (D.returnRec_mem a₀)
  · intro hz g hg
    obtain ⟨h, rfl⟩ := (D.returnRec_dvd_iff a₀ g).mp hg
    rw [map_mul, hz, zero_mul]

/-- The recurrence divides the (integral, monic) characteristic polynomial. -/
theorem returnRec_dvd_charpoly (a₀ : D.Letter) :
    D.returnRec a₀ ∣ D.incidence.charpoly.map (algebraMap ℤ ℚ) := by
  rw [← D.incidenceQ_charpoly]
  exact (D.returnRec_dvd_iff a₀ _).mp (D.charpoly_mem_returnIdeal a₀)

end MorphicPresentation

/-- Statement, proved (`returnPerronSimple_of` in `ReturnPerron.lean`, from Perron's theorem
`MorphicInputs.PerronPositive` and d:dominant-component in growth form,
`dominantDescendantGrowth_of`). Paper,
subsection d:returns: "It
contains the simple Perron root `Λ`, since some return has `Vr > 0`", with d:dominant-component
("Its Perron value `Λ` is strictly larger than the Perron values of all recurrent strict
descendants"): for a dominant growing letter `a₀` of an ergodic probability on the decorated
system, the active component has a Perron value `Λ > 1`, `Λ` is a root of the return-length
recurrence, and it is a simple root of some annihilating polynomial (the characteristic polynomial
of the block of `a₀` and its descendants). -/
def ReturnPerronSimple : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ ν : Measure D.OrbitClosure, IsProbabilityMeasure ν → Ergodic D.orbitShift ν →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∃ Λ : ℝ, D.ComponentPerron a₀ Λ ∧ (Λ : ℂ) ∈ D.returnRoots a₀ ∧
      ∃ g : ℚ[X], D.ReturnAnnihilates a₀ g ∧ ¬ (minpoly ℚ Λ) ^ 2 ∣ g

/-- Statement, proved by `returnRecoding_of` (`ActiveGaps.lean`) from Lemma d:active-gaps
(`activeGaps_of`) and the recoding proper (`ReturnRecodingGaps`, proved in `RecodingMeasure.lean`).
Paper, d:active-gaps, Proposition d:return-recoding and the closing paragraph of subsection
d:returns: with the standing data of the case `ρ < 1`, if the Perron value `Λ` is Pisot
(integers included) and the trace relation `V M^{i₀} f_Λ(M) u = 0` holds on `𝓡` (the polynomial
form of (d:return-trace)), then `μ` is the image of an invariant probability of a primitive
nonerasing output system (the return-word recoding `τ₀`, `π' = πι`), embedded in `X_w`, whose
Perron root is a power `Λ^k` (the recoding uses an active letter with `χ(a) = a`, "possible by
idempotence", that is after passing to a power of `σ`; "A power to obtain a prolongable letter
preserves (d:recoded-length)"), `Λ^k` is Pisot and `(M')^{i₀'} f_{Λ^k}(M') u' = 0`. The factor
map `π` is letterwise, `(π x)(n) = φ(x(n))` (the paper's `π' = πι`). -/
def ReturnRecoding : Prop :=
  ∀ (P : MorphicPresentation) (μ : Measure P.OrbitClosure) [IsProbabilityMeasure μ]
    (_hμ : Ergodic P.orbitShift μ) (D : MorphicPresentation) (π : D.OrbitClosure → P.OrbitClosure),
    D.Decorated → Continuous π → Function.Surjective π →
    (∀ x, π (D.orbitShift x) = P.orbitShift (π x)) →
    ∀ φ : ℂ → ℂ, (∀ (x : D.OrbitClosure) (n : ℕ), (π x).1 n = φ (x.1 n)) →
    ∀ ν : Measure D.OrbitClosure, IsProbabilityMeasure ν → Ergodic D.orbitShift ν →
    ν.map π = μ →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ → IsPisot Λ → ∀ i0 : ℕ,
    D.ReturnAnnihilates a₀ (X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ)) →
    ∃ (P' : MorphicPresentation) (e : P'.OrbitClosure → P.OrbitClosure)
      (ν' : Measure P'.OrbitClosure),
      P'.Nonerasing ∧ P'.Primitive ∧ Continuous e ∧ Function.Injective e ∧
      (∀ x, e (P'.orbitShift x) = P.orbitShift (e x)) ∧ IsProbabilityMeasure ν' ∧
      MeasurePreserving P'.orbitShift ν' ν' ∧ ν'.map e = μ ∧
      ∃ k : ℕ, 1 ≤ k ∧ IsPisot (Λ ^ k) ∧ P'.PerronRoot (Λ ^ k) ∧
        ∃ i0' : ℕ, P'.LengthRelation (minpoly ℤ (Λ ^ k)) i0'

/-- Statement, proved: the case `ρ < 1` of the return-length alternative. The recurrence is the
monic generator of the annihilating ideal, divides the integral characteristic polynomial, has
the simple root `Λ` and all other roots in the open unit disk, so it equals `X^{i₀} f_Λ` and `Λ`
is Pisot (`isPisot_of_returnRecurrence`); then `ReturnRecoding` (for a power `Λ^k`), split into the
integral case `f_{Λ^k} = X − n` and the nonintegral Pisot case. -/
theorem returnRecodingCase_of (hPS : ReturnPerronSimple) (hRec : ReturnRecoding) :
    ReturnRecodingCase := by
  intro P μ _ hμ D π hDec hπc hπs hπT φ hπφ ν hν hνerg hνμ a₀ ha₀g ha₀m ha₀min hsmall
  obtain ⟨Λ, hΛP, hΛroot, g, hg, hgs⟩ := hPS D hDec ν hν hνerg a₀ ha₀g ha₀m ha₀min
  set f := D.returnRec a₀ with hfdef
  have hfm : f.Monic := D.returnRec_monic a₀
  have hfg : f ∣ g := (D.returnRec_dvd_iff a₀ g).mp hg
  have hsimple : ¬ (minpoly ℚ Λ) ^ 2 ∣ f := fun h => hgs (h.trans hfg)
  have hrootC : aeval (Λ : ℂ) f = 0 := (D.mem_returnRoots_iff a₀ _).mp hΛroot
  have hroot : aeval Λ f = 0 := by
    have e := aeval_algebraMap_apply ℂ Λ f
    rw [Complex.coe_algebraMap] at e
    rw [e] at hrootC
    exact_mod_cast hrootC
  have hsm : ∀ z : ℂ, aeval z f = 0 → z ≠ (Λ : ℂ) → ‖z‖ < 1 := fun z hz hzΛ =>
    hsmall Λ hΛP z ((D.mem_returnRoots_iff a₀ z).mpr hz) hzΛ
  obtain ⟨hPis, i0, hfi0⟩ := isPisot_of_returnRecurrence hfm
    (Matrix.charpoly_monic D.incidence) (D.returnRec_dvd_charpoly a₀) hΛP.1 hroot hsimple hsm
  have hann : D.ReturnAnnihilates a₀ (X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ)) := by
    rw [← hfi0]
    exact D.returnRec_mem a₀
  obtain ⟨P', e, ν', hne, hprim, hec, hei, heT, hν', hν'T, hν'μ, k, hk, hPisk, hPer, i0', hLen⟩ :=
    hRec P μ hμ D π hDec hπc hπs hπT φ hπφ ν hν hνerg hνμ a₀ ha₀g ha₀m ha₀min Λ hΛP hPis i0 hann
  refine ⟨P', e, ν', hne, hprim, hec, hei, heT, hν', hν'T, hν'μ, ?_⟩
  by_cases hint : ∃ n : ℤ, (n : ℝ) = Λ ^ k
  · obtain ⟨n, hn⟩ := hint
    have hn2 : 2 ≤ n := by
      have h1 : (1 : ℝ) < n := hn ▸ hPisk.2.1
      have : (1 : ℤ) < n := by exact_mod_cast h1
      omega
    refine Or.inl ⟨n.toNat, by omega, i0', ?_⟩
    have hmin : minpoly ℤ (Λ ^ k) = X - C n := by
      rw [← hn]
      have := minpoly.eq_X_sub_C_of_algebraMap_inj (B := ℝ) n
        (algebraMap ℤ ℝ).injective_int
      simpa using this
    have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [hcast, ← hmin]
    exact hLen
  · push Not at hint
    exact Or.inr ⟨Λ ^ k, hPisk, hint, hPer, i0', hLen⟩

end

end GelfondSarnak.Morphic
