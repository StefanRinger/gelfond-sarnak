import GelfondSarnak.Morphic.IncidenceRecurrence
import GelfondSarnak.Morphic.EigenRecurrence

/-!
# `d:rational-primes` from the positive comparison

Paper, Appendix E, Lemma `d:tile-centres`/`d:rational-primes`, second sentence: "For each
ergodic invariant probability on `X`, only finitely many primes divide the orders of its
root-of-unity eigenvalues." Proof in the paper: immediate for periodic measures; otherwise
two occurrences of the same active letter in `σ^k(j)` and `d:positive-eq` give a constant
`c > 0` such that every window reappears at distance `d_m = V L_m` with probability at least
`c` for large `m`; then `ξ^{d_m} → 1`, and the Cayley–Hamilton recurrence bounds the primes.

The combinatorial input (`d:positive-eq` at the two copies) is `RecurrentCopies`; the
periodic case uses the periodicity clause of `BoundedComponents`. Everything else is proved
here and in `EigenRecurrence.lean`, `IncidenceRecurrence.lean`.
-/

set_option autoImplicit false

open MeasureTheory Filter

namespace GelfondSarnak.Morphic

noncomputable section

/-- Statement, proved (`recurrentCopies_of` in `CopyCount.lean`, from `TileFrequencies`).
Paper: d:positive-eq (Proposition d:tile-frequencies, inequality
`∫ F dν ≥ ℓ_a Λ^{-m} S(F, U_m(a))`) applied in the proof of d:rational-primes to two
occurrences of the same active letter in `σ^k(j)`, `j` active, on the one-sided decorated
system: for an ergodic probability with mass on a growing letter there are a nonzero vector
`V` of letter counts (the letters from the first start to the second) and `c > 0` such that,
for every window length `k`, the window `[0,k)` reappears at distance `d_m = V L_m` with
probability at least `c` for all large `m`. -/
def RecurrentCopies : Prop :=
  ∀ D : MorphicPresentation, D.Decorated →
  ∀ (μ : Measure D.OrbitClosure) [IsProbabilityMeasure μ], Ergodic D.orbitShift μ →
    (∃ a, D.Growing a ∧ 0 < D.letterMass μ a) →
    ∃ (V : D.Letter → ℕ) (c : ℝ), V ≠ 0 ∧ 0 < c ∧
      ∀ k : ℕ, ∀ᶠ m in atTop, c ≤ μ.real (D.copyEvent k (D.copyDistance V m))

/-- Paper: d:rational-primes (second sentence of Lemma "Interior occurrences and rational
primes"), on the one-sided decorated system. Proves `RationalPrimesDecorated` from the
periodicity clause of `BoundedComponents` and from `RecurrentCopies`. -/
theorem rationalPrimesDecorated_of (hB : BoundedComponents) (hR : RecurrentCopies) :
    RationalPrimesDecorated := by
  intro D hD μ _ herg
  by_cases h0 : ∀ a, D.Growing a → D.letterMass μ a = 0
  · -- periodic orbit measures
    obtain ⟨S, -, hS⟩ := hB D hD
    obtain ⟨-, p, hp, hper⟩ := hS μ inferInstance herg h0
    refine ⟨p.primeFactors, fun f ζ hf hζ heig hne p' hp' hdvd => ?_⟩
    have h1 := iterate_eigen_ae herg.toMeasurePreserving heig p
    have hζp : ζ ^ p = 1 := by
      by_contra hne1
      apply hne
      filter_upwards [h1, hper] with x hx hxp
      rw [hxp] at hx
      have : (ζ ^ p - 1) * f x = 0 := by rw [sub_mul, one_mul, ← hx, sub_self]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne1)
    exact Nat.mem_primeFactors.mpr ⟨hp', hdvd.trans (orderOf_dvd_of_pow_eq_one hζp), by omega⟩
  · push Not at h0
    obtain ⟨g, hg, hμg⟩ := h0
    obtain ⟨V, c, hV, hc, hcop⟩ := hR D hD μ herg ⟨g, hg, pos_iff_ne_zero.mpr hμg⟩
    obtain ⟨K, hK, hKdvd⟩ := D.exists_copyDistance_prime_bound hD.1 hV
    refine ⟨K.primeFactors, fun f ζ hf hζ heig hne p hp hdvd => ?_⟩
    have hev := D.eventually_pow_eq_one_of_copies μ herg hf hζ heig hne (D.copyDistance V) hc hcop
    obtain ⟨m0, hm0⟩ := eventually_atTop.mp hev
    have hpK : p ∣ K :=
      hKdvd p hp ⟨m0, fun m hm => hdvd.trans (orderOf_dvd_of_pow_eq_one (hm0 m hm))⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, hpK, hK⟩

end

end GelfondSarnak.Morphic
