import GelfondSarnak.Spectral.PolynomialProductSupport

/-!
# Original coefficients of word-prefix polynomials

The recursive word definition gives coefficients zero or one on the
full letter torus. A joint induction proves nonnegative bounded original
frequencies, which excludes a collision between the empty prefix and a
shifted nonempty prefix. Thus differences of two original word-prefix
polynomials have coefficient modulus at most one.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- Paper: eq:main-binary-determinant. The original prefix polynomial of one
word and one letter as a continuous function on the full letter torus. -/
def originalWordFourier {d : ℕ} (w : List (Fin d)) (j : Fin d) :
    C((Fin d → FrequencyCircle), ℂ) :=
  ⟨fun z => wordFourier (fun i => fourier 1 (z i)) w j,
    continuous_wordFourier _ (fun i => (fourier 1).continuous.comp (continuous_apply i)) w j⟩

/-- Paper: eq:main-binary-determinant. Original Haar coefficients commute with
addition of the actual continuous prefix functions. -/
theorem torusFourierCoeff_add {d : ℕ}
    (f g : C((Fin d → FrequencyCircle), ℂ)) (k : Fin d → ℤ) :
    torusFourierCoeff (f + g) k = torusFourierCoeff f k + torusFourierCoeff g k := by
  unfold torusFourierCoeff
  simp only [ContinuousMap.add_apply, mul_add]
  apply integral_add
  · exact ((continuous_star.comp (torusPhase k).continuous).mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((continuous_star.comp (torusPhase k).continuous).mul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Paper: eq:main-binary-determinant. Original Haar coefficients commute with
subtraction of the actual continuous prefix functions. -/
theorem torusFourierCoeff_sub {d : ℕ}
    (f g : C((Fin d → FrequencyCircle), ℂ)) (k : Fin d → ℤ) :
    torusFourierCoeff (f - g) k = torusFourierCoeff f k - torusFourierCoeff g k := by
  unfold torusFourierCoeff
  simp only [ContinuousMap.sub_apply, mul_sub]
  apply integral_sub
  · exact ((continuous_star.comp (torusPhase k).continuous).mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((continuous_star.comp (torusPhase k).continuous).mul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem torusPhase_single {d : ℕ} (a : Fin d) (z : Fin d → FrequencyCircle) :
    torusPhase (Pi.single a (1 : ℤ)) z = fourier 1 (z a) := by
  classical
  change (∏ i : Fin d, fourier ((Pi.single a (1 : ℤ) : Fin d → ℤ) i) (z i)) = _
  rw [Finset.prod_eq_single a]
  · simp
  · intro i _ hia
    simp [Pi.single_apply, Ne.symm hia, fourier_zero]
  · simp

private theorem originalWordFourier_cons {d : ℕ}
    (a : Fin d) (w : List (Fin d)) (j : Fin d) :
    originalWordFourier (a :: w) j =
      (if a = j then (1 : ℂ) else 0) • torusPhase 0 +
        torusPhase (Pi.single a (1 : ℤ)) * originalWordFourier w j := by
  ext z
  change (if a = j then (1 : ℂ) else 0) +
      fourier 1 (z a) * wordFourier (fun i => fourier 1 (z i)) w j = _
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.mul_apply, torusPhase_single, smul_eq_mul]
  have hz : torusPhase (0 : Fin d → ℤ) z = 1 := by simp [torusPhase, fourier_zero]
  rw [hz, mul_one]
  rfl

/-- Paper: eq:main-binary-determinant. Each original prefix coefficient is zero
or one. A nonzero original frequency has every coordinate between zero
and the original word length; the joint claim excludes prefix collisions. -/
theorem originalWordFourier_coefficient_and_bounds {d : ℕ}
    (w : List (Fin d)) (j : Fin d) (k : Fin d → ℤ) :
    (torusFourierCoeff (originalWordFourier w j) k = 0 ∨
      torusFourierCoeff (originalWordFourier w j) k = 1) ∧
    (torusFourierCoeff (originalWordFourier w j) k ≠ 0 →
      ∀ i, 0 ≤ k i ∧ k i ≤ (w.length : ℤ)) := by
  classical
  induction w generalizing k with
  | nil =>
      have hz : torusFourierCoeff (originalWordFourier [] j) k = 0 := by
        simp [torusFourierCoeff, originalWordFourier, wordFourier]
      exact ⟨Or.inl hz, fun h => (h hz).elim⟩
  | cons a w ih =>
      have hcoeff : torusFourierCoeff (originalWordFourier (a :: w) j) k =
          (if a = j then (1 : ℂ) else 0) * (if k = 0 then 1 else 0) +
            torusFourierCoeff (originalWordFourier w j) (k - Pi.single a (1 : ℤ)) := by
        rw [originalWordFourier_cons, torusFourierCoeff_add,
          torusFourierCoeff_smul, torusFourierCoeff_phase, torusFourierCoeff_phase_mul]
      by_cases hk : k = 0
      · subst k
        have htail : torusFourierCoeff (originalWordFourier w j)
            (0 - Pi.single a (1 : ℤ)) = 0 := by
          by_contra hn
          have hh := (ih (0 - (Pi.single a (1 : ℤ) : Fin d → ℤ))).2 hn a
          have hh' : (0 : ℤ) ≤ -1 := by simpa only [Pi.sub_apply, Pi.zero_apply, Pi.single_eq_same, zero_sub] using hh.1
          omega
        rw [htail] at hcoeff
        simp only [if_pos rfl, mul_one, add_zero] at hcoeff
        refine ⟨?_, fun _ i => ⟨le_rfl, Int.natCast_nonneg _⟩⟩
        by_cases haj : a = j
        · exact Or.inr (by simpa [haj] using hcoeff)
        · exact Or.inl (by simpa [haj] using hcoeff)
      · simp only [if_neg hk, mul_zero, zero_add] at hcoeff
        rw [hcoeff]
        refine ⟨(ih _).1, ?_⟩
        intro hn i
        have ht := (ih (k - (Pi.single a (1 : ℤ) : Fin d → ℤ))).2 hn i
        have hsingle : 0 ≤ (Pi.single a (1 : ℤ) : Fin d → ℤ) i ∧
            (Pi.single a (1 : ℤ) : Fin d → ℤ) i ≤ 1 := by
          by_cases hai : a = i
          · simp [hai]
          · simp [Pi.single_apply, hai]
        change 0 ≤ k i - (Pi.single a (1 : ℤ) : Fin d → ℤ) i ∧
          k i - (Pi.single a (1 : ℤ) : Fin d → ℤ) i ≤ (w.length : ℤ) at ht
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        constructor <;> omega

/-- Paper: eq:main-binary-determinant. The actual difference of any two word
prefix polynomials has original coefficient modulus at most one. -/
theorem originalWordFourier_sub_coefficient_norm_le_one {d : ℕ}
    (u w : List (Fin d)) (j : Fin d) (k : Fin d → ℤ) :
    ‖torusFourierCoeff (originalWordFourier u j - originalWordFourier w j) k‖ ≤ 1 := by
  rw [torusFourierCoeff_sub]
  rcases (originalWordFourier_coefficient_and_bounds u j k).1 with hu | hu <;>
    rcases (originalWordFourier_coefficient_and_bounds w j k).1 with hw | hw <;>
      rw [hu, hw] <;> norm_num

/-- Paper: eq:main-binary-determinant. The original word-prefix function has
actual finite Haar Fourier support, proved from its integral frequency box. -/
theorem finite_fourier_support_originalWordFourier {d : ℕ}
    (w : List (Fin d)) (j : Fin d) :
    (Function.support (torusFourierCoeff (originalWordFourier w j))).Finite := by
  apply (Set.Finite.pi' (fun _ : Fin d => Set.finite_Icc (0 : ℤ) (w.length : ℤ))).subset
  intro k hk
  exact (originalWordFourier_coefficient_and_bounds w j k).2 hk

/-- Paper: eq:main-binary-determinant. Original finite Haar Fourier support is
preserved by subtraction of two actual continuous functions. -/
theorem finite_fourier_support_sub {d : ℕ}
    (f g : C((Fin d → FrequencyCircle), ℂ))
    (hf : (Function.support (torusFourierCoeff f)).Finite)
    (hg : (Function.support (torusFourierCoeff g)).Finite) :
    (Function.support (torusFourierCoeff (f - g))).Finite := by
  apply (hf.union hg).subset
  intro k hk
  by_contra hn
  have hh : torusFourierCoeff f k = 0 ∧ torusFourierCoeff g k = 0 := by
    simpa only [Set.mem_union, Function.mem_support, not_or, not_not] using hn
  apply hk
  rw [torusFourierCoeff_sub, hh.1, hh.2, sub_self]

/-- Paper: eq:main-binary-determinant. Products of original finite Fourier
polynomials have actual finite Haar Fourier support. -/
theorem finite_fourier_support_mul {d : ℕ}
    (f g : C((Fin d → FrequencyCircle), ℂ))
    (hf : (Function.support (torusFourierCoeff f)).Finite)
    (hg : (Function.support (torusFourierCoeff g)).Finite) :
    (Function.support (torusFourierCoeff (f * g))).Finite := by
  rw [finite_torusFourier_expansion f hf]
  exact finite_fourier_support_torusPolynomial_mul hf.toFinset (torusFourierCoeff f) g hg

end GelfondSarnak.Spectral
