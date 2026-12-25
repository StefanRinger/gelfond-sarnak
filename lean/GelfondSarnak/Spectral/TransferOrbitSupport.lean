import GelfondSarnak.Spectral.FourierPolynomialSupport
import GelfondSarnak.Spectral.InverseFrequencyBounds

/-!
# One original Fourier space for the entire transfer orbit

The actual one-step coefficient formula is iterated. Every nonzero
coefficient lies in the original inverse-frequency cloud, whose common
finite bound has already been proved from summable inverse power norms.
The original continuous transfer orbit is consequently represented in
one finite character family at every level.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

private theorem sum_Icc_one_succ {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 (n + 1), f j) =
      f 1 + ∑ j ∈ Finset.Icc 1 n, f (j + 1) := by
  classical
  have hset : Finset.Icc 1 (n + 1) =
      insert 1 ((Finset.Icc 1 n).image (fun j => j + 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hj
      by_cases h : j = 1
      · exact Or.inl h
      · exact Or.inr ⟨j - 1, by omega, by omega⟩
    · rintro (rfl | ⟨i, hi, rfl⟩) <;> omega
  rw [hset, Finset.sum_insert]
  · congr 1
    exact Finset.sum_image (fun i _ j _ h => by omega)
  · simp only [Finset.mem_image, Finset.mem_Icc]
    rintro ⟨j, hj, he⟩
    omega

private theorem realFrequency_add {d : ℕ} (v a : Fin d → ℤ) :
    realFrequency (v + a) = realFrequency v + realFrequency a := by
  ext i
  simp [realFrequency]

/-- Paper: e:scalar. Every original starting frequency belongs to
the full inverse-frequency cloud at level zero. -/
theorem inverseFrequencyCloud_initial {d : ℕ}
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (S₀ S : Finset (Fin d → ℤ)) (k : Fin d → ℤ) (hk : k ∈ S₀) :
    k ∈ inverseFrequencyCloud L S₀ S := by
  refine ⟨0, k, hk, (fun _ => 0), ?_, ?_⟩
  · intro j hj
    have hh := Finset.mem_Icc.mp hj
    omega
  · simp

/-- Paper: e:scalar. The full original inverse-frequency cloud is
closed under the actual one-step matrix frequency relation. The inverse
operator relation is stated on the original real frequency rows. -/
theorem inverseFrequencyCloud_step {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ)
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hInv : ∀ k, L (realFrequency (integerFrequencyPullback M k)) = realFrequency k)
    (S₀ S : Finset (Fin d → ℤ)) (k v a : Fin d → ℤ)
    (hv : v ∈ inverseFrequencyCloud L S₀ S) (ha : a ∈ S)
    (hk : integerFrequencyPullback M k = v + a) :
    k ∈ inverseFrequencyCloud L S₀ S := by
  classical
  obtain ⟨n, k₀, hk₀, q, hq, hv⟩ := hv
  let q' : ℕ → Fin d → ℤ := fun j => if j = 1 then a else q (j - 1)
  refine ⟨n + 1, k₀, hk₀, q', ?_, ?_⟩
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    by_cases h : j = 1
    · simpa [q', h] using ha
    · have hmem : j - 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (by omega)
      simpa [q', h] using hq (j - 1) hmem
  · have hsum :
        (∑ j ∈ Finset.Icc 1 (n + 1), (L ^ j) (realFrequency (q' j))) =
          L (realFrequency a) + L (∑ j ∈ Finset.Icc 1 n,
            (L ^ j) (realFrequency (q j))) := by
      rw [sum_Icc_one_succ]
      have hfirst : (L ^ 1) (realFrequency (q' 1)) = L (realFrequency a) := by
        simp [q']
      rw [hfirst, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hne : j + 1 ≠ 1 := by omega
      simp only [q', if_neg hne, Nat.add_sub_cancel, pow_succ',
        ContinuousLinearMap.mul_apply]
    have he : realFrequency k = L (realFrequency v) + L (realFrequency a) := by
      rw [← hInv k, hk, realFrequency_add, map_add]
    rw [he, hv, map_add, hsum, pow_succ', ContinuousLinearMap.mul_apply]
    abel

/-- Paper: e:scalar. Every nonzero coefficient of every actual
normalized polynomial-transfer iterate lies in the single original
inverse-frequency cloud. The recurrence is derived from the constructed
operator and not supplied as an assumption. -/
theorem polynomialMatrixTransfer_orbit_frequency {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hInv : ∀ k, L (realFrequency (integerFrequencyPullback M k)) = realFrequency k)
    (growth : ℝ) (Q h₀ : C((Fin d → FrequencyCircle), ℂ))
    (S₀ S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hQ : Q = ∑ a ∈ S, c a • torusPhase a)
    (hstart : ∀ k, torusFourierCoeff h₀ k ≠ 0 → k ∈ S₀)
    (n : ℕ) (k : Fin d → ℤ)
    (hk : torusFourierCoeff
      ((polynomialMatrixTransfer M hdet growth Q :
        C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n] h₀) k ≠ 0) :
    k ∈ inverseFrequencyCloud L S₀ S := by
  induction n generalizing k with
  | zero => exact inverseFrequencyCloud_initial L S₀ S k (hstart k hk)
  | succ n ih =>
      rw [Function.iterate_succ_apply'] at hk
      obtain ⟨a, ha, v, hv, hkv⟩ := polynomialMatrixTransfer_frequency_step
        M hdet growth Q _ S c hQ k hk
      exact inverseFrequencyCloud_step M L hInv S₀ S k v a (ih v hv) ha hkv

/-- Paper: e:scalar. Summable inverse power norms give one finite
character family containing the entire actual continuous polynomial
transfer orbit. Each iterate equals its original finite Fourier
expansion in that common family, at every point. -/
theorem polynomialMatrixTransfer_common_finite_support {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hInv : ∀ k, L (realFrequency (integerFrequencyPullback M k)) = realFrequency k)
    (hSum : Summable (fun n : ℕ => ‖L ^ n‖))
    (growth : ℝ) (Q h₀ : C((Fin d → FrequencyCircle), ℂ))
    (S₀ S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hQ : Q = ∑ a ∈ S, c a • torusPhase a)
    (hstart : ∀ k, torusFourierCoeff h₀ k ≠ 0 → k ∈ S₀) :
    ∃ Γ : Finset (Fin d → ℤ), ∀ n : ℕ,
      (polynomialMatrixTransfer M hdet growth Q :
        C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n] h₀ =
        ∑ k ∈ Γ, torusFourierCoeff
          ((polynomialMatrixTransfer M hdet growth Q :
            C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n] h₀) k •
              torusPhase k := by
  classical
  obtain ⟨Γ, hΓ⟩ := exists_finite_inverse_frequency_support L hSum S₀ S
  refine ⟨Γ, ?_⟩
  intro n
  let f : C((Fin d → FrequencyCircle), ℂ) :=
    (polynomialMatrixTransfer M hdet growth Q :
      C((Fin d → FrequencyCircle), ℂ) → C((Fin d → FrequencyCircle), ℂ))^[n] h₀
  have hsub : Function.support (torusFourierCoeff f) ⊆ (Γ : Set (Fin d → ℤ)) := by
    intro k hk
    exact hΓ k (polynomialMatrixTransfer_orbit_frequency M hdet L hInv growth Q h₀
      S₀ S c hQ hstart n k hk)
  have hfinite : (Function.support (torusFourierCoeff f)).Finite := Γ.finite_toSet.subset hsub
  change f = _
  rw [finite_torusFourier_expansion f hfinite]
  apply Finset.sum_subset
  · intro k hk
    exact hsub (hfinite.mem_toFinset.mp hk)
  · intro k _ hk
    have hz : torusFourierCoeff f k = 0 := by
      by_contra hn
      exact hk (hfinite.mem_toFinset.mpr hn)
    rw [hz]
    exact zero_smul ℂ (torusPhase k)

end GelfondSarnak.Spectral
