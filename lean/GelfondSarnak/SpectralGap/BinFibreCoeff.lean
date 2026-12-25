import GelfondSarnak.Spectral.BinaryDeterminantInput
import GelfondSarnak.Spectral.FiniteFourierScalarObstruction
import GelfondSarnak.Spectral.AffineTorusPolynomials

/-!
# The binary determinant on one integral circle: coefficients

Paper: e:binary-proof. On a circle in a positive integral direction the prefix frequencies
strictly increase, hence every coefficient of a word prefix sum has modulus at most one, and the
two extreme coefficients of the restricted determinant have modulus at most two.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- A one-dimensional frequency. -/
def binFreq (n : ℤ) : Fin 1 → ℤ := fun _ => n

theorem torusPhase_binFreq (n : ℤ) (x : Fin 1 → FrequencyCircle) :
    torusPhase (binFreq n) x = fourier n (x 0) := by
  change ∏ i : Fin 1, fourier (binFreq n i) (x i) = _
  simp [binFreq]

/-- The prefix polynomial of a word on a frozen circle. -/
def binLineWord (v : Fin 2 → ℕ) (c : Fin 2 → ℂ) (w : List (Fin 2)) (j : Fin 2) :
    C((Fin 1 → FrequencyCircle), ℂ) :=
  ⟨fun x => wordFourier (fun a => c a * fourier (v a : ℤ) (x 0)) w j,
    continuous_wordFourier
      (fun (x : Fin 1 → FrequencyCircle) a => c a * fourier (v a : ℤ) (x 0))
      (fun a => continuous_const.mul
      ((fourier (v a : ℤ)).continuous.comp (continuous_apply 0))) w j⟩

theorem binLineWord_cons (v : Fin 2 → ℕ) (c : Fin 2 → ℂ) (a : Fin 2) (w : List (Fin 2))
    (j : Fin 2) :
    binLineWord v c (a :: w) j = (if a = j then (1 : ℂ) else 0) • torusPhase (binFreq 0) +
      c a • (torusPhase (binFreq (v a)) * binLineWord v c w j) := by
  ext x
  change (if a = j then (1 : ℂ) else 0) + c a * fourier (v a : ℤ) (x 0) *
    wordFourier (fun a => c a * fourier (v a : ℤ) (x 0)) w j = _
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
    torusPhase_binFreq, smul_eq_mul, fourier_zero, mul_one, mul_assoc]
  rfl

/-- Paper: e:binary-proof. Strictly increasing prefix frequencies. -/
theorem binLineWord_coeff (v : Fin 2 → ℕ) (hv : ∀ a, 0 < v a) (c : Fin 2 → ℂ)
    (hc : ∀ a, ‖c a‖ = 1) (w : List (Fin 2)) (j : Fin 2) :
    ∀ k : Fin 1 → ℤ, ‖torusFourierCoeff (binLineWord v c w j) k‖ ≤ 1 ∧
      (torusFourierCoeff (binLineWord v c w j) k ≠ 0 → 0 ≤ k 0) := by
  induction w with
  | nil =>
      intro k
      have hz : torusFourierCoeff (binLineWord v c [] j) k = 0 := by
        simp [torusFourierCoeff, binLineWord, wordFourier]
      rw [hz]; simp
  | cons a w ih =>
      intro k
      have hcoeff : torusFourierCoeff (binLineWord v c (a :: w) j) k =
          (if a = j then (1 : ℂ) else 0) * (if k = binFreq 0 then 1 else 0) +
            c a * torusFourierCoeff (binLineWord v c w j) (k - binFreq (v a)) := by
        rw [binLineWord_cons, torusFourierCoeff_add, torusFourierCoeff_smul,
          torusFourierCoeff_smul, torusFourierCoeff_phase, torusFourierCoeff_phase_mul]
      have hva : (0 : ℤ) < v a := by exact_mod_cast hv a
      have hih := ih (k - binFreq (v a))
      have h0 : (k - binFreq (v a)) 0 = k 0 - v a := rfl
      rw [hcoeff]
      by_cases hk : k = binFreq 0
      · have hz : torusFourierCoeff (binLineWord v c w j) (k - binFreq (v a)) = 0 := by
          by_contra hne
          have := hih.2 hne
          rw [h0, hk] at this
          simp only [binFreq] at this
          omega
        rw [hz]
        refine ⟨?_, fun _ => by simp [hk, binFreq]⟩
        by_cases ha : a = j <;> simp [ha, hk]
      · simp only [hk, ite_false, mul_zero, zero_add, norm_mul, hc, one_mul]
        refine ⟨hih.1, fun hne => ?_⟩
        have := hih.2 (right_ne_zero_of_mul hne)
        rw [h0] at this
        omega

/-- In dimension one a vertex of the Newton polytope is an extreme integer. -/
theorem bin_vertex_extreme (D : C((Fin 1 → FrequencyCircle), ℂ)) (k : Fin 1 → ℤ)
    (hk : realFrequency k ∈ (torusNewtonPolytope D).extremePoints ℝ) :
    (∀ l, torusFourierCoeff D l ≠ 0 → l 0 ≤ k 0) ∨
      (∀ l, torusFourierCoeff D l ≠ 0 → k 0 ≤ l 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨p, hp, hpk⟩, q, hq, hqk⟩ := hcon
  have hpm : realFrequency p ∈ torusNewtonPolytope D := subset_convexHull ℝ _ ⟨p, hp, rfl⟩
  have hqm : realFrequency q ∈ torusNewtonPolytope D := subset_convexHull ℝ _ ⟨q, hq, rfl⟩
  have hpk' : (k 0 : ℝ) < p 0 := by exact_mod_cast hpk
  have hqk' : (q 0 : ℝ) < k 0 := by exact_mod_cast hqk
  have hseg : realFrequency k ∈ openSegment ℝ (realFrequency q) (realFrequency p) := by
    refine ⟨((p 0 : ℝ) - k 0) / (p 0 - q 0), ((k 0 : ℝ) - q 0) / (p 0 - q 0),
      div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith), ?_, ?_⟩
    · field_simp [show (p 0 : ℝ) - q 0 ≠ 0 by linarith]; ring
    · ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [Pi.add_apply, Pi.smul_apply, realFrequency, smul_eq_mul]
      field_simp [show (p 0 : ℝ) - q 0 ≠ 0 by linarith]; ring
  have := hk.2 hqm hpm hseg
  have h1 := congrFun this 0
  simp only [realFrequency] at h1
  linarith

/-- Paper: e:binary-proof. Extreme coefficients survive multiplication by one unimodular
character difference. -/
theorem bin_extreme_coeff_bound (D : C((Fin 1 → FrequencyCircle), ℂ)) (ν : ℤ) (hν : 0 < ν)
    (c : ℂ) (hc : ‖c‖ = 1) (b : ℝ)
    (hb : ∀ k, ‖torusFourierCoeff
      ((torusPhase (binFreq 0) - c • torusPhase (binFreq ν)) * D) k‖ ≤ b)
    (k : Fin 1 → ℤ) (hk : realFrequency k ∈ (torusNewtonPolytope D).extremePoints ℝ) :
    ‖torusFourierCoeff D k‖ ≤ b := by
  have hcoeff : ∀ l, torusFourierCoeff
      ((torusPhase (binFreq 0) - c • torusPhase (binFreq ν)) * D) l =
        torusFourierCoeff D l - c * torusFourierCoeff D (l - binFreq ν) := by
    intro l
    have : (torusPhase (binFreq 0) - c • torusPhase (binFreq ν)) * D =
        torusPhase (binFreq 0) * D - c • (torusPhase (binFreq ν) * D) := by
      rw [sub_mul, smul_mul_assoc]
    rw [this, torusFourierCoeff_sub, torusFourierCoeff_smul, torusFourierCoeff_phase_mul,
      torusFourierCoeff_phase_mul]
    have h0 : l - binFreq 0 = l := by ext i; simp [binFreq]
    rw [h0]
  rcases bin_vertex_extreme D k hk with h | h
  · have hz : torusFourierCoeff D (k + binFreq ν) = 0 := by
      by_contra hne
      have := h _ hne
      simp only [Pi.add_apply, binFreq] at this
      omega
    have := hb (k + binFreq ν)
    rw [hcoeff, hz, add_sub_cancel_right, zero_sub, norm_neg, norm_mul, hc, one_mul] at this
    exact this
  · have hz : torusFourierCoeff D (k - binFreq ν) = 0 := by
      by_contra hne
      have := h _ hne
      simp only [Pi.sub_apply, binFreq] at this
      omega
    have := hb k
    rw [hcoeff, hz, mul_zero, sub_zero] at this
    exact this

end GelfondSarnak.Spectral
