import GelfondSarnak.SpectralGap.Interface
import GelfondSarnak.Spectral.FourierParseval
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Discrete Parseval identity at torsion points

Paper: e:parseval, discrete form. Averaged over all `ℓ`-torsion points of the letter torus, the
squared Frobenius norm of a Fourier product equals the total word length, provided `ℓ` exceeds the
word lengths.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators ComplexConjugate

variable {A : Type*} [Fintype A] [DecidableEq A] {V : Type*} [Fintype V]

/-- Discrete cross terms vanish. -/
theorem witSum_wordCharacter_mul_wordFourier (phase : V → A → ℂ) (N : ℕ)
    (hzero : ∀ u : List A, u ≠ [] → u.length ≤ N → ∑ x, wordCharacter (phase x) u = 0)
    (u : List A) (hu : u ≠ []) (w : List A) (hlen : u.length + w.length ≤ N) (j : A) :
    ∑ x, wordCharacter (phase x) u * wordFourier (phase x) w j = 0 := by
  induction w generalizing u with
  | nil => simp [wordFourier]
  | cons a w ih =>
    have hexpand (x : V) :
        wordCharacter (phase x) u * wordFourier (phase x) (a :: w) j =
          wordCharacter (phase x) u * (if a = j then 1 else 0) +
            wordCharacter (phase x) (u ++ [a]) * wordFourier (phase x) w j := by
      simp only [wordFourier, wordCharacter_append, wordCharacter, mul_one]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hzero u hu (by simp at hlen; omega), zero_mul,
      zero_add, ih (u ++ [a]) (by simp) (by simp at hlen ⊢; omega)]

/-- Paper: e:parseval, discrete form. -/
theorem witSum_wordFourier_sq (phase : V → A → ℂ) (hunit : ∀ x a, ‖phase x a‖ = 1) (N : ℕ)
    (hzero : ∀ u : List A, u ≠ [] → u.length ≤ N → ∑ x, wordCharacter (phase x) u = 0)
    (w : List A) (hw : w.length ≤ N) (j : A) :
    ∑ x, ‖wordFourier (phase x) w j‖ ^ 2 = Fintype.card V * (w.count j : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  induction w with
  | nil => simp [wordFourier]
  | cons a w ih =>
    have hw' : w.length ≤ N := by simp at hw; omega
    have hletter (x : V) : phase x a * conj (phase x a) = 1 := by
      rw [Complex.mul_conj', hunit]; norm_num
    have hG : ∑ x, phase x a * wordFourier (phase x) w j = 0 := by
      have := witSum_wordCharacter_mul_wordFourier phase N hzero [a] (by simp) w
        (by simp at hw ⊢; omega) j
      simpa [wordCharacter] using this
    have hGc : ∑ x, conj (phase x a * wordFourier (phase x) w j) = 0 := by
      rw [← map_sum, hG, map_zero]
    by_cases haj : a = j
    · have hexpand (x : V) :
          wordFourier (phase x) (a :: w) j * conj (wordFourier (phase x) (a :: w) j) =
            1 + phase x a * wordFourier (phase x) w j +
              conj (phase x a * wordFourier (phase x) w j) +
              wordFourier (phase x) w j * conj (wordFourier (phase x) w j) := by
        simp only [wordFourier, ite_eq_left haj, map_add, map_one, map_mul]
        have := hletter x
        linear_combination (wordFourier (phase x) w j * conj (wordFourier (phase x) w j)) * this
      simp_rw [hexpand]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hG, hGc,
        ih hw']
      simp [haj]
      ring
    · have hexpand (x : V) :
          wordFourier (phase x) (a :: w) j * conj (wordFourier (phase x) (a :: w) j) =
            wordFourier (phase x) w j * conj (wordFourier (phase x) w j) := by
        simp only [wordFourier, ite_eq_right haj, zero_add, map_mul]
        have := hletter x
        linear_combination (wordFourier (phase x) w j * conj (wordFourier (phase x) w j)) * this
      simp_rw [hexpand]
      rw [ih hw']
      simp [haj]

/-! ### Torsion points -/

variable {d : ℕ}

/-- The torus point of an `ℓ`-torsion coordinate vector. -/
def witPoint {ℓ : ℕ} [NeZero ℓ] (a : Fin d → ZMod ℓ) : Fin d → FrequencyCircle :=
  fun i => ZMod.toAddCircle (a i)

theorem witPhase_eq {ℓ : ℕ} [NeZero ℓ] (x : ZMod ℓ) :
    fourier 1 (ZMod.toAddCircle x : FrequencyCircle) = ZMod.stdAddChar x := by
  rw [fourier_apply, one_zsmul, ZMod.stdAddChar_apply]
  rfl

/-- Character sums over all torsion points vanish for short nonempty words. -/
theorem witCharacter_sum_zero {ℓ : ℕ} [NeZero ℓ] (u : List (Fin d)) (hu : u ≠ [])
    (hlen : u.length < ℓ) :
    ∑ a : Fin d → ZMod ℓ, wordCharacter (fun b => fourier 1 (witPoint a b)) u = 0 := by
  classical
  have h1 : ∀ a : Fin d → ZMod ℓ, wordCharacter (fun b => fourier 1 (witPoint a b)) u =
      ∏ b, ZMod.stdAddChar (a b * (u.count b : ZMod ℓ)) := by
    intro a
    rw [wordCharacter_eq_prod_count]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [witPoint, witPhase_eq, mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun b x => ZMod.stdAddChar (x * (u.count b : ZMod ℓ)))]
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil u hu
  refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
  have hne : ((u.count b : ℕ) : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hpos : 0 < u.count b := List.count_pos_iff.mpr hb
    have hle : u.count b ≤ u.length := List.count_le_length
    have := Nat.le_of_dvd hpos hdvd
    omega
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar ℓ), ite_eq_right hne]
  simp

theorem witPhase_norm {ℓ : ℕ} [NeZero ℓ] (a : Fin d → ZMod ℓ) (b : Fin d) :
    ‖(fourier 1 (witPoint a b) : ℂ)‖ = 1 := Circle.norm_coe _

/-- Paper: e:parseval, discrete form. The sum over all `ℓ`-torsion points of the squared
Frobenius norm. -/
theorem witSum_frobenius_sq (σ : Substitution (Fin d)) (n ℓ : ℕ) [NeZero ℓ]
    (hℓ : ∀ i, (iterateSubstitution σ n i).length < ℓ) :
    ∑ a : Fin d → ZMod ℓ, frobeniusNorm (additiveFourierProduct σ n (witPoint a)) ^ 2 =
      Fintype.card (Fin d → ZMod ℓ) *
        ∑ i : Fin d, ((iterateSubstitution σ n i).length : ℝ) := by
  have hzero : ∀ u : List (Fin d), u ≠ [] → u.length ≤ ℓ - 1 →
      ∑ a : Fin d → ZMod ℓ, wordCharacter (fun b => fourier 1 (witPoint a b)) u = 0 :=
    fun u hu hlen => witCharacter_sum_zero u hu (by have := NeZero.pos ℓ; omega)
  have hpar : ∀ i k, ∑ a : Fin d → ZMod ℓ,
      ‖additiveFourierProduct σ n (witPoint a) i k‖ ^ 2 =
        Fintype.card (Fin d → ZMod ℓ) * ((iterateSubstitution σ n i).count k : ℝ) := by
    intro i k
    exact witSum_wordFourier_sq (fun a b => (fourier 1 (witPoint a b) : ℂ))
      (fun a b => witPhase_norm a b) (ℓ - 1) hzero _ (by have := hℓ i; omega) k
  simp_rw [frobeniusNorm_sq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [hpar]
  rw [← Finset.mul_sum, sum_letter_counts]

end GelfondSarnak.Spectral
