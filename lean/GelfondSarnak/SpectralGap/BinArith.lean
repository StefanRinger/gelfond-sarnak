import GelfondSarnak.SpectralGap.BinOrbit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lacunary frequencies of a binary incidence matrix

Paper: e:binary-proof. Growth of the integral frequency rows along the torus and along a
positive integral output line, from the two real eigenvalues.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators

/-- A dominant exponential eventually grows by a factor three. -/
theorem bin_exp_sum_growth (p q lam β : ℝ) (h4 : 4 < lam) (hβ : |β| < lam) (hp : p ≠ 0) :
    ∃ J : ℕ, ∀ j, J ≤ j → 0 < |p * lam ^ j + q * β ^ j| ∧
      3 * |p * lam ^ j + q * β ^ j| ≤ |p * lam ^ (j + 1) + q * β ^ (j + 1)| := by
  have hl : 0 < lam := by linarith
  have hr0 : 0 ≤ |β| / lam := by positivity
  have hr1 : |β| / lam < 1 := (div_lt_one hl).mpr hβ
  have hpp : 0 < |p| := abs_pos.mpr hp
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul |q|
  rw [mul_zero] at hlim
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < |p| / 7 by positivity))
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hev
  have key : ∀ j, J ≤ j → |q * β ^ j| ≤ |p| * lam ^ j / 7 := by
    intro j hj
    have h := (hJ j hj).le
    have hlj : 0 < lam ^ j := by positivity
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ hlj] at h
    rw [abs_mul, abs_pow]
    linarith
  refine ⟨J, fun j hj => ?_⟩
  have h1 := key j hj
  have h2 := key (j + 1) (by omega)
  have hlj : 0 < lam ^ j := by positivity
  have hX : 0 < |p| * lam ^ j := by positivity
  have e1 : |p * lam ^ j| = |p| * lam ^ j := by rw [abs_mul, abs_of_pos hlj]
  have e2 : |p * lam ^ (j + 1)| = |p| * lam ^ j * lam := by
    rw [abs_mul, abs_of_pos (pow_pos hl _), pow_succ]; ring
  have e3 : |p| * lam ^ (j + 1) = |p| * lam ^ j * lam := by rw [pow_succ]; ring
  have a1 := abs_add_le (p * lam ^ j) (q * β ^ j)
  have a2 := abs_sub_abs_le_abs_add (p * lam ^ j) (q * β ^ j)
  have a3 := abs_sub_abs_le_abs_add (p * lam ^ (j + 1)) (q * β ^ (j + 1))
  rw [e1] at a1 a2
  rw [e2] at a3
  rw [e3] at h2
  constructor
  · linarith
  · nlinarith

/-- The real pairing of an integral row with a real column. -/
def binPair (x : Fin 2 → ℝ) : (Fin 2 → ℤ) →+ ℝ where
  toFun k := k 0 * x 0 + k 1 * x 1
  map_zero' := by simp
  map_add' k l := by simp only [Pi.add_apply]; push_cast; ring

theorem binPair_apply (x : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    binPair x k = k 0 * x 0 + k 1 * x 1 := rfl

/-- `x` is a right eigenvector of the incidence matrix with eigenvalue `ρ`. -/
def BinEigen (σ : Substitution (Fin 2)) (ρ : ℝ) (x : Fin 2 → ℝ) : Prop :=
  (incidenceMatrix σ 0 0 : ℝ) * x 0 + incidenceMatrix σ 0 1 * x 1 = ρ * x 0 ∧
  (incidenceMatrix σ 1 0 : ℝ) * x 0 + incidenceMatrix σ 1 1 * x 1 = ρ * x 1

theorem bin_pullback_apply (σ : Substitution (Fin 2)) (k : Fin 2 → ℤ) (j : Fin 2) :
    integerFrequencyPullback (binInt σ) k j =
      k 0 * incidenceMatrix σ 0 j + k 1 * incidenceMatrix σ 1 j := by
  simp [integerFrequencyPullback, Matrix.vecMul, dotProduct, Fin.sum_univ_two, binInt]

theorem binPair_eigen (σ : Substitution (Fin 2)) (ρ : ℝ) (x : Fin 2 → ℝ)
    (hx : BinEigen σ ρ x) (k : Fin 2 → ℤ) (j : ℕ) :
    binPair x ((integerFrequencyPullback (binInt σ))^[j] k) = ρ ^ j * binPair x k := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply, ih]
      simp only [binPair_apply, bin_pullback_apply]
      push_cast
      have h0 := hx.1
      have h1 := hx.2
      rw [pow_succ]
      linear_combination ρ ^ j * (k 0 : ℝ) * h0 + ρ ^ j * (k 1 : ℝ) * h1

/-- Lacunary growth on the full torus along an eigenvector. -/
theorem bin_torus_lacunary (σ : Substitution (Fin 2)) (ρ : ℝ) (x : Fin 2 → ℝ)
    (hx : BinEigen σ ρ x) (h3 : 3 ≤ |ρ|) (k : Fin 2 → ℤ) (hk : binPair x k ≠ 0) :
    EventuallyLacunary (fun j => (integerFrequencyPullback (binInt σ))^[j] k) := by
  refine ⟨binPair x, 0, fun j _ => ?_⟩
  have hρ : 0 < |ρ| := by linarith
  have hk' := abs_pos.mpr hk
  simp only [binPair_eigen σ ρ x hx, abs_mul, abs_pow]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ]
  have : 0 ≤ |ρ| ^ j * |binPair x k| := by positivity
  nlinarith

/-- The two eigencomponents of a column. -/
theorem bin_eigen_component (σ : Substitution (Fin 2)) (lam β : ℝ)
    (htr : lam + β = (incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1)
    (hdet : lam * β = (incidenceMatrix σ 0 0 : ℝ) * incidenceMatrix σ 1 1 -
      incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0) (u : Fin 2 → ℝ) :
    BinEigen σ lam ![((incidenceMatrix σ 0 0 : ℝ) - β) * u 0 + incidenceMatrix σ 0 1 * u 1,
      (incidenceMatrix σ 1 0 : ℝ) * u 0 + ((incidenceMatrix σ 1 1 : ℝ) - β) * u 1] := by
  set a : ℝ := ((incidenceMatrix σ 0 0 : ℕ) : ℝ)
  set b : ℝ := ((incidenceMatrix σ 0 1 : ℕ) : ℝ)
  set c : ℝ := ((incidenceMatrix σ 1 0 : ℕ) : ℝ)
  set d : ℝ := ((incidenceMatrix σ 1 1 : ℕ) : ℝ)
  have hl : lam = a + d - β := by linarith
  have hq : (a + d - β) * β = a * d - b * c := by rw [← hl]; exact hdet
  unfold BinEigen
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change a * _ + b * _ = _ ∧ c * _ + d * _ = _
  constructor
  · rw [hl]; linear_combination (u 0) * hq
  · rw [hl]; linear_combination (u 1) * hq

/-- The integral frequency of a row on an output line. -/
def binLineFreq (u : Fin 2 → ℕ) (k : Fin 2 → ℤ) : ℤ := k 0 * u 0 + k 1 * u 1

/-- Paper: e:binary-proof. Lacunary growth of the frequencies on an output line. -/
theorem bin_line_lacunary (σ : Substitution (Fin 2)) (lam β : ℝ)
    (htr : lam + β = (incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1)
    (hdet : lam * β = (incidenceMatrix σ 0 0 : ℝ) * incidenceMatrix σ 1 1 -
      incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0)
    (h4 : 4 < lam) (hβ : |β| < lam) (u : Fin 2 → ℕ) (k : Fin 2 → ℤ)
    (hk : binPair ![((incidenceMatrix σ 0 0 : ℝ) - β) * u 0 + incidenceMatrix σ 0 1 * u 1,
        (incidenceMatrix σ 1 0 : ℝ) * u 0 + ((incidenceMatrix σ 1 1 : ℝ) - β) * u 1] k ≠ 0 ∨
      (3 ≤ |β| ∧
        binPair ![((incidenceMatrix σ 0 0 : ℝ) - lam) * u 0 + incidenceMatrix σ 0 1 * u 1,
          (incidenceMatrix σ 1 0 : ℝ) * u 0 + ((incidenceMatrix σ 1 1 : ℝ) - lam) * u 1] k ≠ 0)) :
    EventuallyLacunary
      (fun j => binLineFreq u ((integerFrequencyPullback (binInt σ))^[j] k)) := by
  have h1 := bin_eigen_component σ lam β htr hdet (fun i => (u i : ℝ))
  have h2 := bin_eigen_component σ β lam (by linarith) (by linarith) (fun i => (u i : ℝ))
  set X := ![((incidenceMatrix σ 0 0 : ℝ) - β) * u 0 + incidenceMatrix σ 0 1 * u 1,
        (incidenceMatrix σ 1 0 : ℝ) * u 0 + ((incidenceMatrix σ 1 1 : ℝ) - β) * u 1] with hX
  set W := ![((incidenceMatrix σ 0 0 : ℝ) - lam) * u 0 + incidenceMatrix σ 0 1 * u 1,
          (incidenceMatrix σ 1 0 : ℝ) * u 0 + ((incidenceMatrix σ 1 1 : ℝ) - lam) * u 1] with hW
  have hδ : lam - β ≠ 0 := by have := le_abs_self β; intro h; linarith
  have hform : ∀ j, ((binLineFreq u ((integerFrequencyPullback (binInt σ))^[j] k) : ℤ) : ℝ) =
      (binPair X k / (lam - β)) * lam ^ j + (-(binPair W k) / (lam - β)) * β ^ j := by
    intro j
    have e1 := binPair_eigen σ lam X h1 k j
    have e2 := binPair_eigen σ β W h2 k j
    have e3 : ∀ r : Fin 2 → ℤ, binPair X r - binPair W r =
        (lam - β) * ((binLineFreq u r : ℤ) : ℝ) := by
      intro r
      simp only [binPair_apply, hX, hW, binLineFreq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      push_cast; ring
    have e4 := e3 ((integerFrequencyPullback (binInt σ))^[j] k)
    rw [e1, e2] at e4
    field_simp
    linarith
  by_cases hp : binPair X k = 0
  · obtain ⟨h3, hq⟩ := hk.resolve_left (fun h => h hp)
    refine ⟨Int.castAddHom ℝ, 0, fun j _ => ?_⟩
    simp only [Int.coe_castAddHom, hform, hp, zero_div, zero_mul, zero_add, abs_mul, abs_pow]
    have hq' : 0 < |-(binPair W k) / (lam - β)| := abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr hq) hδ)
    have hβ0 : 0 < |β| := by linarith
    refine ⟨by positivity, ?_⟩
    rw [pow_succ]
    have : 0 ≤ |-(binPair W k) / (lam - β)| * |β| ^ j := by positivity
    nlinarith
  · obtain ⟨J, hJ⟩ := bin_exp_sum_growth (binPair X k / (lam - β))
      (-(binPair W k) / (lam - β)) lam β h4 hβ (div_ne_zero hp hδ)
    refine ⟨Int.castAddHom ℝ, J, fun j hj => ?_⟩
    simp only [Int.coe_castAddHom, hform]
    exact hJ j hj

/-- Rows of powers of a matrix with positive off-diagonal entries stay nonnegative and
nonzero. -/
theorem bin_row_pos (σ : Substitution (Fin 2)) (hb : 0 < incidenceMatrix σ 0 1)
    (hc : 0 < incidenceMatrix σ 1 0) (j : ℕ) :
    ∀ k : Fin 2 → ℤ, 0 ≤ k 0 → 0 ≤ k 1 → 0 < k 0 + k 1 →
      0 ≤ ((integerFrequencyPullback (binInt σ))^[j] k) 0 ∧
      0 ≤ ((integerFrequencyPullback (binInt σ))^[j] k) 1 ∧
      0 < ((integerFrequencyPullback (binInt σ))^[j] k) 0 +
        ((integerFrequencyPullback (binInt σ))^[j] k) 1 := by
  induction j with
  | zero => intro k h0 h1 h2; exact ⟨h0, h1, h2⟩
  | succ j ih =>
      intro k h0 h1 h2
      rw [Function.iterate_succ_apply]
      have hb' : (0 : ℤ) < incidenceMatrix σ 0 1 := by exact_mod_cast hb
      have hc' : (0 : ℤ) < incidenceMatrix σ 1 0 := by exact_mod_cast hc
      have ha' : (0 : ℤ) ≤ incidenceMatrix σ 0 0 := Int.natCast_nonneg _
      have hd' : (0 : ℤ) ≤ incidenceMatrix σ 1 1 := Int.natCast_nonneg _
      apply ih <;> simp only [bin_pullback_apply]
      · positivity
      · positivity
      · have p1 := mul_nonneg h0 ha'
        have p2 := mul_nonneg h1 hd'
        have p3 := mul_nonneg h0 hb'.le
        have p4 := mul_nonneg h1 hc'.le
        rcases h0.lt_or_eq with h | h
        · have := mul_pos h hb'; linarith
        · have : 0 < k 1 := by omega
          have := mul_pos this hc'; linarith

theorem bin_small_row (σ : Substitution (Fin 2)) (hb : 0 < incidenceMatrix σ 0 1)
    (hc : 0 < incidenceMatrix σ 1 0) (j : ℕ) :
    (integerFrequencyPullback (binInt σ))^[j] (Pi.single 0 1) ≠ 0 := by
  have h := bin_row_pos σ hb hc j (Pi.single 0 1) (by simp) (by simp) (by simp)
  intro h0
  rw [h0] at h
  simp at h

theorem bin_small_line (σ : Substitution (Fin 2)) (hb : 0 < incidenceMatrix σ 0 1)
    (hc : 0 < incidenceMatrix σ 1 0) (u : Fin 2 → ℕ) (hu : ∀ i, 0 < u i) (j : ℕ) :
    binLineFreq u ((integerFrequencyPullback (binInt σ))^[j] (Pi.single 0 1)) ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := bin_row_pos σ hb hc j (Pi.single 0 1) (by simp) (by simp) (by simp)
  have u0 : (0 : ℤ) < u 0 := by exact_mod_cast hu 0
  have u1 : (0 : ℤ) < u 1 := by exact_mod_cast hu 1
  unfold binLineFreq
  apply ne_of_gt
  have p1 := mul_nonneg h0 u0.le
  have p2 := mul_nonneg h1 u1.le
  rcases h0.lt_or_eq with h | h
  · have := mul_pos h u0; linarith
  · rw [← h, zero_add] at h2
    have := mul_pos h2 u1; linarith

end GelfondSarnak.Spectral
