module

public import GelfondSarnak.Local.UpperGridStability
public import GelfondSarnak.Local.UpperCubeAverage
public import GelfondSarnak.Local.LowerScales

@[expose] public section

/-! # One upper elimination for the actual digit windows and original future law -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The actual signed digit factor; parity records earlier cube conjugations. -/
def upperDigitFactor (q Q : ℕ) (w : ℕ → ℝ) (parity : ℕ) (phase : ℤ → ℝ) (y : ℤ) : ℂ :=
  conjugatePow parity (digitWindow q Q w (phase y))

/-- Paper: `b:sp-iteration`, each original upper digit factor has modulus one. -/
theorem norm_upperDigitFactor (q Q : ℕ) (w : ℕ → ℝ) (parity : ℕ) (phase : ℤ → ℝ) (y : ℤ) :
    ‖upperDigitFactor q Q w parity phase y‖ = 1 := by
  simp only [upperDigitFactor, norm_conjugatePow, norm_digitWindow]

/-- Paper: `b:sp-iteration`.
Every original cube-face translation stays inside the same enlarged real affine interval. -/
theorem upper_cube_translation_margin {B a L : ℕ} (A : ℤ)
    (hsize : |(A : ℝ)| + ((a : ℝ) + 1) * B ≤ L)
    (t : DrawSamples B a) (face : Finset (Fin a)) :
    |((A + ∑ j ∈ face, drawVector t j : ℤ) : ℝ)| + B ≤ L := by
  have hh := drawVector_subset_abs_le t face
  rw [Int.cast_add]
  have ha := abs_add_le (A : ℝ) (((∑ j ∈ face, drawVector t j : ℤ) : ℝ))
  nlinarith

/-- Paper: `b:sp-iteration`.
An entire family of assigned upper windows is eliminated under the actual drawing support. The
future law remains inside the final modulus, all original integer and real affine domains are
preserved, and all error constants are explicit. -/
theorem upper_digit_window_elimination {Ω : Type*} [Fintype Ω] {ι : Type*}
    {B L Q degree : ℕ} (hLpos : 0 < L) (hB : 0 < B) (hL : Q ^ 6 * B ≤ L)
    (hdegree : 1 ≤ degree) (future : FiniteLaw Ω)
    (p : FiniteLaw (Fin B)) (ps : List (FiniteLaw (Fin B))) (A : ℤ)
    (hmargin : |(A : ℝ)| + (((p :: ps).length : ℝ) + 1) * B ≤ L)
    (assigned : Finset ι) (R : Ω → ℤ → ℂ) (hR : ∀ ω y, ‖R ω y‖ = 1)
    (q Qa base m parity : ι → ℕ) (w : ι → ℕ → ℝ)
    (phase : ι → Ω → ℤ → ℝ) (c v : ι → Ω → ℝ) (g : ι → Ω → Polynomial ℝ)
    (hQa : ∀ i ∈ assigned, 4 ≤ Qa i)
    (hsmall : ∀ i ∈ assigned, Qa i ≤ Q) (hlarge : ∀ i ∈ assigned, Q ≤ base i * Qa i)
    (hsize : ∀ i ∈ assigned, 2 * m i + base i ≤ Q)
    (hgdeg : ∀ i ∈ assigned, ∀ ω, (g i ω).natDegree ≤ degree)
    (hform : ∀ i ∈ assigned, ∀ ω (y : ℤ), |(y : ℝ)| ≤ 3 * L →
      ∃ n : ℤ, phase i ω y = c i ω + v i ω * (y : ℝ) + (g i ω).eval (y : ℝ) + n)
    (hg : ∀ i ∈ assigned, ∀ ω (y : ℝ), |y| ≤ 3 * L → |(g i ω).eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (direction : ι → Fin (p :: ps).length)
    (hreturn : ∀ t : DrawSamples B (p :: ps).length,
      (drawProductLaw (p :: ps)).weight t ≠ 0 → ∀ i ∈ assigned, ∀ ω,
      circleNorm ((drawVector t (direction i) : ℝ) * v i ω) ≤ 2 * m i / (Q : ℝ) ^ 2) :
    letI : Nonempty (Fin L) := ⟨⟨0,hLpos⟩⟩
    ‖future.complex (fun ω => intervalMean A L (fun y => R ω y *
      ∏ i ∈ assigned, upperDigitFactor (q i) (Qa i) (w i) (parity i) (phase i ω) y))‖ ^
      (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun t => (FiniteLaw.uniform (Fin L)).real (fun n =>
        ‖future.complex (fun ω => complexCube (R ω) (drawVector t) (A + n.val))‖)) +
      (∑ i ∈ assigned, (2 : ℝ) ^ ((p :: ps).length - 1) *
        (160 * ((degree : ℝ) + 1) * (2 * m i + base i) / Q)) + vdError (p :: ps).length B L := by
  letI : Nonempty (Fin L) := ⟨⟨0,hLpos⟩⟩
  apply future_vanDerCorput_remove_factors hLpos future p ps A assigned R hR
    (fun i ω => upperDigitFactor (q i) (Qa i) (w i) (parity i) (phase i ω))
    (fun i _ ω y => norm_upperDigitFactor _ _ _ _ _ _) direction
  intro t ht ω i hi face hface
  let r : ℤ := A + ∑ j ∈ face, drawVector t j
  have hp := upper_grid_window_stability (q := q i) (hQa i hi) (hsmall i hi) (hlarge i hi)
    (hsize i hi) hB hL hdegree (w i) (phase i ω) (c i ω) (v i ω) (g i ω) (hgdeg i hi ω)
    (hform i hi ω) (hg i hi ω) r (drawVector t (direction i))
    (upper_cube_translation_margin A hmargin t face) (drawVector_abs_le t (direction i))
    (hreturn t ht i hi ω) (parity i)
  convert hp using 1
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [upperDigitFactor, r]
  congr 3 <;> ring

end GelfondSarnak.Local
