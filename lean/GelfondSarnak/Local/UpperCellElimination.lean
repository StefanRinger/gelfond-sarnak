import GelfondSarnak.Local.UpperCellGridStability
import GelfondSarnak.Local.BoundedRetainedCancellation
import GelfondSarnak.Local.UpperElimination
import GelfondSarnak.Local.SelectedUpperLaw

/-! # Upper elimination for original cell tables and a bounded retained rest

Only ordinary factors that are removed must have modulus one on their actual
finite cells. The retained rest is arbitrary and bounded by one. The original
future law, drawing laws, support event, interval, and error constants remain
exactly the same as in the digit-window elimination.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The actual signed cell factor; parity records earlier cube conjugations. -/
def upperCellFactor (Q : ℕ) (table : ℕ → ℂ) (parity : ℕ)
    (phase : ℤ → ℝ) (y : ℤ) : ℂ :=
  conjugatePow parity (table (windowReadout Q (phase y)))

/-- Paper: b:sp-iteration and b:thm-window-transfer. An ordinary cell factor has modulus one
when its table has modulus one only on the actual finite readout range. -/
theorem norm_upperCellFactor {Q : ℕ} (hQ : 0 < Q)
    (table : ℕ → ℂ) (hunit : ∀ v, v < Q → ‖table v‖ = 1)
    (parity : ℕ) (phase : ℤ → ℝ) (y : ℤ) :
    ‖upperCellFactor Q table parity phase y‖ = 1 := by
  simp only [upperCellFactor, norm_conjugatePow]
  exact hunit _ (windowReadout_lt hQ (phase y))

/-- Paper: b:sp-iteration and b:thm-window-transfer. Ordinary unit cell factors are removed under
the original drawing support while an arbitrary bounded retained rest remains
inside the original future expectation and final modulus. -/
theorem upper_cellValue_elimination {Ω : Type*} [Fintype Ω] {ι : Type*}
    {B L Q degree : ℕ} (hLpos : 0 < L) (hB : 0 < B) (hL : Q ^ 6 * B ≤ L)
    (hdegree : 1 ≤ degree) (future : FiniteLaw Ω)
    (p : FiniteLaw (Fin B)) (ps : List (FiniteLaw (Fin B))) (A : ℤ)
    (hmargin : |(A : ℝ)| + (((p :: ps).length : ℝ) + 1) * B ≤ L)
    (assigned : Finset ι) (R : Ω → ℤ → ℂ) (hR : ∀ ω y, ‖R ω y‖ ≤ 1)
    (Qa base m parity : ι → ℕ) (table : ι → ℕ → ℂ)
    (hunit : ∀ i ∈ assigned, ∀ v, v < Qa i → ‖table i v‖ = 1)
    (phase : ι → Ω → ℤ → ℝ) (c v : ι → Ω → ℝ)
    (g : ι → Ω → Polynomial ℝ)
    (hQa : ∀ i ∈ assigned, 4 ≤ Qa i)
    (hsmall : ∀ i ∈ assigned, Qa i ≤ Q)
    (hlarge : ∀ i ∈ assigned, Q ≤ base i * Qa i)
    (hsize : ∀ i ∈ assigned, 2 * m i + base i ≤ Q)
    (hgdeg : ∀ i ∈ assigned, ∀ ω, (g i ω).natDegree ≤ degree)
    (hform : ∀ i ∈ assigned, ∀ ω (y : ℤ), |(y : ℝ)| ≤ 3 * L →
      ∃ n : ℤ, phase i ω y = c i ω + v i ω * (y : ℝ) + (g i ω).eval (y : ℝ) + n)
    (hg : ∀ i ∈ assigned, ∀ ω (y : ℝ), |y| ≤ 3 * L →
      |(g i ω).eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (direction : ι → Fin (p :: ps).length)
    (hreturn : ∀ t : DrawSamples B (p :: ps).length,
      (drawProductLaw (p :: ps)).weight t ≠ 0 → ∀ i ∈ assigned, ∀ ω,
      circleNorm ((drawVector t (direction i) : ℝ) * v i ω) ≤ 2 * m i / (Q : ℝ) ^ 2) :
    letI : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
    ‖future.complex (fun ω => intervalMean A L (fun y => R ω y *
      ∏ i ∈ assigned, upperCellFactor (Qa i) (table i) (parity i) (phase i ω) y))‖ ^
      (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun t => (FiniteLaw.uniform (Fin L)).real (fun n =>
        ‖future.complex (fun ω => complexCube (R ω) (drawVector t) (A + n.val))‖)) +
      (∑ i ∈ assigned, (2 : ℝ) ^ ((p :: ps).length - 1) *
        (160 * ((degree : ℝ) + 1) * (2 * m i + base i) / Q)) +
          vdError (p :: ps).length B L := by
  letI : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
  apply future_vanDerCorput_remove_factors_of_retained_bound hLpos future p ps A
    assigned R hR
    (fun i ω => upperCellFactor (Qa i) (table i) (parity i) (phase i ω))
    (fun i hi ω y => norm_upperCellFactor (by have := hQa i hi; omega)
      (table i) (hunit i hi) (parity i) (phase i ω) y) direction
  intro t ht ω i hi face hface
  let r : ℤ := A + ∑ j ∈ face, drawVector t j
  have hp := upper_grid_cellValue_stability (hQa i hi) (hsmall i hi) (hlarge i hi)
    (hsize i hi) hB hL hdegree (table i) (fun u hu => (hunit i hi u hu).le)
    (phase i ω) (c i ω) (v i ω) (g i ω) (hgdeg i hi ω)
    (hform i hi ω) (hg i hi ω) r (drawVector t (direction i))
    (upper_cube_translation_margin A hmargin t face) (drawVector_abs_le t (direction i))
    (hreturn t ht i hi ω) (parity i)
  convert hp using 1
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [upperCellFactor, r, add_assoc, add_left_comm, add_comm]

/-- Paper: b:sp-iteration and b:thm-window-transfer. The selected
polynomial laws supply the original support return for ordinary unit cell factors, with a bounded
retained rest and exactly the original support-cardinality error. -/
theorem selected_upper_cellValue_elimination {Ω : Type*} [Fintype Ω] {ι : Type*}
    {B L Q degree vars : ℕ} (hQ : 4 ≤ Q) (hLpos : 0 < L) (hB : 0 < B)
    (hL : Q ^ 6 * B ≤ L) (hdegree : 1 ≤ degree) (future : FiniteLaw Ω)
    (p : FiniteLaw (Fin B)) (ps : List (FiniteLaw (Fin B))) (A : ℤ)
    (hmargin : |(A : ℝ)| + (((p :: ps).length : ℝ) + 1) * B ≤ L)
    (assigned : Finset ι) (R : Ω → ℤ → ℂ) (hR : ∀ ω y, ‖R ω y‖ ≤ 1)
    (Qa base parity : ι → ℕ) (table : ι → ℕ → ℂ)
    (hunit : ∀ i ∈ assigned, ∀ v, v < Qa i → ‖table i v‖ = 1)
    (U : ℝ) (hU : 1 ≤ U) (slope : ι → MvPolynomial (Fin vars) ℝ)
    (hslope : ∀ i ∈ assigned, (slope i).totalDegree ≤ degree - 1)
    (inputs : Ω → Fin vars → ℤ) (hinputs : ∀ ω j, |(inputs ω j : ℝ)| ≤ U)
    (phase : ι → Ω → ℤ → ℝ) (c v : ι → Ω → ℝ)
    (g : ι → Ω → Polynomial ℝ)
    (hQa : ∀ i ∈ assigned, 4 ≤ Qa i)
    (hsmall : ∀ i ∈ assigned, Qa i ≤ Q)
    (hlarge : ∀ i ∈ assigned, Q ≤ base i * Qa i)
    (hsize : ∀ i ∈ assigned, 2 * (slope i).support.card + base i ≤ Q)
    (hgdeg : ∀ i ∈ assigned, ∀ ω, (g i ω).natDegree ≤ degree)
    (hform : ∀ i ∈ assigned, ∀ ω (y : ℤ), |(y : ℝ)| ≤ 3 * L →
      ∃ n : ℤ, phase i ω y = c i ω + v i ω * (y : ℝ) + (g i ω).eval (y : ℝ) + n)
    (hg : ∀ i ∈ assigned, ∀ ω (y : ℝ), |y| ≤ 3 * L →
      |(g i ω).eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (direction : ι → Fin (p :: ps).length)
    (hlaws : ∀ i (hi : i ∈ assigned), (p :: ps).get (direction i) =
      selectedUpperLaw hB hQ U hU (slope i) (hslope i hi))
    (hvalues : ∀ i ∈ assigned, ∀ ω,
      v i ω = MvPolynomial.eval (fun j => (inputs ω j : ℝ)) (slope i)) :
    letI : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
    ‖future.complex (fun ω => intervalMean A L (fun y => R ω y *
      ∏ i ∈ assigned, upperCellFactor (Qa i) (table i) (parity i) (phase i ω) y))‖ ^
      (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun t => (FiniteLaw.uniform (Fin L)).real (fun n =>
        ‖future.complex (fun ω => complexCube (R ω) (drawVector t) (A + n.val))‖)) +
      (∑ i ∈ assigned, (2 : ℝ) ^ ((p :: ps).length - 1) *
        (160 * ((degree : ℝ) + 1) * (2 * (slope i).support.card + base i) / Q)) +
          vdError (p :: ps).length B L := by
  apply upper_cellValue_elimination hLpos hB hL hdegree future p ps A hmargin
    assigned R hR Qa base (fun i => (slope i).support.card) parity table hunit
    phase c v g hQa hsmall hlarge hsize hgdeg hform hg direction
  intro t ht i hi ω
  rw [hvalues i hi ω]
  exact selectedUpperLaw_product_support hB hQ U hU (slope i) (hslope i hi)
    (p :: ps) (direction i) (hlaws i hi) t ht (inputs ω) (hinputs ω)

end GelfondSarnak.Local
