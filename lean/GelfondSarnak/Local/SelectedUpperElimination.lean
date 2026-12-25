module

public import GelfondSarnak.Local.SelectedUpperLaw
public import GelfondSarnak.Local.UpperElimination

@[expose] public section

/-! # Upper elimination under the chosen original polynomial laws -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: `b:sp-iteration`. The original polynomial drawing laws discharge the full
support-return requirement in upper elimination. -/
theorem selected_upper_digit_window_elimination {Ω : Type*} [Fintype Ω] {ι : Type*}
    {B L Q degree vars : ℕ} (hQ : 4 ≤ Q) (hLpos : 0 < L) (hB : 0 < B) (hL : Q ^ 6 * B ≤ L)
    (hdegree : 1 ≤ degree) (future : FiniteLaw Ω)
    (p : FiniteLaw (Fin B)) (ps : List (FiniteLaw (Fin B))) (A : ℤ)
    (hmargin : |(A : ℝ)| + (((p :: ps).length : ℝ) + 1) * B ≤ L)
    (assigned : Finset ι) (R : Ω → ℤ → ℂ) (hR : ∀ ω y, ‖R ω y‖ = 1)
    (q Qa base parity : ι → ℕ) (w : ι → ℕ → ℝ)
    (U : ℝ) (hU : 1 ≤ U) (slope : ι → MvPolynomial (Fin vars) ℝ)
    (hslope : ∀ i ∈ assigned, (slope i).totalDegree ≤ degree - 1)
    (inputs : Ω → Fin vars → ℤ) (hinputs : ∀ ω j, |(inputs ω j : ℝ)| ≤ U)
    (phase : ι → Ω → ℤ → ℝ) (c v : ι → Ω → ℝ) (g : ι → Ω → Polynomial ℝ)
    (hQa : ∀ i ∈ assigned, 4 ≤ Qa i)
    (hsmall : ∀ i ∈ assigned, Qa i ≤ Q) (hlarge : ∀ i ∈ assigned, Q ≤ base i * Qa i)
    (hsize : ∀ i ∈ assigned, 2 * (slope i).support.card + base i ≤ Q)
    (hgdeg : ∀ i ∈ assigned, ∀ ω, (g i ω).natDegree ≤ degree)
    (hform : ∀ i ∈ assigned, ∀ ω (y : ℤ), |(y : ℝ)| ≤ 3 * L →
      ∃ n : ℤ, phase i ω y = c i ω + v i ω * (y : ℝ) + (g i ω).eval (y : ℝ) + n)
    (hg : ∀ i ∈ assigned, ∀ ω (y : ℝ), |y| ≤ 3 * L → |(g i ω).eval y| ≤ 1 / (Q : ℝ) ^ 10)
    (direction : ι → Fin (p :: ps).length)
    (hlaws : ∀ i (hi : i ∈ assigned), (p :: ps).get (direction i) =
      selectedUpperLaw hB hQ U hU (slope i) (hslope i hi))
    (hvalues : ∀ i ∈ assigned, ∀ ω, v i ω = MvPolynomial.eval (fun j => (inputs ω j : ℝ)) (slope i)) :
    letI : Nonempty (Fin L) := ⟨⟨0,hLpos⟩⟩
    ‖future.complex (fun ω => intervalMean A L (fun y => R ω y *
      ∏ i ∈ assigned, upperDigitFactor (q i) (Qa i) (w i) (parity i) (phase i ω) y))‖ ^
      (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun t => (FiniteLaw.uniform (Fin L)).real (fun n =>
        ‖future.complex (fun ω => complexCube (R ω) (drawVector t) (A + n.val))‖)) +
      (∑ i ∈ assigned, (2 : ℝ) ^ ((p :: ps).length - 1) *
        (160 * ((degree : ℝ) + 1) * (2 * (slope i).support.card + base i) / Q)) + vdError (p :: ps).length B L := by
  apply upper_digit_window_elimination hLpos hB hL hdegree future p ps A hmargin assigned R hR
    q Qa base (fun i => (slope i).support.card) parity w phase c v g hQa hsmall hlarge hsize
    hgdeg hform hg direction
  intro t ht i hi ω
  rw [hvalues i hi ω]
  exact selectedUpperLaw_product_support hB hQ U hU (slope i) (hslope i hi)
    (p :: ps) (direction i) (hlaws i hi) t ht (inputs ω) (hinputs ω)

end GelfondSarnak.Local
