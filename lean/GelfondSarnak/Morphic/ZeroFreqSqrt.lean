import GelfondSarnak.Morphic.HalaszStep
import GelfondSarnak.MorphicInputs.MRPretentious

/-!
# Frequency zero of Lemma d:short-projected with the rate `(log H)^{−1/2}`

Paper, Lemma d:short-projected, second assertion: "Moreover the distance of `L_{H,0}(bA)` from
the space of functions of height alone is `O((log H)^{−1/2})` in `L²`." The library
proves the squared distance `O((log H)^{−1/2})`; this is all that the major arcs
(`shortProjectedMajor_of_sqrt`) and the windows (`charWindowHeightSqrt_of`) need.

`ZeroFreqHeightSqrt` is this statement; it is proved in `ZeroFreqRepelled.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs Real Finset
open scoped BigOperators

/-- Paper, Lemma d:short-projected, second assertion, for the multipliers `g b_θ`,
with the squared distance `C/(log H)^{1/2}`. -/
def ZeroFreqHeightSqrt : Prop :=
  ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (τ : ℝ), Tendsto N atTop atTop →
    (∀ j, 1 ≤ N j) → (∀ j n, ‖u j n‖ ≤ 1) → (∀ j, CoprimeMultiplicative (u j)) →
    (∀ j, u j 1 = 1) → Tendsto (fun j => t j / N j) atTop (𝓝 τ) →
    UniqueTwist N (fun j => aArr (u j) (t j)) →
    ∀ a : ℕ → ℂ, (∀ n, Tendsto (fun j => aArr (u j) (t j) n) atTop (𝓝 (a n))) →
    Summable (fun p : Nat.Primes => (1 - ‖a p‖) / (p : ℝ)) →
    ∃ C : ℝ, 0 < C ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ c' : ℝ, 0 < c' → ∀ ξ : Measure ModelPt,
        IsPointLimit (fun j => ⌊c' * N (ψ j)⌋₊)
          (modelPoint (fun j => N (ψ j)) (fun j => u (ψ j)) (fun j => t (ψ j))) ξ →
        MeasurePreserving modelShift ξ ξ →
          ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ (θ : ℝ) (Q : ℕ) (g : ℕ → ℂ), 1 ≤ Q →
          IsCharLike g → (∀ n, 1 ≤ n → g (n + Q) = g n) → ∀ H : ℕ, 2 ≤ H →
          ∃ φ : ℝ → ℂ, ((∃ K : NNReal, LipschitzWith K φ) ∧ (∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B) ∧
              ∃ δ : ℝ, 0 < δ ∧ ∀ x, x ≤ δ → φ x = 0) ∧ MemLp (fun ω : ModelPt => φ ω.1) 2 ξ ∧
            ∫ ω, ‖shortAvg H 0 (fun ω => resFun Q (fun s : Fin Q => g ((s : ℕ) + Q)) ω *
                countTwist P θ ω * modelA ω) ω - φ ω.1‖ ^ 2 ∂ξ ≤ C / Real.sqrt (Real.log H)

end

end GelfondSarnak.Morphic
