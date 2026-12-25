import GelfondSarnak.PisotNumeration.COstStatement

/-!
# The exact Ostrowski resonance: the trivial uniformity case

Paper: c:ostrowski-resonance, "If `g₀ = 1`, the word law is uniform."
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open MeasureTheory

/-- Paper: c:ostrowski-resonance. If `g₀ = (m, d_α) = 1` the word law is uniform. -/
theorem cost_resonance_uniform_one : COstResonanceUniformOne := by
  intro a A _ P S b m j₀ r s _ hg c w
  unfold Wlaw
  rw [hg]
  have hset : {x : Fin P.natDegree → ℝ | (∀ l, x l ∈ Set.Ico (0 : ℝ) 1) ∧ ∀ j ∈ S,
      Gres a (dAlpha a A) j₀ r s (Vval P b j c)
          (alpha a * Vval P b j 0 / dAlpha a A +
            ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) * x l) ≡ w j
        [ZMOD ((1 : ℕ) : ℤ)]} = Set.univ.pi (fun _ => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [Int.modEq_one]
  rw [hset, Real.volume_pi_Ico]
  simp

end GelfondSarnak.PisotNumeration.COst
