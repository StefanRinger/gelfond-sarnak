import GelfondSarnak.SpectralGap.GapTrCone
import GelfondSarnak.SpectralGap.GapTrEval

/-!
# The transfer operator of the periodic test

Paper: e:transfer. Existence of the bounded transfer operator with its coordinate formula,
the cone data of e:operator in the near-diagonal hyperbolic case, and the action on tensors
with monomial vectors together with the evaluation identity.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

variable {S U : Type} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U] {d : ℕ}

set_option linter.unusedSectionVars false in
/-- The transfer operator of the periodic test (Paper: e:transfer). -/
theorem gapTr_exists (sv : S → ℂ) (hs : ∀ α, ‖sv α‖ ≤ 1) (uv : U → ℂ) (hu : ∀ α, ‖uv α‖ ≤ 1)
    (B : (S → ℕ) → (U → ℕ) → Matrix (Fin d) (Fin d) ℂ)
    (hB : Summable fun p : (S → ℕ) × (U → ℕ) => gapTrEnt (B p.1 p.2)) :
    ∃ L : GapL2 (GapTrIdx S U d) →L[ℂ] GapL2 (GapTrIdx S U d),
      (∀ g a b i, HasSum (fun p : (S → ℕ) × (U → ℕ) =>
          if p.2 ≤ b then gapMono sv a * gapMono uv b *
            ∑ j, B p.1 p.2 i j * g (a + p.1, (b - p.2, j)) else 0) (L g (a, (b, i)))) ∧
      (∀ (ν : Fin d → ℂ) (κ : ℝ), 0 < κ → κ < 1 / 6 →
        (∀ a b i, ‖gapMono sv a * gapMono uv b * ν i‖ ≤ 1 - 4 * κ ∨
          1 + 4 * κ ≤ ‖gapMono sv a * gapMono uv b * ν i‖) →
        {p : GapTrIdx S U d | 1 + 4 * κ ≤ ‖gapMono sv p.1 * gapMono uv p.2.1 * ν p.2.2‖}.Finite →
        gapTrEnt (B 0 0 - Matrix.diagonal ν) + ∑' p : (S → ℕ) × (U → ℕ),
          (if p = 0 then 0 else gapTrEnt (B p.1 p.2)) ≤ κ →
        ∃ D : OpConeData (GapL2 (GapTrIdx S U d)), D.L = L) ∧
      (∀ t : S → ℂ, (∀ α, ‖t α‖ < 1) → ∀ h : GapL2 ((U → ℕ) × Fin d),
        ∃ h' : GapL2 ((U → ℕ) × Fin d),
          L (gapTensor (gapTau t) h) = gapTensor (gapTau fun α => sv α * t α) h' ∧
          ∀ x : U → ℂ, (∀ α, ‖x α‖ < 1) → ∀ i,
            HasSum (fun b => gapMono x b * h' (b, i))
              (∑ j, (∑' p : (S → ℕ) × (U → ℕ), gapMono t p.1 *
                  gapMono (fun α => uv α * x α) p.2 * B p.1 p.2 i j) *
                ∑' b, gapMono (fun α => uv α * x α) b * h (b, j))) := by
  refine ⟨gapTrL hs hu (B := B), fun g a b i => gapTrL_hasSum hs hu hB g a b i,
    fun ν κ hκ hκ' hdich hfin hsmall => gapTr_cone hs hu hB ν κ hκ hκ' hdich hfin hsmall,
    fun t ht h => ⟨_, gapTrL_tensor hs hu hB t ht h,
      fun x hx i => gapTrL_tensor_eval hs hu hB t ht h x hx i⟩⟩

end GelfondSarnak.Spectral
