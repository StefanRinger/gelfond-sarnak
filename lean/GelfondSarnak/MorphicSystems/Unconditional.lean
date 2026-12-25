import GelfondSarnak.MorphicSystems.Statements
import GelfondSarnak.Barge.Main

/-!
# Unconditional forms of the proved morphic theorems

The theorems of `GelfondSarnak.Morphic.Master` and `GelfondSarnak.Morphic.MovingWindows` carry
`BlockMobiusInputs` (only Barge's weak finiteness `Pisot.WeakFiniteness`). It is
proved, `Barge.weakFiniteness_holds`, and inserted here.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicSystems

open Filter Topology GelfondSarnak.Morphic

/-- The hypothesis `BlockMobiusInputs` of the theorems in `Morphic/`, proved. -/
theorem blockMobiusInputs_holds : BlockMobiusInputs := ⟨Barge.weakFiniteness_holds⟩

/-- Paper: d:ac-transfer, unconditional. -/
theorem acTransfer_holds : ACTransfer := blockMobiusInputs_holds.acTransfer

/-- Paper: d:block-eq for a general array `b_N` (Theorem d:block, block form on the one-sided
system), unconditional. -/
theorem blockOrthogonality_holds (P : MorphicPresentation) (D : ℕ) (hD : 1 ≤ D)
    (F : C(P.OrbitClosure, ℂ)) (b : ℕ → ℕ → ℂ) (C : ℝ) (hb : ∀ N n, ‖b N n‖ ≤ C)
    (hmult : ∀ N, CoprimeMultiplicative (b N)) (htwo : TwoPointCondition b) :
    BlockOrthogonality P D F b :=
  block_orthogonality MorphicInputs.lebesgueSpectralDecomposition_holds blockExtraction
    jointLimitInvariance twoPointFlatSpectrum acTransfer_holds P D hD F b C hb hmult htwo

/-- Paper: master:D on the one-sided system (the content of `MainTheorems.masterD`), unconditional. -/
theorem masterD_oneSided :
    (∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ (F : C(P.OrbitClosure, ℂ)) (u : ℕ → ℂ),
      CoprimeMultiplicative u → ProgressionAperiodic u →
        UniformLinearOrthogonality P D F u) ∧
    (∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ (Y : Type) [TopologicalSpace Y]
      (S : Y → Y) (φ : C(P.OrbitClosure, Y)), Function.Surjective φ →
      (∀ x, φ (P.orbitShift x) = S (φ x)) → ∀ (G : C(Y, ℂ)) (u : ℕ → ℂ),
      CoprimeMultiplicative u → ProgressionAperiodic u →
        FactorUniformLinearOrthogonality S D G u) ∧
    (∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D → ∀ F : C(P.OrbitClosure, ℂ),
      BlockOrthogonality P D F (fun _ => mobiusC) ∧
        BlockOrthogonality P D F (fun _ => liouvilleC)) :=
  master_D ⟨blockMobiusInputs_holds⟩

/-- Paper: d:mobius, second sentence, unconditional: `∑_{n≤N} μ(n) m(n) = o(N)` and
`∑_{n≤N} λ(n) m(n) = o(N)` for every complex morphic sequence, in both indexings. -/
theorem mobiusSequence_holds (P : MorphicPresentation) :
    SequenceOrthogonal mobiusC P.word ∧ SequenceOrthogonal mobiusC (fun n => P.word (n - 1)) ∧
      SequenceOrthogonal liouvilleC P.word ∧
      SequenceOrthogonal liouvilleC (fun n => P.word (n - 1)) :=
  (block_mobius_D blockMobiusInputs_holds).2 P

/-- Paper: d:moving-windows on the one-sided system, unconditional. -/
theorem movingWindows_oneSided (P : MorphicPresentation) (D : ℕ) (hD : 1 ≤ D)
    (F : C(P.OrbitClosure, ℂ)) (b : ℕ → ℕ → ℂ) (C : ℝ) (hb : ∀ N n, ‖b N n‖ ≤ C)
    (hmult : ∀ N, CoprimeMultiplicative (b N)) (htwo : TwoPointCondition b) :
    MovingWindows P D F b :=
  moving_windows blockMobiusInputs_holds P D hD F b C hb hmult htwo

/-- The two-point condition, bound and multiplicativity for `μ`. -/
theorem mobius_hyps :
    (∀ N n, ‖(fun _ : ℕ => mobiusC) N n‖ ≤ 1) ∧
      (∀ N, CoprimeMultiplicative ((fun _ : ℕ => mobiusC) N)) ∧
      TwoPointCondition (fun _ => mobiusC) :=
  ⟨fun _ n => unitBoundedMultiplicative_mobius.1 n,
    fun _ m n _ _ hmn => unitBoundedMultiplicative_mobius.2.2 m n hmn,
    twoPointCondition_mobius_of_fullyActive fullyActiveCorrelationBound_holds⟩

/-- The two-point condition, bound and multiplicativity for `λ`. -/
theorem liouville_hyps :
    (∀ N n, ‖(fun _ : ℕ => liouvilleC) N n‖ ≤ 1) ∧
      (∀ N, CoprimeMultiplicative ((fun _ : ℕ => liouvilleC) N)) ∧
      TwoPointCondition (fun _ => liouvilleC) :=
  ⟨fun _ n => unitBoundedMultiplicative_liouville.1 n,
    fun _ m n _ _ hmn => unitBoundedMultiplicative_liouville.2.2 m n hmn,
    twoPointCondition_liouville_of_fullyActive fullyActiveCorrelationBound_holds⟩

end GelfondSarnak.MorphicSystems
