module

public import GelfondSarnak.Local.OriginalLeafExchange
public import GelfondSarnak.Local.OriginalMeanSubstitution

@[expose] public section

/-! # Exact original-sample Fubini with all future variables inside the norm -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets

/-- Paper: b:sp-iteration. The finite sample leaf exchange is the
literal original input replacement used by the original upper state. -/
theorem originalReplaceLeaves_reader {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (v : OriginalTreeSample fixed N) (z : UpperUniformPool (originalUpperPoolLength fixed N)) :
    originalSampleInput fixed N (originalReplaceLeaves fixed N v z) =
      originalPoolInput fixed (originalSampleInput fixed N v)
        (upperPoolInput (originalUpperPoolLength fixed N) z) := by
  funext j
  by_cases hj : j < (parameterTree fixed).created.length + 1
  · let k : OriginalInputIndex fixed := ⟨j, hj⟩
    by_cases hk : j ≤ (parameterTree fixed).processed.length
    · rw [originalPoolInput_internal fixed _ _ hk]
      simp only [originalSampleInput, dif_pos hj]
      exact congrArg (fun x : Fin (originalInputLength fixed N k) => (x.val : ℤ))
        (originalReplaceLeaves_internal fixed N v z k hk)
    · have hlt : (parameterTree fixed).processed.length < k.val := by dsimp [k]; omega
      let e := originalLeafForInput fixed k hlt
      have heq : originalLeafInputIndex fixed e = k := originalLeafInputIndex_recover fixed k hlt
      have hid : j = (parameterTree fixed).processed.length + e.val + 1 := by
        have h := congrArg Fin.val heq
        simpa only [originalLeafInputIndex, originalLeafNodeIndex, Fin.val_succ, k] using h.symm
      calc
        _ = ((originalReplaceLeaves fixed N v z k).val : ℤ) := originalSampleInput_index fixed N _ k
        _ = ((z e.succ).val : ℤ) := by rw [← heq, originalReplaceLeaves_leaf]
        _ = _ := by rw [hid, originalPoolInput_leaf]; rfl
  · rw [originalSampleInput, dif_neg hj]
    rw [originalPoolInput, dif_neg (by omega : ¬ ((parameterTree fixed).processed.length < j ∧ j ≤ (parameterTree fixed).created.length))]
    rw [originalSampleInput, dif_neg hj]

/-- Paper: b:sp-iteration. Constant-weight finite laws are exactly
invariant under a genuine finite equivalence. -/
theorem constant_law_complex_equiv {α : Type*} [Fintype α] (p : FiniteLaw α)
    (E : α ≃ α) (hweight : ∀ x, p.weight x = p.weight (E x)) (f : α → ℂ) :
    p.complex (fun x => f (E x)) = p.complex f := by
  unfold FiniteLaw.complex
  exact Fintype.sum_equiv E _ _ (fun x => by rw [hweight x])

/-- Paper: b:sp-iteration. Swapping every original leaf with its
independent pool copy preserves the complete original product mean exactly. -/
theorem originalLeafExchange_complex {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (f : OriginalTreeSample fixed N → UpperUniformPool (originalUpperPoolLength fixed N) → ℂ) :
    (originalTreeLaw fixed N hpos).complex (fun v =>
      (upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).complex
        (fun z => f (originalReplaceLeaves fixed N v z) (originalReadLeaves fixed N v z))) =
    (originalTreeLaw fixed N hpos).complex (fun v =>
      (upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).complex (f v)) := by
  have h := constant_law_complex_equiv
    ((originalTreeLaw fixed N hpos).prod
      (upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)))
    (originalLeafExchangeEquiv fixed N) (fun _ => rfl) (fun p => f p.1 p.2)
  simpa [FiniteLaw.prod_complex, originalLeafExchangeEquiv,
    Function.Involutive.toPerm, originalLeafExchange] using h

/-- Paper: b:sp-iteration. The initial inner interval is precisely
coordinate zero of the original upper pool. -/
theorem originalInnerAt_eq_pool {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (origin : ℤ) :
    originalInnerAt fixed (localEpsilon fixed) N weights datum origin =
      (upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).complex
        (fun z => originalIntegerFunction fixed (localEpsilon fixed) N weights datum
          (origin + (datum.step : ℤ) * upperPoolInput (originalUpperPoolLength fixed N) z 0)) := by
  let p : (j : OriginalUpperPoolIndex fixed) → FiniteLaw (Fin (originalUpperPoolLength fixed N j)) :=
    fun j =>
      letI : Nonempty (Fin (originalUpperPoolLength fixed N j)) := ⟨⟨0, originalUpperPoolLength_pos fixed N j⟩⟩
      FiniteLaw.uniform _
  have hr := FiniteLaw.independentPi_reader_complex p (0 : OriginalUpperPoolIndex fixed)
    (fun t => originalIntegerFunction fixed (localEpsilon fixed) N weights datum
      (origin + (datum.step : ℤ) * (t.val : ℤ)))
  have hi := intervalMean_eq_uniform 0 (originalUpperPoolLength_pos fixed N 0)
    (fun t => originalIntegerFunction fixed (localEpsilon fixed) N weights datum
      (origin + (datum.step : ℤ) * t))
  have hi' : originalInnerAt fixed (localEpsilon fixed) N weights datum origin =
      (p 0).complex (fun t => originalIntegerFunction fixed (localEpsilon fixed) N weights datum
        (origin + (datum.step : ℤ) * (t.val : ℤ))) := by
    simpa only [originalInnerAt, originalUpperPoolLength, Fin.cases_zero, p, zero_add] using hi
  exact hi'.trans hr.symm

/-- Paper: b:sp-subs, b:sp-iteration. The complete original tree mean
is exactly the original outer sample average of the initial upper-pool
mean. In particular every future leaf remains inside its complex mean. -/
theorem originalSubstitutedMean_eq_pool {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) :
    originalSubstitutedMean fixed hs grid weights datum hpos =
      (originalTreeLaw fixed N hpos).complex (fun v =>
        (upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).complex
          (fun z => originalIntegerFunction fixed (localEpsilon fixed) N weights datum
            ((originalUpperState fixed hs grid datum (originalSampleInput fixed N v)).eval
              (upperPoolInput (originalUpperPoolLength fixed N) z)))) := by
  unfold originalSubstitutedMean
  simp_rw [originalInnerAt_eq_pool]
  rw [← originalLeafExchange_complex]
  apply congrArg (FiniteLaw.complex _)
  funext v
  apply congrArg (FiniteLaw.complex _)
  funext z
  apply congrArg (originalIntegerFunction fixed (localEpsilon fixed) N weights datum)
  rw [originalUpperState_eval, originalReplaceLeaves_reader]
  rfl

/-- Paper: b:sp-iteration. Only the original outer sample norm is
exposed; the complete upper pool stays inside each complex modulus. -/
theorem norm_originalSubstitutedMean_le_pool {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) :
    ‖originalSubstitutedMean fixed hs grid weights datum hpos‖ ≤
      (originalTreeLaw fixed N hpos).real (fun v =>
        ‖(upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).complex
          (fun z => originalIntegerFunction fixed (localEpsilon fixed) N weights datum
            ((originalUpperState fixed hs grid datum (originalSampleInput fixed N v)).eval
              (upperPoolInput (originalUpperPoolLength fixed N) z)))‖) := by
  rw [originalSubstitutedMean_eq_pool]
  exact FiniteLaw.norm_complex_le _ _

end GelfondSarnak.Local
