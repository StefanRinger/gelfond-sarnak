module

public import GelfondSarnak.Local.OriginalTerminalUniform

@[expose] public section

/-! # Exact original zero-pattern marginal after all terminal uniform coordinates -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
namespace GelfondSarnak.Local
open Parameters Targets Probability

/-- Paper: original offset marginals in b:local-window. The original leaf exchange preserves every
real observable under the same complete original product law. -/
theorem originalLeafExchange_real {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (hpos : ∀ k, 0 < originalInputLength fixed N k)
    (f : OriginalTreeSample fixed N → UpperUniformPool (originalUpperPoolLength fixed N) → ℝ) :
    (originalTreeLaw fixed N hpos).real (fun v =>
      (upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).real
        (fun z => f (originalReplaceLeaves fixed N v z) (originalReadLeaves fixed N v z))) =
    (originalTreeLaw fixed N hpos).real (fun v =>
      (upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).real (f v)) := by
  have h := congrArg Complex.re (originalLeafExchange_complex fixed N hpos (fun v z => (f v z : ℂ)))
  simpa only [FiniteLaw.complex_re, Complex.ofReal_re] using h

/-- Paper: original offset marginals in b:local-window. The terminal zero pattern has exactly the
original tree sample law after the actual independent uniform history has been integrated. No
drawing or good-event conditioning occurs. -/
theorem original_terminal_uniform_marginal {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (hpos : ∀ k, 0 < originalInputLength fixed N k) (f : OriginalTreeSample fixed N → ℝ) :
    (originalTreeLaw fixed N hpos).real (fun v =>
      (uniformHistoryLaw (fun _ => upperUniformLaw (originalUpperPoolLength fixed N)
        (originalUpperPoolLength_pos fixed N)) (leafCount fixed)).real
        (fun u : History.{0,0} (UpperUniformPool (originalUpperPoolLength fixed N)) (leafCount fixed) =>
          f (originalReplaceLeaves fixed N v (originalUpperTerminalSample fixed N u)))) =
      (originalTreeLaw fixed N hpos).real f := by
  have hpoint (v : OriginalTreeSample fixed N) :
      (uniformHistoryLaw (fun _ => upperUniformLaw (originalUpperPoolLength fixed N)
        (originalUpperPoolLength_pos fixed N)) (leafCount fixed)).real
        (fun u : History.{0,0} (UpperUniformPool (originalUpperPoolLength fixed N)) (leafCount fixed) =>
          f (originalReplaceLeaves fixed N v (originalUpperTerminalSample fixed N u))) =
      (upperUniformLaw (originalUpperPoolLength fixed N) (originalUpperPoolLength_pos fixed N)).real
        (fun z => f (originalReplaceLeaves fixed N v z)) := by
    have hinv := upperFrozenSample_uniform_invariant (originalUpperCurrent fixed) (originalUpperPoolLength fixed N)
      (originalUpperPoolLength_pos fixed N) (leafCount fixed) (fun z => f (originalReplaceLeaves fixed N v z))
    apply Eq.trans _ hinv
    apply congrArg (FiniteLaw.real _)
    funext u
    rw [← FiniteLaw.real_const (upperUniformLaw (originalUpperPoolLength fixed N)
      (originalUpperPoolLength_pos fixed N)) (f (originalReplaceLeaves fixed N v (originalUpperTerminalSample fixed N u)))]
    apply congrArg (FiniteLaw.real _)
    funext z
    rw [originalUpperTerminalSample_replace_eq fixed N v u z]
  simp_rw [hpoint]
  simpa only [FiniteLaw.real_const] using originalLeafExchange_real fixed N hpos (fun v _ => f v)

end GelfondSarnak.Local
