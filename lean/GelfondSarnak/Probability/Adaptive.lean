module

public import GelfondSarnak.Probability.Kernels

@[expose] public section

/-! # Finite adaptive histories and their exact historyPrefix marginals -/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Probability

/-- The state before a new draw is the full finite preceding history. -/
@[reducible] def History (ι : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => History ι n × ι

instance historyFintype (ι : Type*) [Fintype ι] : (n : ℕ) → Fintype (History ι n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd (History ι n) ι (historyFintype ι n) inferInstance

/-- Each kernel can use the entire past and no later coordinate. -/
abbrev AdaptiveKernel (ι : Type*) [Fintype ι] := (n : ℕ) → History ι n → FiniteLaw ι

/-- The full law is built in chronological order. -/
def historyLaw {ι : Type*} [Fintype ι] (k : AdaptiveKernel ι) :
    (n : ℕ) → FiniteLaw (History ι n)
  | 0 => FiniteLaw.uniform PUnit
  | n + 1 => (historyLaw k n).bind (k n)

/-- Forget precisely the last `tail` coordinates. -/
def historyPrefix {ι : Type*} (n : ℕ) : (tail : ℕ) → History ι (n + tail) → History ι n
  | 0, h => h
  | tail + 1, h => historyPrefix n tail h.1

/-- Paper: conditioning order in b:local-window.
Every original historyPrefix marginal is unchanged by any finite adaptive future. -/
theorem history_prefix_real {ι : Type*} [Fintype ι] (k : AdaptiveKernel ι)
    (n tail : ℕ) (f : History ι n → ℝ) :
    (historyLaw k (n + tail)).real (fun h => f (historyPrefix n tail h)) =
      (historyLaw k n).real f := by
  induction tail with
  | zero => rfl
  | succ tail ih =>
    change ((historyLaw k (n + tail)).bind (k (n + tail))).real
      (fun h => f (historyPrefix n tail h.1)) = _
    exact (FiniteLaw.bind_prefix_real (historyLaw k (n + tail)) (k (n + tail))
      (fun h => f (historyPrefix n tail h))).trans ih

/-- Paper: b:sp-iteration. Prefix marginal preservation for complex averages. -/
theorem history_prefix_complex {ι : Type*} [Fintype ι] (k : AdaptiveKernel ι)
    (n tail : ℕ) (f : History ι n → ℂ) :
    (historyLaw k (n + tail)).complex (fun h => f (historyPrefix n tail h)) =
      (historyLaw k n).complex f := by
  induction tail with
  | zero => rfl
  | succ tail ih =>
    change ((historyLaw k (n + tail)).bind (k (n + tail))).complex
      (fun h => f (historyPrefix n tail h.1)) = _
    exact (FiniteLaw.bind_prefix_complex (historyLaw k (n + tail)) (k (n + tail))
      (fun h => f (historyPrefix n tail h))).trans ih

/-- Paper: conditioning order in b:local-window.
The last active draw keeps its original historyPrefix-dependent law after all future
draws are integrated out. -/
theorem last_active_expectation {ι : Type*} [Fintype ι] (k : AdaptiveKernel ι)
    (n tail : ℕ) (f : History ι n × ι → ℝ) :
    (historyLaw k ((n + 1) + tail)).real (fun h => f (historyPrefix (n + 1) tail h)) =
      (historyLaw k n).real (fun h => (k n h).real (fun x => f (h, x))) := by
  exact (history_prefix_real k (n + 1) tail f).trans (FiniteLaw.bind_real _ _ _)

/-- Paper: conditioning order in b:local-window.
A conditional discrepancy upper bound passes to the original marginal,
even when every later kernel depends on the selected draw. -/
theorem last_active_bound {ι : Type*} [Fintype ι] (k : AdaptiveKernel ι)
    (n tail : ℕ) (f : History ι n × ι → ℝ) (C : ℝ)
    (hf : ∀ h, (k n h).real (fun x => f (h, x)) ≤ C) :
    (historyLaw k ((n + 1) + tail)).real (fun h => f (historyPrefix (n + 1) tail h)) ≤ C := by
  rw [last_active_expectation]
  exact (historyLaw k n).real_le_const C hf

end GelfondSarnak.Probability
