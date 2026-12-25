module

public import GelfondSarnak.Probability.Adaptive

@[expose] public section

/-! # Causal drawing laws with independent uniform leaf variables -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Probability

variable {ι υ : Type*} [Fintype ι] [Fintype υ]

/-- A drawing kernel may use previous draws and previous leaf variables.
It cannot use the present or future leaf variables. -/
abbrev CausalDrawingKernel (ι υ : Type*) [Fintype ι] :=
  (n : ℕ) → History ι n → History υ n → FiniteLaw ι

/-- The untouched leaf variables retain their independent original laws. -/
def uniformHistoryLaw (ν : ℕ → FiniteLaw υ) : (n : ℕ) → FiniteLaw (History υ n) :=
  historyLaw (fun n _ => ν n)

/-- Fixing all uniform variables leaves a normalized adaptive drawing law.
At stage n only the preceding uniform prefix enters the kernel. -/
def frozenDrawingLaw (k : CausalDrawingKernel ι υ) :
    (n : ℕ) → History υ n → FiniteLaw (History ι n)
  | 0, _ => FiniteLaw.uniform PUnit
  | n + 1, u => (frozenDrawingLaw k n u.1).bind (fun d => k n d u.1)

/-- The joint law written with the full independent uniform history first.
The chronological identity below proves it is exactly the original
sampling order: at every stage draw first, then sample the leaf variable. -/
def causalJointLaw (ν : ℕ → FiniteLaw υ) (k : CausalDrawingKernel ι υ) (n : ℕ) :
    FiniteLaw (History ι n × History υ n) where
  weight h := (uniformHistoryLaw ν n).weight h.2 * (frozenDrawingLaw k n h.2).weight h.1
  nonneg h := mul_nonneg ((uniformHistoryLaw ν n).nonneg h.2)
    ((frozenDrawingLaw k n h.2).nonneg h.1)
  total := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.mul_sum, (frozenDrawingLaw k n _).total, mul_one,
      (uniformHistoryLaw ν n).total]

/-- Paper: original offset marginals in b:local-window.
All uniform variables can be fixed first without changing the original
prefix-dependent drawing laws. No later draw is conditioned upon. -/
theorem causalJointLaw_real (ν : ℕ → FiniteLaw υ) (k : CausalDrawingKernel ι υ)
    (n : ℕ) (f : History ι n × History υ n → ℝ) :
    (causalJointLaw ν k n).real f = (uniformHistoryLaw ν n).real
      (fun u => (frozenDrawingLaw k n u).real (fun d => f (d, u))) := by
  simp only [FiniteLaw.real, causalJointLaw, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Paper: b:sp-iteration, original offset marginals.
The joint law is exactly the chronological law with draws before their
current uniform variables, including all dependence on the past. -/
theorem causalJointLaw_succ_real (ν : ℕ → FiniteLaw υ) (k : CausalDrawingKernel ι υ)
    (n : ℕ) (f : History ι (n + 1) × History υ (n + 1) → ℝ) :
    (causalJointLaw ν k (n + 1)).real f = (causalJointLaw ν k n).real
      (fun h => (k n h.1 h.2).real (fun p => (ν n).real (fun y => f ((h.1, p), (h.2, y))))) := by
  rw [causalJointLaw_real, causalJointLaw_real]
  change ((uniformHistoryLaw ν n).bind (fun _ => ν n)).real _ = _
  rw [FiniteLaw.bind_real]
  apply congrArg (uniformHistoryLaw ν n).real
  funext u
  simp only [frozenDrawingLaw, FiniteLaw.bind_real]
  simp only [FiniteLaw.real, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Paper: original offset marginals in b:local-window.
Even after all uniform leaf variables are fixed, every later adaptive
draw integrates out and preserves the exact earlier drawing law. -/
theorem frozenDrawingLaw_prefix_real (k : CausalDrawingKernel ι υ)
    (n tail : ℕ) (u : History υ (n + tail)) (f : History ι n → ℝ) :
    (frozenDrawingLaw k (n + tail) u).real (fun d => f (historyPrefix n tail d)) =
      (frozenDrawingLaw k n (historyPrefix n tail u)).real f := by
  induction tail with
  | zero => rfl
  | succ tail ih =>
    change ((frozenDrawingLaw k (n + tail) u.1).bind (fun d => k (n + tail) d u.1)).real
      (fun d => f (historyPrefix n tail d.1)) = _
    exact (FiniteLaw.bind_prefix_real (frozenDrawingLaw k (n + tail) u.1)
      (fun d => k (n + tail) d u.1) (fun d => f (historyPrefix n tail d))).trans (ih u.1)

/-- Paper: original offset marginals in b:local-window.
The selected last active draw keeps its original law while current and
future uniform variables are fixed; all later drawing kernels disappear. -/
theorem frozenDrawingLaw_last_active (k : CausalDrawingKernel ι υ)
    (n tail : ℕ) (u : History υ ((n + 1) + tail)) (f : History ι n × ι → ℝ) :
    (frozenDrawingLaw k ((n + 1) + tail) u).real
      (fun d => f (historyPrefix (n + 1) tail d)) =
      (frozenDrawingLaw k n (historyPrefix (n + 1) tail u).1).real
        (fun d => (k n d (historyPrefix (n + 1) tail u).1).real (fun p => f (d, p))) := by
  rw [frozenDrawingLaw_prefix_real]
  exact FiniteLaw.bind_real _ _ _

/-- Paper: original offset marginals in b:local-window.
An observable may depend on every current and future uniform variable,
while using draws only through its last active stage. A bound for the
untouched original kernel gives the same bound under the full original
joint law, despite arbitrary adaptive dependence in all later kernels. -/
theorem causalJointLaw_last_active_bound (ν : ℕ → FiniteLaw υ)
    (k : CausalDrawingKernel ι υ) (n tail : ℕ)
    (f : History ι (n + 1) → History υ ((n + 1) + tail) → ℝ) (C : ℝ)
    (hf : ∀ u d,
      (k n d (historyPrefix (n + 1) tail u).1).real (fun p => f (d, p) u) ≤ C) :
    (causalJointLaw ν k ((n + 1) + tail)).real
      (fun h => f (historyPrefix (n + 1) tail h.1) h.2) ≤ C := by
  rw [causalJointLaw_real]
  apply FiniteLaw.real_le_const
  intro u
  exact (frozenDrawingLaw_last_active k n tail u (fun d => f d u)).le.trans
    (FiniteLaw.real_le_const _ C (hf u))

/-- Paper: original offset marginals in b:local-window.
An all-zero copy does not use any drawing variable. Integrating out every
draw gives exactly the independent original uniform-history average. -/
theorem causalJointLaw_uniform_marginal (ν : ℕ → FiniteLaw υ)
    (k : CausalDrawingKernel ι υ) (n : ℕ) (f : History υ n → ℝ) :
    (causalJointLaw ν k n).real (fun h => f h.2) = (uniformHistoryLaw ν n).real f := by
  rw [causalJointLaw_real]
  simp only [FiniteLaw.real_const]

end GelfondSarnak.Probability
