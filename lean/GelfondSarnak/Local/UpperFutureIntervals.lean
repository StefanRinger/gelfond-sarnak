module

public import GelfondSarnak.Local.UpperActiveSlope
public import GelfondSarnak.Parameters.Exponents

@[expose] public section

/-! # Only the prescribed smaller future intervals enter each original draw -/

set_option autoImplicit false
noncomputable section
open Classical
namespace GelfondSarnak.Local
open Parameters Probability

/-- Paper: b:sp-upperdraw, b:sp-iteration. After the preceding leaves are fixed and the present leaf
is split off, every active affine coordinate lies in the prescribed next future box. -/
theorem upper_future_interval_bound {K degree Q : ℕ} (hdegree : 1 ≤ degree) (hQ : 1 ≤ Q)
    {υ : Type*} (coordinate : ℕ → Fin (K + 1))
    (hcoordinate : ∀ i, i < K → (coordinate i).val = i + 1)
    (read : (n : ℕ) → υ → ℤ) (initial : UpperLinearState (Fin (K + 1)))
    (length : Fin (K + 1) → ℕ)
    (hlength0 : length 0 = Q ^ leafExponent degree K K)
    (hlength : ∀ e : Fin K, length e.succ = Q ^ leafExponent degree K e.val)
    (n : ℕ) (hn : n < K) (h : History υ n) (j : Fin (K + 1))
    (hactive : ((upperHistoryState coordinate read initial n h).fix (coordinate n) 0).coefficient j ≠ 0) :
    (length j : ℝ) ≤ (Q : ℝ) ^ leafExponent degree K (n + 1) := by
  have hcurrent : j ≠ coordinate n := by
    intro heq
    subst j
    simpa [UpperLinearState.fix] using hactive
  have hpast (i : ℕ) (hi : i < n) : coordinate i ≠ j := by
    intro heq
    have hz := upperHistoryState_past_coefficient coordinate read initial n h i hi
    rw [heq] at hz
    have hf := UpperLinearState.fix_coefficient (upperHistoryState coordinate read initial n h) hcurrent 0
    exact hactive (hf.trans hz)
  cases j using Fin.cases with
  | zero =>
    rw [hlength0]
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < Q)
      (leafExponent_antitone hdegree K (by omega : n + 1 ≤ K))
  | succ e =>
    have he : n + 1 ≤ e.val := by
      by_contra hb
      have heK := e.isLt
      have heval := hcoordinate e.val e.isLt
      have heq : coordinate e.val = e.succ := Fin.ext (by simpa only [Fin.val_succ] using heval)
      by_cases hen : e.val = n
      · have hcn : coordinate n = e.succ := by simpa only [hen] using heq
        exact hcurrent hcn.symm
      · exact hpast e.val (by omega) heq
    rw [hlength]
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < Q) (leafExponent_antitone hdegree K he)

end GelfondSarnak.Local
