import GelfondSarnak.Automata.WindowOffsetDecay
import GelfondSarnak.Automata.SegmentFailures
import GelfondSarnak.Automata.ResetOccurrence
import GelfondSarnak.Carry.States

/-!
# Uniform power decay of the actual low-entry exception

The positive reset exponents are minimized over the fixed finite machine
family before the window length and the offsets are chosen. The original
union-bound exceptional set then has a uniform power saving, including
the square root needed by the window norm. No low-entry success event is
used to change the offset distribution.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper: b:finite-window. A fixed finite family of nonempty
reset words has one common positive power saving at the literal low-half
length, with constants selected before the observation length. -/
theorem exists_uniform_halfWindow_reset_bound {q s : ℕ} (hq : 2 ≤ q)
    (j₀ : Fin s) (length : Fin s → ℕ) (hlength : ∀ j, 0 < length j) :
    ∃ kappa C : ℝ, 0 < kappa ∧ 0 < C ∧ ∀ ell : ℕ,
      (∑ j : Fin s, resetProbability q (length j) (ell / 2)) ≤
        C * ((q : ℝ) ^ ell) ^ (-kappa) := by
  let rate (j : Fin s) : ℝ := resetSavingExponent q (length j) / 2
  let factor (j : Fin s) : ℝ :=
    Real.exp (((q : ℝ) ^ length j)⁻¹) * (q : ℝ) ^ resetSavingExponent q (length j)
  have hnonempty : (Finset.univ : Finset (Fin s)).Nonempty := ⟨j₀, Finset.mem_univ _⟩
  let kappa := Finset.univ.inf' hnonempty rate
  have hrate (j : Fin s) : 0 < rate j :=
    div_pos (resetSavingExponent_pos hq (hlength j)) (by norm_num)
  have hkappa : 0 < kappa := by
    exact (Finset.lt_inf'_iff hnonempty).mpr (fun j _ => hrate j)
  have hle (j : Fin s) : kappa ≤ rate j := Finset.inf'_le rate (Finset.mem_univ j)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hfactor (j : Fin s) : 0 < factor j :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hqpos _)
  have hC : 0 < ∑ j : Fin s, factor j :=
    Finset.sum_pos (fun j _ => hfactor j) hnonempty
  refine ⟨kappa, ∑ j : Fin s, factor j, hkappa, hC, ?_⟩
  intro ell
  have hbase : 1 ≤ (q : ℝ) ^ ell :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
  calc
    _ ≤ ∑ j : Fin s, factor j * ((q : ℝ) ^ ell) ^ (-kappa) := by
      apply Finset.sum_le_sum
      intro j _
      have hreset := resetProbability_halfWindow_power_bound hq (hlength j) ell
      have hpow := Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg (hle j))
      exact hreset.trans (mul_le_mul_of_nonneg_left (by simpa only [rate, neg_div] using hpow)
        (hfactor j).le)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Paper: b:finite-window. Taking the square root halves the
positive power exponent and takes exactly the square root of its constant. -/
theorem sqrt_power_majorant {value C Q kappa : ℝ}
    (hC : 0 ≤ C) (hQ : 0 < Q) (hvalue : value ≤ C * Q ^ (-kappa)) :
    Real.sqrt value ≤ Real.sqrt C * Q ^ (-kappa / 2) := by
  have hroot : Real.sqrt (Q ^ (-kappa)) = Q ^ (-kappa / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQ.le]
    congr 1
    ring
  calc
    Real.sqrt value ≤ Real.sqrt (C * Q ^ (-kappa)) := Real.sqrt_le_sqrt hvalue
    _ = _ := by rw [Real.sqrt_mul hC, hroot]

end
end GelfondSarnak.Automata
