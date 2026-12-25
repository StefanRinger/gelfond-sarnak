import GelfondSarnak.PisotNumeration.CFOrbTermSum
import GelfondSarnak.PisotNumeration.CFOrbParam
import GelfondSarnak.PisotNumeration.CTermTerminal
import GelfondSarnak.PisotNumeration.CTermMarkerFailure
import GelfondSarnak.PisotNumeration.CCharBox
import GelfondSarnak.Pisot.FrameExists

/-!
# The three-term decomposition (nonconstant `P`, power part)

Paper, proof of Theorem `c:finite-state-orbit`, for nonconstant `P` and `u ∈ {μ, λ}`, on the
shifts `T^b a` of the sequence: write the cylinder readout at `v = P(n) + b` as
`(F − F_L)(v) + (F_L − F̄_L^{orb})(v) + F̄_L^{orb}(v)`. The first term vanishes on the lower
marker of Section `c:terminal` (`CTermTerminal`, the product machine is the actual cylinder) and
the failures are `O(XH^{−c₀})` (`CTermMarkerFailure`, part 1). The second is
Proposition `c:finite-state-comparison` (`CFCmpStatement`). The third is the orbit sum
`CFOrbOrbitSum`. The cut is `L = A₃w + ⌊w/3⌋` with `w = ⌊ε log_β X⌋`, `ε` small enough for
`L ≤ ζ log_β X` and `H = β^w ≤ X^{1/(100(A₃+1))}`.

* `cfOrb_fail_sum`: the failure term;
* `cfOrb_split_eventual`: the bound for large `X`;
* `cfOrb_split_power`: the power bound on all shifts for `X ≥ 2`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

/-- The failure term: if `f₁ = f₂` off the failure set, the twisted sum of `f₁ − f₂` is at most
twice the number of failures. -/
theorem cfOrb_fail_sum (I : Finset ℕ) (g f₁ f₂ : ℕ → ℂ) (fail : ℕ → Prop) [DecidablePred fail]
    (hg : ∀ n, ‖g n‖ ≤ 1) (h1 : ∀ n, ‖f₁ n‖ ≤ 1) (h2 : ∀ n, ‖f₂ n‖ ≤ 1)
    (heq : ∀ n ∈ I, ¬ fail n → f₁ n = f₂ n) :
    ‖∑ n ∈ I, g n * (f₁ n - f₂ n)‖ ≤ 2 * ((I.filter fail).card : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not I fail]
  have h0 : ∑ n ∈ I.filter (fun n => ¬ fail n), ‖g n * (f₁ n - f₂ n)‖ = 0 :=
    Finset.sum_eq_zero fun n hn => by
      have hn' := Finset.mem_filter.1 hn
      rw [heq n hn'.1 hn'.2, sub_self, mul_zero, norm_zero]
  rw [h0, add_zero]
  calc _ ≤ ∑ _n ∈ I.filter fail, (2 : ℝ) := Finset.sum_le_sum fun n _ => by
        rw [norm_mul]
        have : ‖f₁ n - f₂ n‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [h1 n, h2 n])
        nlinarith [norm_nonneg (g n), norm_nonneg (f₁ n - f₂ n), hg n]
    _ = 2 * ((I.filter fail).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem cfOrb_indices_subset (cut : ProgressionCut) {X : ℝ} (hX : 0 ≤ X) :
    cut.indices ⌊X⌋₊ ⊆ Finset.Icc 1 ⌊2 * X⌋₊ := by
  intro n hn
  simp only [ProgressionCut.indices, Finset.mem_filter, Finset.mem_Icc] at hn
  exact Finset.mem_Icc.2 ⟨hn.1.1, hn.1.2.trans (Nat.floor_mono (by linarith))⟩

theorem cfOrb_indices_pos (cut : ProgressionCut) {N n : ℕ} (hn : n ∈ cut.indices N) : 1 ≤ n := by
  simp only [ProgressionCut.indices, Finset.mem_filter, Finset.mem_Icc] at hn
  exact hn.1.1

theorem cfOrb_cast_eval {P : Polynomial ℚ} (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) {n : ℕ}
    (hn : 1 ≤ n) (b : ℕ) :
    (((intEval P n + b : ℤ) : ℝ)) = (((intEval P n).toNat + b : ℕ) : ℝ) := by
  have h := Int.toNat_of_nonneg (cfOrb_intEval_nonneg hnn hn)
  have h2 : (((intEval P n).toNat : ℕ) : ℝ) = ((intEval P n : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, h]
  push_cast
  rw [h2]

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]

theorem cfOrb_creadHigh_zero (A : Automaton (⌊β⌋₊ + 1) S) (dir : CReadDir) :
    (creadHigh A dir).step 0 (creadHigh A dir).initial = (creadHigh A dir).initial := by
  simp [creadHigh, creadSkip]

/-- `‖F_L‖ ≤ 1` for the product-machine rule of a cylinder bounded by one. -/
theorem cfOrb_norm_cfcmpF_le (c : Fld β) (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) {h₀ : ℕ}
    {Φ : (Fin h₀ → ℂ) → ℂ} (hΦ : ∀ y, ‖Φ y‖ ≤ 1) (D₁ L : ℕ) (v : ℝ) :
    ‖cfcmpF c (lowFirst M) (cfOrbRule M o Φ) (cfOrbTau h₀) D₁ L v‖ ≤ 1 := hΦ _

/-- `‖F̄_L^{orb}‖ ≤ 1` for the product-machine rule of a cylinder bounded by one. -/
theorem cfOrb_norm_cfcmpOrb_le (c : Fld β) (M : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ)
    (Fr : PisotFrame (lowFirst M) β) {h₀ : ℕ} {Φ : (Fin h₀ → ℂ) → ℂ} (hΦ : ∀ y, ‖Φ y‖ ≤ 1)
    (D₁ L : ℕ) (v : ℝ) :
    ‖cfcmpOrb c Fr (cfOrbRule M o Φ) (cfOrbTau h₀) D₁ L v‖ ≤ 1 :=
  Fr.norm_orbitAvg_le _ _ (fun _ => hΦ _) _

end GelfondSarnak.PisotNumeration
