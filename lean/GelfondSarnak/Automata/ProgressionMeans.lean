import GelfondSarnak.Automata.BlockMeans
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Actual progression denominators

The arithmetic-progression mean is divided by the actual number of terms
in the progression. Its asymptotic denominator is proved by a complete
period count, including arbitrary residue classes and all positive moduli.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators Topology
open Filter

/-- Indicator of one ordinary natural-number residue class. -/
def residueIndicator (R : ℕ) (r : ZMod R) (n : ℕ) : ℂ :=
  if (n : ZMod R) = r then 1 else 0

/-- Restrict an arbitrary sequence to an input progression. -/
def progressionRestricted (a : ℕ → ℂ) (R : ℕ) (r : ZMod R) (n : ℕ) : ℂ :=
  if (n : ZMod R) = r then a n else 0

/-- The actual number of terms below the cutoff in a progression. -/
def progressionCount (R : ℕ) (r : ZMod R) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n : ℕ => (n : ZMod R) = r)).card

/-- Paper: b:aut-primitive-means. The actual progression mean;
division is by the actual progression count, not by N or by an assumed density. -/
def progressionMean (a : ℕ → ℂ) (R : ℕ) (r : ZMod R) (N : ℕ) : ℂ :=
  (∑ n ∈ (Finset.range N).filter (fun n : ℕ => (n : ZMod R) = r), a n) /
    (progressionCount R r N : ℂ)

/-- Existence of the limiting mean on one fixed infinite progression. -/
def HasProgressionMean (a : ℕ → ℂ) (R : ℕ) (r : ZMod R) : Prop :=
  ∃ c : ℂ, Tendsto (progressionMean a R r) atTop (nhds c)

theorem norm_residueIndicator_le (R : ℕ) (r : ZMod R) (n : ℕ) :
    ‖residueIndicator R r n‖ ≤ 1 := by
  unfold residueIndicator
  split_ifs <;> norm_num

theorem prefixMean_residueIndicator (R : ℕ) (r : ZMod R) (N : ℕ) :
    prefixMean (residueIndicator R r) N = (progressionCount R r N : ℂ) / (N : ℂ) := by
  simp only [prefixMean, residueIndicator, Finset.sum_boole, progressionCount]

theorem prefixMean_residueIndicator_fun (R : ℕ) (r : ZMod R) :
    prefixMean (residueIndicator R r) =
      fun N : ℕ => (progressionCount R r N : ℂ) / (N : ℂ) :=
  funext (prefixMean_residueIndicator R r)

/-- Paper: b:aut-primitive-means. Every complete period contains
exactly one representative of the chosen residue class. -/
theorem sum_residueIndicator_period (R : ℕ) [NeZero R] (r : ZMod R) (m : ℕ) :
    ∑ d ∈ Finset.range R, residueIndicator R r (R * m + d) = 1 := by
  have hres (d : ℕ) (hd : d < R) : ((d : ZMod R) = r) ↔ d = r.val := by
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt hd] using hv
    · intro h
      rw [h, ZMod.natCast_zmod_val]
  calc
    _ = ∑ d ∈ Finset.range R, if d = r.val then (1 : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [residueIndicator, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, zero_add, hres d (Finset.mem_range.mp hd)]
    _ = 1 := by simp [Finset.mem_range, ZMod.val_lt r]

/-- Paper: b:aut-primitive-means. The density of the actual count is
1/R, proved without an input-density assumption. -/
theorem tendsto_progression_density (R : ℕ) [NeZero R] (r : ZMod R) :
    Tendsto (fun N : ℕ => (progressionCount R r N : ℂ) / (N : ℂ))
      atTop (nhds (R : ℂ)⁻¹) := by
  have hR : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hmean : Tendsto (prefixMean (residueIndicator R r)) atTop (nhds (R : ℂ)⁻¹) := by
    apply tendsto_prefixMean_of_uniform_blocks (residueIndicator R r) 1 (by norm_num)
      (norm_residueIndicator_le R r) (R : ℂ)⁻¹
    intro ε hε
    refine ⟨R, hR, ?_⟩
    intro m
    rw [Finset.sum_sub_distrib, sum_residueIndicator_period]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel₀ hRC, sub_self, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hε.le
  simpa only [prefixMean_residueIndicator_fun] using hmean

theorem progressionMean_eq_prefix_ratio (a : ℕ → ℂ) (R : ℕ) (r : ZMod R)
    (N : ℕ) (hN : 0 < N) :
    progressionMean a R r N =
      prefixMean (progressionRestricted a R r) N / prefixMean (residueIndicator R r) N := by
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [prefixMean_residueIndicator]
  simp only [prefixMean, progressionRestricted, progressionMean, Finset.sum_filter]
  exact (div_div_div_cancel_right₀ hNC _ _).symm

/-- Paper: b:aut-primitive-means. An actual restricted prefix limit
gives the progression mean after dividing by the proved, nonzero limiting
count density. No positivity of early finite progression counts is assumed. -/
theorem progressionMean_tendsto_of_prefix (a : ℕ → ℂ) (R : ℕ) [NeZero R]
    (r : ZMod R) (c : ℂ)
    (hc : Tendsto (prefixMean (progressionRestricted a R r)) atTop (nhds c)) :
    Tendsto (progressionMean a R r) atTop (nhds (c / (R : ℂ)⁻¹)) := by
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne R)
  have hd : Tendsto (prefixMean (residueIndicator R r)) atTop (nhds (R : ℂ)⁻¹) := by
    simpa only [prefixMean_residueIndicator_fun] using tendsto_progression_density R r
  apply Filter.Tendsto.congr' ?_ (hc.div hd (inv_ne_zero hRC))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact (progressionMean_eq_prefix_ratio a R r N hN).symm

end
end GelfondSarnak.Automata
