import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Disjoint reset trials

The exact finite calculation behind the reset probability does not require
independence between different automata or different cube vertices. It counts
disjoint trials for one fixed word. Later union bounds can therefore be used
without introducing a conditional offset law.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

open scoped BigOperators Topology
open Filter

/-- A word of a prescribed length, with digits indexed in reading order. -/
abbrev DigitBlock (q r : ℕ) := Fin r → Fin q

/-- Missing a fixed reset in each of the disjoint complete blocks. -/
def MissesAtCuts {q r : ℕ} (z : DigitBlock q r) (m : ℕ)
    (blocks : Fin m → DigitBlock q r) : Prop :=
  ∀ j, blocks j ≠ z

instance {q r : ℕ} (z : DigitBlock q r) (m : ℕ) :
    DecidablePred (MissesAtCuts z m) :=
  fun blocks => inferInstanceAs (Decidable (∀ j, blocks j ≠ z))

/-- Paper: thm:automatic-prime. Avoiding blocks are independent
coordinates in the complement of the singleton containing the reset word. -/
def avoidingBlocksEquiv {q r : ℕ} (z : DigitBlock q r) (m : ℕ) :
    {blocks : Fin m → DigitBlock q r // MissesAtCuts z m blocks} ≃
      (Fin m → {w : DigitBlock q r // w ≠ z}) where
  toFun blocks j := ⟨blocks.1 j, blocks.2 j⟩
  invFun blocks := ⟨fun j => (blocks j).1, fun j => (blocks j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Paper: thm:automatic-prime. A length-`r` word has exactly
`q ^ r` possible digit strings, including strings with high zero padding. -/
theorem card_digitBlock (q r : ℕ) :
    Fintype.card (DigitBlock q r) = q ^ r := by
  simp [DigitBlock, Fintype.card_pi_const]

/-- Paper: thm:automatic-prime. There is exactly one excluded reset
word, including the degenerate empty-word case. -/
theorem card_nonreset_block {q r : ℕ} (z : DigitBlock q r) :
    Fintype.card {w : DigitBlock q r // w ≠ z} = q ^ r - 1 := by
  classical
  rw [Fintype.card_subtype_compl]
  simp [card_digitBlock]

/-- Paper: thm:automatic-prime. Exact counting of `m` failed disjoint
trials; this is a finite cardinal identity rather than a probabilistic input. -/
theorem card_avoiding_blocks {q r : ℕ} (z : DigitBlock q r) (m : ℕ) :
    Fintype.card {blocks : Fin m → DigitBlock q r // MissesAtCuts z m blocks} =
      (q ^ r - 1) ^ m := by
  classical
  rw [Fintype.card_congr (avoidingBlocksEquiv z m), Fintype.card_pi_const,
    card_nonreset_block]

/-- Paper: thm:automatic-prime. The reset-error bound for a word of
length `L`, after discarding its incomplete final trial. -/
noncomputable def resetProbability (q r L : ℕ) : ℝ :=
  (1 - ((q : ℝ) ^ r)⁻¹) ^ (L / r)

/-- Paper: thm:automatic-prime. Every block has positive size. -/
theorem block_card_pos {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    0 < (q : ℝ) ^ r := by
  exact pow_pos (by exact_mod_cast hq) r

/-- Paper: thm:automatic-prime. The probability of failure in one
trial lies in the half-open unit interval. -/
theorem reset_failure_mem_Ico {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    0 ≤ 1 - ((q : ℝ) ^ r)⁻¹ ∧ 1 - ((q : ℝ) ^ r)⁻¹ < 1 := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpow : (1 : ℝ) ≤ (q : ℝ) ^ r := one_le_pow₀ hqR
  have hpos := block_card_pos hq r
  constructor
  · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hpow)
  · have := inv_pos.mpr hpos
    linarith

/-- Paper: thm:automatic-prime. The reset probability is nonnegative. -/
theorem resetProbability_nonneg {q : ℕ} (hq : 1 ≤ q) (r L : ℕ) :
    0 ≤ resetProbability q r L := by
  exact pow_nonneg (reset_failure_mem_Ico hq r).1 _

/-- Paper: thm:automatic-prime. The reset probability is at most one. -/
theorem resetProbability_le_one {q : ℕ} (hq : 1 ≤ q) (r L : ℕ) :
    resetProbability q r L ≤ 1 := by
  exact pow_le_one₀ (reset_failure_mem_Ico hq r).1
    (reset_failure_mem_Ico hq r).2.le

/-- Paper: thm:automatic-prime. The number of complete trials tends
to infinity for every fixed positive reset length. -/
theorem tendsto_number_of_reset_trials {r : ℕ} (hr : 0 < r) :
    Tendsto (fun L : ℕ => L / r) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  exact eventually_atTop.2 ⟨b * r, fun L hL =>
    (Nat.le_div_iff_mul_le hr).2 hL⟩

/-- Paper: thm:automatic-prime. The actual error bound tends to zero;
no analytic input and no assumption on joint offset distributions is used. -/
theorem resetProbability_tendsto_zero {q r : ℕ} (hq : 1 ≤ q) (hr : 0 < r) :
    Tendsto (resetProbability q r) atTop (𝓝 0) := by
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one
    (reset_failure_mem_Ico hq r).1 (reset_failure_mem_Ico hq r).2).comp
      (tendsto_number_of_reset_trials hr)

end GelfondSarnak.Automata
