import GelfondSarnak.LocalLaws.OstStatements
import GelfondSarnak.PisotNumeration.COstMain

/-!
# The cutoff `L` (Paragraph `cllt:o-limit`)

Paper, Appendix `pisot-laws.tex`, Paragraph `cllt:o-limit`: "Let `L` be the first index with
`q_L ≥ X^s`. Thus `q_L ≍ X^s`, `L ≍ log X`."

* `ostCutOrder_holds : OstCutOrderStatement`;
* the basic facts on `costcFirst` and the growth `2^{⌊j/2⌋} ≤ q_j ≤ (A+1)^j`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

theorem ost_exists_q_ge (hb : Bounded a A) (Y : ℝ) : ∃ h, Y ≤ (q a h : ℝ) :=
  ⟨⌈Y⌉₊, (Nat.le_ceil Y).trans (by exact_mod_cast cost_q_ge hb _)⟩

/-- `Y ≤ q_{h(Y)}` for the first index `h(Y)` with `Y ≤ q_h`. -/
theorem ost_le_q_first (hb : Bounded a A) (Y : ℝ) : Y ≤ (q a (costcFirst a Y) : ℝ) := by
  classical
  unfold costcFirst
  rw [dite_cond_eq_true (eq_true (ost_exists_q_ge hb Y))]
  exact Nat.find_spec (ost_exists_q_ge hb Y)

/-- `q_h < Y` below the first index. -/
theorem ost_q_lt_of_lt_first (hb : Bounded a A) {Y : ℝ} {h : ℕ} (hh : h < costcFirst a Y) :
    (q a h : ℝ) < Y := by
  classical
  unfold costcFirst at hh
  rw [dite_cond_eq_true (eq_true (ost_exists_q_ge hb Y))] at hh
  exact not_le.mp (Nat.find_min (ost_exists_q_ge hb Y) hh)

/-- The first index is minimal. -/
theorem ost_first_le (hb : Bounded a A) {Y : ℝ} {h : ℕ} (hh : Y ≤ (q a h : ℝ)) :
    costcFirst a Y ≤ h := by
  by_contra hlt
  have := ost_q_lt_of_lt_first hb (not_le.mp hlt)
  linarith

theorem ost_one_le_A (hb : Bounded a A) : 1 ≤ A := (hb.pos 1 le_rfl).trans (hb.le 1 le_rfl)

theorem ost_q_le_pow (hb : Bounded a A) : ∀ j, q a j ≤ (A + 1) ^ j
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ]
    calc q a (j + 1) ≤ (A + 1) * q a j := cost_q_succ_le hb j
      _ ≤ (A + 1) * (A + 1) ^ j := Nat.mul_le_mul_left _ (ost_q_le_pow hb j)
      _ = (A + 1) ^ j * (A + 1) := mul_comm _ _

theorem ost_pow_le_q (hb : Bounded a A) : ∀ j, 2 ^ (j / 2) ≤ q a j
  | 0 => by simp
  | 1 => by simpa using cost_q_pos hb 1
  | j + 2 => by
    have h := ost_pow_le_q hb j
    have h2 := cost_two_mul_q_le hb j
    rw [show (j + 2) / 2 = j / 2 + 1 by omega, pow_succ]
    omega

/-- Paper: `cllt:o-limit`. `q_L ≍ X^s`, `L ≍ log X`. -/
theorem ostCutOrder_holds : OstCutOrderStatement := by
  intro a A hb s hs
  have hA := ost_one_le_A hb
  have hlogA : 0 < Real.log ((A : ℝ) + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ A := by exact_mod_cast hA
    linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / Real.log ((A : ℝ) + 1), max ((A : ℝ) + 1) (2 * s / Real.log 2 + 2), 3,
    by positivity, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX
  have hXs : 1 ≤ X ^ s := one_le_pow₀ hX1
  set L := ostCut a s X with hLdef
  have hspec : X ^ s ≤ (q a L : ℝ) := ost_le_q_first hb (X ^ s)
  have hmax1 : (A : ℝ) + 1 ≤ max ((A : ℝ) + 1) (2 * s / Real.log 2 + 2) := le_max_left _ _
  have hmax2 : 2 * (s : ℝ) / Real.log 2 + 2 ≤ max ((A : ℝ) + 1) (2 * s / Real.log 2 + 2) :=
    le_max_right _ _
  refine ⟨hspec, ?_, ?_, ?_⟩
  · -- `q_L ≤ (A+1) X^s`
    obtain hL0 | ⟨L', hL'⟩ : L = 0 ∨ ∃ L', L = L' + 1 :=
      (Nat.eq_zero_or_pos L).imp id fun h => ⟨L - 1, by omega⟩
    · rw [hL0, q_zero, Nat.cast_one]
      calc (1 : ℝ) ≤ X ^ s := hXs
        _ ≤ ((A : ℝ) + 1) * X ^ s := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hmax1 (by positivity)
    · have hlt : (q a L' : ℝ) < X ^ s := ost_q_lt_of_lt_first hb (show L' < L by omega)
      have hle : (q a L : ℝ) ≤ ((A : ℝ) + 1) * q a L' := by
        have := cost_q_succ_le hb L'
        rw [← hL'] at this
        exact_mod_cast this
      calc (q a L : ℝ) ≤ ((A : ℝ) + 1) * q a L' := hle
        _ ≤ ((A : ℝ) + 1) * X ^ s := mul_le_mul_of_nonneg_left hlt.le (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hmax1 (by positivity)
  · -- `log X / log(A+1) ≤ L`
    have hq : (q a L : ℝ) ≤ ((A : ℝ) + 1) ^ L := by exact_mod_cast ost_q_le_pow hb L
    have h1 : Real.log (X ^ s) ≤ Real.log (((A : ℝ) + 1) ^ L) :=
      Real.log_le_log (by positivity) (hspec.trans hq)
    rw [Real.log_pow, Real.log_pow] at h1
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have h2 : Real.log X ≤ L * Real.log ((A : ℝ) + 1) := by nlinarith
    rw [one_div_mul_eq_div, div_le_iff₀ hlogA]
    exact h2
  · -- `L ≤ C log X`
    obtain hL0 | ⟨L', hL'⟩ : L = 0 ∨ ∃ L', L = L' + 1 :=
      (Nat.eq_zero_or_pos L).imp id fun h => ⟨L - 1, by omega⟩
    · rw [hL0, Nat.cast_zero]; positivity
    · have hlt : (q a (L - 1) : ℝ) < X ^ s :=
        ost_q_lt_of_lt_first hb (show L - 1 < L by omega)
      have hpow : ((2 : ℝ) ^ ((L - 1) / 2)) ≤ q a (L - 1) := by
        exact_mod_cast ost_pow_le_q hb (L - 1)
      have h1 : Real.log ((2 : ℝ) ^ ((L - 1) / 2)) < Real.log (X ^ s) :=
        Real.log_lt_log (by positivity) (hpow.trans_lt hlt)
      rw [Real.log_pow, Real.log_pow] at h1
      have hk : (L : ℝ) ≤ 2 * (((L - 1) / 2 : ℕ) : ℝ) + 2 := by
        have : L ≤ 2 * ((L - 1) / 2) + 2 := by omega
        exact_mod_cast this
      have h3 : (((L - 1) / 2 : ℕ) : ℝ) ≤ s * Real.log X / Real.log 2 := by
        rw [le_div_iff₀ hlog2]; linarith
      calc (L : ℝ) ≤ 2 * (s * Real.log X / Real.log 2) + 2 := by linarith
        _ ≤ (2 * s / Real.log 2 + 2) * Real.log X := by
          have : 2 * (s * Real.log X / Real.log 2) = 2 * s / Real.log 2 * Real.log X := by ring
          rw [this, add_mul]
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hmax2 (by linarith)

end GelfondSarnak.LocalLaws
