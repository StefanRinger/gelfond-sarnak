import GelfondSarnak.PisotNumeration.CLowOrdLaw
import GelfondSarnak.PisotNumeration.CSepParams
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The numeric base of the lower elimination

Paper, c:pisot-lower-elimination (proof): "Put `M = ⌊Q^{F_2/2}⌋`." All error terms of the
proof are powers of `Q = β^W` times fixed constants and powers of `W`; this file collects the
elementary facts used to compare them.

* `clowFDirac`, `clowFLaw`: the direction law of a slot, with a fallback when the weight
  vanishes (never used under the tests);
* `clowF_absorb`: `C W^k ≤ Q^s` for large `W`;
* `clowF_exps`: the sizes of the fixed exponents `A_1, B_1, F_1, F_2`;
* `clowFm`: `M = ⌊Q^{F_2/2}⌋ + 1` and its bounds; bounds for `T = ⌈Q^{F_2}⌉`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot Filter Topology

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### The direction laws -/

/-- The point law at `0`. -/
def clowFDirac (m : ℕ) : FiniteLaw (Fin (m + 1)) where
  weight i := if i = 0 then 1 else 0
  nonneg i := by split_ifs <;> norm_num
  total := by simp

/-- The Fejér-power law of a slot on `[M]`, `M = m + 1` (the point law if the weight vanishes). -/
def clowFLaw {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (D r : ℕ) (k : I → Fin n → ℤ)
    (α : Fin n → ℝ) (m : ℕ) : FiniteLaw (Fin (m + 1)) :=
  if h : 0 < clowZ D r k α (m + 1) then clowLaw D r k α (m + 1) h else clowFDirac m

theorem clowFLaw_eq {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (D r : ℕ) (k : I → Fin n → ℤ)
    (α : Fin n → ℝ) (m : ℕ) (h : 0 < clowZ D r k α (m + 1)) :
    clowFLaw D r k α m = clowLaw D r k α (m + 1) h := dite_eq_left_of_eq_true (eq_true h)

/-! ### Absorption of constants and powers of `W` -/

theorem clowF_pow_rpow (hβ : 1 < β) (W : ℕ) (s : ℝ) :
    ((β : ℝ) ^ W) ^ s = (β ^ s) ^ W := by
  have hβ0 : 0 ≤ β := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hβ0, ← Real.rpow_mul hβ0,
    mul_comm]

/-- `C W^k ≤ Q^s` for large `W`. -/
theorem clowF_absorb (hβ : 1 < β) (C : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → C * (W : ℝ) ^ k ≤ ((β : ℝ) ^ W) ^ s := by
  set r := β ^ s with hr
  have hr1 : 1 < r := Real.one_lt_rpow hβ hs
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k hr1
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (|C| + 1) by positivity))
  obtain ⟨W₀, hW₀⟩ := eventually_atTop.1 hev
  refine ⟨W₀, fun W hW => ?_⟩
  have h1 := hW₀ W hW
  have hrW : 0 < r ^ W := pow_pos (by linarith) _
  rw [clowF_pow_rpow hβ, ← hr]
  rw [div_lt_iff₀ hrW] at h1
  have hk : (0 : ℝ) ≤ (W : ℝ) ^ k := by positivity
  have h2 : (|C| + 1) * (W : ℝ) ^ k < r ^ W := by
    have := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < |C| + 1 by positivity)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
    exact this
  calc C * (W : ℝ) ^ k ≤ |C| * (W : ℝ) ^ k := mul_le_mul_of_nonneg_right (le_abs_self C) hk
    _ ≤ (|C| + 1) * (W : ℝ) ^ k := by nlinarith
    _ ≤ r ^ W := h2.le

/-- A constant is absorbed by any positive power of `Q`. -/
theorem clowF_absorb_const (hβ : 1 < β) (C : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → C ≤ ((β : ℝ) ^ W) ^ s := by
  obtain ⟨W₀, h⟩ := clowF_absorb hβ C 0 hs
  exact ⟨W₀, fun W hW => by simpa using h W hW⟩

theorem clowF_Q_ge_one (hβ : 1 < β) (W : ℕ) : (1 : ℝ) ≤ (β : ℝ) ^ W := one_le_pow₀ hβ.le

theorem clowF_Q_pos (hβ : 1 < β) (W : ℕ) : (0 : ℝ) < (β : ℝ) ^ W := pow_pos (by linarith) _

theorem clowF_rpow_mono {Q a b : ℝ} (hQ : 1 ≤ Q) (h : a ≤ b) : Q ^ a ≤ Q ^ b :=
  Real.rpow_le_rpow_of_exponent_le hQ h

theorem clowF_rpow_mul {Q : ℝ} (hQ : 0 < Q) (a b : ℝ) : Q ^ a * Q ^ b = Q ^ (a + b) :=
  (Real.rpow_add hQ a b).symm

/-- `β^j = Q^{j/W}`-type comparison: `β^j ≤ Q^s` when `j ≤ s W`. -/
theorem clowF_beta_pow_le (hβ : 1 < β) {j W : ℕ} {s : ℝ} (h : (j : ℝ) ≤ s * W) :
    (β : ℝ) ^ j ≤ ((β : ℝ) ^ W) ^ s := by
  rw [clowF_pow_rpow hβ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hβ.le h

/-- `Q^s ≤ β^j` when `s W ≤ j`. -/
theorem clowF_rpow_le_beta_pow (hβ : 1 < β) {j W : ℕ} {s : ℝ} (h : s * W ≤ (j : ℝ)) :
    ((β : ℝ) ^ W) ^ s ≤ (β : ℝ) ^ j := by
  rw [clowF_pow_rpow hβ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hβ.le h

/-! ### The fixed exponents -/

/-- The sizes of the fixed exponents. -/
theorem clowF_exps (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    (10 : ℝ) ^ 5 * ((dimP β : ℝ) + 1) ^ 2 ≤ csampA1 β ∧
      (csampB1 β : ℝ) = 100 * ((dimP β : ℝ) + 1) * csampA1 β ∧
      (csampF1 β : ℝ) = 10 ^ 4 * ((dimP β : ℝ) + 1) * csampB1 β ∧
      (csampF2 β : ℝ) = 10 ^ 4 * ((dimP β : ℝ) + 1) * csampF1 β ∧
      0 < csampEtaStar β ∧ csampEtaStar β ≤ 1 / 100 ∧ (2 : ℝ) ≤ dimP β := by
  have hA := (csep_A1_ge hP hd).2
  have hη := csep_etaStar_pos hP hd
  have hdη := csep_d_etaStar_le hP hd
  have hd2 : (2 : ℝ) ≤ dimP β := by exact_mod_cast hd
  refine ⟨hA, ?_, ?_, ?_, hη, ?_, hd2⟩
  · unfold csampB1; push_cast; ring
  · unfold csampF1; push_cast; ring
  · unfold csampF2; push_cast; ring
  · nlinarith

/-! ### The number of draws and the length -/

/-- `m = ⌊Q^{F_2/2}⌋`; the draws live on `[M]`, `M = m + 1`. -/
def clowFm (β : ℝ) [Fact (IsIntegral ℤ β)] (W : ℕ) : ℕ :=
  ⌊((β : ℝ) ^ W) ^ ((csampF2 β : ℝ) / 2)⌋₊

theorem clowFm_bounds (hβ : 1 < β) (W : ℕ) :
    ((β : ℝ) ^ W) ^ ((csampF2 β : ℝ) / 2) ≤ (clowFm β W : ℝ) + 1 ∧
      (clowFm β W : ℝ) + 1 ≤ 2 * ((β : ℝ) ^ W) ^ ((csampF2 β : ℝ) / 2) := by
  have hQ := clowF_Q_ge_one hβ W
  have h1 : (1 : ℝ) ≤ ((β : ℝ) ^ W) ^ ((csampF2 β : ℝ) / 2) :=
    Real.one_le_rpow hQ (by positivity)
  have h2 := Nat.floor_le (show 0 ≤ ((β : ℝ) ^ W) ^ ((csampF2 β : ℝ) / 2) by linarith)
  have h3 := Nat.lt_floor_add_one (((β : ℝ) ^ W) ^ ((csampF2 β : ℝ) / 2))
  unfold clowFm
  constructor <;> linarith

theorem clowF_T_bounds (hβ : 1 < β) (ε N : ℝ) :
    csampQ β ε N ^ (csampF2 β : ℝ) ≤ (csampT β ε N : ℝ) ∧
      (csampT β ε N : ℝ) ≤ 2 * csampQ β ε N ^ (csampF2 β : ℝ) := by
  have hQ : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  have h1 : (1 : ℝ) ≤ csampQ β ε N ^ (csampF2 β : ℝ) := Real.one_le_rpow hQ (by positivity)
  unfold csampT
  rw [← Real.rpow_natCast]
  have h2 := Nat.le_ceil (csampQ β ε N ^ (csampF2 β : ℝ))
  have h3 := Nat.ceil_lt_add_one (show 0 ≤ csampQ β ε N ^ (csampF2 β : ℝ) by linarith)
  constructor <;> linarith

end GelfondSarnak.PisotNumeration
