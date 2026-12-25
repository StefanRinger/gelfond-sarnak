import GelfondSarnak.Automata.GoodResetBlocks
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Rounded margins for the original simultaneous reset tests

The strict natural margin is the largest natural perturbation below the
prescribed positive real width. Its failure proportion costs exactly the
prescribed width, with no additional inverse-cut term. The high test and
all family-specific middle tests are combined on the original offset law.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- The largest natural number strictly smaller than a positive width. -/
def strictNaturalMargin (width : ℝ) : ℕ := ⌈width⌉₊ - 1

/-- Paper: b:finite-window. Every admissible natural perturbation is
covered by the rounded margin, including an integral real width. -/
theorem le_strictNaturalMargin {width : ℝ} {extra : ℕ}
    (hextra : (extra : ℝ) < width) : extra ≤ strictNaturalMargin width := by
  have hceil : extra < ⌈width⌉₊ := Nat.lt_ceil.mpr hextra
  unfold strictNaturalMargin
  omega

/-- Paper: b:finite-window. Rounding the strict protection margin
does not enlarge the original real boundary loss. -/
theorem strictNaturalMargin_lt {width : ℝ} (hwidth : 0 < width) :
    (strictNaturalMargin width : ℝ) < width := by
  have hceil : 0 < ⌈width⌉₊ := Nat.ceil_pos.mpr hwidth
  have hupper := Nat.ceil_lt_add_one hwidth.le
  unfold strictNaturalMargin
  rw [Nat.cast_sub (by omega : 1 ≤ ⌈width⌉₊), Nat.cast_one]
  linarith

/-- Paper: b:finite-window. The actual fraction of excluded lower
residues is bounded by the chosen relative margin itself. -/
theorem strictNaturalMargin_div_le (cut : ℕ) (hcut : 0 < cut)
    (width : ℝ) (hwidth : 0 < width) :
    (strictNaturalMargin (width * (cut : ℝ)) : ℝ) / (cut : ℝ) ≤ width := by
  have hcutR : (0 : ℝ) < cut := by exact_mod_cast hcut
  apply (div_le_iff₀ hcutR).mpr
  exact (strictNaturalMargin_lt (mul_pos hwidth hcutR)).le

/-- One actual translated base-power reset segment, with the original
strict margin rounded only after its real width has been fixed. -/
def powerOriginalResetTest (q b L cutExponent : ℕ) (hq : 0 < q)
    (hsize : L + cutExponent ≤ b) (shift : ℕ) (width : ℝ) :
    OriginalResetTest (q ^ b) q L where
  cut := q ^ cutExponent
  cut_pos := pow_pos hq cutExponent
  segment_dvd := by
    refine ⟨q ^ (b - (L + cutExponent)), ?_⟩
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hsize]
  shift := shift
  margin := strictNaturalMargin (width * (q ^ cutExponent : ℕ))

/-- Paper: b:finite-window. Each actual high or middle segment has
failure fraction at most its reset probability plus its original width. -/
theorem powerOriginalResetTest_failure_fraction {q b L r cutExponent : ℕ}
    (hq : 0 < q) (hsize : L + cutExponent ≤ b) (shift : ℕ)
    (width : ℝ) (hwidth : 0 < width) (z : DigitBlock q r) :
    (((Finset.univ.filter fun d : Fin (q ^ b) =>
      ¬ (powerOriginalResetTest q b L cutExponent hq hsize shift width).Good hq z d).card : ℝ) /
        (q ^ b : ℕ)) ≤ resetProbability q r L + width := by
  have h := (powerOriginalResetTest q b L cutExponent hq hsize shift width).failure_fraction
    (pow_pos hq b) hq z
  exact h.trans (add_le_add le_rfl
    (strictNaturalMargin_div_le (q ^ cutExponent) (pow_pos hq cutExponent) width hwidth))

/-- Paper: b:finite-window. One successful original test protects
all actual integer additions strictly below the prescribed real width. -/
theorem powerOriginalResetTest_protects {q b L r cutExponent : ℕ}
    (hq : 0 < q) (hsize : L + cutExponent ≤ b) (shift : ℕ)
    (width : ℝ) (z : DigitBlock q r) (d : Fin (q ^ b))
    (hgood : (powerOriginalResetTest q b L cutExponent hq hsize shift width).Good hq z d)
    (extra : ℕ) (hextra : (extra : ℝ) < width * (q ^ cutExponent : ℕ)) :
    (d.val + shift) % q ^ cutExponent + extra < q ^ cutExponent := by
  exact (powerOriginalResetTest q b L cutExponent hq hsize shift width).margin_on_good
    hq z d hgood extra (le_strictNaturalMargin hextra)

/-- The high test and exactly one middle test for each control family.
Progression indices and cube vertices do not create extra tests. -/
def originalControlTests {C : Type*} (q b L : ℕ) (hq : 0 < q) (hL : L ≤ b)
    (cutExponent band : C → ℕ) (hsize : ∀ c, L + cutExponent c ≤ b)
    (delta : ℝ) : Option C → OriginalResetTest (q ^ b) q L
  | none => powerOriginalResetTest q b L (b - L) hq (by omega) 0 delta
  | some c => powerOriginalResetTest q b L (cutExponent c) hq (hsize c) (band c) (2 * delta)

/-- Paper: b:finite-window. The full original exceptional set costs
one high reset and boundary test and one middle test per family. No
independence between tests, vertices, or families is used. -/
theorem originalControlTests_failure_fraction {C : Type*} [Fintype C]
    {q b L r : ℕ} (hq : 0 < q) (hL : L ≤ b)
    (cutExponent band : C → ℕ) (hsize : ∀ c, L + cutExponent c ≤ b)
    (delta : ℝ) (hdelta : 0 < delta) (z : DigitBlock q r)
    (hreset : resetProbability q r L ≤ delta) :
    ((originalResetBadSet
      (originalControlTests q b L hq hL cutExponent band hsize delta) hq z).card : ℝ) /
        (q ^ b : ℕ) ≤ (2 + 3 * (Fintype.card C : ℝ)) * delta := by
  let tests := originalControlTests q b L hq hL cutExponent band hsize delta
  have hwidth : ∀ c : Option C,
      ((tests c).margin : ℝ) / ((tests c).cut : ℝ) ≤
        (match c with | none => delta | some _ => 2 * delta) := by
    intro c
    cases c with
    | none =>
        exact strictNaturalMargin_div_le (q ^ (b - L)) (pow_pos hq _) delta hdelta
    | some c =>
        exact strictNaturalMargin_div_le (q ^ cutExponent c) (pow_pos hq _)
          (2 * delta) (by linarith)
  have hsum :
      (∑ c : Option C, (resetProbability q r L + ((tests c).margin : ℝ) / ((tests c).cut : ℝ))) ≤
        (2 + 3 * (Fintype.card C : ℝ)) * delta := by
    calc
      _ ≤ ∑ c : Option C,
          (delta + (match c with | none => delta | some _ => 2 * delta)) :=
        Finset.sum_le_sum fun c _ => add_le_add hreset (hwidth c)
      _ = _ := by
        rw [Fintype.sum_option]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  exact (originalResetBadSet_fraction tests (pow_pos hq b) hq z).trans hsum

/-- The paper's small parameter, fixed before the reset length, the
padding length, and the common block length. -/
def automataControlDelta (s families : ℕ) : ℝ :=
  1 / (100 * (s : ℝ) * ((families : ℝ) + 1))

/-- Paper: b:finite-window. The prescribed parameter is positive. -/
theorem automataControlDelta_pos {s : ℕ} (hs : 0 < s) (families : ℕ) :
    0 < automataControlDelta s families := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  unfold automataControlDelta
  positivity

/-- Paper: b:finite-window. The full union loss fits the original
one-offset exponential-moment budget, even for an empty family set. -/
theorem automataControlDelta_budget {s : ℕ} (hs : 0 < s) (families : ℕ) :
    (2 + 3 * (families : ℝ)) * automataControlDelta s families ≤
      1 / (8 * (s : ℝ)) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hfamilies : (0 : ℝ) ≤ families := Nat.cast_nonneg families
  unfold automataControlDelta
  have hden : 0 < 100 * (s : ℝ) * ((families : ℝ) + 1) := by positivity
  have hright : 0 < 8 * (s : ℝ) := by positivity
  rw [mul_one_div, div_le_div_iff₀ hden hright]
  nlinarith [mul_nonneg hsR.le hfamilies]

/-- Paper: b:finite-window. A common block with its actual original
high and middle tests satisfies the exact failure hypothesis required
by the single-offset exponential moment theorem. -/
theorem originalControlTests_moment_budget {C : Type*} [Fintype C]
    {q b L r s : ℕ} (hq : 0 < q) (hL : L ≤ b) (hs : 0 < s)
    (cutExponent band : C → ℕ) (hsize : ∀ c, L + cutExponent c ≤ b)
    (z : DigitBlock q r)
    (hreset : resetProbability q r L ≤ automataControlDelta s (Fintype.card C)) :
    ((originalResetBadSet (originalControlTests q b L hq hL cutExponent band hsize
      (automataControlDelta s (Fintype.card C))) hq z).card : ℝ) / (q ^ b : ℕ) ≤
        1 / (8 * (s : ℝ)) :=
  (originalControlTests_failure_fraction hq hL cutExponent band hsize
    (automataControlDelta s (Fintype.card C)) (automataControlDelta_pos hs _) z hreset).trans
      (automataControlDelta_budget hs _)

end
end GelfondSarnak.Automata
