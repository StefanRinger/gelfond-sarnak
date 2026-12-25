module

public import GelfondSarnak.Local.StabilityAverage
public import GelfondSarnak.Differencing.UniformDraws
public import GelfondSarnak.Drawing.Lower.Scales

@[expose] public section

/-! # The actual grid tolerances and enlarged ranges in lower elimination -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- The tolerance prescribed for a foreign digit grid. -/
def lowerGridTolerance (Q R : ℕ) (σ : ℝ) : ℝ := max ((R : ℝ) * σ / Q) (1 / (R : ℝ))

/-- Paper: lower elimination in b:local-window.
The exact max-tolerance satisfies all stability requirements on its own grid. -/
theorem lowerGridTolerance_bounds {Q R : ℕ} (hR : 0 < R) (hRQ : R ≤ Q)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσone : σ ≤ 1) :
    1 / (R : ℝ) ≤ lowerGridTolerance Q R σ ∧
    lowerGridTolerance Q R σ ≤ 1 ∧ σ / (Q : ℝ) ≤ lowerGridTolerance Q R σ / R := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hQr : (0 : ℝ) < Q := by exact_mod_cast (hR.trans_le hRQ)
  have hRQ' : (R : ℝ) ≤ Q := by exact_mod_cast hRQ
  refine ⟨le_max_right _ _, max_le ?_ ?_, ?_⟩
  · apply (div_le_one hQr).2
    calc
      (R : ℝ) * σ ≤ R * 1 := mul_le_mul_of_nonneg_left hσone hRr.le
      _ ≤ Q := by simpa using hRQ'
  · exact (one_div_le_one_div_of_le zero_lt_one (by exact_mod_cast hR)).trans_eq (one_div_one)
  · apply (le_div_iff₀ hRr).2
    have h := le_max_left ((R : ℝ) * σ / Q) (1 / (R : ℝ))
    dsimp only [lowerGridTolerance]
    convert h using 1 <;> ring

/-- Paper: lower elimination in b:local-window.
Comparable radices keep the exact grid tolerance within a fixed multiple
of the smoothing parameter, uniformly in the digit weights. -/
theorem lowerGridTolerance_le {Q R : ℕ} (hR : 0 < R) (hRQ : R ≤ Q)
    {σ C : ℝ} (hσ : 1 / (Q : ℝ) ≤ σ) (hC : 1 ≤ C) (hcomp : (Q : ℝ) ≤ C * R) :
    lowerGridTolerance Q R σ ≤ C * σ := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hQr : (0 : ℝ) < Q := by exact_mod_cast (hR.trans_le hRQ)
  have hσnonneg : 0 ≤ σ := (by positivity : 0 ≤ 1 / (Q : ℝ)).trans hσ
  have hRQ' : (R : ℝ) ≤ Q := by exact_mod_cast hRQ
  apply max_le
  · have hleft : (R : ℝ) * σ / Q ≤ σ := (div_le_iff₀ hQr).2 (by nlinarith)
    exact hleft.trans (by nlinarith)
  · apply (div_le_iff₀ hRr).2
    have hbase := (div_le_iff₀ hQr).mp hσ
    have hcomp' := mul_le_mul_of_nonneg_right hcomp hσnonneg
    nlinarith

/-- The same residual bound works on every smaller digit grid. -/
theorem inverse_tenth_power_mono {Q R : ℕ} (hR : 0 < R) (hRQ : R ≤ Q) :
    1 / (Q : ℝ) ^ 10 ≤ 1 / (R : ℝ) ^ 10 := by
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (Nat.cast_nonneg R) (by exact_mod_cast hRQ) 10

theorem drawVector_abs_le {B a : ℕ} (t : DrawSamples B a) (i : Fin a) :
    |(drawVector t i : ℝ)| ≤ B := by
  have h := drawVector_natAbs_le t i
  have hr : ((drawVector t i).natAbs : ℝ) ≤ B := by exact_mod_cast h
  simpa only [Nat.cast_natAbs, Int.cast_abs] using hr

/-- Every partial cube translation stays in the original enlarged range. -/
theorem drawVector_subset_abs_le {B a : ℕ} (t : DrawSamples B a) (ω : Finset (Fin a)) :
    |((∑ i ∈ ω, drawVector t i : ℤ) : ℝ)| ≤ (a : ℝ) * B := by
  rw [Int.cast_sum]
  calc
    _ ≤ ∑ i ∈ ω, |(drawVector t i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ ω, (B : ℝ) := Finset.sum_le_sum (fun i _ => drawVector_abs_le t i)
    _ = (ω.card : ℝ) * B := by simp
    _ ≤ (a : ℝ) * B := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show ω.card ≤ a by simpa using Finset.card_le_card (Finset.subset_univ ω)))
      (Nat.cast_nonneg B)

/-- Paper: lower elimination in b:local-window.
The real interval needed by stability is contained in the original
threefold interval even after every other cube translation is fixed. -/
theorem enlarged_stability_range {a B L : ℕ} (hsize : (a + 1) * B ≤ L)
    {r y : ℝ} (hr : |r| ≤ (a : ℝ) * B)
    (hy : y ∈ Set.Icc (-(B : ℝ) + r) ((L : ℝ) + B + r)) : |y| ≤ 3 * L := by
  have hsize' : ((a : ℝ) + 1) * B ≤ L := by exact_mod_cast hsize
  have hr' := abs_le.mp hr
  exact abs_le.mpr ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩

end GelfondSarnak.Local
