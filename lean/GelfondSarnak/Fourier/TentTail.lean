module

public import GelfondSarnak.Fourier.TentSeries

@[expose] public section

/-! # Uniform quadratic-tail bounds for tent Fourier truncations -/

set_option autoImplicit false
noncomputable section
open Complex MeasureTheory
open scoped BigOperators

namespace GelfondSarnak.Fourier

/-- Paper: Fourier tools. The Fourier coefficients are even. -/
theorem tentCoefficient_neg (r : ℝ) (n : ℤ) :
    tentCoefficient r (-n) = tentCoefficient r n := by
  simp [tentCoefficient, mul_neg, neg_mul, Real.sin_neg]

/-- Paper: Fourier tools. A positive-frequency tail has mass at most `1/(rH)`. -/
theorem sum_positive_tent_tail {r : ℝ} (hr : 0 < r) (H N : ℕ) (hH : 1 ≤ H) :
    (∑ n ∈ Finset.Ioc H N, tentCoefficient r (n : ℤ)) ≤ 1 / (r * H) := by
  have hHreal : (0 : ℝ) < H := by exact_mod_cast hH
  by_cases hHN : H ≤ N
  · calc
      _ ≤ ∑ n ∈ Finset.Ioc H N, 1 / (r * (n : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro n hn
        convert tentCoefficient_le_inv_sq hr (n : ℤ) (by exact_mod_cast
          (show n ≠ 0 by have := Finset.mem_Ioc.mp hn; omega)) using 1
      _ = (1 / r) * ∑ n ∈ Finset.Ioc H N, ((n : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ ≤ (1 / r) * ((H : ℝ)⁻¹ - (N : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (by omega : H ≠ 0) hHN) (by positivity)
      _ ≤ (1 / r) * (H : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg N))) (by positivity)
      _ = _ := by ring
  · have hEmpty : Finset.Ioc H N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hEmpty, Finset.sum_empty]
    positivity

/-- Paper: Fourier tools. Every finite symmetric-cutoff tail has
coefficient mass at most `2/(rH)`. -/
theorem sum_tent_tail_le {r : ℝ} (hr : 0 < r) (H : ℕ) (hH : 1 ≤ H)
    (S : Finset ℤ) (hS : ∀ n ∈ S, H < n.natAbs) :
    (∑ n ∈ S, tentCoefficient r n) ≤ 2 / (r * H) := by
  classical
  let N := S.sup Int.natAbs
  let P := (Finset.Ioc H N).image (fun n : ℕ => (n : ℤ))
  let M := (Finset.Ioc H N).image (fun n : ℕ => -(n : ℤ))
  have hsub : S ⊆ P ∪ M := by
    intro n hn
    have hb : n.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hn
    have ha : n.natAbs ∈ Finset.Ioc H N := Finset.mem_Ioc.mpr ⟨hS n hn, hb⟩
    rcases le_total 0 n with hpos | hneg
    · apply Finset.mem_union.mpr; left
      exact Finset.mem_image.mpr ⟨n.natAbs, ha, by rw [Int.natCast_natAbs, abs_of_nonneg hpos]⟩
    · apply Finset.mem_union.mpr; right
      refine Finset.mem_image.mpr ⟨n.natAbs, ha, ?_⟩
      rw [Int.natCast_natAbs, abs_of_nonpos hneg, neg_neg]
  have hp : (∑ n ∈ P, tentCoefficient r n) ≤ 1 / (r * H) := by
    dsimp [P]
    rw [Finset.sum_image (g := fun n : ℕ => (n : ℤ)) (by
      intro a _ b _ hab
      change (a : ℤ) = (b : ℤ) at hab
      exact_mod_cast hab)]
    exact sum_positive_tent_tail hr H N hH
  have hm : (∑ n ∈ M, tentCoefficient r n) ≤ 1 / (r * H) := by
    dsimp [M]
    rw [Finset.sum_image (g := fun n : ℕ => -(n : ℤ)) (by
      intro a _ b _ hab
      have h := neg_injective hab
      exact_mod_cast h)]
    simp_rw [tentCoefficient_neg]
    exact sum_positive_tent_tail hr H N hH
  have hdis : Disjoint P M := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hm
    have ha' := (Finset.mem_Ioc.mp ha).1
    have hb' := (Finset.mem_Ioc.mp hb).1
    omega
  calc
    _ ≤ ∑ n ∈ P ∪ M, tentCoefficient r n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => tentCoefficient_nonneg hr n)
    _ = (∑ n ∈ P, tentCoefficient r n) + ∑ n ∈ M, tentCoefficient r n := Finset.sum_union hdis
    _ ≤ 1 / (r * H) + 1 / (r * H) := add_le_add hp hm
    _ = _ := by ring

/-- Paper: Fourier tools, b:sp-lowerdraw. The exact finite truncation. -/
def tentPolynomial (r : ℝ) (H : ℕ) (x : UnitAddCircle) : ℂ :=
  ∑ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (tentCoefficient r n : ℂ) * fourier n x

/-- Paper: Fourier tools. The omitted nonnegative coefficient mass. -/
theorem tsum_tent_tail_le {r : ℝ} (hr : 0 < r) (H : ℕ) (hH : 1 ≤ H) :
    (∑' n : {n : ℤ // n ∉ Finset.Icc (-(H : ℤ)) (H : ℤ)},
      tentCoefficient r n.val) ≤ 2 / (r * H) := by
  apply Real.tsum_le_of_sum_le (f := fun n : {n : ℤ // n ∉ Finset.Icc (-(H : ℤ)) (H : ℤ)} => tentCoefficient r n.val) (fun n => tentCoefficient_nonneg hr n.val)
  intro S
  let T : Finset ℤ := S.image Subtype.val
  have heq : (∑ n ∈ S, tentCoefficient r n.val) = ∑ n ∈ T, tentCoefficient r n := by
    dsimp [T]
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
  rw [heq]
  apply sum_tent_tail_le hr H hH T
  intro n hn
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
  have hout := a.property
  simp only [Finset.mem_Icc, not_and_or, not_le] at hout
  have habs : (H : ℤ) < |a.val| := by
    rcases hout with h | h
    · exact lt_of_lt_of_le (by omega : (H : ℤ) < -a.val) (neg_le_abs _)
    · exact h.trans_le (le_abs_self _)
  rw [← Int.natCast_natAbs] at habs
  exact_mod_cast habs

/-- Paper: Fourier tools, b:sp-lowerdraw.
The actual tent is uniformly approximated with the explicit error `2/(rH)`. -/
theorem norm_circleTent_sub_polynomial {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (H : ℕ) (hH : 1 ≤ H) (x : UnitAddCircle) :
    ‖(circleTent r x : ℂ) - tentPolynomial r H x‖ ≤ 2 / (r * H) := by
  let f : ℤ → ℂ := fun n => (tentCoefficient r n : ℂ) * fourier n x
  have hfn : Summable (fun n : ℤ => ‖f n‖) := by
    simpa only [f, norm_tent_fourier_term hr] using summable_tentCoefficient hr
  have hs := hfn.of_norm.sum_add_tsum_subtype_compl (Finset.Icc (-(H : ℤ)) (H : ℤ))
  rw [(hasSum_circleTent hr hrhalf x).tsum_eq] at hs
  change tentPolynomial r H x + _ = (circleTent r x : ℂ) at hs
  rw [← hs, add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm (hfn.subtype _)).trans
  simpa only [f, norm_tent_fourier_term hr] using tsum_tent_tail_le hr H hH

end GelfondSarnak.Fourier
