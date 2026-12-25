module

public import GelfondSarnak.Stability.Approximation
public import GelfondSarnak.Stability.Crossings
public import GelfondSarnak.Inverse.Packing

@[expose] public section

/-! # Counting rational grid points near digit boundaries -/

noncomputable section

namespace GelfondSarnak.Stability

open Classical
open scoped BigOperators

/-- Paper: `a:grid-stability`, distinct points of a reduced rational grid have circle separation at
least the reciprocal denominator. -/
theorem rational_grid_circle_separated (α : ℚ) {r t : ℕ}
    (hr : r < α.den) (ht : t < α.den) (hne : r ≠ t) :
    1 / (α.den : ℝ) ≤ circleNorm ((α : ℝ) * ((r : ℝ) - t)) := by
  by_contra h
  have hlt : circleNorm (((α.num * ((r : ℤ) - t) : ℤ) : ℝ) / α.den) < 1 / (α.den : ℝ) := by
    convert lt_of_not_ge h using 1
    congr 1
    rw [Rat.cast_def]
    push_cast
    ring
  have hd := denominator_dvd_of_circleNorm_lt α.den_pos (α.num * ((r : ℤ) - t)) hlt
  have hdiv : (α.den : ℤ) ∣ (r : ℤ) - t := α.isCoprime_num_den.symm.dvd_of_dvd_mul_left hd
  have hsmall : ((r : ℤ) - t).natAbs < (α.den : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    have hbounds : -(α.den : ℤ) < (r : ℤ) - t ∧ (r : ℤ) - t < α.den := by omega
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]
    exact abs_lt.2 hbounds
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hsmall
  apply hne
  exact_mod_cast sub_eq_zero.1 hzero

/-- Paper: `a:grid-stability`, canonical real lifts of the rational grid retain the required
separation. -/
theorem rational_grid_fract_separated (α : ℚ) {r t : ℕ}
    (hr : r < α.den) (ht : t < α.den) (hne : r ≠ t) :
    1 / (α.den : ℝ) ≤ |Int.fract ((α : ℝ) * (r : ℝ)) - Int.fract ((α : ℝ) * t)| := by
  have hnorm : circleNorm (Int.fract ((α : ℝ) * (r : ℝ)) - Int.fract ((α : ℝ) * t)) =
      circleNorm ((α : ℝ) * ((r : ℝ) - t)) := by
    simp only [circleNorm, AddCircle.coe_sub, AddCircle.coe_fract, mul_sub]
  exact (rational_grid_circle_separated α hr ht hne).trans
    (hnorm ▸ circleNorm_le_abs (Int.fract ((α : ℝ) * (r : ℝ)) - Int.fract ((α : ℝ) * t)))

/-- Paper: `a:grid-stability`, separate fractional-part reduction preserves every scaled circle
distance. -/
theorem circleNorm_mul_fract_add (Q : ℕ) (x y : ℝ) :
    circleNorm ((Q : ℝ) * (Int.fract x + Int.fract y)) = circleNorm ((Q : ℝ) * (x + y)) := by
  have heq : (Q : ℝ) * (Int.fract x + Int.fract y) =
      (Q : ℝ) * (x + y) - (((Q : ℤ) * (⌊x⌋ + ⌊y⌋) : ℤ) : ℝ) := by
    simp only [Int.fract]
    push_cast
    ring
  rw [heq, circleNorm_sub_int]

/-- Paper: `a:grid-stability`, one real interval contains at most its scaled length plus one
rational grid point. -/
theorem card_rational_grid_interval_le (α : ℚ) (A B : ℝ) (hAB : A ≤ B) :
    (((Finset.range α.den).filter fun r : ℕ =>
      A ≤ Int.fract ((α : ℝ) * (r : ℝ)) ∧ Int.fract ((α : ℝ) * (r : ℝ)) ≤ B).card : ℝ) ≤
      (B - A) * α.den + 1 := by
  have hden : (0 : ℝ) < α.den := by exact_mod_cast α.den_pos
  have hh := GelfondSarnak.card_le_length_div_gap
    ((Finset.range α.den).filter fun r : ℕ => A ≤ Int.fract ((α : ℝ) * (r : ℝ)) ∧ Int.fract ((α : ℝ) * (r : ℝ)) ≤ B)
    (fun r : ℕ => Int.fract ((α : ℝ) * (r : ℝ))) A B (1 / (α.den : ℝ)) (one_div_pos.2 hden) hAB
    (fun _ hr => (Finset.mem_filter.1 hr).2)
    (fun _ hr _ ht hne => rational_grid_fract_separated α
      (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)
      (Finset.mem_range.1 (Finset.mem_filter.1 ht).1) hne)
  simpa only [one_div, div_inv_eq_mul] using hh

/-- Paper: `a:grid-stability`, the rational-grid boundary count with explicit constants. -/
theorem card_rational_grid_near_boundaries_le (α : ℚ) {Q : ℕ} (hQ : 0 < Q)
    (c ρ : ℝ) (hρ : 0 ≤ ρ) (hρone : ρ ≤ 1) :
    (((Finset.range α.den).filter fun r : ℕ =>
      circleNorm ((Q : ℝ) * (c + (α : ℝ) * (r : ℝ))) ≤ (Q : ℝ) * ρ).card : ℝ) ≤
      (4 * (Q : ℝ) + 1) * (2 * (α.den : ℝ) * ρ + 1) := by
  let S := (Finset.range α.den).filter fun r : ℕ =>
    circleNorm ((Q : ℝ) * (c + (α : ℝ) * (r : ℝ))) ≤ (Q : ℝ) * ρ
  let levels := Finset.Icc (-(Q : ℤ)) (3 * Q)
  let C (k : ℤ) := (Finset.range α.den).filter fun r : ℕ =>
    (k : ℝ) / Q - Int.fract c - ρ ≤ Int.fract ((α : ℝ) * (r : ℝ)) ∧
      Int.fract ((α : ℝ) * (r : ℝ)) ≤ (k : ℝ) / Q - Int.fract c + ρ
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hsub : S ⊆ levels.biUnion C := by
    intro r hr
    have hdata := Finset.mem_filter.1 hr
    let y := (Q : ℝ) * (Int.fract c + Int.fract ((α : ℝ) * (r : ℝ)))
    let k : ℤ := round y
    have hdist : |y - k| ≤ (Q : ℝ) * ρ := by
      change |y - (round y : ℝ)| ≤ (Q : ℝ) * ρ
      rw [← circleNorm_eq_abs_sub_round]
      simpa only [y, circleNorm_mul_fract_add] using hdata.2
    have hy0 : 0 ≤ y := by dsimp [y]; positivity
    have hy2 : y < 2 * (Q : ℝ) := by
      dsimp [y]
      nlinarith [Int.fract_lt_one c, Int.fract_lt_one ((α : ℝ) * (r : ℝ))]
    have hdist' := abs_le.1 hdist
    have hk : k ∈ levels := by
      apply Finset.mem_Icc.2
      constructor
      · exact_mod_cast (show -(Q : ℝ) ≤ (k : ℝ) by nlinarith)
      · exact_mod_cast (show (k : ℝ) ≤ 3 * (Q : ℝ) by nlinarith)
    have hC : r ∈ C k := by
      apply Finset.mem_filter.2
      refine ⟨hdata.1, ?_⟩
      constructor
      · have hkdiv : (k : ℝ) / Q ≤ Int.fract c + Int.fract ((α : ℝ) * (r : ℝ)) + ρ := by
          apply (div_le_iff₀ hQR).2
          dsimp [y] at hdist'
          nlinarith
        linarith
      · have hkdiv : Int.fract c + Int.fract ((α : ℝ) * (r : ℝ)) - ρ ≤ (k : ℝ) / Q := by
          apply (le_div_iff₀ hQR).2
          dsimp [y] at hdist'
          nlinarith
        linarith
    exact Finset.mem_biUnion.2 ⟨k, hk, hC⟩
  have hCcount (k : ℤ) : ((C k).card : ℝ) ≤ 2 * (α.den : ℝ) * ρ + 1 := by
    have hh := card_rational_grid_interval_le α
      ((k : ℝ) / Q - Int.fract c - ρ) ((k : ℝ) / Q - Int.fract c + ρ) (by linarith)
    convert hh using 1 <;> ring
  have hlevelsZ := Int.card_Icc_of_le (-(Q : ℤ)) (3 * Q) (by omega)
  have hlevels : (levels.card : ℝ) = 4 * (Q : ℝ) + 1 := by
    dsimp [levels]
    exact_mod_cast (show ((Finset.Icc (-(Q : ℤ)) (3 * Q)).card : ℤ) = 4 * Q + 1 by linarith)
  have hsum : (S.card : ℝ) ≤ ∑ k ∈ levels, ((C k).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    (S.card : ℝ) ≤ ∑ k ∈ levels, ((C k).card : ℝ) := hsum
    _ ≤ ∑ _k ∈ levels, (2 * (α.den : ℝ) * ρ + 1) := Finset.sum_le_sum fun k _ => hCcount k
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hlevels]

end GelfondSarnak.Stability
