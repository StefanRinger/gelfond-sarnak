module

public import GelfondSarnak.Stability.NearBoundaries
public import GelfondSarnak.Stability.GridCounting

@[expose] public section

/-! # Denominator-block counting for window stability -/

noncomputable section

namespace GelfondSarnak.Stability

open Classical Polynomial
open scoped BigOperators

/-- Paper: `a:grid-stability`, the full rational-block count, allowing the last block to extend
beyond the interval. -/
theorem rational_block_change_count {Q L B R : ℕ} (hQ : 0 < Q) (hR : 0 < R)
    (c v : ℝ) (g : ℝ[X]) (α : ℚ) (b : ℤ) {Δ ε : ℝ}
    (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) (hb : |(b : ℝ)| ≤ B)
    (hreturn : circleNorm ((b : ℝ) * v) ≤ Δ)
    (happrox : |v - α| ≤ 1 / ((α.den : ℝ) * R))
    (hg : ∀ y ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B), |g.eval y| ≤ ε)
    (hρone : Δ + ε + 1 / (R : ℝ) ≤ 1) :
    ((polynomialWindowChanges Q (perturbedAffine c v g) b (Finset.Ico 0 (L : ℤ))).card : ℝ) ≤
      ((L : ℝ) / α.den + 1) * (4 * (Q : ℝ) + 1) *
        (2 * (α.den : ℝ) * (Δ + ε + 1 / (R : ℝ)) + 1) := by
  let N := L / α.den + 1
  let ρ := Δ + ε + 1 / (R : ℝ)
  let S (j : ℕ) := (Finset.range α.den).filter fun r : ℕ =>
    circleNorm ((Q : ℝ) * (c + v * (j * α.den : ℕ) + (α : ℝ) * r)) ≤ Q * ρ
  let T := (4 * (Q : ℝ) + 1) * (2 * (α.den : ℝ) * ρ + 1)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hScount (j : ℕ) : ((S j).card : ℝ) ≤ T :=
    card_rational_grid_near_boundaries_le α hQ (c + v * (j * α.den : ℕ)) ρ hρ hρone
  have hsub : polynomialWindowChanges Q (perturbedAffine c v g) b (Finset.Ico 0 (L : ℤ)) ⊆
      (Finset.range N).biUnion fun j => (S j).image (fun r : ℕ => ((j * α.den + r : ℕ) : ℤ)) := by
    intro y hy
    have hyI := Finset.mem_Ico.1 (Finset.mem_filter.1 hy).1
    let n := y.toNat
    have hncast : (n : ℤ) = y := Int.toNat_of_nonneg hyI.1
    have hnL : n < L := by exact_mod_cast (show (n : ℤ) < L by simpa only [hncast] using hyI.2)
    let j := n / α.den
    let r := n % α.den
    have hr : r < α.den := Nat.mod_lt _ α.den_pos
    have hj : j < N := by
      have hh : n / α.den ≤ L / α.den := Nat.div_le_div_right (Nat.le_of_lt hnL)
      change n / α.den < L / α.den + 1
      omega
    have hdecomp : j * α.den + r = n := by
      dsimp [j, r]
      exact Nat.div_add_mod' n α.den
    have hyrepr : ((j * α.den + r : ℕ) : ℤ) = y := by simpa only [hdecomp] using hncast
    have hnear := polynomial_change_near_boundary hQ c v g b hΔ hε hb hreturn hg hy
    have hnear' : circleNorm ((Q : ℝ) * (c + v * (j * α.den + r : ℕ))) ≤ Q * (Δ + ε) := by
      have hyR : ((j * α.den + r : ℕ) : ℝ) = y := by exact_mod_cast hyrepr
      simpa only [hyR] using hnear
    have hrS : r ∈ S j := Finset.mem_filter.2 ⟨Finset.mem_range.2 hr,
      circleNorm_rational_block_le hR c v α j r hr happrox hnear'⟩
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_image.2 ⟨r, hrS, hyrepr⟩⟩
  have hsum : ((polynomialWindowChanges Q (perturbedAffine c v g) b
      (Finset.Ico 0 (L : ℤ))).card : ℝ) ≤ ∑ j ∈ Finset.range N, ((S j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
  have hN : (N : ℝ) ≤ (L : ℝ) / α.den + 1 := by
    dsimp [N]
    push_cast
    apply add_le_add_left
    apply (le_div_iff₀ (by exact_mod_cast α.den_pos : (0 : ℝ) < α.den)).2
    exact_mod_cast Nat.div_mul_le_self L α.den
  calc
    _ ≤ ∑ _j ∈ Finset.range N, T := hsum.trans (Finset.sum_le_sum fun j _ => hScount j)
    _ = (N : ℝ) * T := by simp
    _ ≤ ((L : ℝ) / α.den + 1) * T := mul_le_mul_of_nonneg_right hN hT
    _ = _ := by dsimp [T, ρ]; ring

end GelfondSarnak.Stability
