module

public import GelfondSarnak.Stability.Approximation
public import GelfondSarnak.Stability.ResiduePolynomials

@[expose] public section

/-! # Window changes force proximity to a digit boundary -/

noncomputable section

namespace GelfondSarnak.Stability

open Classical Polynomial

/-- Paper: `a:grid-stability`, the elementary boundary proximity implication, with both
perturbations retained. -/
theorem near_boundary_of_window_change {Q : ℕ} (hQ : 0 < Q)
    {a t δ₁ δ₂ Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε)
    (ht : circleNorm t ≤ Δ) (hδ₁ : |δ₁| ≤ ε) (hδ₂ : |δ₂| ≤ ε)
    (hchange : windowReadout Q (a + δ₁) ≠ windowReadout Q (a + t + δ₂)) :
    circleNorm ((Q : ℝ) * a) ≤ (Q : ℝ) * (Δ + ε) := by
  let z : ℤ := round t
  have hz : |t - (z : ℝ)| ≤ Δ := by
    simpa only [z, ← circleNorm_eq_abs_sub_round] using ht
  have hchange' : windowReadout Q (a + δ₁) ≠ windowReadout Q (a + (t - z) + δ₂) := by
    have heq : a + (t - z) + δ₂ = (a + t + δ₂) - z := by ring
    simpa only [heq, windowReadout_sub_int] using hchange
  obtain ⟨k, hk⟩ := integer_between_of_floor_ne
    (scaled_floor_ne_of_windowReadout_ne hQ hchange')
  have hQnonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hδ₁' := abs_le.1 hδ₁
  have hδ₂' := abs_le.1 hδ₂
  have hz' := abs_le.1 hz
  have hleft : (Q : ℝ) * (a + δ₁) ∈
      Set.Icc ((Q : ℝ) * a - Q * (Δ + ε)) (Q * a + Q * (Δ + ε)) := by
    constructor <;> nlinarith
  have hright : (Q : ℝ) * (a + (t - z) + δ₂) ∈
      Set.Icc ((Q : ℝ) * a - Q * (Δ + ε)) (Q * a + Q * (Δ + ε)) := by
    constructor <;> nlinarith
  have hbounds := Set.uIcc_subset_Icc hleft hright hk
  exact (circleNorm_le_abs_sub_int ((Q : ℝ) * a) k).trans (abs_le.2 (by constructor <;> linarith [hbounds.1, hbounds.2]))

/-- Paper: `a:grid-stability`, a polynomial window change in the long interval is close to an affine
digit boundary. -/
theorem polynomial_change_near_boundary {Q L B : ℕ} (hQ : 0 < Q)
    (c v : ℝ) (g : ℝ[X]) (b : ℤ) {Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε)
    (hb : |(b : ℝ)| ≤ B) (hreturn : circleNorm ((b : ℝ) * v) ≤ Δ)
    (hg : ∀ y ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B), |g.eval y| ≤ ε)
    {y : ℤ} (hy : y ∈ polynomialWindowChanges Q (perturbedAffine c v g) b (Finset.Ico 0 (L : ℤ))) :
    circleNorm ((Q : ℝ) * (c + v * y)) ≤ (Q : ℝ) * (Δ + ε) := by
  obtain ⟨hyI, hychange⟩ := Finset.mem_filter.1 hy
  obtain ⟨hy0, hyL⟩ := Finset.mem_Ico.1 hyI
  have hy0R : (0 : ℝ) ≤ y := by exact_mod_cast hy0
  have hyLR : (y : ℝ) < L := by exact_mod_cast hyL
  have hb' := abs_le.1 hb
  have hyG : (y : ℝ) ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B) := by
    constructor <;> linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
  have hybG : ((y + b : ℤ) : ℝ) ∈ Set.Icc (-(B : ℝ)) ((L : ℝ) + B) := by
    push_cast
    constructor <;> linarith
  apply near_boundary_of_window_change hQ hΔ hε hreturn (hg _ hyG) (hg _ hybG)
  convert hychange using 1 <;> simp only [eval_perturbedAffine, Int.cast_add] <;> ring

/-- Paper: `a:grid-stability`, a rational slope approximates a whole denominator block uniformly. -/
theorem circleNorm_rational_block_le {Q R : ℕ} (hR : 0 < R)
    (c v : ℝ) (α : ℚ) (j r : ℕ) (hr : r < α.den) {ρ : ℝ}
    (happrox : |v - α| ≤ 1 / ((α.den : ℝ) * R))
    (hnear : circleNorm ((Q : ℝ) * (c + v * (j * α.den + r : ℕ))) ≤ (Q : ℝ) * ρ) :
    circleNorm ((Q : ℝ) * (c + v * (j * α.den : ℕ) + (α : ℝ) * r)) ≤
      (Q : ℝ) * (ρ + 1 / R) := by
  have hden : (0 : ℝ) < α.den := by exact_mod_cast α.den_pos
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hrR : (r : ℝ) ≤ α.den := by exact_mod_cast hr.le
  have hdelta : |(α : ℝ) - v| * r ≤ 1 / R := by
    rw [abs_sub_comm]
    calc
      _ ≤ (1 / ((α.den : ℝ) * R)) * α.den :=
        mul_le_mul happrox hrR (Nat.cast_nonneg r) (by positivity)
      _ = _ := by field_simp
  have heq : (Q : ℝ) * (c + v * (j * α.den : ℕ) + (α : ℝ) * r) =
      (Q : ℝ) * (c + v * (j * α.den + r : ℕ)) + Q * ((α : ℝ) - v) * r := by
    push_cast
    ring
  rw [heq]
  apply (circleNorm_add_le _ _).trans
  have herror : circleNorm ((Q : ℝ) * ((α : ℝ) - v) * r) ≤ (Q : ℝ) * (1 / R) := by
    apply (circleNorm_le_abs _).trans
    simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q),
      abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    nlinarith
  linarith

end GelfondSarnak.Stability
