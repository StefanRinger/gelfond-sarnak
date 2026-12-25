import GelfondSarnak.LocalLaws.BlockMarkovB

/-!
# Block moments: `BlockMomentsStatement`

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:blockmom`: the even moments and the
characteristic function of the centred block score along the block chain, uniformly over initial
laws. This is `markovMoments_of_nonempty` (`LocalLaws.ToolsMarkovEnd`) applied to the block
graph with the data of `blockPoissonData`, read at `z = 2πiθ` (`θ₀ = δ/(2π)`).
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio
open Classical

lemma block_eR_mul (θ s : ℝ) :
    eR (θ * s) = Complex.exp ((2 * Real.pi * Complex.I * θ) * (s : ℂ)) := by
  unfold eR; congr 1; push_cast; ring

/-- Paper: cllt:blockmom, from `markovMoments_of_nonempty` with `z = 2πiθ`. -/
theorem blockMoments_holds : BlockMomentsStatement := by
  intro m hm F
  set G := blockGraph m hm
  have hd := blockPoissonData hm F
  obtain ⟨-, hall⟩ := markovMoments_of_nonempty (BlockState m) (BlockEdgeT m) G
    (blockGraph_primitive hm) (blockReward F G)
  obtain ⟨⟨C, ρ, δ, K, hC, hρ0, hρ1, hδ, hK, Fz, hFz, hν⟩, -⟩ :=
    hall (blockPi m) (blockPoisson m F) (blockMu m F) (blockVar m F) hd
  refine ⟨G, blockGraph_is hm, ⟨C, hC, fun ν hν0 hν1 t r ht hr => (hν ν hν0 hν1).1 t r ht hr⟩, ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨δ / (2 * Real.pi), ρ, 8 * Real.pi ^ 3 * K + 2 * Real.pi * K, by positivity, hρ0.le, hρ1,
    fun ν hν0 hν1 t _ θ hθ => ?_⟩
  obtain ⟨-, cν, hcν, hmgf⟩ := hν ν hν0 hν1
  set z : ℂ := 2 * Real.pi * Complex.I * θ with hz
  have hzn : ‖z‖ = 2 * Real.pi * |θ| := by
    rw [hz, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_two,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi]; ring
  have hzδ : ‖z‖ ≤ δ := by
    rw [hzn]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 hθ
    linarith
  have hfun : (fun w => eR (θ * markovCentredSum (blockReward F G) (blockMu m F) w)) =
      fun w => Complex.exp (z * (markovCentredSum (blockReward F G) (blockMu m F) w : ℂ)) := by
    funext w; rw [block_eR_mul]
  set q : ℂ := (((-(2 * Real.pi ^ 2 * blockVar m F * t * θ ^ 2) : ℝ) : ℂ)) with hq
  have hz2 : (t : ℂ) * ((blockVar m F : ℂ) * z ^ 2 / 2) = q := by
    rw [hq, hz]; push_cast
    have : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (2 * (Real.pi : ℂ) ^ 2 * (blockVar m F : ℂ) * (t : ℂ) * (θ : ℂ) ^ 2) * this
  refine ⟨cν z - 1, (t : ℂ) * Fz z - q, G.pathExpectC ν t (fun w => Complex.exp
    (z * (markovCentredSum (blockReward F G) (blockMu m F) w : ℂ))) - cν z * Complex.exp (t * Fz z),
    ?_, ?_, ?_, ?_⟩
  · calc ‖cν z - 1‖ ≤ K * ‖z‖ := hcν z hzδ
      _ = 2 * Real.pi * K * |θ| := by rw [hzn]; ring
      _ ≤ (8 * Real.pi ^ 3 * K + 2 * Real.pi * K) * |θ| := by
          have : 0 ≤ 8 * Real.pi ^ 3 * K * |θ| := by positivity
          nlinarith
  · have e : (t : ℂ) * Fz z - q = (t : ℂ) * (Fz z - (blockVar m F : ℂ) * z ^ 2 / 2) := by
      rw [← hz2]; ring
    rw [e, norm_mul, Complex.norm_natCast]
    calc (t : ℝ) * ‖Fz z - (blockVar m F : ℂ) * z ^ 2 / 2‖ ≤ t * (K * ‖z‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (hFz z hzδ) (by positivity)
      _ = 8 * Real.pi ^ 3 * K * t * |θ| ^ 3 := by rw [hzn]; ring
      _ ≤ (8 * Real.pi ^ 3 * K + 2 * Real.pi * K) * t * |θ| ^ 3 := by
          have : 0 ≤ 2 * Real.pi * K * t * |θ| ^ 3 := by positivity
          nlinarith
  · calc _ ≤ K * ‖z‖ * ρ ^ t := hmgf t z hzδ
      _ = 2 * Real.pi * K * |θ| * ρ ^ t := by rw [hzn]; ring
      _ ≤ (8 * Real.pi ^ 3 * K + 2 * Real.pi * K) * |θ| * ρ ^ t := by
          have : 0 ≤ 8 * Real.pi ^ 3 * K * |θ| * ρ ^ t := by positivity
          nlinarith
  · rw [hfun]
    have : q + ((t : ℂ) * Fz z - q) = t * Fz z := by ring
    rw [this]; ring

end GelfondSarnak.LocalLaws
