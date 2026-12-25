import GelfondSarnak.Morphic.OAITraceNumerics
import GelfondSarnak.MorphicInputs.OAIGraph

/-!
# OAI Proposition 10.1 from the high-trace estimate: OAI Section 17

`oaiDivisorGraphEstimate_of_highTrace : OAIHighTrace → OAIDivisorGraphEstimate`.

Proof (OAI Section 17, "Proof of Proposition 10.1"): fix the parameters of
`OAITraceNumerics` and the set `Y` given by `OAIHighTrace`. Split the edges into the good edges
(both endpoints in `Y`, one block) and the discarded edges (`graph_sum_le`). On a block with
`Tr_k ≤ ρ^{2m}` the bilinear form is at most `ρ ∑ W`; the remaining blocks and the discarded edges
are bounded by the degree bound (17.4). The average of `Tr_k` over the period is at most
`D₀ Λ ≤ D₀ B^{−(1+c_*)ℓ}` (17.2), so Markov's inequality makes the exceptional blocks rare. The
period averages (`graph_avg_le`) and the numerics (`bracket_le`) give (10.8) with `K = 2`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter GelfondSarnak.MorphicInputs
open scoped BigOperators

/-- OAI Proposition 10.1 ("Divisor graph estimate") from Theorem 13.3 in the form used in
Section 17 (`OAIHighTrace`). -/
theorem oaiDivisorGraphEstimate_of_highTrace (hHT : OAIHighTrace) :
    OAIDivisorGraphEstimate := by
  intro h hh τ hτ1 hτ2 C₀ hC₀ T hT
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [hHT h hh τ hτ1 hτ2 C₀ hC₀ T hT, numerics_exc h hh C₀ (by linarith),
    numerics_yc, eventually_ge_atTop (2 : ℝ)] with B hB hN1 hN2 hB2
  intro H D hD w hw a ha F G hF hG δ hδ
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨Y, hYper, hYc, hline⟩ := hB H D hD
  have hΛ := hline w hw
  set m := ⌊B⌋₊ with hmdef
  have hm : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
  set ρ : ℝ := B ^ (-1 - oaiCstar / 2) with hρdef
  have hρ : 0 ≤ ρ := Real.rpow_nonneg (by linarith) _
  set L := oaiReach h C₀ B
  set D₀ := oaiD0 h C₀ B
  have hD₀ := oaiD0_pos h C₀ B
  have hcop := oaiD0_coprime h C₀ hB1
  have hL : ∀ d ∈ D, h * d ≤ L := fun d hd => reach_ge hτ2 hD d hd
  have hwper : ∀ d ∈ D, ∀ x, w d (x + oaiQ B) = w d x :=
    fun d hd x => cutoff_periodic (hw d hd) x
  -- (17.2) and Markov
  have hM := markov_exc B D h w a ha Y D₀ m hm hcop
    (fun e n => linePsi_periodic B h hwper hYper _ e n) ρ
  have hΛalt : (∑ e : Fin (2 * m) → D,
      if lineOffset h (altLine (2 * m)) e (2 * m) = 0 then
        |resAvg B (linePsi B h w Y (altLine (2 * m)) e)| else 0) ≤
      B ^ (-(1 + oaiCstar) * ((2 * m : ℕ) : ℝ)) := by
    refine le_trans ?_ hΛ
    exact Finset.single_le_sum (f := fun ε : Fin (2 * m) → Bool => ∑ e : Fin (2 * m) → D,
        if lineOffset h ε e (2 * m) = 0 then
          |resAvg B (fun n => lineKernel B h w ε e n *
            ∏ j ∈ Finset.range (2 * m + 1), Y.indicator (fun _ => (1 : ℝ))
              (n + lineOffset h ε e j))| else 0)
      (fun ε _ => Finset.sum_nonneg fun e _ => by split_ifs <;> simp)
      (Finset.mem_univ (altLine (2 * m)))
  have hratio := exc_ratio_le hB1 m D₀ hM hΛalt
  -- the bracket
  have hbr := bracket_le hB1 m (E₀ := Real.exp (oaiTheta * centerMass B))
    (s2 := Real.sqrt (resAvg B fun n => oaiW B n ^ 2))
    (xyc := resAvg B fun n => ycInd Y n) (L₀ := oaiL0 B) (Lr := L) (D0r := D₀)
    (Real.exp_pos _).le (E0_le hB1) (Real.sqrt_nonneg _) (sqrt_EW2_le hB1) hratio
    (sqrt_yc_le B hYc) (oaiL0_ge_one B) (by exact_mod_cast hD₀) (Nat.cast_nonneg _) hN1 hN2
    (numerics_bd h C₀ hB1)
  set Mb := ρ * oaiL0 B + Real.exp (oaiTheta * centerMass B) *
    (Real.sqrt (resAvg B fun n => oaiW B n ^ 2) *
        Real.sqrt ((oaiQ B : ℝ)⁻¹ * ∑ k ∈ Finset.range (oaiQ B), excInd B h D w a Y D₀ m ρ k) +
      2 * (Real.sqrt (resAvg B fun n => oaiW B n ^ 2) * Real.sqrt (resAvg B fun n => ycInd Y n)) +
      (L : ℝ) / D₀ * oaiL0 B) with hMb
  have hMb0 : 0 ≤ Mb := by
    have := oaiL0_ge_one B
    positivity
  set c' : ℝ := ((D₀ + L + 1 + oaiQ B * D₀ : ℕ) : ℝ)
  have hc' : 0 ≤ c' := Nat.cast_nonneg _
  filter_upwards [eventually_ge_atTop (max 1 ⌈c' * Mb / δ⌉₊)] with X hX
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX1
  have hmain := graph_avg_le B hB1 hD hYper hw ha hF hG h D₀ hD₀ hcop L hL m hm ρ hρ X hX1
  refine hmain.trans ?_
  have hXc : c' * Mb / δ ≤ X := by
    have := le_trans (le_max_right _ _) hX
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hsmall : c' / X * Mb ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hXr]
    rw [div_le_iff₀ hδ] at hXc
    linarith
  calc (1 + c' / X) * Mb = Mb + c' / X * Mb := by ring
    _ ≤ 2 * oaiL0 B * ρ + δ := add_le_add hbr hsmall

end

end GelfondSarnak.Morphic
