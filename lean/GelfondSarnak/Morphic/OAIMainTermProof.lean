import GelfondSarnak.Morphic.OAIBandMass
import GelfondSarnak.Morphic.OAIMainTermLine
import GelfondSarnak.Morphic.OAILineSum
import GelfondSarnak.Morphic.OAIMainTermNumerics
import GelfondSarnak.Morphic.OAIHighTraceAssembly

/-!
# OAI Lemma 16.6 and Theorem 13.3: the main term bound and the high trace estimate

OAI, end of the proof of Lemma 16.6: "Summing over the topology, the signs, the pivots and the
remaining labels, the main term is at most `B^{−(1+2c_*)ℓ}`." Together with Proposition 15.3
(`oaiHighTrace_of_mainTerm`) this proves OAI Theorem 13.3 in the form of Section 17.

## Lean form

`oaiMainTermBound_holds : OAIMainTermBound` combines, for each sign pattern `ε` and line `e`:
the bound of the list sum by the line weight (`sum_lists_le_lineWeight`, Lemma 16.4 with the list
sum (16.8)); the sum of the line weights over all lines with a fixed topology
(`sum_code_le`, Lemmas 16.5 and 16.6: pivots, option sums, good and bad edges); the reduction of
the edge counts to the return count (`code_factor_le`); the sum over topologies
(`sum_codes_pow`) and over signs (`2^ℓ`); and the final numerics (`mainTerm_numerics`). The
charge `κ(v_C − T√v_C)` is at least `100 log B` (`charge_ge`), the Rankin parameter is `λ = B²`.
`oaiHighTrace_holds : OAIHighTrace` follows.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-- Reducing the edge counts of a topology to its return count: with `r + g + k = n`,
`k ≤ 10 (r + 1)`, `0 < q ≤ 1 ≤ y`:
`e^{−ch r} q^g y^k ≤ q^n (y/q)^{10} (e^{−ch} q^{−1} (y/q)^{10})^r`. -/
theorem code_factor_le {q y ch : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hy : 1 ≤ y) {r g k n : ℕ}
    (hsum : r + g + k = n) (hk : k ≤ 10 * (r + 1)) :
    Real.exp (-ch) ^ r * q ^ g * y ^ k ≤
      q ^ n * (y / q) ^ 10 * (Real.exp (-ch) * q⁻¹ * (y / q) ^ 10) ^ r := by
  have hyq : 1 ≤ y / q := by rw [le_div_iff₀ hq0]; linarith
  have hqk : q ^ g * y ^ k = q ^ n * (q⁻¹) ^ r * (y / q) ^ k := by
    rw [← hsum, div_pow, pow_add, pow_add, inv_pow]
    field_simp
  have hk' : (y / q) ^ k ≤ (y / q) ^ 10 * ((y / q) ^ 10) ^ r := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hyq (by omega)
  have hE : 0 ≤ Real.exp (-ch) ^ r := by positivity
  calc Real.exp (-ch) ^ r * q ^ g * y ^ k
      = Real.exp (-ch) ^ r * (q ^ n * (q⁻¹) ^ r) * (y / q) ^ k := by
        rw [mul_assoc, hqk]; ring
    _ ≤ Real.exp (-ch) ^ r * (q ^ n * (q⁻¹) ^ r) * ((y / q) ^ 10 * ((y / q) ^ 10) ^ r) :=
        mul_le_mul_of_nonneg_left hk' (by positivity)
    _ = q ^ n * (y / q) ^ 10 * (Real.exp (-ch) * q⁻¹ * (y / q) ^ 10) ^ r := by
        rw [mul_pow, mul_pow]; ring

/-- The charge is at least `100 log B` for large `B` (`κ η = 400`, `v_C ≥ (η/2) log B`). -/
theorem charge_ge (T : ℝ) (hT : 0 < T) :
    ∀ᶠ B : ℝ in atTop, 100 * Real.log B ≤ oaiCharge B T := by
  have hη : (0 : ℝ) < oaiEta := by unfold oaiEta oaiEps; norm_num
  have hlog : Tendsto (fun B : ℝ => oaiEta / 2 * Real.log B) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by positivity)
  filter_upwards [coreMass_ge_log, hlog.eventually_ge_atTop (4 * T ^ 2)] with B hC h4
  have hv : 4 * T ^ 2 ≤ coreMass B := h4.trans hC
  have hv0 : 0 ≤ coreMass B := (by positivity : (0 : ℝ) ≤ 4 * T ^ 2).trans hv
  have hsq : 2 * T ≤ Real.sqrt (coreMass B) := by
    rw [show 2 * T = Real.sqrt ((2 * T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hs0 : 0 ≤ Real.sqrt (coreMass B) := Real.sqrt_nonneg _
  have hss : Real.sqrt (coreMass B) ^ 2 = coreMass B := Real.sq_sqrt hv0
  have hhalf : coreMass B / 2 ≤ coreMass B - T * Real.sqrt (coreMass B) := by nlinarith
  unfold oaiCharge
  have hk : oaiKappa * (oaiEta / 4) = 100 := by unfold oaiKappa; field_simp; norm_num
  have hκ : 0 < oaiKappa := by unfold oaiKappa; positivity
  calc 100 * Real.log B = oaiKappa * (oaiEta / 2 * Real.log B / 2) := by rw [← hk]; ring
    _ ≤ oaiKappa * (coreMass B / 2) := by gcongr
    _ ≤ oaiKappa * (coreMass B - T * Real.sqrt (coreMass B)) := by gcongr

/-- The core band is nonempty for large `B`. -/
theorem coreBand_nonempty : ∀ᶠ B : ℝ in atTop, (coreBand B).Nonempty := by
  have hη : (0 : ℝ) < oaiEta := by unfold oaiEta oaiEps; norm_num
  filter_upwards [coreMass_ge_log, eventually_gt_atTop (1 : ℝ)] with B hC hB
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h0 : coreMass B = 0 := by unfold coreMass; rw [hne]; simp
  have hl : 0 < Real.log B := Real.log_pos hB
  have : 0 < oaiEta / 2 * Real.log B := by positivity
  linarith

/-- The Rankin parameter `λ = B²` is large enough for the option sums. -/
theorem lam_large : ∀ᶠ B : ℝ in atTop,
    2 * (Real.exp oaiKappa + 2) * ((oaiEll B : ℝ) + 1) ≤ B ^ 2 := by
  filter_upwards [eventually_ge_atTop (2 * (Real.exp oaiKappa + 2) * 3 + 1),
    eventually_ge_atTop (1 : ℝ)] with B hB hB1
  have hn : (oaiEll B : ℝ) ≤ 2 * B := by
    unfold oaiEll; push_cast
    have := Nat.floor_le (by linarith : (0 : ℝ) ≤ B); linarith
  have hE : 0 < Real.exp oaiKappa + 2 := by positivity
  calc 2 * (Real.exp oaiKappa + 2) * ((oaiEll B : ℝ) + 1)
      ≤ 2 * (Real.exp oaiKappa + 2) * (3 * B) := by gcongr; linarith
    _ = (2 * (Real.exp oaiKappa + 2) * 3) * B := by ring
    _ ≤ B * B := by gcongr; linarith
    _ = B ^ 2 := by ring

/-- OAI Lemma 16.6: the main term bound. -/
theorem oaiMainTermBound_holds : OAIMainTermBound := by
  intro h hh τ hτ1 hτ2 C₀ hC₀ T hT
  filter_upwards [sum_lists_le_lineWeight h hh τ C₀ hτ1 hτ2 hC₀ T, mainTerm_numerics C₀ hC₀,
    mtQ_le_one, core_window_le, coreBand_nonempty, lam_large, charge_ge T hT,
    centerMass_ge_log, eventually_ge_atTop (1 : ℝ)] with
    B hA hnum hq1 hwin hcore hlam hch hvZ hB1
  intro H D hD w hw
  have hB0 : 0 < B := by linarith
  have hvZ0 : 0 ≤ centerMass B := centerMass_nonneg B
  have hq0 : 0 < mtQ B (centerMass B) (oaiCharge B T) := mtQ_pos hB0 _ _
  have hq1' : mtQ B (centerMass B) (oaiCharge B T) ≤ 1 := hq1 _ _ hvZ0 hch
  have hy : 1 ≤ mtY (centerMass B) := one_le_mtY hvZ0
  have hH1 : 1 ≤ H := hD.1
  have hDp := hD.2.2
  have hsq : ∀ d ∈ D, Squarefree d := fun d hd => (hDp d hd).1
  have hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B := fun d hd p hp => (hDp d hd).2.1 p hp
  have hD0 : ∀ d ∈ D, d ≠ 0 := fun d hd => by have := (hDp d hd).2.2.1; omega
  have hwinD : ∀ d ∈ D, H < (d : ℝ) ∧ (d : ℝ) ≤ τ * H :=
    fun d hd => ⟨(hDp d hd).2.2.2.1, (hDp d hd).2.2.2.2.1⟩
  have hwin' := hwin H τ hτ1.le hτ2.le (by linarith)
  have hlam0 : (0 : ℝ) < B ^ 2 := by positivity
  -- the line weights are nonnegative
  have hlw0 : ∀ (ε : Fin (oaiEll B) → Bool) (e : Fin (oaiEll B) → D),
      0 ≤ lineWeight (oaiEll B) h B D ε e (B ^ 2) (oaiCharge B T) := fun ε e => by
    unfold lineWeight
    exact mul_nonneg (by positivity)
      (Finset.prod_nonneg fun p _ => optW_nonneg _ _ _ _ hlam0 _ _)
  -- per topology
  have hcode : ∀ (ε : Fin (oaiEll B) → Bool) (c : Fin (oaiEll B) → Option (Fin (oaiEll B + 1))),
      ∑ e ∈ Finset.univ.filter (fun e : Fin (oaiEll B) → D => lineCode h ε e = c),
          lineWeight (oaiEll B) h B D ε e (B ^ 2) (oaiCharge B T) ≤
        Real.exp (2 * bandMass B) * (mtQ B (centerMass B) (oaiCharge B T) ^ oaiEll B *
          (mtY (centerMass B) / mtQ B (centerMass B) (oaiCharge B T)) ^ 10 *
          mtX B (centerMass B) (oaiCharge B T) ^
            (Finset.univ.filter fun i : Fin (oaiEll B) => c i ≠ none).card) := by
    intro ε c
    obtain ⟨g, k, hsum, hk, hle⟩ :=
      sum_code_le hh hsq hband hD0 hcore hwinD hwin' ε c hlam (oaiCharge B T)
    refine hle.trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← mul_assoc]
    exact code_factor_le hq0 hq1' hy hsum hk
  -- the list bound
  set LB := mtListBound C₀ B (bandMass B) with hLB
  have hLB0 : 0 ≤ LB := by rw [hLB]; exact mtn_listBound_nonneg C₀ B (bandMass_nonneg B)
  have hS0 : 0 ≤ oaiSieveCoef (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) := by
    unfold oaiSieveCoef; positivity
  set Z := mtQ B (centerMass B) (oaiCharge B T) ^ oaiEll B *
    (mtY (centerMass B) / mtQ B (centerMass B) (oaiCharge B T)) ^ 10 *
    (1 + ((oaiEll B : ℝ) + 1) * mtX B (centerMass B) (oaiCharge B T)) ^ oaiEll B with hZ
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    have : 0 ≤ mtX B (centerMass B) (oaiCharge B T) := mtn_x_nonneg hB0 _ _
    positivity
  calc oaiSieveCoef (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) *
        ∑ ε : Fin (oaiEll B) → Bool, ∑ e : Fin (oaiEll B) → D,
          (if lineOffset h ε e (oaiEll B) = 0 then
            ∑ L ∈ lowLists h B (oaiEll B) (oaiSpecLen B) D (oaiT0 B), mainLL h B D ε e w L
          else 0)
      ≤ oaiSieveCoef (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) *
          ∑ ε : Fin (oaiEll B) → Bool, ∑ e : Fin (oaiEll B) → D,
            2 * (B ^ 2) ^ oaiNexc B * LB *
              lineWeight (oaiEll B) h B D ε e (B ^ 2) (oaiCharge B T) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ =>
          Finset.sum_le_sum fun e _ => ?_) hS0
        split_ifs
        · exact hA H D hD w hw ε e
        · exact mul_nonneg (by positivity) (hlw0 ε e)
    _ = oaiSieveCoef (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) * (2 * (B ^ 2) ^ oaiNexc B * LB) *
          ∑ ε : Fin (oaiEll B) → Bool, ∑ c : Fin (oaiEll B) → Option (Fin (oaiEll B + 1)),
            ∑ e ∈ Finset.univ.filter (fun e : Fin (oaiEll B) → D => lineCode h ε e = c),
              lineWeight (oaiEll B) h B D ε e (B ^ 2) (oaiCharge B T) := by
        have hfib : ∀ ε : Fin (oaiEll B) → Bool,
            ∑ e : Fin (oaiEll B) → D, 2 * (B ^ 2) ^ oaiNexc B * LB *
              lineWeight (oaiEll B) h B D ε e (B ^ 2) (oaiCharge B T) =
            2 * (B ^ 2) ^ oaiNexc B * LB *
              ∑ c : Fin (oaiEll B) → Option (Fin (oaiEll B + 1)),
                ∑ e ∈ Finset.univ.filter (fun e : Fin (oaiEll B) → D => lineCode h ε e = c),
                  lineWeight (oaiEll B) h B D ε e (B ^ 2) (oaiCharge B T) := by
          intro ε
          rw [← Finset.mul_sum, Finset.sum_fiberwise Finset.univ (fun e => lineCode h ε e)
            (fun e => lineWeight (oaiEll B) h B D ε e (B ^ 2) (oaiCharge B T))]
        simp_rw [hfib, ← Finset.mul_sum]
        ring
    _ ≤ oaiSieveCoef (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) * (2 * (B ^ 2) ^ oaiNexc B * LB) *
          ∑ ε : Fin (oaiEll B) → Bool, ∑ c : Fin (oaiEll B) → Option (Fin (oaiEll B + 1)),
            Real.exp (2 * bandMass B) * (mtQ B (centerMass B) (oaiCharge B T) ^ oaiEll B *
              (mtY (centerMass B) / mtQ B (centerMass B) (oaiCharge B T)) ^ 10 *
              mtX B (centerMass B) (oaiCharge B T) ^
                (Finset.univ.filter fun i : Fin (oaiEll B) => c i ≠ none).card) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => Finset.sum_le_sum fun c _ =>
          hcode ε c) (by positivity)
    _ = oaiSieveCoef (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) * (2 * (B ^ 2) ^ oaiNexc B * LB) *
          (2 ^ oaiEll B * (Real.exp (2 * bandMass B) * Z)) := by
        congr 1
        simp_rw [← Finset.mul_sum]
        rw [sum_codes_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, hZ]
        push_cast
        ring
    _ ≤ oaiSieveCoef (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) *
          (4 * (B ^ 2) ^ oaiNexc B * LB * Real.exp (2 * bandMass B) * (2 ^ oaiEll B * Z)) := by
        have hP : 0 ≤ oaiSieveCoef (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) *
            (2 * (B ^ 2) ^ oaiNexc B * LB) * (2 ^ oaiEll B * (Real.exp (2 * bandMass B) * Z)) := by
          positivity
        nlinarith
    _ ≤ B ^ (-(1 + 2 * oaiCstar) * (oaiEll B : ℝ)) :=
        hnum (centerMass B) (oaiCharge B T) (bandMass B) hvZ (centerMass_le_bandMass B)
          (bandMass_le hB1) hch

/-- OAI Theorem 13.3 in the form of Section 17. -/
theorem oaiHighTrace_holds : OAIHighTrace := oaiHighTrace_of_mainTerm oaiMainTermBound_holds

end

end GelfondSarnak.Morphic
