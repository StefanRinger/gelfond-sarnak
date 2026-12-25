import GelfondSarnak.PisotNumeration.CXFtuScaleBd
import GelfondSarnak.PisotNumeration.CFOrbDyadic
import GelfondSarnak.PisotNumeration.CTermTableModes

/-!
# The quantitative table law of the complete preperiod

Paper, Appendix `pisot.tex`, proof of Theorem `c:full-automata`, case (B) (`d ≥ 3` or
`N_β > 1`), paragraph "Quantitative evaluation of the tables": the dyadic estimate
`CXFtbOrbitSum` for the projected output `ā = o T̄_+ T̄_− e_in`, from the two negative reset
counts `CXFtuCentralResetFail`, `CXFtuDeepResetFail` and the bad-cell count `CXFtuBadCells`
(proved in `PisotNumeration/CXFtrCentral.lean`, `PisotNumeration/CXFtrDeep.lean` and `PisotNumeration/CXFtcMain.lean` from
weak finiteness and `c:negative-frequency`).

The progression cut is split into the `s!·D₋` subcuts on which `v(n) = P(n) + b` has a fixed
residue modulo `D₋` (`cxfts_cut_split`); each subcut is cut into dyadic blocks
(`cfOrb_dyadic`), bounded by `cxftu_scale_bound`; small `X` are trivial.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets Finset

set_option maxHeartbeats 2000000 in
/-- Paper: c:full-automata, case (B), "Quantitative evaluation of the tables": the dyadic
estimate for the projected output of the complete preperiod, from the central and deep negative
reset counts and the bad negative grid cells. -/
theorem cxftbOrbitSum_of_resets (hC : CXFtuCentralResetFail) (hD : CXFtuDeepResetFail)
    (hB : CXFtuBadCells) : CXFtbOrbitSum := by
  intro hW hGRH hF β _ hP hβ hcase S _ _ M hM0 FrP FrN rad o ho P hint hdeg hlc hnn k
  obtain ⟨η₁, K', X₂, A, hη₁0, hη₁1, hK'0, hX₂4, hscale⟩ := cxftu_scale_bound hC hD hB hW hGRH
    hF hP hβ hcase hM0 FrP FrN rad o ho P hint hdeg hlc hnn k
  set q₀ := P.natDegree.factorial * FrN.D0 (Nat.succ_pos _) with hq₀def
  have hq₀ : 1 ≤ q₀ := Nat.mul_pos (Nat.factorial_pos _) (FrN.D0_pos _)
  obtain ⟨CA, hCA, hlogb⟩ := cterm_log_pow_bound (A + 1) (b := η₁ / 2) (by positivity)
    (by linarith)
  set C₁ : ℝ := (q₀ : ℝ) * (5 + 4 * K' * CA) with hC₁
  refine ⟨η₁ / 2, max C₁ (X₂ ^ (η₁ / 2)), by positivity, ?_⟩
  intro X hX u hu b cut hcut Q₀ hQ₀
  have hX0 : 0 < X := by linarith
  have hu1 : ∀ n, ‖(u.value n : ℂ) * eR (Q₀.eval (n : ℝ))‖ ≤ 1 := fun n => by
    rw [norm_mul, cfOrb_eR_eq, norm_ePhase, mul_one]; exact cfOrb_signed_norm_le hu n
  have hterm : ∀ n, ‖(u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
      cxftbProj FrP FrN rad o ((intEval P n).toNat + b)‖ ≤ 1 := fun n => by
    rw [norm_mul]
    exact mul_le_one₀ (hu1 n) (norm_nonneg _) (cxftb_norm_proj_le FrP FrN rad ho _)
  have hcutsub : ∀ (c : ProgressionCut), ∀ n ∈ c.indices ⌊X⌋₊, 1 ≤ n ∧ n ≤ ⌊X⌋₊ := by
    intro c n hn
    unfold ProgressionCut.indices at hn
    exact mem_Icc.1 (mem_filter.1 hn).1
  by_cases hXX : X < X₂
  · -- small `X`: the trivial bound
    refine cxftu_small_X hX (by positivity) hXX ?_
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hterm n).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : (cut.indices ⌊X⌋₊).card ≤ (Icc 1 ⌊X⌋₊).card :=
      card_le_card fun n hn => mem_Icc.2 (hcutsub cut n hn)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    calc ((cut.indices ⌊X⌋₊).card : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ X := Nat.floor_le hX0.le
  push Not at hXX
  have hX4 : 4 ≤ X := hX₂4.trans hXX
  have hX1 : 1 ≤ X := by linarith
  -- the subcuts with a fixed residue modulo `s!·D₋`
  rw [cxfts_cut_split cut hq₀ ⌊X⌋₊]
  set L₀ : ℝ := (1 + Real.log (2 * (2 * X))) ^ A with hL₀
  have hlog0 : 0 ≤ Real.log (2 * (2 * X)) := Real.log_nonneg (by linarith)
  have hL₀1 : 1 ≤ L₀ := one_le_pow₀ (by linarith)
  have hsub : ∀ t : ℕ, ‖∑ n ∈ (cxftsSubCut cut q₀ hq₀ t).indices ⌊X⌋₊,
      (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
        cxftbProj FrP FrN rad o ((intEval P n).toNat + b)‖ ≤
      (5 + 4 * K' * CA) * X ^ (1 - η₁ / 2) := by
    intro t
    set cut' := cxftsSubCut cut q₀ hq₀ t with hcut'
    set F : ℕ → ℂ := fun n => if n ∈ cut'.indices ⌊X⌋₊ then
      (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
        cxftbProj FrP FrN rad o ((intEval P n).toNat + b) else 0 with hFdef
    have hF1 : ∀ n, ‖F n‖ ≤ 1 := by
      intro n
      simp only [hFdef]
      split_ifs
      · exact hterm n
      · simp
    have hF0 : ∀ n, ⌊X⌋₊ < n → F n = 0 := by
      intro n hn
      simp only [hFdef]
      rw [if_neg]
      intro hc'
      have := (hcutsub cut' n hc').2
      omega
    have hsum : ∑ n ∈ cut'.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
        cxftbProj FrP FrN rad o ((intEval P n).toNat + b) = ∑ n ∈ range (⌊X⌋₊ + 1), F n := by
      have hsb : cut'.indices ⌊X⌋₊ ⊆ range (⌊X⌋₊ + 1) := fun n hn =>
        mem_range.2 (Nat.lt_succ_of_le (hcutsub cut' n hn).2)
      rw [← Finset.sum_subset hsb (fun n _ hn => by simp only [hFdef]; rw [if_neg hn])]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [hFdef]
      rw [if_pos hn]
    have hBd : ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X →
        ‖∑ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊, F n‖ ≤ K' * X ^ (1 - η₁) * L₀ := fun Y h1 h2 =>
      hscale X hXX u hu b cut' (cut.residue + (cut.modulus : ℤ) * t)
        (fun n hn => cxfts_subCut_modEq cut hq₀ t hn) Q₀ hQ₀ Y h1 h2
    have hdy := cfOrb_dyadic hX4 F hF1 hF0 _ hBd
    rw [hsum]
    refine hdy.trans ?_
    have hJ := cfOrb_log_count hX4
    have hlg := hlogb (2 * X) (by linarith)
    have hη2 : η₁ / 2 ≤ 1 := by linarith
    have h2X : (2 * X) ^ (η₁ / 2) ≤ 2 * X ^ (η₁ / 2) := by
      rw [Real.mul_rpow (by norm_num) hX0.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ (η₁ / 2) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hη2
        _ = 2 := Real.rpow_one 2
    have hXX' : X ^ (1 - η₁) * X ^ (η₁ / 2) = X ^ (1 - η₁ / 2) := by
      rw [← Real.rpow_add hX0]; ring_nf
    have hsqX : Real.sqrt X ≤ X ^ (1 - η₁ / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h1X : 1 ≤ X ^ (1 - η₁ / 2) := Real.one_le_rpow hX1 (by linarith)
    have hJB : ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * (K' * X ^ (1 - η₁) * L₀) ≤
        4 * K' * CA * X ^ (1 - η₁ / 2) := by
      calc ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * (K' * X ^ (1 - η₁) * L₀) ≤
          (2 * (1 + Real.log (2 * (2 * X)))) * (K' * X ^ (1 - η₁) * L₀) :=
            mul_le_mul_of_nonneg_right hJ (by positivity)
        _ = 2 * K' * X ^ (1 - η₁) * (1 + Real.log (2 * (2 * X))) ^ (A + 1) := by
            rw [hL₀, pow_succ]; ring
        _ ≤ 2 * K' * X ^ (1 - η₁) * (CA * (2 * X) ^ (η₁ / 2)) :=
            mul_le_mul_of_nonneg_left hlg (by positivity)
        _ ≤ 2 * K' * X ^ (1 - η₁) * (CA * (2 * X ^ (η₁ / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2X hCA.le) (by positivity)
        _ = 4 * K' * CA * (X ^ (1 - η₁) * X ^ (η₁ / 2)) := by ring
        _ = 4 * K' * CA * X ^ (1 - η₁ / 2) := by rw [hXX']
    have e : (5 + 4 * K' * CA) * X ^ (1 - η₁ / 2) =
        5 * X ^ (1 - η₁ / 2) + 4 * K' * CA * X ^ (1 - η₁ / 2) := by ring
    rw [e]
    linarith
  -- the sum over the subcuts
  calc ‖∑ t ∈ range q₀, ∑ n ∈ (cxftsSubCut cut q₀ hq₀ t).indices ⌊X⌋₊,
        (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
          cxftbProj FrP FrN rad o ((intEval P n).toNat + b)‖
      ≤ ∑ t ∈ range q₀, ‖∑ n ∈ (cxftsSubCut cut q₀ hq₀ t).indices ⌊X⌋₊,
        (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
          cxftbProj FrP FrN rad o ((intEval P n).toNat + b)‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ range q₀, (5 + 4 * K' * CA) * X ^ (1 - η₁ / 2) :=
        Finset.sum_le_sum fun t _ => hsub t
    _ = C₁ * X ^ (1 - η₁ / 2) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul, hC₁]; ring
    _ ≤ max C₁ (X₂ ^ (η₁ / 2)) * X ^ (1 - η₁ / 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end GelfondSarnak.PisotNumeration
