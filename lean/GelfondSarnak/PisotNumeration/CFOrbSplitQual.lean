import GelfondSarnak.PisotNumeration.CFOrbSplit

/-!
# The qualitative bound on all shifts (nonconstant `P`)

Paper, proof of Theorem `c:finite-state-orbit`, qualitative part: "For an ordinary aperiodic
multiplicative `u`, instead fix `w`. The centred comparison is `o_w(X)` by the preceding
proposition. … The normalized upper limit is therefore `O(H^{−c})`. Let `w → ∞` after the sample
limit."

With the same three-term decomposition as in the power part, at a fixed `w`: the failure term is
`O(XH^{−c₀})` (`CTermMarkerFailure`, part 1, valid once `H ≤ X^{1/(100(A₃+1))}`), the comparison
is `o(X)` (`CFCmpQualStatement` at the fixed cut `L`, valid once `L ≤ δ log_β X`), and the orbit
sums are `(O(H^{−c}) + o(1))X` (`CFOrbOrbitSumQual`). Choosing `w` large first gives `εX`.

* `cfOrb_split_qual`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

/-- The failure term with weights bounded by `G`. -/
theorem cfOrb_fail_sum' (I : Finset ℕ) (g f₁ f₂ : ℕ → ℂ) (fail : ℕ → Prop) [DecidablePred fail]
    {G : ℝ} (hg : ∀ n, ‖g n‖ ≤ G) (h1 : ∀ n, ‖f₁ n‖ ≤ 1) (h2 : ∀ n, ‖f₂ n‖ ≤ 1)
    (heq : ∀ n ∈ I, ¬ fail n → f₁ n = f₂ n) :
    ‖∑ n ∈ I, g n * (f₁ n - f₂ n)‖ ≤ 2 * G * ((I.filter fail).card : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not I fail]
  have h0 : ∑ n ∈ I.filter (fun n => ¬ fail n), ‖g n * (f₁ n - f₂ n)‖ = 0 :=
    Finset.sum_eq_zero fun n hn => by
      have hn' := Finset.mem_filter.1 hn
      rw [heq n hn'.1 hn'.2, sub_self, mul_zero, norm_zero]
  rw [h0, add_zero]
  calc _ ≤ ∑ _n ∈ I.filter fail, 2 * G := Finset.sum_le_sum fun n _ => by
        rw [norm_mul]
        have : ‖f₁ n - f₂ n‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [h1 n, h2 n])
        nlinarith [norm_nonneg (g n), norm_nonneg (f₁ n - f₂ n), hg n]
    _ = 2 * G * ((I.filter fail).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- An integer interval `[m₁, m₂] ⊆ [1, X]` as a progression cut of modulus one. -/
def cfOrbIntervalCut (m₁ m₂ : ℕ) : ProgressionCut := ⟨m₁, m₂, 0, 1, le_rfl⟩

theorem cfOrb_intervalCut_indices {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) {X : ℝ} (hm₂ : (m₂ : ℝ) ≤ X) :
    (cfOrbIntervalCut m₁ m₂).indices ⌊X⌋₊ = Finset.Icc m₁ m₂ := by
  classical
  have hX : m₂ ≤ ⌊X⌋₊ := Nat.le_floor hm₂
  ext n
  simp only [cfOrbIntervalCut, ProgressionCut.indices, Finset.mem_filter, Finset.mem_Icc,
    Nat.cast_one, Int.modEq_one, and_true, Nat.cast_le]
  omega

/-- `(β^w)^{−c} → 0`: for every `δ > 0` it is at most `δ` for all large `w`. -/
theorem cfOrb_pow_neg_small {β : ℝ} (hβ : 1 < β) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ w : ℕ in atTop, (β ^ w) ^ (-c) ≤ δ := by
  have hβ0 : 0 < β := by linarith
  have hr0 : 0 < β ^ (-c) := Real.rpow_pos_of_pos hβ0 _
  have hr1 : β ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hβ (by linarith)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  filter_upwards [ht.eventually (ge_mem_nhds hδ)] with w hw
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le, mul_comm, Real.rpow_mul hβ0.le,
    Real.rpow_natCast]

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]

/-- Paper, c:finite-state-orbit (qualitative part, nonconstant `P`, on the shifts of `a`):
from `WeakFiniteness`, the `o(X)` comparison `CFCmpQualStatement` and the orbit sums
`CFOrbOrbitSumQual`. -/
theorem cfOrb_split_qual (hW : WeakFiniteness)
    (hCmpQ : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) →
      CFCmpQualStatement β)
    (hOrbQ : CFOrbOrbitSumQual) (hP : IsPisot β) (hβ : ∀ m : ℤ, β ≠ m) (c : Fld β)
    (hc : 0 < (c : ℝ)) (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (dir : CReadDir)
    (z : Option ℂ) {h₀ : ℕ} (Φ : (Fin h₀ → ℂ) → ℂ) (hΦ : ∀ y, ‖Φ y‖ ≤ 1) (P : Polynomial ℚ)
    (hint : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) {u : ℕ → ℂ}
    (hu : Morphic.CoprimeMultiplicative u) (hap : Morphic.ProgressionAperiodic u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ b m₁ m₂ : ℕ, 1 ≤ m₁ → (m₂ : ℝ) ≤ X →
      ‖∑ n ∈ Finset.Icc m₁ m₂, u n * cfOrbCyl Φ (cfOrbShift (intEval P n).toNat
          (cfOrbShift b (creadSeq β (c : ℝ) A o dir z)))‖ ≤ ε * X := by
  classical
  have hlc := cfOrb_leading_pos hdeg hnn
  have hβ1 : 1 < β := hP.2.1
  obtain ⟨Cu, hCu⟩ := hap.1
  set Bu := max Cu 1 with hBudef
  have hBu : 0 < Bu := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hu' : ∀ n, ‖u n‖ ≤ Bu := fun n => (hCu n).trans (le_max_left _ _)
  set M := creadHigh A dir with hMdef
  set o' := creadHighOut A o z with ho'def
  set a := creadSeq β (c : ℝ) A o dir z with hadef
  have hword : ∀ u K : ℕ, (u : ℝ) / (c : ℝ) < β ^ (K + 1) →
      a u = o' (M.run (toLetters β (greedyDigitsAt β ((u : ℝ) / (c : ℝ)) K)) M.initial) :=
    fun u K hK => (cread_frames hβ1 hc A o dir z u K hK).1
  obtain ⟨Fr⟩ := exists_pisotFrame (lowFirst M) β hβ1 (g0_spec hP) (Nat.succ_pos _)
  obtain ⟨D₁, hD₁, hD₁i⟩ := cchar_exists_denom c
  obtain ⟨B, t₀, v₀, cmin, hBε, -, -, -, -, -, hterm⟩ :=
    cTermTerminal_holds hW β hP (c : ℝ) hc
  obtain ⟨w₀, hw₀⟩ := hterm h₀
  obtain ⟨c₀, c₁mf, Cmf, hc₀, -, w₀', hmf⟩ := cTermMarkerFailure_holds hW β hP hβ (c : ℝ)
    ⟨c, rfl⟩ hc P hint hdeg hlc _ M Fr B hBε 1 one_pos
  obtain ⟨c₁, C₁, w₁, hc₁, horb⟩ := hOrbQ β hP hβ c hc _ M o' (cfOrb_creadHigh_zero A dir) Fr
    h₀ Φ hΦ P hint hdeg hlc hnn D₁ u hu hap
  set s := P.natDegree with hs
  -- choose `w`
  have hδ1 : 0 < ε / (8 * Bu * (max Cmf 0 + 1)) := by positivity
  have hδ2 : 0 < ε / (4 * (max C₁ 0 + 1)) := by positivity
  obtain ⟨N, hN⟩ := ((cfOrb_pow_neg_small hβ1 hc₀ hδ1).and
    (cfOrb_pow_neg_small hβ1 hc₁ hδ2)).exists_forall_of_atTop
  set w := max N (max w₀ (max w₀' w₁)) with hwdef
  obtain ⟨hw1, hw2⟩ := hN w (le_max_left _ _)
  have hw0 : w₀ ≤ w := (le_max_left _ _).trans (le_max_right _ _)
  have hw0' : w₀' ≤ w := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hw1' : w₁ ≤ w := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set L := cTermL β s w with hLdef
  obtain ⟨δ, X₀c, hδ, hcmp⟩ := hCmpQ β hP hβ c hc _ (lowFirst M) Fr P hint hdeg hlc 0 h₀
    (cfOrbTau h₀) D₁ hD₁ hD₁i Bu (ε / 4) (by positivity)
  obtain ⟨X₀o, hX₀o⟩ := horb w hw1' (ε / 4) (by positivity)
  set E : ℝ := 100 * (cTermA3 β s + 1) with hEdef
  have hE : 0 < E := by positivity
  set X₀ := max (max 2 X₀c) (max X₀o (max (β ^ ((L : ℝ) / δ)) ((β ^ w) ^ E))) with hX₀def
  refine ⟨X₀, fun X hX b m₁ m₂ hm₁ hm₂ => ?_⟩
  have hX2 : 2 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hXc : X₀c ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hXo : X₀o ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXL : β ^ ((L : ℝ) / δ) ≤ X :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hXH : (β ^ w) ^ E ≤ X :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hL : (L : ℝ) ≤ δ * Real.logb β X := by
    have : (L : ℝ) / δ ≤ Real.logb β X := (Real.le_logb_iff_rpow_le hβ1 hX0).2 hXL
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have hH : β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β s + 1))) := by
    have hβw : 0 ≤ β ^ w := pow_nonneg (by linarith) _
    have := Real.rpow_le_rpow (Real.rpow_nonneg hβw _) hXH (show (0 : ℝ) ≤ 1 / E by positivity)
    rwa [← Real.rpow_mul hβw, mul_one_div_cancel hE.ne', Real.rpow_one] at this
  set idx := Finset.Icc m₁ m₂ with hidx
  set R := cfOrbRule M o' Φ with hRdef
  set Y : ℕ → ℂ := fun n => cfOrbCyl Φ (cfOrbShift (intEval P n).toNat (cfOrbShift b a))
    with hYdef
  have hY : ∀ n, ‖Y n‖ ≤ 1 := fun n => hΦ _
  set Fv : ℕ → ℂ := fun n =>
    cfcmpF c (lowFirst M) R (cfOrbTau h₀) D₁ L (((intEval P n + b : ℤ) : ℝ)) with hFvdef
  set Ov : ℕ → ℂ := fun n =>
    cfcmpOrb c Fr R (cfOrbTau h₀) D₁ L (((intEval P n + b : ℤ) : ℝ)) with hOvdef
  change ‖∑ n ∈ idx, u n * Y n‖ ≤ _
  have hdecomp : ∑ n ∈ idx, u n * Y n = ∑ n ∈ idx, u n * (Y n - Fv n) +
      ∑ n ∈ idx, u n * cfcmpSummand c Fr R (cfOrbTau h₀) D₁ L P b 0 n +
      ∑ n ∈ idx, u n * Ov n := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hFvdef, hOvdef, cfcmpSummand, cfcmpDiff, Polynomial.eval_zero, eR,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    ring
  set fail : ℕ → Prop := fun n => ¬ cTermLowSuccess β B (cTermRho Fr) (c : ℝ) 1 s w
    (((intEval P n + b : ℤ) : ℝ)) with hfaildef
  have heq : ∀ n ∈ idx, ¬ fail n → Y n = Fv n := by
    intro n hn hnf
    have hn1 : 1 ≤ n := hm₁.trans (Finset.mem_Icc.1 hn).1
    have hsucc : cTermLowSuccess β B (cTermRho Fr) (c : ℝ) 1 s w
        (((intEval P n + b : ℤ) : ℝ)) := not_not.mp hnf
    obtain ⟨hlow, -, -⟩ := hsucc
    have hcast := cfOrb_cast_eval hnn hn1 b
    set v := (intEval P n).toNat + b with hvdef
    rw [hcast] at hlow
    have h3 := (hw₀ s w hw0 1 one_pos v).2.2 _ M o' Φ a hword
      (cfcmpTop β (Option (S → S) → Option (S → S)) ((v : ℝ) / (c : ℝ)) L)
      (by have := cfOrb_le_top (S := Option (S → S)) (β := β) ((v : ℝ) / (c : ℝ)) L; omega)
      (cfOrb_top_le _ _) hlow
    simp only [hFvdef, hcast]
    rw [cfOrb_cfcmpF_eq c M o' Φ D₁ L v, ← h3]
    simp only [hYdef, cfOrbCyl, cfOrbShift]
    congr 1
    funext j
    congr 1
    omega
  have hT1 : ‖∑ n ∈ idx, u n * (Y n - Fv n)‖ ≤ ε / 4 * X := by
    refine (cfOrb_fail_sum' idx u Y Fv fail hu' hY
      (fun n => cfOrb_norm_cfcmpF_le c M o' hΦ D₁ L _) heq).trans ?_
    have hsub : idx.filter fail ⊆ (Finset.Icc 1 ⌊2 * X⌋₊).filter fail := by
      refine Finset.filter_subset_filter _ fun n hn => ?_
      have := Finset.mem_Icc.1 hn
      refine Finset.mem_Icc.2 ⟨hm₁.trans this.1, this.2.trans ?_⟩
      exact (Nat.le_floor hm₂).trans (Nat.floor_mono (by linarith))
    have hcnt := ((hmf w hw0').1 X hX1 hH b)
    have hcard : (((idx.filter fail).card : ℕ) : ℝ) ≤ Cmf * X * (β ^ w) ^ (-c₀) := by
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) ?_
      convert hcnt using 3
    have hpos : 0 ≤ X * (β ^ w) ^ (-c₀) :=
      mul_nonneg hX0.le (Real.rpow_nonneg (pow_nonneg (by linarith) _) _)
    have hm : Cmf * X * (β ^ w) ^ (-c₀) ≤ (max Cmf 0 + 1) * X * (β ^ w) ^ (-c₀) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [le_max_left Cmf 0]) hpos
    have hsmall : (max Cmf 0 + 1) * (β ^ w) ^ (-c₀) ≤ ε / (8 * Bu) := by
      have hpos' : 0 < max Cmf 0 + 1 := by linarith [le_max_right Cmf 0]
      have := mul_le_mul_of_nonneg_left hw1 hpos'.le
      calc _ ≤ (max Cmf 0 + 1) * (ε / (8 * Bu * (max Cmf 0 + 1))) := this
        _ = ε / (8 * Bu) := by field_simp
    calc 2 * Bu * (((idx.filter fail).card : ℕ) : ℝ)
        ≤ 2 * Bu * ((max Cmf 0 + 1) * X * (β ^ w) ^ (-c₀)) := by gcongr; linarith
      _ = 2 * Bu * X * ((max Cmf 0 + 1) * (β ^ w) ^ (-c₀)) := by ring
      _ ≤ 2 * Bu * X * (ε / (8 * Bu)) := by gcongr
      _ = ε / 4 * X := by field_simp; ring
  have hT2 : ‖∑ n ∈ idx, u n * cfcmpSummand c Fr R (cfOrbTau h₀) D₁ L P b 0 n‖ ≤ ε / 4 * X := by
    have := hcmp X hXc u hu hu' (cfOrbIntervalCut m₁ m₂) (by simpa [cfOrbIntervalCut] using hm₁)
      (by simpa [cfOrbIntervalCut] using hm₂) L hL b R (cfOrbRule_bounded M o' hΦ) 0
      (by simp)
    rwa [cfOrb_intervalCut_indices hm₁ hm₂] at this
  have hT3 : ‖∑ n ∈ idx, u n * Ov n‖ ≤ (C₁ * (β ^ w) ^ (-c₁) + ε / 4) * X :=
    hX₀o X hXo b m₁ m₂ hm₁ hm₂
  have hT3' : (C₁ * (β ^ w) ^ (-c₁) + ε / 4) * X ≤ (ε / 2) * X := by
    have hpos : 0 ≤ (β ^ w) ^ (-c₁) := Real.rpow_nonneg (pow_nonneg (by linarith) _) _
    have h1 : C₁ * (β ^ w) ^ (-c₁) ≤ (max C₁ 0 + 1) * (β ^ w) ^ (-c₁) :=
      mul_le_mul_of_nonneg_right (by linarith [le_max_left C₁ 0]) hpos
    have hpos' : 0 < max C₁ 0 + 1 := by linarith [le_max_right C₁ 0]
    have h2 : (max C₁ 0 + 1) * (β ^ w) ^ (-c₁) ≤ ε / 4 := by
      calc _ ≤ (max C₁ 0 + 1) * (ε / (4 * (max C₁ 0 + 1))) :=
            mul_le_mul_of_nonneg_left hw2 hpos'.le
        _ = ε / 4 := by field_simp
    exact mul_le_mul_of_nonneg_right (by linarith) hX0.le
  rw [hdecomp]
  calc _ ≤ ‖∑ n ∈ idx, u n * (Y n - Fv n)‖ +
        ‖∑ n ∈ idx, u n * cfcmpSummand c Fr R (cfOrbTau h₀) D₁ L P b 0 n‖ +
        ‖∑ n ∈ idx, u n * Ov n‖ := norm_add₃_le
    _ ≤ ε / 4 * X + ε / 4 * X + ε / 2 * X := by linarith
    _ = ε * X := by ring

end GelfondSarnak.PisotNumeration
