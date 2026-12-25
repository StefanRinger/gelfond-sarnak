import GelfondSarnak.PisotNumeration.CFOrbSplit

/-!
# The power bound on all shifts (nonconstant `P`)

Paper, proof of Theorem `c:finite-state-orbit`, quantitative part, for nonconstant `P`: the
three-term decomposition `F = (F − F_L) + (F_L − F̄_L^{orb}) + F̄_L^{orb}` at
`v = P(n) + b`, with the lower-marker identification of Section `c:terminal`
(`cTermTerminal_holds`), the marker-failure count of Lemma `c:marker-failure`
(`cTermMarkerFailure_holds`), Proposition `c:finite-state-comparison` (`CFCmpStatement`) and the
orbit sums (`CFOrbOrbitSum`), at the cut `L = A₃w + ⌊w/3⌋`, `w = ⌊ε log_β X⌋`.

* `cfOrb_split_power`: `|∑_{n ∈ I ∩ 𝒫} u(n) e(Q₀(n)) F(T^{P(n)}T^b a)| ≤ C X^{1−η}` uniformly in
  `b ≥ 0`, for cylinders bounded by one.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Filter Topology GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]

/-- Paper, c:finite-state-orbit (quantitative part, nonconstant `P`, on the shifts of `a`):
from `WeakFiniteness`, the comparison `CFCmpStatement` and the orbit sums `CFOrbOrbitSum`. -/
theorem cfOrb_split_power (hW : WeakFiniteness)
    (hCmp : ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ m : ℤ, β ≠ m) → CFCmpStatement β)
    (hOrb : CFOrbOrbitSum) (hP : IsPisot β) (hβ : ∀ m : ℤ, β ≠ m) (c : Fld β)
    (hc : 0 < (c : ℝ)) (A : Automaton (⌊β⌋₊ + 1) S) (o : S → ℂ) (dir : CReadDir)
    (z : Option ℂ) {h₀ : ℕ} (Φ : (Fin h₀ → ℂ) → ℂ) (hΦ : ∀ y, ‖Φ y‖ ≤ 1) (P : Polynomial ℚ)
    (hint : IntegerValued P) (hdeg : 1 ≤ P.natDegree)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (k : ℕ) :
    ∃ η C : ℝ, 0 < η ∧ ∀ X : ℝ, 2 ≤ X → ∀ b : ℕ, ∀ u : ArithmeticWeight,
      (u = .moebius ∨ u = .liouville) → ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
          cfOrbCyl Φ (cfOrbShift (intEval P n).toNat
            (cfOrbShift b (creadSeq β (c : ℝ) A o dir z)))‖ ≤ C * X ^ (1 - η) := by
  classical
  have hlc := cfOrb_leading_pos hdeg hnn
  have hβ1 : 1 < β := hP.2.1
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
  obtain ⟨c₀, c₁, Cmf, hc₀, -, w₀', hmf⟩ := cTermMarkerFailure_holds hW β hP hβ (c : ℝ)
    ⟨c, rfl⟩ hc P hint hdeg hlc _ M Fr B hBε 1 one_pos
  obtain ⟨ζ, η₁, C₁, hζ, hη₁, hcmp⟩ := hCmp β hP hβ c hc _ (lowFirst M) Fr P hint hdeg hlc k
    h₀ (cfOrbTau h₀) D₁ hD₁ hD₁i
  obtain ⟨ε₀, hε₀, horb⟩ := hOrb β hP hβ c hc _ M o' (cfOrb_creadHigh_zero A dir) Fr h₀ Φ hΦ
    P hint hdeg hlc hnn k D₁
  set s := P.natDegree with hs
  set A3 : ℝ := (cTermA3 β s : ℝ) with hA3def
  have hA3 : (0 : ℝ) ≤ A3 := Nat.cast_nonneg _
  set ε := min ε₀ (min (ζ / (A3 + 1)) (1 / (100 * (A3 + 1)))) with hεdef
  have hε : 0 < ε := lt_min hε₀ (lt_min (div_pos hζ (by linarith)) (by positivity))
  obtain ⟨η₂, C₂, X₀, hη₂, horb'⟩ := horb ε hε (min_le_left _ _)
  obtain ⟨X₁, hX₁2, hX₁⟩ := cfOrb_w_choice hβ1 hε (max w₀ w₀')
  set η := min η₁ (min η₂ (ε * c₀ / 2)) with hηdef
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ (by positivity))
  set X₂ := max X₀ X₁ with hX₂def
  set R := cfOrbRule M o' Φ with hRdef
  set Cm := 2 * max Cmf 0 + max C₁ 0 + max C₂ 0 with hCm
  refine ⟨η, max Cm (X₂ ^ η), hη, fun X hX b u hu cut hcut Q₀ hQ₀ => ?_⟩
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hpow : 0 ≤ X ^ (1 - η) := Real.rpow_nonneg hX0.le _
  set idx := cut.indices ⌊X⌋₊ with hidx
  set g : ℕ → ℂ := fun n => (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) with hgdef
  have hg : ∀ n, ‖g n‖ ≤ 1 := fun n => by
    simp only [hgdef, norm_mul, cchar_norm_eR, mul_one]; exact cfOrb_signed_norm_le hu n
  set Y : ℕ → ℂ := fun n => cfOrbCyl Φ (cfOrbShift (intEval P n).toNat (cfOrbShift b a))
    with hYdef
  have hY : ∀ n, ‖Y n‖ ≤ 1 := fun n => hΦ _
  change ‖∑ n ∈ idx, g n * Y n‖ ≤ _
  by_cases hXX : X < X₂
  · -- small `X`: the trivial bound
    have hcard : (idx.card : ℝ) ≤ X := by
      have h1 : idx ⊆ Finset.Icc 1 ⌊X⌋₊ := fun n hn => by
        simp only [hidx, ProgressionCut.indices, Finset.mem_filter] at hn; exact hn.1
      have h2 := Finset.card_le_card h1
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
      exact (Nat.cast_le.2 h2).trans (Nat.floor_le hX0.le)
    calc ‖∑ n ∈ idx, g n * Y n‖ ≤ ∑ n ∈ idx, ‖g n * Y n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ idx, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
          rw [norm_mul]; nlinarith [hg n, hY n, norm_nonneg (g n), norm_nonneg (Y n)]
      _ = idx.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ X := hcard
      _ = X ^ η * X ^ (1 - η) := by rw [← Real.rpow_add hX0, add_sub_cancel, Real.rpow_one]
      _ ≤ X₂ ^ η * X ^ (1 - η) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpow
  push Not at hXX
  have hX0X : X₀ ≤ X := (le_max_left _ _).trans hXX
  have hX1X : X₁ ≤ X := (le_max_right _ _).trans hXX
  obtain ⟨hww, hwlo, hwhi, hwle⟩ := hX₁ X hX1X
  set w := ⌊ε * Real.logb β X⌋₊ with hwdef
  have hw0 : w₀ ≤ w := le_trans (le_max_left _ _) hww
  have hw0' : w₀' ≤ w := le_trans (le_max_right _ _) hww
  set L := cTermL β s w with hLdef
  have hlog0 : 0 ≤ Real.logb β X := Real.logb_nonneg hβ1 hX1
  have hLw : (L : ℝ) ≤ (A3 + 1) * w := by
    have : L ≤ (cTermA3 β s + 1) * w := by
      simp only [hLdef, cTermL]; have := Nat.div_le_self w 3; nlinarith
    rw [hA3def]
    exact_mod_cast this
  have hL : (L : ℝ) ≤ ζ * Real.logb β X := by
    calc (L : ℝ) ≤ (A3 + 1) * w := hLw
      _ ≤ (A3 + 1) * (ε * Real.logb β X) := by gcongr
      _ ≤ (A3 + 1) * ((ζ / (A3 + 1)) * Real.logb β X) := by
          gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = ζ * Real.logb β X := by field_simp
  have hH : β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β s + 1))) := by
    refine hwhi.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    exact (min_le_right _ _).trans (min_le_right _ _)
  -- the three terms
  set Fv : ℕ → ℂ := fun n =>
    cfcmpF c (lowFirst M) R (cfOrbTau h₀) D₁ L (((intEval P n + b : ℤ) : ℝ)) with hFvdef
  set Ov : ℕ → ℂ := fun n =>
    cfcmpOrb c Fr R (cfOrbTau h₀) D₁ L (((intEval P n + b : ℤ) : ℝ)) with hOvdef
  have hdecomp : ∑ n ∈ idx, g n * Y n = ∑ n ∈ idx, g n * (Y n - Fv n) +
      ∑ n ∈ idx, (u.value n : ℂ) * cfcmpSummand c Fr R (cfOrbTau h₀) D₁ L P b Q₀ n +
      ∑ n ∈ idx, g n * Ov n := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hgdef, hFvdef, hOvdef, cfcmpSummand, cfcmpDiff]
    ring
  -- first term: failures of the lower marker
  set fail : ℕ → Prop := fun n => ¬ cTermLowSuccess β B (cTermRho Fr) (c : ℝ) 1 s w
    (((intEval P n + b : ℤ) : ℝ)) with hfaildef
  have heq : ∀ n ∈ idx, ¬ fail n → Y n = Fv n := by
    intro n hn hnf
    have hn1 := cfOrb_indices_pos cut hn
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
  have hT1 : ‖∑ n ∈ idx, g n * (Y n - Fv n)‖ ≤ 2 * (max Cmf 0 * X * (β ^ w) ^ (-c₀)) := by
    refine (cfOrb_fail_sum idx g Y Fv fail hg hY
      (fun n => cfOrb_norm_cfcmpF_le c M o' hΦ D₁ L _) heq).trans ?_
    have hsub : idx.filter fail ⊆ (Finset.Icc 1 ⌊2 * X⌋₊).filter fail :=
      Finset.filter_subset_filter _ (cfOrb_indices_subset cut hX0.le)
    have hcnt := ((hmf w hw0').1 X hX1 hH b)
    have hcard : (((idx.filter fail).card : ℕ) : ℝ) ≤ Cmf * X * (β ^ w) ^ (-c₀) := by
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) ?_
      convert hcnt using 3
    have hpos : 0 ≤ X * (β ^ w) ^ (-c₀) :=
      mul_nonneg hX0.le (Real.rpow_nonneg (pow_nonneg (by linarith) _) _)
    have : Cmf * X * (β ^ w) ^ (-c₀) ≤ max Cmf 0 * X * (β ^ w) ^ (-c₀) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
    linarith
  have hT2 : ‖∑ n ∈ idx, (u.value n : ℂ) * cfcmpSummand c Fr R (cfOrbTau h₀) D₁ L P b Q₀ n‖ ≤
      C₁ * X ^ (1 - η₁) := by
    rw [hidx, cfOrb_cut_lower_one cut ⌊X⌋₊]
    exact hcmp X hX u { cut with lower := max cut.lower 1 } (le_max_right _ _) hcut L hL b R
      (cfOrbRule_bounded M o' hΦ) Q₀ hQ₀
  have hT3 : ‖∑ n ∈ idx, g n * Ov n‖ ≤ C₂ * X ^ (1 - η₂) := by
    have := horb' X hX0X w hwlo hwhi u hu b cut hcut Q₀ hQ₀
    simpa only [hgdef, hOvdef] using this
  -- the failure term is a power saving
  have hfailpow : X * (β ^ w) ^ (-c₀) ≤ X ^ (1 - η) := by
    have hβw : 0 < X ^ (ε / 2) := Real.rpow_pos_of_pos hX0 _
    have h1 : (β ^ w) ^ (-c₀) ≤ (X ^ (ε / 2)) ^ (-c₀) :=
      Real.rpow_le_rpow_of_nonpos hβw hwlo (by linarith)
    have h2 : X * (X ^ (ε / 2)) ^ (-c₀) = X ^ (1 - ε * c₀ / 2) := by
      rw [← Real.rpow_mul hX0.le, show 1 - ε * c₀ / 2 = 1 + ε / 2 * -c₀ by ring,
        Real.rpow_add hX0, Real.rpow_one]
    calc X * (β ^ w) ^ (-c₀) ≤ X * (X ^ (ε / 2)) ^ (-c₀) :=
          mul_le_mul_of_nonneg_left h1 hX0.le
      _ = X ^ (1 - ε * c₀ / 2) := h2
      _ ≤ X ^ (1 - η) := cfOrb_rpow_mono hX1 ((min_le_right _ _).trans (min_le_right _ _))
  have hp1 : X ^ (1 - η₁) ≤ X ^ (1 - η) := cfOrb_rpow_mono hX1 (min_le_left _ _)
  have hp2 : X ^ (1 - η₂) ≤ X ^ (1 - η) :=
    cfOrb_rpow_mono hX1 ((min_le_right _ _).trans (min_le_left _ _))
  rw [hdecomp]
  calc _ ≤ ‖∑ n ∈ idx, g n * (Y n - Fv n)‖ +
        ‖∑ n ∈ idx, (u.value n : ℂ) * cfcmpSummand c Fr R (cfOrbTau h₀) D₁ L P b Q₀ n‖ +
        ‖∑ n ∈ idx, g n * Ov n‖ := norm_add₃_le
    _ ≤ 2 * (max Cmf 0 * X * (β ^ w) ^ (-c₀)) + C₁ * X ^ (1 - η₁) + C₂ * X ^ (1 - η₂) := by
        gcongr
    _ ≤ 2 * max Cmf 0 * X ^ (1 - η) + max C₁ 0 * X ^ (1 - η) + max C₂ 0 * X ^ (1 - η) := by
        have e1 : 2 * (max Cmf 0 * X * (β ^ w) ^ (-c₀)) =
            2 * max Cmf 0 * (X * (β ^ w) ^ (-c₀)) := by ring
        rw [e1]
        have hm0 : 0 ≤ max Cmf 0 := le_max_right _ _
        have k1 : 2 * max Cmf 0 * (X * (β ^ w) ^ (-c₀)) ≤ 2 * max Cmf 0 * X ^ (1 - η) :=
          mul_le_mul_of_nonneg_left hfailpow (by linarith)
        have k2 : C₁ * X ^ (1 - η₁) ≤ max C₁ 0 * X ^ (1 - η) :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX0.le _)).trans
            (mul_le_mul_of_nonneg_left hp1 (le_max_right _ _))
        have k3 : C₂ * X ^ (1 - η₂) ≤ max C₂ 0 * X ^ (1 - η) :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX0.le _)).trans
            (mul_le_mul_of_nonneg_left hp2 (le_max_right _ _))
        linarith
    _ = Cm * X ^ (1 - η) := by rw [hCm]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hpow

end GelfondSarnak.PisotNumeration
