import GelfondSarnak.Supplements.PowerCylindersFourier

/-!
# Paper: `b:power-phase-cylinders` (Digit cylinders and fixed power residues)

* Discrepancy of `F(n+j)/q^{L_X} mod 1`: Fourier frequencies `0 < |k| < H = ⌊X^{η/2}⌋` with
  `CylinderFourier` and the arc bound `a:fejer` (`pp_arc_count`) give the error
  `≤ 8 X^{1-η/4} + C X^{1-η/2}` on every subinterval; on `[X, 2X)` normalized by the number of
  points (at least `X/2`). For bounded `X` the trivial bound suffices.
* Fixed modulus `R` (powers): the frequencies `0 < |k| < H` with `H ≍ ε^{-2}` fixed have fixed
  coefficients `λ k / R`; `b:power-phase-single` bounds their sums by `≪ X^{1-δ}` (integers) and
  `≪ X^{1-δ}/log X` (primes). The number of primes in `[X, 2X)` is `≤ 10 X / log X`
  (`a:glob-prime-bounds`).
-/

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped BigOperators

namespace GelfondSarnak.Supplements

open Targets

/-- `2/√H ≤ 4 X^{-η/4}` for `H = ⌊X^{η/2}⌋`. -/
theorem pp_two_div_sqrt_floor {X η : ℝ} (hX : 1 ≤ X) (hη : 0 ≤ η) :
    2 / Real.sqrt (⌊X ^ (η / 2)⌋₊ : ℝ) ≤ 4 * X ^ (-(η / 4)) := by
  have hXpos : 0 < X := by linarith
  have hone : 1 ≤ X ^ (η / 2) := Real.one_le_rpow hX (by linarith)
  have hfl := pp_half_le_floor hone
  have hq : 0 < X ^ (η / 4) := Real.rpow_pos_of_pos hXpos _
  have hsq : (X ^ (η / 4)) ^ 2 = X ^ (η / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; ring_nf
  have hsqrt : X ^ (η / 4) / 2 ≤ Real.sqrt (⌊X ^ (η / 2)⌋₊ : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : (X ^ (η / 4) / 2) ^ 2 ≤ X ^ (η / 2) / 2 := by
      rw [div_pow, hsq]
      have := Real.rpow_nonneg hXpos.le (η / 2)
      linarith
    linarith
  have hpos : 0 < X ^ (η / 4) / 2 := by positivity
  calc 2 / Real.sqrt (⌊X ^ (η / 2)⌋₊ : ℝ) ≤ 2 / (X ^ (η / 4) / 2) :=
        div_le_div_of_nonneg_left (by norm_num) hpos hsqrt
    _ = 4 * X ^ (-(η / 4)) := by
        rw [Real.rpow_neg hXpos.le]; field_simp; ring

/-- Paper: `b:power-phase-cylinders`, proof: the subinterval bound from the Fourier input. -/
theorem cylinder_interval_bound {q : ℕ} {input : AdmissibleInput} {j : ℝ}
    (hF : CylinderFourier q input j) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ (I : Arithmetic.SummationInterval X) (A : ArcSet),
        |(arcCount I.indices
              (fun n => input.eval ((n : ℝ) + j) / (q : ℝ) ^ cylinderLevel q X) A : ℝ) -
            A.length * (I.indices.card : ℝ)| ≤ C * X ^ (1 - κ) := by
  obtain ⟨η, C, X₀, hη, hη40, hC, hbound⟩ := hF
  set X₁ := max X₀ 2 with hX₁
  have hX₁2 : 2 ≤ X₁ := le_max_right _ _
  refine ⟨η / 4, 8 + C + X₁ + 1, by positivity, by linarith, ?_⟩
  intro X hX I A
  have hXpos : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  have hXκ : 1 ≤ X ^ (1 - η / 4) := Real.one_le_rpow hXone (by linarith)
  have hcard := pp_card_le hXpos.le I
  by_cases hXX₁ : X₁ ≤ X
  · have hXX₀ : X₀ ≤ X := (le_max_left _ _).trans hXX₁
    set H : ℕ := ⌊X ^ (η / 2)⌋₊ with hH
    have hone : 1 ≤ X ^ (η / 2) := Real.one_le_rpow hXone (by linarith)
    have hH1 : 0 < H := Nat.floor_pos.mpr hone
    have hHle : (H : ℝ) ≤ X ^ (η / 2) := Nat.floor_le (by linarith)
    have hW : 0 ≤ C * X ^ (1 - η) := by positivity
    have harc := pp_arc_count I.indices
      (fun n => input.eval ((n : ℝ) + j) / (q : ℝ) ^ cylinderLevel q X) hH1 hW
      (fun k hk hkH => by
        apply hbound X hXX₀ I k hk
        have hk' : |(k : ℝ)| < H := by
          rw [← Int.cast_abs]; exact_mod_cast hkH
        exact hk'.le.trans (hHle.trans (Real.rpow_le_rpow_of_exponent_le hXone (by linarith))))
      A
    refine harc.trans ?_
    have h1 : (I.indices.card : ℝ) * (2 / Real.sqrt H) ≤ 8 * X ^ (1 - η / 4) := by
      have h2 := pp_two_div_sqrt_floor hXone hη.le
      rw [← hH] at h2
      have hsplit : X ^ (1 - η / 4) = X * X ^ (-(η / 4)) := by
        rw [sub_eq_add_neg, Real.rpow_add hXpos, Real.rpow_one]
      rw [hsplit]
      calc (I.indices.card : ℝ) * (2 / Real.sqrt H) ≤ (2 * X) * (4 * X ^ (-(η / 4))) :=
            mul_le_mul (by linarith) h2 (by positivity) (by linarith)
        _ = 8 * (X * X ^ (-(η / 4))) := by ring
    have h3 : (H : ℝ) * (C * X ^ (1 - η)) ≤ C * X ^ (1 - η / 4) := by
      calc (H : ℝ) * (C * X ^ (1 - η)) ≤ X ^ (η / 2) * (C * X ^ (1 - η)) :=
            mul_le_mul_of_nonneg_right hHle hW
        _ = C * (X ^ (η / 2) * X ^ (1 - η)) := by ring
        _ = C * X ^ (1 - η / 2) := by rw [← Real.rpow_add hXpos]; ring_nf
        _ ≤ C * X ^ (1 - η / 4) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hXone (by linarith)) hC.le
    have hXk : 0 ≤ X ^ (1 - η / 4) := by positivity
    nlinarith
  · have hXlt : X < X₁ := lt_of_not_ge hXX₁
    calc _ ≤ (I.indices.card : ℝ) := pp_arc_count_trivial _ _ _
      _ ≤ X + 1 := hcard
      _ ≤ (8 + C + X₁ + 1) * 1 := by linarith
      _ ≤ (8 + C + X₁ + 1) * X ^ (1 - η / 4) :=
          mul_le_mul_of_nonneg_left hXκ (by linarith)

/-- Paper: `b:power-phase-cylinders`, first two sentences (discrepancy of digit cylinders). -/
theorem powerPhaseCylindersStatement_holds : PowerPhaseCylindersStatement := by
  intro q hq input j
  obtain ⟨κ, C, hκ, hC, hbound⟩ := cylinder_interval_bound (cylinderFourier_holds hq input j)
  refine ⟨κ, 2 * C, hκ, by linarith, fun X hX => ⟨fun A => ?_, fun I A => ?_⟩⟩
  · have hXpos : 0 < X := by linarith
    have hcardge := dyadicIndices_card_ge hX
    have hcardpos : (0 : ℝ) < (dyadicIndices X).card := by linarith
    have h := hbound X hX (dyadicInterval X) A
    change |(arcCount (dyadicIndices X) _ A : ℝ) - A.length * ((dyadicIndices X).card : ℝ)| ≤
      C * X ^ (1 - κ) at h
    have heq : (arcCount (dyadicIndices X)
          (fun n => input.eval ((n : ℝ) + j) / (q : ℝ) ^ cylinderLevel q X) A : ℝ) /
          ((dyadicIndices X).card : ℝ) - A.length =
        ((arcCount (dyadicIndices X)
          (fun n => input.eval ((n : ℝ) + j) / (q : ℝ) ^ cylinderLevel q X) A : ℝ) -
          A.length * ((dyadicIndices X).card : ℝ)) / ((dyadicIndices X).card : ℝ) := by
      field_simp
    rw [heq, abs_div, abs_of_pos hcardpos, div_le_iff₀ hcardpos]
    have hsplit : X ^ (1 - κ) = X * X ^ (-κ) := by
      rw [sub_eq_add_neg, Real.rpow_add hXpos, Real.rpow_one]
    have hXk : 0 ≤ X ^ (-κ) := Real.rpow_nonneg hXpos.le _
    rw [hsplit] at h
    calc _ ≤ C * (X * X ^ (-κ)) := h
      _ = (2 * C * X ^ (-κ)) * (X / 2) := by ring
      _ ≤ (2 * C * X ^ (-κ)) * ((dyadicIndices X).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcardge (by positivity)
  · have hXpos : 0 < X := by linarith
    have hXk : 0 ≤ X ^ (1 - κ) := Real.rpow_nonneg hXpos.le _
    have h := hbound X hX I A
    nlinarith

/-- Paper: `b:power-phase-cylinders`, power case with a fixed modulus `R`. -/
theorem powerResidueArcsStatement_holds : PowerResidueArcsStatement := by
  intro scale c hs hc hcz j R hR ε hε
  obtain ⟨δ, hδ, hsingle⟩ := powerPhaseSingleStatement_holds c hc hcz
  obtain ⟨C₁, hC₁, hint⟩ := (hsingle j).1
  have hP : ∀ α : ℝ, ∃ Cα : ℝ, 0 < Cα ∧ (α ≠ 0 → ∀ X : ℝ, 2 ≤ X →
      ∀ I : Arithmetic.SummationInterval X,
        ‖∑ p ∈ I.indices.filter Nat.Prime, e (α * ((p : ℝ) + j) ^ c)‖ ≤
          Cα * X ^ (1 - δ) / Real.log X) := by
    intro α
    by_cases hα : α = 0
    · exact ⟨1, one_pos, fun h => absurd hα h⟩
    · obtain ⟨Cα, hCα, h⟩ := (hsingle j).2 α hα
      exact ⟨Cα, hCα, fun _ => h⟩
  choose Cf hCfpos hCf using hP
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set H : ℕ := ⌈1600 / ε ^ 2⌉₊ + 1 with hHdef
  have hHpos : 0 < H := by omega
  have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hHge : 1600 / ε ^ 2 ≤ (H : ℝ) := by
    rw [hHdef]; push_cast; linarith [Nat.le_ceil (1600 / ε ^ 2)]
  have hsqrtH : 40 / ε ≤ Real.sqrt H := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]; norm_num; linarith
  have h2sqrt : 2 / Real.sqrt H ≤ ε / 20 := by
    have hpos : 0 < 40 / ε := by positivity
    calc 2 / Real.sqrt H ≤ 2 / (40 / ε) := div_le_div_of_nonneg_left (by norm_num) hpos hsqrtH
      _ = ε / 20 := by field_simp; ring
  set Csum : ℝ := ∑ k ∈ Finset.Icc (-(H : ℤ)) H, Cf ((k : ℝ) * scale / R) with hCsum
  have hCsumpos : 0 < Csum := by
    apply Finset.sum_pos (fun k _ => hCfpos _) ⟨0, by simp⟩
  have hCk : ∀ k : ℤ, |k| < (H : ℤ) → Cf ((k : ℝ) * scale / R) ≤ Csum := by
    intro k hk
    rw [hCsum]
    have hmem : k ∈ Finset.Icc (-(H : ℤ)) H := by
      rw [Finset.mem_Icc]
      constructor <;> linarith [abs_lt.mp hk]
    exact Finset.single_le_sum (f := fun k : ℤ => Cf ((k : ℝ) * scale / R))
      (fun i _ => (hCfpos _).le) hmem
  -- eventual conditions
  have e1 : ∀ᶠ X : ℝ in atTop, X ^ (-(1 / 5 : ℝ)) ≤ scale / R :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually
      (ge_mem_nhds (by positivity)))
  have e2 : ∀ᶠ X : ℝ in atTop, H * scale / R ≤ X ^ (1 / 5 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have e3 : ∀ᶠ X : ℝ in atTop, 2 * H * (C₁ + Csum) / ε ≤ X ^ δ :=
    (tendsto_rpow_atTop hδ).eventually_ge_atTop _
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2 : ℝ)).and (e1.and (e2.and e3)))
  refine ⟨X₀, fun X hX I A => ?_⟩
  obtain ⟨hX2, hX1, hXH, hXδ⟩ := hX₀ X hX
  have hXpos : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  set φ : ℕ → ℝ := fun n =>
    (AdmissibleInput.power scale c hs hc hcz).eval ((n : ℝ) + j) / (R : ℝ) with hφ
  have hphase : ∀ (k : ℤ) (n : ℕ), e ((k : ℝ) * φ n) =
      e ((k : ℝ) * scale / R * ((n : ℝ) + j) ^ c) := by
    intro k n
    congr 1
    simp only [hφ, AdmissibleInput.eval, Real.rpow_eq_pow]
    ring
  have hXδpos : 0 < X ^ δ := Real.rpow_pos_of_pos hXpos _
  have hsplit : X ^ (1 - δ) * X ^ δ = X := by
    rw [← Real.rpow_add hXpos]; norm_num
  -- `H W ≤ ε X / 2` for `W = C' X^{1-δ}`, `C' ≤ C₁ + Csum`
  have hHW : ∀ C' : ℝ, 0 ≤ C' → C' ≤ C₁ + Csum → (H : ℝ) * (C' * X ^ (1 - δ)) ≤ ε * X / 2 := by
    intro C' hC' hC'le
    have hX1δ : 0 ≤ X ^ (1 - δ) := Real.rpow_nonneg hXpos.le _
    rw [div_le_iff₀ hε] at hXδ
    calc (H : ℝ) * (C' * X ^ (1 - δ)) ≤ (H : ℝ) * ((C₁ + Csum) * X ^ (1 - δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC'le hX1δ) hHR.le
      _ = (2 * H * (C₁ + Csum)) * X ^ (1 - δ) / 2 := by ring
      _ ≤ (X ^ δ * ε) * X ^ (1 - δ) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hXδ hX1δ
      _ = ε * (X ^ (1 - δ) * X ^ δ) / 2 := by ring
      _ = ε * X / 2 := by rw [hsplit]
  constructor
  · -- integers
    have hW : 0 ≤ C₁ * X ^ (1 - δ) := by positivity
    have harc := pp_arc_count I.indices φ hHpos hW (fun k hk hkH => by
      simp_rw [hphase k]
      have hk1 := pp_one_le_abs_int hk
      have hkH' : |(k : ℝ)| ≤ H := by
        rw [← Int.cast_abs]; exact_mod_cast hkH.le
      have habs : |(k : ℝ) * scale / R| = |(k : ℝ)| * scale / R := by
        rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos hRpos]
      apply hint X hX2 _ _ _ I
      · rw [habs]
        refine hX1.trans ?_
        apply div_le_div_of_nonneg_right _ hRpos.le
        exact le_mul_of_one_le_left hs.le hk1
      · rw [habs]
        refine le_trans ?_ hXH
        apply div_le_div_of_nonneg_right _ hRpos.le
        exact mul_le_mul_of_nonneg_right hkH' hs.le) A
    refine harc.trans ?_
    have hcard := pp_card_le hXpos.le I
    have h1 : (I.indices.card : ℝ) * (2 / Real.sqrt H) ≤ ε * X / 2 := by
      calc (I.indices.card : ℝ) * (2 / Real.sqrt H) ≤ (2 * X) * (ε / 20) :=
            mul_le_mul (by linarith) h2sqrt (by positivity) (by linarith)
        _ ≤ ε * X / 2 := by nlinarith
    have h2 := hHW C₁ hC₁.le (by linarith)
    linarith
  · -- primes
    set S := I.indices.filter Nat.Prime with hS
    have hW : 0 ≤ Csum * X ^ (1 - δ) / Real.log X := by positivity
    have harc := pp_arc_count S φ hHpos hW (fun k hk hkH => by
      simp_rw [hphase k]
      have hαne : (k : ℝ) * scale / R ≠ 0 := by
        have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
        positivity
      refine (hCf _ hαne X hX2 I).trans ?_
      apply div_le_div_of_nonneg_right _ hlogX.le
      exact mul_le_mul_of_nonneg_right (hCk k hkH) (Real.rpow_nonneg hXpos.le _)) A
    refine harc.trans ?_
    have hcard := pp_prime_card_le hX2 I
    rw [← hS] at hcard
    have h1 : (S.card : ℝ) * (2 / Real.sqrt H) ≤ ε * X / Real.log X / 2 := by
      calc (S.card : ℝ) * (2 / Real.sqrt H) ≤ (10 * X / Real.log X) * (ε / 20) :=
            mul_le_mul hcard h2sqrt (by positivity) (by positivity)
        _ = ε * X / Real.log X / 2 := by ring
    have h2 : (H : ℝ) * (Csum * X ^ (1 - δ) / Real.log X) ≤ ε * X / Real.log X / 2 := by
      have := hHW Csum hCsumpos.le (by linarith)
      calc (H : ℝ) * (Csum * X ^ (1 - δ) / Real.log X) =
            (H : ℝ) * (Csum * X ^ (1 - δ)) / Real.log X := by ring
        _ ≤ (ε * X / 2) / Real.log X := div_le_div_of_nonneg_right this hlogX.le
        _ = ε * X / Real.log X / 2 := by ring
    linarith

/-- Paper: `b:power-phase-cylinders` (Corollary), both parts. -/
theorem powerCylindersCorollaryStatement_holds : PowerCylindersCorollaryStatement :=
  ⟨powerPhaseCylindersStatement_holds, powerResidueArcsStatement_holds⟩

end GelfondSarnak.Supplements
