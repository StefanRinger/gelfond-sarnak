import GelfondSarnak.Transfer.RationalAffineWords

/-!
# Type-II estimate, five-weight transfer, and Corollary `b:rational-affine`

Completes the formal proof of the paper Corollary `b:rational-affine`
(`appendices/integer-affine.tex`):
- `exists_typeII_rationalAffine_estimate`: Type-II estimate for pairwise independent
  bases with `ℓ = 1` and `F(x) = (A / B) x + β`, using `groups = 2`, `L = 1`,
  `N = Y^{τ_II}`, and the unified bad-pair union bound;
- `exists_rationalAffine_five_weight_estimates`: combines dependent bases via
  `exists_polynomial_class_bases`, applies `Arithmetic.common_weight_transfer_progressions`,
  and sums over dyadic blocks via `dyadic_sum_of_large_block_saving`;
- `rationalAffine_digit_words`: exact ordinary and prime-start single-position
  word counts with power saving; GRH is not used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.Transfer

open Classical Filter Polynomial Targets Local Parameters Probability Arithmetic
open GelfondSarnak.PowerTransfer (innerUniformLaw innerUniformLaw_complex_eq_localInnerMean)
open scoped BigOperators ComplexConjugate

noncomputable section

private theorem rationalAffine_localUpper_lb {shape : LocalShape}
    (fixed : LocalFixed shape) {epsilon N : ℝ} (hN1 : 1 ≤ N)
    (a : Fin shape.baseCount) (hQa2 : 2 ≤ localBaseRadix fixed epsilon N a)
    (hwin_eq : fixed.windowLength = rationalAffineWindowLen) :
    N ^ rationalAffineWindowLen ≤
      (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a := by
  have hNpos : 0 < N := by linarith
  have hQaPos : (0 : ℝ) < localBaseRadix fixed epsilon N a := by positivity
  have hlogQa : 0 < Real.log (localBaseRadix fixed epsilon N a : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hQa2)
  have hceil_le : rationalAffineWindowLen * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) ≤
      (localUpperHeight fixed epsilon N a : ℝ) := by
    unfold localUpperHeight; rw [hwin_eq]
    let x : ℝ := rationalAffineWindowLen * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ))
    have h0 : 0 ≤ Int.ceil x := Int.ceil_nonneg (mul_nonneg (by linarith [rationalAffineWindowLen_gt11])
      (div_nonneg (Real.log_nonneg hN1) hlogQa.le))
    have hc : ((Int.ceil x).toNat : ℝ) = (Int.ceil x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
    change x ≤ ((Int.ceil x).toNat : ℝ); rw [hc]; exact Int.le_ceil x
  rw [Real.rpow_def_of_pos hNpos, ← Real.rpow_natCast, Real.rpow_def_of_pos hQaPos]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hceil_le hlogQa.le
  have heq : Real.log (localBaseRadix fixed epsilon N a : ℝ) *
      (rationalAffineWindowLen * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ))) =
      Real.log N * rationalAffineWindowLen := by field_simp [hlogQa.ne']
  linarith

/-- Type-II estimate for pairwise independent bases with `ℓ = 1` and `F(x) = (A/B) x + β`.
Works uniformly across all `U/2 < M`, `U/2 < Y`, `X/4 < M * Y < 2 * X` (`U = X^b`)
using `N = Y^{τ_II}` and `L_* = 10^{14}`. -/
theorem exists_typeII_rationalAffine_estimate
    (classBases : DistinctBases)
    (hindep : ∀ a b, a ≠ b → ¬ MultiplicativelyDependent (classBases.base a) (classBases.base b))
    (star : Fin classBases.count)
    {A : ℤ} (hA : 0 < A) {B : ℕ} (hB : 1 ≤ B) (beta : ℝ) :
    let data := rationalAffineGlobalData classBases
    ∃ (gain C : ℝ), 0 < gain ∧ 0 < C ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ (twist : Polynomial ℝ), twist.natDegree ≤ 1 →
        ∀ (weights : GlobalDigitWeight data), (∀ a j, weights a j 0 = 0) →
          TypeIIEstimate X (X ^ rationalAffineB)
            (X ^ (-gain * carryDefect (classBases.base star) (weights star ⟨0, Nat.zero_lt_one⟩))) C
            (digitWeightGlobalPhase data (rationalAffinePolynomial A B beta).eval
              (fun _ _ => 0) weights twist) := by
  intro data
  let shape := globalLocalShape data 1 2 le_rfl (Or.inr rfl)
  let fixed := rationalAffineLocalFixed shape star rationalAffineWindowLen rationalAffineWindowLen_gt11
  let Λ₀ := baseSeparationGap classBases
  have hΛ₀ : 0 < Λ₀ := baseSeparationGap_pos hindep
  let cap : ℝ := min (1 / 200) (Λ₀ / 100)
  have hcap : 0 < cap := lt_min (by norm_num) (by positivity)
  obtain ⟨hepsPos, hepsCap, cLoc, CLoc, N₀, _, hcLoc, hCLoc, hN₀2, hLocal⟩ :=
    Local.affine_local_at_capped_epsilon fixed rfl hcap
  let epsilon := min (localEpsilon fixed) cap
  have heps200 : epsilon ≤ 1 / 200 := hepsCap.trans (min_le_left _ _)
  have hepsSep : epsilon ≤ Λ₀ / 100 := hepsCap.trans (min_le_right _ _)
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  let P₀ : ℕ := rationalAffinePrefix A B beta
  let αN : ℝ := rationalAffineB * rationalAffineTauII / 2
  have hαN_pos : 0 < αN := by dsimp [αN]; unfold rationalAffineTauII; unfold rationalAffineB; norm_num
  let cMain : ℝ := cLoc * (epsilon / 2) * αN
  have hcMain : 0 < cMain := by dsimp [cMain]; positivity
  let eta : ℝ := min (rationalAffineB / 2) (min ((epsilon / 2) * αN) cMain)
  have heta : 0 < eta := lt_min (by unfold rationalAffineB; norm_num) (lt_min (by positivity) hcMain)
  let Cerror : ℝ := 12 + 2 * (P₀ : ℝ)
  have hgridEv := eventually_rationalAffineGrid fixed hepsPos (heps200.trans (by norm_num)) (fun _ => rfl)
  have hbadEv := eventually_rationalAffine_bad_proportion_le (shape := shape) star rationalAffineWindowLen
    rationalAffineWindowLen_gt11 hepsPos heps200 hindep hepsSep hA hB
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hgridEv
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp hbadEv
  let Nreq : ℝ := max (max (N₀ : ℝ) 16) (max N1 N2)
  have hX_all : ∀ᶠ X : ℝ in atTop,
      16 ≤ X ∧
      2 ≤ X ^ (rationalAffineB / 2) ∧
      Nreq ≤ (X ^ rationalAffineB / 2) ^ rationalAffineTauII ∧
      (4 * X) ^ (100 * rationalAffineTauII) ≤ X ^ rationalAffineB / 2 ∧
      13 * ((A : ℝ) / (B : ℝ)) * X + |beta| ≤
        ((X ^ rationalAffineB / 2) ^ rationalAffineTauII) ^ rationalAffineWindowLen ∧
      X ^ αN ≤ (X ^ rationalAffineB / 2) ^ rationalAffineTauII := by
    have hlowN : Tendsto (fun X : ℝ => (X ^ rationalAffineB / 2) ^ rationalAffineTauII) atTop atTop :=
      (tendsto_rpow_atTop (by unfold rationalAffineTauII; unfold rationalAffineB; norm_num)).comp
        ((tendsto_rpow_atTop (by unfold rationalAffineB; norm_num)).atTop_div_const (by norm_num))
    have hr (p : ℝ) (hp : 0 < p) (c : ℝ) : ∀ᶠ X : ℝ in atTop, c ≤ X ^ p :=
      (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop c)
    filter_upwards [eventually_ge_atTop (16 : ℝ),
      hlowN.eventually (eventually_ge_atTop Nreq),
      hr (rationalAffineB - 100 * rationalAffineTauII)
        (by unfold rationalAffineTauII; unfold rationalAffineB; norm_num) (2 * (4 : ℝ) ^ (100 * rationalAffineTauII)),
      hr 1 (by norm_num) (13 * ((A : ℝ) / (B : ℝ)) + |beta|),
      hr (rationalAffineB / 2) (by unfold rationalAffineB; norm_num) 2]
      with X hX16 hNreq hMdiff hXlin hXb2
    have hXpos : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    refine ⟨hX16, hXb2, hNreq, ?_, ?_, ?_⟩
    · calc (4 * X) ^ (100 * rationalAffineTauII)
          = (4 : ℝ) ^ (100 * rationalAffineTauII) * X ^ (100 * rationalAffineTauII) :=
            Real.mul_rpow (by norm_num) hXpos.le
        _ = (2 * (4 : ℝ) ^ (100 * rationalAffineTauII)) * X ^ (100 * rationalAffineTauII) / 2 := by ring
        _ ≤ X ^ (rationalAffineB - 100 * rationalAffineTauII) * X ^ (100 * rationalAffineTauII) / 2 := by gcongr
        _ = X ^ rationalAffineB / 2 := by rw [← Real.rpow_add hXpos]; congr 2; ring
    · have hbase : X ^ (rationalAffineB / 2) ≤ X ^ rationalAffineB / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        calc X ^ (rationalAffineB / 2) * 2
            ≤ X ^ (rationalAffineB / 2) * X ^ (rationalAffineB / 2) :=
              mul_le_mul_of_nonneg_left hXb2 (by positivity)
          _ = X ^ rationalAffineB := by rw [← Real.rpow_add hXpos]; congr 1; ring
      have hNlb : X ^ αN ≤ (X ^ rationalAffineB / 2) ^ rationalAffineTauII := by
        calc X ^ αN = (X ^ (rationalAffineB / 2)) ^ rationalAffineTauII := by
              dsimp [αN]; rw [← Real.rpow_mul hXpos.le]; congr 1; ring
          _ ≤ (X ^ rationalAffineB / 2) ^ rationalAffineTauII :=
              Real.rpow_le_rpow (by positivity) hbase (by unfold rationalAffineTauII; unfold rationalAffineB; norm_num)
      have hX2 : X ^ (2 : ℝ) ≤ (X ^ αN) ^ rationalAffineWindowLen := by
        rw [← Real.rpow_mul hXpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hX1
          (by dsimp [αN]; unfold rationalAffineTauII rationalAffineB rationalAffineWindowLen; norm_num)
      calc 13 * ((A : ℝ) / (B : ℝ)) * X + |beta|
          ≤ (13 * ((A : ℝ) / (B : ℝ)) + |beta|) * X := by
            have : |beta| ≤ |beta| * X := le_mul_of_one_le_right (abs_nonneg beta) hX1
            linarith
        _ ≤ X * X := mul_le_mul_of_nonneg_right (by rw [Real.rpow_one] at hXlin; exact hXlin) hXpos.le
        _ = X ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ (X ^ αN) ^ rationalAffineWindowLen := hX2
        _ ≤ ((X ^ rationalAffineB / 2) ^ rationalAffineTauII) ^ rationalAffineWindowLen :=
            Real.rpow_le_rpow (by positivity) hNlb (by unfold rationalAffineWindowLen; norm_num)
    · have hbase : X ^ (rationalAffineB / 2) ≤ X ^ rationalAffineB / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        calc X ^ (rationalAffineB / 2) * 2
            ≤ X ^ (rationalAffineB / 2) * X ^ (rationalAffineB / 2) :=
              mul_le_mul_of_nonneg_left hXb2 (by positivity)
          _ = X ^ rationalAffineB := by rw [← Real.rpow_add hXpos]; congr 1; ring
      calc X ^ αN = (X ^ (rationalAffineB / 2)) ^ rationalAffineTauII := by
            dsimp [αN]; rw [← Real.rpow_mul hXpos.le]; congr 1; ring
        _ ≤ (X ^ rationalAffineB / 2) ^ rationalAffineTauII :=
            Real.rpow_le_rpow (by positivity) hbase (by unfold rationalAffineTauII; unfold rationalAffineB; norm_num)
  let gain : ℝ := min cMain (eta / 2) / 2
  refine ⟨gain, (CLoc + Cerror) + 1, div_pos (lt_min hcMain (by positivity)) (by norm_num),
    by dsimp [Cerror]; positivity, ?_⟩
  filter_upwards [hX_all] with X ⟨hX16, hXb2, hNreq_le, hM_pow, hwin_ub, hN_alpha⟩
  intro twist htwist weights hw
  let f := digitWeightGlobalPhase data (rationalAffinePolynomial A B beta).eval (fun _ _ => 0) weights twist
  let defect := carryDefect (classBases.base star) (weights star ⟨0, Nat.zero_lt_one⟩)
  apply typeIIEstimate_of_original_defect_pairs (c := cMain) (eta := eta) (defect := defect)
    (Cmain := CLoc) (Cerror := Cerror) (Cbad := 1) f (by linarith) hcMain heta
    (carryDefect_nonneg _ _) (carryDefect_le_two _ _) hCLoc.le (by dsimp [Cerror]; positivity) (by norm_num)
    (norm_digitWeightGlobalPhase_le_one _ _ _ _ _)
  intro interval M Y hM hY hMU hYU _hXY hYX
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hYR_pos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hMR_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hY_lt_4X : (Y : ℝ) < 4 * X := by
    have hM1 : (1 : ℝ) < M := by
      have h4 : (4 : ℝ) ≤ X ^ rationalAffineB := by
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ X ^ (rationalAffineB / 2) * X ^ (rationalAffineB / 2) := mul_le_mul hXb2 hXb2 (by norm_num) (by positivity)
          _ = X ^ rationalAffineB := by rw [← Real.rpow_add hXpos]; congr 1; ring
      linarith
    have hMY : (Y : ℝ) ≤ (M : ℝ) * (Y : ℝ) := le_mul_of_one_le_left hYR_pos.le hM1.le
    linarith
  let N : ℝ := (Y : ℝ) ^ rationalAffineTauII
  have hN_ge_low : (X ^ rationalAffineB / 2) ^ rationalAffineTauII ≤ N :=
    Real.rpow_le_rpow (by positivity) hYU.le (by unfold rationalAffineTauII; unfold rationalAffineB; norm_num)
  have hN_ge_req : Nreq ≤ N := hNreq_le.trans hN_ge_low
  have hN_ge_N0 : (N₀ : ℝ) ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN_ge_req
  have hN_ge_16 : 16 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN_ge_req
  have hN_ge_N1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_ge_req
  have hN_ge_N2 : N2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_ge_req
  have hNpos : 0 < N := by linarith
  have hN_ge_2 : 2 ≤ N := by linarith
  obtain ⟨grid, hlow, hTlb, hTub, hQub, hQlb, hQa2, hQaUb, hQaLb, hup_le⟩ := hN1 N hN_ge_N1
  have hbadProp := hN2 N hN_ge_N2
  set Q : ℕ := localRadix fixed epsilon N
  have hQref : localBaseRadix fixed epsilon N star = Q :=
    Drawing.localBaseRadix_reference fixed epsilon N
  have hQ2 : 2 ≤ Q := by rw [← hQref]; exact hQa2 star
  have hM_ge_N100 : N ^ (100 : ℝ) ≤ (M : ℝ) := by
    calc N ^ (100 : ℝ)
        = (Y : ℝ) ^ (100 * rationalAffineTauII) := by
          dsimp [N]; rw [← Real.rpow_mul hYR_pos.le]; congr 1; ring
      _ ≤ (4 * X) ^ (100 * rationalAffineTauII) :=
          Real.rpow_le_rpow hYR_pos.le hY_lt_4X.le (by unfold rationalAffineTauII; unfold rationalAffineB; norm_num)
      _ ≤ X ^ rationalAffineB / 2 := hM_pow
      _ ≤ (M : ℝ) := hMU.le
  -- Define bad pairs (m₁, m₂) ∈ [M, 2M)²
  let bad : Finset (ℕ × ℕ) :=
    ((Finset.Ico M (2 * M)).product (Finset.Ico M (2 * M))).filter fun p =>
      rationalAffineBadParam (shape := shape) star rationalAffineWindowLen rationalAffineWindowLen_gt11
        grid A B 1 (fun _ => p.1) p.2
  refine ⟨bad, ?_, ?_⟩
  · have hQ_inv_le : ((Q : ℝ))⁻¹ ≤ X ^ (-eta) := by
      have hQ_lb_X : X ^ ((epsilon / 2) * αN) ≤ (Q : ℝ) := by
        calc X ^ ((epsilon / 2) * αN) = (X ^ αN) ^ (epsilon / 2) := by
              rw [← Real.rpow_mul hXpos.le]; congr 1; ring
          _ ≤ N ^ (epsilon / 2) := Real.rpow_le_rpow (by positivity) (hN_alpha.trans hN_ge_low) (by positivity)
          _ ≤ (Q : ℝ) := hQlb
      have he : eta ≤ (epsilon / 2) * αN := (min_le_right _ _).trans (min_le_left _ _)
      exact (inv_anti₀ (by positivity) hQ_lb_X).trans (by
        rw [← Real.rpow_neg hXpos.le]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have hcard_le : (bad.card : ℝ) ≤ (M : ℝ) ^ 2 * ((Q : ℝ))⁻¹ := by
      have hrow (m1 : ℕ) : (((Finset.Ico M (M + M)).filter fun m2 =>
          rationalAffineBadParam (shape := shape) star rationalAffineWindowLen rationalAffineWindowLen_gt11
            grid A B 1 (fun _ => m1) m2).card : ℝ) ≤ (M : ℝ) * ((Q : ℝ))⁻¹ := by
        have hp := hbadProp grid hlow hTlb hTub hQub hQlb hQa2 hup_le 1 le_rfl
          (by simpa using Real.one_le_rpow (by linarith : 1 ≤ N) (by norm_num : (0 : ℝ) ≤ 1 / 10))
          (fun _ => m1) M M hM hM_ge_N100
        have := (div_le_iff₀ hMR_pos).mp hp
        linarith
      have hsum_eq : (bad.card : ℝ) = ∑ m1 ∈ Finset.Ico M (2 * M),
          (((Finset.Ico M (M + M)).filter fun m2 =>
            rationalAffineBadParam (shape := shape) star rationalAffineWindowLen rationalAffineWindowLen_gt11
              grid A B 1 (fun _ => m1) m2).card : ℝ) := by
        have heq_nat : bad.card = ∑ m1 ∈ Finset.Ico M (2 * M),
            ((Finset.Ico M (M + M)).filter fun m2 =>
              rationalAffineBadParam (shape := shape) star rationalAffineWindowLen rationalAffineWindowLen_gt11
                grid A B 1 (fun _ => m1) m2).card := by
          simp only [bad, Finset.card_filter, Finset.product_eq_sprod, Finset.sum_product, two_mul]
        exact_mod_cast heq_nat
      rw [hsum_eq]
      calc _ ≤ ∑ _m1 ∈ Finset.Ico M (2 * M), (M : ℝ) * ((Q : ℝ))⁻¹ :=
              Finset.sum_le_sum fun m1 _ => hrow m1
        _ = (M : ℝ) * ((M : ℝ) * ((Q : ℝ))⁻¹) := by
              simp [Nat.card_Ico, show 2 * M - M = M by omega]
        _ = (M : ℝ) ^ 2 * ((Q : ℝ))⁻¹ := by ring
    exact hcard_le.trans (mul_le_mul_of_nonneg_left (by simpa using hQ_inv_le) (sq_nonneg _))
  · -- Good pair (m₁, m₂) ∉ bad
    intro m1 hm1 m2 hm2 hgood inner
    have hnotBad : ¬ rationalAffineBadParam (shape := shape) star rationalAffineWindowLen rationalAffineWindowLen_gt11
        grid A B 1 (fun _ => m1) m2 := fun hb =>
      hgood (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm1, hm2⟩, hb⟩)
    have hm1_ge1 : 1 ≤ m1 := by have := (Finset.mem_Ico.mp hm1).1; omega
    have hm2_ge1 : 1 ≤ m2 := by have := (Finset.mem_Ico.mp hm2).1; omega
    let mult : Fin 2 → ℕ := fun g => if g = 0 then m1 else m2
    have hmult1 (g : Fin 2) : 1 ≤ mult g := by dsimp [mult]; split_ifs <;> assumption
    let A_int := naturalIntervalStart inner.indices
    let Len := inner.indices.card
    have hcanon := summationInterval_canonical_Ico inner
    have hLen_le : (Len : ℝ) ≤ (Y : ℝ) := by
      have hsub : inner.indices ⊆ Finset.Ico Y (2 * Y) := by
        intro n hn
        exact Finset.mem_Ico.mpr ⟨by exact_mod_cast inner.lower n hn, by
          have : (n : ℝ) < ((2 * Y : ℕ) : ℝ) := by push_cast; exact inner.upper n hn
          exact_mod_cast this⟩
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Ico]; omega)
    let G : ℕ → ℂ := fun n => f (m1 * n) * conj (f (m2 * n))
    let Ggood : ℕ → ℂ := fun n => if P₀ ≤ n then G n else 0
    have hG_bd (n : ℕ) : ‖G n‖ ≤ 1 := by
      dsimp [G]; rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (norm_digitWeightGlobalPhase_le_one _ _ _ _ _ _) (norm_nonneg _)
        (norm_digitWeightGlobalPhase_le_one _ _ _ _ _ _)
    have hGg_bd (n : ℕ) : ‖Ggood n‖ ≤ 1 := by dsimp [Ggood]; split_ifs; exact hG_bd n; norm_num
    have hY_eta : (Y : ℝ)⁻¹ ≤ X ^ (-eta) := by
      have he : eta ≤ rationalAffineB / 2 := min_le_left _ _
      have hY_lb : X ^ (rationalAffineB / 2) ≤ (Y : ℝ) := by
        have h1 : X ^ (rationalAffineB / 2) ≤ X ^ rationalAffineB / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          calc X ^ (rationalAffineB / 2) * 2
              ≤ X ^ (rationalAffineB / 2) * X ^ (rationalAffineB / 2) :=
                mul_le_mul_of_nonneg_left hXb2 (by positivity)
            _ = X ^ rationalAffineB := by rw [← Real.rpow_add hXpos]; congr 1; ring
        linarith
      exact (inv_anti₀ (Real.rpow_pos_of_pos hXpos _) hY_lb).trans
        (by rw [← Real.rpow_neg hXpos.le]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have hpref_err : ‖(Y : ℂ)⁻¹ * (∑ n ∈ Finset.range Len, G (A_int + n)) -
        (Y : ℂ)⁻¹ * (∑ n ∈ Finset.range Len, Ggood (A_int + n))‖ ≤ (P₀ : ℝ) * X ^ (-eta) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ n ∈ Finset.range Len, (G (A_int + n) - Ggood (A_int + n))‖ ≤ (P₀ : ℝ) := by
        calc _ ≤ ∑ n ∈ Finset.range Len, if A_int + n < P₀ then (1 : ℝ) else 0 := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
              dsimp [Ggood]; split_ifs with h1 h2 <;> try omega
              · rw [sub_self, norm_zero]
              · rw [sub_zero]; exact hG_bd _
          _ = (((Finset.range Len).filter fun n => A_int + n < P₀).card : ℝ) := by simp [Finset.sum_boole]
          _ ≤ (P₀ : ℝ) := by
              have hinj : Function.Injective (fun n : ℕ => A_int + n) := fun _ _ h => Nat.add_left_cancel h
              have hsub : ((Finset.range Len).filter fun n => A_int + n < P₀).image (fun n => A_int + n) ⊆
                  Finset.range P₀ := by
                intro w hw; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
              exact_mod_cast (by
                rw [← Finset.card_image_of_injective _ hinj]
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀))
      calc (Y : ℝ)⁻¹ * _ ≤ (Y : ℝ)⁻¹ * (P₀ : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ X ^ (-eta) * (P₀ : ℝ) := mul_le_mul_of_nonneg_right hY_eta (Nat.cast_nonneg _)
        _ = (P₀ : ℝ) * X ^ (-eta) := mul_comm _ _
    let Z := localOuterLength N
    let T := localInnerLength fixed epsilon N
    have hZ1 : 1 ≤ Z := by
      dsimp [Z, localOuterLength]
      have h1R : (1 : ℝ) ≤ N ^ 2 := by nlinarith
      have : (1 : ℤ) ≤ Int.floor (N ^ 2) := Int.le_floor.mpr (by simpa using h1R)
      omega
    have hT1 : 1 ≤ T := by dsimp [T, localInnerLength]; exact Nat.one_le_pow 300 Q (by omega)
    haveI : Nonempty (Fin Z) := ⟨⟨0, hZ1⟩⟩
    haveI : Nonempty (Fin T) := ⟨⟨0, hT1⟩⟩
    have hZ_ub : (Z : ℝ) ≤ N ^ (2 : ℝ) := by
      dsimp [Z, localOuterLength]
      have h1 : ((Int.floor (N ^ 2)).toNat : ℝ) = (Int.floor (N ^ 2) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
      rw [h1]; simpa [Real.rpow_natCast] using Int.floor_le (N ^ 2)
    have hT_ub : (T : ℝ) ≤ N ^ (2 : ℝ) := by
      dsimp [T, localInnerLength]; rw [Nat.cast_pow]
      calc (Q : ℝ) ^ 300 ≤ (N ^ epsilon) ^ 300 := pow_le_pow_left₀ (by positivity) hQub 300
        _ = N ^ (300 * epsilon) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
        _ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    let H : ℕ := Z + T
    let shift (xt : Fin Z × Fin T) : ℕ := xt.1.val + xt.2.val
    have hshift_le (xt : Fin Z × Fin T) : shift xt ≤ H :=
      Nat.add_le_add xt.1.isLt.le xt.2.isLt.le
    have hH_ub : (H : ℝ) ≤ 2 * (Y : ℝ) ^ (2 * rationalAffineTauII) := by
      dsimp [H]; push_cast
      have hN2_eq : N ^ (2 : ℝ) = (Y : ℝ) ^ (2 * rationalAffineTauII) := by
        dsimp [N]; rw [← Real.rpow_mul hYR_pos.le]; congr 1; ring
      linarith
    have htrans := interval_translation_avg_bound Ggood hGg_bd A_int Len hYR_pos
      (innerUniformLaw Z T) shift H hshift_le
    have htrans_err : (2 * (H : ℝ)) / (Y : ℝ) ≤ 8 * X ^ (-eta) := by
      have hH_div : (2 * (H : ℝ)) / (Y : ℝ) ≤ 4 * (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by
        calc (2 * (H : ℝ)) / (Y : ℝ)
            ≤ 4 * (Y : ℝ) ^ (2 * rationalAffineTauII) / (Y : ℝ) :=
              div_le_div_of_nonneg_right (by linarith [hH_ub]) hYR_pos.le
          _ = 4 * (Y : ℝ) ^ (2 * rationalAffineTauII - 1) := by
              rw [mul_div_assoc, ← Real.rpow_sub_one hYR_pos.ne']
          _ ≤ 4 * (Y : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY)
                  (by unfold rationalAffineTauII; unfold rationalAffineB; norm_num))
                (by norm_num)
      have hY_sqrt : (Y : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * X ^ (-eta) := by
        have h1 : (X ^ rationalAffineB / 2) ^ (-(1 / 2 : ℝ)) ≥ (Y : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hYU.le (by norm_num)
        have h2 : (X ^ rationalAffineB / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 * X ^ (-(rationalAffineB / 2)) := by
          rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by norm_num),
            inv_div, ← Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (by positivity),
            ← Real.rpow_mul hXpos.le]
          congr 2; ring
        have hsq2 : Real.sqrt 2 ≤ 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have he : X ^ (-(rationalAffineB / 2)) ≤ X ^ (-eta) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left (rationalAffineB / 2) (min ((epsilon / 2) * αN) cMain)])
        exact h1.trans (h2.symm ▸ mul_le_mul hsq2 he (by positivity) (by norm_num))
      linarith
    let goodIdx : Finset (Fin Len) := Finset.univ.filter fun i : Fin Len => P₀ ≤ A_int + i.val
    let datum (i : Fin Len) : LocalDatum shape :=
      rationalAffineDatum shape rfl rfl hA hB beta mult hmult1 (A_int + i.val) 1 le_rfl twist htwist
    let localData : LocalData shape Len :=
      { mass := fun i => if i ∈ goodIdx then (Y : ℝ)⁻¹ else 0
        mass_nonneg := fun i => by split_ifs; positivity; exact le_rfl
        datum := datum }
    have hmass_le : (∑ i : Fin Len, localData.mass i) ≤ 6 := by
      calc (∑ i : Fin Len, localData.mass i)
          ≤ ∑ _i : Fin Len, (Y : ℝ)⁻¹ := Finset.sum_le_sum fun i _ => by dsimp [localData]; split_ifs; exact le_rfl; positivity
        _ = (Len : ℝ) / (Y : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ (Y : ℝ) / (Y : ℝ) := by gcongr
        _ = 1 := div_self hYR_pos.ne'
        _ ≤ 6 := by norm_num
    have hlocal_match (i : Fin Len) (hi : i ∈ goodIdx) :
        (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + i.val + shift xt)) =
          localInnerMean fixed epsilon N weights (datum i) := by
      have hP0_i : P₀ ≤ A_int + i.val := (Finset.mem_filter.mp hi).2
      have hn_lt_2Y : A_int + i.val < 2 * Y := by
        have hhi := (hcanon.2 (A_int + i.val) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩)).2
        have hlt : ((A_int + i.val : ℕ) : ℝ) < ((2 * Y : ℕ) : ℝ) := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hhi
        exact_mod_cast hlt
      have hEq (xt : Fin Z × Fin T) :
          Ggood (A_int + i.val + shift xt) =
            e ((datum i).twist.eval ((xt.1.val : ℝ) + ((datum i).step : ℝ) * (xt.2.val : ℝ))) *
              localWindowProduct fixed epsilon N weights (datum i) xt.1.val xt.2.val := by
        have hge : P₀ ≤ A_int + i.val + shift xt := by omega
        have hnn : ∀ g : Fin 2, nonnegativeArgument (rationalAffinePolynomial A B beta).eval
            (mult g * (A_int + i.val + 1 * (xt.1.val + xt.2.val))) := fun g =>
          rationalAffine_nonnegative_after_prefix hA hB beta _ (hge.trans (by
            simpa [shift] using Nat.le_mul_of_pos_left (A_int + i.val + shift xt) (hmult1 g)))
        have hup (g : Fin 2) (a : Fin classBases.count) :
            Int.floor ((rationalAffinePolynomial A B beta).eval
              ((mult g * (A_int + i.val + 1 * (xt.1.val + xt.2.val)) : ℕ) : ℝ)) <
              (localBaseRadix fixed epsilon N a : ℤ) ^ localUpperHeight fixed epsilon N a := by
          have harg_le : ((mult g * (A_int + i.val + 1 * (xt.1.val + xt.2.val)) : ℕ) : ℝ) ≤ 12 * X := by
            have hmg_lt : (mult g : ℝ) < 2 * (M : ℝ) := by
              dsimp [mult]; split_ifs
              · exact_mod_cast (Finset.mem_Ico.mp hm1).2
              · exact_mod_cast (Finset.mem_Ico.mp hm2).2
            have hsh_lt : ((A_int + i.val + 1 * (xt.1.val + xt.2.val) : ℕ) : ℝ) ≤ 3 * (Y : ℝ) := by
              have hH_le : (H : ℝ) ≤ (Y : ℝ) := by
                have h2 := hH_ub
                have hY_ge1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
                have hpow : (Y : ℝ) ^ (2 * rationalAffineTauII) ≤ (Y : ℝ) / 2 := by
                  have := (Real.rpow_le_rpow_of_exponent_le hY_ge1
                    (by unfold rationalAffineTauII; unfold rationalAffineB; norm_num : 2 * rationalAffineTauII ≤ 1 / 2))
                  have hY2 : (2 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
                    have hN_ge4 : 4 ≤ (Y : ℝ) := by
                      have hNY : N ≤ (Y : ℝ) := by
                        dsimp [N]; simpa only [Real.rpow_one] using
                          Real.rpow_le_rpow_of_exponent_le hY_ge1 (by unfold rationalAffineTauII; unfold rationalAffineB; norm_num : rationalAffineTauII ≤ 1)
                      linarith
                    have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4) hN_ge4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
                    have h4sq : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
                      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                      norm_num
                    rwa [h4sq] at this
                  have hsq : (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) = (Y : ℝ) := by
                    rw [← Real.rpow_add hYR_pos]; norm_num
                  have hm := mul_le_mul_of_nonneg_right hY2 (by positivity : 0 ≤ (Y : ℝ) ^ (1 / 2 : ℝ))
                  linarith
                linarith
              have hs1 : (xt.1.val : ℝ) + (xt.2.val : ℝ) ≤ (H : ℝ) := by exact_mod_cast hshift_le xt
              have hn1 : ((A_int + i.val : ℕ) : ℝ) < 2 * (Y : ℝ) := by exact_mod_cast hn_lt_2Y
              push_cast at hn1 ⊢; linarith
            have := mul_le_mul_of_nonneg_left hsh_lt (Nat.cast_nonneg (mult g))
            push_cast at this ⊢
            have h1 : (mult g : ℝ) * (3 * (Y : ℝ)) ≤ (2 * (M : ℝ)) * (3 * (Y : ℝ)) :=
              mul_le_mul_of_nonneg_right hmg_lt.le (by positivity)
            linarith
          have hval_lt : (rationalAffinePolynomial A B beta).eval
              ((mult g * (A_int + i.val + 1 * (xt.1.val + xt.2.val)) : ℕ) : ℝ) <
              (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a := by
            rw [rationalAffinePolynomial_eval]
            have hup_lb : N ^ rationalAffineWindowLen ≤
                (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a :=
              rationalAffine_localUpper_lb fixed (by linarith) a (hQa2 a) rfl
            have hpow_le : ((X ^ rationalAffineB / 2) ^ rationalAffineTauII) ^ rationalAffineWindowLen ≤
                N ^ rationalAffineWindowLen :=
              Real.rpow_le_rpow (by positivity) hN_ge_low (by unfold rationalAffineWindowLen; norm_num)
            have hpos_term : 0 < (A : ℝ) / (B : ℝ) * X := by positivity
            linarith [le_abs_self beta, mul_le_mul_of_nonneg_left harg_le (show 0 ≤ (A : ℝ) / (B : ℝ) by positivity)]
          exact Int.floor_lt.mpr (by simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using hval_lt)
        have hwin := rationalAffine_windowProduct_eq_phase data 2 (Or.inr rfl) rfl star
          rationalAffineWindowLen rationalAffineWindowLen_gt11 hQa2 hA hB beta mult hmult1
          (A_int + i.val) 1 le_rfl twist htwist weights hw xt.1.val xt.2.val hnn hup
        have hprod2 : (∏ g : Fin 2, conjugatePow g.val (f (mult g * (A_int + i.val + 1 * (xt.1.val + xt.2.val))))) =
            G (A_int + i.val + shift xt) := by
          rw [Fin.prod_univ_two]; simp [conjugatePow, mult, G, shift]
        dsimp [Ggood]; rw [ite_eq_left hge, ← hprod2, ← hwin]
      rw [show (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + i.val + shift xt)) =
          (innerUniformLaw Z T).complex (fun xt =>
            e ((datum i).twist.eval ((xt.1.val : ℝ) + ((datum i).step : ℝ) * (xt.2.val : ℝ))) *
              localWindowProduct fixed epsilon N weights (datum i) xt.1.val xt.2.val) from by
          congr 1; funext xt; exact hEq xt]
      exact innerUniformLaw_complex_eq_localInnerMean fixed epsilon N weights (datum i)
    -- Verify root and slope tests from ¬ rationalAffineBadParam
    have href1 : fixed.reference.1 = (1 : Fin 2) := by
      dsimp [fixed, rationalAffineLocalFixed, shape, globalLocalShape]
    have hlead_eq (i : Fin Len) (g : Fin 2) :
        (localData.datum i).leading g =
          (A : ℝ) / (B : ℝ) * (if g = fixed.reference.1 then (1 * m2 : ℝ) else (m1 : ℝ)) := by
      dsimp [localData, datum, rationalAffineDatum, mult]
      rw [href1]; fin_cases g <;> simp
    have hroot_ok (i : Fin Len) (_ : 0 < localData.mass i) : LocalRootTests grid (localData.datum i) := by
      simp only [LocalRootTests, show shape.degree = 1 from rfl, ite_true]
      refine ⟨rfl, fun g a h hh1 hh2 k l hk hl1 hl2 => ?_⟩
      by_contra hlt; push Not at hlt
      apply hnotBad; left
      refine ⟨g, a, h, hh1, hh2, k, l, hk, hl1, hl2, ?_⟩
      have hexpr : localRootExpression grid (localData.datum i) g a h k l =
          (k : ℝ) * (localData.datum i).leading g / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
          (l : ℝ) * (localData.datum i).leading fixed.reference.1 / (grid.targetModulus : ℝ) := by
        unfold localRootExpression; dsimp [localData, datum, rationalAffineDatum]
        simp only [Nat.cast_one, one_pow, one_mul]; ring
      rw [hexpr, hlead_eq i g, hlead_eq i fixed.reference.1, ite_eq_left rfl] at hlt
      simpa using hlt
    have hslope_ok : LocalSlopeTests grid localData
        (fun i _ label => (localData.datum i).leading label.1) := by
      refine ⟨∅, by simp [localEventMass]; exact div_nonneg fixed.badBound_pos.le (Nat.cast_nonneg _), fun i _ x _ label h hh1 hh2 => ?_⟩
      constructor
      · intro hnear k hk1 hk2
        by_contra hlt; push Not at hlt
        apply hnotBad; right; left
        have hg_eq : label.1 = fixed.reference.1 := (fixed.retained_group_base label hnear.1).1
        have ha_eq : label.2.1 = star := (fixed.retained_group_base label hnear.1).2
        refine ⟨h, hh1, ha_eq ▸ hh2, hnear.2, k, hk1, hk2, ?_⟩
        rw [hlead_eq i label.1, ite_eq_left hg_eq] at hlt
        simpa [ha_eq] using hlt
      · intro hnot k l hk1 hk2 hl1 hl2
        by_contra hlt; push Not at hlt
        apply hnotBad; right; right
        have hnot' : ¬ (label.1 = fixed.reference.1 ∧ label.2.1 = star ∧
            |(h : ℤ) - (grid.retainedHeight : ℤ)| ≤ 8) := by
          rintro ⟨hg, ha, hd⟩
          apply hnot; refine ⟨?_, hd⟩
          have hmem : label = fixed.reference := by
            rcases label with ⟨lg, la, lj⟩
            dsimp only at hg ha
            have h1 : lj.val = 0 := Nat.lt_one_iff.mp (by simpa [shape, globalLocalShape, data, rationalAffineGlobalData] using lj.isLt)
            have h2 : fixed.reference.2.2.val = 0 := Nat.lt_one_iff.mp (by simpa [shape, globalLocalShape, data, rationalAffineGlobalData] using fixed.reference.2.2.isLt)
            refine Prod.ext hg (Sigma.ext ha ?_)
            exact (Fin.heq_ext_iff (congrArg shape.positionCount ha)).mpr (h1.trans h2.symm)
          rw [hmem]; exact fixed.reference_mem
        refine ⟨label.1, label.2.1, h, hh1, hh2, hnot', k, l, hk1, hk2, hl1, hl2, ?_⟩
        rw [hlead_eq i label.1, hlead_eq i fixed.reference.1, ite_eq_left rfl] at hlt
        dsimp only [fixed, epsilon, N] at hlt ⊢
        simpa using hlt
    have hhyp : LocalHypotheses grid localData :=
      ⟨hmass_le,
       fun i hi => ⟨by simp only [localData, datum, rationalAffineDatum, Nat.cast_one]; exact Real.one_le_rpow (by linarith [hN_ge_16]) (by norm_num),
         hroot_ok i hi⟩,
       ⟨fun i _ label => (localData.datum i).leading label.1,
         rationalAffine_localAffineForm grid localData (fun _ => rfl)
           (fun i label z => by dsimp [localData, datum, rationalAffineDatum]; simp; ring),
         hslope_ok⟩,
       rationalAffine_localOffsetTests star _ _ grid localData⟩
    have hloc := (hLocal N hN_ge_N0).2 grid weights hw Len localData hhyp (fun _ => 1) (fun _ => by norm_num)
    simp only [localContractionQuantity, one_mul] at hloc
    have hmain_eq :
        ‖(Y : ℂ)⁻¹ * (∑ n ∈ Finset.range Len, (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + n + shift xt)))‖ ≤
          CLoc * (Q : ℝ) ^ (-cLoc * defect) + (P₀ : ℝ) * X ^ (-eta) := by
      have hsplit : (∑ n ∈ Finset.range Len, (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + n + shift xt))) =
          (∑ i : Fin Len, (if i ∈ goodIdx then
            (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + i.val + shift xt)) else 0)) +
          (∑ i : Fin Len, (if i ∉ goodIdx then
            (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + i.val + shift xt)) else 0)) := by
        rw [← Finset.sum_add_distrib, Finset.sum_range (fun n =>
          (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + n + shift xt)))]
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
      have hbad_tail : ‖(Y : ℂ)⁻¹ * ∑ i : Fin Len, (if i ∉ goodIdx then
          (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + i.val + shift xt)) else 0)‖ ≤
          (P₀ : ℝ) * X ^ (-eta) := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hcard : ‖∑ i : Fin Len, (if i ∉ goodIdx then
            (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + i.val + shift xt)) else 0)‖ ≤ (P₀ : ℝ) := by
          calc _ ≤ ∑ i : Fin Len, if i ∉ goodIdx then (1 : ℝ) else 0 := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                split_ifs
                · simp
                · exact (innerUniformLaw Z T).norm_complex_le_const _ 1 (fun _ => hGg_bd _)
            _ = ((Finset.univ.filter fun i : Fin Len => i ∉ goodIdx).card : ℝ) := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ (P₀ : ℝ) := by
                have hinj : Function.Injective (fun i : Fin Len => A_int + i.val) :=
                  fun _ _ h => Fin.ext (Nat.add_left_cancel h)
                have hsub : (Finset.univ.filter fun i : Fin Len => i ∉ goodIdx).image
                    (fun i : Fin Len => A_int + i.val) ⊆ Finset.range P₀ := by
                  intro w hw; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
                  have : ¬ P₀ ≤ A_int + i.val := by simpa [goodIdx] using (Finset.mem_filter.mp hi).2
                  exact Finset.mem_range.mpr (by omega)
                exact_mod_cast (by
                  rw [← Finset.card_image_of_injective _ hinj]
                  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀))
        exact (mul_le_mul_of_nonneg_left hcard (by positivity)).trans
          ((mul_le_mul_of_nonneg_right hY_eta (Nat.cast_nonneg P₀)).trans_eq (mul_comm _ _))
      have hgood_bound : ‖(Y : ℂ)⁻¹ * ∑ i : Fin Len, (if i ∈ goodIdx then
          (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + i.val + shift xt)) else 0)‖ ≤
          CLoc * (Q : ℝ) ^ (-cLoc * defect) := by
        have heq : (Y : ℂ)⁻¹ * ∑ i : Fin Len, (if i ∈ goodIdx then
              (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + i.val + shift xt)) else 0) =
            ∑ i : Fin Len, (localData.mass i : ℂ) * localInnerMean fixed epsilon N weights (datum i) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          by_cases hi : i ∈ goodIdx
          · simp [localData, hi, hlocal_match i hi]
          · simp [localData, hi]
        rw [heq]
        refine (norm_sum_le _ _).trans ?_
        have : ∀ i : Fin Len, ‖(localData.mass i : ℂ) * localInnerMean fixed epsilon N weights (datum i)‖ =
            localData.mass i * ‖localInnerMean fixed epsilon N weights (datum i)‖ := fun i => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (localData.mass_nonneg i)]
        simp_rw [this]; exact hloc
      rw [hsplit, mul_add]
      exact (norm_add_le _ _).trans (add_le_add hgood_bound hbad_tail)
    have hQ_pow : (Q : ℝ) ^ (-cLoc * defect) ≤ X ^ (-cMain * defect) := by
      have hdef : 0 ≤ defect := carryDefect_nonneg _ _
      have hQ_lb_X : X ^ ((epsilon / 2) * αN) ≤ (Q : ℝ) := by
        calc X ^ ((epsilon / 2) * αN) = (X ^ αN) ^ (epsilon / 2) := by
              rw [← Real.rpow_mul hXpos.le]; congr 1; ring
          _ ≤ N ^ (epsilon / 2) := Real.rpow_le_rpow (by positivity) (hN_alpha.trans hN_ge_low) (by positivity)
          _ ≤ (Q : ℝ) := hQlb
      calc (Q : ℝ) ^ (-cLoc * defect)
          ≤ (X ^ ((epsilon / 2) * αN)) ^ (-cLoc * defect) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hQ_lb_X (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcLoc.le) hdef)
        _ = X ^ (-cMain * defect) := by
            dsimp [cMain]; rw [← Real.rpow_mul hXpos.le]; congr 1; ring
    let u0 := (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range Len, G (A_int + n)
    let u1 := (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range Len, Ggood (A_int + n)
    let u2 := (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range Len, (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + n + shift xt))
    have hcomb : ‖u0‖ ≤ CLoc * X ^ (-cMain * defect) + Cerror * X ^ (-eta) := by
      have h1 : ‖u0‖ ≤ ‖u2‖ + ‖u0 - u1‖ + ‖u1 - u2‖ := by
        have ha : ‖u0‖ ≤ ‖u2‖ + ‖u0 - u2‖ := by
          have := norm_add_le u2 (u0 - u2); rwa [add_sub_cancel] at this
        have hb := norm_sub_le_norm_sub_add_norm_sub u0 u1 u2
        linarith only [ha, hb]
      have h01 : ‖u0 - u1‖ ≤ (P₀ : ℝ) * X ^ (-eta) := hpref_err
      have h12 : ‖u1 - u2‖ ≤ 2 * (H : ℝ) / (Y : ℝ) := htrans
      have hu2 : ‖u2‖ ≤ CLoc * (Q : ℝ) ^ (-cLoc * defect) + (P₀ : ℝ) * X ^ (-eta) := hmain_eq
      have hCL := mul_le_mul_of_nonneg_left hQ_pow hCLoc.le
      have hXnn : (0 : ℝ) ≤ X ^ (-eta) := Real.rpow_nonneg hXpos.le _
      have hP0nn : (0 : ℝ) ≤ (P₀ : ℝ) * X ^ (-eta) := mul_nonneg (Nat.cast_nonneg _) hXnn
      dsimp [Cerror]; linarith only [h1, h01, h12, hu2, hCL, htrans_err, hXnn, hP0nn]
    have hsum_eq : (∑ n ∈ inner.indices, G n) = ∑ n ∈ Finset.range Len, G (A_int + n) := by
      rw [hcanon.1]
      refine Finset.sum_bij (fun n _ => n - A_int) ?_ ?_ ?_ ?_
      · intro n hn; have := Finset.mem_Ico.mp hn; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
      · intro k hk; have := Finset.mem_range.mp hk; exact ⟨A_int + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; have := Finset.mem_Ico.mp hn; congr 1; omega
    change ‖∑ n ∈ inner.indices, G n‖ ≤ _
    rw [hsum_eq]
    have hscaled := mul_le_mul_of_nonneg_left hcomb hYR_pos.le
    have hnorm_eq : (Y : ℝ) * ‖u0‖ = ‖∑ n ∈ Finset.range Len, G (A_int + n)‖ := by
      dsimp [u0]; rw [norm_mul, norm_inv, Complex.norm_natCast,
        ← mul_assoc, mul_inv_cancel₀ hYR_pos.ne', one_mul]
    rw [hnorm_eq] at hscaled
    calc _ ≤ (Y : ℝ) * (CLoc * X ^ (-cMain * defect) + Cerror * X ^ (-eta)) := hscaled
      _ = CLoc * (Y : ℝ) * X ^ (-cMain * defect) + Cerror * (Y : ℝ) * X ^ (-eta) := by ring

/-- Paper: Corollary `b:rational-affine` (`appendices/integer-affine.tex`). The ordinary and
prime-start single-position (`ℓ = 1`) joint digit-sum word counts along `F(x) = (A / B) x + β`
(`A > 0`, `B ≥ 1`, `β ∈ ℝ`) satisfy the power-saving asymptotic of `MainConclusion`, with no
independence or coprimality requirement between the distinct bases. GRH is not used. -/
theorem rationalAffine_digit_words (bases : DistinctBases)
    (modulus : Fin bases.count → ℕ) (hmod : ∀ i, 2 ≤ modulus i)
    (hcop : ∀ i, Nat.Coprime (modulus i) (bases.base i - 1))
    {A : ℤ} (hA : 0 < A) {B : ℕ} (hB : 1 ≤ B) (beta : ℝ) :
    ∃ (eta C : ℝ) (N₀ : ℕ),
      0 < eta ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (word : (i : Fin bases.count) → ZMod (modulus i)),
          |(((Finset.Icc 1 N).filter fun n =>
              nonnegativeArgument (rationalAffinePolynomial A B beta).eval n ∧
              ∀ i, (floorDigitSum (bases.base i) (rationalAffinePolynomial A B beta).eval n :
                ZMod (modulus i)) = word i).card : ℝ) -
            (N : ℝ) * ∏ i : Fin bases.count, ((modulus i : ℝ))⁻¹| ≤
              C * Real.rpow (N : ℝ) (1 - eta) ∧
          |(((Finset.Icc 1 N).filter fun n =>
              Nat.Prime n ∧
              nonnegativeArgument (rationalAffinePolynomial A B beta).eval n ∧
              ∀ i, (floorDigitSum (bases.base i) (rationalAffinePolynomial A B beta).eval n :
                ZMod (modulus i)) = word i).card : ℝ) -
            (primeCount N : ℝ) * ∏ i : Fin bases.count, ((modulus i : ℝ))⁻¹| ≤
              C * Real.rpow (N : ℝ) (1 - eta) / Real.log (N : ℝ) := by
  let data := rationalAffineGlobalData bases
  let pos0 : GlobalPosition data := fun _ _ => 0
  have hpos0_inj (a : Fin data.bases.count) : Function.Injective (pos0 a) :=
    fun x y _ => Fin.ext (by
      have h1 : x.val = 0 := Nat.lt_one_iff.mp (by simpa [data, rationalAffineGlobalData] using x.isLt)
      have h2 : y.val = 0 := Nat.lt_one_iff.mp (by simpa [data, rationalAffineGlobalData] using y.isLt)
      rw [h1, h2])
  obtain ⟨classBases, classOf, root, period, exponent, blockLength,
    hclass, _, hroot, hexponent, hperiod, _, _, hdivisor, hbase, hradix, hblock, hcommonRadix, hindep⟩ :=
    exists_polynomial_class_bases bases
  let classData := rationalAffineGlobalData classBases
  let profile := actualMergedProfile data classOf hclass pos0
  let profileData := mergedProfileGlobalData data classBases profile
  -- For every class c, mergedClassPositionCount data classOf pos0 c = 1
  have hcount1 (c : Fin classBases.count) :
      mergedClassPositionCount data classOf pos0 c = 1 := by
    have hset : mergedClassPositions data classOf pos0 c = {0} := by
      ext m; rw [mem_mergedClassPositions_iff_key, Finset.mem_singleton]
      constructor
      · rintro hkey
        obtain ⟨⟨a, j⟩, hkm⟩ := (mem_originalMergeKeys_iff data classOf pos0 (c, m)).mp hkey
        have hm := congrArg Prod.snd hkm
        simpa [originalMergeKey, pos0] using hm.symm
      · intro hm; subst hm
        obtain ⟨a, ha⟩ := hclass c
        exact (mem_originalMergeKeys_iff data classOf pos0 (c, 0)).mpr
          ⟨⟨a, ⟨0, Nat.zero_lt_one⟩⟩, Prod.ext ha rfl⟩
    simp [mergedClassPositionCount, hset]
  -- Uniform Type-I and Type-II constants for the finitely many `star : Fin classBases.count`
  have hstar_all (star : Fin classBases.count) :
      ∃ (gain C : ℝ), 0 < gain ∧ gain ≤ 1 / 8 ∧ 1 ≤ C ∧
        ∀ᶠ X : ℝ in atTop,
          ∀ (twist : Polynomial ℝ), twist.natDegree ≤ 1 →
          ∀ (weights : GlobalDigitWeight classData), (∀ a j, weights a j 0 = 0) →
            TypeIEstimate X (X ^ rationalAffineB)
              (X ^ (-gain * carryDefect (classBases.base star) (weights star ⟨0, Nat.zero_lt_one⟩))) C
              (digitWeightGlobalPhase classData (rationalAffinePolynomial A B beta).eval
                (fun _ _ => 0) weights twist) ∧
            TypeIIEstimate X (X ^ rationalAffineB)
              (X ^ (-gain * carryDefect (classBases.base star) (weights star ⟨0, Nat.zero_lt_one⟩))) C
              (digitWeightGlobalPhase classData (rationalAffinePolynomial A B beta).eval
                (fun _ _ => 0) weights twist) := by
    obtain ⟨gI, CI, hgI, hCI, hI⟩ := exists_typeI_rationalAffine_estimate classBases hindep star hA hB beta
    obtain ⟨gII, CII, hgII, hCII, hII⟩ := exists_typeII_rationalAffine_estimate classBases hindep star hA hB beta
    let g := min (1 / 8 : ℝ) (min gI gII)
    let C := 1 + CI + CII
    refine ⟨g, C, lt_min (by norm_num) (lt_min hgI hgII), min_le_left _ _, by dsimp [C]; linarith, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ), hI, hII] with X hX hIX hIIX
    intro twist htwist weights hw
    let d := carryDefect (classBases.base star) (weights star ⟨0, Nat.zero_lt_one⟩)
    have hd : 0 ≤ d := carryDefect_nonneg _ _
    have h1 := hIX twist htwist weights hw
    have h2 := hIIX twist htwist weights hw
    refine ⟨typeIEstimate_mono_original_parameters (by linarith) (by positivity) le_rfl (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hX (by
          have := (min_le_right (1 / 8 : ℝ) (min gI gII)).trans (min_le_left _ _); nlinarith))
        hCI.le (by dsimp [C]; linarith) h1,
      typeIIEstimate_mono_original_parameters (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hX (by
          have := (min_le_right (1 / 8 : ℝ) (min gI gII)).trans (min_le_right _ _); nlinarith))
        (by dsimp [C]; linarith) h2⟩
  choose gStar CStar hgStar_pos hgStar_le hCStar_ge hStar_ev using hstar_all
  let gMin : ℝ := Finset.univ.inf' ⟨⟨0, classBases.count_pos⟩, Finset.mem_univ _⟩ gStar
  let CMax : ℝ := Finset.univ.sup' ⟨⟨0, classBases.count_pos⟩, Finset.mem_univ _⟩ CStar
  have hgMin_pos : 0 < gMin := (Finset.lt_inf'_iff _).mpr fun s _ => hgStar_pos s
  have hgMin_le8 : gMin ≤ 1 / 8 := (Finset.inf'_le gStar (Finset.mem_univ ⟨0, classBases.count_pos⟩)).trans (hgStar_le _)
  have hCMax_ge1 : 1 ≤ CMax := (hCStar_ge ⟨0, classBases.count_pos⟩).trans (Finset.le_sup' CStar (Finset.mem_univ _))
  -- Global quadratic-defect gain
  let gain : ℝ := min 1 (mergedGlobalGain root period gMin)
  have hgain_pos : 0 < gain := lt_min one_pos (mergedGlobalGain_pos root period hgMin_pos)
  -- Defect gap across all nonzero finite Fourier frequencies
  letI (i : Fin bases.count) : NeZero (modulus i) := ⟨by have := hmod i; omega⟩
  let Freq := (i : Fin bases.count) → ZMod (modulus i)
  let toGlobalFreq (freq : Freq) : GlobalFrequency data :=
    fun i _ => ((freq i).val : ℝ) / (modulus i : ℝ)
  have hfreq_gap : ∃ gap : ℝ, 0 < gap ∧ ∀ freq : Freq, freq ≠ 0 →
      gap ≤ globalDefect data (toGlobalFreq freq) := by
    have hpos (freq : Freq) (hf : freq ≠ 0) : 0 < globalDefect data (toGlobalFreq freq) := by
      have hex : ∃ i : Fin bases.count, freq i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hf (funext hnone)
      obtain ⟨i, hi⟩ := hex
      exact (circleNorm_coprime_frequency_pos (bases.base_ge_two i) (hcop i) (freq i) hi).trans_le
        (globalDefect_ge_component data (toGlobalFreq freq) i ⟨0, Nat.zero_lt_one⟩)
    obtain ⟨gap, hgap, hbd⟩ := exists_positive_lower_bound
      ((Finset.univ : Finset Freq).erase 0)
      (fun freq => globalDefect data (toGlobalFreq freq))
      (fun freq hf => hpos freq (Finset.ne_of_mem_erase hf))
    exact ⟨gap, hgap, fun freq hf => hbd freq (Finset.mem_erase.mpr ⟨hf, Finset.mem_univ _⟩)⟩
  obtain ⟨gap, hgap_pos, hgap_le⟩ := hfreq_gap
  let eta0 : ℝ := gain * gap ^ 2
  have heta0_pos : 0 < eta0 := by dsimp [eta0]; positivity
  have heta0_le : eta0 ≤ 1 / 4 := by
    have hg1 : gain ≤ 1 := min_le_left _ _
    have hgap1 : gap ≤ 1 / 2 := by
      obtain ⟨i, hi⟩ : ∃ i : Fin bases.count, (1 : ZMod (modulus i)) ≠ 0 := by
        refine ⟨⟨0, bases.count_pos⟩, ?_⟩
        intro h
        have hv : (1 : ZMod (modulus ⟨0, bases.count_pos⟩)).val = (0 : ZMod (modulus ⟨0, bases.count_pos⟩)).val :=
          congrArg ZMod.val h
        rw [ZMod.val_one'' (Nat.lt_of_lt_of_le (by decide : 1 < 2) (hmod ⟨0, bases.count_pos⟩)).ne', ZMod.val_zero] at hv
        exact one_ne_zero hv
      let f1 : Freq := fun j => if j = i then 1 else 0
      have hf1 : f1 ≠ 0 := fun hz => hi (by
        have h := congrFun hz i
        change (if i = i then (1 : ZMod (modulus i)) else 0) = 0 at h
        rwa [ite_eq_left rfl] at h)
      exact (hgap_le f1 hf1).trans (globalDefect_bounds data (toGlobalFreq f1)).2
    dsimp [eta0]; nlinarith
  -- Transfer all 5 weights on every large dyadic block for every nonzero frequency
  have hX_all : ∀ᶠ X : ℝ in atTop,
      3 ≤ X ∧ 1 ≤ X ^ rationalAffineB ∧ X ^ rationalAffineB ≤ X ^ (1 / 4 : ℝ) ∧
      ∀ s : Fin classBases.count,
        ∀ (twist : Polynomial ℝ), twist.natDegree ≤ 1 →
        ∀ (weights : GlobalDigitWeight classData), (∀ a j, weights a j 0 = 0) →
          TypeIEstimate X (X ^ rationalAffineB)
            (X ^ (-gStar s * carryDefect (classBases.base s) (weights s ⟨0, Nat.zero_lt_one⟩))) (CStar s)
            (digitWeightGlobalPhase classData (rationalAffinePolynomial A B beta).eval
              (fun _ _ => 0) weights twist) ∧
          TypeIIEstimate X (X ^ rationalAffineB)
            (X ^ (-gStar s * carryDefect (classBases.base s) (weights s ⟨0, Nat.zero_lt_one⟩))) (CStar s)
            (digitWeightGlobalPhase classData (rationalAffinePolynomial A B beta).eval
              (fun _ _ => 0) weights twist) := by
    have hall : ∀ᶠ X : ℝ in atTop, ∀ s : Fin classBases.count,
        ∀ (twist : Polynomial ℝ), twist.natDegree ≤ 1 →
        ∀ (weights : GlobalDigitWeight classData), (∀ a j, weights a j 0 = 0) →
          TypeIEstimate X (X ^ rationalAffineB)
            (X ^ (-gStar s * carryDefect (classBases.base s) (weights s ⟨0, Nat.zero_lt_one⟩))) (CStar s)
            (digitWeightGlobalPhase classData (rationalAffinePolynomial A B beta).eval
              (fun _ _ => 0) weights twist) ∧
          TypeIIEstimate X (X ^ rationalAffineB)
            (X ^ (-gStar s * carryDefect (classBases.base s) (weights s ⟨0, Nat.zero_lt_one⟩))) (CStar s)
            (digitWeightGlobalPhase classData (rationalAffinePolynomial A B beta).eval
              (fun _ _ => 0) weights twist) :=
      eventually_all.mpr hStar_ev
    filter_upwards [eventually_ge_atTop (3 : ℝ), hall] with X hX3 hS
    exact ⟨hX3, Real.one_le_rpow (by linarith) (by unfold rationalAffineB; norm_num),
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold rationalAffineB; norm_num), hS⟩
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hX_all
  have hfreq_block (freq : Freq) (hf : freq ≠ 0) (X : ℝ) (hX : X0 ≤ X)
      (interval : SummationInterval X) :
      (‖weightedIntervalSum (globalPhase data (rationalAffinePolynomial A B beta).eval pos0
          (toGlobalFreq freq) 0) interval .unit‖ ≤ CMax * X * X ^ (-eta0)) ∧
      (‖weightedIntervalSum (globalPhase data (rationalAffinePolynomial A B beta).eval pos0
          (toGlobalFreq freq) 0) interval .prime‖ ≤
          204800 * CMax * X * X ^ (-eta0) * Real.log (2 * X) ^ 6) := by
    obtain ⟨hX3, hU1, hUX, hS⟩ := hX0 X hX
    have hX1 : 1 ≤ X := by linarith
    obtain ⟨label, hsel⟩ := exists_actual_merged_reference_carryDefect_bound
      data classBases classOf hclass root period exponent hroot hperiod hbase hdivisor hradix
      pos0 hpos0_inj (toGlobalFreq freq)
    let star := label.1
    let mergedW := mergedGlobalDigitWeight data classBases classOf hclass pos0 (toGlobalFreq freq)
    let classW : GlobalDigitWeight classData := fun c _ d =>
      mergedW c ⟨0, by change 0 < (profile.val c).val; rw [actualMergedProfile_count, hcount1]; omega⟩ d
    have hdef_eq : carryDefect (classBases.base star) (classW star ⟨0, Nat.zero_lt_one⟩) =
        carryDefect (classBases.base star) (mergedW star label.2) := by
      have huniq : label.2 = ⟨0, by change 0 < (profile.val star).val; rw [actualMergedProfile_count, hcount1]; exact Nat.zero_lt_one⟩ := by
        apply Fin.ext
        have hlt : label.2.val < (profile.val star).val := label.2.isLt
        have hst1 : (profile.val star).val = 1 := by rw [actualMergedProfile_count, hcount1]
        exact Nat.lt_one_iff.mp (by rw [← hst1]; exact hlt)
      rw [huniq]
    have hphase_eq : globalPhase data (rationalAffinePolynomial A B beta).eval pos0 (toGlobalFreq freq) 0 =
        digitWeightGlobalPhase classData (rationalAffinePolynomial A B beta).eval (fun _ _ => 0) classW 0 := by
      funext n
      rw [globalPhase_eq_mergedDigitWeightGlobalPhase data classBases classOf hclass pos0
        (toGlobalFreq freq) blockLength hblock hcommonRadix (rationalAffinePolynomial A B beta).eval 0 n]
      have hpos_m (c : Fin classBases.count) (j : Fin (profileData.positionCount c)) :
          mergedGlobalPositions data classBases classOf hclass pos0 c j = 0 := by
        have hmem := mergedClassPosition_mem data classOf pos0 c j
        rw [mem_mergedClassPositions_iff_key, mem_originalMergeKeys_iff] at hmem
        obtain ⟨⟨a, k⟩, hkm⟩ := hmem
        have hm : pos0 a k = mergedClassPositionEnumeration data classOf pos0 c j := congrArg Prod.snd hkm
        exact hm.symm
      unfold digitWeightGlobalPhase
      by_cases hnn : nonnegativeArgument (rationalAffinePolynomial A B beta).eval n
      · have hnn1 : ∀ (c : Fin (mergedGlobalData data classBases classOf hclass pos0).bases.count)
            (j : Fin ((mergedGlobalData data classBases classOf hclass pos0).positionCount c)),
            nonnegativeArgument (rationalAffinePolynomial A B beta).eval
              (n + mergedGlobalPositions data classBases classOf hclass pos0 c j) :=
          fun c j => by simpa [hpos_m] using hnn
        have hnn2 : ∀ (c : Fin classData.bases.count) (j : Fin (classData.positionCount c)),
            nonnegativeArgument (rationalAffinePolynomial A B beta).eval (n + 0) :=
          fun _ _ => by simpa using hnn
        rw [ite_eq_left hnn1, ite_eq_left hnn2]
        congr 1
        refine Finset.prod_bij (fun (p : OriginalMergeLabel profileData) _ => (⟨p.1, (⟨0, Nat.zero_lt_one⟩ : Fin 1)⟩ : OriginalMergeLabel classData))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ _ p₂ _ heq
          have hc : p₁.1 = p₂.1 := congrArg (fun x : OriginalMergeLabel classData => x.1) heq
          have h1 : p₁.2.val = 0 := Nat.lt_one_iff.mp (by
            have := p₁.2.isLt; change p₁.2.val < (profile.val p₁.1).val at this
            rwa [actualMergedProfile_count, hcount1] at this)
          have h2 : p₂.2.val = 0 := Nat.lt_one_iff.mp (by
            have := p₂.2.isLt; change p₂.2.val < (profile.val p₂.1).val at this
            rwa [actualMergedProfile_count, hcount1] at this)
          exact Sigma.ext hc ((Fin.heq_ext_iff (congrArg profileData.positionCount hc)).mpr (h1.trans h2.symm))
        · rintro ⟨c, j⟩ _
          have hc0 : 0 < (profile.val c).val := by rw [actualMergedProfile_count, hcount1]; exact Nat.zero_lt_one
          refine ⟨⟨c, ⟨0, hc0⟩⟩, Finset.mem_univ _, Sigma.ext rfl ?_⟩
          have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
          exact heq_of_eq (Fin.ext hj0.symm)
        · intro p _
          have hp1 : (profile.val p.1).val = 1 := by rw [actualMergedProfile_count, hcount1]
          have h2 : p.2 = ⟨0, by change 0 < (profile.val p.1).val; rw [hp1]; exact Nat.zero_lt_one⟩ :=
            Fin.ext (Nat.lt_one_iff.mp (by
              have := p.2.isLt; change p.2.val < (profile.val p.1).val at this; rwa [hp1] at this))
          simp only [hpos_m, classW, add_zero, h2, profileData, mergedGlobalData, mergedProfileGlobalData]; rfl
      · have hnot1 : ¬ ∀ (c : Fin (mergedGlobalData data classBases classOf hclass pos0).bases.count)
            (j : Fin ((mergedGlobalData data classBases classOf hclass pos0).positionCount c)),
            nonnegativeArgument (rationalAffinePolynomial A B beta).eval
              (n + mergedGlobalPositions data classBases classOf hclass pos0 c j) := by
          intro h
          have hj0 : 0 < (profile.val ⟨0, classBases.count_pos⟩).val := by
            rw [actualMergedProfile_count, hcount1]; exact Nat.zero_lt_one
          exact hnn (by simpa [hpos_m] using h ⟨0, classBases.count_pos⟩ ⟨0, hj0⟩)
        have hnot2 : ¬ ∀ (c : Fin classData.bases.count) (j : Fin (classData.positionCount c)),
            nonnegativeArgument (rationalAffinePolynomial A B beta).eval (n + 0) :=
          fun h => hnn (by simpa using h ⟨0, classBases.count_pos⟩ ⟨0, Nat.zero_lt_one⟩)
        rw [ite_eq_right hnot1, ite_eq_right hnot2]
    have hw0 (a : Fin classData.bases.count) (j : Fin (classData.positionCount a)) : classW a j 0 = 0 :=
      mergedGlobalDigitWeight_zero data classBases classOf hclass pos0 (toGlobalFreq freq) a _
    let d := carryDefect (classBases.base star) (classW star ⟨0, Nat.zero_lt_one⟩)
    let E := X ^ (-gStar star * d)
    have hE_bounds : X ^ (-(1 / 4 : ℝ)) ≤ E ∧ E ≤ 1 := by
      have hd0 : 0 ≤ d := carryDefect_nonneg _ _
      have hd2 : d ≤ 2 := carryDefect_le_two _ _
      exact ⟨Real.rpow_le_rpow_of_exponent_le hX1 (by
          have h1 := mul_le_mul_of_nonneg_right (hgStar_le star) hd0
          have h2 := mul_le_mul_of_nonneg_left hd2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
          linarith only [h1, h2]),
        Real.rpow_le_one_of_one_le_of_nonpos hX1 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hgStar_pos star).le) hd0)⟩
    have htw_eq (θ : ℝ) (n : ℕ) :
        digitWeightGlobalPhase classData (rationalAffinePolynomial A B beta).eval (fun _ _ => 0) classW 0 n *
          e (θ * (n : ℝ)) =
        digitWeightGlobalPhase classData (rationalAffinePolynomial A B beta).eval (fun _ _ => 0) classW (C θ * Polynomial.X) n := by
      unfold digitWeightGlobalPhase; split_ifs
      · simp only [eval_zero, e_zero, one_mul, eval_mul, eval_C, eval_X, mul_comm (e _)]
      · simp
    have hfn_eq (θ : ℝ) :
        (fun n => globalPhase data (rationalAffinePolynomial A B beta).eval pos0 (toGlobalFreq freq) 0 n *
          e (θ * (n : ℝ))) =
        digitWeightGlobalPhase classData (rationalAffinePolynomial A B beta).eval (fun _ _ => 0) classW (C θ * Polynomial.X) :=
      funext fun n => by rw [hphase_eq, htw_eq]
    have hI_all (θ : ℝ) : TypeIEstimate X (X ^ rationalAffineB) E (CStar star)
        (fun n => globalPhase data (rationalAffinePolynomial A B beta).eval pos0 (toGlobalFreq freq) 0 n *
          e (θ * (n : ℝ))) := by
      rw [hfn_eq θ]
      exact (hS star (C θ * Polynomial.X) ((natDegree_C_mul_le _ _).trans (by simp [natDegree_X_le])) classW hw0).1
    have hII_all (θ : ℝ) : TypeIIEstimate X (X ^ rationalAffineB) E (CStar star)
        (fun n => globalPhase data (rationalAffinePolynomial A B beta).eval pos0 (toGlobalFreq freq) 0 n *
          e (θ * (n : ℝ))) := by
      rw [hfn_eq θ]
      exact (hS star (C θ * Polynomial.X) ((natDegree_C_mul_le _ _).trans (by simp [natDegree_X_le])) classW hw0).2
    have htrans := common_weight_transfer_progressions hX3 hU1 hUX
      (by simpa [neg_div] using hE_bounds.1) hE_bounds.2 (hCStar_ge star)
      (fun n => by rw [hphase_eq]; exact norm_digitWeightGlobalPhase_le_one _ _ _ _ _ _)
      hI_all hII_all interval 1 0
    have hE_le : E ≤ X ^ (-eta0) := by
      have h1 : E ≤ X ^ (-gMin * d) := Real.rpow_le_rpow_of_exponent_le hX1
        (by nlinarith [Finset.inf'_le gStar (Finset.mem_univ star), carryDefect_nonneg (classBases.base star) (classW star ⟨0, Nat.zero_lt_one⟩)])
      have h2 := carryDefect_power_le_globalDefect_power data (toGlobalFreq freq) root period
        hX1 hgMin_pos.le (by rwa [← hdef_eq] at hsel)
      have h3 : X ^ (-mergedGlobalGain root period gMin * globalDefect data (toGlobalFreq freq) ^ 2) ≤
          X ^ (-eta0) := Real.rpow_le_rpow_of_exponent_le hX1 (by
        have hg1 : gain ≤ mergedGlobalGain root period gMin := min_le_right _ _
        have hgap2 : gap ^ 2 ≤ globalDefect data (toGlobalFreq freq) ^ 2 :=
          pow_le_pow_left₀ hgap_pos.le (hgap_le freq hf) 2
        dsimp [eta0]; nlinarith)
      exact h1.trans (h2.trans h3)
    have hC_le : CStar star ≤ CMax := Finset.le_sup' CStar (Finset.mem_univ star)
    have hunit_eq : weightedIntervalSum (globalPhase data (rationalAffinePolynomial A B beta).eval pos0
        (toGlobalFreq freq) 0) interval .unit =
        progressionWeightedIntervalSum (globalPhase data (rationalAffinePolynomial A B beta).eval pos0
          (toGlobalFreq freq) 0) interval .unit 1 0 := by
      simp [weightedIntervalSum, progressionWeightedIntervalSum, show ∀ n : ℕ, (n : ZMod 1) = 0 from fun _ => Subsingleton.elim _ _]
    have hprime_eq : weightedIntervalSum (globalPhase data (rationalAffinePolynomial A B beta).eval pos0
        (toGlobalFreq freq) 0) interval .prime =
        progressionWeightedIntervalSum (globalPhase data (rationalAffinePolynomial A B beta).eval pos0
          (toGlobalFreq freq) 0) interval .prime 1 0 := by
      simp [weightedIntervalSum, progressionWeightedIntervalSum, show ∀ n : ℕ, (n : ZMod 1) = 0 from fun _ => Subsingleton.elim _ _]
    rw [hunit_eq, hprime_eq]
    constructor
    · exact htrans.1.trans (by gcongr)
    · exact (htrans.2 .prime (by decide)).trans (by gcongr)
  -- Dyadic summation over [1, N]
  let P₀ : ℕ := rationalAffinePrefix A B beta
  let Cdyad : ℝ := polynomialDyadicConstant * (204800 * CMax + 4)
  let eta : ℝ := eta0 / 2
  have heta_pos : 0 < eta := by dsimp [eta]; positivity
  have hlog_ev : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ X0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧
      Real.log (2 * (N : ℝ)) ^ 7 ≤ (N : ℝ) ^ eta := by
    have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop X0)
    have h2 : ∀ᶠ N : ℕ in atTop, Real.log (2 * (N : ℝ)) ^ 7 ≤ (N : ℝ) ^ eta := by
      have ht := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < eta / 7)).tendsto_div_nhds_zero
      have hcomp := (ht.pow 7).comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      simp only [zero_pow (by omega : 7 ≠ 0)] at hcomp
      filter_upwards [hcomp.eventually (gt_mem_nhds (by positivity : 0 < ((2 : ℝ) ^ eta)⁻¹)),
        eventually_ge_atTop 2] with N hN hN2
      have h2N : (0 : ℝ) < 2 * N := by positivity
      have hpow : (Real.log (2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (eta / 7)) ^ 7 =
          Real.log (2 * (N : ℝ)) ^ 7 / (2 * (N : ℝ)) ^ eta := by
        rw [div_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ (eta / 7)) 7,
          ← Real.rpow_mul h2N.le, show eta / 7 * (7 : ℕ) = eta by push_cast; ring]
      dsimp only [Function.comp_apply] at hN; rw [hpow] at hN
      have hmul := (div_lt_iff₀ (Real.rpow_pos_of_pos h2N eta)).mp hN
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)] at hmul
      linarith [hmul, show ((2 : ℝ) ^ eta)⁻¹ * ((2 : ℝ) ^ eta * (N : ℝ) ^ eta) = (N : ℝ) ^ eta by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num) eta).ne', one_mul]]
    filter_upwards [eventually_ge_atTop 2, h1, h2] with N a b c; exact ⟨a, b, c⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlog_ev
  let numFreq : ℝ := (Fintype.card Freq : ℝ)
  let Ctot : ℝ := numFreq * Cdyad + (P₀ : ℝ) + 1
  have hCdyad_nn : 0 ≤ Cdyad := mul_nonneg polynomialDyadicConstant_pos.le (by linarith)
  refine ⟨eta, Ctot, max 2 N₀, heta_pos, by dsimp [Ctot, numFreq]; positivity, le_max_left _ _, ?_⟩
  intro N hN word
  obtain ⟨hN2, hrootX0, hlog7⟩ := hN₀ N ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  -- Apply dyadic summation to each nonzero frequency mode
  have hmode_bound (freq : Freq) (hf : freq ≠ 0) (primeStarts : Bool) :
      ‖∑ n ∈ Finset.Icc 1 N,
          (if nonnegativeArgument (rationalAffinePolynomial A B beta).eval n then
            ((mainSamplingWeight primeStarts).value n : ℂ) else 0) *
          tupleCharacter modulus freq (fun i => (floorDigitSum (bases.base i)
            (rationalAffinePolynomial A B beta).eval n : ZMod (modulus i)))‖ ≤
        Cdyad * (N : ℝ) ^ (1 - eta0) *
          (if primeStarts then Real.log (2 * (N : ℝ)) ^ 6 else 1) := by
    let wt := mainSamplingWeight primeStarts
    let Llog : ℝ := if primeStarts then Real.log (2 * (N : ℝ)) ^ 6 else 1
    have hLlog_nn : 0 ≤ Llog := by dsimp [Llog]; split_ifs <;> positivity
    let f := globalPhase data (rationalAffinePolynomial A B beta).eval pos0 (toGlobalFreq freq) 0
    have hrew : (∑ n ∈ Finset.Icc 1 N,
        (if nonnegativeArgument (rationalAffinePolynomial A B beta).eval n then (wt.value n : ℂ) else 0) *
        tupleCharacter modulus freq (fun i => (floorDigitSum (bases.base i)
          (rationalAffinePolynomial A B beta).eval n : ZMod (modulus i)))) =
        ∑ n ∈ Finset.Icc 1 N, (wt.value n : ℂ) * f n := by
      apply Finset.sum_congr rfl; intro n _
      have hch : tupleCharacter modulus freq (fun i => (floorDigitSum (bases.base i)
          (rationalAffinePolynomial A B beta).eval n : ZMod (modulus i))) =
          e (∑ i : Fin bases.count, toGlobalFreq freq i ⟨0, Nat.zero_lt_one⟩ *
            (floorDigitSum (bases.base i) (rationalAffinePolynomial A B beta).eval n : ℝ)) := by
        unfold tupleCharacter
        simp_rw [stdAddChar_mul_natCast_eq_e, e_sum]; rfl
      rw [hch]; unfold f globalPhase
      by_cases hnn : nonnegativeArgument (rationalAffinePolynomial A B beta).eval n
      · rw [if_pos hnn, if_pos (fun _ _ => by simpa [pos0] using hnn)]
        congr 2
        rw [Polynomial.eval_zero, zero_add]
        apply Finset.sum_congr rfl; intro i _
        change _ = ∑ j : Fin 1, _
        rw [Fin.sum_univ_one]
        simp only [pos0, add_zero]; rfl
      · rw [if_neg hnn, if_neg (fun h => hnn (by simpa [pos0] using h ⟨0, bases.count_pos⟩ ⟨0, Nat.zero_lt_one⟩))]
        simp
    rw [hrew]
    let block (k : ℕ) := progressionWeightedIntervalSum f (originalDyadicCut (fullProgressionCut N) N k) wt 1 0
    have hblk_eq (k : ℕ) : block k = weightedIntervalSum f (originalDyadicCut (fullProgressionCut N) N k) wt := by
      simp [block, weightedIntervalSum, progressionWeightedIntervalSum,
        show ∀ n : ℕ, (n : ZMod 1) = 0 from fun _ => Subsingleton.elim _ _]
    have hsmall (k : ℕ) (hk : k ∈ dyadicLevels N) (_ : (2 : ℝ) ^ k < (N : ℝ) ^ (1 / 2 : ℝ)) :
        ‖block k‖ ≤ 2 * (2 : ℝ) ^ k * (2 * Llog) := by
      apply progression_interval_trivial_bound (dyadic_scale_bounds N (by omega) k hk).1
        (by positivity) f _ wt
      intro n hn
      rw [norm_mul]
      have hf1 : ‖f n‖ ≤ 1 := by
        unfold f globalPhase; split_ifs; simp [norm_e]; simp
      have hw1 : ‖(wt.value n : ℂ)‖ ≤ 2 * Llog := by
        cases primeStarts with
        | false =>
          dsimp [wt, mainSamplingWeight, Llog]
          exact (norm_unit_arithmeticWeight_le_one n).trans (by norm_num)
        | true =>
          dsimp [wt, mainSamplingWeight, Llog]
          have : ‖(ArithmeticWeight.value .prime n : ℂ)‖ ≤ 1 := by
            simp only [ArithmeticWeight.value]; split_ifs <;> norm_num
          have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) := by
            have : Real.exp 1 ≤ 2 * (N : ℝ) := by
              have he3 : Real.exp 1 ≤ 3 :=
                (Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by omega)).trans
                  (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
              have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
              linarith
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
          exact this.trans (by nlinarith [one_le_pow₀ hlog1 (n := 6)])
      exact (mul_le_of_le_one_right (norm_nonneg _) hf1).trans hw1
    have hlarge (k : ℕ) (hk : k ∈ dyadicLevels N) (hl : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ k) :
        ‖block k‖ ≤ (204800 * CMax * Llog) * ((2 : ℝ) ^ k) ^ (1 - eta0) := by
      rw [hblk_eq]
      have hX := hfreq_block freq hf ((2 : ℝ) ^ k) (hrootX0.trans hl)
        (originalDyadicCut (fullProgressionCut N) N k)
      have hpow : (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (-eta0) = ((2 : ℝ) ^ k) ^ (1 - eta0) := by
        rw [show 1 - eta0 = 1 + (-eta0) by ring, Real.rpow_add (by positivity), Real.rpow_one]
      cases primeStarts with
      | false =>
        dsimp [wt, mainSamplingWeight, Llog]; rw [mul_one]
        exact hX.1.trans (by rw [mul_assoc, hpow]; gcongr; linarith)
      | true =>
        dsimp [wt, mainSamplingWeight, Llog]
        have hlog_le : Real.log (2 * (2 : ℝ) ^ k) ^ 6 ≤ Real.log (2 * (N : ℝ)) ^ 6 := by
          apply pow_le_pow_left₀ (Real.log_nonneg (by linarith [(dyadic_scale_bounds N (by omega) k hk).1]))
          exact Real.log_le_log (by positivity) (by linarith [(dyadic_scale_bounds N (by omega) k hk).2])
        exact hX.2.trans (by
          calc 204800 * CMax * (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (-eta0) * Real.log (2 * (2 : ℝ) ^ k) ^ 6
              = 204800 * CMax * ((2 : ℝ) ^ k) ^ (1 - eta0) * Real.log (2 * (2 : ℝ) ^ k) ^ 6 := by rw [← hpow]; ring
            _ ≤ 204800 * CMax * ((2 : ℝ) ^ k) ^ (1 - eta0) * Real.log (2 * (N : ℝ)) ^ 6 := by gcongr
            _ = _ := by ring)
    have hsum := dyadic_sum_of_large_block_saving N (by omega) (1 - eta0)
      (204800 * CMax * Llog) (2 * Llog) (by linarith) (by linarith) (by positivity) (by positivity)
      block hsmall hlarge
    have heq_full : (∑ n ∈ Finset.Icc 1 N, (wt.value n : ℂ) * f n) =
        globalWeightedSum data (rationalAffinePolynomial A B beta).eval pos0 (toGlobalFreq freq) 0
          (fullProgressionCut N) wt N := by
      unfold globalWeightedSum; rw [fullProgressionCut_indices]
    rw [heq_full, globalWeightedSum_eq_originalDyadicCuts]
    exact hsum.trans_eq (by dsimp [Cdyad, Llog]; ring)
  -- Finite Fourier inversion for both primeStarts = false and true
  have hsingle (primeStarts : Bool) :
      |(((Finset.Icc 1 N).filter fun n =>
          (primeStarts = true → Nat.Prime n) ∧
          nonnegativeArgument (rationalAffinePolynomial A B beta).eval n ∧
          ∀ i, (floorDigitSum (bases.base i) (rationalAffinePolynomial A B beta).eval n :
            ZMod (modulus i)) = word i).card : ℝ) -
        (mainBaseline N primeStarts : ℝ) * ∏ i : Fin bases.count, ((modulus i : ℝ))⁻¹| ≤
          (numFreq * Cdyad + (P₀ : ℝ)) * (N : ℝ) ^ (1 - eta0) *
            (if primeStarts then Real.log (2 * (N : ℝ)) ^ 6 else 1) := by
    let sample (n : ℕ) : Freq := fun i =>
      (floorDigitSum (bases.base i) (rationalAffinePolynomial A B beta).eval n : ZMod (modulus i))
    let wfun (n : ℕ) : ℂ :=
      if nonnegativeArgument (rationalAffinePolynomial A B beta).eval n then
        ((mainSamplingWeight primeStarts).value n : ℂ) else 0
    have hcount_eq : (weightedTupleCount modulus (Finset.Icc 1 N) sample wfun word : ℂ) =
        ((((Finset.Icc 1 N).filter fun n =>
          (primeStarts = true → Nat.Prime n) ∧
          nonnegativeArgument (rationalAffinePolynomial A B beta).eval n ∧
          ∀ i, sample n i = word i).card : ℕ) : ℂ) := by
      unfold weightedTupleCount; rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl; intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hiff : sample n = word ↔ ∀ i, sample n i = word i :=
        ⟨fun h i => congrFun h i, funext⟩
      simp only [hiff]
      cases primeStarts <;>
        by_cases hnn : nonnegativeArgument (rationalAffinePolynomial A B beta).eval n <;>
        by_cases hw : ∀ i, sample n i = word i <;>
        by_cases hp : Nat.Prime n <;>
        simp [wfun, mainSamplingWeight, ArithmeticWeight.value, hn0, hnn, hw, hp]
    have hinv := weightedTupleCount_eq_fourier modulus (Finset.Icc 1 N) sample wfun word
    have hdens : (tupleDensity modulus : ℂ) = ((∏ i : Fin bases.count, ((modulus i : ℝ))⁻¹ : ℝ) : ℂ) := by
      unfold tupleDensity; push_cast; rfl
    have h0_diff : ‖tupleDensity modulus * tupleExponentialSum modulus (Finset.Icc 1 N) sample wfun 0 -
        ((mainBaseline N primeStarts : ℝ) * ∏ i : Fin bases.count, ((modulus i : ℝ))⁻¹ : ℝ)‖ ≤ (P₀ : ℝ) := by
      have hsum0 : tupleExponentialSum modulus (Finset.Icc 1 N) sample wfun 0 =
          ∑ n ∈ Finset.Icc 1 N, wfun n := by simp [tupleExponentialSum, tupleCharacter]
      have hbase_sum : (mainBaseline N primeStarts : ℂ) =
          ∑ n ∈ Finset.Icc 1 N, ((mainSamplingWeight primeStarts).value n : ℂ) :=
        (mainSamplingWeight_sum N primeStarts).symm
      rw [hsum0, hdens, show (((mainBaseline N primeStarts : ℝ) * ∏ i, ((modulus i : ℝ))⁻¹ : ℝ) : ℂ) =
          ((∏ i, ((modulus i : ℝ))⁻¹ : ℝ) : ℂ) * (mainBaseline N primeStarts : ℂ) by push_cast; ring,
        hbase_sum, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
      have hd_le1 : ∏ i : Fin bases.count, ((modulus i : ℝ))⁻¹ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ =>
          inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ modulus i by have := hmod i; omega))
      have hdiff_le : ‖∑ n ∈ Finset.Icc 1 N, (wfun n - ((mainSamplingWeight primeStarts).value n : ℂ))‖ ≤ (P₀ : ℝ) := by
        calc _ ≤ ∑ n ∈ Finset.Icc 1 N, if n < P₀ then (1 : ℝ) else 0 := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
              by_cases hlt : n < P₀
              · rw [if_pos hlt]
                have hv : 0 ≤ (mainSamplingWeight primeStarts).value n ∧ (mainSamplingWeight primeStarts).value n ≤ 1 := by
                  cases primeStarts <;> simp [mainSamplingWeight, ArithmeticWeight.value] <;> split_ifs <;> norm_num
                by_cases hnn : nonnegativeArgument (rationalAffinePolynomial A B beta).eval n
                · simp [wfun, hnn]
                · simp [wfun, hnn, abs_of_nonneg hv.1, hv.2]
              · rw [if_neg hlt]
                dsimp only [wfun]
                rw [if_pos (rationalAffine_nonnegative_after_prefix hA hB beta n (by omega))]
                simp
          _ = (((Finset.Icc 1 N).filter fun n => n < P₀).card : ℝ) := by simp [Finset.sum_boole]
          _ ≤ (P₀ : ℝ) := by
              exact_mod_cast (Finset.card_le_card (fun n hn =>
                Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)).trans_eq (Finset.card_range P₀)
      exact (mul_le_of_le_one_left (norm_nonneg _) hd_le1).trans hdiff_le
    have hrest : ‖∑ freq ∈ (Finset.univ : Finset Freq).erase 0,
        tupleDensity modulus * tupleCharacter modulus freq (-word) *
          tupleExponentialSum modulus (Finset.Icc 1 N) sample wfun freq‖ ≤
        numFreq * Cdyad * (N : ℝ) ^ (1 - eta0) *
          (if primeStarts then Real.log (2 * (N : ℝ)) ^ 6 else 1) := by
      have hd_le1 : ‖tupleDensity modulus‖ ≤ 1 := by
        rw [hdens, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
        exact Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ =>
          inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ modulus i by have := hmod i; omega))
      calc _ ≤ ∑ freq ∈ (Finset.univ : Finset Freq).erase 0,
              ‖tupleDensity modulus * tupleCharacter modulus freq (-word) *
                tupleExponentialSum modulus (Finset.Icc 1 N) sample wfun freq‖ := norm_sum_le _ _
        _ ≤ ∑ _freq ∈ (Finset.univ : Finset Freq).erase 0,
              Cdyad * (N : ℝ) ^ (1 - eta0) * (if primeStarts then Real.log (2 * (N : ℝ)) ^ 6 else 1) := by
            apply Finset.sum_le_sum; intro freq hf
            rw [norm_mul, norm_mul, norm_tupleCharacter, mul_one]
            exact (mul_le_of_le_one_left (norm_nonneg _) hd_le1).trans
              (hmode_bound freq (Finset.ne_of_mem_erase hf) primeStarts)
        _ ≤ numFreq * (Cdyad * (N : ℝ) ^ (1 - eta0) *
              (if primeStarts then Real.log (2 * (N : ℝ)) ^ 6 else 1)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by split_ifs <;> positivity)
            exact Nat.cast_le.mpr ((Finset.card_erase_le (s := (Finset.univ : Finset Freq)) (a := (0 : Freq))).trans_eq Finset.card_univ)
        _ = _ := by ring
    have hsplit_inv := Finset.add_sum_erase (Finset.univ : Finset Freq)
      (fun freq => tupleDensity modulus * tupleCharacter modulus freq (-word) *
        tupleExponentialSum modulus (Finset.Icc 1 N) sample wfun freq)
      (Finset.mem_univ (0 : Freq))
    have h0_char : tupleCharacter modulus 0 (-word) = 1 := tupleCharacter_zero modulus (-word)
    have hreal : |((((Finset.Icc 1 N).filter fun n =>
        (primeStarts = true → Nat.Prime n) ∧
        nonnegativeArgument (rationalAffinePolynomial A B beta).eval n ∧
        ∀ i, sample n i = word i).card : ℝ) -
        (mainBaseline N primeStarts : ℝ) * ∏ i : Fin bases.count, ((modulus i : ℝ))⁻¹)| =
        ‖(weightedTupleCount modulus (Finset.Icc 1 N) sample wfun word : ℂ) -
          (((mainBaseline N primeStarts : ℝ) * ∏ i : Fin bases.count, ((modulus i : ℝ))⁻¹ : ℝ) : ℂ)‖ := by
      rw [hcount_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hreal, hinv, Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [← hsplit_inv, h0_char, mul_one, add_sub_right_comm]
    have hL1 : (1 : ℝ) ≤ if primeStarts then Real.log (2 * (N : ℝ)) ^ 6 else 1 := by
      split_ifs
      · have : Real.exp 1 ≤ 2 * (N : ℝ) := by
              have he3 : Real.exp 1 ≤ 3 :=
                (Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by omega)).trans
                  (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
              have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
              linarith
        exact one_le_pow₀ (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this)
      · exact le_rfl
    have hNpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - eta0) := Real.one_le_rpow hN1 (by linarith)
    exact (norm_add_le _ _).trans ((add_le_add h0_diff hrest).trans (by
      have hP0_le : (P₀ : ℝ) ≤ (P₀ : ℝ) * (N : ℝ) ^ (1 - eta0) *
          (if primeStarts then Real.log (2 * (N : ℝ)) ^ 6 else 1) := by
        calc (P₀ : ℝ) = (P₀ : ℝ) * 1 * 1 := by ring
          _ ≤ (P₀ : ℝ) * (N : ℝ) ^ (1 - eta0) *
              (if primeStarts then Real.log (2 * (N : ℝ)) ^ 6 else 1) := by gcongr
      linarith))
  constructor
  · have h0 := hsingle false
    simp only [Bool.false_eq_true, false_implies, true_and, ↓reduceIte, mul_one, mainBaseline] at h0
    have hpow : (N : ℝ) ^ (1 - eta0) ≤ (N : ℝ) ^ (1 - eta) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [eta]; linarith)
    refine h0.trans ?_
    have hC_le : numFreq * Cdyad + (P₀ : ℝ) ≤ Ctot := by dsimp [Ctot]; linarith
    exact mul_le_mul hC_le hpow (Real.rpow_pos_of_pos hNpos (1 - eta0)).le
      (by dsimp [Ctot, numFreq]; positivity)
  · have h1 := hsingle true
    simp only [↓reduceIte, true_imp_iff, mainBaseline] at h1
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log hNpos (by linarith)
    have hfactor : (N : ℝ) ^ (1 - eta0) * Real.log (2 * (N : ℝ)) ^ 6 ≤
        (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlogN_pos]
      calc (N : ℝ) ^ (1 - eta0) * Real.log (2 * (N : ℝ)) ^ 6 * Real.log (N : ℝ)
          ≤ (N : ℝ) ^ (1 - eta0) * Real.log (2 * (N : ℝ)) ^ 6 * Real.log (2 * (N : ℝ)) := by gcongr
        _ = (N : ℝ) ^ (1 - eta0) * Real.log (2 * (N : ℝ)) ^ 7 := by ring
        _ ≤ (N : ℝ) ^ (1 - eta0) * (N : ℝ) ^ eta := by gcongr
        _ = (N : ℝ) ^ (1 - eta) := by rw [← Real.rpow_add hNpos]; congr 1; dsimp [eta]; ring
    refine h1.trans ?_
    have hpos : 0 ≤ (N : ℝ) ^ (1 - eta) / Real.log (N : ℝ) := by positivity
    have hC_le : numFreq * Cdyad + (P₀ : ℝ) ≤ Ctot := by dsimp [Ctot]; linarith
    calc (numFreq * Cdyad + (P₀ : ℝ)) * (N : ℝ) ^ (1 - eta0) * Real.log (2 * (N : ℝ)) ^ 6
        = (numFreq * Cdyad + (P₀ : ℝ)) * ((N : ℝ) ^ (1 - eta0) * Real.log (2 * (N : ℝ)) ^ 6) := by ring
      _ ≤ (numFreq * Cdyad + (P₀ : ℝ)) * ((N : ℝ) ^ (1 - eta) / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hfactor (by dsimp [numFreq]; positivity)
      _ ≤ Ctot * ((N : ℝ) ^ (1 - eta) / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_le hpos
      _ = Ctot * Real.rpow (N : ℝ) (1 - eta) / Real.log (N : ℝ) := (mul_div_assoc _ _ _).symm

end

end GelfondSarnak.Transfer
