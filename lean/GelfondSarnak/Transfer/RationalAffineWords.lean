import GelfondSarnak.Transfer.RationalAffineTests
import GelfondSarnak.Transfer.DefectInterfaces
import GelfondSarnak.Transfer.PolynomialClassBases
import GelfondSarnak.Transfer.PolynomialMergedSelection
import GelfondSarnak.Transfer.PolynomialDyadicSummation
import GelfondSarnak.Transfer.PolynomialWeightProgressions
import GelfondSarnak.Arithmetic.WeightProgressions
import GelfondSarnak.Targets.MainFromGlobal
import GelfondSarnak.Power.PowerLocalAssembly
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Corollary `b:rational-affine`: rational affine inputs with one position per base

Proves `rationalAffine_digit_words` (Paper Corollary `b:rational-affine`,
`appendices/integer-affine.tex`): for any fixed distinct bases `q_i ≥ 2`, moduli `m_i ≥ 2` coprime
to `q_i - 1` (with no independence or coprimality between the bases), positive rational slope
`α = A / B` (`A > 0`, `B ≥ 1`), and real offset `β`, both the ordinary and prime-start
single-position (`ℓ = 1`) joint digit-sum word counts satisfy the power-saving asymptotic of
`MainConclusion`. GRH is not used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GelfondSarnak.Transfer

open Classical Filter Polynomial Targets Local Parameters Probability Arithmetic
open GelfondSarnak.PowerTransfer (innerUniformLaw innerUniformLaw_complex_eq_localInnerMean)
open scoped BigOperators ComplexConjugate

noncomputable section

/-- The `GlobalData` structure for `ℓ = 1` and linear twists. -/
def rationalAffineGlobalData (bases : DistinctBases) : GlobalData where
  bases := bases
  positionCount := fun _ => 1
  positionCount_pos := fun _ => le_rfl
  twistDegree := 1
  twistDegree_pos := le_rfl

/-- Fixed exponent `b = 10⁻⁵` from `appendices/integer-affine.tex`. -/
def rationalAffineB : ℝ := 1 / 100000

/-- Fixed Type-I exponent `τ_I = 10⁻³` from `appendices/integer-affine.tex`. -/
def rationalAffineTauI : ℝ := 1 / 1000

/-- Fixed Type-II exponent `τ_II = b / 1000 = 10⁻⁸` from `appendices/integer-affine.tex`. -/
def rationalAffineTauII : ℝ := rationalAffineB / 1000

/-- Fixed upper window exponent `L_* = 10^{14}` satisfying `L_* > 2 / (b * τ_II) + 20`. -/
def rationalAffineWindowLen : ℝ := (10 : ℝ) ^ 14

theorem rationalAffineWindowLen_gt11 : 11 < rationalAffineWindowLen := by
  unfold rationalAffineWindowLen; norm_num

/-- Auxiliary lemma: when `positionCount c = 1` for all `c`, `Fin (positionCount c)` is a
subsingleton, and `⟨0, _⟩` is the unique element. -/
private theorem rationalAffine_localData_bound {shape : LocalShape}
    (hs : shape.degree = 1) (star : Fin shape.baseCount)
    {epsilon : ℝ} (heps : 0 < epsilon) {cLoc CLoc : ℝ} (hcLoc : 0 < cLoc) (hCLoc : 0 < CLoc)
    {N : ℝ} (hN2 : 2 ≤ N)
    (grid : LocalGrid (rationalAffineLocalFixed shape star rationalAffineWindowLen
      rationalAffineWindowLen_gt11) epsilon N)
    (hlocal : ∀ (grid : LocalGrid (rationalAffineLocalFixed shape star rationalAffineWindowLen
        rationalAffineWindowLen_gt11) epsilon N) (weights : LocalWeights shape),
      (∀ a j, weights a j 0 = 0) →
      ∀ (count : ℕ) (data : LocalData shape count),
        LocalHypotheses grid data → ∀ amplitude : Fin count → ℂ,
          (∀ i, ‖amplitude i‖ ≤ 1) →
          localContractionQuantity (rationalAffineLocalFixed shape star rationalAffineWindowLen
            rationalAffineWindowLen_gt11) epsilon N weights data amplitude ≤
            CLoc * (localRadix (rationalAffineLocalFixed shape star rationalAffineWindowLen
              rationalAffineWindowLen_gt11) epsilon N : ℝ) ^
              (-cLoc * carryDefect (shape.base star) (weights star ⟨0, shape.positionCount_pos star⟩)))
    (weights : LocalWeights shape) (hw : ∀ a j, weights a j 0 = 0)
    (count : ℕ) (data : LocalData shape count)
    (hmass : (∑ i : Fin count, data.mass i) ≤ 6)
    (hret : ∀ i : Fin count, (data.datum i).returnModulus = 1)
    (hroot : ∀ i : Fin count, 0 < data.mass i → LocalRootTests grid (data.datum i))
    (haff : ∀ i label z,
      ((data.datum i).polynomial label).eval z =
        ((data.datum i).polynomial label).eval 0 + (data.datum i).leading label.1 * z)
    (hslope : LocalSlopeTests grid data (fun i _ label => (data.datum i).leading label.1))
    (hstep : ∀ i : Fin count, (data.datum i).step = 1) :
    ∑ i : Fin count, data.mass i * ‖localInnerMean
      (rationalAffineLocalFixed shape star rationalAffineWindowLen rationalAffineWindowLen_gt11)
      epsilon N weights (data.datum i)‖ ≤
      CLoc * (localRadix (rationalAffineLocalFixed shape star rationalAffineWindowLen
        rationalAffineWindowLen_gt11) epsilon N : ℝ) ^
        (-cLoc * carryDefect (shape.base star) (weights star ⟨0, shape.positionCount_pos star⟩)) := by
  have hhyp : LocalHypotheses grid data := by
    refine ⟨hmass, ?_, ?_, rationalAffine_localOffsetTests star _ _ grid data⟩
    · intro i hi
      refine ⟨?_, hroot i hi⟩
      rw [hret i, Nat.cast_one]
      exact Real.one_le_rpow (by linarith) (by norm_num)
    · exact ⟨fun i _ label => (data.datum i).leading label.1,
        rationalAffine_localAffineForm grid data hstep haff, hslope⟩
  have h := hlocal grid weights hw count data hhyp (fun _ => 1) (fun _ => by norm_num)
  simpa [localContractionQuantity] using h

/-- Type-I estimate for pairwise independent bases with `ℓ = 1` and `F(x) = (A/B) x + β`. -/
theorem exists_typeI_rationalAffine_estimate
    (classBases : DistinctBases)
    (hindep : ∀ a b, a ≠ b → ¬ MultiplicativelyDependent (classBases.base a) (classBases.base b))
    (star : Fin classBases.count)
    {A : ℤ} (hA : 0 < A) {B : ℕ} (hB : 1 ≤ B) (beta : ℝ) :
    let data := rationalAffineGlobalData classBases
    ∃ (gain C : ℝ), 0 < gain ∧ 0 < C ∧
      ∀ᶠ X : ℝ in atTop,
        ∀ (twist : Polynomial ℝ), twist.natDegree ≤ 1 →
        ∀ (weights : GlobalDigitWeight data), (∀ a j, weights a j 0 = 0) →
          TypeIEstimate X (X ^ rationalAffineB)
            (X ^ (-gain * carryDefect (classBases.base star) (weights star ⟨0, Nat.zero_lt_one⟩))) C
            (digitWeightGlobalPhase data (rationalAffinePolynomial A B beta).eval
              (fun _ _ => 0) weights twist) := by
  intro data
  let shape := globalLocalShape data 1 1 le_rfl (Or.inl rfl)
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
  let cMain : ℝ := cLoc * (epsilon / 2) * rationalAffineTauI
  have hcMain : 0 < cMain := by
    dsimp [cMain]; have : 0 < rationalAffineTauI := by unfold rationalAffineTauI; norm_num
    positivity
  let eta : ℝ := min (1 / 2) (cLoc * (epsilon / 2) * rationalAffineTauI)
  have heta : 0 < eta := lt_min (by norm_num) hcMain
  let Cerror : ℝ := 12 + 2 * (P₀ : ℝ)
  have hgridEv := eventually_rationalAffineGrid fixed hepsPos (heps200.trans (by norm_num)) (fun _ => rfl)
  have hbadEv := eventually_rationalAffine_bad_proportion_le (shape := shape) star rationalAffineWindowLen
    rationalAffineWindowLen_gt11 hepsPos heps200 hindep hepsSep hA hB
  have hN_tend : Tendsto (fun X : ℝ => X ^ rationalAffineTauI) atTop atTop :=
    tendsto_rpow_atTop (by unfold rationalAffineTauI; norm_num)
  have hX_all : ∀ᶠ X : ℝ in atTop,
      256 ≤ X ∧
      (N₀ : ℝ) ≤ X ^ rationalAffineTauI ∧
      2 ≤ Nat.floor (X ^ (1 / 4 : ℝ)) ∧
      (X ^ rationalAffineTauI) ^ (100 : ℝ) ≤ (Nat.floor (X ^ (1 / 4 : ℝ)) : ℝ) ∧
      X ^ (2 * rationalAffineB) ≤ (X ^ rationalAffineTauI) ^ (1 / 10 : ℝ) ∧
      (X ^ rationalAffineTauI) ^ (2 : ℝ) ≤ X ^ (1 / 10 : ℝ) ∧
      4 * ((A : ℝ) / (B : ℝ)) * X + |beta| ≤
        (X ^ rationalAffineTauI) ^ rationalAffineWindowLen ∧
      (P₀ : ℝ) ≤ X ^ (1 / 4 : ℝ) ∧
      1 ≤ X ^ (1 / 2 - 2 * rationalAffineB) := by
    have hr (p : ℝ) (hp : 0 < p) (c : ℝ) : ∀ᶠ X : ℝ in atTop, c ≤ X ^ p :=
      (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop c)
    filter_upwards [eventually_ge_atTop (256 : ℝ),
      hN_tend.eventually (eventually_ge_atTop (N₀ : ℝ)),
      hr (1 / 4) (by norm_num) 4,
      hr (1 / 4 - 100 * rationalAffineTauI) (by unfold rationalAffineTauI; norm_num) 2,
      hr (1) (by norm_num) (4 * ((A : ℝ) / (B : ℝ)) + |beta|),
      hr (1 / 4) (by norm_num) (P₀ : ℝ)] with X hX16 hXN0 hX4 hXdiff hXlin hXP0
    have hXpos : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hW_lb : X ^ (1 / 4 : ℝ) / 2 ≤ (Nat.floor (X ^ (1 / 4 : ℝ)) : ℝ) := by
      have := Nat.lt_floor_add_one (X ^ (1 / 4 : ℝ)); linarith
    refine ⟨hX16, hXN0, ?_, ?_, ?_, ?_, ?_, hXP0,
      Real.one_le_rpow hX1 (by unfold rationalAffineB; norm_num)⟩
    · exact Nat.le_floor (by norm_num; linarith)
    · calc (X ^ rationalAffineTauI) ^ (100 : ℝ)
          = X ^ (100 * rationalAffineTauI) := by rw [← Real.rpow_mul hXpos.le]; congr 1; ring
        _ = X ^ (100 * rationalAffineTauI) * 2 / 2 := by ring
        _ ≤ (X ^ (100 * rationalAffineTauI) * X ^ (1 / 4 - 100 * rationalAffineTauI)) / 2 := by gcongr
        _ = X ^ (1 / 4 : ℝ) / 2 := by rw [← Real.rpow_add hXpos]; congr 2; ring
        _ ≤ _ := hW_lb
    · rw [← Real.rpow_mul hXpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by unfold rationalAffineB rationalAffineTauI; norm_num)
    · rw [← Real.rpow_mul hXpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by unfold rationalAffineTauI; norm_num)
    · calc 4 * ((A : ℝ) / (B : ℝ)) * X + |beta|
          ≤ (4 * ((A : ℝ) / (B : ℝ)) + |beta|) * X := by
            have : |beta| ≤ |beta| * X := le_mul_of_one_le_right (abs_nonneg beta) hX1
            linarith
        _ ≤ X * X := mul_le_mul_of_nonneg_right (by rw [Real.rpow_one] at hXlin; exact hXlin) hXpos.le
        _ = X ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ X ^ (rationalAffineTauI * rationalAffineWindowLen) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by unfold rationalAffineTauI rationalAffineWindowLen; norm_num)
        _ = (X ^ rationalAffineTauI) ^ rationalAffineWindowLen :=
            Real.rpow_mul hXpos.le rationalAffineTauI rationalAffineWindowLen
  let gain : ℝ := min cMain (eta / 2)
  refine ⟨gain, CLoc + Cerror, lt_min hcMain (by positivity), by dsimp [Cerror]; positivity, ?_⟩
  filter_upwards [hX_all, hN_tend.eventually hgridEv, hN_tend.eventually hbadEv]
    with X ⟨hX16, hXN0, hW2, hWlb, hm_ub, hN2_ub, hwin_ub, hP0_ub, hXexp⟩ hgridEx hbadProp
  intro twist htwist weights hw
  let f := digitWeightGlobalPhase data (rationalAffinePolynomial A B beta).eval (fun _ _ => 0) weights twist
  let defect := carryDefect (classBases.base star) (weights star ⟨0, Nat.zero_lt_one⟩)
  apply typeIEstimate_of_original_defect_sums (c := cMain) (eta := eta) (defect := defect)
    (Cmain := CLoc) (Cerror := Cerror) f (by linarith) hcMain heta
    (carryDefect_nonneg _ _) (carryDefect_le_two _ _) hCLoc.le (by dsimp [Cerror]; positivity)
  intro interval m hm hmUpper
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  let N : ℝ := X ^ rationalAffineTauI
  have hN2 : 2 ≤ N := (by exact_mod_cast hN₀2 : (2 : ℝ) ≤ N₀).trans hXN0
  have hNpos : 0 < N := by linarith
  obtain ⟨grid, hlow, hTlb, hTub, hQub, hQlb, hQa2, hQaUb, hQaLb, hup_le⟩ := hgridEx
  set Q : ℕ := localRadix fixed epsilon N
  have hQref : localBaseRadix fixed epsilon N star = Q :=
    Drawing.localBaseRadix_reference fixed epsilon N
  have hQ2 : 2 ≤ Q := by rw [← hQref]; exact hQa2 star
  have hm_r : (m : ℝ) ≤ N ^ (1 / 10 : ℝ) := by
    have hpow : (X ^ rationalAffineB) ^ (2 : ℕ) = X ^ (2 * rationalAffineB) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
    exact (hmUpper.trans_eq hpow).trans hm_ub
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  -- Pick one valid L ∈ [W, 2W) using the bad-proportion bound < 1
  let W : ℕ := Nat.floor (X ^ (1 / 4 : ℝ))
  have hprop := hbadProp grid hlow hTlb hTub hQub hQlb hQa2 hup_le m hm hm_r (fun _ => 1) W W (by omega) hWlb
  have hQ_inv_lt1 : ((Q : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < Q by omega))
  have hexL : ∃ L ∈ Finset.Ico W (W + W),
      ¬ rationalAffineBadParam (shape := shape) star rationalAffineWindowLen rationalAffineWindowLen_gt11
        grid A B m (fun _ => 1) L := by
    by_contra hnone; push Not at hnone
    have hfull : (Finset.Ico W (W + W)).filter (fun v =>
        rationalAffineBadParam (shape := shape) star rationalAffineWindowLen rationalAffineWindowLen_gt11
          grid A B m (fun _ => 1) v) = Finset.Ico W (W + W) :=
      Finset.filter_eq_self.mpr hnone
    rw [hfull, Nat.card_Ico, show W + W - W = W by omega,
      div_self (by exact_mod_cast (show W ≠ 0 by omega))] at hprop
    linarith
  obtain ⟨L, hLmem, hLgood⟩ := hexL
  have hL1 : 1 ≤ L := by have := (Finset.mem_Ico.mp hLmem).1; omega
  have hL_ub : (L : ℝ) ≤ 2 * X ^ (1 / 4 : ℝ) := by
    have h1 : (L : ℝ) < 2 * (W : ℝ) := by
      have hLt : L < W + W := (Finset.mem_Ico.mp hLmem).2
      have hLt' : (L : ℝ) < ((W + W : ℕ) : ℝ) := Nat.cast_lt.mpr hLt
      push_cast at hLt'; linarith
    have h2 : (W : ℝ) ≤ X ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    linarith
  -- Canonical interval for typeISum
  let inner := typeIProductInterval interval m hm
  let A_int := naturalIntervalStart inner.indices
  let Len := inner.indices.card
  have hcanon := typeISum_eq_canonical_Ico f interval m hm
  let Y : ℝ := X / (m : ℝ)
  have hYpos : 0 < Y := div_pos hXpos hm_pos
  have hY_lb : X ^ (1 - 2 * rationalAffineB) ≤ Y := by
    dsimp [Y]
    have hm_ub' : (m : ℝ) ≤ X ^ (2 * rationalAffineB) := by
      have hpow : (X ^ rationalAffineB) ^ (2 : ℕ) = X ^ (2 * rationalAffineB) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
      exact hmUpper.trans_eq hpow
    calc X ^ (1 - 2 * rationalAffineB) = X / X ^ (2 * rationalAffineB) := by
          rw [Real.rpow_sub hXpos, Real.rpow_one]
      _ ≤ X / (m : ℝ) := div_le_div_of_nonneg_left hXpos.le hm_pos hm_ub'
  have hLen_ub : (Len : ℝ) ≤ 2 * Y + 1 := by
    by_cases hL0 : Len = 0
    · simp [hL0]; positivity
    · have hmem : A_int + Len - 1 ∈ Finset.Ico A_int (A_int + Len) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hmemA : A_int ∈ Finset.Ico A_int (A_int + Len) :=
        Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hhi := (hcanon.2 (A_int + Len - 1) hmem).2
      have hlo := (hcanon.2 A_int hmemA).1
      have hcast : ((A_int + Len - 1 : ℕ) : ℝ) = (A_int : ℝ) + (Len : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ A_int + Len), Nat.cast_add, Nat.cast_one]
      linarith
  -- Split off prefix n < P₀
  let G : ℕ → ℂ := fun n => f (m * n)
  let Ggood : ℕ → ℂ := fun n => if P₀ ≤ n then G n else 0
  have hG_bd (n : ℕ) : ‖G n‖ ≤ 1 := norm_digitWeightGlobalPhase_le_one _ _ _ _ _ _
  have hGg_bd (n : ℕ) : ‖Ggood n‖ ≤ 1 := by dsimp [Ggood]; split_ifs; exact hG_bd n; norm_num
  have hpref_err : ‖Y⁻¹ * (∑ n ∈ Finset.range Len, G (A_int + n)) -
      Y⁻¹ * (∑ n ∈ Finset.range Len, Ggood (A_int + n))‖ ≤ (P₀ : ℝ) * X ^ (-eta) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_pos hYpos]
    have hsum_le : ‖∑ n ∈ Finset.range Len, (G (A_int + n) - Ggood (A_int + n))‖ ≤ (P₀ : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.range Len, ‖G (A_int + n) - Ggood (A_int + n)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range Len, if A_int + n < P₀ then (1 : ℝ) else 0 := by
            apply Finset.sum_le_sum; intro n _
            dsimp [Ggood]; split_ifs with h1 h2
            · omega
            · rw [sub_self, norm_zero]
            · rw [sub_zero]; exact hG_bd _
            · omega
        _ = (((Finset.range Len).filter fun n => A_int + n < P₀).card : ℝ) := by
            simp [Finset.sum_boole]
        _ ≤ (P₀ : ℝ) := by
            have hinj : Function.Injective (fun n : ℕ => A_int + n) := fun _ _ h => Nat.add_left_cancel h
            have hsub : ((Finset.range Len).filter fun n => A_int + n < P₀).image (fun n => A_int + n) ⊆
                Finset.range P₀ := by
              intro w hw; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
            exact_mod_cast (by
              rw [← Finset.card_image_of_injective _ hinj]
              exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀))
    have hY_eta : Y⁻¹ ≤ X ^ (-eta) := by
      have h1 : 1 - 2 * rationalAffineB ≥ eta := by
        have := min_le_left (1 / 2) cMain; unfold rationalAffineB; linarith
      exact (inv_anti₀ (Real.rpow_pos_of_pos hXpos _) hY_lb).trans
        (by
          rw [← Real.rpow_neg hXpos.le]
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    calc Y⁻¹ * _ ≤ Y⁻¹ * (P₀ : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ X ^ (-eta) * (P₀ : ℝ) := mul_le_mul_of_nonneg_right hY_eta (Nat.cast_nonneg _)
      _ = (P₀ : ℝ) * X ^ (-eta) := mul_comm _ _
  -- Translate by x + L * t
  let Z := localOuterLength N
  let T := localInnerLength fixed epsilon N
  have hZ1 : 1 ≤ Z := by
    dsimp [Z, localOuterLength]
    have h1R : (1 : ℝ) ≤ N ^ 2 := by nlinarith
    have h1 : (1 : ℤ) ≤ Int.floor (N ^ 2) := Int.le_floor.mpr (by simpa using h1R)
    omega
  have hT1 : 1 ≤ T := by dsimp [T, localInnerLength]; exact Nat.one_le_pow 300 Q (by omega)
  haveI : Nonempty (Fin Z) := ⟨⟨0, hZ1⟩⟩
  haveI : Nonempty (Fin T) := ⟨⟨0, hT1⟩⟩
  have hZ_ub : (Z : ℝ) ≤ N ^ (2 : ℝ) := by
    dsimp [Z, localOuterLength]
    have : 0 ≤ Int.floor (N ^ 2) := Int.floor_nonneg.mpr (by positivity)
    have h1 : ((Int.floor (N ^ 2)).toNat : ℝ) = (Int.floor (N ^ 2) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg this
    rw [h1]; simpa [Real.rpow_natCast] using Int.floor_le (N ^ 2)
  have hT_ub : (T : ℝ) ≤ N ^ (2 : ℝ) := by
    dsimp [T, localInnerLength]; rw [Nat.cast_pow]
    calc (Q : ℝ) ^ 300 ≤ (N ^ epsilon) ^ 300 := pow_le_pow_left₀ (by positivity) hQub 300
      _ = N ^ (300 * epsilon) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
      _ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  let H : ℕ := L * (Z + T)
  let shift (xt : Fin Z × Fin T) : ℕ := L * (xt.1.val + xt.2.val)
  have hshift_le (xt : Fin Z × Fin T) : shift xt ≤ H :=
    Nat.mul_le_mul_left L (Nat.add_le_add xt.1.isLt.le xt.2.isLt.le)
  have hH_ub : (H : ℝ) ≤ 4 * X ^ (1 / 4 : ℝ) * X ^ (1 / 10 : ℝ) := by
    dsimp [H]; push_cast
    have h1 : (Z : ℝ) + (T : ℝ) ≤ 2 * N ^ (2 : ℝ) := by linarith
    calc (L : ℝ) * ((Z : ℝ) + (T : ℝ))
        ≤ (2 * X ^ (1 / 4 : ℝ)) * (2 * N ^ (2 : ℝ)) := by gcongr
      _ ≤ (2 * X ^ (1 / 4 : ℝ)) * (2 * X ^ (1 / 10 : ℝ)) := by gcongr
      _ = 4 * X ^ (1 / 4 : ℝ) * X ^ (1 / 10 : ℝ) := by ring
  have htrans := interval_translation_avg_bound Ggood hGg_bd A_int Len hYpos
    (innerUniformLaw Z T) shift H hshift_le
  have htrans_err : (2 * (H : ℝ)) / Y ≤ 8 * X ^ (-eta) := by
    have he1 : (H : ℝ) / Y ≤ 4 * X ^ (-(1 / 2 : ℝ)) := by
      calc (H : ℝ) / Y
          ≤ (4 * X ^ (1 / 4 : ℝ) * X ^ (1 / 10 : ℝ)) / X ^ (1 - 2 * rationalAffineB) := by gcongr
        _ = 4 * (X ^ (7 / 20 : ℝ) / X ^ (1 - 2 * rationalAffineB)) := by
            rw [mul_assoc, ← Real.rpow_add hXpos]; norm_num; ring
        _ = 4 * X ^ (7 / 20 - (1 - 2 * rationalAffineB)) := by rw [← Real.rpow_sub hXpos]
        _ ≤ 4 * X ^ (-(1 / 2 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by unfold rationalAffineB; norm_num)) (by norm_num)
    have he2 : X ^ (-(1 / 2 : ℝ)) ≤ X ^ (-eta) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left (1 / 2) cMain])
    calc (2 * (H : ℝ)) / Y = 2 * ((H : ℝ) / Y) := by ring
      _ ≤ 2 * (4 * X ^ (-(1 / 2 : ℝ))) := by gcongr
      _ ≤ 8 * X ^ (-eta) := by linarith
  -- Match shifted Ggood with localInnerMean on the good indices (A_int + n ≥ P₀)
  let goodIdx : Finset (Fin Len) := Finset.univ.filter fun i : Fin Len => P₀ ≤ A_int + i.val
  let datum (i : Fin Len) : LocalDatum shape :=
    rationalAffineDatum shape rfl rfl hA hB beta (fun _ => m) (fun _ => hm)
      (A_int + i.val) L hL1 twist htwist
  let localData : LocalData shape Len :=
    { mass := fun i => if i ∈ goodIdx then Y⁻¹ else 0
      mass_nonneg := fun i => by split_ifs; positivity; exact le_rfl
      datum := datum }
  have hmass_le : (∑ i : Fin Len, localData.mass i) ≤ 6 := by
    calc (∑ i : Fin Len, localData.mass i)
        ≤ ∑ _i : Fin Len, Y⁻¹ := Finset.sum_le_sum fun i _ => by dsimp [localData]; split_ifs; exact le_rfl; positivity
      _ = (Len : ℝ) / Y := by simp [div_eq_mul_inv]
      _ ≤ (2 * Y + 1) / Y := by gcongr
      _ = 2 + 1 / Y := by rw [add_div, mul_div_cancel_right₀ _ hYpos.ne']
      _ ≤ 6 := by
          have : 1 ≤ Y := (Real.one_le_rpow hX1 (by unfold rationalAffineB; norm_num)).trans hY_lb
          linarith [div_le_one_of_le₀ this hYpos.le]
  have hlocal_match (i : Fin Len) (hi : i ∈ goodIdx) :
      (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + i.val + shift xt)) =
        localInnerMean fixed epsilon N weights (datum i) := by
    have hP0_i : P₀ ≤ A_int + i.val := (Finset.mem_filter.mp hi).2
    have hprod_lt : ((m * (A_int + i.val) : ℕ) : ℝ) < 2 * X := by
      have hhi := (hcanon.2 (A_int + i.val) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩)).2
      have h := mul_lt_mul_of_pos_left hhi hm_pos
      rw [show (m : ℝ) * (2 * Y) = 2 * X by dsimp [Y]; field_simp [hm_pos.ne']] at h
      push_cast at h ⊢; linarith
    have hEq (xt : Fin Z × Fin T) :
        Ggood (A_int + i.val + shift xt) =
          e ((datum i).twist.eval ((xt.1.val : ℝ) + ((datum i).step : ℝ) * (xt.2.val : ℝ))) *
            localWindowProduct fixed epsilon N weights (datum i) xt.1.val xt.2.val := by
      have hge : P₀ ≤ A_int + i.val + shift xt := by omega
      have hnn : ∀ g : Fin 1, nonnegativeArgument (rationalAffinePolynomial A B beta).eval
          (m * (A_int + i.val + L * (xt.1.val + xt.2.val))) := fun _ =>
        rationalAffine_nonnegative_after_prefix hA hB beta _ (hge.trans (by
          have : A_int + i.val + shift xt ≤ m * (A_int + i.val + shift xt) :=
            Nat.le_mul_of_pos_left _ hm
          simpa [shift] using this))
      have hup (g : Fin 1) (a : Fin classBases.count) :
          Int.floor ((rationalAffinePolynomial A B beta).eval
            ((m * (A_int + i.val + L * (xt.1.val + xt.2.val)) : ℕ) : ℝ)) <
            (localBaseRadix fixed epsilon N a : ℤ) ^ localUpperHeight fixed epsilon N a := by
        have harg_le : ((m * (A_int + i.val + L * (xt.1.val + xt.2.val)) : ℕ) : ℝ) ≤ 3 * X := by
          have hm_H : (m : ℝ) * (H : ℝ) ≤ X := by
            have hm_ub' : (m : ℝ) ≤ X ^ (2 * rationalAffineB) := by
              have hpow : (X ^ rationalAffineB) ^ (2 : ℕ) = X ^ (2 * rationalAffineB) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
              exact hmUpper.trans_eq hpow
            calc (m : ℝ) * (H : ℝ)
                ≤ X ^ (2 * rationalAffineB) * (4 * X ^ (1 / 4 : ℝ) * X ^ (1 / 10 : ℝ)) := by gcongr
              _ = 4 * X ^ (2 * rationalAffineB + 7 / 20) := by
                  rw [show X ^ (2 * rationalAffineB) * (4 * X ^ (1 / 4 : ℝ) * X ^ (1 / 10 : ℝ)) =
                    4 * (X ^ (2 * rationalAffineB) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 10 : ℝ))) by ring,
                    ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
                  congr 2; norm_num
              _ ≤ X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
                  apply mul_le_mul (by
                    have h256 : (256 : ℝ) ^ (1 / 4 : ℝ) ≤ X ^ (1 / 4 : ℝ) :=
                      Real.rpow_le_rpow (by norm_num) hX16 (by norm_num)
                    have heq : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
                      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
                    linarith)
                    (Real.rpow_le_rpow_of_exponent_le hX1 (by unfold rationalAffineB; norm_num))
                    (by positivity) (by positivity)
              _ = X := by rw [← Real.rpow_add hXpos]; norm_num
          have hsh_r : (L : ℝ) * ((xt.1.val : ℝ) + (xt.2.val : ℝ)) ≤ (H : ℝ) := by
            exact_mod_cast hshift_le xt
          push_cast
          have h1 : (m : ℝ) * ((A_int : ℝ) + (i.val : ℝ)) < 2 * X := by
            simpa [Nat.cast_mul, Nat.cast_add] using hprod_lt
          have h2 : (m : ℝ) * ((L : ℝ) * ((xt.1.val : ℝ) + (xt.2.val : ℝ))) ≤ (m : ℝ) * (H : ℝ) :=
            mul_le_mul_of_nonneg_left hsh_r hm_pos.le
          linarith
        have hval_lt : (rationalAffinePolynomial A B beta).eval
            ((m * (A_int + i.val + L * (xt.1.val + xt.2.val)) : ℕ) : ℝ) <
            (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a := by
          rw [rationalAffinePolynomial_eval]
          have hup_lb : N ^ rationalAffineWindowLen ≤
              (localBaseRadix fixed epsilon N a : ℝ) ^ localUpperHeight fixed epsilon N a := by
            have hQaPos : (0 : ℝ) < localBaseRadix fixed epsilon N a := by
              have := hQa2 a; positivity
            have hlogQa : 0 < Real.log (localBaseRadix fixed epsilon N a : ℝ) :=
              Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) (hQa2 a))
            have hceil_le : rationalAffineWindowLen * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ)) ≤
                (localUpperHeight fixed epsilon N a : ℝ) := by
              unfold localUpperHeight
              let x : ℝ := rationalAffineWindowLen * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ))
              have h0 : 0 ≤ Int.ceil x := Int.ceil_nonneg (mul_nonneg (by linarith [rationalAffineWindowLen_gt11]) (div_nonneg (Real.log_nonneg (by linarith)) hlogQa.le))
              have hc : ((Int.ceil x).toNat : ℝ) = (Int.ceil x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
              change x ≤ ((Int.ceil x).toNat : ℝ); rw [hc]; exact Int.le_ceil x
            rw [Real.rpow_def_of_pos hNpos, ← Real.rpow_natCast, Real.rpow_def_of_pos hQaPos]
            apply Real.exp_le_exp.mpr
            have := mul_le_mul_of_nonneg_left hceil_le hlogQa.le
            have heq : Real.log (localBaseRadix fixed epsilon N a : ℝ) *
                (rationalAffineWindowLen * (Real.log N / Real.log (localBaseRadix fixed epsilon N a : ℝ))) =
                Real.log N * rationalAffineWindowLen := by field_simp [hlogQa.ne']
            linarith
          have hle_b := le_abs_self beta
          have : (A : ℝ) / (B : ℝ) * ((m * (A_int + i.val + L * (xt.1.val + xt.2.val)) : ℕ) : ℝ) + beta ≤
              3 * ((A : ℝ) / (B : ℝ)) * X + |beta| := by
            have hmul := mul_le_mul_of_nonneg_left harg_le (div_pos hAR hBR).le
            linarith
          have hpos_term : 0 < (A : ℝ) / (B : ℝ) * X := by positivity
          linarith
        exact Int.floor_lt.mpr (by simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using hval_lt)
      have hwin := rationalAffine_windowProduct_eq_phase data 1 (Or.inl rfl) rfl star
        rationalAffineWindowLen rationalAffineWindowLen_gt11 hQa2 hA hB beta (fun _ => m) (fun _ => hm)
        (A_int + i.val) L hL1 twist htwist weights hw xt.1.val xt.2.val hnn hup
      have hprod1 : (∏ g : Fin 1, conjugatePow g.val (f (m * (A_int + i.val + L * (xt.1.val + xt.2.val))))) =
          f (m * (A_int + i.val + shift xt)) := by
        simp [conjugatePow, shift]
      dsimp [Ggood]; rw [ite_eq_left hge]
      have hG_eq : G (A_int + i.val + shift xt) = f (m * (A_int + i.val + shift xt)) := rfl
      exact hG_eq.trans (hprod1.symm.trans hwin.symm)
    rw [show (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + i.val + shift xt)) =
        (innerUniformLaw Z T).complex (fun xt =>
          e ((datum i).twist.eval ((xt.1.val : ℝ) + ((datum i).step : ℝ) * (xt.2.val : ℝ))) *
            localWindowProduct fixed epsilon N weights (datum i) xt.1.val xt.2.val) from by
        congr 1; funext xt; exact hEq xt]
    exact innerUniformLaw_complex_eq_localInnerMean fixed epsilon N weights (datum i)
  -- Verify root and slope tests from ¬ rationalAffineBadParam
  have hroot_ok (i : Fin Len) (_ : 0 < localData.mass i) : LocalRootTests grid (localData.datum i) := by
    simp only [LocalRootTests, show shape.degree = 1 from rfl, ite_true]
    refine ⟨rfl, fun g a h hh1 hh2 k l hk hl1 hl2 => ?_⟩
    by_contra hlt; push Not at hlt
    apply hLgood; left
    refine ⟨g, a, h, hh1, hh2, k, l, hk, hl1, hl2, ?_⟩
    have hexpr : localRootExpression grid (localData.datum i) g a h k l =
        (k : ℝ) * ((A : ℝ) / (B : ℝ) * (m * L : ℝ)) / (localBaseRadix fixed epsilon N a : ℝ) ^ h +
        (l : ℝ) * ((A : ℝ) / (B : ℝ) * (m * L : ℝ)) / (grid.targetModulus : ℝ) := by
      unfold localRootExpression; dsimp [localData, datum, rationalAffineDatum]
      simp only [Nat.cast_one, one_pow, one_mul]; ring
    rw [hexpr] at hlt
    have hg_eq : g = fixed.reference.1 := Fin.ext (by have := g.isLt; have := fixed.reference.1.isLt; have : shape.groups = 1 := rfl; omega)
    rw [hg_eq]; dsimp only [fixed, epsilon, N] at hlt ⊢
    simpa only [ite_true] using hlt
  have hslope_ok : LocalSlopeTests grid localData
      (fun i _ label => (localData.datum i).leading label.1) := by
    refine ⟨∅, by simp [localEventMass]; exact div_nonneg fixed.badBound_pos.le (Nat.cast_nonneg _), fun i _ x _ label h hh1 hh2 => ?_⟩
    have hlead : (localData.datum i).leading label.1 = (A : ℝ) / (B : ℝ) * (m * L : ℝ) := by
      dsimp [localData, datum, rationalAffineDatum]; ring
    constructor
    · intro hnear k hk1 hk2
      by_contra hlt; push Not at hlt
      apply hLgood; right; left
      have ha_eq : label.2.1 = star := (fixed.retained_group_base label hnear.1).2
      refine ⟨h, hh1, ha_eq ▸ hh2, hnear.2, k, hk1, hk2, ?_⟩
      simpa [ha_eq, hlead] using hlt
    · intro hnot k l hk1 hk2 hl1 hl2
      by_contra hlt; push Not at hlt
      apply hLgood; right; right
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
      have hlg_eq : label.1 = fixed.reference.1 := Fin.ext (by have := label.1.isLt; have := fixed.reference.1.isLt; have : shape.groups = 1 := rfl; omega)
      rw [hlg_eq] at hlt ⊢
      have hlead' : (localData.datum i).leading fixed.reference.1 = (A : ℝ) / (B : ℝ) * (m * L : ℝ) := by
        dsimp [localData, datum, rationalAffineDatum]; ring
      rw [hlead'] at hlt
      dsimp only [fixed, epsilon, N] at hlt ⊢
      simpa only [ite_true] using hlt
  have hloc := rationalAffine_localData_bound (shape := shape) rfl star hepsPos hcLoc hCLoc hN2 grid (hLocal N hXN0).2
    weights hw Len localData hmass_le (fun _ => rfl) hroot_ok
    (fun i label z => by dsimp [localData, datum, rationalAffineDatum]; simp; ring) hslope_ok (fun _ => rfl)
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
      have : ∀ i : Fin Len, i ∉ goodIdx → A_int + i.val < P₀ := fun i hi => by
        simp [goodIdx] at hi; omega
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYpos]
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
                exact Finset.mem_range.mpr (this i (Finset.mem_filter.mp hi).2)
              exact_mod_cast (by
                rw [← Finset.card_image_of_injective _ hinj]
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P₀))
      have hY_eta : Y⁻¹ ≤ X ^ (-eta) := by
        have h1 : 1 - 2 * rationalAffineB ≥ eta := by
          have := min_le_left (1 / 2) cMain; unfold rationalAffineB; linarith
        exact (inv_anti₀ (Real.rpow_pos_of_pos hXpos _) hY_lb).trans
          (by
            rw [← Real.rpow_neg hXpos.le]
            exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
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
    calc (Q : ℝ) ^ (-cLoc * defect)
        ≤ (N ^ (epsilon / 2)) ^ (-cLoc * defect) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hQlb (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcLoc.le) hdef)
      _ = X ^ (-cMain * defect) := by
          dsimp [N, cMain]; rw [← Real.rpow_mul hXpos.le, ← Real.rpow_mul hXpos.le]; congr 1; ring
  have hcomb : ‖(Y : ℂ)⁻¹ * (∑ n ∈ Finset.range Len, G (A_int + n))‖ ≤
      CLoc * X ^ (-cMain * defect) + Cerror * X ^ (-eta) := by
    let u0 := (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range Len, G (A_int + n)
    let u1 := (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range Len, Ggood (A_int + n)
    let u2 := (Y : ℂ)⁻¹ * ∑ n ∈ Finset.range Len, (innerUniformLaw Z T).complex (fun xt => Ggood (A_int + n + shift xt))
    have h1 : ‖u0‖ ≤ ‖u2‖ + ‖u0 - u1‖ + ‖u1 - u2‖ := by
      have ha : ‖u0‖ ≤ ‖u2‖ + ‖u0 - u2‖ := by
        have := norm_add_le u2 (u0 - u2); rwa [add_sub_cancel] at this
      have hb := norm_sub_le_norm_sub_add_norm_sub u0 u1 u2
      linarith
    have h01 : ‖u0 - u1‖ ≤ (P₀ : ℝ) * X ^ (-eta) := by
      simpa only [u0, u1, Complex.ofReal_inv] using hpref_err
    have h12 : ‖u1 - u2‖ ≤ 2 * (H : ℝ) / Y := htrans
    have hu2 : ‖u2‖ ≤ CLoc * (Q : ℝ) ^ (-cLoc * defect) + (P₀ : ℝ) * X ^ (-eta) := hmain_eq
    have hCL := mul_le_mul_of_nonneg_left hQ_pow hCLoc.le
    have hXnn : (0 : ℝ) ≤ X ^ (-eta) := by positivity
    dsimp [Cerror]; linarith
  rw [hcanon.1]
  have hsum_eq : (∑ n ∈ Finset.Ico A_int (A_int + Len), f (m * n)) =
      ∑ n ∈ Finset.range Len, G (A_int + n) := by
    refine Finset.sum_bij (fun n _ => n - A_int) ?_ ?_ ?_ ?_
    · intro n hn; have := Finset.mem_Ico.mp hn; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
    · intro k hk; have := Finset.mem_range.mp hk; exact ⟨A_int + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; have := Finset.mem_Ico.mp hn; dsimp [G]; congr 2; omega
  rw [hsum_eq]
  have hscaled := mul_le_mul_of_nonneg_left hcomb hYpos.le
  have hnorm_eq : Y * ‖(Y : ℂ)⁻¹ * ∑ n ∈ Finset.range Len, G (A_int + n)‖ =
      ‖∑ n ∈ Finset.range Len, G (A_int + n)‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYpos, ← mul_assoc,
      mul_inv_cancel₀ hYpos.ne', one_mul]
  rw [hnorm_eq] at hscaled
  calc _ ≤ Y * (CLoc * X ^ (-cMain * defect) + Cerror * X ^ (-eta)) := hscaled
    _ = CLoc * (X / (m : ℝ)) * X ^ (-cMain * defect) + Cerror * (X / (m : ℝ)) * X ^ (-eta) := by
        dsimp [Y]; ring

end

end GelfondSarnak.Transfer
