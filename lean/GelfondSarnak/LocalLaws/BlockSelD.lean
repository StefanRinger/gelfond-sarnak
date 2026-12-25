import GelfondSarnak.LocalLaws.BlockSelC
import GelfondSarnak.LocalLaws.MixedAsymp
set_option autoImplicit false

/-!
# Paper, Lemma `cllt:blockselected`: the final assembly

Combines the Ostrowski cell readout comparison `blk_core` (BlockSelB), the mode bound
`blockModes_holds` (BlockModes) along the scale `log(L)^5`, the asymptotic bookkeeping of
BlockSelC and the eventual nonnegativity of `P(n)` into `blockSelected_holds`.
-/

noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration Filter
open scoped goldenRatio
open Classical

lemma blk_fib_ge (n : ℕ) : φ ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp [Nat.fib_add_two]
      have := Real.goldenRatio_lt_two; linarith
    · rw [show n + 2 + 2 = (n + 2) + 2 from rfl, Nat.fib_add_two, Nat.cast_add]
      have h1 := ih n (by omega)
      have h2 := ih (n + 1) (by omega)
      rw [show n + 1 + 2 = n + 3 from rfl] at h2
      have e : φ ^ (n + 2) = φ ^ (n + 1) + φ ^ n := by
        have := Real.goldenRatio_sq
        calc φ ^ (n + 2) = φ ^ n * φ ^ 2 := by ring
          _ = φ ^ n * (φ + 1) := by rw [this]
          _ = φ ^ (n + 1) + φ ^ n := by ring
      rw [e]
      linarith

lemma blk_logphi_ge : 1 / 3 ≤ Real.log φ := by
  have h1 : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp (1 / 3) ≤ 3 / 2 := by
    by_contra h
    push Not at h
    have : (3 / 2 : ℝ) ^ 3 < Real.exp (1 / 3) ^ 3 := by gcongr
    rw [h1] at this; norm_num at this; linarith
  rw [Real.le_log_iff_exp_le Real.goldenRatio_pos]
  exact h3.trans fib_phi_ge

lemma blk_logphi_le : Real.log φ ≤ 1 := by
  have := Real.log_le_sub_one_of_pos Real.goldenRatio_pos
  have := Real.goldenRatio_lt_two; linarith

lemma blk_phi_rpow_nat (n : ℕ) : φ ^ (n : ℝ) = φ ^ n := Real.rpow_natCast φ n

lemma blk_phi_L {s : ℕ} {X : ℝ} (hX : 0 < X) : φ ^ (plawL φ s X) = X ^ s := by
  unfold plawL
  rw [mul_comm, Real.rpow_mul Real.goldenRatio_pos.le, Real.rpow_logb Real.goldenRatio_pos
    Real.one_lt_goldenRatio.ne' hX, Real.rpow_natCast]

lemma blk_plawProb_eq (ps : Bool) (X : ℝ) (E : ℕ → Prop) :
    plawProb ps X E = ∑ n ∈ Icc 1 ⌊X⌋₊,
      (Targets.mainSamplingWeight ps).value n / (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) *
        (if E n then 1 else 0) := by
  unfold plawProb plawCount
  rw [sum_div]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : E n
  · simp [h]
  · simp [h]

lemma blk_weight_le (ps : Bool) (n : ℕ) : (Targets.mainSamplingWeight ps).value n ≤ 1 := by
  cases ps <;> simp only [Targets.mainSamplingWeight, Bool.false_eq_true, ↓reduceIte,
    Targets.ArithmeticWeight.value] <;> split_ifs <;> norm_num

lemma blk_weight_nonneg (ps : Bool) (n : ℕ) : 0 ≤ (Targets.mainSamplingWeight ps).value n := by
  cases ps <;> simp only [Targets.mainSamplingWeight, Bool.false_eq_true, ↓reduceIte,
    Targets.ArithmeticWeight.value] <;> split_ifs <;> norm_num

lemma blk_weight_total (ps : Bool) (X : ℝ) :
    ∑ n ∈ Icc 1 ⌊X⌋₊, (Targets.mainSamplingWeight ps).value n =
      (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) := by
  have := Targets.mainSamplingWeight_sum ⌊X⌋₊ ps
  exact_mod_cast this

lemma blk_card_sample (ps : Bool) (X : ℝ) :
    ((blockSample ps X).card : ℂ) = (Targets.mainBaseline ⌊X⌋₊ ps : ℂ) := by
  have h := blk_weight_sum ps X (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, mul_one] at h
  rw [← h, Targets.mainSamplingWeight_sum]

lemma blk_mean_eq (ps : Bool) (X : ℝ) (f : ℕ → ℂ) :
    ∑ n ∈ Icc 1 ⌊X⌋₊, (((Targets.mainSamplingWeight ps).value n /
      (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) : ℝ) : ℂ) * f n = blockMean ps X f := by
  unfold blockMean
  rw [blk_card_sample, ← blk_weight_sum, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  push_cast; ring

lemma blk_fib_big {ℓ : ℝ} (hℓ : 16 ≤ ℓ) {W : ℕ} (hW : ℓ ^ 5 ≤ W) :
    Real.exp (ℓ ^ 3) < Nat.fib W := by
  have hℓ0 : 0 < ℓ := by linarith
  have h3 : 0 < ℓ ^ 3 := pow_pos hℓ0 3
  have h5 : 3 * ℓ ^ 3 + 2 < ℓ ^ 5 := by
    have : 16 * ℓ ^ 3 ≤ ℓ * ℓ ^ 3 := by nlinarith
    have : 16 * ℓ ^ 4 ≤ ℓ * ℓ ^ 4 := by nlinarith [pow_pos hℓ0 4]
    have e4 : ℓ * ℓ ^ 3 = ℓ ^ 4 := by ring
    have e5 : ℓ * ℓ ^ 4 = ℓ ^ 5 := by ring
    nlinarith
  have hW2 : 2 ≤ W := by
    have : (2 : ℝ) ≤ W := by linarith
    exact_mod_cast this
  have hfib := blk_fib_ge (W - 2)
  rw [show W - 2 + 2 = W by omega] at hfib
  refine lt_of_lt_of_le ?_ hfib
  rw [← Real.exp_log (pow_pos Real.goldenRatio_pos _), Real.log_pow]
  apply Real.exp_lt_exp.2
  have hW' : ((W - 2 : ℕ) : ℝ) = W - 2 := by rw [Nat.cast_sub hW2]; norm_num
  rw [hW']
  have hl := blk_logphi_ge
  have : ℓ ^ 3 < ((W : ℝ) - 2) / 3 := by linarith
  have hW0 : 0 ≤ (W : ℝ) - 2 := by linarith
  calc ℓ ^ 3 < ((W : ℝ) - 2) / 3 := this
    _ = ((W : ℝ) - 2) * (1 / 3) := by ring
    _ ≤ ((W : ℝ) - 2) * Real.log φ := mul_le_mul_of_nonneg_left hl hW0

lemma blk_kappa_cube {κ ℓ : ℝ} (hκ0 : 0 < κ) (hℓκ : 16 / κ ≤ ℓ) (hℓ1 : 1 ≤ ℓ) :
    16 ≤ κ * ℓ ^ 3 := by
  have h1 : 16 ≤ κ * ℓ := by rw [div_le_iff₀ hκ0] at hℓκ; linarith
  have h2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ1
  have e : κ * ℓ ^ 3 = (κ * ℓ) * ℓ ^ 2 := by ring
  rw [e]; nlinarith

lemma blk_pre_bound {κ ℓ : ℝ} {t K m : ℕ} (hκ1 : κ ≤ 1) (hℓ : 16 ≤ ℓ) (hℓm : (m : ℝ) + 3 ≤ ℓ)
    (htL : (t : ℝ) ≤ ℓ ^ 2) (hKle : (K : ℝ) ≤ Real.exp (κ * ℓ ^ 3)) :
    2 * (t : ℝ) * K * φ ^ ((m : ℝ) + 1) ≤ φ ^ (ℓ ^ 5 / 2) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hlogφ := blk_logphi_le
  have hlogφ' := blk_logphi_ge
  have hrp : ∀ y : ℝ, φ ^ y = Real.exp (y * Real.log φ) := fun y => by
    rw [Real.rpow_def_of_pos Real.goldenRatio_pos, mul_comm]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have hl2 : ℓ ^ 2 ≤ Real.exp (2 * ℓ) := by
    rw [show 2 * ℓ = ℓ + ℓ by ring, Real.exp_add, sq]
    have := Real.add_one_le_exp ℓ
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le
  have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hφm : φ ^ ((m : ℝ) + 1) ≤ Real.exp ((m : ℝ) + 1) := by
    rw [hrp]; exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : 0 < ℓ ^ 3 := pow_pos hℓ0 3
  have hKe : (K : ℝ) ≤ Real.exp (ℓ ^ 3) := hKle.trans (Real.exp_le_exp.2 (by nlinarith))
  have ht' : (t : ℝ) ≤ Real.exp (2 * ℓ) := htL.trans hl2
  calc 2 * (t : ℝ) * K * φ ^ ((m : ℝ) + 1)
      ≤ Real.exp 1 * Real.exp (2 * ℓ) * Real.exp (ℓ ^ 3) * Real.exp ((m : ℝ) + 1) := by
        gcongr
    _ = Real.exp (1 + 2 * ℓ + ℓ ^ 3 + ((m : ℝ) + 1)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (ℓ ^ 5 / 2 * Real.log φ) := by
        apply Real.exp_le_exp.2
        have hq : 6 * (1 + 2 * ℓ + ℓ ^ 3 + ((m : ℝ) + 1)) ≤ ℓ ^ 5 := by
          have a1 : 16 * ℓ ^ 3 ≤ ℓ ^ 4 := by
            have : ℓ ^ 4 = ℓ * ℓ ^ 3 := by ring
            rw [this]; nlinarith
          have a2 : 16 * ℓ ^ 4 ≤ ℓ ^ 5 := by
            have : ℓ ^ 5 = ℓ * ℓ ^ 4 := by ring
            rw [this]; nlinarith [pow_pos hℓ0 4]
          have a3 : 16 * ℓ ≤ ℓ ^ 2 := by rw [sq]; nlinarith
          have a4 : 16 * ℓ ^ 2 ≤ ℓ ^ 3 := by
            have : ℓ ^ 3 = ℓ * ℓ ^ 2 := by ring
            rw [this]; nlinarith [pow_pos hℓ0 2]
          linarith
        have h5 : 0 ≤ ℓ ^ 5 := by positivity
        have : ℓ ^ 5 / 6 ≤ ℓ ^ 5 / 2 * Real.log φ := by
          have : ℓ ^ 5 / 2 * (1 / 3) ≤ ℓ ^ 5 / 2 * Real.log φ :=
            mul_le_mul_of_nonneg_left hlogφ' (by positivity)
          linarith
        linarith
    _ = φ ^ (ℓ ^ 5 / 2) := (hrp _).symm

open GelfondSarnak.PisotNumeration.COst in
/-- Paper: Lemma `cllt:blockselected` (Joint comparison for selected blocks). -/
theorem blockSelected_holds : BlockSelectedStatement := by
  intro m hm P hP hdeg hlead
  have hs1 : 1 ≤ P.natDegree := hdeg
  obtain ⟨c₀, hc₀, hmodes⟩ := blockModes_holds P hP hdeg hlead 1 le_rfl
  obtain ⟨CM₀, XM, hM⟩ := hmodes (fun X => Real.log (plawL φ P.natDegree X) ^ 5)
    (blk_asymp_lower hs1) (blk_asymp_upper hs1)
  set CM := max CM₀ 0 with hCMdef
  have hCM : 0 ≤ CM := le_max_right _ _
  obtain ⟨C₁, hC₁, hcore⟩ := blk_core m
  obtain ⟨N₀, hN₀⟩ := mixed_intEval_nonneg_eventually (P := P) (fun n _ => hP n) hdeg hlead
  set κ : ℝ := min 1 (c₀ / 10) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκc : 10 * κ ≤ c₀ := by have := min_le_right 1 (c₀ / 10); linarith
  set ℓ₀ : ℝ := max (16 / κ) ((m : ℝ) + 3) with hℓ₀
  have hev : ∀ᶠ X : ℝ in atTop, XM ≤ X ∧ 2 ≤ X ∧ ℓ₀ ≤ Real.log (plawL φ P.natDegree X) ∧
      ∀ ps : Bool, (N₀ : ℝ) / (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) ≤
        Real.exp (-(Real.log (plawL φ P.natDegree X) ^ 3)) := by
    filter_upwards [eventually_ge_atTop XM, eventually_ge_atTop 2,
      (blk_ell_tendsto hs1).eventually (eventually_ge_atTop ℓ₀),
      blk_baseline_small hs1 N₀ true, blk_baseline_small hs1 N₀ false] with X h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, fun ps => by cases ps <;> assumption⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hev
  refine ⟨κ / 16, by positivity, 1 + C₁ * (2 + CM) + CM, X₀,
    fun ps X hX t ht1 htL i hi u neg => ?_⟩
  obtain ⟨hXM, hX2, hℓ, hbase⟩ := hX₀ X hX
  set L := plawL φ P.natDegree X with hL
  set ℓ := Real.log L with hℓdef
  set W := blockW L with hWdef
  have hℓ16 : 16 ≤ ℓ := by
    have : 16 ≤ 16 / κ := by rw [le_div_iff₀ hκ0]; linarith
    linarith [le_max_left (16 / κ) ((m : ℝ) + 3)]
  have hℓm : (m : ℝ) + 3 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hℓκ : 16 / κ ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hW : ℓ ^ 5 ≤ (W : ℝ) := Nat.le_ceil _
  have hℓ5 : 16 ≤ ℓ ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hℓ16 5]
  have hi2 : ∀ j, 2 ≤ i j := by
    intro j
    have : (W : ℝ) ≤ i j := by exact_mod_cast (hi j).1
    have : (2 : ℝ) ≤ i j := by linarith
    exact_mod_cast this
  have hX0 : 0 < X := by linarith
  -- the sample
  set B : ℝ := (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) with hB
  have hBpos : 0 < B := by
    have := PisotResidues.rc_baseline_lower ps hX2
    exact lt_of_lt_of_le (by have := Real.log_pos (by linarith : (1:ℝ) < X); positivity) this
  set ω : ℕ → ℝ := fun n => (Targets.mainSamplingWeight ps).value n / B with hω
  have hω0 : ∀ n ∈ Icc 1 ⌊X⌋₊, 0 ≤ ω n := fun n _ => div_nonneg (blk_weight_nonneg ps n) hBpos.le
  have hω1 : ∑ n ∈ Icc 1 ⌊X⌋₊, ω n = 1 := by
    simp only [hω]; rw [← sum_div, blk_weight_total, div_self hBpos.ne']
  set V : ℕ → ℝ := fun n => φ⁻¹ * (intEval P n : ℝ) with hV
  set E' : ℝ → Prop := fun y => ∀ j (s : Fin m), fibCircDigit (i j + s) y = u j s with hE'
  -- negative inputs
  have hneg : |plawProb ps X (fun n => ∀ j (s : Fin m), blockInputDigit P neg n (i j + s) = u j s)
      - ∑ n ∈ Icc 1 ⌊X⌋₊, ω n * (if E' (V n) then 1 else 0)| ≤ N₀ / B := by
    have hpl : plawProb ps X (fun n => ∀ j (s : Fin m), blockInputDigit P neg n (i j + s) = u j s)
        = ∑ n ∈ Icc 1 ⌊X⌋₊, ω n * (if (∀ j (s : Fin m), blockInputDigit P neg n (i j + s) = u j s)
          then 1 else 0) := by
      rw [blk_plawProb_eq]
      refine sum_congr rfl fun n _ => ?_
      simp only [hω, hB]
      congr 1
      split_ifs <;> rfl
    rw [hpl, ← sum_sub_distrib]
    have h01 : ∀ (p q : Prop) [Decidable p] [Decidable q],
        |(if p then (1:ℝ) else 0) - (if q then 1 else 0)| ≤ 1 := by
      intro p q _ _; split_ifs <;> norm_num
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g := fun n => if n < N₀ then 1 / B else 0) fun n hn => ?_).trans ?_)
    · by_cases hlt : n < N₀
      · simp only [hlt, ↓reduceIte]
        rw [← mul_sub, abs_mul, abs_of_nonneg (hω0 n hn)]
        have := h01 (∀ j (s : Fin m), blockInputDigit P neg n (i j + s) = u j s) (E' (V n))
        have hωle : ω n ≤ 1 / B := div_le_div_of_nonneg_right (blk_weight_le ps n) hBpos.le
        nlinarith [hω0 n hn, abs_nonneg ((if (∀ j (s : Fin m),
          blockInputDigit P neg n (i j + s) = u j s) then (1:ℝ) else 0) - (if E' (V n) then 1 else 0))]
      · simp only [hlt, ↓reduceIte]
        have hnn : 0 ≤ intEval P n := hN₀ n (by omega)
        have hiff : (∀ j (s : Fin m), blockInputDigit P neg n (i j + s) = u j s) ↔ E' (V n) := by
          have e : ∀ k, blockInputDigit P neg n k = fibCircDigit k (V n) := by
            intro k
            unfold blockInputDigit
            rw [ite_eq_left_of_eq_true _ _ (eq_true hnn), blk_digit_circ]
            simp only [hV]
            congr 2
            exact_mod_cast Int.toNat_of_nonneg hnn
          simp only [e, hE']
        simp only [hiff, sub_self, abs_zero, le_refl]
    · rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard : ((Icc 1 ⌊X⌋₊).filter (fun n => n < N₀)).card ≤ N₀ := by
        calc ((Icc 1 ⌊X⌋₊).filter (fun n => n < N₀)).card ≤ (range N₀).card :=
              card_le_card (fun n hn => by simp only [mem_filter] at hn; simpa using hn.2)
          _ = N₀ := card_range N₀
      have : (((Icc 1 ⌊X⌋₊).filter (fun n => n < N₀)).card : ℝ) ≤ N₀ := by exact_mod_cast hcard
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right this hBpos.le
  have hbase' : N₀ / B ≤ Real.exp (-(κ / 16 * ℓ ^ 3)) := by
    refine (hbase ps).trans (Real.exp_le_exp.2 ?_)
    have : 0 ≤ ℓ ^ 3 := by positivity
    have : κ / 16 * ℓ ^ 3 ≤ ℓ ^ 3 := by nlinarith
    linarith
  have hexp0 : 0 < Real.exp (-(κ / 16 * ℓ ^ 3)) := Real.exp_pos _
  -- the chain
  set Ev := {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ j (s : Fin m), fibCircDigit (i j + s) x = u j s}
  have hEv_meas : MeasurableSet {x : ℝ | E' x} := by
    simp only [hE', Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun s =>
      (fibCircDigit_measurable _) (measurableSet_singleton _)
  have hvol : (volume Ev).toReal = (volume.restrict (Set.Ico (0 : ℝ) 1) {x | E' x}).toReal := by
    rw [Measure.restrict_apply hEv_meas]
    have : Ev = {x | E' x} ∩ Set.Ico (0 : ℝ) 1 := by
      ext x
      simp only [Ev, hE', Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [this]
  have hCpos : 1 ≤ 1 + C₁ * (2 + CM) + CM := by
    have : 0 ≤ C₁ * (2 + CM) := by positivity
    linarith
  by_cases hall : ∀ j, ∃ M ∈ topWords fibOneA (i j - 1) (i j - 1 + m),
      ∀ s : Fin m, digit fibOneA (i j - 1 + s) M = u j s
  swap
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hno : ∀ y, ¬ E' y := fun y hy =>
      blk_event_none (hi2 j₀) hm (u j₀) (by push Not; exact hj₀) y (hy j₀)
    have hzero : ∑ n ∈ Icc 1 ⌊X⌋₊, ω n * (if E' (V n) then 1 else 0) = 0 :=
      sum_eq_zero fun n _ => by simp [hno]
    have hEv0 : Ev = ∅ := by
      ext x
      simp only [Ev, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h; exact hno x h
    rw [hEv0, measure_empty, ENNReal.toReal_zero, sub_zero]
    rw [hzero, sub_zero] at hneg
    calc _ ≤ N₀ / B := hneg
      _ ≤ Real.exp (-(κ / 16 * ℓ ^ 3)) := hbase'
      _ ≤ (1 + C₁ * (2 + CM) + CM) * Real.exp (-(κ / 16 * ℓ ^ 3)) :=
          le_mul_of_one_le_left hexp0.le hCpos
  choose M hMw hMu using hall
  set lo : Fin t → ℕ := fun j => i j - 1 with hlo
  set hc : Fin t → ℕ := fun j => i j - 1 + m with hhc
  set H : ℕ := ⌊L - W⌋₊ + m with hH
  set K : ℕ := ⌊Real.exp (κ * ℓ ^ 3)⌋₊ with hKdef
  set η : ℝ := CM * Real.exp (-(c₀ * ℓ ^ 5)) with hη
  have hiL : ∀ j, (i j : ℝ) ≤ L - W := fun j => (hi j).2
  have hLW0 : 0 ≤ L - W := le_trans (Nat.cast_nonneg _) (hiL ⟨0, ht1⟩)
  have hcH : ∀ j, hc j ≤ H := by
    intro j
    have := Nat.le_floor (hiL j)
    simp only [hhc, hH]; omega
  have hj : ∀ j, 1 ≤ lo j ∧ lo j < hc j ∧ hc j ≤ lo j + m ∧ hc j ≤ H ∧
      M j ∈ topWords fibOneA (lo j) (hc j) := fun j => by
    have := hi2 j
    exact ⟨by simp only [hlo]; omega, by simp only [hlo, hhc]; omega, le_refl _, hcH j, hMw j⟩
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hκℓ3 : 16 ≤ κ * ℓ ^ 3 := blk_kappa_cube hκ0 hℓκ hℓ1
  have hE3 : 3 ≤ Real.exp (κ * ℓ ^ 3) := by
    have := Real.add_one_le_exp (κ * ℓ ^ 3); linarith
  have hK2 : 2 ≤ K := Nat.le_floor (by push_cast; linarith)
  have hKle : (K : ℝ) ≤ Real.exp (κ * ℓ ^ 3) := Nat.floor_le (Real.exp_pos _).le
  have hK1 : Real.exp (κ * ℓ ^ 3) / 2 ≤ K := by
    have := Nat.lt_floor_add_one (Real.exp (κ * ℓ ^ 3)); linarith
  -- `K < F_{h_j}`
  have hW2 : 2 ≤ W := by
    have : (2 : ℝ) ≤ W := by linarith
    exact_mod_cast this
  have hKf : ∀ j, K < Nat.fib (hc j) := by
    intro j
    have hWi : W ≤ i j := (hi j).1
    have hFW : (Nat.fib W : ℝ) ≤ Nat.fib (hc j) := by
      exact_mod_cast Nat.fib_mono (by simp only [hhc]; omega)
    have hFb := blk_fib_big hℓ16 hW
    have h3 : 0 < ℓ ^ 3 := pow_pos (by linarith) 3
    have hκ3 : κ * ℓ ^ 3 ≤ ℓ ^ 3 := by nlinarith
    have : (K : ℝ) < Nat.fib (hc j) :=
      lt_of_le_of_lt (hKle.trans (Real.exp_le_exp.2 hκ3)) (lt_of_lt_of_le hFb hFW)
    exact Nat.cast_lt.1 this
  -- the frequency range of `cllt:blockmodeslemma`
  have hbig : 2 * (t : ℝ) * K * Nat.fib (H + 1) ≤
      X ^ P.natDegree * φ ^ (-(Real.log (plawL φ P.natDegree X) ^ 5 / 2)) := by
    have hφ1 : (1 : ℝ) ≤ φ := Real.one_lt_goldenRatio.le
    have hF : (Nat.fib (H + 1) : ℝ) ≤ φ ^ (L - W + m + 1) := by
      refine (fib_le_phi_pow (H + 1)).trans ?_
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hφ1
      have := Nat.floor_le hLW0
      simp only [hH]; push_cast; linarith
    have hsplit : φ ^ (L - W + m + 1) = X ^ P.natDegree * (φ ^ ((m : ℝ) + 1) * φ ^ (-(W : ℝ))) := by
      rw [← blk_phi_L hX0, ← Real.rpow_add Real.goldenRatio_pos, ← Real.rpow_add Real.goldenRatio_pos]
      congr 1; ring
    have hpre := blk_pre_bound hκ1 hℓ16 hℓm htL hKle
    have hWφ : φ ^ (-(W : ℝ)) ≤ φ ^ (-(ℓ ^ 5)) :=
      Real.rpow_le_rpow_of_exponent_le hφ1 (by linarith)
    have hXs : 0 ≤ X ^ P.natDegree := pow_nonneg hX0.le _
    calc 2 * (t : ℝ) * K * Nat.fib (H + 1)
        ≤ 2 * (t : ℝ) * K * (X ^ P.natDegree * (φ ^ ((m : ℝ) + 1) * φ ^ (-(W : ℝ)))) := by
          rw [← hsplit]; gcongr
      _ = X ^ P.natDegree * ((2 * (t : ℝ) * K * φ ^ ((m : ℝ) + 1)) * φ ^ (-(W : ℝ))) := by ring
      _ ≤ X ^ P.natDegree * (φ ^ (ℓ ^ 5 / 2) * φ ^ (-(ℓ ^ 5))) := by gcongr
      _ = X ^ P.natDegree * φ ^ (-(Real.log (plawL φ P.natDegree X) ^ 5 / 2)) := by
          rw [← Real.rpow_add Real.goldenRatio_pos]; congr 2; simp only [hℓdef, hL]; ring
  have hexpb : ∀ c : ℤ, c ≠ 0 → (|c| : ℝ) ≤ 2 * t * K * Nat.fib (H + 1) →
      ‖∑ n ∈ Icc 1 ⌊X⌋₊, (ω n : ℂ) * eR (V n * c)‖ ≤ η := by
    intro c hc hcb
    have e : ∀ n, eR (V n * c) =
        eR ((((-c : ℤ) : ℝ) + ((c : ℤ) : ℝ) * φ) / ((1 : ℕ) : ℝ) * (intEval P n : ℝ)) := by
      intro n
      congr 1
      simp only [hV, blk_inv_phi]
      push_cast; ring
    simp only [e]
    have hmean := blk_mean_eq ps X
      (fun n => eR ((((-c : ℤ) : ℝ) + ((c : ℤ) : ℝ) * φ) / ((1 : ℕ) : ℝ) * (intEval P n : ℝ)))
    have hnorm : ‖∑ n ∈ Icc 1 ⌊X⌋₊, (ω n : ℂ) *
        eR ((((-c : ℤ) : ℝ) + ((c : ℤ) : ℝ) * φ) / ((1 : ℕ) : ℝ) * (intEval P n : ℝ))‖ =
        ‖blockMean ps X
          (fun n => eR ((((-c : ℤ) : ℝ) + ((c : ℤ) : ℝ) * φ) / ((1 : ℕ) : ℝ) * (intEval P n : ℝ)))‖ := by
      rw [← hmean]
    rw [hnorm]
    have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc
    have := hM ps X hXM (-c) c h1 (by
      exact hcb.trans hbig)
    refine this.trans ?_
    simp only [hη]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hη0 : 0 ≤ η := by positivity
  have hC := hcore t lo hc M H K (Icc 1 ⌊X⌋₊) ω V η hj hK2 hKf hω0 hω1 hη0 hexpb
  have hprod : ∀ y, ∏ j, blkRd (lo j) (hc j) (M j) (blkZ (hc j) y) = if E' y then 1 else 0 := by
    intro y
    simp only [hlo, hhc, blk_event_line (hi2 _) hm (hMw _) (u _) (hMu _) y]
    rw [Finset.prod_boole]
    simp [hE']
  simp only [hprod] at hC
  have hsumC : ∑ n ∈ Icc 1 ⌊X⌋₊, (ω n : ℂ) * (if E' (V n) then 1 else 0) =
      ((∑ n ∈ Icc 1 ⌊X⌋₊, ω n * (if E' (V n) then 1 else 0) : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have hintC : ∫ x in Set.Ico (0 : ℝ) 1, (if E' x then (1 : ℂ) else 0) =
      (((volume.restrict (Set.Ico (0 : ℝ) 1)) {x | E' x}).toReal : ℂ) := by
    have : (fun x => if E' x then (1 : ℂ) else 0) =
        fun x => (({x | E' x}.indicator (1 : ℝ → ℝ) x : ℝ) : ℂ) := by
      funext x
      by_cases h : E' x
      · simp [Set.indicator, h]
      · simp [Set.indicator, h]
    rw [this, integral_complex_ofReal, integral_indicator_one hEv_meas]
    rfl
  rw [hsumC, hintC, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hC
  obtain ⟨hn1, hn2⟩ := blk_numeric (CM := CM) hκ0 hκ1 hκc hℓκ hCM htL hK1 hKle
  rw [hvol]
  calc |plawProb ps X (fun n => ∀ j (s : Fin m), blockInputDigit P neg n (i j + s) = u j s) -
        (volume.restrict (Set.Ico (0 : ℝ) 1) {x | E' x}).toReal|
      ≤ |plawProb ps X (fun n => ∀ j (s : Fin m), blockInputDigit P neg n (i j + s) = u j s) -
          ∑ n ∈ Icc 1 ⌊X⌋₊, ω n * (if E' (V n) then 1 else 0)| +
        |∑ n ∈ Icc 1 ⌊X⌋₊, ω n * (if E' (V n) then 1 else 0) -
          (volume.restrict (Set.Ico (0 : ℝ) 1) {x | E' x}).toReal| := abs_sub_le _ _ _
    _ ≤ Real.exp (-(κ / 16 * ℓ ^ 3)) + (C₁ * (t * ((K : ℝ) ^ (-(1 / 8 : ℝ)) +
          (K : ℝ) ^ 2 * η)) + (2 * K + 1) ^ (2 * t) * η) := by
        gcongr
        · exact hneg.trans hbase'
        · refine hC.trans (le_of_eq ?_); ring
    _ ≤ Real.exp (-(κ / 16 * ℓ ^ 3)) + (C₁ * ((2 + CM) * Real.exp (-(κ / 16 * ℓ ^ 3))) +
          CM * Real.exp (-(κ / 16 * ℓ ^ 3))) := by
        gcongr
    _ = (1 + C₁ * (2 + CM) + CM) * Real.exp (-(κ / 16 * Real.log (plawL φ P.natDegree X) ^ 3)) := by
        ring
