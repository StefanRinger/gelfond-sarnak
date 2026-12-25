import GelfondSarnak.LocalLaws.BlockSelB
import GelfondSarnak.PisotResidues.RankCongruence

/-!
# Asymptotics, events and bookkeeping for Lemma `cllt:blockselected`

* `blk_asymp_lower`, `blk_asymp_upper`: `w(X) = (log L)^5` satisfies `log log X = o(w)` and
  `w = o(log X)` (the hypotheses of `cllt:blockmodeslemma`);
* `blk_baseline_small`: `N/B(X) ≤ exp(-(log L)³)` eventually (bounded changes of inputs);
* `blk_event_line`, `blk_event_none`, `blk_digit_circ`: the word events as readouts along the
  line, for the circle and (through `fibCircDigit (φ⁻¹ v) = fibDigit v`) for integers;
* `blk_weight_sum`: the weighted sample sum is the sum over `blockSample`;
* `blk_numeric`: the error terms of `blk_core` with `K ≍ exp(κ(log L)³)`, `t ≤ (log L)²`,
  `η ≍ exp(-c₀(log L)^5)`, `κ ≤ min(1, c₀/10)` are `O(exp(-(κ/16)(log L)³))`.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration Filter Asymptotics
open scoped goldenRatio

/-! ### Asymptotics in `X` for Lemma `cllt:blockselected` -/

lemma blk_logphi_pos : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio

/-- `log L = a + log log X` with `a = log(s / log φ)`. -/
lemma blk_logL_eq {s : ℕ} (hs : 1 ≤ s) {X : ℝ} (hX : 1 < X) :
    Real.log (plawL φ s X) = Real.log (s / Real.log φ) + Real.log (Real.log X) := by
  have hl := blk_logphi_pos
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs
  have hlX : 0 < Real.log X := Real.log_pos hX
  have : plawL φ s X = (s / Real.log φ) * Real.log X := by
    unfold plawL; rw [Real.logb]; ring
  rw [this, Real.log_mul (by positivity) hlX.ne']

lemma blk_loglog_tendsto : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma blk_ell_tendsto {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun X => Real.log (plawL φ s X)) atTop atTop := by
  refine tendsto_atTop_add_const_left _ (Real.log (s / Real.log φ)) blk_loglog_tendsto
    |>.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  rw [blk_logL_eq hs hX]

/-- Eventually `log log X / 2 ≤ log L ≤ 2 log log X`. -/
lemma blk_logL_bounds {s : ℕ} (hs : 1 ≤ s) : ∀ᶠ X : ℝ in atTop,
    Real.log (Real.log X) / 2 ≤ Real.log (plawL φ s X) ∧
      Real.log (plawL φ s X) ≤ 2 * Real.log (Real.log X) ∧ 1 ≤ Real.log (Real.log X) := by
  set a := Real.log (s / Real.log φ)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    blk_loglog_tendsto.eventually (eventually_ge_atTop (2 * |a| + 1))] with X hX hy
  rw [blk_logL_eq hs hX]
  have := abs_nonneg a
  refine ⟨?_, ?_, by linarith⟩ <;> cases abs_cases a <;> linarith

lemma blk_asymp_lower {s : ℕ} (hs : 1 ≤ s) :
    (fun X : ℝ => Real.log (Real.log X)) =o[atTop] fun X => Real.log (plawL φ s X) ^ 5 := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [blk_logL_bounds hs,
    blk_loglog_tendsto.eventually (eventually_ge_atTop (32 / c + 1))] with X hb hy
  obtain ⟨h1, -, h3⟩ := hb
  set y := Real.log (Real.log X)
  have hy0 : 0 ≤ y := by linarith
  have hl0 : 0 ≤ Real.log (plawL φ s X) := by linarith
  rw [Real.norm_of_nonneg hy0, Real.norm_of_nonneg (pow_nonneg hl0 5)]
  have hp : (y / 2) ^ 5 ≤ Real.log (plawL φ s X) ^ 5 := pow_le_pow_left₀ (by linarith) h1 5
  have hy4 : 32 / c ≤ y ^ 4 := by
    have : y ≤ y ^ 4 := by
      calc y = y * 1 ^ 3 := by ring
        _ ≤ y * y ^ 3 := by gcongr
        _ = y ^ 4 := by ring
    linarith
  have : y ≤ c * (y / 2) ^ 5 := by
    have e : c * (y / 2) ^ 5 = c / 32 * (y * y ^ 4) := by ring
    rw [e]
    have h4 : 32 / c * c = 32 := by field_simp
    have : y * (32 / c) ≤ y * y ^ 4 := mul_le_mul_of_nonneg_left hy4 hy0
    have : c / 32 * (y * (32 / c)) = y := by field_simp
    nlinarith
  calc y ≤ c * (y / 2) ^ 5 := this
    _ ≤ c * Real.log (plawL φ s X) ^ 5 := by gcongr

lemma blk_asymp_upper {s : ℕ} (hs : 1 ≤ s) :
    (fun X => Real.log (plawL φ s X) ^ 5) =o[atTop] Real.log := by
  rw [isLittleO_iff]
  intro c hc
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 5)).bound (show 0 < c / 32 by positivity)
  filter_upwards [blk_logL_bounds hs, Real.tendsto_log_atTop.eventually hlo,
    eventually_gt_atTop (1 : ℝ)] with X hb hX hX1
  obtain ⟨h1, h2, h3⟩ := hb
  have hlX : 0 < Real.log X := Real.log_pos hX1
  have hl0 : 0 ≤ Real.log (plawL φ s X) := by linarith
  simp only [id] at hX
  rw [Real.norm_of_nonneg (pow_nonneg hl0 5), Real.norm_of_nonneg hlX.le]
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) 5), Real.norm_of_nonneg hlX.le] at hX
  calc Real.log (plawL φ s X) ^ 5 ≤ (2 * Real.log (Real.log X)) ^ 5 :=
        pow_le_pow_left₀ hl0 h2 5
    _ = 32 * Real.log (Real.log X) ^ 5 := by ring
    _ ≤ 32 * (c / 32 * Real.log X) := by gcongr
    _ = c * Real.log X := by ring

/-- Eventually `N / B(X) ≤ exp(-(log L)³)`. -/
lemma blk_baseline_small {s : ℕ} (hs : 1 ≤ s) (N : ℝ) (ps : Bool) : ∀ᶠ X : ℝ in atTop,
    N / (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) ≤ Real.exp (-(Real.log (plawL φ s X) ^ 3)) := by
  have hlo3 := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (show (0 : ℝ) < 1 / 16 by norm_num)
  have hlo1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < Real.log 2 / (12 * (|N| + 1)) by positivity)
  filter_upwards [blk_logL_bounds hs, Real.tendsto_log_atTop.eventually hlo3, hlo1,
    eventually_ge_atTop (2 : ℝ)] with X hb hX3 hX1 hX2
  obtain ⟨h1, h2, h3⟩ := hb
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  simp only [id] at hX3
  have hll0 : 0 ≤ Real.log (Real.log X) := by linarith
  rw [Real.norm_of_nonneg (pow_nonneg hll0 3), Real.norm_of_nonneg hlX.le] at hX3
  rw [Real.norm_of_nonneg hlX.le, Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hX1
  have hB := PisotResidues.rc_baseline_lower ps hX2
  have hBpos : 0 < (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) :=
    lt_of_lt_of_le (by positivity) hB
  -- `(log L)³ ≤ log X / 2`
  have hl3 : Real.log (plawL φ s X) ^ 3 ≤ Real.log X / 2 := by
    have hl0 : 0 ≤ Real.log (plawL φ s X) := by linarith
    calc Real.log (plawL φ s X) ^ 3 ≤ (2 * Real.log (Real.log X)) ^ 3 :=
          pow_le_pow_left₀ hl0 h2 3
      _ = 8 * Real.log (Real.log X) ^ 3 := by ring
      _ ≤ 8 * (1 / 16 * Real.log X) := by gcongr
      _ = Real.log X / 2 := by ring
  have hsq : Real.exp (Real.log X / 2) = X ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hX0]; ring_nf
  have hexp : X ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-(Real.log (plawL φ s X) ^ 3)) := by
    rw [Real.rpow_neg hX0.le, ← hsq, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  refine le_trans ?_ hexp
  have hsqX : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  rw [Real.rpow_neg hX0.le, div_le_iff₀ hBpos]
  -- `N ≤ X^{-1/2} B(X)` from `B(X) ≥ (log 2/6) X / log X` and `log X ≤ c X^{1/2}`
  have hXs : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
    rw [← Real.rpow_add hX0]; norm_num
  have key : |N| + 1 ≤ (X ^ (1 / 2 : ℝ))⁻¹ * (Real.log 2 / 6 * X / Real.log X) := by
    rw [le_inv_mul_iff₀ hsqX, le_div_iff₀ hlX]
    have : Real.log X ≤ Real.log 2 / (12 * (|N| + 1)) * X ^ (1 / 2 : ℝ) := hX1
    have hN1 : 0 < |N| + 1 := by positivity
    calc X ^ (1 / 2 : ℝ) * (|N| + 1) * Real.log X
        ≤ X ^ (1 / 2 : ℝ) * (|N| + 1) * (Real.log 2 / (12 * (|N| + 1)) * X ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = Real.log 2 / 12 * (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by field_simp
      _ ≤ Real.log 2 / 6 * X := by
          rw [hXs]
          have : 0 ≤ Real.log 2 * X := mul_nonneg (Real.log_nonneg (by norm_num)) hX0.le
          linarith
  have : N ≤ |N| + 1 := by have := le_abs_self N; linarith
  calc N ≤ (X ^ (1 / 2 : ℝ))⁻¹ * (Real.log 2 / 6 * X / Real.log X) := this.trans key
    _ ≤ (X ^ (1 / 2 : ℝ))⁻¹ * (Targets.mainBaseline ⌊X⌋₊ ps : ℝ) := by gcongr

/-! ### Events -/

open GelfondSarnak.PisotNumeration.COst in
lemma blk_event_line {m i M : ℕ} (hi : 2 ≤ i) (hm : 1 ≤ m)
    (hM : M ∈ topWords fibOneA (i - 1) (i - 1 + m)) (u : Fin m → ℕ)
    (hMu : ∀ s : Fin m, digit fibOneA (i - 1 + s) M = u s) (x : ℝ) :
    blkRd (i - 1) (i - 1 + m) M (blkZ (i - 1 + m) x) =
      if ∀ s : Fin m, fibCircDigit (i + s) x = u s then 1 else 0 := by
  classical
  unfold blkZ
  rw [blkRd_line (by omega) (by omega) hM]
  have hc : ∀ j, circDigit fibOneA j x = fibCircDigit (j + 1) x :=
    fun j => fibInterface_holds.2.2.2.2.1 j x
  have hiff : (∀ j, i - 1 ≤ j → j < i - 1 + m → circDigit fibOneA j x = digit fibOneA j M) ↔
      ∀ s : Fin m, fibCircDigit (i + s) x = u s := by
    constructor
    · intro h s
      have := h (i - 1 + s) (by omega) (by omega)
      rw [hc, hMu, show i - 1 + (s : ℕ) + 1 = i + s by omega] at this
      exact this
    · intro h j hj1 hj2
      have := h ⟨j - (i - 1), by omega⟩
      have e : i - 1 + (⟨j - (i - 1), by omega⟩ : Fin m).val = j := by simp; omega
      rw [hc, show j + 1 = i + (⟨j - (i - 1), by omega⟩ : Fin m).val by simp; omega, this,
        ← hMu, e]
  by_cases h : ∀ s : Fin m, fibCircDigit (i + s) x = u s
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff.1 h'))),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

open GelfondSarnak.PisotNumeration.COst in
/-- If no word on `[lo, h)` has the prescribed digits, no circle point has them. -/
lemma blk_event_none {m i : ℕ} (hi : 2 ≤ i) (hm : 1 ≤ m) (u : Fin m → ℕ)
    (hno : ¬ ∃ M ∈ topWords fibOneA (i - 1) (i - 1 + m),
      ∀ s : Fin m, digit fibOneA (i - 1 + s) M = u s) (x : ℝ) :
    ¬ ∀ s : Fin m, fibCircDigit (i + s) x = u s := by
  intro h
  obtain ⟨M, ⟨hM, n, hn⟩, -⟩ :=
    (cost_cell_tiling fibOneA_bounded (lo := i - 1) (h := i - 1 + m) (by omega) (by omega)).1
      (x • lvec fibOneA (i - 1 + m))
  have hr := ((cost_cell_tiling fibOneA_bounded (lo := i - 1) (h := i - 1 + m) (by omega)
    (by omega)).2 x M hM).1 ⟨n, hn⟩
  refine hno ⟨M, hM, fun s => ?_⟩
  have := hr (i - 1 + s) (by omega) (by omega)
  rw [fibInterface_holds.2.2.2.2.1, show i - 1 + (s : ℕ) + 1 = i + s by omega, h s] at this
  exact this.symm

lemma blk_inv_phi : φ⁻¹ = φ - 1 :=
  inv_eq_of_mul_eq_one_right (by linear_combination Real.goldenRatio_sq)

/-- Integer digits are circle digits at `φ⁻¹ v`. -/
lemma blk_digit_circ (k v : ℕ) : fibDigit k v = fibCircDigit k (φ⁻¹ * v) := by
  rw [blk_inv_phi, ← fibCellsArcs_holds.2.2.2.1 k v]
  unfold fibCircDigit
  rw [show (φ - 1) * (v : ℝ) = φ * v + ((-(v : ℤ) : ℤ) : ℝ) by push_cast; ring,
    fibCircWord_add_int]

lemma blk_weight_sum (ps : Bool) (X : ℝ) (f : ℕ → ℂ) :
    ∑ n ∈ Icc 1 ⌊X⌋₊, ((Targets.mainSamplingWeight ps).value n : ℂ) * f n =
      ∑ n ∈ blockSample ps X, f n := by
  cases ps
  · simp only [Targets.mainSamplingWeight, Bool.false_eq_true, ↓reduceIte, blockSample,
      Targets.ArithmeticWeight.value]
    refine sum_congr rfl fun n hn => ?_
    have : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
    simp [this]
  · simp only [Targets.mainSamplingWeight, ↓reduceIte, blockSample,
      Targets.ArithmeticWeight.value]
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> simp

/-! ### The numerical bookkeeping in `ℓ = log L` -/

lemma blk_numeric {κ c₀ ℓ CM : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hκc : 10 * κ ≤ c₀)
    (hℓ : 16 / κ ≤ ℓ) (hCM : 0 ≤ CM) {t K : ℕ} (ht : (t : ℝ) ≤ ℓ ^ 2)
    (hK1 : Real.exp (κ * ℓ ^ 3) / 2 ≤ K) (hK2 : (K : ℝ) ≤ Real.exp (κ * ℓ ^ 3)) :
    (t : ℝ) * ((K : ℝ) ^ (-(1 / 8 : ℝ)) + (K : ℝ) ^ 2 * (CM * Real.exp (-(c₀ * ℓ ^ 5)))) ≤
        (2 + CM) * Real.exp (-(κ / 16 * ℓ ^ 3)) ∧
      (2 * (K : ℝ) + 1) ^ (2 * t) * (CM * Real.exp (-(c₀ * ℓ ^ 5))) ≤
        CM * Real.exp (-(κ / 16 * ℓ ^ 3)) := by
  have h16 : 16 ≤ ℓ := by
    have : 16 ≤ 16 / κ := by rw [le_div_iff₀ hκ0]; linarith
    linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hκℓ : 16 ≤ κ * ℓ := by rw [div_le_iff₀ hκ0] at hℓ; linarith
  have hl35 : ℓ ^ 3 ≤ ℓ ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  set E := Real.exp (κ * ℓ ^ 3) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK1
  -- (p1) `ℓ² ≤ exp((κ/16)ℓ³)`
  have p1 : ℓ ^ 2 ≤ Real.exp (κ / 16 * ℓ ^ 3) := by
    have : ℓ ^ 2 ≤ κ / 16 * ℓ ^ 3 := by
      have e : κ / 16 * ℓ ^ 3 = (κ * ℓ / 16) * ℓ ^ 2 := by ring
      rw [e]
      have : 1 ≤ κ * ℓ / 16 := by linarith
      nlinarith [sq_nonneg ℓ]
    exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  -- (p2) `K^{-1/8} ≤ 2 exp(-κℓ³/8)`
  have p2 : (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 * Real.exp (-(κ * ℓ ^ 3 / 8)) := by
    rw [Real.rpow_def_of_pos hKpos]
    have hlog : κ * ℓ ^ 3 - Real.log 2 ≤ Real.log K := by
      have := Real.log_le_log (by positivity) hK1
      rw [Real.log_div (by positivity) (by norm_num), hE, Real.log_exp] at this
      exact this
    have h2 : Real.exp (Real.log 2 / 8) ≤ 2 := by
      calc Real.exp (Real.log 2 / 8) ≤ Real.exp (Real.log 2) :=
            Real.exp_le_exp.2 (by have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num); linarith)
        _ = 2 := Real.exp_log (by norm_num)
    calc Real.exp (Real.log K * -(1 / 8)) ≤ Real.exp (Real.log 2 / 8 + -(κ * ℓ ^ 3 / 8)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (Real.log 2 / 8) * Real.exp (-(κ * ℓ ^ 3 / 8)) := Real.exp_add _ _
      _ ≤ 2 * Real.exp (-(κ * ℓ ^ 3 / 8)) := by gcongr
  have hexpm : ∀ a b : ℝ, Real.exp a * Real.exp b = Real.exp (a + b) := fun a b =>
    (Real.exp_add a b).symm
  refine ⟨?_, ?_⟩
  · have q1 : (t : ℝ) * (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 * Real.exp (-(κ / 16 * ℓ ^ 3)) := by
      calc (t : ℝ) * (K : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ℓ ^ 2 * (2 * Real.exp (-(κ * ℓ ^ 3 / 8))) :=
            mul_le_mul ht p2 (by positivity) (by positivity)
        _ ≤ Real.exp (κ / 16 * ℓ ^ 3) * (2 * Real.exp (-(κ * ℓ ^ 3 / 8))) := by gcongr
        _ = 2 * Real.exp (κ / 16 * ℓ ^ 3 + -(κ * ℓ ^ 3 / 8)) := by rw [← hexpm]; ring
        _ = 2 * Real.exp (-(κ / 16 * ℓ ^ 3)) := by ring_nf
    have q2 : (t : ℝ) * ((K : ℝ) ^ 2 * (CM * Real.exp (-(c₀ * ℓ ^ 5)))) ≤
        CM * Real.exp (-(κ / 16 * ℓ ^ 3)) := by
      have hK2' : (K : ℝ) ^ 2 ≤ Real.exp (2 * (κ * ℓ ^ 3)) := by
        rw [show 2 * (κ * ℓ ^ 3) = κ * ℓ ^ 3 + κ * ℓ ^ 3 by ring, Real.exp_add, ← hE, sq]
        exact mul_le_mul hK2 hK2 hKpos.le (by positivity)
      have hexp : 2 * (κ * ℓ ^ 3) + -(c₀ * ℓ ^ 5) ≤ -(κ / 16 * ℓ ^ 3) - κ / 16 * ℓ ^ 3 := by
        have : 10 * κ * ℓ ^ 5 ≤ c₀ * ℓ ^ 5 := by gcongr
        nlinarith
      calc (t : ℝ) * ((K : ℝ) ^ 2 * (CM * Real.exp (-(c₀ * ℓ ^ 5))))
          ≤ ℓ ^ 2 * (Real.exp (2 * (κ * ℓ ^ 3)) * (CM * Real.exp (-(c₀ * ℓ ^ 5)))) := by
            gcongr
        _ ≤ Real.exp (κ / 16 * ℓ ^ 3) * (Real.exp (2 * (κ * ℓ ^ 3)) *
            (CM * Real.exp (-(c₀ * ℓ ^ 5)))) := by gcongr
        _ = CM * Real.exp (κ / 16 * ℓ ^ 3 + (2 * (κ * ℓ ^ 3) + -(c₀ * ℓ ^ 5))) := by
            rw [← hexpm, ← hexpm]; ring
        _ ≤ CM * Real.exp (-(κ / 16 * ℓ ^ 3)) := by
            gcongr; linarith
    rw [mul_add]; linarith
  · have h3 : 2 * (K : ℝ) + 1 ≤ 3 * E := by linarith
    have hpow : (2 * (K : ℝ) + 1) ^ (2 * t) ≤ Real.exp (2 * ℓ ^ 2 * (Real.log 3 + κ * ℓ ^ 3)) := by
      have hb : 0 < 2 * (K : ℝ) + 1 := by positivity
      calc (2 * (K : ℝ) + 1) ^ (2 * t) ≤ (3 * E) ^ (2 * t) := by gcongr
        _ = Real.exp (((2 * t : ℕ) : ℝ) * (Real.log 3 + κ * ℓ ^ 3)) := by
            rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num), ← hE]
        _ ≤ Real.exp (2 * ℓ ^ 2 * (Real.log 3 + κ * ℓ ^ 3)) := by
            apply Real.exp_le_exp.2
            have : 0 ≤ Real.log 3 + κ * ℓ ^ 3 := by
              have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num); positivity
            push_cast
            nlinarith
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have hexp : 2 * ℓ ^ 2 * (Real.log 3 + κ * ℓ ^ 3) + -(c₀ * ℓ ^ 5) ≤ -(κ / 16 * ℓ ^ 3) := by
      have hc : 10 * κ * ℓ ^ 5 ≤ c₀ * ℓ ^ 5 := by gcongr
      have hl23 : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have e5 : ℓ ^ 5 = ℓ ^ 2 * ℓ ^ 3 := by ring
      have hk : 8 * ℓ ^ 3 ≤ 8 * κ * ℓ ^ 5 := by
        rw [e5]
        have : 1 ≤ κ * ℓ ^ 2 := by nlinarith
        nlinarith [pow_pos hℓ0 3]
      nlinarith [pow_pos hℓ0 2, pow_pos hℓ0 3]
    calc (2 * (K : ℝ) + 1) ^ (2 * t) * (CM * Real.exp (-(c₀ * ℓ ^ 5)))
        ≤ Real.exp (2 * ℓ ^ 2 * (Real.log 3 + κ * ℓ ^ 3)) * (CM * Real.exp (-(c₀ * ℓ ^ 5))) := by
          gcongr
      _ = CM * Real.exp (2 * ℓ ^ 2 * (Real.log 3 + κ * ℓ ^ 3) + -(c₀ * ℓ ^ 5)) := by
          rw [← hexpm]; ring
      _ ≤ CM * Real.exp (-(κ / 16 * ℓ ^ 3)) := by gcongr

end GelfondSarnak.LocalLaws
