import GelfondSarnak.LocalLaws.FibBridge
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Exact Fibonacci geometry: words, arcs and the chain

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-cells`:
* `fibCellsWords_holds : FibCellsWords` (Zeckendorf words, via Mathlib's `Nat.zeckendorf` and the
  uniqueness of the Ostrowski expansion at `α = 1/φ`);
* `fibCellsArcs_holds : FibCellsArcs` (partition, refinement, integer reading, right continuity,
  circle expansion `x ≡ -∑ ψ^i δ_i(x)`);
* `fibCellsChain_holds : FibCellsChain` (cllt:fibonacci-chain).
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ### Words -/

lemma fib_zeck_le_top {y i : ℕ} (hi : i ∈ Nat.zeckendorf y) : i ≤ fibTop y := by
  unfold fibTop
  cases hl : Nat.zeckendorf y with
  | nil => rw [hl] at hi; simp at hi
  | cons a l =>
    simp only [List.headD_cons]
    rw [hl] at hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact le_rfl
    · have h := fib_zeck_pairwise y
      rw [hl, List.cons_append, List.pairwise_cons] at h
      have := h.1 i (List.mem_append_left _ hi); omega

lemma fib_top_mem {y : ℕ} (hy : 0 < y) : fibTop y ∈ Nat.zeckendorf y := by
  unfold fibTop; rw [Nat.zeckendorf_of_pos hy]; simp

lemma fib_lt_fib_iff {y h : ℕ} (hh : 1 ≤ h) : y < Nat.fib h ↔ ∀ i, h ≤ i → fibDigit i y = 0 := by
  constructor
  · intro hy i hi
    rw [fibDigit_eq_zero]; intro hm
    have h1 := fib_zeck_le hm
    have h2 := Nat.fib_mono hi
    omega
  · intro hd
    have hlt : ∀ i ∈ Nat.zeckendorf y, i < h := fun i hi => by
      by_contra hc; have := hd i (by omega); rw [fibDigit_eq_zero] at this; exact this hi
    have := (Nat.isZeckendorfRep_zeckendorf y).sum_fib_lt (n := h) (by
      intro a ha
      cases hl : Nat.zeckendorf y with
      | nil => rw [hl] at ha; simp at ha; omega
      | cons b l =>
        rw [hl] at ha hlt; simp at ha; subst ha; exact hlt _ (by simp))
    rwa [Nat.sum_zeckendorf_fib] at this

lemma fib_word_sum {w : ℕ → ℕ} {a h : ℕ} (hw : FibLegalOn w a h) :
    ∑ j ∈ range h, w (j + 1) * Nat.fib (j + 1) = fibWordVal w a h := by
  unfold fibWordVal
  have h1 := Finset.sum_range_succ' (fun i => w i * Nat.fib i) h
  simp only [Nat.fib_zero, mul_zero, add_zero] at h1
  rw [← h1]
  symm
  apply Finset.sum_subset
  · intro i hi; simp only [mem_Ico] at hi; simp only [mem_range]; omega
  · intro i hi hni
    simp only [mem_Ico, not_and_or, not_le, not_lt] at hni
    rw [hw.2.2 i (by omega), zero_mul]

/-- The digits of the value of a legal word are the word. -/
lemma fib_word_digits {w : ℕ → ℕ} {a h : ℕ} (hw : FibLegalOn w a h) (ha : 2 ≤ a) (i : ℕ) :
    fibDigit i (fibWordVal w a h) = w i := by
  have hadm : COst.Admissible fibOneA (fun j => w (j + 1)) := by
    refine ⟨?_, fun j hj => ⟨hw.1 _, fun h1 => ?_⟩⟩
    · simp only [fibOneA]; rw [hw.2.2 1 (Or.inl (by omega))]; norm_num
    · have := hw.2.1 j; have := hw.1 j
      show w (j - 1 + 1) = 0
      rw [show j - 1 + 1 = j by omega]; simp only [fibOneA] at h1; omega
  have hs : COst.SupportedBelow (fun j => w (j + 1)) h := fun j hj => hw.2.2 _ (Or.inr (by omega))
  have hu := COst.cost_digit_unique fibOneA_bounded hadm hs
  rw [fib_value, fib_word_sum hw] at hu
  rcases i with _ | j
  · rw [fibDigit_small (by norm_num), hw.2.2 0 (Or.inl (by omega))]
  · have := congrFun hu j; rwa [fib_digit] at this

lemma fibWordOf_legal (h y : ℕ) : FibLegalOn (fibWordOf 2 h y) 2 h := by
  refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · unfold fibWordOf; split_ifs
    · exact fibDigit_le_one _ _
    · omega
  · unfold fibWordOf
    by_cases h1 : 2 ≤ i ∧ i < h <;> by_cases h2 : 2 ≤ i + 1 ∧ i + 1 < h <;>
      simp only [h1, h2, ↓reduceIte] <;> simp [fibDigit_not_adj i y]
  · unfold fibWordOf; simp only [show ¬ (2 ≤ i ∧ i < h) by omega, ↓reduceIte]

/-- Paper: cllt:fibonacci-cells, words. -/
theorem fibCellsWords_holds : FibCellsWords := by
  refine ⟨fun y i => ⟨fibDigit_le_one i y, fibDigit_not_adj i y⟩,
    fun y => ⟨fibDigit_small (by norm_num), fibDigit_small (by norm_num)⟩, fun y => ?_,
    fun y hy => ⟨?_, fun i hi => ?_⟩, fun y h hh => fib_lt_fib_iff hh, fun h hh => ⟨?_, ?_⟩⟩
  · exact (fib_sum_digits (fun i hi => Nat.lt_succ_of_le (fib_zeck_le_top hi))).symm
  · exact fibDigit_eq_one.2 (fib_top_mem hy)
  · rw [fibDigit_eq_zero]; intro hm; have := fib_zeck_le_top hm; omega
  · refine ⟨fun w hw => ?_, fun w hw w' hw' hww => ?_, fun y hy => ?_⟩
    · show fibWordVal w 2 h < Nat.fib h
      rw [fib_lt_fib_iff (by omega)]
      intro i hi; rw [fib_word_digits hw le_rfl]; exact hw.2.2 i (Or.inr hi)
    · funext i
      rw [← fib_word_digits hw le_rfl i, ← fib_word_digits hw' le_rfl i]
      exact congrArg _ hww
    · refine ⟨fibWordOf 2 h y, fibWordOf_legal h y, ?_⟩
      have hy' := (fib_lt_fib_iff (by omega)).1 hy
      show fibWordVal (fibWordOf 2 h y) 2 h = y
      unfold fibWordVal
      have e : ∑ i ∈ Ico 2 h, fibWordOf 2 h y i * Nat.fib i =
          ∑ i ∈ range h, fibDigit i y * Nat.fib i := by
        apply Finset.sum_subset_zero_on_sdiff
        · intro i hi; simp only [mem_Ico] at hi; simp only [mem_range]; omega
        · intro i hi; simp only [mem_sdiff, mem_range, mem_Ico] at hi
          rw [fibDigit_small (by omega), zero_mul]
        · intro i hi; simp only [mem_Ico] at hi; unfold fibWordOf; simp only [hi, and_self, ↓reduceIte]
      rw [e]
      exact fib_sum_digits (fun i hi => by
        by_contra hc; have := hy' i (by omega); rw [fibDigit_eq_zero] at this; exact this hi)
  · intro w hw i; exact fib_word_digits hw le_rfl i


/-! ### Arcs -/

lemma fibInArc_add_int (h u : ℕ) (x : ℝ) (m : ℤ) : FibInArc h u (x + m) ↔ FibInArc h u x := by
  unfold FibInArc
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n - m, by convert hn using 1; push_cast; ring⟩
  · rintro ⟨n, hn⟩; exact ⟨n + m, by convert hn using 1; push_cast; ring⟩

lemma fibLow_lt (h v : ℕ) (hh : 1 ≤ h) : fibLow h v < Nat.fib h := by
  rw [← fib_prefixVal, ← fib_q_pred h hh]; exact COst.cost_prefixVal_lt fibOneA_bounded _ _

lemma fibDigit_fibLow (h v i : ℕ) : fibDigit i (fibLow h v) = if i < h then fibDigit i v else 0 := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [fibLow, fibDigit, Nat.zeckendorf_zero]
  rcases i with _ | j
  · simp [fibDigit_small]
  · have := COst.cost_digit_prefixVal fibOneA_bounded (h - 1) v j
    rw [fib_prefixVal, fib_digit, fib_digit] at this
    rw [this]
    by_cases hj : j < h - 1
    · simp only [hj, show j + 1 < h by omega, ↓reduceIte]
    · simp only [hj, show ¬ (j + 1 < h) by omega, ↓reduceIte]

lemma fibCircDigit_eq_word {i h : ℕ} (hi : i < h) (hh : 2 ≤ h) (x : ℝ) :
    fibCircDigit i x = fibDigit i (fibCircWord h x) := by
  rcases i with _ | j
  · simp [fibCircDigit, fibDigit_small]
  · rw [← fib_circDigit, COst.cost_circDigit_eq fibOneA_bounded (N := h - 1) (by omega),
      fib_cellIndex h hh, fib_digit]

lemma fibCircDigit_zero (x : ℝ) : fibCircDigit 0 x = 0 := fibDigit_small (by norm_num)

lemma fibCircDigit_one (x : ℝ) : fibCircDigit 1 x = 0 := fibDigit_small (by norm_num)

lemma fibCircDigit_le_one (i : ℕ) (x : ℝ) : fibCircDigit i x ≤ 1 := fibDigit_le_one _ _

lemma fibInArc_phi (v h : ℕ) (hh : 2 ≤ h) : FibInArc h (fibLow h v) (φ * v) := by
  have := COst.cost_reads fibOneA_bounded v (h - 1)
  rw [fib_prefixVal, fib_alpha, fib_inCell_iff h _ _ hh] at this
  have e : φ * (v : ℝ) = φ⁻¹ * v + ((v : ℤ) : ℝ) := by
    have h1 := Real.inv_goldenRatio; have h2 := Real.one_sub_goldenConj
    push_cast; rw [h1]; linarith [show φ * (v : ℝ) = (-ψ) * v + v by rw [← h2]; ring]
  rw [e, fibInArc_add_int]; exact this

lemma fibCircDigit_phi (i v : ℕ) : fibCircDigit i (φ * v) = fibDigit i v := by
  rcases i with _ | j
  · simp [fibCircDigit, fibDigit_small]
  · unfold fibCircDigit
    rw [fibCircWord_eq (by omega) (fibLow_lt _ _ (by omega)) (fibInArc_phi v (j + 1 + 1) (by omega)),
      fibDigit_fibLow]
    simp only [show j + 1 < j + 1 + 1 by omega, ↓reduceIte]

lemma fibCircWord_small (h : ℕ) (hh : h < 2) (x : ℝ) : fibCircWord h x = 0 := by
  classical
  unfold fibCircWord
  split_ifs with hx
  · have := (Nat.find_spec hx).1
    interval_cases h <;> simp_all
  · rfl

lemma fibCircWord_right_cont (h : ℕ) (x : ℝ) :
    ∃ ε > 0, ∀ y, x ≤ y → y < x + ε → fibCircWord h y = fibCircWord h x := by
  by_cases hh : 2 ≤ h
  · obtain ⟨hu, n, hn1, hn2⟩ := fibCircWord_spec h hh x
    refine ⟨fibArcRight h (fibDigit (h - 1) (fibCircWord h x)) -
      (x - fibCircWord h x * φ - n), by linarith, fun y hy1 hy2 => ?_⟩
    exact fibCircWord_eq hh hu ⟨n, by linarith, by linarith⟩
  · exact ⟨1, one_pos, fun y _ _ => by rw [fibCircWord_small h (by omega), fibCircWord_small h (by omega)]⟩


/-! ### Elementary bounds on `φ` -/

lemma fib_phi_ge : (3 / 2 : ℝ) ≤ φ := by
  have : (2 : ℝ) ≤ √5 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  unfold Real.goldenRatio; linarith

lemma fib_r_pos : (0 : ℝ) < φ⁻¹ := inv_pos.2 Real.goldenRatio_pos

lemma fib_r_le : φ⁻¹ ≤ (2 / 3 : ℝ) := by
  rw [inv_le_comm₀ Real.goldenRatio_pos (by norm_num)]; linarith [fib_phi_ge]

lemma fib_r_lt_one : φ⁻¹ < (1 : ℝ) := by linarith [fib_r_le]

lemma fib_abs_psi : |ψ| = φ⁻¹ := by
  rw [Real.inv_goldenRatio, abs_of_neg Real.goldenConj_neg]

lemma fib_zpow_one_sub (h : ℕ) (hh : 1 ≤ h) : φ ^ (1 - (h : ℤ)) = φ⁻¹ ^ (h - 1) := by
  rw [show (1 : ℤ) - h = -((h - 1 : ℕ) : ℤ) by push_cast [hh]; ring, zpow_neg, zpow_natCast, inv_pow]

lemma fib_zpow_le {m n : ℤ} (hmn : m ≤ n) : φ ^ m ≤ φ ^ n :=
  zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le hmn

lemma fibArc_abs_le (h c : ℕ) {s : ℝ} (hs : s ∈ fibArc h c) : |s| ≤ φ ^ (1 - (h : ℤ)) := by
  obtain ⟨h1, h2⟩ := hs
  have a1 : φ ^ (-(h : ℤ)) ≤ φ ^ (1 - (h : ℤ)) := fib_zpow_le (by omega)
  have a2 : φ ^ (-1 - (h : ℤ)) ≤ φ ^ (1 - (h : ℤ)) := fib_zpow_le (by omega)
  have p1 : 0 < φ ^ (-(h : ℤ)) := zpow_pos Real.goldenRatio_pos _
  have p2 : 0 < φ ^ (-1 - (h : ℤ)) := zpow_pos Real.goldenRatio_pos _
  unfold fibArcLeft at h1; unfold fibArcRight at h2
  rw [abs_le]
  split_ifs at h1 h2 <;> constructor <;> linarith

/-- The finite tails of a digit series. -/
lemma fib_digit_tail (d : ℕ → ℕ) (hd : ∀ i, d i ≤ 1) (h h' : ℕ) :
    |∑ i ∈ Ico h h', -(ψ ^ i * (d i : ℝ))| ≤ 3 * φ⁻¹ ^ h := by
  calc |∑ i ∈ Ico h h', -(ψ ^ i * (d i : ℝ))| ≤ ∑ i ∈ Ico h h', |-(ψ ^ i * (d i : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Ico h h', φ⁻¹ ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_neg, abs_mul, abs_pow, fib_abs_psi]
        have : |(d i : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hd i
        have := pow_nonneg fib_r_pos.le i
        nlinarith
    _ ≤ φ⁻¹ ^ h / (1 - φ⁻¹) := geom_sum_Ico_le_of_lt_one fib_r_pos.le fib_r_lt_one
    _ ≤ 3 * φ⁻¹ ^ h := by
        rw [div_le_iff₀ (by linarith [fib_r_lt_one])]
        have := pow_nonneg fib_r_pos.le h
        nlinarith [fib_r_le]

/-- `u φ ≡ -∑_{i<h} ψ^i δ_i(u)` modulo `1`, for `u < F_h`. -/
lemma fib_mul_phi (u h : ℕ) (hu : u < Nat.fib h) (hh : 1 ≤ h) :
    ∃ K : ℕ, (u : ℝ) * φ = K + ∑ i ∈ range h, -(ψ ^ i * (fibDigit i u : ℝ)) := by
  have hdig := (fib_lt_fib_iff hh).1 hu
  have hsum := fib_sum_digits (y := u) (N := h) (fun i hi => by
    by_contra hc; have := hdig i (by omega); rw [fibDigit_eq_zero] at this; exact this hi)
  refine ⟨∑ i ∈ range h, fibDigit i u * Nat.fib (i + 1), ?_⟩
  have e : (u : ℝ) = ∑ i ∈ range h, (fibDigit i u : ℝ) * Nat.fib i := by exact_mod_cast hsum.symm
  rw [e, Finset.sum_mul]; push_cast; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Real.fib_succ_sub_goldenRatio_mul_fib i
  linear_combination (-(fibDigit i u : ℝ)) * this

lemma fib_expansion_level (x : ℝ) (h : ℕ) (hh : 2 ≤ h) :
    ∃ m : ℤ, |x - m - ∑ i ∈ range h, -(ψ ^ i * (fibCircDigit i x : ℝ))| ≤ φ⁻¹ ^ (h - 1) := by
  obtain ⟨hu, n, hn⟩ := fibCircWord_spec h hh x
  obtain ⟨K, hK⟩ := fib_mul_phi _ h hu (by omega)
  have hb := fibArc_abs_le h _ hn
  rw [fib_zpow_one_sub h (by omega)] at hb
  refine ⟨n + K, ?_⟩
  have e : ∑ i ∈ range h, -(ψ ^ i * (fibCircDigit i x : ℝ)) =
      ∑ i ∈ range h, -(ψ ^ i * (fibDigit i (fibCircWord h x) : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by rw [fibCircDigit_eq_word (mem_range.1 hi) hh]
  rw [e]
  convert hb using 2
  push_cast; linarith

/-- Paper: cllt:fibonacci-cells, `x ≡ -∑_{i ≥ 2} ψ^i δ_i(x) (mod 1)` on the whole circle. -/
theorem fib_circle_expansion (x : ℝ) :
    ∃ n : ℤ, HasSum (fun i : ℕ => -(ψ ^ i * (fibCircDigit i x : ℝ))) (x - n) := by
  set f : ℕ → ℝ := fun i => -(ψ ^ i * (fibCircDigit i x : ℝ)) with hf
  set S : ℕ → ℝ := fun h => ∑ i ∈ range h, f i with hS
  have hr0 := fib_r_pos; have hr1 := fib_r_lt_one
  choose! m hm using fib_expansion_level x
  have htail : ∀ h h', h ≤ h' → |S h' - S h| ≤ 3 * φ⁻¹ ^ h := fun h h' hhh => by
    simp only [hS]; rw [← Finset.sum_range_add_sum_Ico _ hhh, add_sub_cancel_left]
    exact fib_digit_tail _ (fun i => fibCircDigit_le_one i x) h h'
  have hlim : Filter.Tendsto (fun h : ℕ => φ⁻¹ ^ h) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  obtain ⟨h₀, hh₀⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num))).exists_forall_of_atTop
  set H := h₀ + 2
  have hH : φ⁻¹ ^ (H - 1) < 1 / 20 := hh₀ _ (by omega)
  have hstab : ∀ h, H ≤ h → m h = m H := by
    intro h hh
    have a1 := hm h (by omega)
    have a2 := hm H (by omega)
    have a3 := htail H h hh
    have a4 : φ⁻¹ ^ (h - 1) ≤ φ⁻¹ ^ (H - 1) := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have a5 : φ⁻¹ ^ H ≤ φ⁻¹ ^ (H - 1) := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have hlt : |((m h - m H : ℤ) : ℝ)| < 1 := by
      change |x - m h - S h| ≤ _ at a1
      change |x - m H - S H| ≤ _ at a2
      have b1 := abs_le.1 a1; have b2 := abs_le.1 a2; have b3 := abs_le.1 a3
      push_cast
      rw [abs_lt]; constructor <;> linarith
    have : |m h - m H| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at this; omega
  refine ⟨m H, (hasSum_iff_tendsto_nat_of_summable_norm ?_).2 ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
      (summable_geometric_of_lt_one hr0.le hr1)
    simp only [hf, Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, fib_abs_psi]
    have : |(fibCircDigit i x : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast fibCircDigit_le_one i x
    have := pow_nonneg hr0.le i
    nlinarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε * φ⁻¹ by positivity))).exists_forall_of_atTop
    refine ⟨N + H + 1, fun h hh => ?_⟩
    have a1 := hm h (by omega)
    rw [hstab h (by omega)] at a1
    have a2 : φ⁻¹ ^ (h - 1) < ε * φ⁻¹ / φ⁻¹ := by
      rw [lt_div_iff₀ hr0, ← pow_succ, show h - 1 + 1 = h by omega]; exact hN h (by omega)
    rw [mul_div_cancel_right₀ _ hr0.ne'] at a2
    rw [Real.dist_eq, abs_sub_comm]
    calc |x - ↑(m H) - S h| ≤ φ⁻¹ ^ (h - 1) := a1
      _ < ε := a2


/-- Paper: cllt:fibonacci-cells, arcs (cllt:fibonacci-arcs). -/
theorem fibCellsArcs_holds : FibCellsArcs := by
  refine ⟨fun h hh x => fib_arc_partition h hh x, ?_, fun v h hh => fibInArc_phi v h hh,
    fun i v => fibCircDigit_phi i v, fibCircWord_right_cont, fib_circle_expansion⟩
  intro h hh u hu x hx
  have hu' : u < COst.q fibOneA (h - 1 + 1) := by rw [show h - 1 + 1 = h by omega, fib_q]; exact hu
  have hx' : COst.inCell fibOneA (h - 1 + 1) u x := by
    rw [show h - 1 + 1 = h + 1 - 1 by omega, fib_inCell_iff (h + 1) u x (by omega)]; exact hx
  have := COst.cost_refine fibOneA_bounded hu' hx'
  rwa [fib_prefixVal, fib_inCell_iff h _ x hh] at this

/-! ### The chain -/

lemma fib_r_sq : φ⁻¹ + φ⁻¹ ^ 2 = (1 : ℝ) := by
  have h0 := Real.goldenRatio_ne_zero
  calc φ⁻¹ + φ⁻¹ ^ 2 = φ⁻¹ ^ 2 * (φ + 1) := by field_simp
    _ = φ⁻¹ ^ 2 * φ ^ 2 := by rw [Real.goldenRatio_sq]
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]

lemma fib_chain_prod_aux (r : ℝ) (hr : r + r ^ 2 = 1) (d : ℕ → ℕ) (hd : ∀ i, d i ≤ 1)
    (hadj : ∀ i, ¬ (d i = 1 ∧ d (i + 1) = 1)) (h1 : d 1 = 0) : ∀ k : ℕ,
    ∏ i ∈ Ico 2 (k + 2), (if d (i - 1) = 0 then (if d i = 0 then r else r ^ 2)
        else (if d i = 0 then 1 else 0)) =
      r ^ (k + 1) + (1 - (d (k + 1) : ℝ)) * r ^ (k + 2)
  | 0 => by
    simp only [zero_add, Finset.Ico_self, Finset.prod_empty, h1, Nat.cast_zero, sub_zero, one_mul,
      pow_one]
    linarith
  | k + 1 => by
    rw [Finset.prod_Ico_succ_top (by omega), fib_chain_prod_aux r hr d hd hadj h1 k,
      show k + 2 - 1 = k + 1 by omega, show k + 1 + 2 = k + 3 by omega,
      show k + 1 + 1 = k + 2 by omega]
    have ha := hd (k + 1); have hb := hd (k + 2); have hab := hadj (k + 1)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with ha | ha <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with hb | hb
    · simp only [ha, hb, ↓reduceIte, Nat.cast_zero, sub_zero, one_mul]; ring
    · simp only [ha, hb, ↓reduceIte, one_ne_zero, Nat.cast_zero, Nat.cast_one, sub_zero,
        sub_self, one_mul, zero_mul, add_zero]
      linear_combination r ^ (k + 2) * hr
    · simp only [ha, hb, ↓reduceIte, one_ne_zero, Nat.cast_zero, Nat.cast_one, sub_zero,
        sub_self, one_mul, zero_mul, add_zero, mul_one]
      linear_combination (-r ^ (k + 1)) * hr
    · exact absurd ⟨ha, hb⟩ hab

lemma fib_chain_prod (d : ℕ → ℕ) (hd : ∀ i, d i ≤ 1) (hadj : ∀ i, ¬ (d i = 1 ∧ d (i + 1) = 1))
    (h1 : d 1 = 0) (k : ℕ) :
    ∏ i ∈ Ico 2 (k + 2), fibTrans (d (i - 1)) (d i) =
      φ⁻¹ ^ (k + 1) + (1 - (d (k + 1) : ℝ)) * φ⁻¹ ^ (k + 2) :=
  fib_chain_prod_aux φ⁻¹ fib_r_sq d hd hadj h1 k

/-- Paper: cllt:fibonacci-chain. -/
theorem fibCellsChain_holds : FibCellsChain := by
  intro h hh u hu
  have hu' : u < COst.q fibOneA (h - 1) := by rw [fib_q_pred h (by omega)]; exact hu
  have hev : {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ i, 2 ≤ i → i < h → fibCircDigit i x = fibDigit i u} = COst.wordEvent fibOneA (h - 1) u := by
    ext x
    simp only [COst.wordEvent, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun H j hj => ?_, fun H i hi1 hi2 => ?_⟩
    · rw [fib_circDigit, fib_digit]
      rcases j with _ | j
      · rw [fibCircDigit_one, fibDigit_small (by norm_num)]
      · exact H _ (by omega) (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := H j (by omega); rwa [fib_circDigit, fib_digit] at this
  rw [hev, COst.cost_wordEvent_volume fibOneA_bounded hu']
  congr 1
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
  rw [fib_chain_prod (fun i => fibDigit i u) (fun i => fibDigit_le_one i u)
    (fun i => fibDigit_not_adj i u) (fibDigit_small (by norm_num)) k]
  unfold COst.Jlen
  rw [fib_cflag (k + 2) u hh, fib_tPrev, fib_t, show k + 2 - 1 = k + 1 by omega]
  have e1 : φ ^ (-((k + 1 : ℕ) : ℤ)) = φ⁻¹ ^ (k + 1) := by rw [zpow_neg, zpow_natCast, inv_pow]
  have e2 : φ ^ (-((k + 1 : ℕ) : ℤ) - 1) = φ⁻¹ ^ (k + 2) := by
    rw [show -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_pow]
  rw [e1, e2]

end GelfondSarnak.LocalLaws
