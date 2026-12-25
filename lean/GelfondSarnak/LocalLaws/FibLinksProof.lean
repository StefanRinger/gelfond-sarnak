import GelfondSarnak.LocalLaws.FibCellsA
import GelfondSarnak.LocalLaws.FibLinks

/-!
# Fibonacci geometry: proof of the link to the mixed laws

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-cells`, chain law
(cllt:fibonacci-chain): `fibMixedLink_holds : FibMixedLinkStatement`. The circle digits are
measurable, the Haar law of the digits at the indices `1, …, H + 1` is `goldenWordProb H`
(from `fibCellsChain_holds`), and integrals of functions of these digits are the corresponding
finite sums.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ### Measurability of the circle digits -/

lemma fibInArc_measurableSet (h u : ℕ) : MeasurableSet {x : ℝ | FibInArc h u x} := by
  have : {x : ℝ | FibInArc h u x} =
      ⋃ n : ℤ, (fun x : ℝ => x - u * φ - n) ⁻¹' fibArc h (fibDigit (h - 1) u) := by
    ext x; simp [FibInArc]
  rw [this]
  exact MeasurableSet.iUnion fun n =>
    (measurable_id.sub_const _ |>.sub_const _) measurableSet_Ico

lemma fibCircWord_measurable (h : ℕ) : Measurable (fibCircWord h) := by
  by_cases hh : 2 ≤ h
  · refine measurable_to_countable' fun u => ?_
    by_cases hu : u < Nat.fib h
    · have : fibCircWord h ⁻¹' {u} = {x : ℝ | FibInArc h u x} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro rfl; exact (fibCircWord_spec h hh x).2
        · intro hx; exact fibCircWord_eq hh hu hx
      rw [this]; exact fibInArc_measurableSet h u
    · have : fibCircWord h ⁻¹' {u} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hx; have := (fibCircWord_spec h hh x).1; omega
      rw [this]; exact MeasurableSet.empty
  · have : fibCircWord h = fun _ => 0 := funext fun x => fibCircWord_small h (by omega) x
    rw [this]; exact measurable_const

lemma fibCircDigit_measurable (i : ℕ) : Measurable (fibCircDigit i) :=
  (measurable_from_top (f := fun u : ℕ => fibDigit i u)).comp (fibCircWord_measurable (i + 1))

lemma fibCircDigit_event_measurable (i c : ℕ) : MeasurableSet {x : ℝ | fibCircDigit i x = c} :=
  fibCircDigit_measurable i (measurableSet_singleton c)


/-! ### The golden chain -/

lemma fib_goldenTrans (a b : Bool) : goldenTrans a b = fibTrans (fibBit a) (fibBit b) := by
  have e : mixedPhi = φ := rfl
  cases a <;> cases b <;>
    simp only [goldenTrans, fibTrans, fibBit, Bool.false_eq_true, ↓reduceIte, one_ne_zero, e,
      inv_pow]

lemma fib_gwd_le {H : ℕ} (w : Fin (H + 1) → Bool) (i : ℕ) : goldenWordDigit w i ≤ 1 := by
  unfold goldenWordDigit; split_ifs <;> omega

lemma fib_gwd_succ {H : ℕ} (w : Fin (H + 1) → Bool) (k : ℕ) (hk : k < H + 1) :
    goldenWordDigit w (k + 1) = fibBit (w ⟨k, hk⟩) := by
  unfold goldenWordDigit fibBit
  have hc : 1 ≤ k + 1 ∧ k + 1 ≤ H + 1 := ⟨by omega, by omega⟩
  simp [hc]

lemma fib_gwd_out {H : ℕ} (w : Fin (H + 1) → Bool) (i : ℕ) (hi : i = 0 ∨ H + 2 ≤ i) :
    goldenWordDigit w i = 0 := by
  unfold goldenWordDigit
  have hc : ¬ (1 ≤ i ∧ i ≤ H + 1) := by omega
  simp [hc]

lemma fib_gwd_bit {H : ℕ} (w : Fin (H + 1) → Bool) (k : Fin (H + 1)) :
    w k = true ↔ goldenWordDigit w (k + 1) = 1 := by
  rw [fib_gwd_succ w k k.2]; unfold fibBit; cases w k <;> simp

lemma fib_gwd_adj {H : ℕ} (w : Fin (H + 1) → Bool) {i : ℕ}
    (hi : goldenWordDigit w i = 1 ∧ goldenWordDigit w (i + 1) = 1) : 1 ≤ i ∧ i + 1 ≤ H + 1 := by
  by_contra hc
  rcases (show i = 0 ∨ H + 1 ≤ i by omega) with h0 | h0
  · rw [h0, fib_gwd_out w 0 (Or.inl rfl)] at hi; exact absurd hi.1 (by norm_num)
  · rw [fib_gwd_out w (i + 1) (Or.inr (by omega))] at hi; exact absurd hi.2 (by norm_num)

lemma fib_golden_prod {H : ℕ} (w : Fin (H + 1) → Bool) :
    ∏ k : Fin H, goldenTrans (w k.castSucc) (w k.succ) =
      ∏ i ∈ Ico 2 (H + 2), fibTrans (goldenWordDigit w (i - 1)) (goldenWordDigit w i) := by
  rw [Finset.prod_Ico_eq_prod_range, show H + 2 - 2 = H by omega,
    ← Fin.prod_univ_eq_prod_range
      (fun k => fibTrans (goldenWordDigit w (2 + k - 1)) (goldenWordDigit w (2 + k))) H]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show 2 + (k : ℕ) - 1 = k + 1 by omega, show 2 + (k : ℕ) = k + 1 + 1 by omega,
    fib_goldenTrans, fib_gwd_succ w k (by omega), fib_gwd_succ w (k + 1) (by omega)]
  rfl

lemma fibCircDigit_not_adj (i : ℕ) (x : ℝ) :
    ¬ (fibCircDigit i x = 1 ∧ fibCircDigit (i + 1) x = 1) := by
  rw [fibCircDigit_eq_word (h := i + 2) (by omega) (by omega),
    fibCircDigit_eq_word (h := i + 2) (by omega) (by omega)]
  exact fibDigit_not_adj _ _

lemma fib_golden_event (H : ℕ) (w : Fin (H + 1) → Bool) :
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ i, 1 ≤ i → i ≤ H + 1 → fibCircDigit i x = goldenWordDigit w i} =
      ENNReal.ofReal (goldenWordProb H w) := by
  by_cases hleg : goldenWordDigit w 1 = 0 ∧
      ∀ i, ¬ (goldenWordDigit w i = 1 ∧ goldenWordDigit w (i + 1) = 1)
  · obtain ⟨hd1, hadj⟩ := hleg
    have hlegal : FibLegalOn (goldenWordDigit w) 2 (H + 2) := by
      refine ⟨fib_gwd_le w, hadj, fun i hi => ?_⟩
      rcases hi with hi | hi
      · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact fib_gwd_out w 0 (Or.inl rfl)
        · exact hd1
      · exact fib_gwd_out w i (Or.inr hi)
    have hdig := fib_word_digits hlegal le_rfl
    have hu : fibWordVal (goldenWordDigit w) 2 (H + 2) < Nat.fib (H + 2) := by
      rw [fib_lt_fib_iff (by omega)]; intro i hi; rw [hdig]; exact hlegal.2.2 i (Or.inr hi)
    have hset : {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ i, 1 ≤ i → i ≤ H + 1 → fibCircDigit i x = goldenWordDigit w i} =
        {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i, 2 ≤ i → i < H + 2 →
          fibCircDigit i x = fibDigit i (fibWordVal (goldenWordDigit w) 2 (H + 2))} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun _ => ⟨fun h i hi1 hi2 => ?_, fun h i hi1 hi2 => ?_⟩
      · rw [hdig]; exact h i (by omega) (by omega)
      · rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | hi
        · rw [fibCircDigit_one, hd1]
        · rw [← hdig]; exact h i hi (by omega)
    rw [hset, fibCellsChain_holds (H + 2) (by omega) _ hu]
    congr 1
    have hw0 : w 0 = false := by
      have := (fib_gwd_bit w 0).not.2 (by simp only [Fin.val_zero, zero_add]; omega)
      simpa using this
    unfold goldenWordProb
    simp only [hw0, ↓reduceIte, one_mul]
    rw [fib_golden_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [hdig, hdig]
  · -- an illegal word: both sides vanish
    have hempty : {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ i, 1 ≤ i → i ≤ H + 1 → fibCircDigit i x = goldenWordDigit w i} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hx
      apply hleg
      refine ⟨?_, fun i hi => ?_⟩
      · rw [← hx 1 le_rfl (by omega), fibCircDigit_one]
      · have h1 := fib_gwd_adj w hi
        rw [← hx i h1.1 (by omega), ← hx (i + 1) (by omega) h1.2] at hi
        exact fibCircDigit_not_adj _ _ hi
    rw [hempty, measure_empty]
    symm
    rw [ENNReal.ofReal_eq_zero]
    unfold goldenWordProb
    rw [not_and_or] at hleg
    rcases hleg with hd1 | hleg
    · have h1 : goldenWordDigit w 1 = 1 := by have := fib_gwd_le w 1; omega
      have : w 0 = true := (fib_gwd_bit w 0).2 (by simpa using h1)
      simp [this]
    · push Not at hleg
      obtain ⟨i, hi1, hi2⟩ := hleg
      have h1 := fib_gwd_adj w ⟨hi1, hi2⟩
      have hz : ∏ k : Fin H, goldenTrans (w k.castSucc) (w k.succ) = 0 := by
        rw [fib_golden_prod]
        refine Finset.prod_eq_zero (i := i + 1) (by simp only [mem_Ico]; omega) ?_
        rw [show i + 1 - 1 = i by omega, hi1, hi2]; rfl
      rw [hz, mul_zero]


lemma fib_golden_nonneg (H : ℕ) (w : Fin (H + 1) → Bool) : 0 ≤ goldenWordProb H w := by
  unfold goldenWordProb
  refine mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg fun k _ => ?_)
  rw [fib_goldenTrans]
  have := fib_r_pos
  unfold fibTrans
  split_ifs <;> positivity

/-- The word of circle digits at the indices `1, …, H + 1`. -/
def fibWordAt (H : ℕ) (x : ℝ) : Fin (H + 1) → Bool := fun k => decide (fibCircDigit (k + 1) x = 1)

lemma fibWordAt_measurable (H : ℕ) : Measurable (fibWordAt H) :=
  Measurable.of_eval fun k =>
    (measurable_from_top (f := fun n : ℕ => decide (n = 1))).comp (fibCircDigit_measurable (k + 1))

lemma fib_gwd_wordAt (H : ℕ) (x : ℝ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ H + 1) :
    goldenWordDigit (fibWordAt H x) i = fibCircDigit i x := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [fib_gwd_succ _ k (by omega)]
  unfold fibBit fibWordAt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (fibCircDigit_le_one (k + 1) x) with h | h <;> simp [h]

lemma fib_wordAt_iff (H : ℕ) (x : ℝ) (w : Fin (H + 1) → Bool) :
    fibWordAt H x = w ↔ ∀ i, 1 ≤ i → i ≤ H + 1 → fibCircDigit i x = goldenWordDigit w i := by
  constructor
  · rintro rfl i h1 h2; rw [fib_gwd_wordAt H x i h1 h2]
  · intro h; funext k
    have := h (k + 1) (by omega) (by omega)
    rw [fib_gwd_succ w k k.2] at this
    simp only [Fin.eta] at this
    unfold fibWordAt; rw [this]; unfold fibBit; cases w k <;> simp

lemma fib_golden_integral (H : ℕ) (G : (ℕ → ℕ) → ℂ)
    (hG : ∀ δ δ' : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ H + 1 → δ i = δ' i) → G δ = G δ') :
    ∫ x in Set.Ico (0 : ℝ) 1, G (fun i => fibCircDigit i x) =
      ∑ w : Fin (H + 1) → Bool, (goldenWordProb H w : ℂ) * G (goldenWordDigit w) := by
  have hpt : ∀ x, G (fun i => fibCircDigit i x) = ∑ w : Fin (H + 1) → Bool,
      Set.indicator {x | fibWordAt H x = w} (fun _ => G (goldenWordDigit w)) x := by
    intro x
    rw [Finset.sum_eq_single (fibWordAt H x)]
    · rw [Set.indicator_of_mem (by simp)]
      exact hG _ _ fun i h1 h2 => (fib_gwd_wordAt H x i h1 h2).symm
    · intro w _ hw
      exact Set.indicator_of_notMem (by simpa [Set.mem_ofPred_eq, eq_comm] using hw) _
    · intro h; exact absurd (mem_univ _) h
  simp_rw [hpt]
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    have hm : MeasurableSet {x | fibWordAt H x = w} :=
      fibWordAt_measurable H (measurableSet_singleton w)
    rw [integral_indicator_const _ hm, measureReal_restrict_apply hm, measureReal_def]
    have hset : {x | fibWordAt H x = w} ∩ Set.Ico 0 1 = {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ i, 1 ≤ i → i ≤ H + 1 → fibCircDigit i x = goldenWordDigit w i} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, fib_wordAt_iff]; tauto
    rw [hset, fib_golden_event, ENNReal.toReal_ofReal (fib_golden_nonneg H w), Complex.real_smul]
  · intro w _
    exact (integrable_const _).indicator (fibWordAt_measurable H (measurableSet_singleton w))

/-- Paper: cllt:fibonacci-cells (cllt:fibonacci-chain), the link to the golden chain. -/
theorem fibMixedLink_holds : FibMixedLinkStatement :=
  ⟨rfl, fun _ _ => rfl, fib_goldenTrans, fib_golden_event, fib_golden_integral⟩

end GelfondSarnak.LocalLaws
