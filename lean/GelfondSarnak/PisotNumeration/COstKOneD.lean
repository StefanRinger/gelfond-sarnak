import GelfondSarnak.PisotNumeration.COstKCount

/-!
# Marked Ostrowski cube: forcing blocks under Haar measure

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-cube`: "By the Markov property each
center is good with probability at least `ρ` given the past, so
`E γ^{#good centers} ≤ (1 - (1-γ)ρ)^n`."

A block event fixes the circle digits on `[lo, hi)` to an admissible word starting with `0`.
Given the digits below `lo` it has conditional probability at least `q_lo / (4 q_hi)`.

* `costk_blk_lower`: the conditional lower bound on one cell;
* `costk_integral_cells`: `∫_{[0,1)} g = ∑_u ∫_{cell u} g`;
* `costk_cond_ge`: the conditional bound for functions of the digits below `lo`;
* `costk_oneD`: `∫_{[0,1)} γ^{#{k : block k forced}} ≤ (1 - (1-γ)ρ)^{#T}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

/-- The block event: the circle digits of `x` on `[lo, hi)` are those of the word `W`. -/
def costkBlk (a : ℕ → ℕ) (lo hi : ℕ) (W : ℕ → ℕ) (x : ℝ) : Prop :=
  ∀ j, lo ≤ j → j < hi → circDigit a j x = W j

/-- A block word: admissible, supported on `[lo, hi)`, starting with the digit `0`. -/
def CostkBlkWord (a : ℕ → ℕ) (lo hi : ℕ) (W : ℕ → ℕ) : Prop :=
  1 ≤ lo ∧ lo < hi ∧ Admissible a W ∧ (∀ j, j < lo ∨ hi ≤ j → W j = 0) ∧ W lo = 0

lemma costk_blk_measurable (hb : Bounded a A) (lo hi : ℕ) (W : ℕ → ℕ) :
    MeasurableSet {x | costkBlk a lo hi W x} := by
  have : {x | costkBlk a lo hi W x} =
      cellIndex a hi ⁻¹' {u | ∀ j, lo ≤ j → j < hi → digit a j u = W j} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, costkBlk]
    exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by
      rw [cost_circDigit_eq hb hj]
  rw [this]
  exact costk_cellIndex_measurable hb hi (Set.to_countable _).measurableSet

/-- Paper: c:ostrowski-cube. The conditional lower bound for a block event on one cell. -/
lemma costk_blk_lower (hb : Bounded a A) {lo hi : ℕ} {W : ℕ → ℕ} (hW : CostkBlkWord a lo hi W)
    {u : ℕ} (hu : u < q a lo) :
    ENNReal.ofReal (q a lo / (4 * q a hi)) * volume (wordEvent a lo u) ≤
      volume (wordEvent a lo u ∩ {x | costkBlk a lo hi W x}) := by
  obtain ⟨hlo, hlh, hadm, hsupp, hW0⟩ := hW
  set V := value a W hi
  have hdV : (fun j => digit a j V) = W :=
    cost_digit_unique hb hadm fun j hj => hsupp j (Or.inr hj)
  have hdV' : ∀ j, digit a j V = W j := fun j => congrFun hdV j
  have hV : V < q a hi := cost_value_lt hb hadm hi
  have hP : prefixVal a lo V = 0 := by
    unfold prefixVal value
    exact sum_eq_zero fun j hj => by simp only; rw [hdV', hsupp j (Or.inl (mem_range.mp hj)), zero_mul]
  have hR : lowerCount a lo V = q a lo := by
    unfold lowerCount
    rw [ite_eq_right]
    rw [hdV', hW0]; have := hb.pos (lo + 1) (by omega); omega
  obtain ⟨h1, h2⟩ := costk_fiber hb hlo hlh.le hV (L := u) (by rw [hR]; exact hu)
  rw [hP, Nat.sub_zero] at h1 h2
  have hsub : wordEvent a hi (V + u) ⊆ wordEvent a lo u ∩ {x | costkBlk a lo hi W x} := by
    intro x ⟨hx0, hx⟩
    refine ⟨⟨hx0, fun i hi' => ?_⟩, fun j hj1 hj2 => ?_⟩
    · rw [hx i (by omega), h2 i, ite_eq_left hi']
    · rw [hx j hj2, h2 j, ite_eq_right (by omega), hdV']
  refine le_trans ?_ (measure_mono hsub)
  refine le_trans ?_ (costk_vol_cell_ge hb h1)
  refine le_trans (mul_le_mul' le_rfl (costk_vol_cell_le hb hu)) ?_
  rw [← ENNReal.ofReal_mul (by have := cost_q_pos_real hb lo; positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have := cost_q_pos_real hb lo
  have := cost_q_pos_real hb hi
  field_simp
  ring

/-! ### Integrals over cells -/

lemma costk_Ico_eq_cells (hb : Bounded a A) (lo : ℕ) :
    Set.Ico (0 : ℝ) 1 = ⋃ u ∈ range (q a lo), wordEvent a lo u := by
  ext x
  simp only [Set.mem_iUnion, mem_range, exists_prop]
  constructor
  · intro hx
    obtain ⟨hu, _⟩ := cost_cellIndex_spec hb lo x
    exact ⟨_, hu, by rw [costk_wordEvent_eq_cell hb hu]; exact ⟨hx, rfl⟩⟩
  · rintro ⟨u, _, hx⟩; exact hx.1

lemma costk_integral_cells (hb : Bounded a A) (lo : ℕ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1)) :
    ∫ x in Set.Ico (0 : ℝ) 1, g x = ∑ u ∈ range (q a lo), ∫ x in wordEvent a lo u, g x := by
  rw [costk_Ico_eq_cells hb lo] at hg ⊢
  refine integral_biUnion_finset _ (fun u hu => cost_wordEvent_measurable hb (mem_range.mp hu))
    ?_ fun u hu => hg.mono_set (Set.subset_biUnion_of_mem (u := fun u => wordEvent a lo u) hu)
  intro u hu u' hu' hne
  exact cost_wordEvent_disjoint hb (mem_range.mp hu) (mem_range.mp hu') hne

lemma costk_integral_cell_ind (hb : Bounded a A) {lo u : ℕ} (hu : u < q a lo) (c : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) {g : ℝ → ℝ}
    (hg : ∀ x ∈ wordEvent a lo u, g x = c * S.indicator 1 x) :
    ∫ x in wordEvent a lo u, g x = c * (volume (wordEvent a lo u ∩ S)).toReal := by
  rw [setIntegral_congr_fun (cost_wordEvent_measurable hb hu) hg, integral_const_mul,
    integral_indicator_one hS, Measure.real, Measure.restrict_apply hS, Set.inter_comm]

lemma costk_integrableOn_cells (hb : Bounded a A) (lo : ℕ) {f : ℕ → ℝ}
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) {S : Set ℝ} (hS : MeasurableSet S) :
    IntegrableOn (fun x => f (cellIndex a lo x) * S.indicator 1 x) (Set.Ico (0 : ℝ) 1) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) ?_ ?_
  · exact ((measurable_from_top.comp (costk_cellIndex_measurable hb lo)).mul
      (measurable_const.indicator hS)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    have := hf (cellIndex a lo x)
    rw [Real.norm_eq_abs, abs_le]
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]; constructor <;> linarith
    · simp only [Set.indicator_of_notMem hx, mul_zero]; norm_num

lemma costk_integral_cellfun (hb : Bounded a A) (lo : ℕ) {f : ℕ → ℝ} {S : Set ℝ}
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (hS : MeasurableSet S) :
    ∫ x in Set.Ico (0 : ℝ) 1, f (cellIndex a lo x) * S.indicator 1 x =
      ∑ u ∈ range (q a lo), f u * (volume (wordEvent a lo u ∩ S)).toReal := by
  rw [costk_integral_cells hb lo (costk_integrableOn_cells hb lo hf hS)]
  refine sum_congr rfl fun u hu => costk_integral_cell_ind hb (mem_range.mp hu) _ hS ?_
  intro x hx
  rw [costk_wordEvent_eq_cell hb (mem_range.mp hu)] at hx
  rw [hx.2]

/-- Paper: c:ostrowski-cube. A block event has conditional probability at least
`q_lo / (4 q_hi)` given any function of the digits below `lo`. -/
theorem costk_cond_ge (hb : Bounded a A) {lo hi : ℕ} {W : ℕ → ℕ} (hW : CostkBlkWord a lo hi W)
    {f : ℕ → ℝ} (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    q a lo / (4 * q a hi) * ∫ x in Set.Ico (0 : ℝ) 1, f (cellIndex a lo x) ≤
      ∫ x in Set.Ico (0 : ℝ) 1, f (cellIndex a lo x) *
        {x | costkBlk a lo hi W x}.indicator 1 x := by
  have h1 : ∫ x in Set.Ico (0 : ℝ) 1, f (cellIndex a lo x) =
      ∫ x in Set.Ico (0 : ℝ) 1, f (cellIndex a lo x) * (Set.univ : Set ℝ).indicator 1 x := by
    congr 1; funext x; simp
  rw [h1, costk_integral_cellfun hb lo hf MeasurableSet.univ,
    costk_integral_cellfun hb lo hf (costk_blk_measurable hb lo hi W), mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [Set.inter_univ, ← mul_assoc, mul_comm _ (f u), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hf u).1
  have hρ : 0 ≤ (q a lo : ℝ) / (4 * q a hi) := by
    have := cost_q_pos_real hb hi; positivity
  have := costk_blk_lower hb hW (mem_range.mp hu)
  rw [← ENNReal.toReal_ofReal hρ, ← ENNReal.toReal_mul]
  have hfin : volume (wordEvent a lo u ∩ {x | costkBlk a lo hi W x}) ≠ ⊤ :=
    ((measure_mono fun x (hx : x ∈ wordEvent a lo u ∩ _) => hx.1.1).trans_lt
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
  exact ENNReal.toReal_mono hfin this

lemma costk_integrableOn_cellfun (hb : Bounded a A) (lo : ℕ) {f : ℕ → ℝ}
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    IntegrableOn (fun x => f (cellIndex a lo x)) (Set.Ico (0 : ℝ) 1) := by
  simpa using costk_integrableOn_cells hb lo hf MeasurableSet.univ

open Classical in
/-- Paper: c:ostrowski-cube. For separated block events with conditional probabilities at
least `ρ`, `∫_{[0,1)} γ^{#{k ∈ T : x ∈ F_k}} ≤ (1 - (1-γ)ρ)^{#T}`. -/
theorem costk_oneD (hb : Bounded a A) (lo hi : ℕ → ℕ) (W : ℕ → ℕ → ℕ) {ρ γ : ℝ}
    (hρ0 : 0 ≤ ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (T : Finset ℕ)
    (hT : ∀ k ∈ T, CostkBlkWord a (lo k) (hi k) (W k) ∧ ρ ≤ q a (lo k) / (4 * q a (hi k)))
    (hsep : ∀ k ∈ T, ∀ k' ∈ T, k < k' → hi k ≤ lo k') :
    ∫ x in Set.Ico (0 : ℝ) 1, γ ^ (T.filter fun k => costkBlk a (lo k) (hi k) (W k) x).card ≤
      (1 - (1 - γ) * ρ) ^ T.card := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert k T hlt ih =>
    have hkT : k ∉ T := fun h => lt_irrefl _ (hlt k h)
    have ih' := ih (fun k' h => hT k' (mem_insert_of_mem h))
      (fun k₁ h₁ k₂ h₂ => hsep k₁ (mem_insert_of_mem h₁) k₂ (mem_insert_of_mem h₂))
    obtain ⟨hWk, hρk⟩ := hT k (mem_insert_self k T)
    set f : ℕ → ℝ := fun u =>
      γ ^ (T.filter fun k' => ∀ j, lo k' ≤ j → j < hi k' → digit a j u = W k' j).card with hfdef
    have hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1 := fun u => ⟨pow_nonneg hγ0 _, pow_le_one₀ hγ0 hγ1⟩
    have hfx : ∀ x, γ ^ (T.filter fun k' => costkBlk a (lo k') (hi k') (W k') x).card =
        f (cellIndex a (lo k) x) := by
      intro x
      simp only [hfdef]
      congr 2
      refine filter_congr fun k' hk' => ?_
      have := hsep k' (mem_insert_of_mem hk') k (mem_insert_self k T) (hlt k' hk')
      exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by
        rw [cost_circDigit_eq hb (show j < lo k by omega)]
    set Fk := {x | costkBlk a (lo k) (hi k) (W k) x}
    have hsplit : ∀ x, γ ^ ((insert k T).filter fun k' =>
        costkBlk a (lo k') (hi k') (W k') x).card =
        f (cellIndex a (lo k) x) - (1 - γ) * (f (cellIndex a (lo k) x) * Fk.indicator 1 x) := by
      intro x
      rw [filter_insert]
      by_cases hx : costkBlk a (lo k) (hi k) (W k) x
      · rw [ite_eq_left hx, card_insert_of_notMem (fun h => hkT (mem_filter.mp h).1), pow_succ, hfx,
          Set.indicator_of_mem (show x ∈ Fk from hx)]
        simp only [Pi.one_apply]; ring
      · rw [ite_eq_right hx, hfx, Set.indicator_of_notMem (show x ∉ Fk from hx)]
        simp
    have hI1 := costk_integrableOn_cellfun hb (lo k) hf
    have hI2 := costk_integrableOn_cells hb (lo k) hf (costk_blk_measurable hb (lo k) (hi k) (W k))
    have hcond := costk_cond_ge hb hWk hf
    have hpos : 0 ≤ ∫ x in Set.Ico (0 : ℝ) 1, f (cellIndex a (lo k) x) :=
      setIntegral_nonneg measurableSet_Ico fun x _ => (hf _).1
    have hq := cost_q_mono hb hWk.2.1.le
    have hqlo := cost_q_pos_real hb (lo k)
    have hqhi := cost_q_pos_real hb (hi k)
    have hq' : (q a (lo k) : ℝ) ≤ q a (hi k) := by exact_mod_cast hq
    have hρ4 : ρ ≤ 1 / 4 := by
      refine hρk.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hc0 : 0 ≤ 1 - (1 - γ) * ρ := by nlinarith
    calc ∫ x in Set.Ico (0 : ℝ) 1, γ ^ ((insert k T).filter fun k' =>
          costkBlk a (lo k') (hi k') (W k') x).card
        = ∫ x in Set.Ico (0 : ℝ) 1, (f (cellIndex a (lo k) x) -
            (1 - γ) * (f (cellIndex a (lo k) x) * Fk.indicator 1 x)) := by
          congr 1; funext x; exact hsplit x
      _ = (∫ x in Set.Ico (0 : ℝ) 1, f (cellIndex a (lo k) x)) -
            (1 - γ) * ∫ x in Set.Ico (0 : ℝ) 1, f (cellIndex a (lo k) x) * Fk.indicator 1 x := by
          rw [integral_sub hI1 (hI2.const_mul _), integral_const_mul]
      _ ≤ (1 - (1 - γ) * ρ) * ∫ x in Set.Ico (0 : ℝ) 1, f (cellIndex a (lo k) x) := by
          have h1 : ρ * (∫ x in Set.Ico (0 : ℝ) 1, f (cellIndex a (lo k) x)) ≤
              ∫ x in Set.Ico (0 : ℝ) 1, f (cellIndex a (lo k) x) * Fk.indicator 1 x :=
            (mul_le_mul_of_nonneg_right hρk hpos).trans hcond
          have h2 : 0 ≤ 1 - γ := by linarith
          nlinarith
      _ ≤ (1 - (1 - γ) * ρ) * (1 - (1 - γ) * ρ) ^ T.card := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          have e : ∫ x in Set.Ico (0 : ℝ) 1, f (cellIndex a (lo k) x) =
              ∫ x in Set.Ico (0 : ℝ) 1, γ ^ (T.filter fun k' =>
                costkBlk a (lo k') (hi k') (W k') x).card := by
            congr 1; funext x; exact (hfx x).symm
          rw [e]; exact ih'
      _ = (1 - (1 - γ) * ρ) ^ (insert k T).card := by
          rw [card_insert_of_notMem hkT, pow_succ]; ring

end GelfondSarnak.PisotNumeration.COst
