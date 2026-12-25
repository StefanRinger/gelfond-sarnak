import GelfondSarnak.LocalLaws.FibAvgIdentity
import GelfondSarnak.LocalLaws.FibLinksProof
import GelfondSarnak.LocalLaws.FibCellsB
import GelfondSarnak.PisotNumeration.COstKCore
import GelfondSarnak.PisotNumeration.COstKDev
import GelfondSarnak.PisotNumeration.COstKRedA

/-!
# Block averaging: forcing blocks in several inputs and many bad centres

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-block-averaging`, second paragraph
("the Markov input estimate", "the exponential moment of failed centres"), at `α = 1/φ` through
the Ostrowski numeration `a = fibOneA` (`COst.circDigit fibOneA j = fibCircDigit (j+1)`).

* `fibavgW`, `fibavg_blkWord`, `fibavg_blk_word`: a legal Fibonacci word on `[lo, hi)`,
  preceded by the digit `0` at `lo - 1`, as an Ostrowski block word on `[lo-2, hi-1)`;
* `fibavg_oneD_multi`: for `n` independent Haar inputs and separated forcing blocks with
  conditional probabilities `≥ ρ` in every input,
  `∫_{[0,1)^n} γ^{#{k : all inputs forced at k}} ≤ (1 - (1-γ) ρ^n)^{#T}`;
* `fibavg_dev_many`, `fibavg_dev_law`: at least `L` bad centres has Haar probability at most
  `(1+t)^{#T} (16τ/t)^L` (a binomial form of `costk_dev_many`), and the transfer to an offset
  law with arc bounds (copied from `PisotNumeration.COstKDev.costk_dev_law`, with the binomial bound).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ### Fibonacci words as Ostrowski block words -/

/-- The Ostrowski word `W_j = w_{j+1}` of a Fibonacci word `w`. -/
def fibavgW (w : ℕ → ℕ) : ℕ → ℕ := fun j => w (j + 1)

lemma fibavg_blkWord {w : ℕ → ℕ} {lo hi : ℕ} (hw : FibLegalOn w lo hi) (hlo : 3 ≤ lo)
    (hlh : lo ≤ hi) : COst.CostkBlkWord fibOneA (lo - 2) (hi - 1) (fibavgW w) := by
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨by omega, by omega, ⟨?_, fun j hj => ⟨?_, fun hj1 => ?_⟩⟩, fun j hj => ?_, ?_⟩
  · simp only [fibavgW, fibOneA, h3 1 (Or.inl (by omega))]; norm_num
  · simpa [fibavgW, fibOneA] using h1 (j + 1)
  · simp only [fibavgW, fibOneA] at hj1 ⊢
    rw [show j - 1 + 1 = j by omega]
    have := h2 j; have := h1 j; omega
  · simp only [fibavgW]; apply h3; omega
  · simp only [fibavgW]; apply h3; left; omega

lemma fibavg_blk_word {w : ℕ → ℕ} {lo hi : ℕ} (hw : FibLegalOn w lo hi) (hlo : 3 ≤ lo) {x : ℝ}
    (hx : COst.costkBlk fibOneA (lo - 2) (hi - 1) (fibavgW w) x) : fibCircWordOn lo hi x = w := by
  funext i
  unfold fibCircWordOn
  split_ifs with hi'
  · have := hx (i - 1) (by omega) (by omega)
    rw [fib_circDigit, show i - 1 + 1 = i by omega] at this
    simpa [fibavgW, show i - 1 + 1 = i by omega] using this
  · exact (hw.2.2 i (by omega)).symm

/-- The reading of a Fibonacci window word through the level-`(hi-1)` Ostrowski cell. -/
def fibavgPhi (lo hi u : ℕ) : ℕ → ℕ := fun i => if lo ≤ i ∧ i < hi then fibDigit i u else 0

lemma fibavg_wordOn_eq {lo hi : ℕ} (hhi : 2 ≤ hi) (y : ℝ) :
    fibCircWordOn lo hi y = fibavgPhi lo hi (COst.cellIndex fibOneA (hi - 1) y) := by
  funext i
  unfold fibCircWordOn fibavgPhi
  split_ifs with h
  · rw [fib_cellIndex hi hhi, fibCircDigit_eq_word h.2 hhi]
  · rfl

lemma fibavg_wordOn_measurable {lo hi : ℕ} (hhi : 2 ≤ hi) (S : Set (ℕ → ℕ)) :
    MeasurableSet {y : ℝ | fibCircWordOn lo hi y ∈ S} := by
  have : {y : ℝ | fibCircWordOn lo hi y ∈ S} =
      COst.cellIndex fibOneA (hi - 1) ⁻¹' {u | fibavgPhi lo hi u ∈ S} := by
    ext y; simp [fibavg_wordOn_eq hhi]
  rw [this]
  exact COst.costk_cellIndex_measurable fibOneA_bounded _ (Set.to_countable _).measurableSet

/-! ### Measurability of counts -/

open Classical in
lemma fibavg_card_measurable {X : Type*} [MeasurableSpace X] (T : Finset ℕ) (P : ℕ → X → Prop)
    (hP : ∀ k, MeasurableSet {x | P k x}) :
    Measurable fun x => (T.filter fun k => P k x).card := by
  classical
  have : (fun x => (T.filter fun k => P k x).card) =
      fun x => ∑ k ∈ T, if P k x then 1 else 0 := by
    funext x; rw [card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite (hP k) measurable_const measurable_const

open Classical in
lemma fibavg_pow_card_measurable {X : Type*} [MeasurableSpace X] (T : Finset ℕ)
    (P : ℕ → X → Prop) (hP : ∀ k, MeasurableSet {x | P k x}) (γ : ℝ) :
    Measurable fun x => γ ^ (T.filter fun k => P k x).card := by
  classical
  exact (measurable_from_top (f := fun n : ℕ => γ ^ n)).comp (fibavg_card_measurable T P hP)

/-! ### Fubini on the cube -/

lemma fibavg_cube_pi (n : ℕ) :
    volume.restrict (fibCube n) = Measure.pi fun _ : Fin n => COst.costkLam := by
  unfold fibCube; rw [volume_pi, Measure.restrict_pi_pi]

instance fibavg_cube_prob (n : ℕ) : IsProbabilityMeasure (volume.restrict (fibCube n)) := by
  rw [fibavg_cube_pi]; infer_instance

lemma fibavg_integral_cons (n : ℕ) {f : (Fin (n + 1) → ℝ) → ℝ} (hfm : Measurable f)
    (hfb : ∀ x, |f x| ≤ 1) :
    ∫ x in fibCube (n + 1), f x =
      ∫ y in Set.Ico (0 : ℝ) 1, ∫ x in fibCube n, f (Fin.cons y x) := by
  rw [fibavg_cube_pi, fibavg_cube_pi]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => COst.costkLam) 0
  rw [← hmp.symm.integral_comp' f]
  have hint : Integrable (fun p => f ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) => ℝ) 0).symm p))
      (COst.costkLam.prod (Measure.pi fun _ : Fin n => COst.costkLam)) :=
    Integrable.of_bound (hfm.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hfb _)
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

/-! ### Forcing blocks in several inputs -/

open Classical in
/-- Paper: cllt:fibonacci-block-averaging ("the probability of forcing the anchor
conditional on earlier input words is at least `ρ^n`"). For `n` independent Haar inputs and
separated block events with conditional probabilities at least `ρ` in every input,
`∫_{[0,1)^n} γ^{#{k ∈ T : every input forced at k}} ≤ (1 - (1-γ) ρ^n)^{#T}`. -/
theorem fibavg_oneD_multi (lo hi : ℕ → ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ (n : ℕ) (Wd : ℕ → Fin n → ℕ → ℕ) (γ : ℝ), 0 ≤ γ → γ ≤ 1 → ∀ T : Finset ℕ,
      (∀ k ∈ T, (∀ i, COst.CostkBlkWord fibOneA (lo k) (hi k) (Wd k i)) ∧
        ρ ≤ COst.q fibOneA (lo k) / (4 * COst.q fibOneA (hi k))) →
      (∀ k ∈ T, ∀ k' ∈ T, k < k' → hi k ≤ lo k') →
      ∫ x in fibCube n, γ ^ (T.filter fun k =>
          ∀ i, COst.costkBlk fibOneA (lo k) (hi k) (Wd k i) (x i)).card ≤
        (1 - (1 - γ) * ρ ^ n) ^ T.card
  | 0, Wd, γ, hγ0, hγ1, T, hT, hsep => by
    have e : ∀ x : Fin 0 → ℝ, (T.filter fun k =>
        ∀ i, COst.costkBlk fibOneA (lo k) (hi k) (Wd k i) (x i)) = T := fun x =>
      filter_true_of_mem fun k _ i => i.elim0
    simp_rw [e]
    rw [integral_const, smul_eq_mul]
    simp
  | n + 1, Wd, γ, hγ0, hγ1, T, hT, hsep => by
    set Wd' : ℕ → Fin n → ℕ → ℕ := fun k i => Wd k i.succ
    set γ₁ : ℝ := 1 - (1 - γ) * ρ ^ n
    have hρn : ρ ^ n ≤ 1 := pow_le_one₀ hρ0 hρ1
    have hγ₁0 : 0 ≤ γ₁ := by
      have : (1 - γ) * ρ ^ n ≤ 1 := by
        have h1 : 0 ≤ 1 - γ := by linarith
        have h2 : 0 ≤ ρ ^ n := pow_nonneg hρ0 n
        nlinarith
      simp only [γ₁]; linarith
    have hγ₁1 : γ₁ ≤ 1 := by
      have : 0 ≤ (1 - γ) * ρ ^ n := mul_nonneg (by linarith) (pow_nonneg hρ0 n)
      simp only [γ₁]; linarith
    set S : ℕ → Set ℝ := fun k => {y | COst.costkBlk fibOneA (lo k) (hi k) (Wd k 0) y}
    have hS : ∀ k, MeasurableSet (S k) := fun k =>
      COst.costk_blk_measurable fibOneA_bounded _ _ _
    have hmeasP : ∀ k, MeasurableSet {x : Fin (n + 1) → ℝ |
        ∀ i, COst.costkBlk fibOneA (lo k) (hi k) (Wd k i) (x i)} := fun k => by
      have : {x : Fin (n + 1) → ℝ | ∀ i, COst.costkBlk fibOneA (lo k) (hi k) (Wd k i) (x i)} =
          ⋂ i, (fun x : Fin (n + 1) → ℝ => x i) ⁻¹'
            {y | COst.costkBlk fibOneA (lo k) (hi k) (Wd k i) y} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun i => (measurable_pi_apply i)
        (COst.costk_blk_measurable fibOneA_bounded _ _ _)
    rw [fibavg_integral_cons n (by convert fibavg_pow_card_measurable T _ hmeasP γ)
      (fun x => by rw [abs_of_nonneg (pow_nonneg hγ0 _)]; exact pow_le_one₀ hγ0 hγ1)]
    -- the inner integral
    have hinner : ∀ y : ℝ, ∫ x in fibCube n, γ ^ (T.filter fun k =>
        ∀ i, COst.costkBlk fibOneA (lo k) (hi k) (Wd k i) ((Fin.cons y x : Fin (n + 1) → ℝ) i)).card
        ≤ γ₁ ^ (T.filter fun k => y ∈ S k).card := by
      intro y
      have e : ∀ x : Fin n → ℝ, (T.filter fun k => ∀ i, COst.costkBlk fibOneA (lo k) (hi k)
          (Wd k i) ((Fin.cons y x : Fin (n + 1) → ℝ) i)) =
          ((T.filter fun k => y ∈ S k).filter fun k =>
            ∀ i, COst.costkBlk fibOneA (lo k) (hi k) (Wd' k i) (x i)) := fun x => by
        rw [filter_filter]
        refine filter_congr fun k _ => ?_
        rw [Fin.forall_fin_succ]
        simp [S, Wd']
      simp_rw [e]
      exact fibavg_oneD_multi lo hi hρ0 hρ1 n Wd' γ hγ0 hγ1 _
        (fun k hk => ⟨fun i => (hT k (mem_filter.mp hk).1).1 i.succ, (hT k (mem_filter.mp hk).1).2⟩)
        (fun k hk k' hk' hl => hsep k (mem_filter.mp hk).1 k' (mem_filter.mp hk').1 hl)
    have hout := COst.costk_oneD fibOneA_bounded lo hi (fun k => Wd k 0) hρ0 hγ₁0 hγ₁1 T
      (fun k hk => ⟨(hT k hk).1 0, (hT k hk).2⟩) hsep
    have e2 : 1 - (1 - γ₁) * ρ = 1 - (1 - γ) * ρ ^ (n + 1) := by
      simp only [γ₁]; ring
    rw [← e2]
    refine le_trans ?_ hout
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => ?_)
      (COst.costk_card_integrable hS hγ₁0 hγ₁1) (Filter.Eventually.of_forall hinner)
    exact setIntegral_nonneg (by unfold fibCube; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico)
      fun x _ => pow_nonneg hγ0 _

/-! ### Many bad centres -/

lemma fibavg_choose_le (m L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (m.choose L : ℝ) * t ^ L ≤ (1 + t) ^ m := by
  rw [add_comm, add_pow]
  by_cases hL : L ≤ m
  · have := Finset.single_le_sum (f := fun k => t ^ k * 1 ^ (m - k) * (m.choose k : ℝ))
      (fun k _ => by positivity) (mem_range.mpr (by omega : L < m + 1))
    simpa [mul_comm] using this
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    exact sum_nonneg fun k _ => by positivity

open Classical in
/-- Paper: cllt:fibonacci-block-averaging. At least `L` bad centres: Haar probability at most
`(1+t)^{#T} (16τ/t)^L` (the union over subsets with `C(m, L) t^L ≤ (1+t)^m`). -/
theorem fibavg_dev_many (lo hi : ℕ → ℕ) (𝒰 : ℕ → Finset ℕ) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t)
    (T : Finset ℕ)
    (hT : ∀ k ∈ T, 1 ≤ lo k ∧ lo k ≤ hi k ∧ COst.CostkClosed fibOneA (lo k) (hi k) (𝒰 k) ∧
      volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ COst.cellIndex fibOneA (hi k) x ∈ 𝒰 k} ≤
        ENNReal.ofReal τ)
    (hsep : ∀ k ∈ T, ∀ k' ∈ T, k < k' → hi k ≤ lo k') (L : ℕ) :
    volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧
        L ≤ (T.filter fun k => COst.cellIndex fibOneA (hi k) x ∈ 𝒰 k).card} ≤
      ENNReal.ofReal ((1 + t) ^ T.card * (16 * τ / t) ^ L) := by
  have hsub : {x | x ∈ Set.Ico (0 : ℝ) 1 ∧
        L ≤ (T.filter fun k => COst.cellIndex fibOneA (hi k) x ∈ 𝒰 k).card} ⊆
      ⋃ S ∈ T.powersetCard L, {x | x ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ k ∈ S, COst.cellIndex fibOneA (hi k) x ∈ 𝒰 k} := by
    rintro x ⟨h0, hL⟩
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hL
    simp only [Set.mem_iUnion, mem_powersetCard, exists_prop, Set.mem_ofPred_eq]
    exact ⟨S, ⟨hS.trans (filter_subset _ _), hSc⟩, h0, fun k hk => (mem_filter.mp (hS hk)).2⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h16 : (8 * ((1 : ℕ) + 1 : ℝ) * τ) = 16 * τ := by norm_num
  calc ∑ S ∈ T.powersetCard L, volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ k ∈ S, COst.cellIndex fibOneA (hi k) x ∈ 𝒰 k}
      ≤ ∑ S ∈ T.powersetCard L, ENNReal.ofReal ((16 * τ) ^ L) := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨hST, hSc⟩ := mem_powersetCard.mp hS
        rw [← hSc]
        have := COst.costk_dev_inter fibOneA_bounded lo hi 𝒰 hτ S (fun k hk => hT k (hST hk))
          (fun k hk k' hk' => hsep k (hST hk) k' (hST hk'))
        rw [← h16]; exact_mod_cast this
    _ = ENNReal.ofReal ((T.powersetCard L).card * (16 * τ) ^ L) := by
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((1 + t) ^ T.card * (16 * τ / t) ^ L) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [card_powersetCard]
        have e : (16 * τ) ^ L = t ^ L * (16 * τ / t) ^ L := by
          rw [← mul_pow]; congr 1; field_simp
        rw [e, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (fibavg_choose_le _ _ ht.le) (by positivity)

open Classical in
/-- Paper: cllt:fibonacci-block-averaging ("the exponential moment of failed centres").
Many bad centres under an offset law with arc bounds (after `costk_dev_law`). -/
theorem fibavg_dev_law {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : Ω → ℝ} {C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hX : COst.CostkArc ν X C Q)
    (lo hi : ℕ → ℕ) (𝒰 : ℕ → Finset ℕ) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t) (T : Finset ℕ)
    (N : ℕ)
    (hT : ∀ k ∈ T, 1 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ N ∧
      COst.CostkClosed fibOneA (lo k) (hi k) (𝒰 k) ∧
      volume {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ COst.cellIndex fibOneA (hi k) x ∈ 𝒰 k} ≤
        ENNReal.ofReal τ)
    (hsep : ∀ k ∈ T, ∀ k' ∈ T, k < k' → hi k ≤ lo k') (L : ℕ) :
    ν {ω | L ≤ (T.filter fun k => COst.cellIndex fibOneA (hi k) (X ω) ∈ 𝒰 k).card} ≤
      ENNReal.ofReal (C * ((1 + t) ^ T.card * (16 * τ / t) ^ L +
        COst.q fibOneA N * Q ^ (-3 : ℝ))) := by
  set 𝒱 := (range (COst.q fibOneA N)).filter fun u =>
    L ≤ (T.filter fun k => COst.prefixVal fibOneA (hi k) u ∈ 𝒰 k).card
  have hpre : ∀ x, ∀ k ∈ T, COst.cellIndex fibOneA (hi k) x =
      COst.prefixVal fibOneA (hi k) (COst.cellIndex fibOneA N x) :=
    fun x k hk => COst.costk_cellIndex_prefix' fibOneA_bounded (hT k hk).2.2.1 x
  have hcard : ∀ x, (T.filter fun k => COst.cellIndex fibOneA (hi k) x ∈ 𝒰 k) =
      (T.filter fun k => COst.prefixVal fibOneA (hi k) (COst.cellIndex fibOneA N x) ∈ 𝒰 k) :=
    fun x => filter_congr fun k hk => by rw [hpre x k hk]
  have hmem : ∀ x, L ≤ (T.filter fun k => COst.cellIndex fibOneA (hi k) x ∈ 𝒰 k).card ↔
      COst.cellIndex fibOneA N x ∈ 𝒱 := fun x => by
    simp only [𝒱, mem_filter, mem_range, hcard x,
      (COst.cost_cellIndex_spec fibOneA_bounded N x).1, true_and]
  have h1 := COst.costk_arc_cells fibOneA_bounded hC hQ hX N 𝒱 (filter_subset _ _)
  have h2 := fibavg_dev_many lo hi 𝒰 hτ ht T (fun k hk => ⟨(hT k hk).1, (hT k hk).2.1,
    (hT k hk).2.2.2⟩) hsep L
  have e1 : {ω | L ≤ (T.filter fun k => COst.cellIndex fibOneA (hi k) (X ω) ∈ 𝒰 k).card} =
      {ω | COst.cellIndex fibOneA N (X ω) ∈ 𝒱} := by ext ω; exact hmem (X ω)
  have e2 : {x | x ∈ Set.Ico (0 : ℝ) 1 ∧
      L ≤ (T.filter fun k => COst.cellIndex fibOneA (hi k) x ∈ 𝒰 k).card} =
      {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ COst.cellIndex fibOneA N x ∈ 𝒱} := by
    ext x; simp only [Set.mem_ofPred_eq, hmem x]
  rw [e1]
  rw [e2] at h2
  refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (add_le_add ?_ le_rfl) hC))
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2

end GelfondSarnak.LocalLaws
