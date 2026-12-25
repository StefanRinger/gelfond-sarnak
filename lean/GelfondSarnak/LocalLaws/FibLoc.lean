import GelfondSarnak.LocalLaws.FibLocA
import GelfondSarnak.LocalLaws.FibLinksProof

/-!
# Localization and margins: markers, edges, and the full lemma

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-localization`:
* `fibLocMarker_holds : FibLocMarker` (cllt:fibonacci-marker: disjoint trials, each succeeding
  with conditional probability `≥ φ^{-2|s|}` under the chain cllt:fibonacci-chain);
* `fibLocEdge_holds : FibLocEdge` (cllt:fibonacci-polygon, with the constant `480` in place of
  `10^6`: in adapted coordinates the line `L_H(x)` is vertical with integer first coordinate,
  each edge neighbourhood is hit on `O(δ + φ^{-H})` of the circle);
* `fibLocalizationStatement_holds : FibLocalizationStatement`.

Auxiliary lemmas for later use: `fibRho`, `fib_vol_word` (the Haar measure of a level-`h`
cell is the chain weight), `fib_vol_words`, `fib_extend`, `fib_vol_ball_le`,
`fib_frontier_lam`.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ### Cells as events -/

/-- The chain weight `∏_{2 ≤ i < h} P(δ_{i-1}(u), δ_i(u))`. -/
def fibRho (h u : ℕ) : ℝ := ∏ i ∈ Ico 2 h, fibTrans (fibDigit (i - 1) u) (fibDigit i u)

lemma fib_cell_word (h : ℕ) (hh : 2 ≤ h) (x : ℝ) (u : ℕ) (hu : u < Nat.fib h) :
    (∀ i, 2 ≤ i → i < h → fibCircDigit i x = fibDigit i u) ↔ fibCircWord h x = u := by
  constructor
  · intro hd
    obtain ⟨hw, -⟩ := fibCircWord_spec h hh x
    rw [← fib_eq_fibLow h _ (by omega) hw, ← fib_eq_fibLow h u (by omega) hu]
    refine fibLow_congr h _ _ fun i hi => ?_
    by_cases hi2 : 2 ≤ i
    · rw [← fibCircDigit_eq_word hi hh, hd i hi2 hi]
    · rw [fibDigit_small (by omega), fibDigit_small (by omega)]
  · rintro rfl i _ hi; exact fibCircDigit_eq_word hi hh x

lemma fib_vol_word (h : ℕ) (hh : 2 ≤ h) (u : ℕ) (hu : u < Nat.fib h) :
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ fibCircWord h x = u} = ENNReal.ofReal (fibRho h u) := by
  unfold fibRho
  rw [← fibCellsChain_holds h hh u hu]
  congr 1; ext x
  simp only [Set.mem_ofPred_eq]
  rw [fib_cell_word h hh x u hu]

lemma fib_word_event_measurable (h u : ℕ) :
    MeasurableSet {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ fibCircWord h x = u} :=
  measurableSet_Ico.inter (fibCircWord_measurable h (measurableSet_singleton u))

lemma fibTrans_ge (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hab : ¬ (a = 1 ∧ b = 1)) :
    φ⁻¹ ^ 2 ≤ fibTrans a b := by
  have h1 := fib_r_pos; have h2 := fib_r_lt_one
  unfold fibTrans
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · simp only [↓reduceIte]; nlinarith
  · simp
  · simp only [one_ne_zero, ↓reduceIte]; nlinarith
  · exact absurd ⟨rfl, rfl⟩ hab

lemma fibTrans_nonneg (a b : ℕ) : 0 ≤ fibTrans a b := by
  have := fib_r_pos
  unfold fibTrans; split_ifs <;> positivity

/-- Extension of a word on `[2, h)` by a legal list `s` with first entry `0`. -/
lemma fib_extend (h : ℕ) (hh : 2 ≤ h) (s : List ℕ) (hs : FibLegalList s) (hs0 : s.getD 0 0 = 0)
    (u : ℕ) :
    ∃ u' : ℕ, u' < Nat.fib (h + s.length) ∧ (∀ i, i < h → fibDigit i u' = fibDigit i u) ∧
      (∀ t, t < s.length → fibDigit (h + t) u' = s.getD t 0) ∧
      fibRho h u * φ⁻¹ ^ (2 * s.length) ≤ fibRho (h + s.length) u' := by
  set L := s.length
  set w : ℕ → ℕ := fun i => if i < h then fibDigit i u else if i < h + L then s.getD (i - h) 0
    else 0 with hw
  have hleg : FibLegalOn w 2 (h + L) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩
    · simp only [hw]; split_ifs
      · exact fibDigit_le_one _ _
      · exact hs.1 _
      · omega
    · simp only [hw]
      by_cases h1 : i + 1 < h
      · simp only [h1, show i < h by omega, ↓reduceIte]; exact fibDigit_not_adj i u
      · by_cases h2 : i < h
        · simp only [h1, h2, ↓reduceIte]
          have : i + 1 - h = 0 := by omega
          rw [this, hs0]; split_ifs <;> simp
        · by_cases h3 : i + 1 < h + L
          · simp only [h1, h2, h3, show i < h + L by omega, ↓reduceIte]
            rw [show i + 1 - h = i - h + 1 by omega]; exact hs.2 _
          · simp only [h1, h2, h3, ↓reduceIte]; omega
    · simp only [hw]
      rcases hi with hi | hi
      · simp only [show i < h by omega, ↓reduceIte]; exact fibDigit_small hi
      · simp only [show ¬ i < h by omega, show ¬ i < h + L by omega, ↓reduceIte]
  have hW := fibCellsWords_holds.2.2.2.2.2 (h + L) (by omega)
  set u' := fibWordVal w 2 (h + L)
  have hlt : u' < Nat.fib (h + L) := hW.1.mapsTo hleg
  have hdig : ∀ i, fibDigit i u' = w i := hW.2 w hleg
  have hlow : ∀ i, i < h → fibDigit i u' = fibDigit i u := by
    intro i hi; rw [hdig]; simp only [hw, hi, ↓reduceIte]
  refine ⟨u', hlt, hlow, fun t ht => ?_, ?_⟩
  · rw [hdig]; simp only [hw, show ¬ h + t < h by omega, show h + t < h + L by omega, ↓reduceIte,
      show h + t - h = t by omega]
  · unfold fibRho
    rw [← prod_Ico_consecutive _ hh (show h ≤ h + L by omega)]
    have e1 : ∏ i ∈ Ico 2 h, fibTrans (fibDigit (i - 1) u') (fibDigit i u') =
        ∏ i ∈ Ico 2 h, fibTrans (fibDigit (i - 1) u) (fibDigit i u) := by
      refine prod_congr rfl fun i hi => ?_
      have := (mem_Ico.1 hi).2
      rw [hlow i this, hlow (i - 1) (by omega)]
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => fibTrans_nonneg _ _)
    have hc : (Ico h (h + L)).card = L := by simp
    calc φ⁻¹ ^ (2 * L) = (φ⁻¹ ^ 2) ^ (Ico h (h + L)).card := by rw [hc, ← pow_mul]
      _ ≤ ∏ i ∈ Ico h (h + L), fibTrans (fibDigit (i - 1) u') (fibDigit i u') := by
        rw [← prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => fibTrans_ge _ _
          (fibDigit_le_one _ _) (fibDigit_le_one _ _) ?_
        have := fibDigit_not_adj (i - 1) u'
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp [fibDigit_small]
        · rwa [show i - 1 + 1 = i by omega] at this

lemma fibRho_nonneg (h u : ℕ) : 0 ≤ fibRho h u := prod_nonneg fun _ _ => fibTrans_nonneg _ _

/-- The Haar measure of a union of level-`h` cells. -/
lemma fib_vol_words (h : ℕ) (hh : 2 ≤ h) (A : Finset ℕ) (hA : ∀ u ∈ A, u < Nat.fib h) :
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ fibCircWord h x ∈ A} =
      ENNReal.ofReal (∑ u ∈ A, fibRho h u) := by
  have hset : {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ fibCircWord h x ∈ A} =
      ⋃ u ∈ A, {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ fibCircWord h x = u} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hx, hA⟩; exact ⟨_, hA, hx, rfl⟩
    · rintro ⟨u, hu, hx, rfl⟩; exact ⟨hx, hu⟩
  rw [hset, measure_biUnion_finset, ENNReal.ofReal_sum_of_nonneg (fun _ _ => fibRho_nonneg _ _)]
  · exact sum_congr rfl fun u hu => fib_vol_word h hh u (hA u hu)
  · intro u _ u' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩; exact hne (h1.symm.trans h2)
  · exact fun u _ => fib_word_event_measurable h u

lemma fib_idx_lt {j r t L T : ℕ} (hr : r < T) (ht : t < L) : j + r * L + t < j + T * L := by
  have := Nat.mul_le_mul_right L (show r + 1 ≤ T by omega)
  rw [add_mul, one_mul] at this; omega

/-- Paper: cllt:fibonacci-marker. -/
theorem fibLocMarker_holds : FibLocMarker := by
  classical
  intro s hs0 hs j m hj
  set L := s.length with hLdef
  have hsne : s ≠ [] := by rintro rfl; simp at hs0
  have hL : 1 ≤ L := List.length_pos_iff.2 hsne
  have hs00 : s.getD 0 0 = 0 := by
    cases s with
    | nil => exact absurd rfl hsne
    | cons a l => simp only [List.head?_cons, Option.some.injEq] at hs0; simp [hs0]
  set q : ℝ := φ⁻¹ ^ (2 * L) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ fib_r_pos.le fib_r_lt_one.le
  set Fail : ℕ → Set ℝ := fun T => {x | x ∈ Set.Ico (0 : ℝ) 1 ∧
    ∀ r, r < T → ¬ ∀ t, t < L → fibCircDigit (j + r * L + t) x = s.getD t 0} with hFail
  set A : ℕ → Finset ℕ := fun T => (range (Nat.fib (j + T * L))).filter (fun u =>
    ∀ r, r < T → ¬ ∀ t, t < L → fibDigit (j + r * L + t) u = s.getD t 0) with hA
  have hchar : ∀ T, Fail T = {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ fibCircWord (j + T * L) x ∈ A T} := by
    intro T; ext x
    simp only [hFail, hA, Set.mem_ofPred_eq, mem_filter, mem_range]
    have hw := (fibCircWord_spec (j + T * L) (by omega) x).1
    have hd : ∀ r t, r < T → t < L → fibCircDigit (j + r * L + t) x =
        fibDigit (j + r * L + t) (fibCircWord (j + T * L) x) := fun r t hr ht =>
      fibCircDigit_eq_word (fib_idx_lt hr ht) (by omega) x
    constructor
    · rintro ⟨hx, hf⟩
      refine ⟨hx, hw, fun r hr hall => hf r hr fun t ht => ?_⟩
      rw [hd r t hr ht]; exact hall t ht
    · rintro ⟨hx, -, hf⟩
      refine ⟨hx, fun r hr hall => hf r hr fun t ht => ?_⟩
      rw [← hd r t hr ht]; exact hall t ht
  have hAlt : ∀ T, ∀ u ∈ A T, u < Nat.fib (j + T * L) := fun T u hu =>
    mem_range.1 (mem_filter.1 hu).1
  have hvolF : ∀ T, volume (Fail T) = ENNReal.ofReal (∑ u ∈ A T, fibRho (j + T * L) u) := by
    intro T; rw [hchar T]; exact fib_vol_words _ (by omega) _ (hAlt T)
  have hmain : ∀ T, volume (Fail T) ≤ ENNReal.ofReal ((1 - q) ^ T) := by
    intro T
    induction T with
    | zero =>
      rw [pow_zero, ENNReal.ofReal_one]
      calc volume (Fail 0) ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono fun x hx => hx.1
        _ = 1 := by simp
    | succ T ih =>
      set h := j + T * L with hh
      have hh2 : 2 ≤ h := by omega
      have hhL : j + (T + 1) * L = h + L := by rw [hh]; ring
      set a := ∑ u ∈ A T, fibRho h u with ha
      have ha0 : 0 ≤ a := sum_nonneg fun _ _ => fibRho_nonneg _ _
      have hFa : volume (Fail T) = ENNReal.ofReal a := hvolF T
      rw [hFa] at ih
      have hale : a ≤ (1 - q) ^ T := (ENNReal.ofReal_le_ofReal_iff (by
        exact pow_nonneg (by linarith) _)).1 ih
      set Succ := {x : ℝ | ∀ t, t < L → fibCircDigit (h + t) x = s.getD t 0} with hSucc
      have hSm : MeasurableSet Succ := by
        have : Succ = ⋂ t ∈ range L, {x : ℝ | fibCircDigit (h + t) x = s.getD t 0} := by
          ext x; simp [hSucc]
        rw [this]
        exact Finset.measurableSet_biInter _ fun t _ =>
          fibCircDigit_measurable (h + t) (measurableSet_singleton _)
      have hsplit : Fail (T + 1) = Fail T \ Succ := by
        ext x
        simp only [hFail, hSucc, Set.mem_sdiff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hx, hf⟩
          exact ⟨⟨hx, fun r hr => hf r (by omega)⟩, fun hall => hf T (by omega) hall⟩
        · rintro ⟨⟨hx, hf⟩, hn⟩
          refine ⟨hx, fun r hr => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
          · exact hf r hr
          · exact hn
      -- the successful extensions
      choose ext hext using fun u => fib_extend h hh2 s hs hs00 u
      have hlower : ENNReal.ofReal (q * a) ≤ volume (Fail T ∩ Succ) := by
        have hsub : (⋃ u ∈ A T, {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
            fibCircWord (h + L) x = ext u}) ⊆ Fail T ∩ Succ := by
          intro x hx
          simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at hx
          obtain ⟨u, hu, hx0, hxw⟩ := hx
          obtain ⟨he1, he2, he3, -⟩ := hext u
          have hdig : ∀ i, i < h + L → fibCircDigit i x = fibDigit i (ext u) := by
            intro i hi
            by_cases hi2 : 2 ≤ i
            · rw [← hxw]; exact fibCircDigit_eq_word hi (by omega) x
            · rw [fibDigit_small (by omega)]
              unfold fibCircDigit; exact fibDigit_small (by omega)
          refine ⟨?_, fun t ht => ?_⟩
          · rw [hchar T]
            refine ⟨hx0, ?_⟩
            have : fibCircWord h x = u := by
              refine (fib_cell_word h hh2 x u (hAlt T u hu)).1 fun i hi2 hi => ?_
              rw [hdig i (by omega), he2 i hi]
            rw [this]; exact hu
          · rw [hdig (h + t) (by omega), he3 t ht]
        refine le_trans ?_ (measure_mono hsub)
        rw [measure_biUnion_finset]
        · rw [ha, mul_sum, ENNReal.ofReal_sum_of_nonneg
            (fun u _ => mul_nonneg hq0 (fibRho_nonneg _ _))]
          refine sum_le_sum fun u _ => ?_
          rw [fib_vol_word (h + L) (by omega) (ext u) (hext u).1]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm]; exact (hext u).2.2.2
        · intro u hu u' hu' hne
          rw [Function.onFun, Set.disjoint_left]
          rintro x ⟨-, h1⟩ ⟨-, h2⟩
          apply hne
          have e : ext u = ext u' := h1.symm.trans h2
          rw [← fib_eq_fibLow h u (by omega) (hAlt T u hu),
            ← fib_eq_fibLow h u' (by omega) (hAlt T u' hu'),
            fibLow_congr h u (ext u) (fun i hi => ((hext u).2.1 i hi).symm), e,
            fibLow_congr h (ext u') u' (fun i hi => (hext u').2.1 i hi)]
        · exact fun u _ => fib_word_event_measurable _ _
      have hdecomp := measure_inter_add_sdiff (μ := volume) (Fail T) hSm
      rw [hsplit]
      have hfin : ENNReal.ofReal (q * a) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hle : volume (Fail T \ Succ) + ENNReal.ofReal (q * a) ≤
          ENNReal.ofReal ((1 - q) * a) + ENNReal.ofReal (q * a) := by
        calc volume (Fail T \ Succ) + ENNReal.ofReal (q * a)
            ≤ volume (Fail T \ Succ) + volume (Fail T ∩ Succ) := by gcongr
          _ = volume (Fail T) := by rw [add_comm, hdecomp]
          _ = ENNReal.ofReal ((1 - q) * a + q * a) := by rw [hFa]; ring_nf
          _ = ENNReal.ofReal ((1 - q) * a) + ENNReal.ofReal (q * a) :=
              ENNReal.ofReal_add (mul_nonneg (by linarith) ha0) (mul_nonneg hq0 ha0)
      refine (ENNReal.le_of_add_le_add_right hfin hle).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [pow_succ, mul_comm ((1 - q) ^ T)]
      exact mul_le_mul_of_nonneg_left hale (by linarith)
  refine (measure_mono ?_).trans ((hmain (m / L)).trans (le_of_eq ?_))
  · rintro x ⟨hx, hno⟩
    refine ⟨hx, fun r hr hall => hno ⟨j + r * L, by omega, ?_, fun t ht => hall t ht⟩⟩
    have h1 := Nat.mul_le_mul_right L (show r + 1 ≤ m / L by omega)
    have h2 := Nat.div_mul_le_self m L
    rw [add_mul, one_mul] at h1
    omega
  · rw [hq, ← fib_zpow_neg_nat]; push_cast; rfl

/-! ### Edges -/

lemma fib_vol_ball_le (c r : ℝ) (hr : 0 ≤ r) :
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ N : ℤ, |x - c - N| ≤ r} ≤
      ENNReal.ofReal (2 * r) := by
  by_cases h1 : 2 * r < 1
  · have hsub : {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ N : ℤ, |x - c - N| ≤ r} ⊆
        {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ N : ℤ, x - c - N ∈ Set.Ico (-r) r} ∪
          Set.range (fun N : ℤ => c + r + N) := by
      rintro x ⟨hx, N, hN⟩
      rw [abs_le] at hN
      rcases eq_or_lt_of_le hN.2 with e | hlt
      · exact Or.inr ⟨N, by linarith⟩
      · exact Or.inl ⟨hx, N, hN.1, hlt⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [COst.cost_periodic_Ico_volume c (-r) r (by linarith) (by linarith),
      (Set.countable_range _).measure_zero volume, add_zero]
    exact le_of_eq (by ring_nf)
  · calc volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ N : ℤ, |x - c - N| ≤ r}
        ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono fun x hx => hx.1
      _ = 1 := by simp
      _ ≤ ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)

lemma fib_card_Icc_le (a b : ℝ) (hab : a ≤ b) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le b; have h2 := Int.le_ceil a
  have h3 := Int.lt_floor_add_one b; have h4 := Int.ceil_lt_add_one a
  have hz : (0 : ℤ) ≤ ⌊b⌋ + 1 - ⌈a⌉ := by
    have : ((⌈a⌉ : ℤ) : ℝ) - 1 < ⌊b⌋ + 1 := by linarith
    have : (⌈a⌉ : ℤ) - 1 < ⌊b⌋ + 1 := by exact_mod_cast this
    omega
  have e : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
  rw [e]; push_cast; linarith

/-- Points of the frontier of a cell, in adapted coordinates. -/
lemma fib_frontier_lam (w : ℕ → ℕ) (a h : ℕ) (ha : 2 ≤ a) (hw : FibLegalOn w a h)
    (y : Fin 2 → ℝ) (hy : y ∈ frontier (fibPolygon w a h)) :
    (fibWordVal w a h : ℝ) ≤ fibLam1 h y ∧ fibLam1 h y ≤ fibWordVal w a h + fibPolyR w a ∧
      fibPolyB w h ≤ fibLam2 y ∧ fibLam2 y ≤ 1 ∧
      (fibLam1 h y = fibWordVal w a h ∨ fibLam1 h y = fibWordVal w a h + fibPolyR w a ∨
        fibLam2 y = fibPolyB w h ∨ fibLam2 y = 1) := by
  have hR : (0 : ℝ) < (fibPolyR w a : ℝ) := by exact_mod_cast fibPolyR_pos w a ha (hw.1 a)
  obtain ⟨-, hb2⟩ := fibPolyB_bounds w h
  rw [fib_polygon_eq_image] at hy
  set e := (fibGEquiv h).toContinuousLinearEquiv.toHomeomorph
  have hcoe : (⇑e : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = ⇑(fibGEquiv h) := rfl
  rw [← hcoe, ← e.image_frontier] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hfr := fib_box_frontier (fibWordVal w a h : ℝ) (fibWordVal w a h + fibPolyR w a)
    (fibPolyB w h) 1 (by linarith) hb2
  change z ∈ frontier (Set.univ.pi fun i => Set.Ico (![(fibWordVal w a h : ℝ), fibPolyB w h] i)
    (![(fibWordVal w a h : ℝ) + fibPolyR w a, 1] i)) at hz
  rw [hfr, fib_seg_vert _ _ _ hb2.le, fib_seg_vert _ _ _ hb2.le, fib_seg_horiz _ _ _ (by linarith),
    fib_seg_horiz _ _ _ (by linarith)] at hz
  rw [hcoe, fibGEquiv_apply, (fibGMap_lam h z).1, (fibGMap_lam h z).2]
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hz
  rcases hz with ((⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩) | ⟨e1, e2, e3⟩) | ⟨e1, e2, e3⟩
  · exact ⟨e1.ge, by linarith, e2, e3, Or.inl e1⟩
  · exact ⟨by linarith, e1.le, e2, e3, Or.inr (Or.inl e1)⟩
  · exact ⟨e2, e3, e1.ge, by linarith, Or.inr (Or.inr (Or.inl e1))⟩
  · exact ⟨e2, e3, by linarith, e1.le, Or.inr (Or.inr (Or.inr e1))⟩

lemma fib_vol_union_balls (I : Finset ℤ) (c : ℤ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume (⋃ ℓ ∈ I, {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ N : ℤ, |x - c ℓ - N| ≤ ρ}) ≤
      ENNReal.ofReal (I.card * (2 * ρ)) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun ℓ _ => fib_vol_ball_le (c ℓ) ρ hρ).trans ?_
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

lemma fibLam2_add (y z : Fin 2 → ℝ) : fibLam2 (y + z) = fibLam2 y + fibLam2 z := by
  simp only [fibLam2, Pi.add_apply]; ring

/-- One word: the `δ`-neighbourhood of the edges of its cell is hit by `L_H(x)` with probability
at most `160 (δ + 1/F_H)`. -/
lemma fib_edge_word (H lo : ℕ) (hlo : 2 ≤ lo) (hloH : lo ≤ H) (w : ℕ → ℕ)
    (hw : FibLegalOn w lo H) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ (n : Fin 2 → ℤ) (y : Fin 2 → ℝ),
        y ∈ frontier (fibPolygon w lo H) ∧ ‖fibL H x - (y + fibCastZ n)‖ ≤ δ} ≤
      ENNReal.ofReal (160 * (δ + 1 / (Nat.fib H : ℝ))) := by
  set M : ℝ := (fibWordVal w lo H : ℝ) with hM
  set R : ℝ := (fibPolyR w lo : ℝ) with hRdef
  set b := fibPolyB w H with hbdef
  set D : ℝ := (Nat.fib (H + 2) : ℝ) with hD
  set r : ℝ := φ⁻¹ ^ H with hr
  set s : ℝ := (-1) ^ H with hs
  have hr0 : 0 < r := pow_pos fib_r_pos H
  have hR0' : 0 < fibPolyR w lo := fibPolyR_pos w lo hlo (hw.1 lo)
  have hR0 : 0 < R := by rw [hRdef]; exact_mod_cast hR0'
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  obtain ⟨hb1, hb2⟩ := fibPolyB_bounds w H
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  set ρV := r * (φ + 2 * δ) with hρV
  set ρH := r * (2 * δ) with hρH
  set I1 := Finset.Icc ⌈M - D * δ⌉ ⌊M + D * δ⌋
  set I2 := Finset.Icc ⌈M + R - D * δ⌉ ⌊M + R + D * δ⌋
  set I3 := Finset.Icc ⌈M - D * δ⌉ ⌊M + R + D * δ⌋
  set T : ℝ → ℝ → Set ℝ := fun c ρ => {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ N : ℤ, |x - c - N| ≤ ρ}
    with hT
  have hsub : {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ (n : Fin 2 → ℤ) (y : Fin 2 → ℝ),
      y ∈ frontier (fibPolygon w lo H) ∧ ‖fibL H x - (y + fibCastZ n)‖ ≤ δ} ⊆
      (⋃ ℓ ∈ I1, T (ℓ * (φ - 1)) ρV) ∪ (⋃ ℓ ∈ I2, T (ℓ * (φ - 1)) ρV) ∪
        (⋃ ℓ ∈ I3, T (ℓ * (φ - 1) + s * r * b) ρH) ∪
        (⋃ ℓ ∈ I3, T (ℓ * (φ - 1) + s * r * 1) ρH) := by
    rintro x ⟨hx, n, y, hy, hd⟩
    obtain ⟨c1, c2, c3, c4, hcase⟩ := fib_frontier_lam w lo H hlo hw y hy
    set v := fibL H x - fibCastZ n with hv
    set e := v - y with he
    have hev : fibL H x - (y + fibCastZ n) = e := by rw [he, hv]; abel
    rw [hev] at hd
    have he0 : |e 0| ≤ δ := (norm_le_pi_norm e 0).trans hd
    have he1 : |e 1| ≤ δ := (norm_le_pi_norm e 1).trans hd
    have hvye : v = y + e := by rw [he]; abel
    have hl1 : fibLam1 H v = fibLam1 H y + fibLam1 H e := by rw [hvye, fibLam1_add]
    have hl2 : fibLam2 v = fibLam2 y + fibLam2 e := by rw [hvye, fibLam2_add]
    have hle1 : |fibLam1 H e| ≤ D * δ := by
      unfold fibLam1
      have hF : (Nat.fib (H + 2) : ℝ) = Nat.fib H + Nat.fib (H + 1) := by
        rw [Nat.fib_add_two]; push_cast; ring
      rw [hD, hF]
      calc |(Nat.fib (H + 1) : ℝ) * e 0 + Nat.fib H * e 1|
          ≤ (Nat.fib (H + 1) : ℝ) * |e 0| + Nat.fib H * |e 1| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        _ ≤ (Nat.fib (H + 1) : ℝ) * δ + Nat.fib H * δ := by gcongr
        _ = (Nat.fib H + Nat.fib (H + 1) : ℝ) * δ := by ring
    have hle2 : |fibLam2 e| ≤ 2 * δ := by
      unfold fibLam2
      have : |e 0 / φ| ≤ δ := by
        rw [abs_div, abs_of_pos Real.goldenRatio_pos, div_le_iff₀ Real.goldenRatio_pos]
        nlinarith [abs_nonneg (e 0)]
      calc |e 1 - e 0 / φ| ≤ |e 1| + |e 0 / φ| := abs_sub _ _
        _ ≤ 2 * δ := by linarith
    set ℓ : ℤ := -fibLamZ H n with hℓ
    have hℓv : (ℓ : ℝ) = fibLam1 H v := by
      rw [hv, fibLam1_sub, (fib_lam_fibL H x).1, hℓ]; push_cast; ring
    set N : ℤ := (-1) ^ H * fibJ H n with hN
    have hxe : x - ℓ * (φ - 1) - N = s * r * fibLam2 v := by
      have E1 := (fib_lam_fibL H x).2
      have E2 := fib_lam2_castZ H (by omega) n
      have E3 : fibLam2 v = fibLam2 (fibL H x) - fibLam2 (fibCastZ n) := by rw [hv, fibLam2_sub]
      have Esq : s * s = 1 := by rw [hs, ← pow_add, ← two_mul, pow_mul]; simp
      have h1 : r * fibLam2 v = s * x - fibJ H n + s * fibLamZ H n * (φ - 1) := by
        rw [E3, mul_sub, hr, E1, E2]; ring
      have hNc : (N : ℝ) = s * fibJ H n := by rw [hN, hs]; push_cast; ring
      have hℓc : (ℓ : ℝ) = -(fibLamZ H n : ℝ) := by rw [hℓ]; push_cast; ring
      rw [mul_assoc, h1, hNc, hℓc]
      linear_combination (-(x + (φ - 1) * (fibLamZ H n : ℝ))) * Esq
    have habs : |x - ℓ * (φ - 1) - N| = r * |fibLam2 v| := by
      rw [hxe, abs_mul, abs_mul, hs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hr0]
    rcases hcase with hc | hc | hc | hc
    · -- left edge
      refine Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := ℓ) ?_ ⟨hx, N, ?_⟩)))
      · rw [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
        rw [hℓv, hl1, hc]; rw [abs_le] at hle1; constructor <;> linarith
      · rw [habs, hρV]
        refine mul_le_mul_of_nonneg_left ?_ hr0.le
        rw [hl2]
        have : |fibLam2 y| ≤ φ := abs_le.2 ⟨by linarith, by linarith⟩
        linarith [abs_add_le (fibLam2 y) (fibLam2 e)]
    · -- right edge
      refine Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := ℓ) ?_ ⟨hx, N, ?_⟩)))
      · rw [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
        rw [hℓv, hl1, hc]; rw [abs_le] at hle1; constructor <;> linarith
      · rw [habs, hρV]
        refine mul_le_mul_of_nonneg_left ?_ hr0.le
        rw [hl2]
        have : |fibLam2 y| ≤ φ := abs_le.2 ⟨by linarith, by linarith⟩
        linarith [abs_add_le (fibLam2 y) (fibLam2 e)]
    · -- lower edge
      refine Or.inl (Or.inr (Set.mem_biUnion (x := ℓ) ?_ ⟨hx, N, ?_⟩))
      · rw [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
        rw [hℓv, hl1]; rw [abs_le] at hle1; constructor <;> linarith
      · have : x - (ℓ * (φ - 1) + s * r * b) - N = s * r * fibLam2 e := by
          rw [show x - (ℓ * (φ - 1) + s * r * b) - N = (x - ℓ * (φ - 1) - N) - s * r * b by ring,
            hxe, hl2, hc]; ring
        rw [this, abs_mul, abs_mul, hs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos hr0, hρH]
        exact mul_le_mul_of_nonneg_left hle2 hr0.le
    · -- upper edge
      refine Or.inr (Set.mem_biUnion (x := ℓ) ?_ ⟨hx, N, ?_⟩)
      · rw [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
        rw [hℓv, hl1]; rw [abs_le] at hle1; constructor <;> linarith
      · have : x - (ℓ * (φ - 1) + s * r * 1) - N = s * r * fibLam2 e := by
          rw [show x - (ℓ * (φ - 1) + s * r * 1) - N = (x - ℓ * (φ - 1) - N) - s * r * 1 by ring,
            hxe, hl2, hc]; ring
        rw [this, abs_mul, abs_mul, hs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos hr0, hρH]
        exact mul_le_mul_of_nonneg_left hle2 hr0.le
  have hρV0 : 0 ≤ ρV := by positivity
  have hρH0 : 0 ≤ ρH := by positivity
  refine (measure_mono hsub).trans ?_
  set A1 := ⋃ ℓ ∈ I1, T (ℓ * (φ - 1)) ρV
  set A2 := ⋃ ℓ ∈ I2, T (ℓ * (φ - 1)) ρV
  set A3 := ⋃ ℓ ∈ I3, T (ℓ * (φ - 1) + s * r * b) ρH
  set A4 := ⋃ ℓ ∈ I3, T (ℓ * (φ - 1) + s * r * 1) ρH
  have hU : volume (A1 ∪ A2 ∪ A3 ∪ A4) ≤ volume A1 + volume A2 + volume A3 + volume A4 :=
    calc volume (A1 ∪ A2 ∪ A3 ∪ A4) ≤ volume (A1 ∪ A2 ∪ A3) + volume A4 := measure_union_le _ _
      _ ≤ volume (A1 ∪ A2) + volume A3 + volume A4 := by gcongr; exact measure_union_le _ _
      _ ≤ volume A1 + volume A2 + volume A3 + volume A4 := by gcongr; exact measure_union_le _ _
  refine hU.trans ?_
  refine (add_le_add (add_le_add (add_le_add (fib_vol_union_balls I1 _ ρV hρV0)
    (fib_vol_union_balls I2 _ ρV hρV0)) (fib_vol_union_balls I3 _ ρH hρH0))
    (fib_vol_union_balls I3 _ ρH hρH0)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hDδ : 0 ≤ D * δ := mul_nonneg hD0 hδ0
  have hI1 : (I1.card : ℝ) ≤ 2 * (D * δ) + 1 := by
    have := fib_card_Icc_le (M - D * δ) (M + D * δ) (by linarith); linarith
  have hI2 : (I2.card : ℝ) ≤ 2 * (D * δ) + 1 := by
    have := fib_card_Icc_le (M + R - D * δ) (M + R + D * δ) (by linarith); linarith
  have hI3 : (I3.card : ℝ) ≤ R + 2 * (D * δ) + 1 := by
    have := fib_card_Icc_le (M - D * δ) (M + R + D * δ) (by linarith); linarith
  -- the scale bounds
  have hDr : D * r ≤ 3 := by
    have h1 : D ≤ φ ^ (H + 2) := fib_le_phi_pow (H + 2)
    have h2 : φ ^ (H + 2) * r = φ ^ 2 := by
      rw [hr, pow_add, mul_comm (φ ^ H), mul_assoc, ← mul_pow,
        mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow, mul_one]
    have h3 : φ ^ 2 ≤ 3 := by rw [Real.goldenRatio_sq]; linarith
    calc D * r ≤ φ ^ (H + 2) * r := mul_le_mul_of_nonneg_right h1 hr0.le
      _ ≤ 3 := by rw [h2]; exact h3
  have hRr : R * r ≤ 1 := by
    have h1 : R ≤ φ ^ lo := by
      rw [hRdef]; unfold fibPolyR
      exact (fib_le_phi_pow _).trans (pow_le_pow_right₀ hφ1.le (by omega))
    have h2 : φ ^ lo * r ≤ 1 := by
      rw [hr, mul_comm, fib_rpow_mul_phipow H lo hloH]
      exact pow_le_one₀ fib_r_pos.le fib_r_lt_one.le
    calc R * r ≤ φ ^ lo * r := mul_le_mul_of_nonneg_right h1 hr0.le
      _ ≤ 1 := h2
  have hFpos : (0 : ℝ) < Nat.fib H := by exact_mod_cast Nat.fib_pos.2 (by omega)
  have hrF : r ≤ 1 / (Nat.fib H : ℝ) := by
    rw [le_div_iff₀ hFpos]
    have h1 : (Nat.fib H : ℝ) ≤ φ ^ H := fib_le_phi_pow H
    have h2 : φ ^ H * r = 1 := by
      rw [hr, ← mul_pow, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow]
    calc r * (Nat.fib H : ℝ) ≤ r * φ ^ H := mul_le_mul_of_nonneg_left h1 hr0.le
      _ = 1 := by rw [mul_comm]; exact h2
  have hr1 : r ≤ 1 := pow_le_one₀ fib_r_pos.le fib_r_lt_one.le
  have hδδ : δ * δ ≤ δ := by
    calc δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ0
      _ = δ := mul_one δ
  have hDrδ : D * r * δ ≤ 3 * δ := mul_le_mul_of_nonneg_right hDr hδ0
  have hDrδδ : D * r * (δ * δ) ≤ 3 * δ :=
    mul_le_mul hDr hδδ (mul_nonneg hδ0 hδ0) (by norm_num)
  have hF0 : 0 ≤ 1 / (Nat.fib H : ℝ) := by positivity
  calc (I1.card : ℝ) * (2 * ρV) + I2.card * (2 * ρV) + I3.card * (2 * ρH) + I3.card * (2 * ρH)
      ≤ (2 * (D * δ) + 1) * (2 * ρV) + (2 * (D * δ) + 1) * (2 * ρV) +
          (R + 2 * (D * δ) + 1) * (2 * ρH) + (R + 2 * (D * δ) + 1) * (2 * ρH) := by gcongr
    _ = 4 * (2 * (D * r * δ) + r) * (φ + 2 * δ) + 8 * δ * (R * r) + 16 * (D * r * (δ * δ)) +
          8 * δ * r := by rw [hρV, hρH]; ring
    _ ≤ 4 * (2 * (3 * δ) + r) * 4 + 8 * δ * 1 + 16 * (3 * δ) + 8 * δ * 1 := by
          gcongr
          linarith
    _ ≤ 160 * (δ + 1 / (Nat.fib H : ℝ)) := by linarith

/-- Paper: cllt:fibonacci-polygon. -/
theorem fibLocEdge_holds : FibLocEdge := by
  intro k U hUk δ hδ
  set H := k + U with hH
  set lo := k - U with hlo
  have hlo2 : 2 ≤ lo := by omega
  have hloH : lo ≤ H := by omega
  have hφ1 := Real.one_lt_goldenRatio
  have hφU : 1 ≤ φ ^ (2 * U) := one_le_pow₀ hφ1.le
  have hFpos : (0 : ℝ) < Nat.fib H := by exact_mod_cast Nat.fib_pos.2 (by omega)
  have hF0 : 0 ≤ 1 / (Nat.fib H : ℝ) := by positivity
  by_cases hδ1 : 1 < δ
  · calc _ ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono fun x hx => hx.1
      _ = 1 := by simp
      _ ≤ _ := by
          rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
          nlinarith
  push Not at hδ1
  obtain ⟨hfin, hcard⟩ := fib_words_count lo H hlo2
  set W := hfin.toFinset
  have hsub : {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ z ∈ fibEdgeSet lo H, ‖fibL H x - z‖ ≤ δ} ⊆
      ⋃ w ∈ W, {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ (n : Fin 2 → ℤ) (y : Fin 2 → ℝ),
        y ∈ frontier (fibPolygon w lo H) ∧ ‖fibL H x - (y + fibCastZ n)‖ ≤ δ} := by
    rintro x ⟨hx, z, ⟨w, n, y, hw, hy, rfl⟩, hd⟩
    exact Set.mem_biUnion (x := w) (by simpa [W] using hw) ⟨hx, n, y, hy, hd⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum fun w hw => fib_edge_word H lo hlo2 hloH w
    (by simpa [W] using hw) δ hδ hδ1).trans ?_
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hWc : (W.card : ℝ) ≤ 3 * φ ^ (2 * U) := by
    have h1 : W.card = {w | FibLegalOn w lo H}.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
    have h2 : (W.card : ℝ) ≤ Nat.fib (H - lo + 2) := by rw [h1]; exact_mod_cast hcard
    have h3 : (Nat.fib (H - lo + 2) : ℝ) ≤ φ ^ (H - lo + 2) := fib_le_phi_pow _
    have h4 : φ ^ (H - lo + 2) = φ ^ 2 * φ ^ (2 * U) := by
      rw [show H - lo + 2 = 2 + 2 * U by omega, pow_add]
    have h5 : φ ^ 2 ≤ 3 := by rw [Real.goldenRatio_sq]; linarith [Real.goldenRatio_lt_two]
    have h6 : 0 ≤ φ ^ (2 * U) := by positivity
    nlinarith
  have hpos : 0 ≤ 160 * (δ + 1 / (Nat.fib H : ℝ)) := by positivity
  calc (W.card : ℝ) * (160 * (δ + 1 / (Nat.fib H : ℝ)))
      ≤ 3 * φ ^ (2 * U) * (160 * (δ + 1 / (Nat.fib H : ℝ))) := by gcongr
    _ ≤ 10 ^ 6 * φ ^ (2 * U) * (δ + 1 / (Nat.fib H : ℝ)) := by
        have : 0 ≤ φ ^ (2 * U) * (δ + 1 / (Nat.fib H : ℝ)) := by positivity
        nlinarith

/-- Paper: cllt:fibonacci-localization (Lemma "Localization and margins"). -/
theorem fibLocalizationStatement_holds : FibLocalizationStatement :=
  ⟨fibLocB_holds, fibLocShift_holds, fibLocExterior_holds, fibLocEdge_holds, fibLocMarker_holds,
    fibLocMargin_holds⟩

end GelfondSarnak.LocalLaws
