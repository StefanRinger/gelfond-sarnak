import GelfondSarnak.PisotNumeration.COstMarkov
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.MeasureTheory.Function.Floor

/-!
# Squares under `L_h x` for Haar `x`

Paper: c:ostrowski-detection: "For Haar `x ∈ 𝕋`, a translated square of side `δ` has
`L_h x`-probability `δ² + O(δ/q_h)`." Here with the explicit error `δ/q_h`.

Proof: on `x = (σ + k)/q_h`, `k < q_h`, the second coordinate is `σ`; the first coordinates
`q_{h-1}(σ + k)/q_h` form, as `k` varies, a translate of the grid `q_h^{-1} ℤ` (coprimality),
which meets an interval of length `δ` in `δ q_h + O(1)` points (Hermite's identity).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

lemma cost_fract_lt_iff {δ : ℝ} (hδ1 : δ ≤ 1) (z : ℝ) :
    (∃ n : ℤ, z - n ∈ Set.Ico (0 : ℝ) δ) ↔ Int.fract z < δ := by
  constructor
  · rintro ⟨n, h1, h2⟩
    have : ⌊z⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [Int.fract, this]; exact h2
  · intro h; exact ⟨⌊z⌋, Int.fract_nonneg z, h⟩

/-- `1_{fract z < δ} = ⌊z⌋ - ⌊z - δ⌋` for `0 < δ ≤ 1`. -/
lemma cost_ind_floor {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (z : ℝ) :
    ((if Int.fract z < δ then 1 else 0 : ℕ) : ℤ) = ⌊z⌋ - ⌊z - δ⌋ := by
  have h1 := Int.floor_le z
  have h2 := Int.lt_floor_add_one z
  split_ifs with h
  · have : ⌊z - δ⌋ = ⌊z⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast; rw [Int.fract] at h; constructor <;> linarith
    push_cast; omega
  · push Not at h
    have : ⌊z - δ⌋ = ⌊z⌋ := by
      rw [Int.floor_eq_iff]; rw [Int.fract] at h; constructor <;> linarith
    push_cast; omega

/-- The grid count: `#{k < Q : fract(c + Pk/Q) < δ} = ⌊Qc⌋ - ⌊Q(c - δ)⌋` for coprime `P, Q`. -/
lemma cost_grid_count {Q P : ℕ} (hQ : 0 < Q) (hcop : Nat.Coprime P Q) (c : ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (((range Q).filter (fun k : ℕ => Int.fract (c + P * k / Q) < δ)).card : ℤ) =
      ⌊(Q : ℝ) * c⌋ - ⌊(Q : ℝ) * (c - δ)⌋ := by
  classical
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  -- the permutation `k ↦ P k mod Q` of `range Q`
  have hinj : Set.InjOn (fun k => P * k % Q) (range Q) := by
    intro k hk k' hk' he
    have hm : P * k ≡ P * k' [MOD Q] := he
    have := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hcop) hm
    have hk1 := mem_range.mp hk; have hk2 := mem_range.mp hk'
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2] at this
  have himg : (range Q).image (fun k => P * k % Q) = range Q := by
    refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨k, -, rfl⟩ := mem_image.mp hj; exact mem_range.mpr (Nat.mod_lt _ hQ)
    · rw [card_image_of_injOn hinj]
  have hsum : ∀ x : ℝ, ∑ k ∈ range Q, ⌊x + P * k / Q⌋ =
      ⌊(Q : ℝ) * x⌋ + ∑ k ∈ range Q, ((P * k / Q : ℕ) : ℤ) := by
    intro x
    have e1 : ∀ k : ℕ, ⌊x + P * k / Q⌋ = ⌊x + ((P * k % Q : ℕ) : ℝ) / Q⌋ + ((P * k / Q : ℕ) : ℤ) := by
      intro k
      have key : (P : ℝ) * k = ((P * k % Q : ℕ) : ℝ) + Q * ((P * k / Q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div (P * k) Q).symm
      have : x + (P : ℝ) * k / Q = x + ((P * k % Q : ℕ) : ℝ) / Q + (((P * k / Q : ℕ) : ℤ) : ℝ) := by
        rw [key, Int.cast_natCast]; field_simp; ring
      rw [this, Int.floor_add_intCast]
    rw [sum_congr rfl fun k _ => e1 k, sum_add_distrib]
    congr 1
    have := sum_image (f := fun j : ℕ => ⌊x + (j : ℝ) / Q⌋) hinj
    rw [himg] at this
    rw [← this, Int.sum_floor_add_div]
  have hcount : (((range Q).filter (fun k : ℕ => Int.fract (c + P * k / Q) < δ)).card : ℤ) =
      ∑ k ∈ range Q, (⌊c + P * k / Q⌋ - ⌊c - δ + P * k / Q⌋) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun k _ => ?_
    have := cost_ind_floor hδ0 hδ1 (c + P * k / Q)
    rw [show c + P * k / Q - δ = c - δ + P * k / Q by ring] at this
    rw [← this]; push_cast; rfl
  rw [hcount, sum_sub_distrib, hsum c, hsum (c - δ)]; ring

/-- The grid count lies within one of `δ Q`. -/
lemma cost_grid_count_bounds {Q P : ℕ} (hQ : 0 < Q) (hcop : Nat.Coprime P Q) (c : ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    δ * Q - 1 ≤ (((range Q).filter (fun k : ℕ => Int.fract (c + P * k / Q) < δ)).card : ℝ) ∧
    (((range Q).filter (fun k : ℕ => Int.fract (c + P * k / Q) < δ)).card : ℝ) ≤ δ * Q + 1 := by
  have h := cost_grid_count hQ hcop c hδ0 hδ1
  have h' : (((range Q).filter (fun k : ℕ => Int.fract (c + P * k / Q) < δ)).card : ℝ) =
      ((⌊(Q : ℝ) * c⌋ - ⌊(Q : ℝ) * (c - δ)⌋ : ℤ) : ℝ) := by exact_mod_cast h
  rw [h']; push_cast
  have a1 := Int.floor_le ((Q : ℝ) * c)
  have a2 := Int.lt_floor_add_one ((Q : ℝ) * c)
  have a3 := Int.floor_le ((Q : ℝ) * (c - δ))
  have a4 := Int.lt_floor_add_one ((Q : ℝ) * (c - δ))
  constructor <;> nlinarith

/-- Paper: c:ostrowski-detection. For Haar `x ∈ [0,1)`, `L_h x` lies in a translated square of
side `δ ≤ 1` with probability `δ² ± δ/q_h`. -/
theorem cost_square (hb : Bounded a A) (h : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (y : Fin 2 → ℝ) :
    |(volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n,
        x • lvec a h - castZ2 n - y ∈ Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) δ)}).toReal -
      δ ^ 2| ≤ 1 * δ / q a h := by
  classical
  have hQ : 0 < (q a h) := cost_q_pos hb h
  have hQR : (0 : ℝ) < (q a h) := by exact_mod_cast hQ
  have hcop : Nat.Coprime (qPrev a h) (q a h) :=
    Nat.isCoprime_iff_coprime.mp (cost_coprime_q_qPrev (a := a) h).symm
  set χ : ℝ → Prop := fun z => Int.fract z < δ
  -- the set in terms of fractional parts
  set E := {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n,
        x • lvec a h - castZ2 n - y ∈ Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) δ)}
  have hE : E = {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ χ ((qPrev a h) * x - y 0) ∧ χ ((q a h) * x - y 1)} := by
    ext x
    simp only [E, χ, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    rw [← cost_fract_lt_iff hδ1, ← cost_fract_lt_iff hδ1]
    constructor
    · rintro ⟨hx, n, hn⟩
      refine ⟨hx, ⟨n 0, ?_⟩, ⟨n 1, ?_⟩⟩
      · have := hn 0
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lvec, castZ2, Matrix.cons_val_zero,
          Set.mem_Ico] at this ⊢
        constructor <;> linarith [this.1, this.2]
      · have := hn 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lvec, castZ2, Matrix.cons_val_one,
          Matrix.cons_val_zero, Set.mem_Ico] at this ⊢
        constructor <;> linarith [this.1, this.2]
    · rintro ⟨hx, ⟨n0, h0⟩, ⟨n1, h1⟩⟩
      refine ⟨hx, ![n0, n1], Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lvec, castZ2, Matrix.cons_val_zero,
          Set.mem_Ico] at h0 ⊢
        constructor <;> linarith [h0.1, h0.2]
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lvec, castZ2, Matrix.cons_val_one,
          Matrix.cons_val_zero, Set.mem_Ico] at h1 ⊢
        constructor <;> linarith [h1.1, h1.2]
  have hmeasχ : ∀ f : ℝ → ℝ, Measurable f → MeasurableSet {x | χ (f x)} := fun f hf =>
    measurableSet_lt (measurable_fract.comp hf) measurable_const
  -- pieces
  set Ek : ℕ → Set ℝ := fun k => {x | x ∈ Set.Ico ((k : ℝ) / (q a h)) ((k + 1) / (q a h)) ∧
    χ ((qPrev a h) * x - y 0) ∧ χ ((q a h) * x - y 1)}
  have hEk_meas : ∀ k, MeasurableSet (Ek k) := fun k =>
    measurableSet_Ico.inter ((hmeasχ _ (by fun_prop)).inter (hmeasχ _ (by fun_prop)))
  have hEunion : E = ⋃ k ∈ range (q a h), Ek k := by
    rw [hE]; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, Set.mem_Ico, Ek]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, h0, h1⟩
      refine ⟨⌊(q a h) * x⌋₊, ?_, ⟨?_, ?_⟩, h0, h1⟩
      · have : (⌊((q a h) : ℝ) * x⌋₊ : ℝ) < (q a h) := lt_of_le_of_lt (Nat.floor_le (by positivity))
          (by nlinarith)
        exact_mod_cast this
      · rw [div_le_iff₀ hQR]; have := Nat.floor_le (show 0 ≤ ((q a h) : ℝ) * x by positivity); linarith
      · rw [lt_div_iff₀ hQR]; have := Nat.lt_floor_add_one (((q a h) : ℝ) * x); linarith
    · rintro ⟨k, hk, ⟨hx0, hx1⟩, h0, h1⟩
      have hkQ : (k : ℝ) + 1 ≤ (q a h) := by exact_mod_cast hk
      refine ⟨⟨le_trans (by positivity) hx0, lt_of_lt_of_le hx1 ?_⟩, h0, h1⟩
      rw [div_le_one hQR]; exact hkQ
  have hEdisj : (↑(range (q a h)) : Set ℕ).PairwiseDisjoint Ek := by
    intro k _ k' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨⟨h1, h2⟩, -⟩ ⟨⟨h1', h2'⟩, -⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hlt
      have : ((k : ℝ) + 1) / (q a h) ≤ (k' : ℝ) / (q a h) := div_le_div_of_nonneg_right this hQR.le
      linarith
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      have : ((k' : ℝ) + 1) / (q a h) ≤ (k : ℝ) / (q a h) := div_le_div_of_nonneg_right this hQR.le
      linarith
  -- rescaled pieces
  set Fk : ℕ → Set ℝ := fun k => {σ | σ ∈ Set.Ico (0 : ℝ) 1 ∧ χ (σ - y 1) ∧
    χ ((qPrev a h) * (σ + k) / (q a h) - y 0)}
  have hFk_meas : ∀ k, MeasurableSet (Fk k) := fun k =>
    measurableSet_Ico.inter ((hmeasχ _ (by fun_prop)).inter (hmeasχ _ (by fun_prop)))
  have hFk : ∀ k, volume (Fk k) = ENNReal.ofReal (q a h) * volume (Ek k) := by
    intro k
    have hpre : Fk k = (fun σ => σ + (k : ℝ)) ⁻¹' ((fun x => ((q a h) : ℝ)⁻¹ * x) ⁻¹' (Ek k)) := by
      ext σ
      simp only [Fk, Ek, χ, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ico]
      have e1 : ((q a h) : ℝ) * (((q a h) : ℝ)⁻¹ * (σ + k)) - y 1 = (σ - y 1) + (k : ℕ) := by
        field_simp; ring
      have e2 : ((qPrev a h) : ℝ) * (((q a h) : ℝ)⁻¹ * (σ + k)) - y 0 = (qPrev a h) * (σ + k) / (q a h) - y 0 := by
        field_simp
      rw [e1, e2, Int.fract_add_natCast]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨⟨?_, ?_⟩, h4, h3⟩
        · rw [div_le_iff₀ hQR]; field_simp; linarith
        · rw [lt_div_iff₀ hQR]; field_simp; linarith
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨⟨?_, ?_⟩, h4, h3⟩
        · rw [div_le_iff₀ hQR] at h1; field_simp at h1; linarith
        · rw [lt_div_iff₀ hQR] at h2; field_simp at h2; linarith
    rw [hpre, measure_preimage_add_right, Real.volume_preimage_mul_left (by positivity),
      inv_inv, abs_of_pos hQR]
  -- the good set of the second coordinate
  set G := {σ : ℝ | σ ∈ Set.Ico (0 : ℝ) 1 ∧ χ (σ - y 1)}
  have hG_meas : MeasurableSet G := measurableSet_Ico.inter (hmeasχ _ (by fun_prop))
  have hG : volume G = ENNReal.ofReal δ := by
    have : G = {σ : ℝ | σ ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ n : ℤ, σ - y 1 - n ∈ Set.Ico 0 δ} := by
      ext σ; simp only [G, χ, Set.mem_ofPred_eq, cost_fract_lt_iff hδ1]
    rw [this, cost_periodic_Ico_volume _ _ _ hδ0.le (by linarith), sub_zero]
  -- pointwise count
  have hpt : ∀ σ, ∑ k ∈ range (q a h), (Fk k).indicator (1 : ℝ → ENNReal) σ =
      G.indicator (fun σ => ((((range (q a h)).filter (fun k : ℕ =>
        Int.fract (((qPrev a h) * σ / (q a h) - y 0) + (qPrev a h) * k / (q a h)) < δ)).card : ℕ) : ENNReal)) σ := by
    intro σ
    by_cases hσ : σ ∈ G
    · rw [Set.indicator_of_mem hσ, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun k _ => ?_
      have e : (qPrev a h) * σ / (q a h) - y 0 + (qPrev a h) * k / (q a h) = (qPrev a h) * (σ + k) / (q a h) - y 0 := by ring
      rw [e]
      by_cases hk : χ ((qPrev a h) * (σ + k) / (q a h) - y 0)
      · rw [Set.indicator_of_mem (show σ ∈ Fk k from ⟨hσ.1, hσ.2, hk⟩)]; simp only [χ] at hk; simp [hk]
      · rw [Set.indicator_of_notMem (fun h => hk h.2.2)]; simp only [χ] at hk; simp [hk]
    · rw [Set.indicator_of_notMem hσ]
      exact sum_eq_zero fun k _ => Set.indicator_of_notMem (fun h => hσ ⟨h.1, h.2.1⟩) _
  have hsumF : ∑ k ∈ range (q a h), volume (Fk k) =
      ∫⁻ σ, G.indicator (fun σ => ((((range (q a h)).filter (fun k : ℕ =>
        Int.fract (((qPrev a h) * σ / (q a h) - y 0) + (qPrev a h) * k / (q a h)) < δ)).card : ℕ) : ENNReal)) σ := by
    have h1 : ∀ k, volume (Fk k) = ∫⁻ σ, (Fk k).indicator 1 σ :=
      fun k => (lintegral_indicator_one (hFk_meas k)).symm
    rw [sum_congr rfl fun k _ => h1 k,
      ← lintegral_finsetSum _ fun k _ => (measurable_one.indicator (hFk_meas k))]
    exact lintegral_congr fun σ => hpt σ
  have hup : ∑ k ∈ range (q a h), volume (Fk k) ≤ ENNReal.ofReal (δ * (q a h) + 1) * ENNReal.ofReal δ := by
    rw [hsumF, ← hG, ← lintegral_indicator_const hG_meas]
    refine lintegral_mono fun σ => ?_
    by_cases hσ : σ ∈ G
    · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hσ]
      have := (cost_grid_count_bounds hQ hcop ((qPrev a h) * σ / (q a h) - y 0) hδ0 hδ1).2
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal this
    · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem hσ]
  have hlow : ENNReal.ofReal (δ * (q a h) - 1) * ENNReal.ofReal δ ≤ ∑ k ∈ range (q a h), volume (Fk k) := by
    rw [hsumF, ← hG, ← lintegral_indicator_const hG_meas]
    refine lintegral_mono fun σ => ?_
    by_cases hσ : σ ∈ G
    · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hσ]
      have := (cost_grid_count_bounds hQ hcop ((qPrev a h) * σ / (q a h) - y 0) hδ0 hδ1).1
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal this
    · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem hσ]
  -- assemble
  have hvolE : ENNReal.ofReal (q a h) * volume E = ∑ k ∈ range (q a h), volume (Fk k) := by
    rw [hEunion, measure_biUnion_finset hEdisj fun k _ => hEk_meas k, mul_sum]
    exact sum_congr rfl fun k _ => (hFk k).symm
  have hEfin : volume E ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := volume (Set.Ico (0 : ℝ) 1)) (by simp) (measure_mono ?_)
    intro x hx; exact hx.1
  set v := (volume E).toReal
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hQv : (ENNReal.ofReal (q a h) * volume E).toReal = (q a h) * v := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hQR.le]
  have hup' : (q a h) * v ≤ (δ * (q a h) + 1) * δ := by
    rw [← hQv, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (δ * (q a h) + 1) * δ)]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
    rw [hvolE, ENNReal.ofReal_mul (by positivity)]; exact hup
  have hlow' : (δ * (q a h) - 1) * δ ≤ (q a h) * v := by
    rcases le_or_gt (δ * (q a h) - 1) 0 with h0 | h0
    · nlinarith
    · rw [← hQv, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (δ * (q a h) - 1) * δ)]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEfin) ?_
      rw [hvolE, ENNReal.ofReal_mul h0.le]; exact hlow
  have hl : δ ^ 2 - 1 * δ / (q a h) ≤ v := by
    rw [show δ ^ 2 - 1 * δ / (q a h) = ((δ * (q a h) - 1) * δ) / (q a h) by field_simp,
      div_le_iff₀ hQR]
    linarith
  have hu : v ≤ δ ^ 2 + 1 * δ / (q a h) := by
    rw [show δ ^ 2 + 1 * δ / (q a h) = ((δ * (q a h) + 1) * δ) / (q a h) by field_simp,
      le_div_iff₀ hQR]
    linarith
  rw [abs_le]; constructor <;> linarith

end GelfondSarnak.PisotNumeration.COst
