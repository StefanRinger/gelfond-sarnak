import GelfondSarnak.PisotNumeration.COstCell

/-!
# Ostrowski two-torus cells: perimeter, diameter, number of cells

Paper: c:ostrowski-detection ("uniformly bounded perimeter and diameter, and there are
`O(q_h/q_a)` of them").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory

variable {a : ℕ → ℕ} {A : ℕ}

lemma cost_lowerCount_le (hb : Bounded a A) (lo M : ℕ) : lowerCount a lo M ≤ q a lo := by
  unfold lowerCount; split_ifs
  · exact cost_qPrev_le hb lo
  · exact le_rfl

lemma cost_qPrev_le_lowerCount (hb : Bounded a A) (lo M : ℕ) : qPrev a lo ≤ lowerCount a lo M := by
  unfold lowerCount; split_ifs
  · exact le_rfl
  · exact cost_qPrev_le hb lo

lemma cost_J_len_real (hb : Bounded a A) (h c : ℕ) :
    Jright a h c - Jleft a h c ≤ 2 / (q a h : ℝ) := by
  rw [cost_Jright_sub_Jleft]
  have h1 := cost_tPrev_le hb h
  have h2 := cost_t_le_inv_q hb h
  have h3 := cost_t_pos hb h
  have : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have : (2 : ℝ) / q a h = 1 / q a h + 1 / q a h := by ring
  nlinarith

lemma cost_topWords_eq (lo h : ℕ) :
    topWords a lo h = ↑((range (q a h)).image (topVal a lo h)) := by
  ext M
  simp only [topWords, coe_image, coe_range, Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

/-- Paper: c:ostrowski-detection. Perimeter, diameter and number of the two-torus cells. -/
theorem cost_cell_shape (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hloh : lo < h) :
    (∀ M ∈ topWords a lo h,
      2 * ((lowerCount a lo M : ℝ) * ‖bvec a h‖ +
          (volume (J a h (cflag a h M))).toReal * ‖lvec a h‖) ≤ (A + 7 : ℝ) ∧
      ∀ y ∈ torusCell a lo h M, ∀ y' ∈ torusCell a lo h M, ‖y - y'‖ ≤ (A + 7 : ℝ)) ∧
    ((topWords a lo h).ncard : ℝ) ≤ (A + 7 : ℝ) * q a h / q a lo := by
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hqh := cost_q_pos_real hb h
  have hqlo := cost_q_pos_real hb lo
  have hqloh : (q a lo : ℝ) ≤ q a h := by exact_mod_cast cost_q_mono hb hloh.le
  have hbn := cost_norm_bvec_le hb h
  have hln := cost_norm_lvec_le hb h
  have hbn0 : 0 ≤ ‖bvec a h‖ := norm_nonneg _
  refine ⟨fun M hM => ⟨?_, ?_⟩, ?_⟩
  · have hR : (lowerCount a lo M : ℝ) ≤ q a h := by
      exact_mod_cast (cost_lowerCount_le hb lo M).trans (cost_q_mono hb hloh.le)
    have hJ := (cost_J_length hb h M).2
    have hJ0 : 0 ≤ (volume (J a h (cflag a h M))).toReal := ENNReal.toReal_nonneg
    have h1 : (lowerCount a lo M : ℝ) * ‖bvec a h‖ ≤ 1 := by
      calc (lowerCount a lo M : ℝ) * ‖bvec a h‖ ≤ q a h * (1 / q a h) := by gcongr
        _ = 1 := by field_simp
    have h2 : (volume (J a h (cflag a h M))).toReal * ‖lvec a h‖ ≤ 2 := by
      calc (volume (J a h (cflag a h M))).toReal * ‖lvec a h‖ ≤ (2 / q a h) * q a h := by
            gcongr
        _ = 2 := by field_simp
    linarith
  · rintro y ⟨v, u, hv1, hv2, hu, rfl⟩ y' ⟨v', u', hv1', hv2', hu', rfl⟩
    have hR : (lowerCount a lo M : ℝ) ≤ q a h := by
      exact_mod_cast (cost_lowerCount_le hb lo M).trans (cost_q_mono hb hloh.le)
    have hJl := cost_J_len_real hb h (cflag a h M)
    have hvv : |v - v'| ≤ lowerCount a lo M := by rw [abs_le]; constructor <;> linarith
    have huu : |u - u'| ≤ 2 / q a h := by
      obtain ⟨h1, h2⟩ := hu; obtain ⟨h1', h2'⟩ := hu'
      rw [abs_le]; constructor <;> linarith
    have : v • bvec a h + u • lvec a h - (v' • bvec a h + u' • lvec a h) =
        (v - v') • bvec a h + (u - u') • lvec a h := by
      rw [sub_smul, sub_smul]; abel
    rw [this]
    calc ‖(v - v') • bvec a h + (u - u') • lvec a h‖ ≤ |v - v'| * ‖bvec a h‖ + |u - u'| * ‖lvec a h‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ q a h * (1 / q a h) + (2 / q a h) * q a h := by
          gcongr
          exact hvv.trans hR
      _ = 3 := by field_simp; ring
      _ ≤ A + 7 := by linarith
  · -- counting: `#words · q_{lo-1} ≤ q_h`
    classical
    set T := (range (q a h)).image (topVal a lo h)
    rw [cost_topWords_eq, Set.ncard_coe_finset]
    have hmemT : ∀ M ∈ T, M ∈ topWords a lo h := by
      intro M hM; rw [cost_topWords_eq]; exact hM
    have hcard : T.card * qPrev a lo ≤ q a h := by
      rw [← card_range (qPrev a lo), ← card_product, ← card_range (q a h)]
      refine card_le_card_of_injOn (fun p => p.1 + p.2) ?_ ?_
      · intro p hp
        obtain ⟨hM, hw⟩ := mem_product.mp hp
        have hw' : p.2 < lowerCount a lo p.1 :=
          lt_of_lt_of_le (mem_range.mp hw) (cost_qPrev_le_lowerCount hb lo p.1)
        exact mem_coe.mpr (mem_range.mpr (cost_concat hb hlo hloh (hmemT _ hM) hw').1)
      · intro p hp p' hp' he
        simp only at he
        obtain ⟨hM, hw⟩ := mem_product.mp hp
        obtain ⟨hM', hw'⟩ := mem_product.mp hp'
        have hw1 : p.2 < lowerCount a lo p.1 :=
          lt_of_lt_of_le (mem_range.mp hw) (cost_qPrev_le_lowerCount hb lo p.1)
        have hw1' : p'.2 < lowerCount a lo p'.1 :=
          lt_of_lt_of_le (mem_range.mp hw') (cost_qPrev_le_lowerCount hb lo p'.1)
        have hd := (cost_concat hb hlo hloh (hmemT _ hM) hw1).2
        have hd' := (cost_concat hb hlo hloh (hmemT _ hM') hw1').2
        obtain ⟨_, hq1, hz1⟩ := cost_topWords_self hb (hmemT _ hM)
        obtain ⟨_, hq2, hz2⟩ := cost_topWords_self hb (hmemT _ hM')
        have hdig : (fun j => digit a j p.1) = fun j => digit a j p'.1 := by
          funext j
          by_cases hj : lo ≤ j ∧ j < h
          · have a1 := hd j; have a2 := hd' j
            rw [ite_eq_right (by omega)] at a1 a2
            rw [← a1, ← a2, he]
          · rw [hz1 j (by omega), hz2 j (by omega)]
        have hMM : p.1 = p'.1 := by
          rw [← cost_value_digit hb hq1, ← cost_value_digit hb hq2, hdig]
        exact Prod.ext hMM (by omega)
    obtain ⟨i, rfl⟩ : ∃ i, lo = i + 1 := ⟨lo - 1, by omega⟩
    have hqi := cost_q_pos_real hb i
    have hstep : (q a (i + 1) : ℝ) ≤ (A + 1) * q a i := by exact_mod_cast cost_q_succ_le hb i
    have hcR : (T.card : ℝ) * q a i ≤ q a h := by
      have := hcard; simp only [qPrev_succ] at this; exact_mod_cast this
    rw [le_div_iff₀ hqlo]
    have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    calc (T.card : ℝ) * q a (i + 1) ≤ T.card * ((A + 1) * q a i) := by gcongr
      _ = (A + 1) * (T.card * q a i) := by ring
      _ ≤ (A + 1) * q a h := by gcongr
      _ ≤ (A + 7) * q a h := by gcongr; linarith

end GelfondSarnak.PisotNumeration.COst
