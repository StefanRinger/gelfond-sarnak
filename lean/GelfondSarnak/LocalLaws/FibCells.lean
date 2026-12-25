import GelfondSarnak.LocalLaws.FibPolygon

/-!
# Exact Fibonacci geometry: shape of the cells, and the full lemma

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-cells`:
* `fibCellsShape_holds : FibCellsShape` (at most `F_{h-a+2} ≤ 8 φ^{h-a}` cells, lifts of norm at
  most `4`, frontier the union of the four edges of the parallelogram, each of length at most
  `8`);
* `fibCellsStatement_holds : FibCellsStatement`, the conjunction of all parts.

The cell is the image of the box `[M, M+R) × [b, 1)` under the linear equivalence
`fibGEquiv h` (inverse of `y ↦ (λ₁(y), λ₂(y))`), so its frontier is the image of the frontier
of the box.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ### The inverse coordinate map -/

/-- `G(s, u) = s p_h(1) - u φ^{-h} e_h`, the inverse of `y ↦ (λ₁(y), λ₂(y))`. -/
def fibGMap (h : ℕ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := z 0 • fibP h 1 + ((-z 1) * φ ^ (-(h : ℤ))) • fibE h
  map_add' z z' := by
    simp only [Pi.add_apply, neg_add, add_mul, add_smul]; abel
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    congr 2; ring

lemma fibGMap_lam (h : ℕ) (z : Fin 2 → ℝ) :
    fibLam1 h (fibGMap h z) = z 0 ∧ fibLam2 (fibGMap h z) = z 1 := by
  have := fib_lam_param h (z 0) (-z 1)
  rw [neg_neg] at this
  exact this

/-- The coordinate change as a linear equivalence (`fibGMap` with inverse `fibLamMap`). -/
def fibGEquiv (h : ℕ) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.ofLinearMap (fibGMap h) (fibLamMap h)
    (LinearMap.ext fun y => by
      change fibGMap h (fibLamMap h y) = y
      have e := fib_reconstruct h y
      rw [(fibLamMap_apply h y).1.symm, (fibLamMap_apply h y).2.symm] at e
      exact e.symm)
    (LinearMap.ext fun z => by
      change fibLamMap h (fibGMap h z) = z
      funext i; fin_cases i
      · exact ((fibLamMap_apply h _).1).trans (fibGMap_lam h z).1
      · exact ((fibLamMap_apply h _).2).trans (fibGMap_lam h z).2)

lemma fibGEquiv_apply (h : ℕ) (z : Fin 2 → ℝ) : fibGEquiv h z = fibGMap h z := rfl

lemma fibGEquiv_symm_apply (h : ℕ) (y : Fin 2 → ℝ) : (fibGEquiv h).symm y = fibLamMap h y := rfl

/-- The box of a word in adapted coordinates. -/
def fibBox (w : ℕ → ℕ) (a h : ℕ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun i => Set.Ico (![(fibWordVal w a h : ℝ), fibPolyB w h] i)
    (![(fibWordVal w a h : ℝ) + fibPolyR w a, 1] i)

lemma fib_polygon_eq_image (w : ℕ → ℕ) (a h : ℕ) :
    fibPolygon w a h = fibGEquiv h '' fibBox w a h := by
  rw [LinearEquiv.image_eq_preimage_symm]
  ext y
  change y ∈ fibPolygon w a h ↔ fibLamMap h y ∈ fibBox w a h
  simp only [fibBox, Set.mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Ico, (fibLamMap_apply h y).1,
    (fibLamMap_apply h y).2]
  unfold fibPolygon fibLam1 fibLam2
  simp only [Set.mem_ofPred_eq, and_assoc]

/-! ### Elementary facts on the blocks -/

lemma fibPolyR_pos (w : ℕ → ℕ) (a : ℕ) (ha : 2 ≤ a) (hwa : w a ≤ 1) : 0 < fibPolyR w a := by
  unfold fibPolyR; exact Nat.fib_pos.2 (by omega)

lemma fib_block_le (a h : ℕ) (w : ℕ → ℕ) (ha : 2 ≤ a) (hah : a < h) (hw : FibLegalOn w a h) :
    fibWordVal w a h + fibPolyR w a ≤ Nat.fib h := by
  have hR := fibPolyR_pos w a ha (hw.1 a)
  have := (fib_digits_of_block a h w ha hah hw (fibWordVal w a h + fibPolyR w a - 1)
    (by omega) (by omega)).1
  omega

lemma fibPolyB_bounds (w : ℕ → ℕ) (h : ℕ) : -φ ≤ fibPolyB w h ∧ fibPolyB w h < 1 := by
  unfold fibPolyB
  have h1 := fib_r_lt_one; have h2 := fib_r_pos; have h3 := Real.one_lt_goldenRatio
  split_ifs <;> constructor <;> linarith

/-- `‖G z‖ ≤ 4` on `[0, F_h] × [-φ, 1]`. -/
lemma fibGMap_norm_le (h : ℕ) (z : Fin 2 → ℝ) (h0 : 0 ≤ z 0) (h1 : z 0 ≤ Nat.fib h)
    (h2 : -φ ≤ z 1) (h3 : z 1 ≤ 1) : ‖fibGMap h z‖ ≤ 4 := by
  have hr0 := fib_r_pos
  have hφ2 : φ ≤ 2 := Real.goldenRatio_lt_two.le
  have hφ1 := Real.one_lt_goldenRatio
  have hz1 : |z 1| ≤ φ := abs_le.2 ⟨by linarith, by linarith⟩
  have hF : (Nat.fib h : ℝ) * φ⁻¹ ^ h ≤ 1 := by
    calc (Nat.fib h : ℝ) * φ⁻¹ ^ h ≤ φ ^ h * φ⁻¹ ^ h :=
          mul_le_mul_of_nonneg_right (fib_le_phi_pow h) (by positivity)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow]
  have hF1 : (Nat.fib (h + 1) : ℝ) * φ⁻¹ ^ h ≤ φ := by
    calc (Nat.fib (h + 1) : ℝ) * φ⁻¹ ^ h ≤ φ ^ (h + 1) * φ⁻¹ ^ h :=
          mul_le_mul_of_nonneg_right (fib_le_phi_pow (h + 1)) (by positivity)
      _ = φ := by
        rw [pow_succ, mul_comm (φ ^ h), mul_assoc, ← mul_pow,
          mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow, mul_one]
  have hz0 : |z 0| ≤ Nat.fib h := abs_le.2 ⟨by linarith, h1⟩
  have hp1 : φ⁻¹ ^ (h + 1) ≤ φ⁻¹ ^ h := pow_le_pow_of_le_one hr0.le fib_r_lt_one.le (by omega)
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i
  · simp only [fibGMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.zero_eta, Pi.add_apply,
      Pi.smul_apply, fibP, fibE, Matrix.cons_val_zero, smul_eq_mul, fib_zpow_neg_nat,
      Real.norm_eq_abs, mul_one]
    calc |z 0 * φ⁻¹ ^ h + -z 1 * φ⁻¹ ^ h * Nat.fib h|
        ≤ |z 0| * φ⁻¹ ^ h + |z 1| * (Nat.fib h * φ⁻¹ ^ h) := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < φ⁻¹ ^ h),
            Nat.abs_cast]; ring
      _ ≤ Nat.fib h * φ⁻¹ ^ h + φ * 1 := by
          gcongr
      _ ≤ 4 := by linarith
  · simp only [fibGMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.mk_one, Pi.add_apply,
      Pi.smul_apply, fibP, fibE, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      fib_zpow_neg_nat, fib_zpow_neg_nat_sub_one, Real.norm_eq_abs, mul_one]
    calc |z 0 * φ⁻¹ ^ (h + 1) + -z 1 * φ⁻¹ ^ h * -(Nat.fib (h + 1) : ℝ)|
        ≤ |z 0| * φ⁻¹ ^ (h + 1) + |z 1| * (Nat.fib (h + 1) * φ⁻¹ ^ h) := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_neg,
            abs_of_pos (by positivity : (0 : ℝ) < φ⁻¹ ^ h),
            abs_of_pos (by positivity : (0 : ℝ) < φ⁻¹ ^ (h + 1)), Nat.abs_cast]; ring
      _ ≤ Nat.fib h * φ⁻¹ ^ h + φ * φ := by
          gcongr
      _ ≤ 4 := by
          have : φ * φ = φ + 1 := by rw [← sq]; exact Real.goldenRatio_sq
          linarith

/-! ### Frontiers -/

lemma fib_seg_vert (s u1 u2 : ℝ) (hu : u1 ≤ u2) :
    segment ℝ (![s, u1] : Fin 2 → ℝ) ![s, u2] = {z | z 0 = s ∧ u1 ≤ z 1 ∧ z 1 ≤ u2} := by
  rw [segment_eq_image']
  ext z
  simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, sub_self, mul_zero, add_zero]
    refine ⟨trivial, by nlinarith, by nlinarith⟩
  · rintro ⟨hz0, hz1, hz2⟩
    rcases eq_or_lt_of_le hu with heq | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      funext i; fin_cases i
      · simp [hz0]
      · simp only [zero_smul, add_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
    · refine ⟨(z 1 - u1) / (u2 - u1), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      funext i; fin_cases i
      · simp [hz0]
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul]
        field_simp; ring

lemma fib_seg_horiz (s1 s2 u : ℝ) (hs : s1 ≤ s2) :
    segment ℝ (![s1, u] : Fin 2 → ℝ) ![s2, u] = {z | z 1 = u ∧ s1 ≤ z 0 ∧ z 0 ≤ s2} := by
  rw [segment_eq_image']
  ext z
  simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, sub_self, mul_zero, add_zero]
    refine ⟨trivial, by nlinarith, by nlinarith⟩
  · rintro ⟨hz0, hz1, hz2⟩
    rcases eq_or_lt_of_le hs with heq | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      funext i; fin_cases i
      · simp only [zero_smul, add_zero, Fin.zero_eta, Matrix.cons_val_zero]; linarith
      · simp [hz0]
    · refine ⟨(z 0 - s1) / (s2 - s1), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      funext i; fin_cases i
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Fin.zero_eta, Matrix.cons_val_zero,
          smul_eq_mul]
        field_simp; ring
      · simp [hz0]

lemma fib_box_frontier (M M' b b' : ℝ) (hM : M < M') (hb : b < b') :
    frontier (Set.univ.pi fun i => Set.Ico (![M, b] i) (![M', b'] i)) =
      segment ℝ ![M, b] ![M, b'] ∪ segment ℝ ![M', b] ![M', b'] ∪
        segment ℝ ![M, b] ![M', b] ∪ segment ℝ ![M, b'] ![M', b'] := by
  have hne : ∀ i : Fin 2, (![M, b] : Fin 2 → ℝ) i ≠ ![M', b'] i := fun i => by
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact hM.ne
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact hb.ne
  rw [frontier, closure_pi_set, interior_pi_set Set.finite_univ]
  simp only [closure_Ico (hne _), interior_Ico]
  rw [fib_seg_vert M b b' hb.le, fib_seg_vert M' b b' hb.le, fib_seg_horiz M M' b hM.le,
    fib_seg_horiz M M' b' hM.le]
  ext z
  simp only [Set.mem_sdiff, Set.mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc, Set.mem_Ioo, Set.mem_union,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, hno⟩
    by_contra hc
    apply hno
    refine ⟨⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩, lt_of_le_of_ne h3 ?_,
      lt_of_le_of_ne h4 ?_⟩
    · intro e; exact hc (Or.inl (Or.inl (Or.inl ⟨e.symm, h3, h4⟩)))
    · intro e; exact hc (Or.inl (Or.inl (Or.inr ⟨e, h3, h4⟩)))
    · intro e; exact hc (Or.inl (Or.inr ⟨e.symm, h1, h2⟩))
    · intro e; exact hc (Or.inr ⟨e, h1, h2⟩)
  · rintro (((⟨e, h3, h4⟩ | ⟨e, h3, h4⟩) | ⟨e, h1, h2⟩) | ⟨e, h1, h2⟩)
    · refine ⟨⟨⟨e.ge, by linarith⟩, h3, h4⟩, fun ⟨⟨a1, _⟩, _⟩ => by linarith⟩
    · refine ⟨⟨⟨by linarith, e.le⟩, h3, h4⟩, fun ⟨⟨_, a2⟩, _⟩ => by linarith⟩
    · refine ⟨⟨⟨h1, h2⟩, e.ge, by linarith⟩, fun ⟨_, a1, _⟩ => by linarith⟩
    · refine ⟨⟨⟨h1, h2⟩, by linarith, e.le⟩, fun ⟨_, _, a2⟩ => by linarith⟩

/-! ### Counting the words -/

/-- The word `w` on `[a, h)` shifted to `[2, h - a + 2)`. -/
def fibShiftWord (a : ℕ) (w : ℕ → ℕ) : ℕ → ℕ := fun i => if 2 ≤ i then w (i + a - 2) else 0

lemma fibShiftWord_legal (a h : ℕ) (w : ℕ → ℕ) (ha : 2 ≤ a) (hw : FibLegalOn w a h) :
    FibLegalOn (fibShiftWord a w) 2 (h - a + 2) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · unfold fibShiftWord; split_ifs
    · exact hw.1 _
    · omega
  · unfold fibShiftWord
    by_cases h2 : 2 ≤ i
    · simp only [h2, show 2 ≤ i + 1 by omega, ↓reduceIte, show i + 1 + a - 2 = i + a - 2 + 1 by omega]
      exact hw.2.1 _
    · simp only [h2, ↓reduceIte]; omega
  · unfold fibShiftWord
    rcases hi with hi | hi
    · simp only [show ¬ 2 ≤ i by omega, ↓reduceIte]
    · simp only [show 2 ≤ i by omega, ↓reduceIte]; exact hw.2.2 _ (Or.inr (by omega))

lemma fibShiftWord_injOn (a h : ℕ) (ha : 2 ≤ a) :
    Set.InjOn (fibShiftWord a) {w | FibLegalOn w a h} := by
  intro w hw w' hw' he
  funext i
  by_cases hi : a ≤ i
  · have := congrFun he (i - a + 2)
    unfold fibShiftWord at this
    simp only [show 2 ≤ i - a + 2 by omega, ↓reduceIte, show i - a + 2 + a - 2 = i by omega] at this
    exact this
  · rw [hw.2.2 i (Or.inl (by omega)), hw'.2.2 i (Or.inl (by omega))]

lemma fib_words_count (a h : ℕ) (ha : 2 ≤ a) :
    {w | FibLegalOn w a h}.Finite ∧ {w | FibLegalOn w a h}.ncard ≤ Nat.fib (h - a + 2) := by
  have hB := (fibCellsWords_holds.2.2.2.2.2 (h - a + 2) (by omega)).1
  set f : (ℕ → ℕ) → ℕ := fun w => fibWordVal (fibShiftWord a w) 2 (h - a + 2) with hf
  have hmaps : Set.MapsTo f {w | FibLegalOn w a h} (↑(range (Nat.fib (h - a + 2)))) := by
    intro w hw
    have := hB.mapsTo (fibShiftWord_legal a h w ha hw)
    simp only [Set.mem_Iio] at this
    simp only [coe_range, Set.mem_Iio, hf]; exact this
  have hinj : Set.InjOn f {w | FibLegalOn w a h} := by
    intro w hw w' hw' he
    exact fibShiftWord_injOn a h ha hw hw'
      (hB.injOn (fibShiftWord_legal a h w ha hw) (fibShiftWord_legal a h w' ha hw') he)
  refine ⟨Set.Finite.of_injOn hmaps hinj (Finset.finite_toSet _), ?_⟩
  have := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, card_range] at this

/-! ### Lemma cllt:fibonacci-cells, shape -/

/-- Paper: cllt:fibonacci-cells, `O(φ^{h-a})` cells, bounded lifts, four bounded edges. -/
theorem fibCellsShape_holds : FibCellsShape := by
  refine ⟨8, by norm_num, fun a h ha hah => ?_⟩
  obtain ⟨hfin, hcard⟩ := fib_words_count a h ha
  refine ⟨hfin, ?_, fun w hw => ?_⟩
  · have h1 : (Nat.fib (h - a + 2) : ℝ) ≤ φ ^ (h - a + 2) := fib_le_phi_pow _
    have h2 : φ ^ (h - a + 2) = φ ^ 2 * φ ^ (h - a) := by rw [pow_add, mul_comm]
    have h3 : φ ^ 2 ≤ 8 := by rw [Real.goldenRatio_sq]; linarith [Real.goldenRatio_lt_two]
    have h4 : 0 ≤ φ ^ (h - a) := by positivity
    have h5 : (({w | FibLegalOn w a h}.ncard : ℕ) : ℝ) ≤ Nat.fib (h - a + 2) := by
      exact_mod_cast hcard
    nlinarith
  · have hR : (0 : ℝ) < (fibPolyR w a : ℝ) := by exact_mod_cast fibPolyR_pos w a ha (hw.1 a)
    have hMR : (fibWordVal w a h : ℝ) + fibPolyR w a ≤ Nat.fib h := by
      exact_mod_cast fib_block_le a h w ha hah hw
    set M : ℝ := (fibWordVal w a h : ℝ)
    set R : ℝ := (fibPolyR w a : ℝ)
    set b := fibPolyB w h
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    obtain ⟨hb1, hb2⟩ := fibPolyB_bounds w h
    -- points of the closed box have bounded images
    have hG : ∀ z : Fin 2 → ℝ, M ≤ z 0 → z 0 ≤ M + R → b ≤ z 1 → z 1 ≤ 1 →
        ‖fibGEquiv h z‖ ≤ 4 := fun z h1 h2 h3 h4 =>
      fibGMap_norm_le h z (by linarith) (by linarith) (by linarith) h4
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [fib_polygon_eq_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simp only [fibBox, Set.mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Ico] at hz
      have := hG z hz.1.1 hz.1.2.le hz.2.1 hz.2.2.le
      linarith
    · set G := fibGEquiv h
      set c00 : Fin 2 → ℝ := ![M, b]; set c01 : Fin 2 → ℝ := ![M, 1]
      set c10 : Fin 2 → ℝ := ![M + R, b]; set c11 : Fin 2 → ℝ := ![M + R, 1]
      have hc : ∀ s u : ℝ, M ≤ s → s ≤ M + R → b ≤ u → u ≤ 1 → ‖G ![s, u]‖ ≤ 4 :=
        fun s u h1 h2 h3 h4 => hG _ (by simpa using h1) (by simpa using h2) (by simpa using h3)
          (by simpa using h4)
      refine ⟨![(G c00, G c01), (G c10, G c11), (G c00, G c10), (G c01, G c11)], ?_, ?_⟩
      · have hfr := fib_box_frontier M (M + R) b 1 (by linarith) hb2
        rw [fib_polygon_eq_image]
        set e := G.toContinuousLinearEquiv.toHomeomorph
        have hcoe : (⇑e : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = ⇑G := rfl
        rw [← hcoe, ← e.image_frontier, hcoe]
        change G '' frontier (Set.univ.pi fun i => Set.Ico (![M, b] i) (![M + R, 1] i)) = _
        rw [hfr]
        simp only [Set.image_union]
        have hseg : ∀ p q : Fin 2 → ℝ, G '' segment ℝ p q = segment ℝ (G p) (G q) :=
          fun p q => image_segment ℝ G.toLinearMap.toAffineMap p q
        rw [hseg, hseg, hseg, hseg]
        ext y
        simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]
        tauto
      · intro k
        have h00 := hc M b le_rfl (by linarith) le_rfl hb2.le
        have h01 := hc M 1 le_rfl (by linarith) hb2.le le_rfl
        have h10 := hc (M + R) b (by linarith) le_rfl le_rfl hb2.le
        have h11 := hc (M + R) 1 (by linarith) le_rfl hb2.le le_rfl
        have key : ∀ p q : Fin 2 → ℝ, ‖p‖ ≤ 4 → ‖q‖ ≤ 4 → ‖p - q‖ ≤ 8 := fun p q hp hq =>
          (norm_sub_le p q).trans (by linarith)
        fin_cases k
        · exact key _ _ h00 h01
        · exact key _ _ h10 h11
        · exact key _ _ h00 h10
        · exact key _ _ h01 h11

/-- Paper: cllt:fibonacci-cells (Lemma "Exact Fibonacci geometry"). -/
theorem fibCellsStatement_holds : FibCellsStatement :=
  ⟨fibCellsWords_holds, fibCellsArcs_holds, fibCellsLift_holds, fibCellsPolygon_holds,
    fibCellsShape_holds, fibCellsTails_holds, fibCellsAgreement_holds, fibCellsChain_holds⟩

end GelfondSarnak.LocalLaws
