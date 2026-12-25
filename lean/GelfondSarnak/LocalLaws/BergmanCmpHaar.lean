import GelfondSarnak.LocalLaws.BergmanCmpGeom

/-!
# The Haar side of Lemma `cllt:bgcompare`

Paper, `pisot-laws.tex`, proof of Lemma `cllt:bgcompare`: the joint law of the readouts at
several heights under Haar measure. All points `x̃_{h_l}` of a tuple are images of one Haar
point under the level maps `A^{h₀ − h_l}` (Section `cllt:fibonacci-interface`:
`p_h = A p_{h+1}`); the reading at height `h − 1` is obtained from the reading at height `h`
(for points in the interior of their cell) by

* the cell consistency `A(p) − (0, w_{h−1}) ∈ Poly(w|[a, h−1))` (`bgch_step`), and
* the sheet step `s ↦ 3s − w_{h−1}` (`bgcSheetZ_step`, the integral form of
  "Reading `z` sends `s` to `3s − z`").

The cells at a height `h₀` have Haar measure `area(w)/5` for each of the five sheets
(`bgch_vol_cell`; folding of the `25` copies of the cells scaled by `1/5`). The result is
`bgch_integral`: `∫ ∏_l F_l(A^{h₀−h_l} x) dx = ∑_w ∑_σ area(w)/5 · ∏_l g_l(w|_l, σ_l(w, σ))`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Metric GelfondSarnak.PisotNumeration
open scoped goldenRatio

/-! ## Restricted words and the sheet descent -/

/-- The restriction of a word to `[a, h)`. -/
def bgcRestr (W : ℕ → ℕ) (a h : ℕ) : ℕ → ℕ := fun i => if a ≤ i ∧ i < h then W i else 0

theorem bgcRestr_legal {W : ℕ → ℕ} {a h a' h' : ℕ} (hW : FibLegalOn W a h) :
    FibLegalOn (bgcRestr W a' h') a' h' := by
  obtain ⟨h1, h2, -⟩ := hW
  refine ⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · unfold bgcRestr; split_ifs
    · exact h1 i
    · omega
  · intro hc
    unfold bgcRestr at hc
    split_ifs at hc with p q
    · exact h2 i hc
    all_goals (obtain ⟨hc1, hc2⟩ := hc; omega)
  · unfold bgcRestr; rw [if_neg (by omega)]

theorem bgcRestr_restr (W : ℕ → ℕ) {a h a' h' : ℕ} (ha : a ≤ a') (hh : h' ≤ h) :
    bgcRestr (bgcRestr W a h) a' h' = bgcRestr W a' h' := by
  funext i; unfold bgcRestr
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

theorem bgcRestr_self {W : ℕ → ℕ} {a h : ℕ} (hW : FibLegalOn W a h) : bgcRestr W a h = W := by
  funext i; unfold bgcRestr
  split_ifs with hi
  · rfl
  · exact (hW.2.2 i (by omega)).symm

/-- The sheet at height `h − d`, from the sheet `σ` at height `h` and the digits
`w_{h−1}, …, w_{h−d}` ("Reading `z` sends `s` to `3s − z`"). -/
def bgcSheetDown (W : ℕ → ℕ) (h : ℕ) (σ : ZMod 5) : ℕ → ZMod 5
  | 0 => σ
  | d + 1 => 3 * bgcSheetDown W h σ d - ((W (h - 1 - d) : ℕ) : ZMod 5)

/-- The lattice step `n ↦ A n + (0, z)`. -/
def bgcStepZ (n : Fin 2 → ℤ) (z : ℕ) : Fin 2 → ℤ := ![n 0 + n 1, n 0 + z]

theorem bgcSheetZ_step (n : Fin 2 → ℤ) (z : ℕ) :
    bgcSheetZ (bgcStepZ n z) = 3 * bgcSheetZ n - ((z : ℕ) : ZMod 5) := by
  unfold bgcSheetZ bgcStepZ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  push_cast
  have h5 : (5 : ZMod 5) = 0 := rfl
  linear_combination (n 0 : ZMod 5) * h5

/-! ## Strict cells and the consistency under `A` -/

/-- The strict (open) version of the lifted cell `fibPolygon`. -/
def bgcSPoly (W : ℕ → ℕ) (a h : ℕ) : Set (Fin 2 → ℝ) :=
  {y | (fibWordVal W a h : ℝ) < (Nat.fib (h + 1) : ℝ) * y 0 + (Nat.fib h : ℝ) * y 1 ∧
    (Nat.fib (h + 1) : ℝ) * y 0 + (Nat.fib h : ℝ) * y 1 < fibWordVal W a h + fibPolyR W a ∧
    fibPolyB W h < y 1 - y 0 / φ ∧ y 1 - y 0 / φ < 1}

theorem bgcSPoly_sub (W : ℕ → ℕ) (a h : ℕ) : bgcSPoly W a h ⊆ fibPolygon W a h :=
  fun _ hy => ⟨hy.1.le, hy.2.1, hy.2.2.1.le, hy.2.2.2⟩

theorem bgch_inv_phi : φ⁻¹ = φ - 1 := by
  have : (φ - 1) * φ = 1 := by nlinarith [Real.goldenRatio_sq]
  exact (eq_inv_of_mul_eq_one_left this).symm

theorem bgch_fibval_succ (W : ℕ → ℕ) {a h : ℕ} (hah : a ≤ h) :
    fibWordVal W a (h + 1) = fibWordVal (bgcRestr W a h) a h + W h * Nat.fib h := by
  unfold fibWordVal
  rw [Finset.sum_Ico_succ_top hah]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  unfold bgcRestr; rw [if_pos ⟨hi.1, hi.2⟩]

/-- Paper: Section `cllt:fibonacci-interface`, `p_h = A p_{h+1}`, on cells: the level map
`A` sends the strict cell of `w` on `[a, h+1)` into the strict cell of `w|[a, h)` translated
by `(0, w_h)`. -/
theorem bgch_step {W : ℕ → ℕ} {a h : ℕ} (hah : a < h) (hW : FibLegalOn W a (h + 1))
    {p : Fin 2 → ℝ} (hp : p ∈ bgcSPoly W a (h + 1)) :
    (fun i => bgcA p i - fibCastZ ![0, (W h : ℤ)] i) ∈ bgcSPoly (bgcRestr W a h) a h := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hval : (fibWordVal W a (h + 1) : ℝ) =
      fibWordVal (bgcRestr W a h) a h + W h * Nat.fib h := by
    exact_mod_cast bgch_fibval_succ W hah.le
  have hR : fibPolyR (bgcRestr W a h) a = fibPolyR W a := by
    unfold fibPolyR bgcRestr; rw [if_pos ⟨le_rfl, hah⟩]
  have hfib : (Nat.fib (h + 1 + 1) : ℝ) = Nat.fib h + Nat.fib (h + 1) := by
    rw [show h + 1 + 1 = h + 2 from rfl, Nat.fib_add_two]; push_cast; ring
  have hinv := bgch_inv_phi
  have hφ1 := Real.one_lt_goldenRatio
  have hsq := Real.goldenRatio_sq
  have e0 : (fun i => bgcA p i - fibCastZ ![0, (W h : ℤ)] i) 0 = p 0 + p 1 := by
    simp [bgcA, fibCastZ]
  have e1 : (fun i => bgcA p i - fibCastZ ![0, (W h : ℤ)] i) 1 = p 0 - W h := by
    simp [bgcA, fibCastZ]
  have hB' : fibPolyB (bgcRestr W a h) h = fibPolyB W h := by
    have hw : bgcRestr W a h (h - 1) = W (h - 1) := by
      unfold bgcRestr; rw [if_pos ⟨by omega, by omega⟩]
    unfold fibPolyB; rw [hw]
  have hB : fibPolyB W (h + 1) = if W h = 0 then -φ else -φ⁻¹ := by
    unfold fibPolyB; rfl
  have hl2 : p 0 - (W h : ℝ) - (p 0 + p 1) / φ = -((p 1 - p 0 / φ) * (φ - 1)) - W h := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hinv]
    linear_combination (-(p 0)) * hsq
  unfold bgcSPoly
  simp only [Set.mem_setOf_eq, e0, e1]
  rw [hR, hB', hl2]
  rw [hfib, hval] at h1 h2
  set t := p 1 - p 0 / φ with ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hW.1 h) with hz | hz
    · rw [hB, if_pos hz] at h3
      rw [hz]; push_cast
      have : fibPolyB W h ≤ -φ⁻¹ := by
        unfold fibPolyB; split_ifs
        · rw [hinv]; linarith
        · exact le_rfl
      rw [hinv] at this
      nlinarith
    · rw [hB, if_neg (by omega)] at h3
      rw [hz]; push_cast
      have hprev : W (h - 1) = 0 := by
        have := hW.2.1 (h - 1)
        rw [show h - 1 + 1 = h from by omega, hz] at this
        have h' := hW.1 (h - 1)
        omega
      have : fibPolyB W h = -φ := by unfold fibPolyB; rw [if_pos hprev]
      rw [this]
      rw [hinv] at h3
      nlinarith
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hW.1 h) with hz | hz
    · rw [hB, if_pos hz] at h3
      rw [hz]; push_cast
      nlinarith
    · rw [hB, if_neg (by omega)] at h3
      rw [hz]; push_cast
      rw [hinv] at h3
      nlinarith

/-- The low-digit inequality `∑_{[a, a')} w_iF_i + F_{a−w_a} ≤ F_{a'−w_{a'}}` for legal
words. -/
theorem bgch_low_ineq {W : ℕ → ℕ} {a h : ℕ} (ha : 2 ≤ a) (hW : FibLegalOn W a h) :
    ∀ k, (∑ i ∈ Finset.Ico a (a + k), W i * Nat.fib i) + Nat.fib (a - W a) ≤
      Nat.fib (a + k - W (a + k)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = a + k + 1 from rfl, Finset.sum_Ico_succ_top (by omega)]
    have hk := hW.1 (a + k)
    have hk1 := hW.1 (a + k + 1)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h0 | h1
    · rw [h0] at ih ⊢
      have : Nat.fib (a + k) ≤ Nat.fib (a + k + 1 - W (a + k + 1)) :=
        Nat.fib_mono (by omega)
      simp only [Nat.sub_zero] at ih
      omega
    · have hnext : W (a + k + 1) = 0 := by
        have := hW.2.1 (a + k); rw [h1] at this; omega
      rw [h1] at ih ⊢; rw [hnext]
      have : Nat.fib (a + k - 1) + Nat.fib (a + k) = Nat.fib (a + k + 1) := by
        have := Nat.fib_add_two (n := a + k - 1)
        rw [show a + k - 1 + 2 = a + k + 1 from by omega,
          show a + k - 1 + 1 = a + k from by omega] at this
        omega
      simp only [Nat.sub_zero, one_mul]
      omega

/-- The cell of a legal word on `[a, h)` lies in the cell of its restriction to `[a', h)`. -/
theorem bgch_incl {W : ℕ → ℕ} {a a' h : ℕ} (ha : 2 ≤ a) (haa : a ≤ a') (hah : a' < h)
    (hW : FibLegalOn W a h) : bgcSPoly W a h ⊆ bgcSPoly (bgcRestr W a' h) a' h := by
  intro y ⟨h1, h2, h3, h4⟩
  have hsplit : fibWordVal W a h =
      (∑ i ∈ Finset.Ico a a', W i * Nat.fib i) + fibWordVal (bgcRestr W a' h) a' h := by
    unfold fibWordVal
    rw [← Finset.sum_Ico_consecutive _ haa hah.le]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    unfold bgcRestr; rw [if_pos ⟨hi.1, hi.2⟩]
  have hR : fibPolyR (bgcRestr W a' h) a' = Nat.fib (a' - W a') := by
    unfold fibPolyR bgcRestr; rw [if_pos ⟨le_rfl, hah⟩]
  have hB : fibPolyB (bgcRestr W a' h) h = fibPolyB W h := by
    have hw : bgcRestr W a' h (h - 1) = W (h - 1) := by
      unfold bgcRestr; rw [if_pos ⟨by omega, by omega⟩]
    unfold fibPolyB; rw [hw]
  have hineq := bgch_low_ineq ha hW (a' - a)
  rw [show a + (a' - a) = a' from by omega] at hineq
  have hR0 : fibPolyR W a = Nat.fib (a - W a) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnn : (0 : ℝ) ≤ ((∑ i ∈ Finset.Ico a a', W i * Nat.fib i : ℕ) : ℝ) := Nat.cast_nonneg _
    have : (fibWordVal (bgcRestr W a' h) a' h : ℝ) ≤ fibWordVal W a h := by
      rw [hsplit]; push_cast at hnn ⊢; linarith
    linarith
  · rw [hR]
    rw [hsplit, hR0] at h2
    have : ((∑ i ∈ Finset.Ico a a', W i * Nat.fib i : ℕ) : ℝ) + (Nat.fib (a - W a) : ℝ) ≤
        (Nat.fib (a' - W a') : ℝ) := by exact_mod_cast hineq
    push_cast at h2 this ⊢
    linarith
  · rw [hB]; exact h3
  · exact h4

/-! ## Iterating the level map -/

/-- The lattice vectors along the descent. -/
def bgcNIter (W : ℕ → ℕ) (h : ℕ) (n : Fin 2 → ℤ) : ℕ → (Fin 2 → ℤ)
  | 0 => n
  | d + 1 => bgcStepZ (bgcNIter W h n d) (W (h - 1 - d))

theorem bgcA_sub_cast (y : Fin 2 → ℝ) (n : Fin 2 → ℤ) (z : ℕ) :
    (fun i => bgcA (y - fibCastZ n) i - fibCastZ ![0, (z : ℤ)] i) =
      bgcA y - fibCastZ (bgcStepZ n z) := by
  funext i
  fin_cases i <;> simp [bgcA, fibCastZ, bgcStepZ] <;> ring

theorem bgch_iter {W : ℕ → ℕ} {lo h : ℕ} (hW : FibLegalOn W lo h) {y : Fin 2 → ℝ}
    {n : Fin 2 → ℤ} (hy : y - fibCastZ n ∈ bgcSPoly W lo h) : ∀ d, lo + d < h →
      bgcA^[d] y - fibCastZ (bgcNIter W h n d) ∈ bgcSPoly (bgcRestr W lo (h - d)) lo (h - d) ∧
      bgcSheetZ (bgcNIter W h n d) = bgcSheetDown W h (bgcSheetZ n) d := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq, bgcNIter, Nat.sub_zero, bgcRestr_self hW,
      bgcSheetDown]
    exact ⟨hy, trivial⟩
  | succ d ih =>
    intro hd
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e1 : h - d = (h - (d + 1)) + 1 := by omega
    rw [e1] at h1
    have hleg : FibLegalOn (bgcRestr W lo (h - (d + 1) + 1)) lo (h - (d + 1) + 1) :=
      bgcRestr_legal hW
    have hs := bgch_step (by omega) hleg h1
    rw [bgcA_sub_cast, bgcRestr_restr W le_rfl (by omega)] at hs
    have hz : bgcRestr W lo (h - (d + 1) + 1) (h - (d + 1)) = W (h - 1 - d) := by
      unfold bgcRestr; rw [if_pos ⟨by omega, by omega⟩, show h - (d + 1) = h - 1 - d from by omega]
    rw [hz] at hs
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact hs
    · simp only [bgcNIter, bgcSheetDown]
      rw [bgcSheetZ_step, h2]

/-! ## Null sets -/

theorem bgch_line_null (u0 u1 c : ℝ) (hu : u0 ≠ 0) :
    volume {z : Fin 2 → ℝ | u0 * z 0 + u1 * z 1 = c} = 0 := by
  set f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := u0 • LinearMap.proj 0 + u1 • LinearMap.proj 1 with hfdef
  have hf : ∀ z, f z = u0 * z 0 + u1 * z 1 := fun z => by simp [f]
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro htop
    have h1 : (Pi.single 0 1 : Fin 2 → ℝ) ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hf] at h1
    simp at h1
    exact hu h1
  have h0 := Measure.addHaar_submodule volume (LinearMap.ker f) hker
  set p : Fin 2 → ℝ := Pi.single 0 (c / u0)
  have hset : {z : Fin 2 → ℝ | u0 * z 0 + u1 * z 1 = c} =
      (fun z => z + (-p)) ⁻¹' (LinearMap.ker f : Set (Fin 2 → ℝ)) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hf]
    simp only [Pi.add_apply, Pi.neg_apply, p, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    field_simp
    constructor <;> intro h <;> linarith
  rw [hset, measure_preimage_add_right]
  exact h0

/-- `[0, 1)²`. -/
def bgcQ1 : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1

theorem bgcQ1_meas : MeasurableSet bgcQ1 := MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem bgch_lift_proj {z : Fin 2 → ℝ} (hz : z ∈ bgcQ1) : bgcLift (bgcProj z) = z := by
  rw [bgcLift_proj]; funext m; exact Int.fract_eq_self.mpr ((Set.mem_univ_pi.mp hz) m)

theorem bgch_volume_lift {N : Set (Fin 2 → ℝ)} (hN : MeasurableSet N) :
    volume {x : UnitAddTorus (Fin 2) | bgcLift x ∈ N} = volume {z | z ∈ bgcQ1 ∧ z ∈ N} := by
  have hm : MeasurableSet {x : UnitAddTorus (Fin 2) | bgcLift x ∈ N} := bgcLift_measurable hN
  rw [bgct_volume_torus hm]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by rwa [bgch_lift_proj h2] at h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [bgch_lift_proj h1], h1⟩

theorem bgch_torus_null {N : Set (Fin 2 → ℝ)} (hN : MeasurableSet N) (h0 : volume N = 0) :
    volume {x : UnitAddTorus (Fin 2) | bgcLift x ∈ N} = 0 := by
  rw [bgch_volume_lift hN]
  exact measure_mono_null (fun z hz => hz.2) h0

/-- The lifts `z` for which `5z` lies on the lower boundary of its cell at `[a, h)`. -/
def bgcBad (a h : ℕ) : Set (Fin 2 → ℝ) :=
  {z | (fun i => 5 * z i) - fibCastZ (bgcDec a h (fun i => 5 * z i)).2 ∉
    bgcSPoly (bgcDec a h (fun i => 5 * z i)).1 a h}

/-- A countable union of lines containing `bgcBad a h`. -/
def bgcBadCover (h : ℕ) : Set (Fin 2 → ℝ) :=
  (⋃ k : ℤ, {z | (5 * Nat.fib (h + 1) : ℝ) * z 0 + (5 * Nat.fib h : ℝ) * z 1 = k}) ∪
    ⋃ n : Fin 2 → ℤ, ⋃ b : Bool,
      {z | (-5 / φ) * z 0 + 5 * z 1 = (if b then -φ⁻¹ else -φ) + ((n 1 : ℝ) - n 0 / φ)}

theorem bgch_bad_sub {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) : bgcBad a h ⊆ bgcBadCover h := by
  intro z hz
  simp only [bgcBad, Set.mem_setOf_eq] at hz
  obtain ⟨-, hP⟩ := bgcDec_spec ha hah (fun i => 5 * z i)
  set W := (bgcDec a h (fun i => 5 * z i)).1
  set n := (bgcDec a h (fun i => 5 * z i)).2
  obtain ⟨p1, p2, p3, p4⟩ := hP
  simp only [Pi.sub_apply, fibCastZ] at p1 p2 p3 p4
  by_cases hM : (fibWordVal W a h : ℝ) < (Nat.fib (h + 1) : ℝ) * (5 * z 0 - n 0) +
      (Nat.fib h : ℝ) * (5 * z 1 - n 1)
  · by_cases hB : fibPolyB W h < (5 * z 1 - n 1) - (5 * z 0 - n 0) / φ
    · exfalso; apply hz
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.sub_apply, fibCastZ] <;> assumption
    · right
      have hB' : fibPolyB W h = (5 * z 1 - n 1) - (5 * z 0 - n 0) / φ := le_antisymm p3 (not_lt.mp hB)
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      refine ⟨n, decide (W (h - 1) ≠ 0), ?_⟩
      unfold fibPolyB at hB'
      by_cases hw : W (h - 1) = 0
      · rw [if_pos hw] at hB'
        simp only [hw, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hB']; field_simp; ring
      · rw [if_neg hw] at hB'
        simp only [hw, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        rw [hB']; field_simp; ring
  · left
    have hM' : (fibWordVal W a h : ℝ) = (Nat.fib (h + 1) : ℝ) * (5 * z 0 - n 0) +
        (Nat.fib h : ℝ) * (5 * z 1 - n 1) := le_antisymm p1 (not_lt.mp hM)
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨(fibWordVal W a h : ℤ) + Nat.fib (h + 1) * n 0 + Nat.fib h * n 1, ?_⟩
    push_cast
    rw [hM']; ring

theorem bgch_cover_meas (h : ℕ) : MeasurableSet (bgcBadCover h) := by
  have m0 : Measurable fun z : Fin 2 → ℝ => z 0 := measurable_pi_apply 0
  have m1 : Measurable fun z : Fin 2 → ℝ => z 1 := measurable_pi_apply 1
  refine (MeasurableSet.iUnion fun k => ?_).union
    (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun b => ?_)
  · exact measurableSet_eq_fun ((m0.const_mul _).add (m1.const_mul _)) measurable_const
  · exact measurableSet_eq_fun ((m0.const_mul _).add (m1.const_mul _)) measurable_const

theorem bgch_cover_null (h : ℕ) : volume (bgcBadCover h) = 0 := by
  have hf : (5 * Nat.fib (h + 1) : ℝ) ≠ 0 := by
    have : 0 < Nat.fib (h + 1) := Nat.fib_pos.mpr (by omega)
    positivity
  have hφ : (-5 / φ : ℝ) ≠ 0 := by
    have := Real.goldenRatio_pos
    exact div_ne_zero (by norm_num) this.ne'
  refine measure_union_null (measure_iUnion_null fun k => bgch_line_null _ _ _ hf)
    (measure_iUnion_null fun n => measure_iUnion_null fun b => bgch_line_null _ _ _ hφ)

/-! ## The product of readouts along the level maps -/

/-- The descended readout data: `∏_l g_l(w|[lo'_l, h'_l), σ_{h'_l})`. -/
def bgcPhi {j : ℕ} (lo' h' : Fin j → ℕ) (g : Fin j → (ℕ → ℕ) → ZMod 5 → ℂ) (h0 : ℕ)
    (W : ℕ → ℕ) (σ : ZMod 5) : ℂ :=
  ∏ l, g l (bgcRestr W (lo' l) (h' l)) (bgcSheetDown W h0 σ (h0 - h' l))

theorem bgcA_smul (c : ℝ) (y : Fin 2 → ℝ) : bgcA (fun i => c * y i) = fun i => c * bgcA y i := by
  funext i; fin_cases i <;> simp [bgcA]; ring

theorem bgcA_iterate_smul (c : ℝ) (d : ℕ) (y : Fin 2 → ℝ) :
    bgcA^[d] (fun i => c * y i) = fun i => c * (bgcA^[d] y) i := by
  induction d generalizing y with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, bgcA_smul, ih]

theorem bgch_factor {lo h0 lo' h' : ℕ} (hlo : 2 ≤ lo) (hl1 : lo ≤ lo') (hl2 : lo' < h')
    (hl3 : h' ≤ h0) (g : (ℕ → ℕ) → ZMod 5 → ℂ) {x : UnitAddTorus (Fin 2)}
    (hx : bgcLift x ∉ bgcBad lo h0) :
    bgcCell lo' h' g (bgcAT^[h0 - h'] x) =
      g (bgcRestr (bgcDec lo h0 (fun i => 5 * bgcLift x i)).1 lo' h')
        (bgcSheetDown (bgcDec lo h0 (fun i => 5 * bgcLift x i)).1 h0
          (bgcSheetZ (bgcDec lo h0 (fun i => 5 * bgcLift x i)).2) (h0 - h')) := by
  simp only [bgcBad, Set.mem_setOf_eq, not_not] at hx
  have hW := (bgcDec_spec (h := h0) hlo (by omega) (fun i => 5 * bgcLift x i)).1
  set y := fun i => 5 * bgcLift x i
  set W := (bgcDec lo h0 y).1
  set n := (bgcDec lo h0 y).2
  obtain ⟨hit, hsh⟩ := bgch_iter hW hx (h0 - h') (by omega)
  rw [show h0 - (h0 - h') = h' from by omega] at hit
  have hinc := bgch_incl hlo hl1 hl2 (bgcRestr_legal hW) hit
  rw [bgcRestr_restr W hl1 le_rfl] at hinc
  have hdec := bgcDec_eq (by omega) hl2 (bgcRestr_legal hW) (bgcSPoly_sub _ _ _ hinc)
  conv_lhs => rw [← bgcProj_liftT x]
  rw [bgcAT_iterate_proj, bgcCell_proj (by omega) hl2, ← bgcA_iterate_smul]
  unfold bgcG
  rw [hdec, hsh]

theorem bgch_ae {lo h0 : ℕ} (hlo : 2 ≤ lo) (hlh : lo < h0) {j : ℕ} (lo' h' : Fin j → ℕ)
    (g : Fin j → (ℕ → ℕ) → ZMod 5 → ℂ) (h1 : ∀ l, lo ≤ lo' l) (h2 : ∀ l, lo' l < h' l)
    (h3 : ∀ l, h' l ≤ h0) :
    (fun x => ∏ l, bgcCell (lo' l) (h' l) (g l) (bgcAT^[h0 - h' l] x)) =ᵐ[volume]
      bgcCell lo h0 (bgcPhi lo' h' g h0) := by
  have hnull := bgch_torus_null (bgch_cover_meas h0) (bgch_cover_null h0)
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx => ?_) hnull
  simp only [Set.mem_setOf_eq] at hx ⊢
  by_contra hc
  apply hx
  have hb : bgcLift x ∉ bgcBad lo h0 := fun hb => hc (bgch_bad_sub hlo hlh hb)
  rw [Finset.prod_congr rfl fun l _ => bgch_factor hlo (h1 l) (h2 l) (h3 l) (g l) hb]
  rfl

/-! ## Folding and the Haar measure of the cells -/

/-- The area of the cell of `W` on `[a, h)`. -/
def bgcArea (W : ℕ → ℕ) (a h : ℕ) : ℝ := (volume (fibPolygon W a h)).toReal

theorem bgch_cast_add (m m' : Fin 2 → ℤ) : fibCastZ m + fibCastZ m' = fibCastZ (m + m') := by
  funext i; simp [fibCastZ]

/-- Folding: if the integer translates of `E` are disjoint, the part of `[0,1)²` covered by them
has the measure of `E`. -/
theorem bgch_fold {E : Set (Fin 2 → ℝ)} (hE : MeasurableSet E)
    (hdisj : ∀ (y : Fin 2 → ℝ) (k : Fin 2 → ℤ), y ∈ E → y + fibCastZ k ∈ E → k = 0) :
    volume {z | z ∈ bgcQ1 ∧ ∃ m : Fin 2 → ℤ, z + fibCastZ m ∈ E} = volume E := by
  set A : (Fin 2 → ℤ) → Set (Fin 2 → ℝ) := fun m => bgcQ1 ∩ (fun z => z + fibCastZ m) ⁻¹' E
  set B : (Fin 2 → ℤ) → Set (Fin 2 → ℝ) :=
    fun m => E ∩ (fun y => y + fibCastZ (-m)) ⁻¹' bgcQ1
  have hU : {z | z ∈ bgcQ1 ∧ ∃ m : Fin 2 → ℤ, z + fibCastZ m ∈ E} = ⋃ m, A m := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, m, h2⟩; exact ⟨m, h1, h2⟩
    · rintro ⟨m, h1, h2⟩; exact ⟨h1, m, h2⟩
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    intro m m' hmm
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨-, hz1⟩ ⟨-, hz2⟩
    apply hmm
    have key : z + fibCastZ m + fibCastZ (m' - m) = z + fibCastZ m' := by
      rw [add_assoc, bgch_cast_add]; simp
    have := hdisj _ (m' - m) hz1 (by rw [key]; exact hz2)
    rw [sub_eq_zero] at this; exact this.symm
  have hAm : ∀ m, MeasurableSet (A m) := fun m =>
    bgcQ1_meas.inter (hE.preimage (measurable_id.add_const _))
  have hB : ∀ m, volume (A m) = volume (B m) := by
    intro m
    have : A m = (fun z => z + fibCastZ m) ⁻¹' B m := by
      ext z
      simp only [A, B, Set.mem_inter_iff, Set.mem_preimage]
      rw [add_assoc, bgch_cast_add, add_neg_cancel]
      have : fibCastZ (0 : Fin 2 → ℤ) = 0 := by funext i; simp [fibCastZ]
      rw [this, add_zero]; tauto
    rw [this, measure_preimage_add_right]
  have hEU : E = ⋃ m, B m := by
    ext y
    simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro hy
      refine ⟨fun i => ⌊y i⌋, hy, ?_⟩
      rw [bgcQ1, Set.mem_univ_pi]; intro i
      simp only [Pi.add_apply, fibCastZ, Pi.neg_apply, Int.cast_neg, Set.mem_Ico]
      constructor
      · linarith [Int.floor_le (y i)]
      · linarith [Int.lt_floor_add_one (y i)]
    · rintro ⟨m, hy, -⟩; exact hy
  have hBd : Pairwise (Function.onFun Disjoint B) := by
    intro m m' hmm
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨-, hy1⟩ ⟨-, hy2⟩
    apply hmm
    funext i
    have h1 := (Set.mem_univ_pi.mp hy1) i
    have h2 := (Set.mem_univ_pi.mp hy2) i
    simp only [Pi.add_apply, fibCastZ, Pi.neg_apply, Int.cast_neg, Set.mem_Ico] at h1 h2
    have e1 : ⌊y i⌋ = m i := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have e2 : ⌊y i⌋ = m' i := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [← e1, ← e2]
  have hBm : ∀ m, MeasurableSet (B m) := fun m =>
    hE.inter (bgcQ1_meas.preimage (measurable_id.add_const _))
  rw [hU, measure_iUnion hAd hAm]
  conv_rhs => rw [hEU, measure_iUnion hBd hBm]
  exact tsum_congr hB

theorem bgch_tile_eq {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) {W : ℕ → ℕ} (hW : FibLegalOn W a h)
    {y : Fin 2 → ℝ} {n n' : Fin 2 → ℤ} (h1 : y - fibCastZ n ∈ fibPolygon W a h)
    (h2 : y - fibCastZ n' ∈ fibPolygon W a h) : n = n' := by
  have e1 := bgcDec_eq ha hah hW h1
  have e2 := bgcDec_eq ha hah hW h2
  rw [e1] at e2
  exact (Prod.mk.inj e2).2

/-- The representative `(r₀, r₁)` of the residues with sheet `σ` and first coordinate `r₀`. -/
def bgcRep (σ r0 : ZMod 5) : Fin 2 → ℤ := ![(r0.val : ℤ), ((-σ - 3 * r0 : ZMod 5).val : ℤ)]

theorem bgcRep_sheet (σ r0 : ZMod 5) : bgcSheetZ (bgcRep σ r0) = σ := by
  unfold bgcSheetZ bgcRep
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  ring

theorem bgch_scaled_vol (P : Set (Fin 2 → ℝ)) (r : Fin 2 → ℤ) :
    volume {z : Fin 2 → ℝ | (fun i => 5 * z i) - fibCastZ r ∈ P} =
      ENNReal.ofReal (1 / 25) * volume P := by
  have : {z : Fin 2 → ℝ | (fun i => 5 * z i) - fibCastZ r ∈ P} =
      (fun z : Fin 2 → ℝ => (5 : ℝ) • z) ⁻¹' ((fun y => y + (-fibCastZ r)) ⁻¹' P) := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_preimage, ← sub_eq_add_neg]; rfl
  rw [this, Measure.addHaar_preimage_smul volume (by norm_num : (5 : ℝ) ≠ 0),
    measure_preimage_add_right, Module.finrank_fin_fun]
  congr 2
  norm_num

/-- Paper: `cllt:bgcompare`, "scaling the cells by `1/5` and taking `25` copies": the Haar
measure of the points of `𝕋²` whose readout has word `W` and sheet `σ` is `area(W)/5`. -/
theorem bgch_vol_cell {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) {W : ℕ → ℕ} (hW : FibLegalOn W a h)
    (σ : ZMod 5) :
    volume {x : UnitAddTorus (Fin 2) | (fun i => 5 * bgcLift x i) ∈ bgcCellSet a h W σ} =
      5 * (ENNReal.ofReal (1 / 25) * volume (fibPolygon W a h)) := by
  have hCm := bgcCellSet_meas ha hah W σ
  have hN : MeasurableSet {z : Fin 2 → ℝ | (fun i => 5 * z i) ∈ bgcCellSet a h W σ} :=
    hCm.preimage (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).const_mul 5)
  have h1 := bgch_volume_lift hN
  simp only [Set.mem_setOf_eq] at h1
  rw [h1]
  set E : ZMod 5 → Set (Fin 2 → ℝ) := fun r0 =>
    {z | (fun i => 5 * z i) - fibCastZ (bgcRep σ r0) ∈ fibPolygon W a h}
  have hEm : ∀ r0, MeasurableSet (E r0) := fun r0 =>
    (bgcg_poly_meas W a h).preimage
      ((measurable_pi_iff.mpr fun i => (measurable_pi_apply i).const_mul 5).sub_const _)
  have hset : {z | z ∈ bgcQ1 ∧ (fun i => 5 * z i) ∈ bgcCellSet a h W σ} =
      ⋃ r0, {z | z ∈ bgcQ1 ∧ ∃ m : Fin 2 → ℤ, z + fibCastZ m ∈ E r0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    rw [bgcCellSet_eq ha hah hW]
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hz, n, hn1, hn2⟩
      refine ⟨((n 0 : ℤ) : ZMod 5), hz, ?_⟩
      have hd0 : (5 : ℤ) ∣ bgcRep σ ((n 0 : ℤ) : ZMod 5) 0 - n 0 := by
        simp only [bgcRep, Matrix.cons_val_zero]
        rw [ZMod.val_intCast]
        exact ⟨-(n 0 / 5), by rw [Int.emod_def]; push_cast; ring⟩
      have hd1 : (5 : ℤ) ∣ bgcRep σ ((n 0 : ℤ) : ZMod 5) 1 - n 1 := by
        have hc : ((bgcRep σ ((n 0 : ℤ) : ZMod 5) 1 : ℤ) : ZMod 5) = ((n 1 : ℤ) : ZMod 5) := by
          simp only [bgcRep, Matrix.cons_val_one, Matrix.cons_val_zero]
          push_cast
          simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
          rw [← hn1]; unfold bgcSheetZ; push_cast; ring
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 5).mp hc
        have h' : (5 : ℤ) ∣ -(n 1 - bgcRep σ ((n 0 : ℤ) : ZMod 5) 1) := dvd_neg.mpr (by exact_mod_cast this)
        rw [neg_sub] at h'; exact h'
      obtain ⟨q0, hq0⟩ := hd0
      obtain ⟨q1, hq1⟩ := hd1
      refine ⟨![q0, q1], ?_⟩
      simp only [E, Set.mem_setOf_eq]
      convert hn2 using 1
      funext i
      fin_cases i
      · simp [fibCastZ]; rw [show ((bgcRep σ ((n 0 : ℤ) : ZMod 5) 0 : ℤ) : ℝ) = n 0 + 5 * q0 by
          rw [show bgcRep σ ((n 0 : ℤ) : ZMod 5) 0 = n 0 + 5 * q0 by linarith]; push_cast; ring]
        ring
      · simp [fibCastZ]; rw [show ((bgcRep σ ((n 0 : ℤ) : ZMod 5) 1 : ℤ) : ℝ) = n 1 + 5 * q1 by
          rw [show bgcRep σ ((n 0 : ℤ) : ZMod 5) 1 = n 1 + 5 * q1 by linarith]; push_cast; ring]
        ring
    · rintro ⟨r0, hz, m, hm⟩
      refine ⟨hz, bgcRep σ r0 + fun i => 5 * (-m i), ?_, ?_⟩
      · rw [bgcSheetZ_add_five, bgcRep_sheet]
      · simp only [E, Set.mem_setOf_eq] at hm
        convert hm using 1
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, fibCastZ]
        push_cast; ring
  have hdisjR : Pairwise (Function.onFun Disjoint
      fun r0 => {z | z ∈ bgcQ1 ∧ ∃ m : Fin 2 → ℤ, z + fibCastZ m ∈ E r0}) := by
    intro r0 r0' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨-, m, hm⟩ ⟨-, m', hm'⟩
    apply hne
    simp only [E, Set.mem_setOf_eq] at hm hm'
    have e1 : (fun i => 5 * z i) - fibCastZ (bgcRep σ r0 - fun i => 5 * m i) ∈ fibPolygon W a h := by
      convert hm using 1; funext i; simp only [Pi.sub_apply, Pi.add_apply, fibCastZ]; push_cast; ring
    have e2 : (fun i => 5 * z i) - fibCastZ (bgcRep σ r0' - fun i => 5 * m' i) ∈
        fibPolygon W a h := by
      convert hm' using 1; funext i; simp only [Pi.sub_apply, Pi.add_apply, fibCastZ]; push_cast; ring
    have heq := congrFun (bgch_tile_eq ha hah hW e1 e2) 0
    simp only [Pi.sub_apply, bgcRep, Matrix.cons_val_zero] at heq
    have hv0 := ZMod.val_lt r0
    have hv1 := ZMod.val_lt r0'
    apply ZMod.val_injective
    omega
  have hmR : ∀ r0, MeasurableSet {z | z ∈ bgcQ1 ∧ ∃ m : Fin 2 → ℤ, z + fibCastZ m ∈ E r0} := by
    intro r0
    have : {z | z ∈ bgcQ1 ∧ ∃ m : Fin 2 → ℤ, z + fibCastZ m ∈ E r0} =
        bgcQ1 ∩ ⋃ m : Fin 2 → ℤ, (fun z => z + fibCastZ m) ⁻¹' E r0 := by
      ext z; simp
    rw [this]
    exact bgcQ1_meas.inter (MeasurableSet.iUnion fun m => (hEm r0).preimage
      (measurable_id.add_const _))
  rw [hset, measure_iUnion hdisjR hmR, tsum_fintype]
  have hfold : ∀ r0, volume {z | z ∈ bgcQ1 ∧ ∃ m : Fin 2 → ℤ, z + fibCastZ m ∈ E r0} =
      ENNReal.ofReal (1 / 25) * volume (fibPolygon W a h) := by
    intro r0
    rw [bgch_fold (hEm r0)]
    · exact bgch_scaled_vol _ _
    · intro y k hy hyk
      simp only [E, Set.mem_setOf_eq] at hy hyk
      have e2 : (fun i => 5 * y i) - fibCastZ (bgcRep σ r0 - fun i => 5 * k i) ∈
          fibPolygon W a h := by
        convert hyk using 1; funext i; simp only [Pi.sub_apply, Pi.add_apply, fibCastZ]
        push_cast; ring
      have := bgch_tile_eq ha hah hW hy e2
      funext i
      have hi := congrFun this i
      simp only [Pi.sub_apply] at hi
      simp only [Pi.zero_apply]
      omega
  simp only [hfold, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  norm_num

theorem bgch_vol_cell_real {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) {W : ℕ → ℕ}
    (hW : FibLegalOn W a h) (σ : ZMod 5) :
    (volume {x : UnitAddTorus (Fin 2) | (fun i => 5 * bgcLift x i) ∈ bgcCellSet a h W σ}).toReal =
      bgcArea W a h / 5 := by
  rw [bgch_vol_cell ha hah hW σ, bgcArea, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num; ring

theorem bgch_integral_cell {a h : ℕ} (ha : 2 ≤ a) (hah : a < h) (Φ : (ℕ → ℕ) → ZMod 5 → ℂ) :
    ∫ x, bgcCell a h Φ x =
      ∑ W ∈ bgcWords a h, ∑ σ : ZMod 5, ((bgcArea W a h / 5 : ℝ) : ℂ) * Φ W σ := by
  set S : (ℕ → ℕ) → ZMod 5 → Set (UnitAddTorus (Fin 2)) := fun W σ =>
    {x | (fun i => 5 * bgcLift x i) ∈ bgcCellSet a h W σ}
  have hSm : ∀ W σ, MeasurableSet (S W σ) := fun W σ =>
    (bgcCellSet_meas ha hah W σ).preimage
      (measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp bgcLift_measurable).const_mul 5)
  have hrep : ∀ x, bgcCell a h Φ x =
      ∑ W ∈ bgcWords a h, ∑ σ : ZMod 5, (S W σ).indicator (fun _ => Φ W σ) x := by
    intro x
    unfold bgcCell
    rw [bgcG_eq_sum ha hah]
    rfl
  simp_rw [hrep]
  rw [integral_finset_sum _ fun W _ => integrable_finset_sum _ fun σ _ =>
    (integrable_const _).indicator (hSm W σ)]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [integral_finset_sum _ fun σ _ => (integrable_const _).indicator (hSm W σ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_indicator_const _ (hSm W σ), Measure.real,
    bgch_vol_cell_real ha hah ((mem_bgcWords ha hah).mp hW) σ, Complex.real_smul]

/-- Paper: `cllt:bgcompare`, the Haar side: the joint readout of several heights under Haar
measure on `𝕋²` (the points `A^{h₀ − h_l} x`) is the finite sum over the legal words on
`[lo, h₀)` and the five sheets with the weights `area(w)/5`. -/
theorem bgch_integral {lo h0 : ℕ} (hlo : 2 ≤ lo) (hlh : lo < h0) {j : ℕ} (lo' h' : Fin j → ℕ)
    (g : Fin j → (ℕ → ℕ) → ZMod 5 → ℂ) (h1 : ∀ l, lo ≤ lo' l) (h2 : ∀ l, lo' l < h' l)
    (h3 : ∀ l, h' l ≤ h0) :
    ∫ x, ∏ l, bgcCell (lo' l) (h' l) (g l) (bgcAT^[h0 - h' l] x) =
      ∑ W ∈ bgcWords lo h0, ∑ σ : ZMod 5,
        ((bgcArea W lo h0 / 5 : ℝ) : ℂ) * bgcPhi lo' h' g h0 W σ := by
  rw [integral_congr_ae (bgch_ae hlo hlh lo' h' g h1 h2 h3), bgch_integral_cell hlo hlh]

end GelfondSarnak.LocalLaws
