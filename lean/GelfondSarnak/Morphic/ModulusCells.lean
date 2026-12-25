import GelfondSarnak.Morphic.ModulusGraph

/-!
# Integrals of increments over cells

Paper, subsection d:returns, proof of Lemma d:local-modulus: "For the column `H_z(t)` of
full-interval values, splitting at a fixed depth `l` and using (d:graph-self) gives
(d:modulus-recursion) […]. The discarded crossing terms are nonnegative."

* `incrG`, `fullInt`, `cutPt`, `cellSum`: the increment `|G(x+t) − G(x)|`, the full-interval
  integral `∫_0^{r_a−t}`, the cell boundaries `Λ^{-l}P_l(a,i)r` and the sum of the inner cell
  integrals over the first `j` cells;
* `integral_cell`: the integral over pairs inside one depth-`l` cell of type `b` is
  `Λ^{-l}ρ^{-l}∫_0^{r_b−Λ^lt}|ΔF_{S^{-l}z,b}|`;
* `prefix_integral_bounds`: `∫_0^{e_j} = Σ_{i<j}(inner cell integrals) + crossing`,
  crossing terms in `[0, 2Kt]` each;
* `fullInt_bounds`, `partial_integral_bounds`: the full interval and an arbitrary end
  point inside a cell.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable {D : MorphicPresentation}

/-- The bound `K/(ρ − 1)` of the graphs. -/
def gBound (D : MorphicPresentation) (ρ C₀ : ℝ) {n : ℕ} (v : Fin n → D.Letter → ℂ) : ℝ :=
  D.iterConst C₀ v / (ρ - 1)

/-- The increment `|G(x+t) − G(x)|`. -/
def incrG (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ) (ρ : ℝ) {n : ℕ}
    (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (a : D.Letter) (z : Fin n → ℂ) (t x : ℝ) : ℝ :=
  |D.graphG a₀ Λ r ρ ζ v a z (x + t) - D.graphG a₀ Λ r ρ ζ v a z x|

/-- The full-interval integral `∫_0^{r_a − t}|F(x+t) − F(x)| dx`. -/
def fullInt (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ) (ρ : ℝ) {n : ℕ}
    (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (a : D.Letter) (z : Fin n → ℂ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(r a - t), D.incrG a₀ Λ r ρ ζ v a z t x

/-- The cell boundary `e_i = Λ^{-l}P_l(a,i)r`. -/
def cutPt (D : MorphicPresentation) (Λ : ℝ) (r : D.Letter → ℝ) (l : ℕ) (a : D.Letter) (i : ℕ) :
    ℝ :=
  D.rowVal (D.prefixRow l a i) r / Λ ^ l

open Classical in
/-- The inner cell integral of a letter: `Λ^{-l}ρ^{-l}∫_0^{r_b−Λ^lt}|ΔF_{S^{-l}z,b}|` if `b` is
active, `0` otherwise. -/
def cellTerm (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ) (ρ : ℝ)
    {n : ℕ} (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (l : ℕ) (z : Fin n → ℂ) (t : ℝ)
    (b : D.Letter) : ℝ :=
  if D.Active a₀ b then
    (Λ ^ l)⁻¹ * ((ρ ^ l)⁻¹ * D.fullInt a₀ Λ r ρ ζ v b (rotZ ζ (-(l : ℤ)) z) (Λ ^ l * t))
  else 0

/-- The sum of the inner cell integrals over the first `j` cells of depth `l`. -/
def cellSum (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ) (ρ : ℝ)
    {n : ℕ} (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (l : ℕ) (a : D.Letter) (z : Fin n → ℂ)
    (t : ℝ) (j : ℕ) : ℝ :=
  (((D.letterIter l a).take j).map (D.cellTerm a₀ Λ r ρ ζ v l z t)).sum

section Cells

variable {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} {ρ : ℝ} {n : ℕ} {ζ : Fin n → ℂ}
  {v : Fin n → D.Letter → ℂ} {C₀ : ℝ}

theorem gBound_nonneg (hρ : 1 < ρ) : 0 ≤ D.gBound ρ C₀ v :=
  div_nonneg (D.iterConst_nonneg C₀ v) (by linarith)

theorem incrG_nonneg (a : D.Letter) (z : Fin n → ℂ) (t x : ℝ) :
    0 ≤ D.incrG a₀ Λ r ρ ζ v a z t x := abs_nonneg _

theorem incrG_le (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) {z : Fin n → ℂ}
    (hz : z ∈ orbitZ ζ) (t x : ℝ) : D.incrG a₀ Λ r ρ ζ v a z t x ≤ 2 * D.gBound ρ C₀ v := by
  unfold incrG gBound
  have h1 := abs_graphG_le hP hρ hζ hC₀ ha hz (x + t)
  have h2 := abs_graphG_le hP hρ hζ hC₀ ha hz x
  have := abs_sub (D.graphG a₀ Λ r ρ ζ v a z (x + t)) (D.graphG a₀ Λ r ρ ζ v a z x)
  linarith

theorem measurable_incrG (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) {z : Fin n → ℂ}
    (hz : z ∈ orbitZ ζ) (t : ℝ) : Measurable (D.incrG a₀ Λ r ρ ζ v a z t) := by
  have hG := measurable_graphG hP hρ hζ hC₀ ha hz
  exact continuous_abs.measurable.comp ((hG.comp (measurable_add_const t)).sub hG)

theorem intervalIntegrable_incrG (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ)
    (hζ : ∀ i, ‖ζ i‖ = 1) (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) (t u w : ℝ) :
    IntervalIntegrable (D.incrG a₀ Λ r ρ ζ v a z t) volume u w := by
  refine (intervalIntegrable_const (c := 2 * D.gBound ρ C₀ v)).mono_fun'
    (measurable_incrG hP hρ hζ hC₀ ha hz t).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  show ‖D.incrG a₀ Λ r ρ ζ v a z t x‖ ≤ 2 * D.gBound ρ C₀ v
  rw [Real.norm_eq_abs, abs_of_nonneg (incrG_nonneg a z t x)]
  exact incrG_le hP hρ hζ hC₀ ha hz t x

theorem integral_incrG_nonneg {a : D.Letter} {z : Fin n → ℂ} {t u w : ℝ} (huw : u ≤ w) :
    0 ≤ ∫ x in u..w, D.incrG a₀ Λ r ρ ζ v a z t x :=
  intervalIntegral.integral_nonneg huw fun x _ => incrG_nonneg a z t x

theorem integral_incrG_le (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) {z : Fin n → ℂ}
    (hz : z ∈ orbitZ ζ) {t u w : ℝ} (huw : u ≤ w) :
    ∫ x in u..w, D.incrG a₀ Λ r ρ ζ v a z t x ≤ 2 * D.gBound ρ C₀ v * (w - u) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := w)
    (C := 2 * D.gBound ρ C₀ v) (f := D.incrG a₀ Λ r ρ ζ v a z t) fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (incrG_nonneg a z t x)]
      exact incrG_le hP hρ hζ hC₀ ha hz t x
  rw [abs_of_nonneg (by linarith)] at h
  exact (le_abs_self _).trans h

theorem integral_incrG_mono {a : D.Letter} {z : Fin n → ℂ} (hP : D.PerronVec a₀ Λ r)
    (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1) (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) (ha : D.Active a₀ a)
    (hz : z ∈ orbitZ ζ) {t c u w d : ℝ} (hcu : c ≤ u) (huw : u ≤ w) (hwd : w ≤ d) :
    ∫ x in u..w, D.incrG a₀ Λ r ρ ζ v a z t x ≤ ∫ x in c..d, D.incrG a₀ Λ r ρ ζ v a z t x :=
  intervalIntegral.integral_mono_interval hcu huw hwd
    (ae_of_all _ fun x => incrG_nonneg a z t x)
    (intervalIntegrable_incrG hP hρ hζ hC₀ ha hz t c d)

/-- Paper, proof of Lemma d:local-modulus: pairs inside one depth-`l` cell of type `b`
contribute `Λ^{-l}ρ^{-l}∫_0^{r_b−Λ^lt}|F_{S^{-l}z,b}(y+Λ^lt) − F_{S^{-l}z,b}(y)|dy`, by
(d:graph-self) and the affine change of variable. -/
theorem integral_cell (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) {l π : ℕ}
    {b : D.Letter} (hπ : (D.letterIter l a)[π]? = some b) (hb : D.Active a₀ b)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) {t : ℝ} (ht0 : 0 ≤ t) (ht : Λ ^ l * t ≤ r b) :
    ∫ x in (D.rowVal (D.prefixRow l a π) r / Λ ^ l)..((D.rowVal (D.prefixRow l a π) r + r b) /
        Λ ^ l - t), D.incrG a₀ Λ r ρ ζ v a z t x =
      (Λ ^ l)⁻¹ * ((ρ ^ l)⁻¹ * D.fullInt a₀ Λ r ρ ζ v b (rotZ ζ (-(l : ℤ)) z) (Λ ^ l * t)) := by
  have hΛl : 0 < Λ ^ l := pow_pos hP.pos_Λ l
  have hρl : 0 < ρ ^ l := pow_pos (by linarith) l
  set s := D.rowVal (D.prefixRow l a π) r with hs
  have hend := cell_end_le hP ha hπ
  have hs0 : 0 ≤ s := by
    rw [hs, D.rowVal_prefixRow_eq]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact hP.nonneg c
  have hle : s / Λ ^ l ≤ (s + r b) / Λ ^ l - t := by
    rw [le_sub_iff_add_le, div_add' _ _ _ hΛl.ne', div_le_div_iff_of_pos_right hΛl]
    linarith
  have hcongr : ∫ x in (s / Λ ^ l)..((s + r b) / Λ ^ l - t), D.incrG a₀ Λ r ρ ζ v a z t x =
      ∫ x in (s / Λ ^ l)..((s + r b) / Λ ^ l - t), (ρ ^ l)⁻¹ *
        D.incrG a₀ Λ r ρ ζ v b (rotZ ζ (-(l : ℤ)) z) (Λ ^ l * t) (Λ ^ l * x - s) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    set y := Λ ^ l * x - s with hy
    have hx1 : s / Λ ^ l < x := hx.1
    have hx2 : x < (s + r b) / Λ ^ l - t := hx.2
    rw [div_lt_iff₀ hΛl] at hx1
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hΛl] at hx2
    have hy0 : 0 < y := by rw [hy]; linarith
    have hyT : y + Λ ^ l * t < r b := by rw [hy]; nlinarith
    have hT0 : 0 ≤ Λ ^ l * t := mul_nonneg hΛl.le ht0
    have ex : x = (s + y) / Λ ^ l := by rw [hy]; field_simp; ring
    have ext : x + t = (s + (y + Λ ^ l * t)) / Λ ^ l := by rw [hy]; field_simp; ring
    have hxa0 : 0 ≤ x := by rw [ex]; exact div_nonneg (by linarith) hΛl.le
    have hxta : x + t < r a := by
      rw [ext, div_lt_iff₀ hΛl]
      linarith
    unfold incrG
    rw [graphG_of_mem hxa0 (by linarith), graphG_of_mem (by linarith) hxta,
      graphG_of_mem (by linarith) hyT, graphG_of_mem hy0.le (by linarith), ext]
    rw [ex, graphF_cell_sub hP hρ hζ hC₀ ha hπ hb hz (by linarith) hyT hy0.le (by linarith),
      abs_mul, abs_of_pos (inv_pos.2 hρl)]
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (f := D.incrG a₀ Λ r ρ ζ v b (rotZ ζ (-(l : ℤ)) z)
      (Λ ^ l * t)) hΛl.ne' s]
  have e1 : Λ ^ l * (s / Λ ^ l) - s = 0 := by field_simp; ring
  have e2 : Λ ^ l * ((s + r b) / Λ ^ l - t) - s = r b - Λ ^ l * t := by field_simp; ring
  rw [e1, e2, smul_eq_mul]
  unfold fullInt
  ring

theorem cutPt_zero (l : ℕ) (a : D.Letter) : D.cutPt Λ r l a 0 = 0 := by
  simp [cutPt, rowVal_prefixRow_eq]

theorem cutPt_succ {l : ℕ} {a b : D.Letter} {i : ℕ} (hi : (D.letterIter l a)[i]? = some b) :
    D.cutPt Λ r l a (i + 1) = (D.rowVal (D.prefixRow l a i) r + r b) / Λ ^ l := by
  unfold cutPt
  rw [D.rowVal_prefixRow_succ hi r]

theorem cutPt_length (hP : D.PerronVec a₀ Λ r) {a : D.Letter} (ha : D.Active a₀ a) (l : ℕ) :
    D.cutPt Λ r l a (D.letterIter l a).length = r a := by
  unfold cutPt
  rw [D.rowVal_prefixRow_eq, List.take_length,
    D.sum_letterIter_eq hP.zero hP.eig (Or.inl ha) l]
  exact mul_div_cancel_left₀ (r a) (pow_pos hP.pos_Λ l).ne'

theorem cellSum_succ {l : ℕ} {a b : D.Letter} {i : ℕ} (hi : (D.letterIter l a)[i]? = some b)
    (z : Fin n → ℂ) (t : ℝ) :
    D.cellSum a₀ Λ r ρ ζ v l a z t (i + 1) =
      D.cellSum a₀ Λ r ρ ζ v l a z t i + D.cellTerm a₀ Λ r ρ ζ v l z t b := by
  unfold cellSum
  rw [List.take_add_one, hi]
  simp

/-- Paper, proof of Lemma d:local-modulus, the splitting at depth `l`: the integral over the
first `j` cells is the sum of the inner cell integrals plus crossing terms in `[0, 2Kt]`. -/
theorem prefix_integral_bounds (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) (l : ℕ)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ b, D.Active a₀ b → Λ ^ l * t ≤ r b) :
    ∀ j ≤ (D.letterIter l a).length,
      D.cellSum a₀ Λ r ρ ζ v l a z t j ≤
        ∫ x in (0 : ℝ)..(D.cutPt Λ r l a j), D.incrG a₀ Λ r ρ ζ v a z t x ∧
      ∫ x in (0 : ℝ)..(D.cutPt Λ r l a j), D.incrG a₀ Λ r ρ ζ v a z t x ≤
        D.cellSum a₀ Λ r ρ ζ v l a z t j + j * (2 * D.gBound ρ C₀ v * t) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [cellSum, cutPt_zero]
  | succ j ih =>
    intro hj
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hlt : j < (D.letterIter l a).length := by omega
    set b := (D.letterIter l a)[j] with hbdef
    have hjb : (D.letterIter l a)[j]? = some b := List.getElem?_eq_getElem hlt
    have hΛl : 0 < Λ ^ l := pow_pos hP.pos_Λ l
    rw [cellSum_succ hjb, cutPt_succ hjb]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_incrG hP hρ hζ hC₀ ha hz t 0 (D.cutPt Λ r l a j))
      (intervalIntegrable_incrG hP hρ hζ hC₀ ha hz t (D.cutPt Λ r l a j)
        ((D.rowVal (D.prefixRow l a j) r + r b) / Λ ^ l))
    rw [← hadd]
    have hcast : ((j + 1 : ℕ) : ℝ) * (2 * D.gBound ρ C₀ v * t) =
        j * (2 * D.gBound ρ C₀ v * t) + 2 * D.gBound ρ C₀ v * t := by push_cast; ring
    rw [hcast]
    by_cases hb : D.Active a₀ b
    · have hterm : D.cellTerm a₀ Λ r ρ ζ v l z t b = (Λ ^ l)⁻¹ * ((ρ ^ l)⁻¹ *
          D.fullInt a₀ Λ r ρ ζ v b (rotZ ζ (-(l : ℤ)) z) (Λ ^ l * t)) := by
        unfold cellTerm
        rw [if_pos hb]
      rw [hterm]
      have hcell := integral_cell hP hρ hζ hC₀ ha hjb hb hz ht0 (ht b hb)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_incrG hP hρ hζ hC₀ ha hz t (D.cutPt Λ r l a j)
          ((D.rowVal (D.prefixRow l a j) r + r b) / Λ ^ l - t))
        (intervalIntegrable_incrG hP hρ hζ hC₀ ha hz t
          ((D.rowVal (D.prefixRow l a j) r + r b) / Λ ^ l - t)
          ((D.rowVal (D.prefixRow l a j) r + r b) / Λ ^ l))
      unfold cutPt at hsplit ⊢
      rw [← hsplit, hcell]
      have c0 := integral_incrG_nonneg (a₀ := a₀) (Λ := Λ) (r := r) (ρ := ρ) (ζ := ζ) (v := v)
        (a := a) (z := z) (t := t) (show (D.rowVal (D.prefixRow l a j) r + r b) / Λ ^ l - t ≤
          (D.rowVal (D.prefixRow l a j) r + r b) / Λ ^ l by linarith)
      have c1 := integral_incrG_le hP hρ hζ hC₀ ha hz (t := t)
        (show (D.rowVal (D.prefixRow l a j) r + r b) / Λ ^ l - t ≤
          (D.rowVal (D.prefixRow l a j) r + r b) / Λ ^ l by linarith)
      unfold cutPt at ih1 ih2
      constructor
      · linarith
      · have : (D.rowVal (D.prefixRow l a j) r + r b) / Λ ^ l -
            ((D.rowVal (D.prefixRow l a j) r + r b) / Λ ^ l - t) = t := by ring
        rw [this] at c1
        linarith
    · have hterm : D.cellTerm a₀ Λ r ρ ζ v l z t b = 0 := by
        unfold cellTerm
        rw [if_neg hb]
      have hrb : r b = 0 := hP.zero b hb
      rw [hterm, hrb]
      simp only [add_zero]
      have : (D.rowVal (D.prefixRow l a j) r) / Λ ^ l = D.cutPt Λ r l a j := rfl
      rw [this, intervalIntegral.integral_same, add_zero]
      have h2 : 0 ≤ 2 * D.gBound ρ C₀ v * t :=
        mul_nonneg (mul_nonneg (by norm_num) (gBound_nonneg hρ)) ht0
      constructor
      · exact ih1
      · linarith

/-- The full interval: `|∫_0^{r_a−t} − Σ(inner cell integrals)| ≤ (n+1)2Kt`. -/
theorem fullInt_bounds (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) (l : ℕ)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ b, D.Active a₀ b → Λ ^ l * t ≤ r b) :
    |D.fullInt a₀ Λ r ρ ζ v a z t -
        D.cellSum a₀ Λ r ρ ζ v l a z t (D.letterIter l a).length| ≤
      ((D.letterIter l a).length + 1) * (2 * D.gBound ρ C₀ v * t) := by
  obtain ⟨h1, h2⟩ := prefix_integral_bounds hP hρ hζ hC₀ ha l hz ht0 ht _ le_rfl
  rw [cutPt_length hP ha l] at h1 h2
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_incrG hP hρ hζ hC₀ ha hz t 0 (r a - t))
    (intervalIntegrable_incrG hP hρ hζ hC₀ ha hz t (r a - t) (r a))
  have c0 := integral_incrG_nonneg (a₀ := a₀) (Λ := Λ) (r := r) (ρ := ρ) (ζ := ζ) (v := v)
    (a := a) (z := z) (t := t) (show r a - t ≤ r a by linarith)
  have c1 := integral_incrG_le hP hρ hζ hC₀ ha hz (t := t) (show r a - t ≤ r a by linarith)
  rw [show r a - (r a - t) = t by ring] at c1
  unfold fullInt
  rw [abs_le]
  constructor <;> nlinarith

/-- An end point `u` inside the cell `j`: `Σ_{i<j} ≤ ∫_0^u ≤ Σ_{i<j} + (j+1)2Kt + (cell j)`. -/
theorem partial_integral_bounds (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a) (l : ℕ)
    {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ b, D.Active a₀ b → Λ ^ l * t ≤ r b) {j : ℕ} {b : D.Letter}
    (hjb : (D.letterIter l a)[j]? = some b) {u : ℝ} (hu0 : D.cutPt Λ r l a j ≤ u)
    (hu1 : u ≤ D.cutPt Λ r l a (j + 1)) :
    D.cellSum a₀ Λ r ρ ζ v l a z t j ≤ ∫ x in (0 : ℝ)..u, D.incrG a₀ Λ r ρ ζ v a z t x ∧
      ∫ x in (0 : ℝ)..u, D.incrG a₀ Λ r ρ ζ v a z t x ≤
        D.cellSum a₀ Λ r ρ ζ v l a z t j + (j + 1) * (2 * D.gBound ρ C₀ v * t) +
          D.cellTerm a₀ Λ r ρ ζ v l z t b := by
  have hlt : j < (D.letterIter l a).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hjb
    cases hjb
  obtain ⟨h1, h2⟩ := prefix_integral_bounds hP hρ hζ hC₀ ha l hz ht0 ht j hlt.le
  obtain ⟨h3, h4⟩ := prefix_integral_bounds hP hρ hζ hC₀ ha l hz ht0 ht (j + 1) hlt
  rw [cellSum_succ hjb] at h3 h4
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_incrG hP hρ hζ hC₀ ha hz t 0 (D.cutPt Λ r l a j))
    (intervalIntegrable_incrG hP hρ hζ hC₀ ha hz t (D.cutPt Λ r l a j) u)
  have hadd' := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_incrG hP hρ hζ hC₀ ha hz t 0 u)
    (intervalIntegrable_incrG hP hρ hζ hC₀ ha hz t u (D.cutPt Λ r l a (j + 1)))
  have c0 := integral_incrG_nonneg (a₀ := a₀) (Λ := Λ) (r := r) (ρ := ρ) (ζ := ζ) (v := v)
    (a := a) (z := z) (t := t) hu0
  have c1 := integral_incrG_nonneg (a₀ := a₀) (Λ := Λ) (r := r) (ρ := ρ) (ζ := ζ) (v := v)
    (a := a) (z := z) (t := t) hu1
  push_cast at h4
  constructor <;> linarith

end Cells

end MorphicPresentation

end

end GelfondSarnak.Morphic
