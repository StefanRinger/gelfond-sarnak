module

public import GelfondSarnak.Foundation.CharactersCore
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! # Exact finite subdivisions of upper-height bands -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

/-- A nonempty real height interval; the paper uses the convention `(lower, upper]`. -/
structure HeightBand where
  lower : ℝ
  upper : ℝ
  lower_lt_upper : lower < upper

/-- The positive width of a height band. -/
def HeightBand.width (I : HeightBand) : ℝ := I.upper - I.lower

/-- Paper: `b:window-tree`, every height band has positive width. -/
theorem HeightBand.width_pos (I : HeightBand) : 0 < I.width := sub_pos.2 I.lower_lt_upper

/-- Paper: `b:window-tree`, the exact number `ceil(20w/γ)` of children. -/
def subdivisionCount (width gamma : ℝ) : ℕ := ⌈20 * width / gamma⌉₊

/-- Paper: `b:window-tree`, every positive band has a positive number of children. -/
theorem subdivisionCount_pos {width gamma : ℝ} (hw : 0 < width) (hγ : 0 < gamma) :
    0 < subdivisionCount width gamma := Nat.ceil_pos.2 (by positivity)

/-- Paper: `b:window-tree`, the common child width is at most `γ/20`. -/
theorem subdivision_width_le {width gamma : ℝ} (hw : 0 < width) (hγ : 0 < gamma) :
    width / (subdivisionCount width gamma : ℝ) ≤ gamma / 20 := by
  have hn : (0 : ℝ) < subdivisionCount width gamma := by
    exact_mod_cast subdivisionCount_pos hw hγ
  have hceil : 20 * width / gamma ≤ (subdivisionCount width gamma : ℝ) := Nat.le_ceil _
  have hh := (div_le_iff₀ hγ).1 hceil
  apply (div_le_iff₀ hn).2
  nlinarith

/-- Paper: `b:window-tree`, if `w≥γ`, every child width is at least `γ/21`. -/
theorem le_subdivision_width {width gamma : ℝ} (hγ : 0 < gamma) (hw : gamma ≤ width) :
    gamma / 21 ≤ width / (subdivisionCount width gamma : ℝ) := by
  have hwpos : 0 < width := hγ.trans_le hw
  have hn : (0 : ℝ) < subdivisionCount width gamma := by
    exact_mod_cast subdivisionCount_pos hwpos hγ
  have hceil : (subdivisionCount width gamma : ℝ) < 20 * width / gamma + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmul := mul_lt_mul_of_pos_right hceil hγ
  have heq : (20 * width / gamma + 1) * gamma = 20 * width + gamma := by field_simp
  rw [heq] at hmul
  apply (le_div_iff₀ hn).2
  nlinarith

/-- A subdivision endpoint before any rounding to a digit grid. -/
def subdivisionEndpoint (I : HeightBand) (gamma : ℝ) (j : ℕ) : ℝ :=
  I.lower + (j : ℝ) * (I.width / subdivisionCount I.width gamma)

/-- Paper: `b:window-tree`, successive endpoints are separated by the common child width. -/
theorem subdivisionEndpoint_succ_sub (I : HeightBand) (gamma : ℝ) (j : ℕ) :
    subdivisionEndpoint I gamma (j + 1) - subdivisionEndpoint I gamma j =
      I.width / subdivisionCount I.width gamma := by
  simp only [subdivisionEndpoint, Nat.cast_add, Nat.cast_one]
  ring

/-- Paper: `b:window-tree`, the first endpoint is the original lower endpoint. -/
theorem subdivisionEndpoint_zero (I : HeightBand) (gamma : ℝ) :
    subdivisionEndpoint I gamma 0 = I.lower := by simp [subdivisionEndpoint]

/-- Paper: `b:window-tree`, the last endpoint is the original upper endpoint. -/
theorem subdivisionEndpoint_last (I : HeightBand) {gamma : ℝ} (hγ : 0 < gamma) :
    subdivisionEndpoint I gamma (subdivisionCount I.width gamma) = I.upper := by
  have hn : (subdivisionCount I.width gamma : ℝ) ≠ 0 := by
    exact_mod_cast (subdivisionCount_pos I.width_pos hγ).ne'
  dsimp only [subdivisionEndpoint]
  rw [mul_div_cancel₀ _ hn]
  dsimp only [HeightBand.width]
  ring

/-- Paper: `b:window-tree`, the subdivision endpoints increase strictly. -/
theorem subdivisionEndpoint_strictMono (I : HeightBand) {gamma : ℝ} (hγ : 0 < gamma) :
    StrictMono (subdivisionEndpoint I gamma) := by
  have hn : (0 : ℝ) < subdivisionCount I.width gamma := by
    exact_mod_cast subdivisionCount_pos I.width_pos hγ
  intro i j hij
  have hijR : (i : ℝ) < j := by exact_mod_cast hij
  dsimp only [subdivisionEndpoint]
  exact add_lt_add_right (mul_lt_mul_of_pos_right hijR (div_pos I.width_pos hn)) _

/-- The child interval with its original group and base supplied separately by the tree. -/
def childBand (I : HeightBand) {gamma : ℝ} (hγ : 0 < gamma)
    (j : Fin (subdivisionCount I.width gamma)) : HeightBand where
  lower := subdivisionEndpoint I gamma j
  upper := subdivisionEndpoint I gamma (j + 1)
  lower_lt_upper := subdivisionEndpoint_strictMono I hγ (by omega)

/-- Paper: `b:window-tree`, the child width is exactly the original width divided by the child
count. -/
theorem childBand_width (I : HeightBand) {gamma : ℝ} (hγ : 0 < gamma)
    (j : Fin (subdivisionCount I.width gamma)) :
    (childBand I hγ j).width = I.width / subdivisionCount I.width gamma :=
  subdivisionEndpoint_succ_sub I gamma j

/-- Paper: `b:window-tree`, every child lies in its parent band. -/
theorem childBand_subset (I : HeightBand) {gamma : ℝ} (hγ : 0 < gamma)
    (j : Fin (subdivisionCount I.width gamma)) :
    Set.Ioc (childBand I hγ j).lower (childBand I hγ j).upper ⊆ Set.Ioc I.lower I.upper := by
  intro x hx
  have hm := (subdivisionEndpoint_strictMono I hγ).monotone
  have hlo : I.lower ≤ (childBand I hγ j).lower := by
    simpa only [childBand, subdivisionEndpoint_zero] using hm (Nat.zero_le j.val)
  have hhi : (childBand I hγ j).upper ≤ I.upper := by
    simpa only [childBand, subdivisionEndpoint_last I hγ] using hm (Nat.succ_le_of_lt j.isLt)
  exact ⟨hlo.trans_lt hx.1, hx.2.trans hhi⟩

/-- Paper: `b:window-tree`, the exact width interval asserted in the parameter chain. -/
theorem childBand_width_bounds (I : HeightBand) {gamma : ℝ} (hγ : 0 < gamma)
    (hwidth : gamma ≤ I.width) (j : Fin (subdivisionCount I.width gamma)) :
    gamma / 21 ≤ (childBand I hγ j).width ∧ (childBand I hγ j).width ≤ gamma / 20 := by
  rw [childBand_width]
  exact ⟨le_subdivision_width hγ hwidth, subdivision_width_le I.width_pos hγ⟩

/-- Paper: `b:window-tree`, the child bands cover every height of the parent band. -/
theorem childBand_cover (I : HeightBand) {gamma : ℝ} (hγ : 0 < gamma) {x : ℝ}
    (hx : x ∈ Set.Ioc I.lower I.upper) :
    ∃ j : Fin (subdivisionCount I.width gamma),
      x ∈ Set.Ioc (childBand I hγ j).lower (childBand I hγ j).upper := by
  let n := subdivisionCount I.width gamma
  let step := I.width / (n : ℝ)
  have hn : (0 : ℝ) < n := by exact_mod_cast subdivisionCount_pos I.width_pos hγ
  have hstep : 0 < step := div_pos I.width_pos hn
  let u := (x - I.lower) / step
  have hu : 0 < u := div_pos (sub_pos.2 hx.1) hstep
  have hun : u ≤ n := by
    apply (div_le_iff₀ hstep).2
    have heq : (n : ℝ) * step = I.width := mul_div_cancel₀ _ hn.ne'
    rw [heq]
    dsimp only [HeightBand.width]
    linarith [hx.2]
  let k := ⌈u⌉₊
  have hkpos : 0 < k := Nat.ceil_pos.2 hu
  have hkn : k ≤ n := Nat.ceil_le.2 hun
  have hklo : (k : ℝ) - 1 < u := by
    have hh := Nat.ceil_lt_add_one hu.le
    change (⌈u⌉₊ : ℝ) - 1 < u
    linarith
  have hkhi : u ≤ (k : ℝ) := Nat.le_ceil u
  let j : Fin n := ⟨k - 1, by omega⟩
  have hjnext : j.val + 1 = k := by dsimp [j]; omega
  have hjcast : (j.val : ℝ) = (k : ℝ) - 1 := by
    have hh : j.val + 1 = k := hjnext
    exact_mod_cast (show (j.val : ℤ) = (k : ℤ) - 1 by omega)
  refine ⟨j, ?_, ?_⟩
  · change I.lower + (j.val : ℝ) * step < x
    rw [hjcast]
    have hh := (lt_div_iff₀ hstep).1 hklo
    linarith
  · change x ≤ I.lower + ((j.val + 1 : ℕ) : ℝ) * step
    rw [hjnext]
    have hh := (div_le_iff₀ hstep).1 hkhi
    linarith

/-- Paper: `b:window-tree`, distinct child bands are disjoint with the retained half-open
convention. -/
theorem childBand_disjoint (I : HeightBand) {gamma : ℝ} (hγ : 0 < gamma)
    {i j : Fin (subdivisionCount I.width gamma)} (hne : i ≠ j) :
    Disjoint (Set.Ioc (childBand I hγ i).lower (childBand I hγ i).upper)
      (Set.Ioc (childBand I hγ j).lower (childBand I hγ j).upper) := by
  have hm := (subdivisionEndpoint_strictMono I hγ).monotone
  apply Set.disjoint_left.2
  intro x hxi hxj
  have hneval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hneval with hij | hji
  · have hh := hm (Nat.succ_le_of_lt hij)
    change (childBand I hγ i).upper ≤ (childBand I hγ j).lower at hh
    exact (not_lt_of_ge (hxi.2.trans hh)) hxj.1
  · have hh := hm (Nat.succ_le_of_lt hji)
    change (childBand I hγ j).upper ≤ (childBand I hγ i).lower at hh
    exact (not_lt_of_ge (hxj.2.trans hh)) hxi.1

end GelfondSarnak.Parameters
