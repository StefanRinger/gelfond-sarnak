import GelfondSarnak.Geometry.GridScales

/-! # Empty gaps and the exact asymmetric rounding of local Taylor degrees -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PowerTransfer

open scoped BigOperators

/-- Paper: b:sp-powerscales. Among `d+2` disjoint consecutive gaps one misses all `d+1` ceiling
defects. -/
theorem exists_empty_degree_gap (d : ℕ) (v : Fin (d + 3) → ℝ) (hv : StrictAnti v)
    (defect : Fin (d + 1) → ℝ) :
    ∃ j : Fin (d + 2), ∀ h : Fin (d + 1),
      ¬ (v j.succ < defect h ∧ defect h ≤ v j.castSucc) := by
  classical
  by_contra hn
  push_neg at hn
  choose f hf using hn
  have hdisjoint {i j : Fin (d + 2)} (hij : i < j) : f i ≠ f j := by
    intro heq
    have hindex : i.succ ≤ j.castSucc := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
    have horder := hv.antitone hindex
    have hi := hf i
    have hj := hf j
    rw [heq] at hi
    linarith
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with hij' | hij' | hij'
    · exact False.elim (hdisjoint hij' hij)
    · exact hij'
    · exact False.elim (hdisjoint hij' hij.symm)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Paper: b:sp-gap. Round upward only when the ceiling defect lies below the empty gap. -/
def roundedDegree (lowerGap x : ℝ) : ℤ :=
  if (⌈x⌉ : ℝ) - x ≤ lowerGap then ⌈x⌉ else ⌊x⌋

/-- Paper: b:sp-gap. The chosen integer degree retains both the small lower error and the fixed
upper margin. -/
theorem roundedDegree_bounds {lowerGap upperGap x : ℝ}
    (hlower : 0 ≤ lowerGap) (hupper : upperGap ≤ 1)
    (hempty : ¬ (lowerGap < (⌈x⌉ : ℝ) - x ∧ (⌈x⌉ : ℝ) - x ≤ upperGap)) :
    -lowerGap ≤ x - (roundedDegree lowerGap x : ℝ) ∧
      x - (roundedDegree lowerGap x : ℝ) ≤ 1 - upperGap := by
  by_cases hclose : (⌈x⌉ : ℝ) - x ≤ lowerGap
  · simp only [roundedDegree, if_pos hclose]
    have hceil := Int.le_ceil x
    constructor <;> linarith
  · have hgap : upperGap < (⌈x⌉ : ℝ) - x := by
      by_contra hn
      exact hempty ⟨lt_of_not_ge hclose, le_of_not_gt hn⟩
    have hnonint : x ∉ Set.range (Int.cast : ℤ → ℝ) := by
      rintro ⟨z, rfl⟩
      simp only [Int.ceil_intCast, sub_self] at hclose
      exact hclose hlower
    have hceil := (Int.ceil_eq_floor_add_one_iff_notMem x).2 hnonint
    have hceilreal := congrArg (fun z : ℤ => (z : ℝ)) hceil
    simp only [Int.cast_add, Int.cast_one] at hceilreal
    simp only [roundedDegree, if_neg hclose]
    have hfloor := Int.floor_le x
    constructor <;> linarith

/-- Paper: b:sp-gap. Nonnegative exponents give nonnegative rounded degrees. -/
theorem roundedDegree_nonneg {lowerGap x : ℝ} (hx : 0 ≤ x) : 0 ≤ roundedDegree lowerGap x := by
  unfold roundedDegree
  split
  · exact Int.ceil_nonneg hx
  · exact Int.floor_nonneg.mpr hx

/-- Paper: b:sp-gap. The selected degree dominates every lower Taylor degree after subtracting its
column index. -/
theorem roundedDegree_column_bound {lowerGap upperGap c rho : ℝ} (h : ℕ)
    (hlower : 0 ≤ lowerGap) (hupper : upperGap ≤ 1)
    (hgap0 : ¬ (lowerGap < (⌈c * rho⌉ : ℝ) - c * rho ∧
      (⌈c * rho⌉ : ℝ) - c * rho ≤ upperGap))
    (hgaph : ¬ (lowerGap < (⌈(c - h) * rho⌉ : ℝ) - (c - h) * rho ∧
      (⌈(c - h) * rho⌉ : ℝ) - (c - h) * rho ≤ upperGap))
    (hmargin : lowerGap < upperGap + (h : ℝ) * (rho - 1)) :
    roundedDegree lowerGap ((c - h) * rho) ≤ roundedDegree lowerGap (c * rho) - (h : ℤ) := by
  have hzero := roundedDegree_bounds hlower hupper hgap0
  have hcol := roundedDegree_bounds hlower hupper hgaph
  have hstrict : (roundedDegree lowerGap ((c - h) * rho) : ℝ) <
      (roundedDegree lowerGap (c * rho) : ℝ) - h + 1 := by
    nlinarith
  have hint : roundedDegree lowerGap ((c - h) * rho) <
      roundedDegree lowerGap (c * rho) - (h : ℤ) + 1 := by exact_mod_cast hstrict
  omega

end GelfondSarnak.PowerTransfer
