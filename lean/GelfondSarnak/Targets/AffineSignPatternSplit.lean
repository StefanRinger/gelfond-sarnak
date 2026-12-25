module

public import GelfondSarnak.Targets.AffineSignPatterns
public import Mathlib.Data.Finset.Sigma

@[expose] public section

/-! # Actual deletion and contraction of affine sign patterns

A prefix cell with both strict last signs meets the actual last zero
hyperplane. Thus a prefix not realized on that hyperplane has at most
one extension, while every remaining prefix has at most three. The
resulting count includes all exact zero faces, without a counting premise.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Targets

/-- The actual possible last signs over one fixed prefix sign pattern. -/
def affineSignExtensions {ι Row : Type*} [Fintype ι]
    (forms : Row → RealAffineForm ι) (last : RealAffineForm ι)
    (pattern : Row → AffineSign) : Finset AffineSign :=
  Finset.univ.filter (fun sign => ∃ x : ι → ℝ,
    affineSign (last.eval x) = sign ∧ x ∈ affineSignCell forms pattern)

/-- Paper: b:cons-few-words.
An extension is exactly a last sign realized at an actual prefix point. -/
@[simp] theorem mem_affineSignExtensions {ι Row : Type*} [Fintype ι]
    (forms : Row → RealAffineForm ι) (last : RealAffineForm ι)
    (pattern : Row → AffineSign) (sign : AffineSign) :
    sign ∈ affineSignExtensions forms last pattern ↔
      ∃ x : ι → ℝ, affineSign (last.eval x) = sign ∧ x ∈ affineSignCell forms pattern := by
  simp only [affineSignExtensions, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Paper: b:cons-few-words.
Opposite strict last signs in the same actual cell give a zero point in
that cell. The explicit parameter is b/(b-a), where a<0<b are the two
actual last-form values. The point is (1-t)*y+t*x. -/
theorem affineSignCell_zero_of_opposite {ι Row : Type*} [Fintype ι]
    (forms : Row → RealAffineForm ι) (last : RealAffineForm ι)
    (pattern : Row → AffineSign) {x y : ι → ℝ}
    (hx : x ∈ affineSignCell forms pattern) (hy : y ∈ affineSignCell forms pattern)
    (hnegative : last.eval x < 0) (hpositive : 0 < last.eval y) :
    ∃ z : ι → ℝ, last.eval z = 0 ∧ z ∈ affineSignCell forms pattern := by
  let a := last.eval x
  let b := last.eval y
  have ha : a < 0 := hnegative
  have hb : 0 < b := hpositive
  have hden : 0 < b - a := by linarith
  let t := b / (b - a)
  have ht0 : 0 ≤ t := div_nonneg hb.le hden.le
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  refine ⟨(fun i => (1 - t) * y i + t * x i), ?_,
    affineSignCell_combination forms pattern hy hx ht0 ht1⟩
  rw [RealAffineForm.eval_combination]
  change (1 - t) * b + t * a = 0
  dsimp only [t]
  field_simp [hden.ne']
  <;> ring

/-- Paper: b:cons-few-words.
The zero last sign is possible exactly for the prefix patterns attained
on the actual zero hyperplane. -/
theorem zero_mem_affineSignExtensions_iff {ι Row : Type*} [Fintype ι] [Fintype Row]
    (forms : Row → RealAffineForm ι) (last : RealAffineForm ι)
    (pattern : Row → AffineSign) :
    AffineSign.zero ∈ affineSignExtensions forms last pattern ↔
      pattern ∈ affineSignPatternsOnZero forms last := by
  rw [mem_affineSignExtensions, mem_affineSignPatternsOnZero]
  constructor
  · rintro ⟨x, hzero, hx⟩
    exact ⟨x, (affineSign_eq_zero_iff _).mp hzero, hx⟩
  · rintro ⟨x, hzero, hx⟩
    exact ⟨x, (affineSign_eq_zero_iff _).mpr hzero, hx⟩

/-- Paper: b:cons-few-words.
Away from the actual zero-hyperplane prefixes, the last sign is unique. -/
theorem affineSignExtensions_card_le_one {ι Row : Type*} [Fintype ι] [Fintype Row]
    (forms : Row → RealAffineForm ι) (last : RealAffineForm ι)
    (pattern : Row → AffineSign) (hnot : pattern ∉ affineSignPatternsOnZero forms last) :
    (affineSignExtensions forms last pattern).card ≤ 1 := by
  have hzero : AffineSign.zero ∉ affineSignExtensions forms last pattern := by
    intro hz
    exact hnot ((zero_mem_affineSignExtensions_iff forms last pattern).mp hz)
  have hopposite (hneg : AffineSign.negative ∈ affineSignExtensions forms last pattern)
      (hpos : AffineSign.positive ∈ affineSignExtensions forms last pattern) : False := by
    obtain ⟨x, hxlast, hx⟩ := (mem_affineSignExtensions forms last pattern _).mp hneg
    obtain ⟨y, hylast, hy⟩ := (mem_affineSignExtensions forms last pattern _).mp hpos
    exact hnot ((mem_affineSignPatternsOnZero forms last pattern).mpr
      (affineSignCell_zero_of_opposite forms last pattern hx hy
        ((affineSign_eq_negative_iff _).mp hxlast) ((affineSign_eq_positive_iff _).mp hylast)))
  apply Finset.card_le_one.mpr
  intro a ha b hb
  cases a with
  | zero => exact False.elim (hzero ha)
  | negative =>
      cases b with
      | zero => exact False.elim (hzero hb)
      | negative => rfl
      | positive => exact False.elim (hopposite ha hb)
  | positive =>
      cases b with
      | zero => exact False.elim (hzero hb)
      | negative => exact False.elim (hopposite hb ha)
      | positive => rfl

/-- Paper: b:cons-few-words.
Every actual prefix has at most one last sign plus the two signs charged
to its presence on the actual zero hyperplane. -/
theorem affineSignExtensions_card_le {ι Row : Type*} [Fintype ι] [Fintype Row]
    (forms : Row → RealAffineForm ι) (last : RealAffineForm ι)
    (pattern : Row → AffineSign) :
    (affineSignExtensions forms last pattern).card ≤
      1 + if pattern ∈ affineSignPatternsOnZero forms last then 2 else 0 := by
  by_cases hzero : pattern ∈ affineSignPatternsOnZero forms last
  · have hcard := Finset.card_le_univ (affineSignExtensions forms last pattern)
    simpa only [affineSign_card, if_pos hzero] using hcard
  · simpa only [if_neg hzero, Nat.add_zero] using
      affineSignExtensions_card_le_one forms last pattern hzero

/-- Paper: b:cons-few-words.
The complete actual pattern family is counted exactly by its genuine
prefix patterns and actual last-sign fibers. -/
theorem affineSignPatterns_append_card_eq_sum {ι Row : Type*}
    [Fintype ι] [Fintype Row] (forms : Row → RealAffineForm ι) (last : RealAffineForm ι) :
    (affineSignPatterns (affineAppendForms forms last)).card =
      ∑ pattern ∈ affineSignPatterns forms, (affineSignExtensions forms last pattern).card := by
  have hcard : (affineSignPatterns (affineAppendForms forms last)).card =
      ((affineSignPatterns forms).sigma (affineSignExtensions forms last)).card := by
    apply Finset.card_bij
      (fun pattern _ => (⟨(fun row => pattern (some row)), pattern none⟩ :
        Σ _pattern : Row → AffineSign, AffineSign))
    · intro pattern hpattern
      obtain ⟨x, hx⟩ := (mem_affineSignPatterns _ pattern).mp hpattern
      have hprefix : x ∈ affineSignCell forms (fun row => pattern (some row)) := by
        intro row
        exact hx (some row)
      have hlast : affineSign (last.eval x) = pattern none := hx none
      exact Finset.mem_sigma.mpr
        ⟨(mem_affineSignPatterns forms _).mpr ⟨x, hprefix⟩,
          (mem_affineSignExtensions forms last _ _).mpr ⟨x, hlast, hprefix⟩⟩
    · intro a _ b _ heq
      have hprefix : (fun row => a (some row)) = (fun row => b (some row)) :=
        congrArg Sigma.fst heq
      have hlast : a none = b none :=
        congrArg (fun pair : Σ _pattern : Row → AffineSign, AffineSign => pair.2) heq
      funext row
      cases row with
      | none => exact hlast
      | some row => exact congrFun hprefix row
    · rintro ⟨pre, sign⟩ hpair
      obtain ⟨x, hlast, hprefix⟩ :=
        (mem_affineSignExtensions forms last pre sign).mp (Finset.mem_sigma.mp hpair).2
      let pattern : Option Row → AffineSign := fun row =>
        match row with
        | none => sign
        | some i => pre i
      refine ⟨pattern, (mem_affineSignPatterns _ pattern).mpr ⟨x, ?_⟩, ?_⟩
      · intro row
        cases row with
        | none => exact hlast
        | some row => exact hprefix row
      · rfl
  rw [hcard, Finset.card_sigma]

/-- Paper: b:cons-few-words.
Adding the actual last form obeys deletion/contraction with every zero
face retained: old patterns plus twice the actual zero-hyperplane patterns. -/
theorem affineSignPatterns_append_card_le {ι Row : Type*} [Fintype ι] [Fintype Row]
    (forms : Row → RealAffineForm ι) (last : RealAffineForm ι) :
    (affineSignPatterns (affineAppendForms forms last)).card ≤
      (affineSignPatterns forms).card + 2 * (affineSignPatternsOnZero forms last).card := by
  have hfilter : (affineSignPatterns forms).filter
      (fun pattern => pattern ∈ affineSignPatternsOnZero forms last) =
      affineSignPatternsOnZero forms last := by
    ext pattern
    simp only [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hpattern
      exact ⟨affineSignPatternsOnZero_subset forms last hpattern, hpattern⟩
  have hsumZero : (∑ pattern ∈ affineSignPatterns forms,
      if pattern ∈ affineSignPatternsOnZero forms last then 2 else 0) =
      2 * (affineSignPatternsOnZero forms last).card := by
    rw [← Finset.sum_filter, hfilter]
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [affineSignPatterns_append_card_eq_sum]
  calc
    _ ≤ ∑ pattern ∈ affineSignPatterns forms,
        (1 + if pattern ∈ affineSignPatternsOnZero forms last then 2 else 0) :=
      Finset.sum_le_sum (fun pattern _ => affineSignExtensions_card_le forms last pattern)
    _ = _ := by
      rw [Finset.sum_add_distrib, hsumZero]
      simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]

/-- Paper: b:cons-few-words.
A genuinely constant last form adds no pattern, including when its value
is exactly zero. The original prefix patterns are unchanged in number. -/
theorem affineSignPatterns_append_card_of_constant {ι Row : Type*}
    [Fintype ι] [Fintype Row] (forms : Row → RealAffineForm ι) (last : RealAffineForm ι)
    (hconstant : ∀ x : ι → ℝ, last.eval x = last.constant) :
    (affineSignPatterns (affineAppendForms forms last)).card = (affineSignPatterns forms).card := by
  have hextension (pattern : Row → AffineSign) (hpattern : pattern ∈ affineSignPatterns forms) :
      affineSignExtensions forms last pattern = {affineSign last.constant} := by
    ext sign
    rw [mem_affineSignExtensions, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hlast, _⟩
      rw [hconstant x] at hlast
      exact hlast.symm
    · intro hsign
      obtain ⟨x, hx⟩ := (mem_affineSignPatterns forms pattern).mp hpattern
      exact ⟨x, by rw [hconstant x]; exact hsign.symm, hx⟩
  rw [affineSignPatterns_append_card_eq_sum]
  calc
    _ = ∑ _pattern ∈ affineSignPatterns forms, 1 := by
      apply Finset.sum_congr rfl
      intro pattern hpattern
      rw [hextension pattern hpattern, Finset.card_singleton]
    _ = _ := by simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]

end GelfondSarnak.Targets
