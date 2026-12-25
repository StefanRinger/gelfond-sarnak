import GelfondSarnak.MorphicInputs.PerronFrobenius
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Perron's theorem for positive matrices (proof of `PerronPositive`)

Mathlib has the definitions of irreducible and primitive matrices but not the Perron–Frobenius
theorem; here Perron's theorem for strictly positive matrices is proved directly:

* existence (Collatz–Wielandt): the largest `t` with `A x ≥ t x` for some `x` in the simplex is
  attained by compactness, and at the maximum `A x = t x` (otherwise `A` applied once more gives a
  strictly larger `t`) (`exists_pos_eigen`);
* uniqueness of the positive eigenvector up to multiples (subtract the largest multiple keeping
  the vector nonnegative) (`eq_smul_of_eigen`);
* the left eigenvector from the transpose, with the same eigenvalue (pairing with `x`);
* algebraic multiplicity one: the maximal generalized eigenspace is the line of `x`, because
  `(A − Λ)² u = 0` forces `(A − Λ) u = 0` (pair with the positive left eigenvector), and its
  dimension is the root multiplicity of the characteristic polynomial
  (`LinearMap.finrank_maxGenEigenspace_eq`).
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
theorem mulVec_pos_of_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) {y : ι → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hne : y ≠ 0) (i : ι) : 0 < (A *ᵥ y) i := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  simp only [mulVec, dotProduct]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hA i k).le (hy k))
    ⟨j, Finset.mem_univ j, mul_pos (hA i j) (lt_of_le_of_ne (hy j) (Ne.symm hj))⟩

omit [DecidableEq ι] in
/-- Existence of a positive eigenvalue with a positive eigenvector (Collatz–Wielandt). -/
theorem exists_pos_eigen {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = r • x := by
  classical
  set C : ℝ := ∑ i, ∑ j, A i j with hC
  set S : Set (ℝ × (ι → ℝ)) :=
    {p | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧ ∀ i, p.1 * p.2 i ≤ (A *ᵥ p.2) i} with hS
  -- `t ≤ C` on `S`
  have hbound : ∀ p ∈ S, p.1 ≤ C := by
    rintro ⟨t, x⟩ ⟨ht, hx, hsum, hle⟩
    have h1 : ∑ i, t * x i ≤ ∑ i, (A *ᵥ x) i := Finset.sum_le_sum fun i _ => hle i
    rw [← Finset.mul_sum, hsum, mul_one] at h1
    refine h1.trans ?_
    simp only [mulVec, dotProduct]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hxj : x j ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => hx k) (Finset.mem_univ j)
    calc A i j * x j ≤ A i j * 1 := mul_le_mul_of_nonneg_left hxj (hA i j).le
      _ = A i j := mul_one _
  have hclosed : IsClosed S := by
    have hc : Continuous fun x : ι → ℝ => A *ᵥ x := continuous_const.matrix_mulVec continuous_id
    have e : S = {p : ℝ × (ι → ℝ) | 0 ≤ p.1} ∩ ((⋂ i, {p : ℝ × (ι → ℝ) | 0 ≤ p.2 i}) ∩
        ({p : ℝ × (ι → ℝ) | ∑ i, p.2 i = 1} ∩
          ⋂ i, {p : ℝ × (ι → ℝ) | p.1 * p.2 i ≤ (A *ᵥ p.2) i})) := by
      ext p
      simp only [hS, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e]
    refine IsClosed.inter (isClosed_le continuous_const continuous_fst) ?_
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const
      ((continuous_apply i).comp continuous_snd)) ?_
    refine IsClosed.inter (isClosed_eq (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_snd) continuous_const) ?_
    exact isClosed_iInter fun i => isClosed_le (continuous_fst.mul
      ((continuous_apply i).comp continuous_snd))
      ((continuous_apply i).comp (hc.comp continuous_snd))
  have hsub : S ⊆ Set.Icc ((0 : ℝ), (0 : ι → ℝ)) (C, fun _ => (1 : ℝ)) := by
    intro p hp
    have hb := hbound p hp
    obtain ⟨ht, hx, hsum, -⟩ := hp
    refine ⟨⟨ht, fun i => hx i⟩, ⟨hb, fun i => ?_⟩⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => hx k) (Finset.mem_univ i)
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hne : S.Nonempty := by
    refine ⟨(0, fun _ => 1 / (Fintype.card ι : ℝ)), le_rfl, fun i => by positivity, ?_, ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
      field_simp
    · intro i
      simp only [zero_mul]
      exact (mulVec_pos_of_nonneg hA (fun _ => by positivity) (by
        intro h
        have := congrFun h (Classical.arbitrary ι)
        simp only [Pi.zero_apply, one_div, inv_eq_zero, Nat.cast_eq_zero] at this
        exact Fintype.card_ne_zero this) i).le
  obtain ⟨⟨r, x⟩, hpS, hmax⟩ := hcompact.exists_isMaxOn hne continuous_fst.continuousOn
  obtain ⟨hr0, hx0, hxsum, hxle⟩ := hpS
  have hxne : x ≠ 0 := by
    intro h
    rw [h] at hxsum
    simp at hxsum
  -- at the maximum, `A x = r x`
  have heig : A *ᵥ x = r • x := by
    by_contra hneq
    set y := A *ᵥ x - r • x with hy
    have hy0 : ∀ i, 0 ≤ y i := fun i => by
      simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hxle i]
    have hyne : y ≠ 0 := fun h => hneq (sub_eq_zero.1 h)
    set x' := A *ᵥ x with hx'
    have hx'pos : ∀ i, 0 < x' i := mulVec_pos_of_nonneg hA hx0 hxne
    have hAy : ∀ i, 0 < (A *ᵥ y) i := mulVec_pos_of_nonneg hA hy0 hyne
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ
      (fun i => (A *ᵥ y) i / x' i) Finset.univ_nonempty
    set ε := (A *ᵥ y) i₀ / x' i₀ with hε
    have hεpos : 0 < ε := div_pos (hAy i₀) (hx'pos i₀)
    have hAx' : ∀ i, (r + ε) * x' i ≤ (A *ᵥ x') i := by
      intro i
      have h1 : A *ᵥ x' = r • x' + A *ᵥ y := by
        rw [hy, mulVec_sub, mulVec_smul]; abel
      have h2 : ε ≤ (A *ᵥ y) i / x' i := hi₀ i (Finset.mem_univ i)
      rw [le_div_iff₀ (hx'pos i)] at h2
      rw [h1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    set s := ∑ i, x' i with hs
    have hspos : 0 < s := Finset.sum_pos (fun i _ => hx'pos i) Finset.univ_nonempty
    have hmem : (r + ε, s⁻¹ • x') ∈ S := by
      refine ⟨by linarith, fun i => ?_, ?_, fun i => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 hspos.le) (hx'pos i).le
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hs]
        exact inv_mul_cancel₀ hspos.ne'
      · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have := hAx' i
        have hinv : 0 < s⁻¹ := inv_pos.2 hspos
        nlinarith
    have := hmax hmem
    change r + ε ≤ r at this
    linarith
  -- positivity of `r` and `x`
  have hAx : ∀ i, 0 < (A *ᵥ x) i := mulVec_pos_of_nonneg hA hx0 hxne
  obtain ⟨j, hj⟩ : ∃ j, 0 < x j := by
    by_contra h
    push Not at h
    exact hxne (funext fun i => le_antisymm (h i) (hx0 i))
  have hrpos : 0 < r := by
    have := hAx j
    rw [heig] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    by_contra hr
    push Not at hr
    nlinarith
  refine ⟨r, hrpos, x, fun i => ?_, heig⟩
  have := hAx i
  rw [heig] at this
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact pos_of_mul_pos_right this hrpos.le

omit [DecidableEq ι] in
/-- Every eigenvector for the Perron eigenvalue is a multiple of the positive one. -/
theorem eq_smul_of_eigen {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) {r : ℝ} {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hAx : A *ᵥ x = r • x) {v : ι → ℝ} (hv : A *ᵥ v = r • v) : ∃ c : ℝ, v = c • x := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => v i / x i)
    Finset.univ_nonempty
  set c := v i₀ / x i₀ with hc
  refine ⟨c, ?_⟩
  set w := v - c • x with hw
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    have := hi₀ i (Finset.mem_univ i)
    rw [div_le_div_iff₀ (hx i₀) (hx i)] at this
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc]
    rw [div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ (hx i₀)]
    linarith
  have hwi₀ : w i₀ = 0 := by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc]
    field_simp [(hx i₀).ne']
    ring
  have hAw : A *ᵥ w = r • w := by
    rw [hw, mulVec_sub, mulVec_smul, hv, hAx, smul_sub, smul_comm c r x]
  by_contra hne
  have hwne : w ≠ 0 := fun h => hne (by rw [← sub_eq_zero]; exact h)
  have := mulVec_pos_of_nonneg hA hw0 hwne i₀
  rw [hAw] at this
  simp [hwi₀] at this

/-- Perron's theorem for positive matrices: `PerronPositive` holds. -/
theorem perronPositive_holds : PerronPositive := by
  intro ι _ _ _ A hA
  obtain ⟨r, hr, x, hx, hAx⟩ := exists_pos_eigen hA
  have hAT : ∀ i j, 0 < Aᵀ i j := fun i j => hA j i
  obtain ⟨r', -, ℓ, hℓ, hATℓ⟩ := exists_pos_eigen hAT
  have hℓA : ℓ ᵥ* A = r' • ℓ := by rw [← mulVec_transpose]; exact hATℓ
  have hdot : 0 < ℓ ⬝ᵥ x :=
    Finset.sum_pos (fun i _ => mul_pos (hℓ i) (hx i)) Finset.univ_nonempty
  have hrr : r' = r := by
    have h1 : ℓ ⬝ᵥ (A *ᵥ x) = (ℓ ᵥ* A) ⬝ᵥ x := dotProduct_mulVec ℓ A x
    rw [hAx, hℓA, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
    exact (mul_right_cancel₀ hdot.ne' h1).symm
  rw [hrr] at hℓA hATℓ
  have hxne : x ≠ 0 := fun h => by
    have := hx (Classical.arbitrary ι)
    rw [h] at this
    exact lt_irrefl 0 this
  refine ⟨r, hr, ⟨x, hx, hAx, fun v hv => eq_smul_of_eigen hA hx hAx hv⟩,
    ⟨ℓ, hℓ, hℓA, fun v hv => eq_smul_of_eigen hAT hℓ hATℓ (by rw [mulVec_transpose]; exact hv)⟩,
    ?_⟩
  -- algebraic multiplicity one
  set f : Module.End ℝ (ι → ℝ) := Matrix.toLin' A with hfdef
  set g : Module.End ℝ (ι → ℝ) := f - r • (1 : Module.End ℝ (ι → ℝ)) with hgdef
  have hf : ∀ u, g u = A *ᵥ u - r • u := by
    intro u
    simp [hgdef, hfdef, Matrix.toLin'_apply]
  have key2 : ∀ u, A *ᵥ (A *ᵥ u - r • u) - r • (A *ᵥ u - r • u) = 0 → A *ᵥ u - r • u = 0 := by
    intro u hu
    have hw : A *ᵥ (A *ᵥ u - r • u) = r • (A *ᵥ u - r • u) := sub_eq_zero.1 hu
    obtain ⟨c, hc⟩ := eq_smul_of_eigen hA hx hAx hw
    have h0 : ℓ ⬝ᵥ (A *ᵥ u - r • u) = 0 := by
      rw [dotProduct_sub, dotProduct_mulVec, hℓA, smul_dotProduct, dotProduct_smul, sub_self]
    rw [hc, dotProduct_smul, smul_eq_mul] at h0
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hdot.ne'
    rw [hc, hc0, zero_smul]
  have hiter : ∀ k u, (g ^ (k + 1)) u = 0 → g u = 0 := by
    intro k
    induction k with
    | zero => intro u hu; simpa using hu
    | succ k ih =>
      intro u hu
      apply ih
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hf, hf] at hu
      have := key2 _ hu
      rw [pow_succ', Module.End.mul_apply, hf]
      exact this
  have hmax : f.maxGenEigenspace r = Submodule.span ℝ {x} := by
    apply le_antisymm
    · intro u hu
      rw [Module.End.mem_maxGenEigenspace] at hu
      obtain ⟨k, hk⟩ := hu
      cases k with
      | zero =>
        simp only [pow_zero, Module.End.one_apply] at hk
        rw [hk]
        exact Submodule.zero_mem _
      | succ k =>
        have h1 := hiter k u hk
        rw [hf] at h1
        obtain ⟨c, hc⟩ := eq_smul_of_eigen hA hx hAx (sub_eq_zero.1 h1)
        rw [hc]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Module.End.mem_maxGenEigenspace]
      exact ⟨1, by rw [pow_one, ← hgdef, hf, hAx, sub_self]⟩
  rw [← Matrix.charpoly_toLin', ← hfdef, ← LinearMap.finrank_maxGenEigenspace_eq, hmax,
    finrank_span_singleton hxne]

end GelfondSarnak.MorphicInputs
