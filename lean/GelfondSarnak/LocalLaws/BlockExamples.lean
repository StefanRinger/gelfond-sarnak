import GelfondSarnak.LocalLaws.BlockMarkovB

/-!
# The one-digit case and the span examples

Paper, Appendix `pisot-laws.tex`, Section `cllt:block-statement` and after
`cllt:blockvariance`:
* `blockOneDigit_holds : BlockOneDigitStatement`: for `m = 1`, `F(u) = u_0`:
  `μ = 1/(φ²+1)`, `v = φ³/(φ²+1)³` (explicit Poisson solution `blockOneH` and uniqueness);
* `blockSpanExamples_holds : BlockSpanExamplesStatement`: the count of `101` and the count of
  ones satisfy the span condition, twice the count of ones does not.
-/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak.LocalLaws
open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio
open Classical

/-! ### The one-digit case -/

/-- The word `1` of length one. -/
def blockOneW : BlockState 1 :=
  ⟨fun _ => 1, (mem_blockStates _).2 ⟨fun _ => le_rfl, fun t t' h => by
    have := t.2; have := t'.2; omega⟩⟩

lemma blockOne_univ : (univ : Finset (BlockState 1)) = {blockZero 1, blockOneW} := by
  ext u
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  have hu := (blockState_legal u).1 0
  have hfun : ∀ a : ℕ, u.1 0 = a → u.1 = fun _ => a := fun a ha => by
    funext t; rw [Subsingleton.elim t 0, ha]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hu with h | h
  · exact Or.inl (Subtype.ext (hfun 0 h))
  · exact Or.inr (Subtype.ext (hfun 1 h))

lemma blockZero_ne_one : blockZero 1 ≠ blockOneW := by
  intro h; have := congrFun (congrArg Subtype.val h) 0; simp [blockZero, blockOneW] at this

lemma blockOne_sum (f : BlockState 1 → ℝ) : ∑ u, f u = f (blockZero 1) + f blockOneW := by
  rw [blockOne_univ, sum_pair blockZero_ne_one]

lemma blockOne_pi (u : BlockState 1) : blockPi 1 u = fibStat (u.1 0) := by
  rw [blockPi_eq, blockFirst_succ, blockCP_eq]; simp

lemma blockOne_M (u u' : BlockState 1) : blockM 1 u u' = fibTrans (u.1 0) (u'.1 0) := by
  rw [blockM_apply, blockLast_succ, blockLast_succ]
  have e : Fin.last 0 = 0 := rfl
  rw [e]
  by_cases he : BlockEdge u.1 u'.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
    have : blockLast u.1 = 1 ∧ blockLast u'.1 = 1 := by
      by_contra hc
      exact he ⟨fun t t' h => by have := t.2; have := t'.2; omega, hc⟩
    rw [blockLast_succ, blockLast_succ, e] at this
    rw [this.1, this.2]; simp [fibTrans]

/-- The one-digit score. -/
def blockOneF : (Fin 1 → ℕ) → ℤ := fun u => (u 0 : ℤ)

lemma blockOne_mu : blockMu 1 blockOneF = 1 / (φ ^ 2 + 1) := by
  unfold blockMu
  rw [blockOne_sum]
  simp only [blockOne_pi, blockOneF, blockZero, blockOneW]
  simp [fibStat]

/-- The explicit Poisson solution for `m = 1`: `h(0) = -μ(1-μ)`, `h(1) = (1-μ)²`. -/
def blockOneH (u : BlockState 1) : ℝ :=
  if u.1 0 = 0 then -(1 / (φ ^ 2 + 1)) * (1 - 1 / (φ ^ 2 + 1)) else (1 - 1 / (φ ^ 2 + 1)) ^ 2

lemma blockOne_poisson : BlockPoissonSol 1 blockOneF blockOneH := by
  have hsq := Real.goldenRatio_sq
  have hne := Real.goldenRatio_ne_zero
  have hpos : (0 : ℝ) < φ ^ 2 + 1 := by positivity
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = 1 / (φ ^ 2 + 1) := ⟨_, rfl⟩
  have hμ : μ * (φ ^ 2 + 1) = 1 := by rw [hμdef]; field_simp
  have hinv : φ⁻¹ = φ - 1 := inv_eq_of_mul_eq_one_right (by linear_combination hsq)
  have h1mu : 1 - μ = μ * φ ^ 2 := by linear_combination (-1 : ℝ) * hμ
  have hmv : ∀ u : BlockState 1, (blockM 1).mulVec blockOneH u =
      fibTrans (u.1 0) 0 * blockOneH (blockZero 1) + fibTrans (u.1 0) 1 * blockOneH blockOneW := by
    intro u
    simp only [Matrix.mulVec, dotProduct]
    rw [blockOne_sum, blockOne_M, blockOne_M]; rfl
  have hz : blockOneH (blockZero 1) = -μ * (1 - μ) := by simp [blockOneH, blockZero, hμdef]
  have ho : blockOneH blockOneW = (1 - μ) ^ 2 := by simp [blockOneH, blockOneW, hμdef]
  have hmuF : blockMu 1 blockOneF = μ := by rw [hμdef]; exact blockOne_mu
  refine ⟨fun u => ?_, ?_⟩
  · rw [hmv, hmuF, hz, ho]
    have hu := (blockState_legal u).1 0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hu with h | h
    · have hu0 : u = blockZero 1 := Subtype.ext (by funext t; rw [Subsingleton.elim t 0, h]; rfl)
      rw [hu0, hz]
      simp only [blockZero, blockOneF, fibTrans, ↓reduceIte, one_ne_zero, Nat.cast_zero, hinv]
      have e : (2 - φ) * (1 - μ) = μ := by
        rw [h1mu]; linear_combination μ * (1 - φ) * hsq
      linear_combination (-1 : ℝ) * e - (1 - μ) ^ 2 * hsq
    · have hu1 : u = blockOneW := Subtype.ext (by funext t; rw [Subsingleton.elim t 0, h]; rfl)
      rw [hu1, ho]
      simp only [blockOneW, blockOneF, fibTrans, one_ne_zero, ↓reduceIte, Nat.cast_one]
      ring
  · rw [blockOne_sum, blockOne_pi, blockOne_pi, hz, ho]
    simp only [blockZero, blockOneW, fibStat, ↓reduceIte, one_ne_zero]
    have e0 : φ ^ 2 / (φ ^ 2 + 1) = 1 - μ := by rw [h1mu, hμdef]; ring
    rw [e0, ← hμdef]; ring

/-- Paper: the one-digit example after cllt:blockvariance. -/
theorem blockOneDigit_holds : BlockOneDigitStatement := by
  have hsq := Real.goldenRatio_sq
  have hpos : (0 : ℝ) < φ ^ 2 + 1 := by positivity
  refine ⟨blockOne_mu, ?_⟩
  change blockVar 1 blockOneF = _
  have hP := blockPoisson_unique (le_refl 1) blockOneF _ _ (blockPoisson_spec (le_refl 1) blockOneF)
    blockOne_poisson
  rw [blockVar_formula (le_refl 1), hP]
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = 1 / (φ ^ 2 + 1) := ⟨_, rfl⟩
  have hμ : μ * (φ ^ 2 + 1) = 1 := by rw [hμdef]; field_simp
  have h1mu : 1 - μ = μ * φ ^ 2 := by linear_combination (-1 : ℝ) * hμ
  have h12 : 1 - 2 * μ = μ * φ := by linear_combination (-1 : ℝ) * hμ + μ * hsq
  have hPe := blockOne_poisson.1
  have hmv : ∀ u, (blockM 1).mulVec blockOneH u = blockOneH u - blockOneF u.1 + μ := by
    intro u; have := hPe u; rw [blockOne_mu, ← hμdef] at this; linarith
  rw [blockOne_sum, hmv, hmv, blockOne_pi, blockOne_pi]
  have hz : blockOneH (blockZero 1) = -μ * (1 - μ) := by simp [blockOneH, blockZero, hμdef]
  have ho : blockOneH blockOneW = (1 - μ) ^ 2 := by simp [blockOneH, blockOneW, hμdef]
  rw [hz, ho]
  simp only [blockZero, blockOneW, blockOneF, fibStat, ↓reduceIte, one_ne_zero, Nat.cast_zero,
    Nat.cast_one, Int.cast_zero, Int.cast_one]
  have e0 : φ ^ 2 / (φ ^ 2 + 1) = 1 - μ := by rw [h1mu, hμdef]; ring
  rw [e0, ← hμdef]
  have e1 : (1 - μ) * ((-μ * (1 - μ)) ^ 2 - (-μ * (1 - μ) - 0 + μ) ^ 2) +
      μ * (((1 - μ) ^ 2) ^ 2 - ((1 - μ) ^ 2 - 1 + μ) ^ 2) = μ * (1 - μ) * (1 - 2 * μ) := by ring
  rw [e1, h1mu, h12, div_eq_mul_inv, ← inv_pow, ← one_div, ← hμdef]; ring

/-! ### The span examples -/

lemma blockIso_single {m : ℕ} (F : (Fin m → ℕ) → ℤ) (w : ℤ → ℕ) (i₀ : ℤ)
    (h : ∀ i, i ≠ i₀ → F (fun t : Fin m => w (i + t)) = blockBeta m F) :
    blockIso m F w = F (fun t : Fin m => w (i₀ + t)) - blockBeta m F := by
  unfold blockIso
  exact finsum_eq_single _ i₀ fun i hi => by rw [h i hi, sub_self]

/-- The word `1` at position `0`. -/
def blockW1 : ℤ → ℕ := fun i => if i = 0 then 1 else 0

lemma blockW1_fin : FibFinWord blockW1 := by
  refine ⟨fun i => by unfold blockW1; split_ifs <;> norm_num, fun i => ?_, ?_⟩
  · rintro ⟨h1, h2⟩; unfold blockW1 at h1 h2
    split_ifs at h1 h2; omega
  · refine (Set.finite_singleton (0 : ℤ)).subset fun i hi => ?_
    simp only [Function.mem_support, blockW1, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hi
    exact hi

/-- The word `101` at positions `0, 1, 2`. -/
def blockW101 : ℤ → ℕ := fun i => if i = 0 ∨ i = 2 then 1 else 0

lemma blockW101_fin : FibFinWord blockW101 := by
  refine ⟨fun i => by unfold blockW101; split_ifs <;> norm_num, fun i => ?_, ?_⟩
  · rintro ⟨h1, h2⟩; unfold blockW101 at h1 h2
    split_ifs at h1 h2; omega
  · refine (Set.finite_Icc (0 : ℤ) 2).subset fun i hi => ?_
    simp only [Function.mem_support, blockW101, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hi
    simp only [Set.mem_Icc]; omega

/-- Paper: the examples in cllt:block-statement. -/
theorem blockSpanExamples_holds : BlockSpanExamplesStatement := by
  refine ⟨fun D hD => ?_, fun D hD => ?_, fun hspan => ?_⟩
  · have := hD _ blockW101_fin
    rw [blockIso_single _ _ 0 (fun i hi => ?_)] at this
    · have e1 : (fun t : Fin 3 => blockW101 (0 + t)) = ![1, 0, 1] := by
        funext t; fin_cases t <;> simp [blockW101]
      have e2 : blockBeta 3 (fun u => if u = ![1, 0, 1] then 1 else 0) = 0 := by
        unfold blockBeta
        have : (fun _ : Fin 3 => (0 : ℕ)) ≠ ![1, 0, 1] := fun h => by
          have := congrFun h 0; simp at this
        simp [this]
      rw [e1, e2] at this
      simp only [↓reduceIte, sub_zero] at this
      exact isUnit_of_dvd_one this
    · unfold blockBeta
      have hz : (fun _ : Fin 3 => (0 : ℕ)) ≠ ![1, 0, 1] := fun h => by
        have := congrFun h 0; simp at this
      have hne : (fun t : Fin 3 => blockW101 (i + t)) ≠ ![1, 0, 1] := by
        intro h
        have h0 : blockW101 (i + (((0 : Fin 3) : ℕ) : ℤ)) = 1 := by rw [congrFun h 0]; rfl
        have h2 : blockW101 (i + (((2 : Fin 3) : ℕ) : ℤ)) = 1 := by rw [congrFun h 2]; rfl
        have a0 : ∀ j, blockW101 j = 1 → j = 0 ∨ j = 2 := fun j hj => by
          unfold blockW101 at hj
          split_ifs at hj with hh
          exact hh
        have e0 : (((0 : Fin 3) : ℕ) : ℤ) = 0 := rfl
        have e2 : (((2 : Fin 3) : ℕ) : ℤ) = 2 := rfl
        rw [e0] at h0; rw [e2] at h2
        have := a0 _ h0; have := a0 _ h2
        omega
      simp only [hne, hz, ↓reduceIte]
  · have := hD _ blockW1_fin
    rw [blockIso_single _ _ 0 (fun i hi => ?_)] at this
    · simp [blockW1, blockBeta] at this
      exact isUnit_of_dvd_one this
    · simp [blockW1, blockBeta, hi]
  · have h2 : ¬ IsUnit (2 : ℤ) := by
      rw [Int.isUnit_iff]; omega
    refine h2 (hspan 2 fun w hw => ?_)
    unfold blockIso blockBeta
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    have hfin : (Function.support fun i : ℤ => ((w (i + ((0 : Fin 1) : ℕ)) : ℕ) : ℤ)).Finite := by
      refine hw.2.2.subset fun i hi => ?_
      simp only [Function.mem_support, Fin.val_zero, Nat.cast_zero, add_zero, ne_eq,
        Nat.cast_eq_zero] at hi ⊢
      exact hi
    rw [← mul_finsum' _ 2 hfin]
    exact dvd_mul_right _ _

end GelfondSarnak.LocalLaws
