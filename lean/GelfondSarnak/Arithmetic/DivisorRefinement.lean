import GelfondSarnak.Targets.Common
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Divisibility.Basic

/-! Ordered factorizations and their simultaneous refinement. -/

set_option autoImplicit false

open scoped BigOperators

namespace GelfondSarnak
namespace Arithmetic

noncomputable section

/-- An ordered factorization into a fixed number of positive natural factors. -/
abbrev OrderedFactorization (r n : ℕ) :=
  { factors : Fin r → ℕ // (∀ i, 0 < factors i) ∧ (∏ i : Fin r, factors i) = n }

/-- Every factor of a positive ordered factorization is at most the product. -/
theorem orderedFactorization_le {r n : ℕ} (factors : OrderedFactorization r n) (i : Fin r) :
    factors.val i ≤ n := by
  have hn : 0 < n := by
    rw [← factors.property.2]
    exact Finset.prod_pos fun j _ => factors.property.1 j
  have hdiv : factors.val i ∣ n :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (dvd_of_eq factors.property.2)
  exact Nat.le_of_dvd hn hdiv

/-- The factorization set embeds into a finite box; no unbounded enumerator is used. -/
def orderedFactorizationEmbedding (r n : ℕ) :
    OrderedFactorization r n ↪ (Fin r → Fin (n + 1)) where
  toFun factors i := ⟨factors.val i, Nat.lt_succ_of_le (orderedFactorization_le factors i)⟩
  inj' := by
    intro first second heq
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun heq i)

instance orderedFactorizationFinite (r n : ℕ) : Finite (OrderedFactorization r n) :=
  Finite.of_injective (orderedFactorizationEmbedding r n) (orderedFactorizationEmbedding r n).injective

instance orderedFactorizationFintype (r n : ℕ) : Fintype (OrderedFactorization r n) :=
  Fintype.ofFinite _

/-- The multiple divisor function, literally counting ordered positive factorizations. -/
def divisorCount (r n : ℕ) : ℕ := Fintype.card (OrderedFactorization r n)

instance orderedFactorizationZeroEmpty (r : ℕ) : IsEmpty (OrderedFactorization r 0) := by
  refine ⟨fun factors => ?_⟩
  have hpositive : 0 < ∏ i : Fin r, factors.val i :=
    Finset.prod_pos fun i _ => factors.property.1 i
  rw [factors.property.2] at hpositive
  omega

@[simp] theorem divisorCount_zero (r : ℕ) : divisorCount r 0 = 0 := by
  unfold divisorCount
  exact Fintype.card_eq_zero

/-- A divisor of a finite product decomposes into divisors of the factors. -/
theorem exists_divisors_of_product (s d : ℕ) (factors : Fin s → ℕ)
    (divides : d ∣ ∏ j : Fin s, factors j) :
    ∃ pieces : Fin s → ℕ, (∀ j, pieces j ∣ factors j) ∧
      (∏ j : Fin s, pieces j) = d := by
  induction s generalizing d with
  | zero =>
    have hd : d = 1 := Nat.dvd_one.mp (by simpa using divides)
    refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · simp [hd]
  | succ s ih =>
    rw [Fin.prod_univ_succ] at divides
    obtain ⟨first, rest, hfirst, hrest, hprod⟩ := exists_dvd_and_dvd_of_dvd_mul divides
    obtain ⟨pieces, hpieces, hpiecesprod⟩ := ih rest (fun j => factors j.succ) hrest
    refine ⟨Fin.cons first pieces, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hfirst
      · simpa using hpieces j
    · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hpiecesprod]
      exact hprod.symm

/-- Paper: a:glob-divisor-moments.
Two positive ordered factorizations with the same product admit a positive
matrix of factors having those prescribed row and column products. -/
theorem exists_factor_refinement (r s : ℕ) (rows : Fin r → ℕ) (columns : Fin s → ℕ)
    (rows_pos : ∀ i, 0 < rows i) (columns_pos : ∀ j, 0 < columns j)
    (same_product : (∏ i : Fin r, rows i) = ∏ j : Fin s, columns j) :
    ∃ matrix : Fin r → Fin s → ℕ,
      (∀ i j, 0 < matrix i j) ∧
      (∀ i, (∏ j : Fin s, matrix i j) = rows i) ∧
      (∀ j, (∏ i : Fin r, matrix i j) = columns j) := by
  induction r generalizing columns with
  | zero =>
    have hcolumns : ∀ j, columns j = 1 := by
      intro j
      have hprod : (∏ j : Fin s, columns j) = 1 := by simpa using same_product.symm
      have hdvd : columns j ∣ 1 :=
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans (dvd_of_eq hprod)
      exact Nat.dvd_one.mp hdvd
    refine ⟨fun i => Fin.elim0 i, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro j; simp [hcolumns j]
  | succ r ih =>
    have hfirstdvd : rows 0 ∣ ∏ j : Fin s, columns j := by
      rw [← same_product, Fin.prod_univ_succ]
      exact dvd_mul_right _ _
    obtain ⟨firstRow, hfirstdvd, hfirstprod⟩ :=
      exists_divisors_of_product s (rows 0) columns hfirstdvd
    have hfirstpos : ∀ j, 0 < firstRow j := by
      intro j
      apply Nat.pos_of_ne_zero
      intro hzero
      have hcolzero : columns j = 0 := by simpa [hzero] using hfirstdvd j
      have := columns_pos j
      omega
    let residual : Fin s → ℕ := fun j => columns j / firstRow j
    have hresidualpos : ∀ j, 0 < residual j := by
      intro j
      exact Nat.div_pos (Nat.le_of_dvd (columns_pos j) (hfirstdvd j)) (hfirstpos j)
    have hcolumnsplit : ∀ j, firstRow j * residual j = columns j := by
      intro j
      exact Nat.mul_div_cancel' (hfirstdvd j)
    have hsplitprod : (rows 0) * (∏ j : Fin s, residual j) = ∏ j : Fin s, columns j := by
      rw [← hfirstprod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => hcolumnsplit j
    have htailprod : (∏ i : Fin r, rows i.succ) = ∏ j : Fin s, residual j := by
      apply Nat.eq_of_mul_eq_mul_left (rows_pos 0)
      rw [← Fin.prod_univ_succ, same_product, hsplitprod]
    obtain ⟨restMatrix, hrestpos, hrestrows, hrestcolumns⟩ :=
      ih (fun i => rows i.succ) residual (fun i => rows_pos i.succ) hresidualpos htailprod
    refine ⟨Fin.cons firstRow restMatrix, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hfirstpos
      · exact hrestpos i
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hfirstprod
      · simpa using hrestrows i
    · intro j
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [hrestcolumns j]
      exact hcolumnsplit j

/-- A chosen common refinement; its row and column products recover both inputs. -/
def factorRefinement {r s n : ℕ} (rows : OrderedFactorization r n)
    (columns : OrderedFactorization s n) : Fin r → Fin s → ℕ :=
  Classical.choose (exists_factor_refinement r s rows.val columns.val
    rows.property.1 columns.property.1 (rows.property.2.trans columns.property.2.symm))

theorem factorRefinement_spec {r s n : ℕ} (rows : OrderedFactorization r n)
    (columns : OrderedFactorization s n) :
    (∀ i j, 0 < factorRefinement rows columns i j) ∧
      (∀ i, (∏ j : Fin s, factorRefinement rows columns i j) = rows.val i) ∧
      (∀ j, (∏ i : Fin r, factorRefinement rows columns i j) = columns.val j) :=
  Classical.choose_spec (exists_factor_refinement r s rows.val columns.val
    rows.property.1 columns.property.1 (rows.property.2.trans columns.property.2.symm))

/-- The factor matrix, flattened into its `r * s` positive entries. -/
def refinementFactorization (r s n : ℕ)
    (pair : OrderedFactorization r n × OrderedFactorization s n) :
    OrderedFactorization (r * s) n := by
  refine ⟨fun k => factorRefinement pair.1 pair.2
    (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, ?_, ?_⟩
  · intro k
    exact (factorRefinement_spec pair.1 pair.2).1 _ _
  · calc
      _ = ∏ label : Fin r × Fin s, factorRefinement pair.1 pair.2 label.1 label.2 :=
        Fintype.prod_equiv finProdFinEquiv.symm _ _ (by intro k; rfl)
      _ = ∏ i : Fin r, ∏ j : Fin s, factorRefinement pair.1 pair.2 i j :=
        Fintype.prod_prod_type _
      _ = ∏ i : Fin r, pair.1.val i :=
        Finset.prod_congr rfl fun i _ => (factorRefinement_spec pair.1 pair.2).2.1 i
      _ = n := pair.1.property.2

@[simp] theorem refinementFactorization_apply (r s n : ℕ)
    (pair : OrderedFactorization r n × OrderedFactorization s n) (i : Fin r) (j : Fin s) :
    (refinementFactorization r s n pair).val (finProdFinEquiv (i, j)) =
      factorRefinement pair.1 pair.2 i j := by
  change factorRefinement pair.1 pair.2
    ((finProdFinEquiv : Fin r × Fin s ≃ Fin (r * s)).symm (finProdFinEquiv (i, j))).1
    ((finProdFinEquiv : Fin r × Fin s ≃ Fin (r * s)).symm (finProdFinEquiv (i, j))).2 = _
  rw [Equiv.symm_apply_apply]

/-- Flattened common refinements retain both original ordered factorizations. -/
theorem refinementFactorization_injective (r s n : ℕ) :
    Function.Injective (refinementFactorization r s n) := by
  intro first second heq
  have hmatrix : ∀ i j, factorRefinement first.1 first.2 i j =
      factorRefinement second.1 second.2 i j := by
    intro i j
    have h := congrArg (fun factors : OrderedFactorization (r * s) n =>
      factors.val (finProdFinEquiv (i, j))) heq
    simpa only [refinementFactorization_apply] using h
  apply Prod.ext
  · apply Subtype.ext
    funext i
    rw [← (factorRefinement_spec first.1 first.2).2.1 i,
      ← (factorRefinement_spec second.1 second.2).2.1 i]
    exact Finset.prod_congr rfl fun j _ => hmatrix i j
  · apply Subtype.ext
    funext j
    rw [← (factorRefinement_spec first.1 first.2).2.2 j,
      ← (factorRefinement_spec second.1 second.2).2.2 j]
    exact Finset.prod_congr rfl fun i _ => hmatrix i j

/-- Paper: a:glob-divisor-moments.
The product of two multiple-divisor functions is bounded by the function
with the product number of factors. No analytic input occurs. -/
theorem divisorCount_mul_le (r s n : ℕ) :
    divisorCount r n * divisorCount s n ≤ divisorCount (r * s) n := by
  have h := Fintype.card_le_of_injective (refinementFactorization r s n)
    (refinementFactorization_injective r s n)
  simpa only [Fintype.card_prod, divisorCount] using h

/-- Paper: a:glob-divisor-moments. The exact squared-divisor inequality. -/
theorem divisorCount_sq_le (r n : ℕ) : divisorCount r n ^ 2 ≤ divisorCount (r ^ 2) n := by
  simpa only [pow_two] using divisorCount_mul_le r r n

/-- The arithmetic function associated to ordered factorization counts. -/
def divisorFunction (r : ℕ) : ArithmeticFunction ℕ where
  toFun := divisorCount r
  map_zero' := divisorCount_zero r

@[simp] theorem divisorFunction_apply (r n : ℕ) : divisorFunction r n = divisorCount r n := rfl

/-- Splitting off the first factor gives the Dirichlet convolution recursion. -/
def orderedFactorizationSuccEquiv (r n : ℕ) :
    OrderedFactorization (r + 1) n ≃
      (Σ pair : n.divisorsAntidiagonal, OrderedFactorization r pair.val.2) where
  toFun factors := by
    have hpositive : 0 < n := by
      rw [← factors.property.2]
      exact Finset.prod_pos fun i _ => factors.property.1 i
    refine ⟨⟨(factors.val 0, ∏ i : Fin r, factors.val i.succ), ?_⟩,
      ⟨fun i => factors.val i.succ, fun i => factors.property.1 i.succ, rfl⟩⟩
    exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨by simpa only [Fin.prod_univ_succ] using factors.property.2, Nat.ne_of_gt hpositive⟩
  invFun pair := by
    refine ⟨Fin.cons pair.1.val.1 pair.2.val, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal pair.1.property)
      · exact pair.2.property.1 j
    · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, pair.2.property.2]
      exact (Nat.mem_divisorsAntidiagonal.mp pair.1.property).1
  left_inv := by
    intro factors
    apply Subtype.ext
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  right_inv := by
    rintro ⟨⟨⟨first, rest⟩, hpair⟩, ⟨tail, htailpos, htailprod⟩⟩
    dsimp at htailprod
    subst rest
    rfl

/-- The multiple divisor functions are successive Dirichlet convolutions with one. -/
theorem divisorFunction_succ (r : ℕ) :
    divisorFunction (r + 1) = ArithmeticFunction.zeta * divisorFunction r := by
  ext n
  calc
    divisorFunction (r + 1) n =
        ∑ pair : n.divisorsAntidiagonal, divisorCount r pair.val.2 := by
      simpa only [divisorFunction_apply, divisorCount, Fintype.card_sigma] using
        Fintype.card_congr (orderedFactorizationSuccEquiv r n)
    _ = ∑ pair ∈ n.divisorsAntidiagonal, divisorCount r pair.2 :=
      Finset.sum_coe_sort n.divisorsAntidiagonal (fun pair => divisorCount r pair.2)
    _ = (ArithmeticFunction.zeta * divisorFunction r) n := by
      rw [ArithmeticFunction.mul_apply]
      apply Finset.sum_congr rfl
      intro pair hpair
      simp only [ArithmeticFunction.zeta_apply_ne
        (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hpair), one_mul, divisorFunction_apply]

/-- The empty ordered factorization exists exactly for the integer one. -/
theorem divisorFunction_zero : divisorFunction 0 = 1 := by
  ext n
  by_cases hn : n = 1
  · subst n
    haveI : Unique (OrderedFactorization 0 1) := {
      default := ⟨fun i => Fin.elim0 i, by simp⟩
      uniq := by intro factors; apply Subtype.ext; funext i; exact Fin.elim0 i }
    simp [divisorFunction_apply, divisorCount]
  · haveI : IsEmpty (OrderedFactorization 0 n) := ⟨by
      intro factors
      have h := factors.property.2
      simp only [Fin.prod_univ_zero] at h
      exact hn h.symm⟩
    simp [divisorFunction_apply, divisorCount, ArithmeticFunction.one_apply, hn]

/-- The counted factorization definition agrees with the usual convolution power. -/
theorem divisorFunction_eq_zeta_pow (r : ℕ) :
    divisorFunction r = ArithmeticFunction.zeta ^ r := by
  induction r with
  | zero => simp [divisorFunction_zero]
  | succ r ih => rw [divisorFunction_succ, ih, pow_succ']

/-- The one-factor function is the constant one on positive integers. -/
@[simp] theorem divisorFunction_one : divisorFunction 1 = ArithmeticFunction.zeta := by
  rw [divisorFunction_eq_zeta_pow, pow_one]

/-- The two-factor function is the ordinary divisor count. -/
theorem divisorCount_two (n : ℕ) : divisorCount 2 n = n.divisors.card := by
  change divisorFunction 2 n = _
  rw [show 2 = 1 + 1 by rfl, divisorFunction_succ, divisorFunction_one,
    ArithmeticFunction.zeta_mul_apply]
  calc
    _ = ∑ _d ∈ n.divisors, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))
    _ = _ := by simp

end
end Arithmetic
end GelfondSarnak
