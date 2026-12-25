import GelfondSarnak.PisotNumeration.COstSPolyP

/-!
# Ostrowski sampling: the actual summands in the copy coordinates

Paper, proof of Proposition `c:ostrowski-sampling`: in Type I the summand is
`f(m_1 y) = e(Q_0(m_1 y) + ∑_j θ_j z(P(m_1 y + j) + b_j))`, in Type II it is
`f(m_1 y) conj f(m_2 y)`; both are `∏_i e(±(Q_0(m_i y) + ∑_j θ_j z(R_ij(y))))` (`costsAct`).

* `costs_copy_F`: one group is `f(m_i y)`;
* `costs_act_one`, `costs_act_two`: the products for one and two groups.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

open scoped ComplexConjugate

variable {a : ℕ → ℕ}

section act

variable (a) {P : Polynomial ℚ} (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
  (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) {ng : ℕ} (hng : ng = 1 ∨ ng = 2)
  (jstar : Fin S.card) {υ Lstar sB C₁ : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar)
  (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (mm : Fin ng → ℤ) (hmm : ∀ i, mm i ≠ 0)

include hPI in
/-- One group of the product is `f(m_i y)`. -/
theorem costs_copy_F {x₀ : ℝ}
    (hx₀ : ∀ x : ℝ, x₀ ≤ x → 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (i : Fin ng) (hm : 0 ≤ mm i) (y : ℤ) (hy : 0 ≤ y) (hyx : x₀ ≤ (mm i : ℝ) * y) :
    GelfondSarnak.e (Q₀.eval ((mm i : ℝ) * y) + ∑ j : Fin S.card, θ (ccharEnum S j) *
      (z a (costsVN (costsPP P hP1 hlead S ng hng jstar υ Lstar sB C₁ hυ hL b mm hmm) i j y) : ℝ)) =
      costsF a P S b θ Q₀ ((mm i).toNat * y.toNat) := by
  set pp := costsPP P hP1 hlead S ng hng jstar υ Lstar sB C₁ hυ hL b mm hmm with hpp
  unfold costsF
  rw [eR_eq_e]
  have hcast : (((mm i).toNat * y.toNat : ℕ) : ℝ) = (mm i : ℝ) * y := by
    have e1 : (((mm i).toNat : ℕ) : ℝ) = (mm i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm
    have e2 : ((y.toNat : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy
    push_cast
    rw [e1, e2]
  rw [hcast, ← csmp4_sum_enum S (fun j => θ j *
    (costsScore a (intEval P ((mm i).toNat * y.toNat + j) + b j) : ℝ))]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  congr 2
  have hz : 0 ≤ pp.mm i * y + pp.jj j :=
    add_nonneg (mul_nonneg hm hy) (Nat.cast_nonneg _)
  have hzx : x₀ ≤ (pp.mm i : ℝ) * y + pp.jj j := by
    have : (0 : ℝ) ≤ pp.jj j := Nat.cast_nonneg _
    change x₀ ≤ (mm i : ℝ) * y + pp.jj j
    linarith
  obtain ⟨-, -, hVN⟩ := costs_VN_spec pp rfl rfl rfl hPI hx₀ i j y hz hzx
  rw [hVN]
  unfold costsScore
  congr 3
  change intEval P (mm i * y + (ccharEnum S j : ℤ)).toNat =
    intEval P ((mm i).toNat * y.toNat + ccharEnum S j)
  congr 1
  have : mm i * y + (ccharEnum S j : ℤ) = (((mm i).toNat * y.toNat + ccharEnum S j : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg hm, Int.toNat_of_nonneg hy]
  rw [this, Int.toNat_natCast]

end act

theorem costs_act_one {sh : COstLShape} (hng : sh.ng = 1) (f : Fin sh.ng → ℝ) :
    ∏ i, GelfondSarnak.e (ccharSign i * f i) = GelfondSarnak.e (f ⟨0, by omega⟩) := by
  have : (univ : Finset (Fin sh.ng)) = {⟨0, by omega⟩} := by
    ext i; simp only [mem_univ, mem_singleton, true_iff]; ext; omega
  rw [this, prod_singleton]
  unfold ccharSign
  simp

theorem costs_act_two {sh : COstLShape} (hng : sh.ng = 2) (f : Fin sh.ng → ℝ) :
    ∏ i, GelfondSarnak.e (ccharSign i * f i) =
      GelfondSarnak.e (f ⟨0, by omega⟩) * conj (GelfondSarnak.e (f ⟨1, by omega⟩)) := by
  have : (univ : Finset (Fin sh.ng)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    rcases i with ⟨v, hv⟩
    rcases Nat.lt_or_ge v 1 with h | h
    · left; ext; simp; omega
    · right; ext; simp; omega
  rw [this, prod_insert (by simp [Fin.ext_iff]), prod_singleton]
  unfold ccharSign
  simp only [show ¬ ((1 : ℕ) = 0) from by norm_num, if_false, neg_one_mul]
  rw [GelfondSarnak.e_neg]
  simp

end GelfondSarnak.PisotNumeration.COst
