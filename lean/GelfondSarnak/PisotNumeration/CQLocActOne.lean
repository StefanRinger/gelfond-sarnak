import GelfondSarnak.PisotNumeration.CQLocBoxRep
import GelfondSarnak.PisotNumeration.CSmp4Act

/-!
# Paired quadratic words: the actual summands

Paper, proof of Proposition `c:quadratic-sampling`: the summand `f(m₁ y)` (Type I), respectively
`f(m₁ y) · conj f(m₂ y)` (Type II), of `f = cnegF (cquadS β) P S b θ Q₀` is the actual paired
summand `cqlocAct` in the coordinates of the copies `R_ij(y) = P(m_i y + j) + b_j`, and these
arguments are nonnegative integers.

* `cqloc_cnegF_eq`, `cqloc_act_factor`, `cqloc_act_one`, `cqloc_act_two`, `cqloc_V_nat`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The paired score of a nonnegative integer argument. -/
theorem cqloc_cquadS_cast {v : ℤ} (hv : 0 ≤ v) :
    ((cquadS β v : ℤ) : ℝ) = (cqlocScore β (v : ℝ) : ℝ) := by
  have h := cqloc_cquadS_eq (β := β) v.toNat
  rw [Int.toNat_of_nonneg hv] at h
  rw [h]
  push_cast
  congr 2
  exact_mod_cast (Int.toNat_of_nonneg hv)

theorem cqloc_cnegF_eq {P : Polynomial ℚ} (hP : IntegerValued P) (S : Finset ℕ)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (n : ℕ)
    (hpos : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) ((n : ℝ) + j)) :
    cnegF (cquadS β) P S b θ Q₀ n = e (Q₀.eval (n : ℝ) + ∑ j : Fin S.card, θ (ccharEnum S j) *
      (cqlocScore β (csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
        ((n : ℝ) + ccharEnum S j) + b (ccharEnum S j)) : ℝ)) := by
  unfold cnegF
  rw [eR_eq_e]
  congr 2
  rw [csmp4_sum_enum S (fun j => θ j * (cqlocScore β (csmp2PolyR P.natDegree (csmp4A P)
    (csmp4Bp P) ((n : ℝ) + j) + b j) : ℝ))]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  have hv : ((intEval P (n + j) + (b j : ℤ) : ℤ) : ℝ) =
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) ((n : ℝ) + j) + b j := by
    push_cast
    rw [csmp4_intEval_eq hP (n + j)]
    push_cast
    ring
  have hv0 : 0 ≤ intEval P (n + j) + (b j : ℤ) := by
    have h1 : (0 : ℝ) ≤ ((intEval P (n + j) + (b j : ℤ) : ℤ) : ℝ) := by
      rw [hv]; exact add_nonneg (hpos j hj) (Nat.cast_nonneg _)
    exact_mod_cast h1
  rw [cqloc_cquadS_cast hv0, hv]

/-- The arguments `R_ij(y)` of nonnegative value are nonnegative integers. -/
theorem cqloc_V_nat {P : Polynomial ℚ} (hP : IntegerValued P) (b : ℕ) (n : ℕ)
    (hpos : 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) (n : ℝ)) :
    ∃ v : ℕ, csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) (n : ℝ) + b = v := by
  have hv : ((intEval P n + (b : ℤ) : ℤ) : ℝ) =
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) (n : ℝ) + b := by
    push_cast
    rw [csmp4_intEval_eq hP n]
  have hv0 : 0 ≤ intEval P n + (b : ℤ) := by
    have h1 : (0 : ℝ) ≤ ((intEval P n + (b : ℤ) : ℤ) : ℝ) := by
      rw [hv]; exact add_nonneg hpos (Nat.cast_nonneg _)
    exact_mod_cast h1
  refine ⟨(intEval P n + (b : ℤ)).toNat, ?_⟩
  rw [← hv]
  exact_mod_cast (Int.toNat_of_nonneg hv0).symm

/-- One summand of the actual paired product in the coordinates of the copies. -/
theorem cqloc_act_factor {sh : CSampLocalShape β} (P : Polynomial ℚ)
    (hP : IntegerValued P) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ)
    (pp : CSmp2Poly sh) (hs : sh.s = P.natDegree) (hnS : sh.nS = S.card)
    (hjj : ∀ j, pp.jj j = ccharEnum S (Fin.cast hnS j)) (hb : pp.bsh = b)
    (ha : pp.a = csmp4A P) (hBp : pp.Bp = csmp4Bp P) (i : Fin sh.ng) (m y : ℕ)
    (hm : pp.mm i = (m : ℤ))
    (hpos : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) (((m * y : ℕ) : ℝ) + j)) :
    e (Q₀.eval ((pp.mm i : ℝ) * (y : ℝ)) +
      ∑ j, θ (pp.jj j) * (cqlocScore β (csmp4V pp i j (y : ℝ)) : ℝ)) =
      cnegF (cquadS β) P S b θ Q₀ (m * y) := by
  rw [cqloc_cnegF_eq hP S b θ Q₀ (m * y) hpos]
  congr 1
  have hmy : (pp.mm i : ℝ) * (y : ℝ) = ((m * y : ℕ) : ℝ) := by rw [hm]; push_cast; ring
  rw [hmy]
  congr 1
  rw [← Equiv.sum_comp (finCongr hnS).symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : pp.jj ((finCongr hnS).symm j) = ccharEnum S j := by
    rw [hjj]; congr 1
  unfold csmp4V
  rw [hj, hs, ha, hBp, hb, hmy]

/-- Paper: c:quadratic-sampling, Type I: the actual paired summand is `f(m y)`. -/
theorem cqloc_act_one {sh : CSampLocalShape β} (hng : sh.ng = 1)
    (P : Polynomial ℚ) (hP : IntegerValued P) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (pp : CSmp2Poly sh) (hs : sh.s = P.natDegree) (hnS : sh.nS = S.card)
    (hjj : ∀ j, pp.jj j = ccharEnum S (Fin.cast hnS j)) (hb : pp.bsh = b)
    (ha : pp.a = csmp4A P) (hBp : pp.Bp = csmp4Bp P) (m y : ℕ)
    (hm : pp.mm ⟨0, by omega⟩ = (m : ℤ))
    (hpos : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) (((m * y : ℕ) : ℝ) + j)) :
    cqlocAct sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) (y : ℝ) =
      cnegF (cquadS β) P S b θ Q₀ (m * y) := by
  unfold cqlocAct
  rw [csmp4_prod_one hng]
  have h1 : ccharSign (⟨0, by omega⟩ : Fin sh.ng) = 1 := by simp [ccharSign]
  rw [h1, one_mul]
  exact cqloc_act_factor P hP S b θ Q₀ pp hs hnS hjj hb ha hBp _ m y hm hpos

/-- Paper: c:quadratic-sampling, Type II: the actual paired summand is
`f(m₁ y) · conj f(m₂ y)`. -/
theorem cqloc_act_two {sh : CSampLocalShape β} (hng : sh.ng = 2)
    (P : Polynomial ℚ) (hP : IntegerValued P) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (pp : CSmp2Poly sh) (hs : sh.s = P.natDegree) (hnS : sh.nS = S.card)
    (hjj : ∀ j, pp.jj j = ccharEnum S (Fin.cast hnS j)) (hb : pp.bsh = b)
    (ha : pp.a = csmp4A P) (hBp : pp.Bp = csmp4Bp P) (m₁ m₂ y : ℕ)
    (hm₁ : pp.mm ⟨0, by omega⟩ = (m₁ : ℤ)) (hm₂ : pp.mm ⟨1, by omega⟩ = (m₂ : ℤ))
    (hpos₁ : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
      (((m₁ * y : ℕ) : ℝ) + j))
    (hpos₂ : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
      (((m₂ * y : ℕ) : ℝ) + j)) :
    cqlocAct sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) (y : ℝ) =
      cnegF (cquadS β) P S b θ Q₀ (m₁ * y) * conj (cnegF (cquadS β) P S b θ Q₀ (m₂ * y)) := by
  unfold cqlocAct
  rw [csmp4_prod_two hng]
  have h1 : ccharSign (⟨0, by omega⟩ : Fin sh.ng) = 1 := by simp [ccharSign]
  have h2 : ccharSign (⟨1, by omega⟩ : Fin sh.ng) = -1 := by simp [ccharSign]
  rw [h1, h2, one_mul, neg_one_mul, e_neg]
  rw [cqloc_act_factor P hP S b θ Q₀ pp hs hnS hjj hb ha hBp _ m₁ y hm₁ hpos₁,
    cqloc_act_factor P hP S b θ Q₀ pp hs hnS hjj hb ha hBp _ m₂ y hm₂ hpos₂]

end GelfondSarnak.PisotNumeration
