import GelfondSarnak.PisotNumeration.CNegSProd
import GelfondSarnak.PisotNumeration.CSmp4Act

/-!
# Case (B) sampling: the actual summand in the sampling coordinates

Paper, proof of Proposition `c:arithmetic-sampling`, case (B): the summands
`f(m₁ y) = cnegF z_λ …` (Type I) and `f(m₁ y) conj f(m₂ y)` (Type II) of the case-(B) sampling
statement are the actual summand `cnegSAct` in the coordinates of the copies
(`cnegS_act_one`, `cnegS_act_two`), the analogues of `csmp4_act_one`, `csmp4_act_two`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:pisot-character, case (B): the character in the sampling coordinates. -/
theorem cnegS_cnegF_eq {P : Polynomial ℚ} (hP : IntegerValued P) (lam : ℝ → ℤ) (S : Finset ℕ)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (n : ℕ)
    (hpos : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) ((n : ℝ) + j)) :
    cnegF (ccharPreperiodScore β lam) P S b θ Q₀ n = e (Q₀.eval (n : ℝ) +
      ∑ j : Fin S.card, θ (ccharEnum S j) *
        (cnegSScoreR β lam (csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
          ((n : ℝ) + ccharEnum S j) + b (ccharEnum S j)) : ℝ)) := by
  unfold cnegF
  rw [eR_eq_e]
  congr 2
  rw [csmp4_sum_enum S (fun j => θ j * (cnegSScoreR β lam (csmp2PolyR P.natDegree (csmp4A P)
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
  rw [cnegS_score_eq lam hv0, hv]

/-- One summand of the actual product of case (B) in the coordinates of the copies. -/
theorem cnegS_act_factor {sh : CSampLocalShape β} (lam : ℝ → ℤ) (P : Polynomial ℚ)
    (hP : IntegerValued P) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ)
    (pp : CSmp2Poly sh) (hs : sh.s = P.natDegree) (hnS : sh.nS = S.card)
    (hjj : ∀ j, pp.jj j = ccharEnum S (Fin.cast hnS j)) (hb : pp.bsh = b)
    (ha : pp.a = csmp4A P) (hBp : pp.Bp = csmp4Bp P) (i : Fin sh.ng) (m y : ℕ)
    (hm : pp.mm i = (m : ℤ))
    (hpos : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) (((m * y : ℕ) : ℝ) + j)) :
    e (Q₀.eval ((pp.mm i : ℝ) * (y : ℝ)) +
      ∑ j, θ (pp.jj j) * (cnegSScoreR β lam (csmp4V pp i j (y : ℝ)) : ℝ)) =
      cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m * y) := by
  rw [cnegS_cnegF_eq hP lam S b θ Q₀ (m * y) hpos]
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

/-- Paper: c:arithmetic-sampling, case (B), Type I: the actual summand is `f(m y)`. -/
theorem cnegS_act_one {sh : CSampLocalShape β} (hng : sh.ng = 1) (lam : ℝ → ℤ)
    (P : Polynomial ℚ) (hP : IntegerValued P) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (pp : CSmp2Poly sh) (hs : sh.s = P.natDegree) (hnS : sh.nS = S.card)
    (hjj : ∀ j, pp.jj j = ccharEnum S (Fin.cast hnS j)) (hb : pp.bsh = b)
    (ha : pp.a = csmp4A P) (hBp : pp.Bp = csmp4Bp P) (m y : ℕ)
    (hm : pp.mm ⟨0, by omega⟩ = (m : ℤ))
    (hpos : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) (((m * y : ℕ) : ℝ) + j)) :
    cnegSAct lam sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) (y : ℝ) =
      cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m * y) := by
  unfold cnegSAct
  rw [csmp4_prod_one hng]
  have h1 : ccharSign (⟨0, by omega⟩ : Fin sh.ng) = 1 := by simp [ccharSign]
  rw [h1, one_mul]
  exact cnegS_act_factor lam P hP S b θ Q₀ pp hs hnS hjj hb ha hBp _ m y hm hpos

/-- Paper: c:arithmetic-sampling, case (B), Type II: the actual summand is
`f(m₁ y) · conj f(m₂ y)`. -/
theorem cnegS_act_two {sh : CSampLocalShape β} (hng : sh.ng = 2) (lam : ℝ → ℤ)
    (P : Polynomial ℚ) (hP : IntegerValued P) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (pp : CSmp2Poly sh) (hs : sh.s = P.natDegree) (hnS : sh.nS = S.card)
    (hjj : ∀ j, pp.jj j = ccharEnum S (Fin.cast hnS j)) (hb : pp.bsh = b)
    (ha : pp.a = csmp4A P) (hBp : pp.Bp = csmp4Bp P) (m₁ m₂ y : ℕ)
    (hm₁ : pp.mm ⟨0, by omega⟩ = (m₁ : ℤ)) (hm₂ : pp.mm ⟨1, by omega⟩ = (m₂ : ℤ))
    (hpos₁ : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
      (((m₁ * y : ℕ) : ℝ) + j))
    (hpos₂ : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
      (((m₂ * y : ℕ) : ℝ) + j)) :
    cnegSAct lam sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) (y : ℝ) =
      cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₁ * y) *
        (starRingEnd ℂ) (cnegF (ccharPreperiodScore β lam) P S b θ Q₀ (m₂ * y)) := by
  unfold cnegSAct
  rw [csmp4_prod_two hng]
  have h1 : ccharSign (⟨0, by omega⟩ : Fin sh.ng) = 1 := by simp [ccharSign]
  have h2 : ccharSign (⟨1, by omega⟩ : Fin sh.ng) = -1 := by simp [ccharSign]
  rw [h1, h2, one_mul, neg_one_mul, e_neg]
  rw [cnegS_act_factor lam P hP S b θ Q₀ pp hs hnS hjj hb ha hBp _ m₁ y hm₁ hpos₁,
    cnegS_act_factor lam P hP S b θ Q₀ pp hs hnS hjj hb ha hBp _ m₂ y hm₂ hpos₂]

end GelfondSarnak.PisotNumeration
