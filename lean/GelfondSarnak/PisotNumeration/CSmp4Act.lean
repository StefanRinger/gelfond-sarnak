import GelfondSarnak.PisotNumeration.CSmp4RepAux
import GelfondSarnak.PisotNumeration.CSmp4Scale

/-!
# The actual summands and the weight bound

* `csmp4_WI_le`, `csmp4_WII_le`: the row weights are at most `N^{K_0}`;
* `csmp4_act_one`: for one group, the actual summand is `f(m y)`;
* `csmp4_act_two`: for two groups, it is `f(m₁ y) · conj f(m₂ y)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem csmp4_tent_exp (s : ℕ) :
    (csmp3A2 β s : ℝ) * s * ((s * (2 * (dimP β - 1) * (s + 1) ^ 2) : ℕ) : ℝ) ≤
      (csmp3K0 β s : ℝ) := by
  unfold csmp3K0
  have h1 : (s : ℝ) * (s * (2 * ((dimP β - 1 : ℕ) : ℝ) * ((s : ℝ) + 1) ^ 2)) ≤
      10 ^ 8 * ((dimP β : ℝ) + 1) ^ 3 * ((s : ℝ) + 1) ^ 6 * 4 ^ s := by
    have hd : ((dimP β - 1 : ℕ) : ℝ) ≤ (dimP β : ℝ) + 1 := by
      have : dimP β - 1 ≤ dimP β + 1 := by omega
      exact_mod_cast this
    have hd1 : (1 : ℝ) ≤ (dimP β : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) (dimP β); linarith
    have hs1 : (s : ℝ) ≤ (s : ℝ) + 1 := by linarith
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ 4 ^ s := one_le_pow₀ (by norm_num)
    have hd3 : (dimP β : ℝ) + 1 ≤ ((dimP β : ℝ) + 1) ^ 3 := by
      nlinarith [pow_le_pow_right₀ hd1 (show 1 ≤ 3 by norm_num), pow_one ((dimP β : ℝ) + 1)]
    have hs6 : ((s : ℝ) + 1) ^ 4 ≤ ((s : ℝ) + 1) ^ 6 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have e1 : (s : ℝ) * (s * (2 * ((dimP β - 1 : ℕ) : ℝ) * ((s : ℝ) + 1) ^ 2)) ≤
        2 * ((dimP β : ℝ) + 1) * ((s : ℝ) + 1) ^ 4 := by
      have hss : (s : ℝ) * s ≤ ((s : ℝ) + 1) ^ 2 := by nlinarith
      have hp : (0 : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by positivity
      have hdd : (0 : ℝ) ≤ ((dimP β - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      calc (s : ℝ) * (s * (2 * ((dimP β - 1 : ℕ) : ℝ) * ((s : ℝ) + 1) ^ 2))
          = (s * s) * (2 * ((dimP β - 1 : ℕ) : ℝ)) * ((s : ℝ) + 1) ^ 2 := by ring
        _ ≤ ((s : ℝ) + 1) ^ 2 * (2 * ((dimP β : ℝ) + 1)) * ((s : ℝ) + 1) ^ 2 := by
            gcongr
        _ = 2 * ((dimP β : ℝ) + 1) * ((s : ℝ) + 1) ^ 4 := by ring
    refine e1.trans ?_
    have hp4 : (0 : ℝ) ≤ ((s : ℝ) + 1) ^ 4 := by positivity
    calc 2 * ((dimP β : ℝ) + 1) * ((s : ℝ) + 1) ^ 4
        ≤ 10 ^ 8 * ((dimP β : ℝ) + 1) ^ 3 * ((s : ℝ) + 1) ^ 6 * 1 := by
          have : 2 * ((dimP β : ℝ) + 1) ≤ 10 ^ 8 * ((dimP β : ℝ) + 1) ^ 3 := by nlinarith
          have h6 : 0 ≤ 10 ^ 8 * ((dimP β : ℝ) + 1) ^ 3 := by positivity
          nlinarith [mul_le_mul this hs6 hp4 h6]
      _ ≤ _ := by gcongr
  push_cast
  have hA : (0 : ℝ) ≤ (csmp3A2 β s : ℝ) := Nat.cast_nonneg _
  have : (csmp3A2 β s : ℝ) * (s * (s * (2 * ((dimP β - 1 : ℕ) : ℝ) * ((s : ℝ) + 1) ^ 2))) ≤
      (csmp3A2 β s : ℝ) * (10 ^ 8 * ((dimP β : ℝ) + 1) ^ 3 * ((s : ℝ) + 1) ^ 6 * 4 ^ s) :=
    mul_le_mul_of_nonneg_left h1 hA
  have e2 : ((dimP β - 1 : ℕ) : ℝ) = (dimP β : ℝ) - 1 ∨ True := Or.inr trivial
  clear e2
  calc (csmp3A2 β s : ℝ) * s * ((s : ℝ) * (2 * ((dimP β - 1 : ℕ) : ℝ) * ((s : ℝ) + 1) ^ 2))
      = (csmp3A2 β s : ℝ) * (s * (s * (2 * ((dimP β - 1 : ℕ) : ℝ) * ((s : ℝ) + 1) ^ 2))) := by
        ring
    _ ≤ _ := this
    _ = _ := by ring

/-- The row weights are at most `N^{K_0}`. -/
theorem csmp4_WI_le {s : ℕ} {N : ℝ} (hN : 1 ≤ N) (y u : ℤ) :
    csmp4WI β s N y u ≤ N ^ (csmp3K0 β s : ℝ) := by
  unfold csmp4WI csampRowWeight
  set ordC := csampConstrOrder (g := 1) (r := dimP β - 1) (s := s) (lset := {s}) with hordC
  have hord : ∀ R, ordC R ≤ s := fun R => csampRowOrder_le R.1
  refine (csampWeight_le le_rfl hN (csmp3A2 β s) s ordC hord _ u).trans
    (Real.rpow_le_rpow_of_exponent_le hN ?_)
  have hcard := (csamp_card_tent_le s ordC hord).trans
    (Nat.mul_le_mul_left s (csamp_card_constr_le (g := 1) (r := dimP β - 1) (s := s)
      (lset := {s}) (by norm_num)))
  have : (Fintype.card (CSampTent ordC) : ℝ) ≤ ((s * (2 * (dimP β - 1) * (s + 1) ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  calc (csmp3A2 β s : ℝ) * s * (Fintype.card (CSampTent ordC) : ℝ)
      ≤ (csmp3A2 β s : ℝ) * s * ((s * (2 * (dimP β - 1) * (s + 1) ^ 2) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ ≤ _ := csmp4_tent_exp s

theorem csmp4_WII_le {s : ℕ} {N : ℝ} (hN : 1 ≤ N) (mm : Fin 2 → ℤ) (y u : ℤ) :
    csmp4WII β s N mm y u ≤ N ^ (csmp3K0 β s : ℝ) := by
  unfold csmp4WII csampRowWeight
  set ordC := csampConstrOrder (g := 2) (r := dimP β - 1) (s := s) (lset := Finset.Icc 1 s) with hordC
  have hord : ∀ R, ordC R ≤ s := fun R => csampRowOrder_le R.1
  refine (csampWeight_le le_rfl hN (csmp3A2 β s) s ordC hord _ u).trans
    (Real.rpow_le_rpow_of_exponent_le hN ?_)
  have hcard := (csamp_card_tent_le s ordC hord).trans
    (Nat.mul_le_mul_left s (csamp_card_constr_le (g := 2) (r := dimP β - 1) (s := s)
      (lset := Finset.Icc 1 s) le_rfl))
  have : (Fintype.card (CSampTent ordC) : ℝ) ≤ ((s * (2 * (dimP β - 1) * (s + 1) ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  calc (csmp3A2 β s : ℝ) * s * (Fintype.card (CSampTent ordC) : ℝ)
      ≤ (csmp3A2 β s : ℝ) * s * ((s * (2 * (dimP β - 1) * (s + 1) ^ 2) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ ≤ _ := csmp4_tent_exp s

/-- One summand of the actual product in the coordinates of the copies. -/
theorem csmp4_act_factor {sh : CSampLocalShape β} (c : Fld β) (P : Polynomial ℚ)
    (hP : IntegerValued P) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ)
    (pp : CSmp2Poly sh) (hs : sh.s = P.natDegree) (hnS : sh.nS = S.card)
    (hjj : ∀ j, pp.jj j = ccharEnum S (Fin.cast hnS j)) (hb : pp.bsh = b)
    (ha : pp.a = csmp4A P) (hBp : pp.Bp = csmp4Bp P) (i : Fin sh.ng) (m y : ℕ)
    (hm : pp.mm i = (m : ℤ))
    (hpos : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) (((m * y : ℕ) : ℝ) + j)) :
    e (Q₀.eval ((pp.mm i : ℝ) * (y : ℝ)) +
      ∑ j, θ (pp.jj j) * (posDigitSum β (csmp4V pp i j (y : ℝ) / (c : ℝ)) : ℝ)) =
      ccharF β c P S b θ Q₀ (m * y) := by
  rw [csmp4_ccharF_eq hP (c : ℝ) S b θ Q₀ (m * y) hpos]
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

omit [Fact (IsIntegral ℤ β)] in
theorem csmp4_prod_one {sh : CSampLocalShape β} (hng : sh.ng = 1) (f : Fin sh.ng → ℂ) :
    ∏ i, f i = f ⟨0, by omega⟩ :=
  Fintype.prod_eq_single _ fun i hi => absurd (Fin.ext (by omega)) hi

omit [Fact (IsIntegral ℤ β)] in
theorem csmp4_prod_two {sh : CSampLocalShape β} (hng : sh.ng = 2) (f : Fin sh.ng → ℂ) :
    ∏ i, f i = f ⟨0, by omega⟩ * f ⟨1, by omega⟩ := by
  refine Finset.prod_eq_mul _ _ (fun h => by simp [Fin.ext_iff] at h) ?_ (fun h =>
    absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)
  intro i _ hi
  exfalso
  have := i.isLt
  rcases Nat.lt_or_ge (i : ℕ) 1 with h | h
  · exact hi.1 (Fin.ext (by simp; omega))
  · exact hi.2 (Fin.ext (by simp; omega))

/-- Paper: c:arithmetic-sampling, Type I: the actual summand is `f(m y)`. -/
theorem csmp4_act_one {sh : CSampLocalShape β} (hng : sh.ng = 1) (c : Fld β)
    (P : Polynomial ℚ) (hP : IntegerValued P) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (pp : CSmp2Poly sh) (hs : sh.s = P.natDegree) (hnS : sh.nS = S.card)
    (hjj : ∀ j, pp.jj j = ccharEnum S (Fin.cast hnS j)) (hb : pp.bsh = b)
    (ha : pp.a = csmp4A P) (hBp : pp.Bp = csmp4Bp P) (m y : ℕ)
    (hm : pp.mm ⟨0, by omega⟩ = (m : ℤ))
    (hpos : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) (((m * y : ℕ) : ℝ) + j)) :
    csmp4Act c sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) (y : ℝ) =
      ccharF β c P S b θ Q₀ (m * y) := by
  unfold csmp4Act
  rw [csmp4_prod_one hng]
  have h1 : ccharSign (⟨0, by omega⟩ : Fin sh.ng) = 1 := by simp [ccharSign]
  rw [h1, one_mul]
  exact csmp4_act_factor c P hP S b θ Q₀ pp hs hnS hjj hb ha hBp _ m y hm hpos

/-- Paper: c:arithmetic-sampling, Type II: the actual summand is
`f(m₁ y) · conj f(m₂ y)`. -/
theorem csmp4_act_two {sh : CSampLocalShape β} (hng : sh.ng = 2) (c : Fld β)
    (P : Polynomial ℚ) (hP : IntegerValued P) (S : Finset ℕ) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (pp : CSmp2Poly sh) (hs : sh.s = P.natDegree) (hnS : sh.nS = S.card)
    (hjj : ∀ j, pp.jj j = ccharEnum S (Fin.cast hnS j)) (hb : pp.bsh = b)
    (ha : pp.a = csmp4A P) (hBp : pp.Bp = csmp4Bp P) (m₁ m₂ y : ℕ)
    (hm₁ : pp.mm ⟨0, by omega⟩ = (m₁ : ℤ)) (hm₂ : pp.mm ⟨1, by omega⟩ = (m₂ : ℤ))
    (hpos₁ : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
      (((m₁ * y : ℕ) : ℝ) + j))
    (hpos₂ : ∀ j ∈ S, 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
      (((m₂ * y : ℕ) : ℝ) + j)) :
    csmp4Act c sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) (y : ℝ) =
      ccharF β c P S b θ Q₀ (m₁ * y) * conj (ccharF β c P S b θ Q₀ (m₂ * y)) := by
  unfold csmp4Act
  rw [csmp4_prod_two hng]
  have h1 : ccharSign (⟨0, by omega⟩ : Fin sh.ng) = 1 := by simp [ccharSign]
  have h2 : ccharSign (⟨1, by omega⟩ : Fin sh.ng) = -1 := by simp [ccharSign]
  rw [h1, h2, one_mul, neg_one_mul, e_neg]
  rw [csmp4_act_factor c P hP S b θ Q₀ pp hs hnS hjj hb ha hBp _ m₁ y hm₁ hpos₁,
    csmp4_act_factor c P hP S b θ Q₀ pp hs hnS hjj hb ha hBp _ m₂ y hm₂ hpos₂]

end GelfondSarnak.PisotNumeration
