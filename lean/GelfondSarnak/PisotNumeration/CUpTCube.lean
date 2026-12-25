import GelfondSarnak.PisotNumeration.CUpStatement
import GelfondSarnak.Local.CubeCancellation

/-!
# Cube vertices as Boolean functions, concatenation and twist cancellation

Paper: c:upper-tree, "Cancellation and marginal laws". The cube of the shifted
Cauchy–Schwarz steps is written as a product over Boolean vertices `σ : Fin a → Bool` with
the parity conjugation `cupConj`. Two successive blocks of directions concatenate into one
cube, and a polynomial twist of degree below the number of directions cancels exactly.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

/-- The number of one-bits of a vertex. -/
def cupTBits {a : ℕ} (σ : Fin a → Bool) : ℕ := (Finset.univ.filter fun k => σ k = true).card

theorem cupT_conjugatePow_eq (n : ℕ) (z : ℂ) :
    conjugatePow n z = if Odd n then conj z else z := by
  induction n with
  | zero => simp [conjugatePow]
  | succ n ih =>
    rw [conjugatePow, ih]
    by_cases h : Odd n
    · have : ¬ Odd (n + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr h
      simp [h, this]
    · have : Odd (n + 1) := by rw [Nat.odd_add_one]; exact h
      simp [h, this]

theorem cupConj_eq_conjugatePow {a : ℕ} (σ : Fin a → Bool) (z : ℂ) :
    cupConj σ z = conjugatePow (cupTBits σ) z := by
  rw [cupT_conjugatePow_eq]; rfl

theorem cupConj_mul {a : ℕ} (σ : Fin a → Bool) (z w : ℂ) :
    cupConj σ (z * w) = cupConj σ z * cupConj σ w := by
  unfold cupConj; split_ifs <;> simp

theorem cupConj_prod {a : ℕ} {κ : Type*} (σ : Fin a → Bool) (s : Finset κ) (f : κ → ℂ) :
    cupConj σ (∏ i ∈ s, f i) = ∏ i ∈ s, cupConj σ (f i) := by
  unfold cupConj; split_ifs <;> simp

theorem norm_cupConj {a : ℕ} (σ : Fin a → Bool) (z : ℂ) : ‖cupConj σ z‖ = ‖z‖ := by
  unfold cupConj; split_ifs <;> simp

theorem cupConj_one {a : ℕ} (σ : Fin a → Bool) : cupConj σ 1 = 1 := by
  unfold cupConj; split_ifs <;> simp

theorem cupConj_e {a : ℕ} (σ : Fin a → Bool) (x : ℝ) :
    cupConj σ (e x) = e ((if Odd (cupTBits σ) then -1 else 1) * x) := by
  unfold cupConj cupTBits
  split_ifs with h
  · simp only [neg_one_mul, e_neg]
  · simp

theorem cupT_conjugatePow_add (m n : ℕ) (z : ℂ) :
    conjugatePow (m + n) z = conjugatePow m (conjugatePow n z) := by
  induction m with
  | zero => simp [conjugatePow]
  | succ m ih => rw [Nat.succ_add, conjugatePow, ih, conjugatePow]

/-- Finite subsets of `Fin a` are Boolean vertices. -/
def cupTFinsetBool (a : ℕ) : Finset (Fin a) ≃ (Fin a → Bool) where
  toFun ω i := decide (i ∈ ω)
  invFun w := Finset.univ.filter (fun i => w i = true)
  left_inv ω := by ext i; simp
  right_inv w := by funext i; simp

/-- The cube of `complexCube` as a product over Boolean vertices. -/
theorem cupT_complexCube_eq_bool {a : ℕ} (V : ℤ → ℂ) (b : Fin a → ℤ) (y : ℤ) :
    complexCube V b y =
      ∏ w : Fin a → Bool, cupConj w (V (y + ∑ i, if w i = true then b i else 0)) := by
  unfold complexCube
  refine Fintype.prod_equiv (cupTFinsetBool a) _ _ (fun ω => ?_)
  rw [cupConj_eq_conjugatePow]
  have hcard : cupTBits ((cupTFinsetBool a) ω) = ω.card := by
    unfold cupTBits cupTFinsetBool
    congr 1; ext i; simp
  rw [hcard]
  congr 2
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter fun i => (cupTFinsetBool a) ω i = true) = ω := by
    ext i; simp [cupTFinsetBool]
  rw [hf]

/-- Concatenation of Boolean vertices. -/
def cupTAppendEquiv (a b : ℕ) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun w := (fun i => w (Fin.castAdd b i), fun j => w (Fin.natAdd a j))
  invFun p := Fin.append p.1 p.2
  left_inv w := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

theorem cupTBits_append {a b : ℕ} (w : Fin (a + b) → Bool) :
    cupTBits w = cupTBits (fun i => w (Fin.castAdd b i)) +
      cupTBits (fun j => w (Fin.natAdd a j)) := by
  unfold cupTBits
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]

theorem cupT_sum_append {a b : ℕ} (w : Fin (a + b) → Bool) (c : Fin a → ℤ) (d : Fin b → ℤ) :
    (∑ k, if w k = true then (Fin.append c d) k else 0) =
      (∑ i, if w (Fin.castAdd b i) = true then c i else 0) +
        ∑ j, if w (Fin.natAdd a j) = true then d j else 0 := by
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- Two blocks of directions concatenate into one cube. -/
theorem cupT_cube_concat {a b : ℕ} (G : ℤ → ℂ) (base : ℤ) (c : Fin a → ℤ) (d : Fin b → ℤ) :
    (∏ W : Fin b → Bool, cupConj W (∏ σ : Fin a → Bool,
        cupConj σ (G (base + (∑ j, if W j = true then d j else 0) +
          ∑ i, if σ i = true then c i else 0)))) =
      ∏ τ : Fin (a + b) → Bool,
        cupConj τ (G (base + ∑ k, if τ k = true then (Fin.append c d) k else 0)) := by
  symm
  rw [← (cupTAppendEquiv a b).symm.prod_comp]
  rw [Fintype.prod_prod_type_right]
  refine Fintype.prod_congr _ _ (fun W => ?_)
  rw [cupConj_prod]
  refine Fintype.prod_congr _ _ (fun σ => ?_)
  have hw1 : (fun i => ((cupTAppendEquiv a b).symm (σ, W)) (Fin.castAdd b i)) = σ := by
    funext i; simp [cupTAppendEquiv, Fin.append_left]
  have hw2 : (fun j => ((cupTAppendEquiv a b).symm (σ, W)) (Fin.natAdd a j)) = W := by
    funext j; simp [cupTAppendEquiv, Fin.append_right]
  rw [cupConj_eq_conjugatePow, cupTBits_append, hw1, hw2, cupT_sum_append]
  simp only [cupTAppendEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right]
  rw [cupConj_eq_conjugatePow, cupConj_eq_conjugatePow, add_comm (cupTBits σ),
    cupT_conjugatePow_add]
  congr 3
  ring

/-! ## Alternating sums of polynomials over a cube -/

/-- The alternating sum of a polynomial of degree below the dimension over a cube vanishes. -/
theorem cupT_alternating_poly_sum : ∀ (a : ℕ) (p : Polynomial ℝ), p.natDegree < a →
    ∀ (z : ℝ) (h : Fin a → ℝ),
      ∑ w : Fin a → Bool, (if Odd (cupTBits w) then (-1 : ℝ) else 1) *
        p.eval (z + ∑ i, if w i = true then h i else 0) = 0
  | 0, p, hp, _, _ => absurd hp (Nat.not_lt_zero _)
  | a + 1, p, hp, z, h => by
    -- split off the last coordinate
    set q : Polynomial ℝ := p - p.comp (Polynomial.X + Polynomial.C (h (Fin.last a))) with hq
    have hqdeg : q.natDegree < a ∨ q = 0 := by
      by_cases hp0 : p.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hp0] at hq
        simp [hq]
      · left
        have hlead : (p.comp (Polynomial.X + Polynomial.C (h (Fin.last a)))).leadingCoeff =
            p.leadingCoeff := by
          rw [Polynomial.leadingCoeff_comp (by
            rw [Polynomial.natDegree_X_add_C]; norm_num)]
          simp
        have hdegc : (p.comp (Polynomial.X + Polynomial.C (h (Fin.last a)))).natDegree =
            p.natDegree := by
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
        have hp0' : p ≠ 0 := by
          intro h0; apply hp0; rw [h0]; simp
        by_cases hq0 : q = 0
        · rw [hq0]; simp; omega
        have hlt : q.degree < p.degree := by
          rw [hq]
          apply Polynomial.degree_sub_lt_left _ hp0' hlead.symm
          rw [Polynomial.degree_eq_natDegree hp0', Polynomial.degree_eq_natDegree, hdegc]
          intro h0; rw [h0] at hdegc; simp at hdegc; exact hp0 hdegc.symm
        have := Polynomial.natDegree_lt_natDegree hq0 hlt
        omega
    have key : ∀ (w : Fin a → Bool),
        (if Odd (cupTBits (Fin.snoc w true : Fin (a + 1) → Bool)) then (-1 : ℝ) else 1) *
          p.eval (z + ∑ i, if (Fin.snoc w true : Fin (a + 1) → Bool) i = true then h i else 0) +
        (if Odd (cupTBits (Fin.snoc w false : Fin (a + 1) → Bool)) then (-1 : ℝ) else 1) *
          p.eval (z + ∑ i, if (Fin.snoc w false : Fin (a + 1) → Bool) i = true then h i else 0) =
        (if Odd (cupTBits w) then (-1 : ℝ) else 1) *
          q.eval (z + ∑ i, if w i = true then h (Fin.castSucc i) else 0) := by
      intro w
      have hb0 : cupTBits (Fin.snoc w false : Fin (a + 1) → Bool) = cupTBits w := by
        unfold cupTBits
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp
      have hb1 : cupTBits (Fin.snoc w true : Fin (a + 1) → Bool) = cupTBits w + 1 := by
        unfold cupTBits
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp
      have hs0 : (∑ i, if (Fin.snoc w false : Fin (a + 1) → Bool) i = true then h i else 0) =
          ∑ i, if w i = true then h (Fin.castSucc i) else 0 := by
        rw [Fin.sum_univ_castSucc]; simp
      have hs1 : (∑ i, if (Fin.snoc w true : Fin (a + 1) → Bool) i = true then h i else 0) =
          (∑ i, if w i = true then h (Fin.castSucc i) else 0) + h (Fin.last a) := by
        rw [Fin.sum_univ_castSucc]; simp
      rw [hb0, hb1, hs0, hs1, hq, Polynomial.eval_sub, Polynomial.eval_comp]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      by_cases ho : Odd (cupTBits w)
      · have : ¬ Odd (cupTBits w + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr ho
        simp only [ho, this, ite_true, ite_false]; ring_nf
      · have : Odd (cupTBits w + 1) := by rw [Nat.odd_add_one]; exact ho
        simp only [ho, this, ite_true, ite_false]; ring_nf
    rw [show (Finset.univ : Finset (Fin (a + 1) → Bool)) =
        Finset.univ.image (fun pr : (Fin a → Bool) × Bool => (Fin.snoc pr.1 pr.2 :
          Fin (a + 1) → Bool)) by
        ext w; simp only [Finset.mem_univ, Finset.mem_image, true_iff]
        exact ⟨(Fin.init w, w (Fin.last a)), by simp⟩]
    rw [Finset.sum_image (fun x _ y _ hxy => by
      have h1 := congrArg Fin.init hxy
      have h2 := congrFun hxy (Fin.last a)
      simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2
      exact Prod.ext h1 h2)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [Finset.sum_congr rfl (fun w _ => key w)]
    rcases hqdeg with hq' | hq0
    · exact cupT_alternating_poly_sum a q hq' z (fun i => h (Fin.castSucc i))
    · simp only [hq0, Polynomial.eval_zero, mul_zero, Finset.sum_const_zero]

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

/-- A twist of total degree below the number of directions cancels over the cube. -/
theorem cupT_twist_cube_eq_one {a : ℕ} (tw : MvPolynomial (Fin 2) ℝ) (htw : tw.totalDegree < a)
    (z t : ℝ) (h : Fin a → ℝ) :
    ∏ w : Fin a → Bool,
      cupConj w (e (MvPolynomial.eval ![z + ∑ i, (if w i = true then h i else 0), t] tw)) = 1 := by
  simp only [cupConj_e]
  rw [← e_sum]
  have hzero : (∑ w : Fin a → Bool, (if Odd (cupTBits w) then (-1 : ℝ) else 1) *
      MvPolynomial.eval ![z + ∑ i, (if w i = true then h i else 0), t] tw) = 0 := by
    simp only [MvPolynomial.eval_eq', Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hdeg : m 0 < a := by
      have h1 := MvPolynomial.le_totalDegree hm
      have h2 : m 0 ≤ m.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; omega
      omega
    have hp := cupT_alternating_poly_sum a (Polynomial.X ^ (m 0)) (by simpa using hdeg) z h
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hp
    have : (∑ w : Fin a → Bool, (if Odd (cupTBits w) then (-1 : ℝ) else 1) *
        (tw.coeff m * ((z + ∑ i, if w i = true then h i else 0) ^ m 0 * t ^ m 1))) =
        (tw.coeff m * t ^ m 1) * ∑ w : Fin a → Bool, (if Odd (cupTBits w) then (-1 : ℝ) else 1) *
          (z + ∑ i, if w i = true then h i else 0) ^ m 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w _ => by ring)
    rw [this, hp, mul_zero]
  rw [hzero, e_zero]

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

/-- Two blocks of directions concatenate into one cube (general vertex functions). -/
theorem cupT_cube_concat_gen {a b : ℕ} (H : (Fin a → Bool) → (Fin b → Bool) → ℂ) :
    (∏ W : Fin b → Bool, cupConj W (∏ σ : Fin a → Bool, cupConj σ (H σ W))) =
      ∏ τ : Fin (a + b) → Bool,
        cupConj τ (H (fun i => τ (Fin.castAdd b i)) (fun j => τ (Fin.natAdd a j))) := by
  symm
  rw [← (cupTAppendEquiv a b).symm.prod_comp]
  rw [Fintype.prod_prod_type_right]
  refine Fintype.prod_congr _ _ (fun W => ?_)
  rw [cupConj_prod]
  refine Fintype.prod_congr _ _ (fun σ => ?_)
  have hw1 : (fun i => ((cupTAppendEquiv a b).symm (σ, W)) (Fin.castAdd b i)) = σ := by
    funext i; simp [cupTAppendEquiv, Fin.append_left]
  have hw2 : (fun j => ((cupTAppendEquiv a b).symm (σ, W)) (Fin.natAdd a j)) = W := by
    funext j; simp [cupTAppendEquiv, Fin.append_right]
  rw [cupConj_eq_conjugatePow, cupTBits_append, hw1, hw2, cupConj_eq_conjugatePow,
    cupConj_eq_conjugatePow, add_comm (cupTBits σ), cupT_conjugatePow_add]

end GelfondSarnak.PisotNumeration
