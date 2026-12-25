import GelfondSarnak.PisotNumeration.CCubeStatement
import GelfondSarnak.PisotNumeration.CTorEndo
import GelfondSarnak.PisotNumeration.CCubeCos
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Squaring the cube integral (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Square the absolute integral and
write its second Haar base as `x + y_{J+1}`. Thus the dimension is `b = J + 1` and there are two
independent Haar variables."

* `ccube_prod_cons`: the cube product with the extra direction `y'` (put first) factors as
  `G_y(x) · 𝒞 G_y(x + y')`;
* `ccube_sq_eq`: `|∫ G|² = ∫_{y'} ∫_x G(x) 𝒞G(x + y')` for bounded measurable `G` on `V`;
* `ccube_sq_cube`: `|∫_x G_y(x)|² = ∫_{y'} ∫_x G_{(y', y)}(x)`;
* measurability and `|G| = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### The combinatorics of the cube -/

theorem ccube_vertex_cons {J : ℕ} (x y' : CTorV β) (y : Fin J → CTorV β) (b : Bool)
    (ω : Fin J → Bool) :
    ccubeVertex x (Fin.cons y' y : Fin (J + 1) → CTorV β) (Fin.cons b ω : Fin (J + 1) → Bool) =
      ccubeVertex x y ω + (if b then y' else 0) := by
  unfold ccubeVertex
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  abel

theorem ccube_weight_cons {J : ℕ} (b : Bool) (ω : Fin J → Bool) :
    ccubeWeight (Fin.cons b ω : Fin (J + 1) → Bool) = (if b then 1 else 0) + ccubeWeight ω := by
  unfold ccubeWeight
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem ccubeConj_succ (n : ℕ) (z : ℂ) : ccubeConj (1 + n) z = conj (ccubeConj n z) := by
  unfold ccubeConj
  by_cases h : Even n
  · have : ¬ Even (1 + n) := by rw [Nat.even_add]; simp [h]
    simp [h, this]
  · have : Even (1 + n) := by rw [Nat.even_add]; simp [h]
    simp [h, this]

theorem ccubeConj_norm (n : ℕ) (z : ℂ) : ‖ccubeConj n z‖ = ‖z‖ := by
  unfold ccubeConj; split_ifs <;> simp

theorem ccubeConj_measurable (n : ℕ) : Measurable (ccubeConj n) := by
  unfold ccubeConj
  by_cases h : Even n
  · simp only [h, ite_true]; exact measurable_id
  · simp only [h, ite_false]; exact Complex.continuous_conj.measurable

theorem ccubeF_norm {r : ℕ} (Z : CTorV β → ℤ) (θ : Fin r → ℝ) (c : Fin r → CTorV β)
    (x : CTorV β) : ‖ccubeF Z θ c x‖ = 1 := by
  unfold ccubeF
  rw [norm_prod]
  exact Finset.prod_eq_one fun j _ => ccube_norm_eR _

theorem ccubeProd_norm {r J : ℕ} (Z : CTorV β → ℤ) (θ : Fin r → ℝ) (c : Fin r → CTorV β)
    (y : Fin J → CTorV β) (x : CTorV β) : ‖ccubeProd Z θ c y x‖ = 1 := by
  unfold ccubeProd
  rw [norm_prod]
  exact Finset.prod_eq_one fun ω _ => by rw [ccubeConj_norm, ccubeF_norm]

/-- The cube product with an extra first direction `y'`:
`G_{(y', y)}(x) = G_y(x) · 𝒞 G_y(x + y')`. -/
theorem ccube_prod_cons {r J : ℕ} (Z : CTorV β → ℤ) (θ : Fin r → ℝ) (c : Fin r → CTorV β)
    (y' : CTorV β) (y : Fin J → CTorV β) (x : CTorV β) :
    ccubeProd Z θ c (Fin.cons y' y : Fin (J + 1) → CTorV β) x =
      ccubeProd Z θ c y x * conj (ccubeProd Z θ c y (x + y')) := by
  unfold ccubeProd
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Bool) (fun p : Bool × (Fin J → Bool) =>
    ccubeConj (ccubeWeight (Fin.cons p.1 p.2 : Fin (J + 1) → Bool))
      (ccubeF Z θ c (ccubeVertex x (Fin.cons y' y : Fin (J + 1) → CTorV β)
        (Fin.cons p.1 p.2 : Fin (J + 1) → Bool)))) _ (fun p => rfl)]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [ccube_vertex_cons, ccube_weight_cons, Bool.false_eq_true, ↓reduceIte, zero_add,
    add_zero, ccubeConj_succ, map_prod]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun ω _ => ?_
  congr 3
  unfold ccubeVertex
  abel

/-! ### Measurability -/

theorem ccubeVertex_measurable {P : Type*} [MeasurableSpace P] {J : ℕ} {X : P → CTorV β}
    {Y : P → Fin J → CTorV β} (hX : Measurable X) (hY : Measurable Y) (ω : Fin J → Bool) :
    Measurable fun p => ccubeVertex (X p) (Y p) ω := by
  unfold ccubeVertex
  refine hX.add (Finset.measurable_sum _ fun i _ => ?_)
  by_cases h : ω i
  · simp only [h, ite_true]; exact measurable_pi_apply i |>.comp hY
  · simp only [h]; exact measurable_const

theorem ccubeProd_measurable {P : Type*} [MeasurableSpace P] {r J : ℕ} {Z : CTorV β → ℤ}
    (hZ : Measurable Z) (θ : Fin r → ℝ) {C : P → Fin r → CTorV β} {X : P → CTorV β}
    {Y : P → Fin J → CTorV β} (hC : Measurable C) (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun p => ccubeProd Z θ (C p) (Y p) (X p) := by
  unfold ccubeProd
  refine Finset.measurable_prod _ fun ω _ => (ccubeConj_measurable _).comp ?_
  unfold ccubeF
  refine Finset.measurable_prod _ fun j _ => ?_
  have h1 : Measurable fun p => Z (ccubeVertex (X p) (Y p) ω + C p j) :=
    hZ.comp ((ccubeVertex_measurable hX hY ω).add ((measurable_pi_apply j).comp hC))
  have h2 : Measurable fun p => θ j * ((Z (ccubeVertex (X p) (Y p) ω + C p j) : ℤ) : ℝ) :=
    measurable_const.mul (measurable_from_top.comp h1)
  unfold eR
  exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp h2))

/-! ### The squaring identity -/

/-- `|∫ G|² = ∫_{y'} ∫_x G(x) 𝒞G(x + y')` for bounded measurable `G` on the torus. -/
theorem ccube_sq_eq (G : CTorV β → ℂ) (hG : Measurable G) (hG1 : ∀ x, ‖G x‖ ≤ 1) :
    (((‖∫ x, G x‖ ^ 2 : ℝ)) : ℂ) = ∫ y', ∫ x, G x * conj (G (x + y')) := by
  have hint : Integrable (Function.uncurry fun (x y' : CTorV β) => G x * conj (G (x + y')))
      ((volume : Measure (CTorV β)).prod volume) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
    · exact (((hG.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp
        (hG.comp (measurable_fst.add measurable_snd))))).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Complex.norm_conj]
      calc ‖G p.1‖ * ‖G (p.1 + p.2)‖ ≤ 1 * 1 :=
            mul_le_mul (hG1 _) (hG1 _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  rw [← integral_integral_swap hint]
  have hin : ∀ x : CTorV β, ∫ y', G x * conj (G (x + y')) = G x * conj (∫ x, G x) := by
    intro x
    rw [integral_const_mul, integral_conj, integral_add_left_eq_self (fun y => G y) x]
  simp_rw [hin]
  rw [integral_mul_const, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `|∫_x G_y(x)|² = ∫_{y'} ∫_x G_{(y', y)}(x)`: the squared cube integral is the cube integral
with one more (Haar) direction. -/
theorem ccube_sq_cube {r J : ℕ} {Z : CTorV β → ℤ} (hZ : Measurable Z) (θ : Fin r → ℝ)
    (c : Fin r → CTorV β) (y : Fin J → CTorV β) :
    (((‖∫ x, ccubeProd Z θ c y x‖ ^ 2 : ℝ)) : ℂ) =
      ∫ y', ∫ x, ccubeProd Z θ c (Fin.cons y' y : Fin (J + 1) → CTorV β) x := by
  rw [ccube_sq_eq (fun x => ccubeProd Z θ c y x)
    (ccubeProd_measurable hZ θ measurable_const measurable_id measurable_const)
    (fun x => (ccubeProd_norm Z θ c y x).le)]
  simp_rw [ccube_prod_cons]

end GelfondSarnak.PisotNumeration
