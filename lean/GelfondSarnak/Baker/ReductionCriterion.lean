import GelfondSarnak.Baker.Plan
import LambertDigits.Transcendence.LinearForms.QuadraticIndependence

/-!
# The Kummer criterion for three square roots

Paper: `cllt:sparse`, eq. `cllt:jointbaker`. Cijsouw–Waldschmidt, Compositio Math. 34 (1977),
§4, pp. 189–190 (Kummer basis), for `K(√u, √v, √w)`. Elementary tower argument without Galois
theory, extending `LambertDigits/Transcendence/LinearForms/QuadraticIndependence.lean`:
`F(x) = {a + b x}` is a subfield when `x² ∈ F`, `x ∉ F`; `quadratic_not_affine` of
`LambertDigits` over `K` and over `K(√u)` gives `√w ∉ K(√u, √v)`. Proves
`KummerTripleCriterionStatement`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms

/-- The quadratic extension `F(x) = {a + b x | a, b ∈ F}` inside `ℝ`. -/
def quadAdjoin (F : Subfield ℝ) (x : ℝ) (hx2 : x ^ 2 ∈ F) (hx : x ∉ F) : Subfield ℝ where
  carrier := {t | ∃ a b : ℝ, a ∈ F ∧ b ∈ F ∧ t = a + b * x}
  mul_mem' := by
    rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
    exact ⟨a * c + b * d * x ^ 2, a * d + b * c,
      F.add_mem (F.mul_mem ha hc) (F.mul_mem (F.mul_mem hb hd) hx2),
      F.add_mem (F.mul_mem ha hd) (F.mul_mem hb hc), by ring⟩
  one_mem' := ⟨1, 0, F.one_mem, F.zero_mem, by ring⟩
  add_mem' := by
    rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
    exact ⟨a + c, b + d, F.add_mem ha hc, F.add_mem hb hd, by ring⟩
  zero_mem' := ⟨0, 0, F.zero_mem, F.zero_mem, by ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨-a, -b, F.neg_mem ha, F.neg_mem hb, by ring⟩
  inv_mem' := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    by_cases h0 : a + b * x = 0
    · rw [h0, inv_zero]
      exact ⟨0, 0, F.zero_mem, F.zero_mem, by ring⟩
    · have hn : a ^ 2 - b ^ 2 * x ^ 2 ≠ 0 := by
        intro hn
        have hfac : (a + b * x) * (a - b * x) = 0 := by linear_combination hn
        have hm : a - b * x = 0 := (mul_eq_zero.mp hfac).resolve_left h0
        by_cases hb0 : b = 0
        · apply h0
          rw [hb0] at hm ⊢
          linarith
        · apply hx
          have : x = a / b := by field_simp; linarith
          rw [this]
          exact F.div_mem ha hb
      have hnK : a ^ 2 - b ^ 2 * x ^ 2 ∈ F :=
        F.sub_mem (F.pow_mem ha 2) (F.mul_mem (F.pow_mem hb 2) hx2)
      refine ⟨a / (a ^ 2 - b ^ 2 * x ^ 2), -b / (a ^ 2 - b ^ 2 * x ^ 2),
        F.div_mem ha hnK, F.div_mem (F.neg_mem hb) hnK, ?_⟩
      field_simp
      ring

theorem mem_quadAdjoin {F : Subfield ℝ} {x : ℝ} {hx2 : x ^ 2 ∈ F} {hx : x ∉ F} {t : ℝ} :
    t ∈ quadAdjoin F x hx2 hx ↔ ∃ a b : ℝ, a ∈ F ∧ b ∈ F ∧ t = a + b * x := Iff.rfl

theorem le_quadAdjoin (F : Subfield ℝ) (x : ℝ) (hx2 : x ^ 2 ∈ F) (hx : x ∉ F) :
    F ≤ quadAdjoin F x hx2 hx := fun a ha => ⟨a, 0, ha, F.zero_mem, by ring⟩

theorem self_mem_quadAdjoin (F : Subfield ℝ) (x : ℝ) (hx2 : x ^ 2 ∈ F) (hx : x ∉ F) :
    x ∈ quadAdjoin F x hx2 hx := ⟨0, 1, F.zero_mem, F.one_mem, by ring⟩

/-- `y ∉ F(x)` from `quadratic_not_affine` of `LambertDigits`. -/
theorem not_mem_quadAdjoin (F : Subfield ℝ) {x y : ℝ} (hx2 : x ^ 2 ∈ F) (hy2 : y ^ 2 ∈ F)
    (hx : x ∉ F) (hy : y ∉ F) (hxy : x * y ∉ F) : y ∉ quadAdjoin F x hx2 hx := by
  rintro ⟨a, b, ha, hb, heq⟩
  exact quadratic_not_affine F hx2 hy2 hx hy hxy ha hb heq

/-- Eight-term Kummer independence over `K` for `x, y, z` with squares in `K`. -/
theorem cubic_eight_linearIndependent (K : Subfield ℝ) {x y z : ℝ}
    (hx2 : x ^ 2 ∈ K) (hy2 : y ^ 2 ∈ K) (hz2 : z ^ 2 ∈ K)
    (hx : x ∉ K) (hy : y ∉ K) (hxy : x * y ∉ K)
    (hz : z ∉ K) (hxz : x * z ∉ K) (hyz : y * z ∉ K) (hxyz : x * y * z ∉ K) :
    LinearIndependent K (fun e : Fin 2 × Fin 2 × Fin 2 =>
      x ^ (e.1 : ℕ) * y ^ (e.2.1 : ℕ) * z ^ (e.2.2 : ℕ)) := by
  classical
  -- the tower `K ≤ K(x) ≤ K(x)(y)`
  set K₁ := quadAdjoin K x hx2 hx with hK₁
  have hKK₁ : K ≤ K₁ := le_quadAdjoin K x hx2 hx
  have hy1 : y ∉ K₁ := not_mem_quadAdjoin K hx2 hy2 hx hy hxy
  have hz1 : z ∉ K₁ := not_mem_quadAdjoin K hx2 hz2 hx hz hxz
  have hyz2 : (y * z) ^ 2 ∈ K := by rw [mul_pow]; exact K.mul_mem hy2 hz2
  have hyz1 : y * z ∉ K₁ :=
    not_mem_quadAdjoin K hx2 hyz2 hx hyz (by rw [← mul_assoc]; exact hxyz)
  have hy21 : y ^ 2 ∈ K₁ := hKK₁ hy2
  have hz21 : z ^ 2 ∈ K₁ := hKK₁ hz2
  set K₂ := quadAdjoin K₁ y hy21 hy1 with hK₂
  have hK₁K₂ : K₁ ≤ K₂ := le_quadAdjoin K₁ y hy21 hy1
  have hz2' : z ∉ K₂ := not_mem_quadAdjoin K₁ hy21 hz21 hy1 hz1 hyz1
  have hxK₂ : x ∈ K₂ := hK₁K₂ (self_mem_quadAdjoin K x hx2 hx)
  have hyK₂ : y ∈ K₂ := self_mem_quadAdjoin K₁ y hy21 hy1
  have hKK₂ : K ≤ K₂ := hKK₁.trans hK₁K₂
  rw [Fintype.linearIndependent_iff]
  intro c hzero e
  have hz : ((c (0, 0, 0) : ℝ) + (c (1, 0, 0) : ℝ) * x + (c (0, 1, 0) : ℝ) * y +
      (c (1, 1, 0) : ℝ) * x * y) +
      ((c (0, 0, 1) : ℝ) + (c (1, 0, 1) : ℝ) * x + (c (0, 1, 1) : ℝ) * y +
      (c (1, 1, 1) : ℝ) * x * y) * z = 0 := by
    have h := hzero
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Subfield.smul_def] at h
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
      one_mul] at h
    linear_combination h
  have mem : ∀ (a b c' d : ℝ), a ∈ K → b ∈ K → c' ∈ K → d ∈ K →
      a + b * x + c' * y + d * x * y ∈ K₂ := by
    intro a b c' d ha hb hc hd
    exact K₂.add_mem (K₂.add_mem (K₂.add_mem (hKK₂ ha) (K₂.mul_mem (hKK₂ hb) hxK₂))
      (K₂.mul_mem (hKK₂ hc) hyK₂)) (K₂.mul_mem (K₂.mul_mem (hKK₂ hd) hxK₂) hyK₂)
  obtain ⟨hA, hB⟩ := affine_eq_zero_of_not_mem K₂ hz2'
    (mem _ _ _ _ (c (0, 0, 0)).property (c (1, 0, 0)).property (c (0, 1, 0)).property
      (c (1, 1, 0)).property)
    (mem _ _ _ _ (c (0, 0, 1)).property (c (1, 0, 1)).property (c (0, 1, 1)).property
      (c (1, 1, 1)).property) hz
  obtain ⟨h000, h100, h010, h110⟩ := quadratic_four_coefficients_eq_zero K hx2 hy2 hx hy hxy
    (c (0, 0, 0)).property (c (1, 0, 0)).property (c (0, 1, 0)).property
    (c (1, 1, 0)).property hA
  obtain ⟨h001, h101, h011, h111⟩ := quadratic_four_coefficients_eq_zero K hx2 hy2 hx hy hxy
    (c (0, 0, 1)).property (c (1, 0, 1)).property (c (0, 1, 1)).property
    (c (1, 1, 1)).property hB
  obtain ⟨e1, e2, e3⟩ := e
  fin_cases e1 <;> fin_cases e2 <;> fin_cases e3 <;> apply Subtype.ext <;> assumption

/-- The four products of a linearly independent quadratic family lie outside `K`. -/
theorem not_mem_of_quadratic_linearIndependent (K : Subfield ℝ) {x y : ℝ}
    (h : LinearIndependent K (fun e : Fin 2 × Fin 2 => x ^ (e.1 : ℕ) * y ^ (e.2 : ℕ))) :
    x ∉ K ∧ y ∉ K ∧ x * y ∉ K := by
  classical
  have key : ∀ (t : ℝ), t ∈ K → ∀ e₀ : Fin 2 × Fin 2, e₀ ≠ (0, 0) →
      x ^ (e₀.1 : ℕ) * y ^ (e₀.2 : ℕ) = t → False := by
    intro t ht e₀ he₀ heq
    have hinj : Function.Injective ![e₀, ((0 : Fin 2), (0 : Fin 2))] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have h2 := h.comp _ hinj
    have hfun : ((fun e : Fin 2 × Fin 2 => x ^ (e.1 : ℕ) * y ^ (e.2 : ℕ)) ∘
        ![e₀, ((0 : Fin 2), (0 : Fin 2))]) = ![t, 1] := by
      funext i
      fin_cases i
      · simpa using heq
      · simp
    rw [hfun, LinearIndependent.pair_iff] at h2
    have := h2 1 (-⟨t, ht⟩) (by simp [Subfield.smul_def])
    exact one_ne_zero this.1
  refine ⟨fun hx => key x hx (1, 0) (by decide) (by simp), fun hy => key y hy (0, 1)
    (by decide) (by simp), fun hxy => key (x * y) hxy (1, 1) (by decide) (by simp)⟩

/-- **Kummer criterion** (proof of `KummerTripleCriterionStatement`). -/
theorem kummerTripleCriterion : KummerTripleCriterionStatement := by
  intro b w hw hroots
  have hu0 : (0 : ℝ) ≤ (b.u : ℝ) := by linarith [b.u_gt_one]
  have hv0 : (0 : ℝ) ≤ (b.v : ℝ) := by linarith [b.v_gt_one]
  obtain ⟨hx, hy, hxy⟩ := not_mem_of_quadratic_linearIndependent b.K b.root_independent
  have hx2 : Real.sqrt (b.u : ℝ) ^ 2 ∈ b.K := by rw [Real.sq_sqrt hu0]; exact b.u.property
  have hy2 : Real.sqrt (b.v : ℝ) ^ 2 ∈ b.K := by rw [Real.sq_sqrt hv0]; exact b.v.property
  have hz2 : Real.sqrt (w : ℝ) ^ 2 ∈ b.K := by rw [Real.sq_sqrt hw.le]; exact w.property
  have h00 := hroots 0 0
  have h10 := hroots 1 0
  have h01 := hroots 0 1
  have h11 := hroots 1 1
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
    mul_one] at h00 h10 h01 h11
  rw [Real.sqrt_mul hu0] at h10
  rw [Real.sqrt_mul hv0] at h01
  rw [Real.sqrt_mul (mul_nonneg hu0 hv0), Real.sqrt_mul hu0] at h11
  exact cubic_eight_linearIndependent b.K hx2 hy2 hz2 hx hy hxy h00 h10 h01 h11

end GelfondSarnak.Baker
