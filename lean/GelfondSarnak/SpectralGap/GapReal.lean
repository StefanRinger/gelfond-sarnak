import GelfondSarnak.SpectralGap.GapEigen

/-!
# Real spectral multipliers

Paper: e:analytic. A multiplier `c` on the roots that commutes with complex conjugation
defines a real matrix acting diagonally in the eigenvector coordinates. Stable and unstable
projections, the maps `y ↦ r P_s y + r M^{-qn} P_u y` of the generic point selection and the
displacements along unstable and stable leaves are all of this form.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open Matrix
open scoped BigOperators ComplexConjugate

variable {d : ℕ} {σ : Substitution (Fin d)}

/-- A real vector viewed as a complex vector. -/
def gapOfReal (y : Fin d → ℝ) : Fin d → ℂ := fun i => (y i : ℂ)

theorem gapOfReal_injective : Function.Injective (gapOfReal (d := d)) := by
  intro x y h; funext i; exact Complex.ofReal_injective (congrFun h i)

theorem gapOfReal_add (x y : Fin d → ℝ) : gapOfReal (x + y) = gapOfReal x + gapOfReal y := by
  funext i; simp [gapOfReal]

theorem gapOfReal_smul (r : ℝ) (x : Fin d → ℝ) : gapOfReal (r • x) = (r : ℂ) • gapOfReal x := by
  funext i; simp [gapOfReal]

theorem star_gapOfReal (y : Fin d → ℝ) : star (gapOfReal y) = gapOfReal y := by
  funext i; simp [gapOfReal]

/-- The conjugate root. -/
def gapConjRoot (α : GapRoot σ) : GapRoot σ := ⟨conj (α : ℂ), gap_conj_mem σ α.2⟩

@[simp] theorem gapConjRoot_val (α : GapRoot σ) : (gapConjRoot α : ℂ) = conj (α : ℂ) := rfl

/-- The complex operator acting by `c α` on the eigenvector of `α`. -/
def gapMult (hirr : IrreducibleIncidence σ) (c : GapRoot σ → ℂ) :
    (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
  (gapEigBasis σ hirr).constr ℂ fun α => c α • gapEigvec σ α

theorem gapXi_gapMult (hirr : IrreducibleIncidence σ) (c : GapRoot σ → ℂ) (α : GapRoot σ)
    (x : Fin d → ℂ) : gapXi hirr α (gapMult hirr c x) = c α * gapXi hirr α x := by
  conv_lhs => rw [gapXi_sum hirr x]
  simp only [map_sum, map_smul, gapMult, ← gapEigBasis_apply hirr, Module.Basis.constr_basis]
  rw [show gapXi hirr α (∑ β, gapXi hirr β x • c β • (gapEigBasis σ hirr) β) =
      ∑ β, gapXi hirr α (gapXi hirr β x • c β • (gapEigBasis σ hirr) β) by simp [gapXi, map_sum]]
  simp only [gapXi_smul, gapEigBasis_apply, gapXi_eigvec]
  simp [mul_comm]

theorem gap_eq_of_xi (hirr : IrreducibleIncidence σ) {x y : Fin d → ℂ}
    (h : ∀ α, gapXi hirr α x = gapXi hirr α y) : x = y := by
  rw [gapXi_sum hirr x, gapXi_sum hirr y]; simp [h]

theorem gapMult_eig (hirr : IrreducibleIncidence σ) (c : GapRoot σ → ℂ) {w : Fin d → ℂ}
    (β : GapRoot σ) (hw : complexIncidence σ *ᵥ w = (β : ℂ) • w) :
    gapMult hirr c w = c β • w := by
  apply gap_eq_of_xi hirr
  intro α
  rw [gapXi_gapMult, gapXi_smul]
  by_cases h : α = β
  · rw [h]
  · rw [gapXi_of_eig hirr hw α (fun e => h (Subtype.ext e))]; simp

theorem gap_star_eig {w : Fin d → ℂ} {l : ℂ} (hw : complexIncidence σ *ᵥ w = l • w) :
    complexIncidence σ *ᵥ star w = conj l • star w := by
  funext i
  have h := congrFun hw i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h ⊢
  calc ∑ j, complexIncidence σ i j * star w j = conj (∑ j, complexIncidence σ i j * w j) := by
        simp [map_sum, complexIncidence]
    _ = conj (l * w i) := by rw [h]
    _ = conj l * star w i := by simp

/-- Conjugation-compatible multipliers commute with complex conjugation. -/
theorem gapMult_star (hirr : IrreducibleIncidence σ) (c : GapRoot σ → ℂ)
    (hc : ∀ α, c (gapConjRoot α) = conj (c α)) (x : Fin d → ℂ) :
    star (gapMult hirr c x) = gapMult hirr c (star x) := by
  conv_lhs => rw [gapXi_sum hirr x]
  conv_rhs => rw [gapXi_sum hirr x]
  simp only [map_sum, map_smul, star_sum, star_smul]
  apply Finset.sum_congr rfl
  intro β _
  rw [gapMult_eig hirr c β (gapEigvec_spec σ β),
    gapMult_eig hirr c (gapConjRoot β) (gap_star_eig (gapEigvec_spec σ β)), hc]
  simp only [star_smul, RCLike.star_def, smul_smul, mul_comm]

/-- The real matrix of a conjugation-compatible multiplier. -/
def gapRealOp (hirr : IrreducibleIncidence σ) (c : GapRoot σ → ℂ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (gapMult hirr c (Pi.single j 1) i).re

theorem gapRealOp_spec (hirr : IrreducibleIncidence σ) (c : GapRoot σ → ℂ)
    (hc : ∀ α, c (gapConjRoot α) = conj (c α)) (y : Fin d → ℝ) :
    gapOfReal (gapRealOp hirr c *ᵥ y) = gapMult hirr c (gapOfReal y) := by
  have hreal : ∀ j i, ((gapMult hirr c (Pi.single j 1) i).re : ℂ) =
      gapMult hirr c (Pi.single j 1) i := by
    intro j i
    have h := congrFun (gapMult_star hirr c hc (Pi.single j 1)) i
    have hs : star (Pi.single j (1 : ℂ) : Fin d → ℂ) = Pi.single j 1 := by
      funext k; by_cases hk : k = j <;> simp [Pi.single_apply, hk]
    rw [hs] at h
    simp only [Pi.star_apply, RCLike.star_def] at h
    exact Complex.conj_eq_iff_re.1 h
  have hy : gapOfReal y = ∑ j, (y j : ℂ) • (Pi.single j 1 : Fin d → ℂ) := by
    funext i; simp [gapOfReal, Pi.single_apply]
  rw [hy, map_sum]
  funext i
  simp only [gapOfReal, gapRealOp, Matrix.mulVec, dotProduct, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, hreal]
  apply Finset.sum_congr rfl; intro j _; ring

theorem gapXi_gapRealOp (hirr : IrreducibleIncidence σ) (c : GapRoot σ → ℂ)
    (hc : ∀ α, c (gapConjRoot α) = conj (c α)) (α : GapRoot σ) (y : Fin d → ℝ) :
    gapXi hirr α (gapOfReal (gapRealOp hirr c *ᵥ y)) = c α * gapXi hirr α (gapOfReal y) := by
  rw [gapRealOp_spec hirr c hc, gapXi_gapMult]

theorem gapRealOp_isUnit (hirr : IrreducibleIncidence σ) (c : GapRoot σ → ℂ)
    (hc : ∀ α, c (gapConjRoot α) = conj (c α)) (h0 : ∀ α, c α ≠ 0) :
    IsUnit (gapRealOp hirr c) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  apply gapOfReal_injective
  apply gap_eq_of_xi hirr
  intro α
  have := congrArg (fun v => gapXi hirr α (gapOfReal v)) hxy
  simp only [gapXi_gapRealOp hirr c hc] at this
  exact mul_left_cancel₀ (h0 α) this

/-- The real incidence matrix. -/
def gapRealIncidence (σ : Substitution (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (incidenceMatrix σ).map (Nat.cast : ℕ → ℝ)

theorem gapOfReal_mulVec_incidence (y : Fin d → ℝ) :
    gapOfReal (gapRealIncidence σ *ᵥ y) = complexIncidence σ *ᵥ gapOfReal y := by
  funext i; simp [gapOfReal, gapRealIncidence, complexIncidence, Matrix.mulVec, dotProduct]

theorem gapOfReal_mulVec_incidence_pow (n : ℕ) (y : Fin d → ℝ) :
    gapOfReal ((gapRealIncidence σ ^ n) *ᵥ y) = (complexIncidence σ ^ n) *ᵥ gapOfReal y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, gapOfReal_mulVec_incidence, ih, pow_succ',
        Matrix.mulVec_mulVec]

theorem gapXi_incidence_pow (hirr : IrreducibleIncidence σ) (n : ℕ) (α : GapRoot σ)
    (y : Fin d → ℝ) :
    gapXi hirr α (gapOfReal ((gapRealIncidence σ ^ n) *ᵥ y)) =
      (α : ℂ) ^ n * gapXi hirr α (gapOfReal y) := by
  rw [gapOfReal_mulVec_incidence_pow, gapXi_pow]

end GelfondSarnak.Spectral
