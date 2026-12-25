import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# Case (B), part 2 of `c:pisot-separation`: elementary bounds for the absolute height

Paper, proof of `c:pisot-separation` (2) in case (B) (the paragraphs "For `b = −j < 0` and
`d ≥ 3` …" and "For `d = 2`, `N_β > 1` …"). The application of Lemma `c:small-coefficients`
needs upper and lower bounds for the absolute logarithmic Weil height
`h = NumberField.absLogHeight₁` of a few explicit elements of a number field. Mathlib defines
`absLogHeight₁ y` through the field `ℚ(y)` and provides no API for it; this file proves the
elementary facts used:

* `cnegH_absLogHeight₁_eq`: `h(y) = [ℚ(y):ℚ]⁻¹ · logHeight₁(y)` computed in `ℚ(y)`;
* `cnegH_absLogHeight₁_nonneg`, `cnegH_absLogHeight₁_inv` (`h(y⁻¹) = h(y)`);
* `cnegH_log_le_absLogHeight₁`: `log |τ y| ≤ [K:ℚ] h(y)` for every embedding `τ : K → ℂ`
  (lower bound by one archimedean place);
* `cnegH_absLogHeight₁_le`: `h(y) ≤ 2 log D + log B` if `D y` is an algebraic integer
  (`D ≥ 1`) and all conjugates of `y` have modulus at most `B ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open NumberField IntermediateField Height Polynomial

/-- The absolute logarithmic height of `y` through any intermediate field `E = ℚ(y)`:
`h(y) = [E:ℚ]⁻¹ logHeight₁_E(y)`. -/
theorem cnegH_absLogHeight₁_eq {K : Type*} [Field K] [CharZero K] (y : K)
    (hy : IsIntegral ℚ y) (E : IntermediateField ℚ K) (hE : ℚ⟮y⟯ = E) [NumberField E]
    (hyE : y ∈ E) :
    absLogHeight₁ y = (Module.finrank ℚ E : ℝ)⁻¹ * logHeight₁ (⟨y, hyE⟩ : E) := by
  subst hE
  unfold absLogHeight₁ absMulHeight₁
  rw [dite_eq_left_of_eq_true (eq_true hy), Real.log_rpow (mulHeight₁_pos _)]
  rfl

theorem cnegH_absLogHeight₁_nonneg {K : Type*} [Field K] [CharZero K] (y : K) :
    0 ≤ absLogHeight₁ y := by
  by_cases hy : IsIntegral ℚ y
  · have : FiniteDimensional ℚ ℚ⟮y⟯ := adjoin.finiteDimensional hy
    have : NumberField ℚ⟮y⟯ := {}
    rw [cnegH_absLogHeight₁_eq y hy _ rfl (mem_adjoin_simple_self ℚ y)]
    exact mul_nonneg (by positivity) (zero_le_logHeight₁ _)
  · unfold absLogHeight₁ absMulHeight₁
    rw [dite_eq_right_of_eq_false (eq_false hy)]
    simp

section NF

variable {K : Type*} [Field K] [NumberField K]

theorem cnegH_isIntegral_rat (y : K) : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y

/-- `h(y⁻¹) = h(y)`. -/
theorem cnegH_absLogHeight₁_inv (y : K) : absLogHeight₁ y⁻¹ = absLogHeight₁ y := by
  have hy := cnegH_isIntegral_rat y
  have hmem : y⁻¹ ∈ ℚ⟮y⟯ := inv_mem (mem_adjoin_simple_self ℚ y)
  have hE : ℚ⟮y⁻¹⟯ = ℚ⟮y⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]; exact hmem
    · rw [adjoin_simple_le_iff]
      simpa using inv_mem (mem_adjoin_simple_self ℚ y⁻¹)
  have : FiniteDimensional ℚ ℚ⟮y⟯ := adjoin.finiteDimensional hy
  have : NumberField ℚ⟮y⟯ := {}
  rw [cnegH_absLogHeight₁_eq y⁻¹ (cnegH_isIntegral_rat _) ℚ⟮y⟯ hE hmem,
    cnegH_absLogHeight₁_eq y hy ℚ⟮y⟯ rfl (mem_adjoin_simple_self ℚ y)]
  congr 1
  have : (⟨y⁻¹, hmem⟩ : ℚ⟮y⟯) = (⟨y, mem_adjoin_simple_self ℚ y⟩ : ℚ⟮y⟯)⁻¹ := by
    apply Subtype.ext
    simp
  rw [this, logHeight₁_inv]

/-- `[ℚ(y):ℚ] ≤ [K:ℚ]`. -/
theorem cnegH_finrank_adjoin_le (y : K) :
    Module.finrank ℚ ℚ⟮y⟯ ≤ Module.finrank ℚ K := by
  rw [adjoin.finrank (cnegH_isIntegral_rat y)]
  exact minpoly.natDegree_le y

/-- The logarithmic height of an algebraic integer whose conjugates are bounded by `M ≥ 1`. -/
theorem cnegH_logHeight₁_le_of_integral {F : Type*} [Field F] [NumberField F] (z : F)
    (hz : IsIntegral ℤ z) {M : ℝ} (hM : 1 ≤ M) (hb : ∀ ψ : F →+* ℂ, ‖ψ z‖ ≤ M) :
    logHeight₁ z ≤ Module.finrank ℚ F * Real.log M := by
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ v : FinitePlace F, Real.posLog (v z) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v z)]
    have h1 := FinitePlace.norm_le_one F v.maximalIdeal (⟨z, hz⟩ : 𝓞 F)
    rwa [FinitePlace.norm_embedding_eq] at h1
  rw [hfin, add_zero, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hM)]
  refine Real.posLog_le_posLog (by linarith [apply_nonneg w z]) ?_
  rw [← InfinitePlace.norm_embedding_eq]
  exact hb _

/-- Every complex embedding of `ℚ(y)` sends `y` to a conjugate `τ y`, `τ : K → ℂ`. -/
theorem cnegH_exists_emb_of_adjoin (y : K) (ψ : ℚ⟮y⟯ →+* ℂ) :
    ∃ τ : K →+* ℂ, τ y = ψ (AdjoinSimple.gen ℚ y) := by
  have hy := cnegH_isIntegral_rat y
  have : FiniteDimensional ℚ ℚ⟮y⟯ := adjoin.finiteDimensional hy
  have hroot : ψ (AdjoinSimple.gen ℚ y) ∈ (minpoly ℚ y).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hy, ?_⟩
    have h := Polynomial.aeval_algHom_apply ψ.toRatAlgHom (AdjoinSimple.gen ℚ y) (minpoly ℚ y)
    rw [aeval_gen_minpoly, map_zero] at h
    exact h
  rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ y] at hroot
  obtain ⟨τ, hτ⟩ := hroot
  exact ⟨τ, hτ⟩

/-- Upper bound: if `D y` is an algebraic integer (`D ≥ 1`) and every conjugate of `y` has
modulus at most `B ≥ 1`, then `h(y) ≤ 2 log D + log B`. -/
theorem cnegH_absLogHeight₁_le (y : K) {D : ℕ} (hD : 0 < D)
    (hint : IsIntegral ℤ ((D : K) * y)) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ τ : K →+* ℂ, ‖τ y‖ ≤ B) :
    absLogHeight₁ y ≤ 2 * Real.log D + Real.log B := by
  have hy := cnegH_isIntegral_rat y
  have : FiniteDimensional ℚ ℚ⟮y⟯ := adjoin.finiteDimensional hy
  have : NumberField ℚ⟮y⟯ := {}
  set E := ℚ⟮y⟯ with hEdef
  set g : E := AdjoinSimple.gen ℚ y with hg
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDB : (1 : ℝ) ≤ D * B := by nlinarith
  have hn : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  rw [cnegH_absLogHeight₁_eq y hy E rfl (mem_adjoin_simple_self ℚ y)]
  change (Module.finrank ℚ E : ℝ)⁻¹ * logHeight₁ g ≤ _
  -- `D g` is integral in `E`
  have hintE : IsIntegral ℤ ((D : E) * g) := by
    refine (isIntegral_algHom_iff ((IntermediateField.val E).restrictScalars ℤ)
      Subtype.val_injective).mp ?_
    simpa [g] using hint
  have hconj : ∀ ψ : E →+* ℂ, ‖ψ g‖ ≤ B := fun ψ => by
    obtain ⟨τ, hτ⟩ := cnegH_exists_emb_of_adjoin y ψ
    rw [hg, ← hτ]; exact hb τ
  have h1 : logHeight₁ ((D : E) * g) ≤ Module.finrank ℚ E * Real.log (D * B) := by
    refine cnegH_logHeight₁_le_of_integral _ hintE hDB fun ψ => ?_
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hconj ψ) (by positivity)
  have h2 : logHeight₁ (D : E) ≤ Module.finrank ℚ E * Real.log D := by
    refine cnegH_logHeight₁_le_of_integral _ ?_ hD1 fun ψ => ?_
    · exact isIntegral_natCast D
    · rw [map_natCast, Complex.norm_natCast]
  have hDE : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
  have h3 : logHeight₁ g ≤ logHeight₁ ((D : E) * g) + logHeight₁ (D : E) := by
    have := logHeight₁_mul_le ((D : E) * g) ((D : E)⁻¹)
    rwa [mul_comm (D : E) g, mul_assoc, mul_inv_cancel₀ hDE, mul_one, logHeight₁_inv,
      mul_comm g] at this
  rw [Real.log_mul (by positivity) (by positivity)] at h1
  rw [inv_mul_le_iff₀ hn]
  nlinarith

/-- Lower bound by one archimedean place: `log |τ y| ≤ [K:ℚ] h(y)`. -/
theorem cnegH_log_le_absLogHeight₁ (y : K) (τ : K →+* ℂ) :
    Real.log ‖τ y‖ ≤ Module.finrank ℚ K * absLogHeight₁ y := by
  have hy := cnegH_isIntegral_rat y
  have : FiniteDimensional ℚ ℚ⟮y⟯ := adjoin.finiteDimensional hy
  have : NumberField ℚ⟮y⟯ := {}
  set E := ℚ⟮y⟯ with hEdef
  set g : E := AdjoinSimple.gen ℚ y with hg
  have hn : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hnK : (Module.finrank ℚ E : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast cnegH_finrank_adjoin_le y
  have hh0 := cnegH_absLogHeight₁_nonneg y
  have heq := cnegH_absLogHeight₁_eq y hy E rfl (mem_adjoin_simple_self ℚ y)
  change absLogHeight₁ y = (Module.finrank ℚ E : ℝ)⁻¹ * logHeight₁ g at heq
  set w₀ : InfinitePlace E := InfinitePlace.mk (τ.comp (algebraMap E K)) with hw₀
  have hw : w₀ g = ‖τ y‖ := by
    rw [hw₀, InfinitePlace.apply]
    rfl
  have hlow : Real.log ‖τ y‖ ≤ logHeight₁ g := by
    rw [NumberField.logHeight₁_eq]
    have hfin : 0 ≤ ∑ᶠ v : FinitePlace E, Real.posLog (v g) :=
      finsum_nonneg fun v => Real.posLog_nonneg
    have hsum : (w₀.mult : ℝ) * Real.posLog (w₀ g) ≤
        ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.posLog (w g) :=
      Finset.single_le_sum (f := fun w : InfinitePlace E => (w.mult : ℝ) * Real.posLog (w g))
        (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w₀)
    have hm : (1 : ℝ) ≤ w₀.mult := InfinitePlace.one_le_mult
    have hp : Real.log ‖τ y‖ ≤ Real.posLog (w₀ g) := by
      rw [hw, Real.posLog_apply]; exact le_max_right _ _
    have hp0 : 0 ≤ Real.posLog (w₀ g) := Real.posLog_nonneg
    nlinarith
  have : logHeight₁ g = Module.finrank ℚ E * absLogHeight₁ y := by
    rw [heq]; field_simp
  rw [this] at hlow
  nlinarith

end NF

end GelfondSarnak.PisotNumeration
