module

public import GelfondSarnak.Local.FreshFormalReturn
public import GelfondSarnak.Local.HigherReturns

@[expose] public section

/-! # The root initializes the actual descending Taylor-return induction -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Local

open Classical Parameters Targets Polynomial Filter

/-- Paper: `b:sp-aff`, the top translated Taylor coefficient is independent of every translation
variable. -/
theorem scaledTaylor_coeff_top (P : ℝ[X]) {s : ℕ} (hP : P.natDegree = s) (z D M : ℝ) :
    (scaledTaylor P z D M).coeff s = D ^ s * P.leadingCoeff / M := by
  rw [← hP]
  simp only [scaledTaylor, coeff_C_mul, comp_C_mul_X_coeff, coeff_taylor_natDegree]
  ring

/-- Paper: `b:sp-aff`, the true root child initializes the highest-order return on every assigned
height. -/
theorem eventually_actual_root_high_return {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (datum : LocalDatum shape), LocalRootTests grid datum → ∀ (x : ℕ → ℤ)
      (i : Fin (parameterTree fixed).created.length), (treeNode fixed i).parent = 0 →
      ∀ height, height ∈ nodeHeightRange grid (treeNode fixed i) →
      ∀ (P : ℝ[X]), P.natDegree = shape.degree → P.leadingCoeff = datum.leading (treeNode fixed i).group →
      ∀ z : ℝ, HigherReturns shape.degree shape.degree (N ^ (-rootGamma fixed / 2))
        (scaledTaylor P z
          (actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length (i.val + 1))
          ((localBaseRadix fixed (localEpsilon fixed) N (treeNode fixed i).base : ℝ) ^ height)) := by
  filter_upwards [eventually_actualTree_final_returns fixed hs, eventual_local_radix_bounds fixed,
    eventually_gt_atTop (1 : ℝ)] with N hreturns hradix hN
  intro grid datum hroot x i hp height hheight P hP hleading z index hil his
  have hieq : index = shape.degree := by omega
  subst index
  let l := actualTreeMultiplier fixed hs grid datum x i
  let steps := actualTreeSteps fixed hs grid datum x (parameterTree fixed).created.length
  let Q := localBaseRadix fixed (localEpsilon fixed) N (treeNode fixed i).base
  let small := Q ^ height
  let large := Q ^ nodeUpperHeight grid (treeNode fixed i)
  have hQ : 2 ≤ Q := by have := (hradix.2 (treeNode fixed i).base).2.2; dsimp only [Q]; omega
  have hsmall : 0 < small := pow_pos (by omega : 0 < Q) _
  have hlarge : 0 < large := pow_pos (by omega : 0 < Q) _
  have hsmallR : (small : ℝ) ≠ 0 := by exact_mod_cast hsmall.ne'
  have hwidth := actual_node_width hs grid (u := treeNode fixed i) (List.get_mem _ _) hN hQ hradix.1 hheight
  have hdiv : small ∣ large := hwidth.1
  have hparentGamma := root_parent_gamma fixed (u := treeNode fixed i) (List.get_mem _ _) hp
  have hratio : ((large / small : ℕ) : ℝ) ≤ N ^ (rootGamma fixed / 10) := by
    rw [Nat.cast_div hdiv hsmallR]
    simpa only [small, large, Q, Nat.cast_pow, hparentGamma] using hwidth.2.1.trans hwidth.2.2
  have horder : treeParentOrder fixed i = shape.degree := by simp only [treeParentOrder, dif_pos hp]
  have hcount : treeParentCoefficients fixed i = 1 := by simp only [treeParentCoefficients, dif_pos hp]
  have hstep : steps (i.val + 1) = datum.returnModulus * l := by
    dsimp only [steps]
    rw [actualTreeSteps_final_child]
    simp only [hp, actualTreeSteps, causalSteps_root, l]
  let j : Fin ((treeCausalPlan fixed hs).coefficients i) := ⟨0, (treeCausalPlan fixed hs).coefficients_pos i⟩
  have ht := (hreturns grid datum hroot x i).2.2 j
  rw [treeCausalCoefficients_root fixed hs grid datum x i steps hp j, horder, hcount,
    hp, treeNodeScale_zero] at ht
  let value := (steps (i.val + 1) : ℝ) ^ shape.degree * P.leadingCoeff
  have hvalue : circleNorm (value / (large : ℝ)) ≤ N ^ (-rootGamma fixed) := by
    convert ht using 1
    · congr 1
      dsimp only [value, large, Q, treeChildModulus]
      rw [hstep, hleading]
      push_cast
      ring
    · rfl
  have hh := (circleNorm_modulus_divisor hsmall hlarge hdiv value).trans
    (mul_le_mul hratio hvalue (circleNorm_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hN.le) _))
  have hpow : N ^ (rootGamma fixed / 10) * N ^ (-rootGamma fixed) ≤ N ^ (-rootGamma fixed / 2) := by
    rw [← Real.rpow_add (zero_lt_one.trans hN)]
    apply Real.rpow_le_rpow_of_exponent_le hN.le
    linarith [rootGamma_pos fixed]
  have hfinal := hh.trans hpow
  rw [scaledTaylor_coeff_top P hP]
  simpa only [value, steps, small, Q, Nat.cast_pow] using hfinal

end GelfondSarnak.Local
