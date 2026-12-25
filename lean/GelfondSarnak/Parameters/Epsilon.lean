module

public import GelfondSarnak.Parameters.TreeCoverage

@[expose] public section

/-! # A concrete positive local exponent fixed before the scale and the data -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Parameters

open Classical Targets

/-- A finite minimum capped by one, so even an empty auxiliary list is harmless. -/
def positiveMinimum (values : List ℝ) : ℝ := values.foldr min 1

/-- Paper: `b:window-tree`, a finite list of positive parameters has a positive common lower bound.
-/
theorem positiveMinimum_pos {values : List ℝ} (h : ∀ x ∈ values, 0 < x) : 0 < positiveMinimum values := by
  induction values with
  | nil => norm_num [positiveMinimum]
  | cons x xs ih =>
    change 0 < min x (positiveMinimum xs)
    exact lt_min (h x (by simp)) (ih (fun y hy => h y (by simp only [List.mem_cons]; exact Or.inr hy)))

/-- Paper: `b:window-tree`, the selected minimum is below every listed parameter. -/
theorem positiveMinimum_le {values : List ℝ} {x : ℝ} (hx : x ∈ values) : positiveMinimum values ≤ x := by
  induction values with
  | nil => simp at hx
  | cons y ys ih =>
    change min y (positiveMinimum ys) ≤ x
    rcases List.mem_cons.1 hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hx)

/-- The finite list contains exactly the root and all subsequently processed internal parameters. -/
def internalGammas {shape : LocalShape} (fixed : LocalFixed shape) : List ℝ :=
  rootGamma fixed :: (parameterTree fixed).processed.map (fun r => r.gamma fixed)

/-- The common positive internal contraction parameter. -/
def minimumGamma {shape : LocalShape} (fixed : LocalFixed shape) : ℝ := positiveMinimum (internalGammas fixed)

/-- The common positive lower-height parameter. -/
def minimumHeight {shape : LocalShape} (fixed : LocalFixed shape) : ℝ :=
  positiveMinimum (List.ofFn fixed.heightScale)

/-- The number of leaves is selected by the parameter recursion, before `N` is chosen. -/
def leafCount {shape : LocalShape} (fixed : LocalFixed shape) : ℕ := (parameterTree fixed).pending.length

/-- Paper: `b:window-tree`, the internal minimum is positive. -/
theorem minimumGamma_pos {shape : LocalShape} (fixed : LocalFixed shape) : 0 < minimumGamma fixed := by
  apply positiveMinimum_pos
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact rootGamma_pos fixed
  · obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
    exact r.gamma_pos fixed

/-- Paper: `b:window-tree`, the height minimum is positive. -/
theorem minimumHeight_pos {shape : LocalShape} (fixed : LocalFixed shape) : 0 < minimumHeight fixed := by
  apply positiveMinimum_pos
  intro x hx
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
  exact fixed.heightScale_pos a

/-- Paper: `b:window-tree`, the internal minimum is below the root parameter. -/
theorem minimumGamma_le_root {shape : LocalShape} (fixed : LocalFixed shape) :
    minimumGamma fixed ≤ rootGamma fixed := positiveMinimum_le (by simp [internalGammas])

/-- Paper: `b:window-tree`, the internal minimum is below every actual internal-node parameter. -/
theorem minimumGamma_le_record {shape : LocalShape} (fixed : LocalFixed shape)
    {r : ProcessingRecord shape} (hr : r ∈ (parameterTree fixed).processed) :
    minimumGamma fixed ≤ r.gamma fixed := by
  apply positiveMinimum_le
  exact List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨r, hr, rfl⟩))

/-- Paper: `b:window-tree`, the height minimum is below each base's fixed lower height. -/
theorem minimumHeight_le {shape : LocalShape} (fixed : LocalFixed shape) (a : Fin shape.baseCount) :
    minimumHeight fixed ≤ fixed.heightScale a := positiveMinimum_le (List.mem_ofFn.2 ⟨a, rfl⟩)

/-- The exact nonlinear choice of the common exponent, after the finite tree and all leaf exponents
exist. -/
def nonlinearEpsilon {shape : LocalShape} (fixed : LocalFixed shape) : ℝ :=
  min (minimumGamma fixed / (100000 * (shape.degree : ℝ) ^ 2 * leafExponent shape.degree (leafCount fixed) 0))
    (minimumHeight fixed / (100 * ((shape.degree : ℝ) + 10)))

/-- The separate affine choice prescribed in the paper. -/
def affineEpsilon {shape : LocalShape} (fixed : LocalFixed shape) : ℝ :=
  min (1 / 1000000) (minimumHeight fixed / (100 * ((shape.degree : ℝ) + 10)))

/-- The final exponent uses only the fixed local parameters and its finite tree. -/
def localEpsilon {shape : LocalShape} (fixed : LocalFixed shape) : ℝ :=
  if shape.degree = 1 then affineEpsilon fixed else nonlinearEpsilon fixed

/-- Paper: `b:window-tree`, the first leaf exponent is positive. -/
theorem firstLeafExponent_pos {shape : LocalShape} (fixed : LocalFixed shape) :
    (0 : ℝ) < leafExponent shape.degree (leafCount fixed) 0 := by
  exact_mod_cast reverseLeafExponent_pos shape.degree_pos (leafCount fixed) (leafCount fixed - 0)

/-- Paper: `b:window-tree`, the concrete nonlinear exponent is strictly positive. -/
theorem nonlinearEpsilon_pos {shape : LocalShape} (fixed : LocalFixed shape) : 0 < nonlinearEpsilon fixed := by
  have hs : (0 : ℝ) < shape.degree := by exact_mod_cast shape.degree_pos
  exact lt_min (div_pos (minimumGamma_pos fixed) (by positivity [firstLeafExponent_pos fixed]))
    (div_pos (minimumHeight_pos fixed) (by positivity))

/-- Paper: `b:window-tree`, the affine exponent is strictly positive. -/
theorem affineEpsilon_pos {shape : LocalShape} (fixed : LocalFixed shape) : 0 < affineEpsilon fixed := by
  have hs : (0 : ℝ) ≤ shape.degree := Nat.cast_nonneg _
  exact lt_min (by norm_num) (div_pos (minimumHeight_pos fixed) (by positivity))

/-- Paper: `b:window-tree`, the final local exponent is strictly positive in both regimes. -/
theorem localEpsilon_pos {shape : LocalShape} (fixed : LocalFixed shape) : 0 < localEpsilon fixed := by
  unfold localEpsilon
  split_ifs
  · exact affineEpsilon_pos fixed
  · exact nonlinearEpsilon_pos fixed

/-- Paper: `b:window-tree`, the leaf scales fit every internal contraction budget. -/
theorem nonlinearEpsilon_gamma_budget {shape : LocalShape} (fixed : LocalFixed shape)
    {gamma : ℝ} (hgamma : minimumGamma fixed ≤ gamma) :
    nonlinearEpsilon fixed * leafExponent shape.degree (leafCount fixed) 0 ≤
      gamma / (100000 * (shape.degree : ℝ) ^ 2) := by
  have hs : (0 : ℝ) < shape.degree := by exact_mod_cast shape.degree_pos
  have hE := firstLeafExponent_pos fixed
  have hmin : nonlinearEpsilon fixed ≤ minimumGamma fixed /
      (100000 * (shape.degree : ℝ) ^ 2 * leafExponent shape.degree (leafCount fixed) 0) := min_le_left _ _
  have h := (le_div_iff₀ (by positivity)).1 hmin
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ = nonlinearEpsilon fixed *
      (100000 * (shape.degree : ℝ) ^ 2 * leafExponent shape.degree (leafCount fixed) 0) := by ring
    _ ≤ minimumGamma fixed := h
    _ ≤ gamma := hgamma

/-- Paper: `b:window-tree`, the common local exponent fits every lower-height budget. -/
theorem localEpsilon_height_budget {shape : LocalShape} (fixed : LocalFixed shape) (a : Fin shape.baseCount) :
    localEpsilon fixed ≤ fixed.heightScale a / (100 * ((shape.degree : ℝ) + 10)) := by
  have hd : (0 : ℝ) ≤ 100 * ((shape.degree : ℝ) + 10) := by positivity
  have hm := div_le_div_of_nonneg_right (minimumHeight_le fixed a) hd
  unfold localEpsilon
  split_ifs
  · exact (min_le_right _ _).trans hm
  · exact (min_le_right _ _).trans hm

/-- Paper: `b:window-tree`, the affine choice has an absolute upper bound. -/
theorem localEpsilon_affine_bound {shape : LocalShape} (fixed : LocalFixed shape) (hs : shape.degree = 1) :
    localEpsilon fixed ≤ 1 / 1000000 := by
  simpa only [localEpsilon, hs, if_pos, affineEpsilon] using
    (min_le_left (1 / 1000000 : ℝ) (minimumHeight fixed / (100 * ((shape.degree : ℝ) + 10))))

/-- Paper: `b:window-tree`, the first leaf scale fits every internal node for every permissible
common radix. -/
theorem first_leaf_scale_bound {shape : LocalShape} (fixed : LocalFixed shape) (hs : 2 ≤ shape.degree)
    {N Q gamma : ℝ} (hN : 1 ≤ N) (hQ : 0 ≤ Q)
    (hQscale : Q ≤ N ^ localEpsilon fixed) (hgamma : minimumGamma fixed ≤ gamma) :
    Q ^ leafExponent shape.degree (leafCount fixed) 0 ≤
      N ^ (gamma / (100000 * (shape.degree : ℝ) ^ 2)) := by
  have heps : localEpsilon fixed = nonlinearEpsilon fixed := by
    simp only [localEpsilon, if_neg (show shape.degree ≠ 1 by omega)]
  calc
    _ ≤ (N ^ localEpsilon fixed) ^ leafExponent shape.degree (leafCount fixed) 0 :=
      pow_le_pow_left₀ hQ hQscale _
    _ = N ^ (localEpsilon fixed * leafExponent shape.degree (leafCount fixed) 0) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hN)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by
      rw [heps]
      exact nonlinearEpsilon_gamma_budget fixed hgamma)

end GelfondSarnak.Parameters
