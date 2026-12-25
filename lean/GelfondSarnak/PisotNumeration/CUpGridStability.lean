import GelfondSarnak.PisotNumeration.CUpStatement
import GelfondSarnak.Stability.WindowStability

/-!
# Grid stability for vector grid functions

Paper: c:upper-tree, "Leaf laws and stability": Lemma a:grid-stability is used with the actual
grid denominator `c_grid Q ≤ R ≤ 2 Q^{10}`, coordinatewise. A grid function `f` of
denominator `R` on `ℝ^d/ℤ^d` (`CUpGridFunction`) depends only on the readouts
`⌊R {y_m}⌋`, so if the phase `y ↦ q_b(P(z + D y))` is, coordinatewise and modulo `ℤ`, an affine
function `c_m + y v_m` plus a real polynomial error of size at most `R^{-10}` on the extended
interval, and the shift `b` satisfies `‖b v_m‖ ≤ σ/R` (the displacement condition, e.g.
`2b'Q^{-24} ≤ R^{-2}` with `σ = 1/R`), then the proportion of `y ∈ [0, L)` with
`f(phase(y+r)) ≠ f(phase(y+b+r))` is at most `d · 80 (s+1) σ` when `R^6 B ≤ L`, `|b| ≤ B`.
This is `Stability.window_stability_translated` applied to every coordinate.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Stability
open scoped BigOperators
open Classical

/-- The grid residue `⌊R y⌋ mod R` is read by `windowReadout R y = ⌊R {y}⌋`. -/
theorem cup_floor_modEq_of_windowReadout {R : ℕ} {x y : ℝ}
    (h : windowReadout R x = windowReadout R y) :
    ⌊(R : ℝ) * x⌋ ≡ ⌊(R : ℝ) * y⌋ [ZMOD (R : ℤ)] := by
  have hsplit (t : ℝ) : ⌊(R : ℝ) * t⌋ = ⌊(R : ℝ) * Int.fract t⌋ + (R : ℤ) * ⌊t⌋ := by
    have : (R : ℝ) * t = (R : ℝ) * Int.fract t + (((R : ℤ) * ⌊t⌋ : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [this, Int.floor_add_intCast]
  have hnn (t : ℝ) : 0 ≤ ⌊(R : ℝ) * Int.fract t⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg R) (Int.fract_nonneg t))
  have heq : ⌊(R : ℝ) * Int.fract x⌋ = ⌊(R : ℝ) * Int.fract y⌋ := by
    unfold windowReadout at h
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    simp only [Int.toNat_of_nonneg (hnn x), Int.toNat_of_nonneg (hnn y)] at this
    exact this
  rw [hsplit x, hsplit y, heq]
  exact Int.ModEq.add_left _ (by simp [Int.ModEq, Int.mul_emod_right])

/-- A grid function of denominator `R` is determined by the coordinate readouts. -/
theorem CUpGridFunction.eq_of_windowReadout {d R : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : CUpGridFunction d R f) {y y' : Fin d → ℝ}
    (h : ∀ m, windowReadout R (y m) = windowReadout R (y' m)) : f y = f y' :=
  hf y y' (fun m => cup_floor_modEq_of_windowReadout (h m))

/-- Paper: c:upper-tree, leaf stability (a:grid-stability, vector form). -/
theorem cup_grid_stability {d R L B s : ℕ} (hR : 4 ≤ R) (hB : 0 < B)
    (hL : R ^ 6 * B ≤ L) (hs : 1 ≤ s) {f : (Fin d → ℝ) → ℂ} (hf : CUpGridFunction d R f)
    (c v : Fin d → ℝ) (r : ℝ) (g : Fin d → Polynomial ℝ) (hgdeg : ∀ m, (g m).natDegree ≤ s)
    {σ : ℝ} (hσ : 1 / (R : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (b : ℤ) (hb : |(b : ℝ)| ≤ B) (hreturn : ∀ m, circleNorm ((b : ℝ) * v m) ≤ σ / R)
    (hg : ∀ m, ∀ y ∈ Set.Icc (-(B : ℝ) + r) ((L : ℝ) + B + r),
      |(g m).eval y| ≤ 1 / (R : ℝ) ^ 10) :
    (((Finset.Ico 0 (L : ℤ)).filter fun y : ℤ =>
      f (fun m => (perturbedAffine (c m) (v m) (g m)).eval ((y : ℝ) + r)) ≠
        f (fun m => (perturbedAffine (c m) (v m) (g m)).eval (((y + b : ℤ) : ℝ) + r))).card : ℝ) /
      L ≤ d * (80 * ((s : ℝ) + 1) * σ) := by
  have hLpos : (0 : ℝ) < L := by
    have : 0 < L := (Nat.mul_pos (pow_pos (by omega : 0 < R) 6) hB).trans_le hL
    exact_mod_cast this
  let bad (m : Fin d) : Finset ℤ := (Finset.Ico 0 (L : ℤ)).filter fun y : ℤ =>
    windowReadout R ((perturbedAffine (c m) (v m) (g m)).eval ((y : ℝ) + r)) ≠
      windowReadout R ((perturbedAffine (c m) (v m) (g m)).eval (((y + b : ℤ) : ℝ) + r))
  have hsub : ((Finset.Ico 0 (L : ℤ)).filter fun y : ℤ =>
      f (fun m => (perturbedAffine (c m) (v m) (g m)).eval ((y : ℝ) + r)) ≠
        f (fun m => (perturbedAffine (c m) (v m) (g m)).eval (((y + b : ℤ) : ℝ) + r))) ⊆
      Finset.univ.biUnion bad := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_biUnion]
    by_contra hn
    push Not at hn
    apply hy.2
    apply hf.eq_of_windowReadout
    intro m
    have := hn m (Finset.mem_univ _)
    simp only [bad, Finset.mem_filter, not_and, not_not] at this
    exact this hy.1
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hm (m : Fin d) : ((bad m).card : ℝ) / L ≤ 80 * ((s : ℝ) + 1) * σ :=
    window_stability_translated hR hB hL hs (c m) (v m) r (g m) (hgdeg m) hσ hσone b hb
      (hreturn m) (hg m)
  calc _ ≤ ((∑ m, (bad m).card : ℕ) : ℝ) / L := by
        apply div_le_div_of_nonneg_right _ hLpos.le
        exact_mod_cast hcard
    _ = ∑ m, ((bad m).card : ℝ) / L := by push_cast; rw [div_eq_mul_inv, Finset.sum_mul]; simp only [div_eq_mul_inv]
    _ ≤ ∑ _m : Fin d, 80 * ((s : ℝ) + 1) * σ := Finset.sum_le_sum (fun m _ => hm m)
    _ = d * (80 * ((s : ℝ) + 1) * σ) := by simp

end GelfondSarnak.PisotNumeration
