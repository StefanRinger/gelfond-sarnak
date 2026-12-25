module

public import GelfondSarnak.Local.AffineOriginalUpper

@[expose] public section

/-! # One uniform threshold for the complete original affine upper step -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local
open Parameters Targets Filter

/-- Paper: b:sp-iteration. The actual one-stage direction
budget contains every original affine window and all twist directions. -/
theorem originalAffineDirections_cover {shape : LocalShape} (fixed : LocalFixed shape) :
    localWindowCap fixed ≤ originalUpperDirections fixed 0 := by
  simp only [originalUpperDirections, upperStageDirectionCap, upperStageCopyCap, mul_one]
  omega

/-- Paper: b:sp-iteration. The full affine upper estimate has
a scale threshold chosen before every digit weight, original datum and
frequency. All interval, radix, window-count and twist budgets are
discharged for the exact Q^200 original drawing laws. -/
theorem eventually_affine_original_upper {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : shape.degree = 1) :
    ∀ᶠ N : ℝ in atTop, ∀ (hN : 1 ≤ N)
      (grid : LocalGrid fixed (localEpsilon fixed) N) (weights : LocalWeights shape)
      (datum : LocalDatum shape) (hroot : LocalRootTests grid datum)
      (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
      (hfallback : originalUpperFallback grid ∈ originalUpperWindows grid),
    let a := originalUpperDirections fixed 0
    let family := affineOriginalFamily grid datum hs hroot hQ a (originalUpperFallback grid) hfallback
    letI : Nonempty (Fin (localOuterLength N)) := ⟨⟨0,affineOriginalPoolLength_pos fixed hN 1⟩⟩
    ‖localInnerMean fixed (localEpsilon fixed) N weights datum‖ ^ (2 ^ a) ≤
      (FiniteLaw.independent (fun i => (family i).prod (family i))).real (fun pairs =>
        (FiniteLaw.uniform (Fin (localOuterLength N))).real
          (fun x => affineOriginalPairTerminal fixed grid weights datum pairs (x.val : ℤ))) +
      affineOriginalUpperError fixed a / localRadix fixed (localEpsilon fixed) N := by
  filter_upwards [eventually_original_grid_sizes fixed, eventually_local_height_cap fixed,
    eventually_original_lower_lt_upper fixed,
    eventually_affine_original_cube_budget fixed hs (originalUpperDirections fixed 0)] with N hgrid hheight hstrict hbudget
  intro hN grid weights datum hroot hQ hfallback
  have hcount := originalUpperWindows_card_le grid (fun b => (hheight grid b).2)
  have htwist := originalUpperDirections_gt_twist fixed 0
  have hcap := originalAffineDirections_cover fixed
  exact affine_original_upper_family fixed hs hN grid weights datum hroot hQ
    (fun b => (hstrict grid b).le) (fun b => (hgrid b).2.2.2) (fun b => (hgrid b).1)
    (by omega) htwist (hcount.trans hcap) hcount
    (hbudget _ le_rfl).1 (hbudget _ le_rfl).2 (originalUpperFallback grid) hfallback

end GelfondSarnak.Local
