module

public import GelfondSarnak.Local.OriginalUpperMargins
public import GelfondSarnak.Local.UpperStageProof

@[expose] public section

/-! # The literal original upper model satisfies every numerical stage condition -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators
namespace GelfondSarnak.Local
open Parameters Targets Filter Probability

/-- Paper: b:sp-iteration. The prescribed fixed original direction budget covers every actual copied
factor at each genuine original stage. -/
theorem originalUpperModel_assigned_card_le {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) {N : ℝ} (grid : LocalGrid fixed (localEpsilon fixed) N)
    (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
    (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N)
    (hheight : ∀ a, grid.lowerHeight a ≤ localUpperHeight fixed (localEpsilon fixed) N a)
    (hcap : ∀ a, localUpperHeight fixed (localEpsilon fixed) N a ≤ localHeightCap fixed)
    (n : ℕ) (hn : n < leafCount fixed) :
    ((originalUpperModel fixed hs grid weights datum x hQ).assigned n).card ≤ originalUpperDirections fixed n := by
  have hcount : originalUpperStageCount fixed = leafCount fixed := by
    rw [originalUpperStageCount, if_neg (by omega : shape.degree ≠ 1)]
  change ((Finset.univ : Finset (UpperCopyIndex (originalUpperDirections fixed) n)).product
    (assignedUpperWindows (originalFullWindows fixed (localEpsilon fixed) N) (originalScheduledOwner grid) n)).card ≤ _
  rw [originalScheduledOwner_assigned grid hheight n (by simpa only [hcount] using hn), Finset.product_eq_sprod, Finset.card_product, Finset.card_univ]
  have hc : Fintype.card (UpperCopyIndex (originalUpperDirections fixed) n) =
      upperStageCopyCap (localWindowCap fixed) shape.twistDegree n := by
    rw [upperCopyIndex_card, upperStageCopyCap_eq_twoPow]
    rfl
  rw [hc]
  have hw := assigned_original_window_count_le grid n hcap
  have hh := Nat.mul_le_mul_left (upperStageCopyCap (localWindowCap fixed) shape.twistDegree n) hw
  unfold originalUpperDirections upperStageDirectionCap
  nlinarith

/-- Paper: b:sp-iteration. A single uniform scale threshold discharges all original stage
margins, counts, future interval bounds and grid comparisons. The affine forms are supplied
by the copied inputs. -/
theorem eventually_originalUpperModel_regular_of_affine {shape : LocalShape} (fixed : LocalFixed shape)
    (hs : 2 ≤ shape.degree) :
    ∀ᶠ N : ℝ in atTop, ∀ (grid : LocalGrid fixed (localEpsilon fixed) N)
      (weights : LocalWeights shape) (datum : LocalDatum shape) (x : ℕ → ℤ)
      (hQ : 4 ≤ localRadix fixed (localEpsilon fixed) N) (n : ℕ), n < leafCount fixed →
      ∀ (d : History (originalUpperModel fixed hs grid weights datum x hQ).DrawPool n)
        (u : History (originalUpperModel fixed hs grid weights datum x hQ).UniformPool n),
      (∀ pair ∈ (originalUpperModel fixed hs grid weights datum x hQ).assigned n,
        ∀ z : (originalUpperModel fixed hs grid weights datum x hQ).UniformPool,
        UpperPolynomialAffineAt (datum.polynomial pair.2.1)
          ((localBaseRadix fixed (localEpsilon fixed) N pair.2.1.2.1 : ℝ) ^ pair.2.2)
          ((((originalUpperModel fixed hs grid weights datum x hQ).state n u).fix
            (originalUpperCurrent fixed n) 0).eval (upperPoolInput (originalUpperPoolLength fixed N) z) +
              ((originalUpperModel fixed hs grid weights datum x hQ).copies n d pair.1).offset)
          (((originalUpperModel fixed hs grid weights datum x hQ).state n u).coefficient (originalUpperCurrent fixed n))
          shape.degree (actualUpperLeafLength fixed N n) (localRadix fixed (localEpsilon fixed) N)) →
      (originalUpperModel fixed hs grid weights datum x hQ).StageRegular n d u := by
  filter_upwards [eventually_original_upper_intervals fixed, eventually_original_upper_size fixed,
    eventual_local_radix_bounds fixed, eventually_local_height_cap fixed, eventually_original_lower_le_upper fixed]
    with N hint hsize hrad hcap hlower
  intro grid weights datum x hQ n hn d u haff
  let model := originalUpperModel fixed hs grid weights datum x hQ
  have hlength : model.length (model.current n) = actualUpperLeafLength fixed N n := by
    change originalUpperPoolLength fixed N (originalUpperCurrent fixed n) = _
    rw [originalUpperCurrent_eq fixed n hn]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact originalUpperCurrent_fresh fixed hn
  · exact originalUpperModel_assigned_card_le fixed hs grid weights datum x hQ (hlower grid)
      (fun a => (hcap grid a).2) n hn
  · rw [hlength]
    exact (hint n hn).2
  · rw [hlength]
    exact (hint n hn).1
  · exact originalUpperModel_future fixed hs grid weights datum x hQ n hn u
  · intro j _
    exact (hrad.2 j.1.2.1).2.2
  · intro j _
    exact localBaseRadix_le_selected fixed _ _ j.1.2.1
  · intro j _
    exact original_radix_comparison fixed _ _ j.1.2.1
  · intro pair _
    have hm := support_card_le_degree_power shape.degree_pos
      (upperPrefixSlope (model.state n u) (model.current n) (model.copies n d pair.1)
        (datum.polynomial pair.2.1) (model.modulus pair.2))
      (upperPrefixSlope_degree (model.state n u) (model.current n) (model.copies n d pair.1)
        (datum.polynomial pair.2.1) (datum.exactDegree pair.2.1).le (model.modulus pair.2))
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) _).trans (hsize pair.2.1.2.1)
  · intro pair hp z
    have hh := haff pair hp z
    rw [← hlength] at hh
    exact hh

end GelfondSarnak.Local
