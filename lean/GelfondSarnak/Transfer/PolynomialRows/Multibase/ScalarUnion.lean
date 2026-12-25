module

public import GelfondSarnak.Transfer.PolynomialRows.Multibase.ScalarCounts
public import GelfondSarnak.Geometry.TestCounting

@[expose] public section

/-! Simultaneous multibase scalar exclusions on the original multiplier
pair law, uniform also in the scale-dependent finite test families. -/
set_option autoImplicit false
open scoped BigOperators
universe u v
namespace GelfondSarnak.Transfer.PolynomialRows
noncomputable section
open Classical Filter Parameters TestGeometry

/-- Paper: b:sp-scalar.
All scalar exclusions can be made in the original pair law simultaneously.
The first multiplier has an arbitrary finite probability law; validity may
depend on that multiplier, but no failed fiber is renormalized. -/
theorem eventually_multibase_scalar_union {degree : ℕ} (hdegree : 2 ≤ degree)
    (baseCount : ℕ) {lambda separation : ℝ}
    (hlambda : 0 < lambda) (hlambda1 : lambda ≤ 1) (hsep : 0 < separation) :
    ∀ᶠ N : ℝ in atTop, ∀ (ι : Type u) [Fintype ι] (κ : Type v) [Fintype κ], ∀ (L : ℕ) (hL : 0 < L) (A : ℤ),
      N ^ (5000 * modulusConstant baseCount degree) ≤ L →
      ∀ (outer : FiniteLaw ι) (order : κ → ℕ) (valid : κ → ι → Prop)
        (coefficient constant : κ → ι → ℝ) (countConstant : ℝ),
      (∀ j, 1 ≤ order j ∧ order j ≤ degree) →
      (∀ j i, valid j i → N ^ (-1 : ℝ) ≤ |coefficient j i| ∧
        |coefficient j i| ≤ N ^ (-(2 * testAlpha degree lambda))) →
      (Fintype.card κ : ℝ) ≤ countConstant * N ^ (20 * testOmega degree lambda separation) →
      letI : NeZero L := ⟨hL.ne'⟩
      (outer.prod (FiniteLaw.uniform (Fin L))).real
        (fun p => if ∃ j, valid j p.1 ∧
          circleNorm (coefficient j p.1 * (((A + p.2.val : ℤ) : ℝ)) ^ order j + constant j p.1) <
            N ^ (-2 : ℝ) then 1 else 0) ≤
          7 * countConstant * N ^ (-(30 * testOmega degree lambda separation)) := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_multibase_scalar_count hdegree baseCount hlambda hlambda1 hsep] with N hN hcounts
  intro ι _ κ _ L hL A hLheight outer order valid coefficient constant countConstant horder hcoeff hcard
  letI : NeZero L := ⟨hL.ne'⟩
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  let event : κ → ι → Fin L → Prop := fun j i p => valid j i ∧
    circleNorm (coefficient j i * (((A + p.val : ℤ) : ℝ)) ^ order j + constant j i) < N ^ (-2 : ℝ)
  have hper (i : ι) (j : κ) : ((Finset.univ.filter (event j i)).card : ℝ) / L ≤
      7 * N ^ (-5 * (10 * testOmega degree lambda separation)) := by
    by_cases hv : valid j i
    · have h := hcounts (order j) (horder j).1 (horder j).2 L A (coefficient j i) (constant j i)
        hLheight (hcoeff j i hv).1 (hcoeff j i hv).2
      simpa only [event, hv, true_and, show -(50 * testOmega degree lambda separation) = -5 * (10 * testOmega degree lambda separation) by ring] using h
    · simp only [event, hv, false_and, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  have h := paired_test_union_count (nu := 10 * testOmega degree lambda separation) (K := countConstant) outer hL hNpos event
    (by simpa only [show (2 : ℝ) * (10 * testOmega degree lambda separation) = 20 * testOmega degree lambda separation by ring] using hcard)
    (fun i j => by
      convert hper i j using 1
      congr 3
      ext p
      simp only [Finset.mem_filter])
  rw [show -3 * (10 * testOmega degree lambda separation) = -(30 * testOmega degree lambda separation) by ring] at h
  convert h using 1
  congr 1
  funext p
  by_cases hp : ∃ j, event j p.1 p.2
  · have hp' : ∃ j, valid j p.1 ∧
        circleNorm (coefficient j p.1 * (((A + p.2.val : ℤ) : ℝ)) ^ order j + constant j p.1) < N ^ (-2 : ℝ) := hp
    simp only [if_pos hp, if_pos hp']
  · have hp' : ¬ ∃ j, valid j p.1 ∧
        circleNorm (coefficient j p.1 * (((A + p.2.val : ℤ) : ℝ)) ^ order j + constant j p.1) < N ^ (-2 : ℝ) := hp
    simp only [if_neg hp, if_neg hp']

end
end GelfondSarnak.Transfer.PolynomialRows
