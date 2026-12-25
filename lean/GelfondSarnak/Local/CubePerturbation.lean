module

public import GelfondSarnak.Local.CubeAverages
public import GelfondSarnak.Local.Residuals

@[expose] public section

/-! # Removing the actual small residuals at every retained cube vertex -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Translation preserves the original all-arc discrepancy, including endpoints. -/
theorem finite_discrepancy_translate {ι : Type*} [Fintype ι] (p : FiniteLaw ι)
    (u : ι → UnitAddCircle) (c : ℝ) {ε : ℝ}
    (hdisc : ∀ A : ArcSet,
      |p.real (fun i => if u i ∈ A.carrier then 1 else 0) - A.length| ≤ ε) :
    ∀ A : ArcSet,
      |p.real (fun i => if u i + (c : UnitAddCircle) ∈ A.carrier then 1 else 0) - A.length| ≤ ε := by
  intro A
  have h := hdisc (A.translate (-c))
  simpa only [ArcSet.translate_length, ArcSet.translate,
    Set.mem_setOf_eq, AddCircle.coe_neg, sub_neg_eq_add] using h

/-- Paper: lower elimination in b:local-window.
All signed cube factors retain the original L1 perturbation bound. -/
theorem norm_cube_sub_cube_le {a : ℕ} (V W : ℤ → ℂ)
    (hV : ∀ y, ‖V y‖ ≤ 1) (hW : ∀ y, ‖W y‖ ≤ 1) (b : Fin a → ℤ) (y : ℤ) :
    ‖complexCube V b y - complexCube W b y‖ ≤
      ∑ ω : Finset (Fin a), ‖V (y + ∑ j ∈ ω, b j) - W (y + ∑ j ∈ ω, b j)‖ := by
  have h := norm_prod_sub_prod_le_sum Finset.univ
    (fun ω : Finset (Fin a) => conjugatePow ω.card (V (y + ∑ j ∈ ω, b j)))
    (fun ω : Finset (Fin a) => conjugatePow ω.card (W (y + ∑ j ∈ ω, b j)))
    (fun ω _ => by simpa only [norm_conjugatePow] using hV (y + ∑ j ∈ ω, b j))
    (fun ω _ => by simpa only [norm_conjugatePow] using hW (y + ∑ j ∈ ω, b j))
  simpa only [complexCube, norm_conjugatePow_sub] using h

/-- Paper: lower elimination in b:local-window.
The perturbation of a product cube costs the sum over its actual vertices
and its actual factors, with no nonlinear jump-count estimate. -/
theorem norm_product_cube_sub_le {a : ℕ} {ι : Type*} (s : Finset ι)
    (V W : ι → ℤ → ℂ) (hV : ∀ i ∈ s, ∀ y, ‖V i y‖ ≤ 1)
    (hW : ∀ i ∈ s, ∀ y, ‖W i y‖ ≤ 1) (b : Fin a → ℤ) (y : ℤ) :
    ‖complexCube (fun z => ∏ i ∈ s, V i z) b y -
      complexCube (fun z => ∏ i ∈ s, W i z) b y‖ ≤
        ∑ ω : Finset (Fin a), ∑ i ∈ s,
          ‖V i (y + ∑ j ∈ ω, b j) - W i (y + ∑ j ∈ ω, b j)‖ := by
  apply (norm_cube_sub_cube_le _ _ (fun z => ?_) (fun z => ?_) b y).trans
  · exact Finset.sum_le_sum (fun ω _ => norm_prod_sub_prod_le_sum s _ _
      (fun i hi => hV i hi _) (fun i hi => hW i hi _))
  · rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i hi => hV i hi z)
  · rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i hi => hW i hi z)

/-- Paper: lower elimination in b:local-window.
An arbitrary original law may be averaged after retaining each concrete
vertexwise residual bound. -/
theorem expected_product_cube_sub_le {Ω ι : Type*} [Fintype Ω] {a : ℕ}
    (p : FiniteLaw Ω) (s : Finset ι) (V W : ι → Ω → ℤ → ℂ)
    (hV : ∀ i ∈ s, ∀ x y, ‖V i x y‖ ≤ 1)
    (hW : ∀ i ∈ s, ∀ x y, ‖W i x y‖ ≤ 1)
    (b : Ω → Fin a → ℤ) (y : Ω → ℤ) (ε : ι → ℝ)
    (herror : ∀ ω : Finset (Fin a), ∀ i ∈ s,
      p.real (fun x => ‖V i x (y x + ∑ j ∈ ω, b x j) -
        W i x (y x + ∑ j ∈ ω, b x j)‖) ≤ ε i) :
    p.real (fun x => ‖complexCube (fun z => ∏ i ∈ s, V i x z) (b x) (y x) -
      complexCube (fun z => ∏ i ∈ s, W i x z) (b x) (y x)‖) ≤
        (2 : ℝ) ^ a * ∑ i ∈ s, ε i := by
  apply (p.real_mono (fun x => norm_product_cube_sub_le s _ _
    (fun i hi => hV i hi x) (fun i hi => hW i hi x) (b x) (y x))).trans
  rw [p.real_sum]
  have hsum (ω : Finset (Fin a)) : p.real (fun x => ∑ i ∈ s,
      ‖V i x (y x + ∑ j ∈ ω, b x j) - W i x (y x + ∑ j ∈ ω, b x j)‖) ≤
        ∑ i ∈ s, ε i := by
    rw [finiteLaw_real_finset_sum]
    exact Finset.sum_le_sum (fun i hi => herror ω i hi)
  apply (Finset.sum_le_sum (fun ω _ => hsum ω)).trans_eq
  simp [Fintype.card_finset]

end GelfondSarnak.Local
