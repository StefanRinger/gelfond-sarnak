import GelfondSarnak.PisotNumeration.CLowCentBad
import GelfondSarnak.PisotNumeration.CLowGrid

/-!
# Stability of the central readout along the central flow

Paper, c:pisot-lower-elimination (proof), central word: "A central grid of denominator
`⌈Q^{B_1}⌉` enlarges it by less than its width and costs `O(Q^{(d−1)B_1−F_1/2})` per strip."

`clow_cent_stable_count`: along the linear flow `n ↦ π(γ + nω)` of the central torus `𝕋^n`
(resonances through `K` at least `δ_r`), if two readouts agree at every time where all the
shifted points `Ψ_a(x) = π(P + s_a + G x̃)` have a good trial (box `3ε/4`, width `τ₁`), then
the proportion of disagreement is at most `∑_a` Haar measure of `{x : Ψ_a(x)` has no good trial
(box `ε/2`, width `τ₂`)`}` plus the grid cost, provided cell displacements `δ` (`< 1/N_g`) have
admissible images `Gδ`.

* `clowPsi_add_proj`: `Ψ(x + πδ) = Ψ(x) + π(Gδ)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem clowPsi_add_proj {n : ℕ} (P : Fin (dimP β) → ℝ) (G : Matrix (Fin (dimP β)) (Fin n) ℤ)
    (x : UnitAddTorus (Fin n)) (δ : Fin n → ℝ) :
    clowPsi P G (x + ctorProj δ) =
      clowPsi P G x + ctorProj ((G.map (fun z : ℤ => (z : ℝ))) *ᵥ δ) := by
  have hp : ctorProj (ctorLift 0 (x + ctorProj δ)) = ctorProj (ctorLift 0 x + δ) := by
    rw [ctorTor_proj_lift, ctorProj_add, ctorTor_proj_lift]
  obtain ⟨m, hm⟩ := ctorProj_eq_iff.1 hp
  unfold clowPsi
  rw [hm, ← ctorProj_add]
  have : P + (G.map (fun z : ℤ => (z : ℝ))) *ᵥ (ctorLift 0 x + δ + fun i => (m i : ℝ)) =
      (P + (G.map (fun z : ℤ => (z : ℝ))) *ᵥ ctorLift 0 x +
        (G.map (fun z : ℤ => (z : ℝ))) *ᵥ δ) + fun k => ((G *ᵥ m) k : ℝ) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add]
    funext k
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast
    ring
  rw [this, ctorProj_add_intVec]

theorem clowPsi_shift {n : ℕ} (P s : Fin (dimP β) → ℝ) (G : Matrix (Fin (dimP β)) (Fin n) ℤ)
    (x : UnitAddTorus (Fin n)) : clowPsi (P + s) G x = clowPsi P G x + ctorProj s := by
  unfold clowPsi
  rw [← ctorProj_add]
  congr 1
  abel

open Classical in
/-- Paper, c:pisot-lower-elimination (proof): stability of the central readout along the
central flow, by grid discrepancy on the central torus. -/
theorem clow_cent_stable_count (hP : IsPisot β) (mk : CLowMarker β) {D L : ℕ}
    {e : Fin L → ℕ} (he : ∀ j, e j + mk.J₀ ≤ D) {n : ℕ} (P : Fin (dimP β) → ℝ)
    (Gm : Matrix (Fin (dimP β)) (Fin n) ℤ) {A : Type} [Fintype A] (s : A → Fin (dimP β) → ℝ)
    {Ng T K : ℕ} (hNg : 0 < Ng) (hT : 0 < T) {δr : ℝ} (hδr : 0 < δr) (ω γ : Fin n → ℝ)
    (hres : ∀ k : Fin n → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) → δr ≤ dZ (dotR k ω))
    {τ₁ τ₂ : ℝ}
    (hgrid : ∀ δ : Fin n → ℝ, (∀ i, |δ i| < 1 / Ng) →
      (∀ j i, |(Amul^[e j] ((Gm.map (fun z : ℤ => (z : ℝ))) *ᵥ δ)) i| ≤ mk.ε / 4) ∧
        β ^ D * |phys β ((Gm.map (fun z : ℤ => (z : ℝ))) *ᵥ δ)| ≤ τ₂ - τ₁)
    {R : Type} (Rd₁ Rd₂ : ℕ → R)
    (hread : ∀ m < T, (∀ a, clowGood mk D e (3 * mk.ε / 4) τ₁
        (clowPsi (P + s a) Gm (ctorProj fun i => γ i + m * ω i))) → Rd₁ m = Rd₂ m) :
    (((range T).filter (fun m => Rd₁ m ≠ Rd₂ m)).card : ℝ) / T ≤
      ∑ a, (volume {x : UnitAddTorus (Fin n) |
          ¬ clowGood mk D e (mk.ε / 2) τ₂ (clowPsi (P + s a) Gm x)}).toReal +
        (Ng : ℝ) ^ n * (18 * n / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * n) / (δr * T)) := by
  have hε := mk.ε_pos
  set S : Set (UnitAddTorus (Fin n)) :=
    {x | ∃ a, ¬ clowGood mk D e (3 * mk.ε / 4) τ₁ (clowPsi (P + s a) Gm x)} with hS
  set S' : Set (UnitAddTorus (Fin n)) :=
    {x | ∃ a, ¬ clowGood mk D e (mk.ε / 2) τ₂ (clowPsi (P + s a) Gm x)} with hS'
  have hcells : ∀ g : Fin n → Fin Ng, (∃ x ∈ S, x ∈ clowCell Ng g) → clowCell Ng g ⊆ S' := by
    rintro g ⟨x, hxS, hxg⟩ x' hx'g
    by_contra hx'
    simp only [hS', Set.mem_setOf_eq, not_exists, not_not] at hx'
    obtain ⟨δ, hδx, hδ⟩ := clow_cell_disp hx'g hxg
    obtain ⟨h1, h2⟩ := hgrid δ hδ
    obtain ⟨a, ha⟩ := hxS
    apply ha
    rw [hδx, clowPsi_add_proj]
    exact clow_good_relax (ε₁' := 3 * mk.ε / 4) hP mk he (hx' a) (fun j i => by
      have := h1 j i; linarith) h2
  have hcount := clow_count_bad hNg hT hδr ω γ hres S S' hcells
  rw [Fintype.card_fin] at hcount
  have hsub : ((range T).filter (fun m => Rd₁ m ≠ Rd₂ m)) ⊆
      (range T).filter (fun m : ℕ => ctorProj (fun i => γ i + m * ω i) ∈ S) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    refine ⟨hm.1, ?_⟩
    by_contra hgood
    simp only [hS, Set.mem_setOf_eq, not_exists, not_not] at hgood
    exact hm.2 (hread m (Finset.mem_range.1 hm.1) hgood)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hvol : (volume S').toReal ≤ ∑ a, (volume {x : UnitAddTorus (Fin n) |
      ¬ clowGood mk D e (mk.ε / 2) τ₂ (clowPsi (P + s a) Gm x)}).toReal := by
    have hU : S' = ⋃ a, {x : UnitAddTorus (Fin n) |
        ¬ clowGood mk D e (mk.ε / 2) τ₂ (clowPsi (P + s a) Gm x)} := by
      ext x; simp [hS']
    rw [hU, ← ENNReal.toReal_sum (fun a _ => measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun a _ => measure_ne_top _ _)
      (measure_iUnion_fintype_le _ _)
  calc (((range T).filter (fun m => Rd₁ m ≠ Rd₂ m)).card : ℝ) / T
      ≤ (((range T).filter (fun m : ℕ => ctorProj (fun i => γ i + m * ω i) ∈ S)).card : ℝ) / T :=
        div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card hsub)) hT0.le
    _ ≤ (volume S').toReal + (Ng : ℝ) ^ n * (18 * n / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * n) / (δr * T)) := by
          convert hcount using 4
          ext m; simp only [Finset.mem_filter]
    _ ≤ _ := by gcongr

end GelfondSarnak.PisotNumeration
