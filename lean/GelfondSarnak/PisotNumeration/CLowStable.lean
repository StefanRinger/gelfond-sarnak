import GelfondSarnak.PisotNumeration.CLowBad
import GelfondSarnak.PisotNumeration.CLowGrid

/-!
# Stability of an ordinary window along a linear flow

Paper, c:pisot-lower-elimination (proof): "Pull them back to height `h + u_0` and cover them
by boxes of denominator `⌈Q^5⌉`. … the grid error is `O(Q^{-4.9})`, and the discrepancy cost is
`O(Q^{5d-100d})`. Summing over `O(W)` candidate markers still gives `O(Q^{-c_3})`, uniformly in
the chosen draws and in every other fixed shift of `t`."

`clow_stable_count`: let `n ↦ π(γ + nθ)` be a linear flow whose resonances through `K` are at
least `δ_r`, and let the two compared points at every time `n` be admissible perturbations
(margin `ε/4`, strip width `τ₁`) of the flow point, each with a coding whose window is the
compared word. Then the proportion of `n < T` where the two words differ is at most the Haar
measure of the points without a good trial (box `ε/2`, width `τ₂`) plus the grid cost
`N_g^d (18d/√(K+1) + (K+1)^{2d}/(δ_r T))`, provided cell displacements (`< 1/N_g`) are
admissible for the relaxation `τ₁ → τ₂`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper, c:pisot-lower-elimination (proof): stability of the compared words along a linear
flow, by grid discrepancy against the good-trial set. -/
theorem clow_stable_count (hP : IsPisot β) (mk : CLowMarker β) {D n₁ L : ℕ}
    {e : Fin L → ℕ} (he : ∀ j, e j + mk.J₀ ≤ n₁) (hn₁ : n₁ ≤ D)
    {Ng T K : ℕ} (hNg : 0 < Ng) (hT : 0 < T) {δr : ℝ} (hδr : 0 < δr)
    (θ γ : Fin (dimP β) → ℝ)
    (hres : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) → δr ≤ dZ (dotR k θ))
    {τ₁ τ₂ : ℝ}
    (hgrid : ∀ δ : Fin (dimP β) → ℝ, (∀ i, |δ i| < 1 / Ng) →
      (∀ j i, |(Amul^[e j] δ) i| ≤ mk.ε / 4) ∧ β ^ D * |phys β δ| ≤ τ₂ - τ₁)
    (wd₁ wd₂ : ℕ → List ℕ)
    (hcode : ∀ n < T, ∀ b : Bool, ∃ (Δ : Fin (dimP β) → ℝ) (q : CTorV β),
      q = ctorProj (fun i => γ i + n * θ i) + ctorProj Δ ∧
      (∀ j i, |(Amul^[e j] Δ) i| < mk.ε / 4) ∧ β ^ D * |phys β Δ| ≤ τ₁ ∧
      ∃ κ : CTorCoding β q D, κ.word.drop n₁ = if b then wd₁ n else wd₂ n) :
    (((range T).filter (fun n => wd₁ n ≠ wd₂ n)).card : ℝ) / T ≤
      (volume {q : CTorV β | ¬ clowGood mk D e (mk.ε / 2) τ₂ q}).toReal +
        (Ng : ℝ) ^ dimP β * (18 * dimP β / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * dimP β) / (δr * T)) := by
  have hε := mk.ε_pos
  have hD : ∀ j, e j + mk.J₀ ≤ D := fun j => (he j).trans hn₁
  set S : Set (CTorV β) := {q | ¬ clowGood mk D e (3 * mk.ε / 4) τ₁ q} with hS
  set S' : Set (CTorV β) := {q | ¬ clowGood mk D e (mk.ε / 2) τ₂ q} with hS'
  have hcells : ∀ g : Fin (dimP β) → Fin Ng, (∃ x ∈ S, x ∈ clowCell Ng g) →
      clowCell Ng g ⊆ S' := by
    rintro g ⟨x, hxS, hxg⟩ x' hx'g hgood
    obtain ⟨δ, hδx, hδ⟩ := clow_cell_disp hx'g hxg
    obtain ⟨h1, h2⟩ := hgrid δ hδ
    apply hxS
    rw [hδx]
    exact clow_good_relax (ε₁' := 3 * mk.ε / 4) hP mk hD hgood (fun j i => by
      have := h1 j i; linarith) h2
  have hcount := clow_count_bad hNg hT hδr θ γ hres S S' hcells
  rw [Fintype.card_fin] at hcount
  refine le_trans ?_ hcount
  have hsub : ((range T).filter (fun n => wd₁ n ≠ wd₂ n)) ⊆
      (range T).filter (fun n : ℕ => ctorProj (fun i => γ i + n * θ i) ∈ S) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    show ¬ clowGood mk D e (3 * mk.ε / 4) τ₁ (ctorProj fun i => γ i + n * θ i)
    intro hgood'
    apply hn.2
    obtain ⟨w, hw⟩ := clow_good_reads hP mk he hn₁ (by linarith) hgood'
    have hT' := Finset.mem_range.1 hn.1
    obtain ⟨Δ₁, q₁, hq₁, hΔ₁, hτ₁', κ₁, hκ₁⟩ := hcode n hT' true
    obtain ⟨Δ₂, q₂, hq₂, hΔ₂, hτ₂', κ₂, hκ₂⟩ := hcode n hT' false
    subst hq₁ hq₂
    have e1 := hw Δ₁ (fun j i => by have := hΔ₁ j i; linarith) hτ₁' κ₁
    have e2 := hw Δ₂ (fun j i => by have := hΔ₂ j i; linarith) hτ₂' κ₂
    simp only [if_true, Bool.false_eq_true, if_false] at hκ₁ hκ₂
    rw [← hκ₁, ← hκ₂, e1, e2]
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  convert div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card hsub)) hT0.le

end GelfondSarnak.PisotNumeration
