import GelfondSarnak.PisotNumeration.CUpRootStep

/-!
# The conditional return in the coordinate form of the paper

Paper: c:adaptive-return and c:inherited-leading, with the vector coordinates
`q_b z = z • w`, `w ∈ ℝ^d`. A list of `J` real coefficients `c_j` at the largest coordinate
`b(v)` of the child's band is returned through its `J d` scalar coordinates.

* `cup_nonroot_return`: nonroot node of order `k`, `2 ≤ k < s`, `γ_u = nodeGamma κ ν_u (J d) k`;
* `cup_root_return`: the root, coefficient `R₀^s C_i`, `γ_o = nodeGamma κ 1 d s`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters Filter
open scoped BigOperators

/-- Paper: c:adaptive-return and c:inherited-leading at a nonroot node, coordinate form. -/
theorem cup_nonroot_return {d dstar s k : ℕ} (hs : 2 ≤ s) (hk2 : 2 ≤ k) (hks : k < s)
    (hd : 1 ≤ d) (hdstar : dstar ≤ d) {lam ν τ : ℝ} (hlam : 0 < lam)
    (hlams : lam * s ≤ 1 / (1000 * d)) (hν : 0 < ν) (hτ : 0 < τ)
    (hτsmall : τ ≤ lam / 2 ^ s * ν / 1000000) (J : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (c : Fin J → ℝ) (w : Fin d → ℝ) (αC : Fin dstar → ℝ) (Du : ℤ),
      CUpInheritedLeading d s N ν αC Du →
        ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ N ^ ν ∧
          CUpAdaptiveReturn k w c N (nodeGamma (lam / 2 ^ s) ν (J * d) k) l ∧
          CUpInheritedLeading d s N τ αC (Du * l) := by
  filter_upwards [cup_nonroot_step hs hk2 hks hd hdstar hlam hlams hν hτ hτsmall (J * d)]
    with N hN
  intro c w αC Du hpar
  obtain ⟨l, hl1, hlN, hret, hinh⟩ :=
    hN (fun i => c (finProdFinEquiv.symm i).1 * w (finProdFinEquiv.symm i).2) αC Du hpar
  refine ⟨l, hl1, hlN, fun j m => ?_, hinh⟩
  have h := hret (finProdFinEquiv (j, m))
  simp only [Equiv.symm_apply_apply] at h
  calc circleNorm (c j * (l : ℝ) ^ k * w m) = circleNorm (c j * w m * (l : ℝ) ^ k) := by
        ring_nf
    _ ≤ _ := h

/-- Paper: c:adaptive-return and c:inherited-leading at the root, coordinate form: only
`R₀^s C_i` is listed, and the child step is `D_v = R₀ l_v`. -/
theorem cup_root_return {d dstar s : ℕ} (hs : 2 ≤ s) (hd : 1 ≤ d) (hdstar : dstar ≤ d)
    {lam υ τ : ℝ} (hlam : 0 < lam) (hυ : 0 < υ) (hlams : lam * s ≤ υ / 100)
    (hυ1 : υ ≤ 1 / 10) (hτ : 0 < τ) (hτsmall : τ ≤ lam / 2 ^ s / 1000000) :
    ∀ᶠ N : ℝ in atTop, ∀ (R₀ : ℕ) (Ci : ℝ) (w : Fin d → ℝ) (αC : Fin dstar → ℝ),
      CUpRootTest s R₀ N υ (fun m => Ci * w m) αC →
        ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ N ∧
          CUpAdaptiveReturn s w (fun _ : Fin 1 => (R₀ : ℝ) ^ s * Ci) N
            (nodeGamma (lam / 2 ^ s) 1 d s) l ∧
          CUpInheritedLeading d s N τ αC ((R₀ : ℤ) * l) := by
  filter_upwards [cup_root_step hs hd hdstar hlam hυ hlams hυ1 hτ hτsmall] with N hN
  intro R₀ Ci w αC hroot
  obtain ⟨l, hl1, hlN, hret, hinh⟩ := hN R₀ (fun m => Ci * w m) αC hroot
  refine ⟨l, hl1, hlN, fun _ m => ?_, hinh⟩
  calc circleNorm ((R₀ : ℝ) ^ s * Ci * (l : ℝ) ^ s * w m) =
      circleNorm ((R₀ : ℝ) ^ s * (Ci * w m) * (l : ℝ) ^ s) := by ring_nf
    _ ≤ _ := hret m

end GelfondSarnak.PisotNumeration
