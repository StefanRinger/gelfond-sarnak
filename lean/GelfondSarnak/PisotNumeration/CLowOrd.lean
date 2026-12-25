import GelfondSarnak.PisotNumeration.CLowStable
import GelfondSarnak.PisotNumeration.CLocStatement

/-!
# Stability of a discarded ordinary window

Paper, c:pisot-lower-elimination (proof), ordinary windows: the word on `[h − W, h)`,
`h = rW`, is read at the height `h + u_0` from codings of depth `u_0 + W`; along the affine
arguments of `c:pisot-affine` the point at height `h + u_0` moves on the linear flow
`t ↦ p_{h+u_0}(v(0)/c) + t w_{h+u_0} v_i` up to `N^{-5}`.

* `clow_drop_map_range`: dropping from a mapped range;
* `clow_ord_word`: the window is the word after `u_0` places of a coding of depth `u_0 + W`;
* `clow_affine_rep`: the affine condition as a torus identity;
* `clow_ord_stable`: Paper, c:pisot-lower-elimination (proof): the proportion of times where
  the window of the shifted argument differs is bounded by the measure of the points without a
  good trial plus the grid cost.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem clow_drop_map_range {α : Type} (f : ℕ → α) (D n₁ : ℕ) :
    ((List.range D).map f).drop n₁ = (List.range (D - n₁)).map (fun j => f (n₁ + j)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range]

/-- The window `[rW − W, rW)` of `v/c` is the word after `u_0` places of a coding of depth
`u_0 + W` of the point at height `rW + u_0`. -/
theorem clow_ord_word (hP : IsPisot β) {c : ℝ} (hc : 0 < c) (v : ℕ) {r W u₀ : ℕ} (hr : 1 ≤ r) :
    ∃ κ : CTorCoding β (ctorProj (csampPt β c (r * W + u₀) v)) (u₀ + W),
      κ.word.drop u₀ = clocWord β (v / c) (r * W) W := by
  have hx : 0 ≤ (v : ℝ) / c := div_nonneg (Nat.cast_nonneg _) hc.le
  have hle : u₀ + W ≤ r * W + u₀ := by nlinarith
  obtain ⟨κ, hκ, -⟩ := (ctor_code_statement hP).1 ((v : ℝ) / c) hx (r * W + u₀) (u₀ + W) hle
  have hpt : csampPt β c (r * W + u₀) v = physPoint β (-((v : ℝ) / c / β ^ (r * W + u₀))) := by
    unfold csampPt; rw [neg_div]
  rw [hpt]
  refine ⟨κ, ?_⟩
  rw [hκ, clow_drop_map_range, show u₀ + W - u₀ = W by omega]
  unfold clocWord
  refine List.map_congr_left fun j hj => ?_
  congr 1
  have := List.mem_range.1 hj
  have : 1 ≤ r * W := by nlinarith
  omega

/-- The affine condition as a torus identity: the point at height `b` of `v(t)` is the flow point
plus a displacement of size `N^{-5}`. -/
theorem clow_affine_rep (c : Fld β) {ε N : ℝ} {vel : Fin (dimP β - 1) → ℝ} {arg : ℤ → ℝ}
    (haff : CLocAffine c ε N vel arg) {t : ℤ} (ht : |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ))
    {b : ℕ} (hb : b ≤ csampM0 β ε N) :
    ∃ ν : Fin (dimP β) → ℝ, (∀ m, |ν m| ≤ N ^ (-5 : ℝ)) ∧
      ctorProj (csampPt β (c : ℝ) b (arg t)) =
        ctorProj (fun m => csampPt β (c : ℝ) b (arg 0) m +
          t * csampWv β c (csampM0 β ε N) b vel m) + ctorProj ν := by
  set x : Fin (dimP β) → ℝ := fun m => csampPt β (c : ℝ) b (arg t) m -
    csampPt β (c : ℝ) b (arg 0) m - csampWv β c (csampM0 β ε N) b vel m * t with hx
  refine ⟨fun m => x m - round (x m), fun m => (haff t ht).2 b hb m, ?_⟩
  rw [← ctorProj_add]
  have : csampPt β (c : ℝ) b (arg t) = ((fun m => csampPt β (c : ℝ) b (arg 0) m +
      t * csampWv β c (csampM0 β ε N) b vel m) + fun m => x m - round (x m)) +
        fun m => ((round (x m) : ℤ) : ℝ) := by
    funext m; simp only [hx, Pi.add_apply]; ring
  rw [this, ctorProj_add_intVec]

/-- Paper, c:pisot-lower-elimination (proof): stability of the discarded window `r` along the
affine arguments, for a shift `δ` whose displacement `δ w_{rW+u_0} v ≡ z (mod ℤ^d)` and all
`N^{-5}`-perturbations are admissible. -/
theorem clow_ord_stable (hP : IsPisot β) (mk : CLowMarker β) (c : Fld β) (hc : 0 < (c : ℝ))
    {ε N : ℝ} {vel : Fin (dimP β - 1) → ℝ} {arg : ℤ → ℝ} (haff : CLocAffine c ε N vel arg)
    {r u₀ L : ℕ} (hr : 1 ≤ r) (hlev : r * csampW β ε N + u₀ ≤ csampM0 β ε N)
    {e : Fin L → ℕ} (he : ∀ j, e j + mk.J₀ ≤ u₀)
    {Ng K : ℕ} (hNg : 0 < Ng) {δr : ℝ} (hδr : 0 < δr)
    (hres : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      δr ≤ dZ (dotR k (csampWv β c (csampM0 β ε N) (r * csampW β ε N + u₀) vel)))
    {τ₁ τ₂ : ℝ}
    (hgrid : ∀ δ : Fin (dimP β) → ℝ, (∀ i, |δ i| < 1 / Ng) →
      (∀ j i, |(Amul^[e j] δ) i| ≤ mk.ε / 4) ∧
        β ^ (u₀ + csampW β ε N) * |phys β δ| ≤ τ₂ - τ₁)
    (σ δ : ℤ) (hσδ : |(σ : ℝ)| + |(δ : ℝ)| + 1 ≤ 2 * (csampT β ε N : ℝ))
    (z : Fin (dimP β) → ℝ) (kz : Fin (dimP β) → ℤ)
    (hz : ∀ m, (δ : ℝ) * csampWv β c (csampM0 β ε N) (r * csampW β ε N + u₀) vel m =
      z m + kz m)
    (hsmall : ∀ w : Fin (dimP β) → ℝ, w = 0 ∨ w = z → ∀ ν : Fin (dimP β) → ℝ,
      (∀ m, |ν m| ≤ N ^ (-5 : ℝ)) →
      (∀ j i, |(Amul^[e j] (w + ν)) i| < mk.ε / 4) ∧
        β ^ (u₀ + csampW β ε N) * |phys β (w + ν)| ≤ τ₁) :
    (((range (csampT β ε N)).filter (fun n : ℕ =>
        clocWord β (arg (1 + n + σ) / (c : ℝ)) (r * csampW β ε N) (csampW β ε N) ≠
        clocWord β (arg (1 + n + σ + δ) / (c : ℝ)) (r * csampW β ε N) (csampW β ε N))).card :
          ℝ) / csampT β ε N ≤
      (volume {q : CTorV β | ¬ clowGood mk (u₀ + csampW β ε N) e (mk.ε / 2) τ₂ q}).toReal +
        (Ng : ℝ) ^ dimP β * (18 * dimP β / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * dimP β) / (δr * csampT β ε N)) := by
  set W := csampW β ε N
  set T := csampT β ε N
  set M₀ := csampM0 β ε N
  set h' := r * W + u₀
  set θ := csampWv β c M₀ h' vel with hθ
  set γ : Fin (dimP β) → ℝ := fun m => csampPt β (c : ℝ) h' (arg 0) m + (1 + σ) * θ m with hγ
  have hT : 0 < T := by
    by_contra h0
    have : T = 0 := by omega
    have h1 : (T : ℝ) = 0 := by exact_mod_cast this
    rw [h1] at hσδ
    linarith [abs_nonneg (σ : ℝ), abs_nonneg (δ : ℝ)]
  refine clow_stable_count hP mk he (by omega) hNg hT hδr θ γ hres hgrid
    (fun n => clocWord β (arg (1 + n + σ) / (c : ℝ)) (r * W) W)
    (fun n => clocWord β (arg (1 + n + σ + δ) / (c : ℝ)) (r * W) W) ?_
  intro n hn b
  have hnT : (n : ℝ) < T := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- the time and its range
  set t : ℤ := if b then 1 + n + σ else 1 + n + σ + δ with ht
  have htT : |(t : ℝ)| ≤ 3 * (T : ℝ) := by
    have hσ := abs_le.1 (le_refl |(σ : ℝ)|)
    have hδ := abs_le.1 (le_refl |(δ : ℝ)|)
    rw [abs_le]
    cases b <;> simp only [ht, if_true, Bool.false_eq_true, if_false] <;> push_cast <;>
      constructor <;> linarith [abs_nonneg (σ : ℝ), abs_nonneg (δ : ℝ), le_abs_self (σ : ℝ),
        neg_abs_le (σ : ℝ), le_abs_self (δ : ℝ), neg_abs_le (δ : ℝ)]
  obtain ⟨ν, hν, hrep⟩ := clow_affine_rep c haff htT (b := h') hlev
  obtain ⟨v, hv⟩ := (haff t htT).1
  set w : Fin (dimP β) → ℝ := if b then 0 else z with hw
  have hflow : ctorProj (fun m => csampPt β (c : ℝ) h' (arg 0) m + t * θ m) =
      ctorProj (fun i => γ i + n * θ i) + ctorProj w := by
    rw [← ctorProj_add]
    cases b
    · have : (fun m => csampPt β (c : ℝ) h' (arg 0) m + t * θ m) =
          ((fun i => γ i + n * θ i) + w) + fun m => (kz m : ℝ) := by
        funext m
        simp only [ht, hw, hγ, Pi.add_apply, Bool.false_eq_true, if_false]
        have := hz m
        push_cast
        linarith
      rw [this, ctorProj_add_intVec]
    · congr 1
      funext m
      simp only [ht, hw, hγ, Pi.add_apply, if_true, Pi.zero_apply]
      push_cast; ring
  obtain ⟨hA, hph⟩ := hsmall w (by cases b <;> simp [hw]) ν hν
  refine ⟨w + ν, ctorProj (csampPt β (c : ℝ) h' (arg t)), ?_, hA, hph, ?_⟩
  · rw [hrep, hflow, ctorProj_add, add_assoc]
  · obtain ⟨κ, hκ⟩ := clow_ord_word hP hc v (u₀ := u₀) (W := W) hr
    obtain ⟨κ', -, hκ'⟩ := CTorCoding.castPt (q₂ := ctorProj (csampPt β (c : ℝ) h' (arg t)))
      (by rw [hv]) κ
    refine ⟨κ', ?_⟩
    rw [hκ', hκ, ← hv]
    cases b <;> simp [ht]

end GelfondSarnak.PisotNumeration
