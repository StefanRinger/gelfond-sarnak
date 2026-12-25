import GelfondSarnak.PisotNumeration.CNegCancel
import GelfondSarnak.PisotNumeration.CLowOrd
import GelfondSarnak.PisotNumeration.CLowLad

/-!
# Case (B): stability of a negative discarded window

Paper, c:pisot-lower-elimination (proof), case (B): the negative windows
`h = −rW`, `A_1 ≤ r < H_-`, are discarded like ordinary windows: "its word is read at
height `h + u_0`". The word of `v` on `[−(r+1)W, −rW)` is the word of `x = v β^{(r+1)W}` on
`[0, W)`, read from a coding of depth `u_0 + W` of `x` at height `W + u_0`, whose torus point is
`p_{−(rW − u_0)}(v) = π(−v β^{rW − u_0}, 0)`; along the affine arguments of `c:pisot-affine` (at the
negative height `−(rW − u_0)`) this point moves on the linear flow
`t ↦ p_{−(rW−u_0)}(v(0)) + t w_{−(rW−u_0)} v_i` up to `N^{-5}`.

* `cneg_dotR_cnegWv`: `k · (w_{-j} v) = (k w_{-j}) · v`;
* `cneg_ord_word`: the negative window is the word after `u_0` places of a coding of depth
  `u_0 + W` of the point at the negative height `−(rW − u_0)`;
* `cneg_affine_rep`: the negative affine condition as a torus identity;
* `cneg_ord_stable`: the proportion of times where the negative window of the shifted argument
  differs is bounded by the measure of the points without a good trial plus the grid cost.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cneg_dotR_cnegWv (M₀ j : ℕ) (k : Fin (dimP β) → ℤ) (v : Fin (dimP β - 1) → ℝ) :
    dotR k (cnegWv β M₀ j v) = cnegRowW β M₀ j k v := by
  unfold dotR cnegWv cnegRowW cupRow
  simp only [mulVec, dotProduct, vecMul, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The negative window `[−(r+1)W, −rW)` of `v ≥ 0` is the word after `u_0` places of a coding
of depth `u_0 + W` of the point at the negative height `−(rW − u_0)`. -/
theorem cneg_ord_word (hP : IsPisot β) {v : ℝ} (hv : 0 ≤ v) {r W u₀ : ℕ} (hu : u₀ ≤ r * W) :
    ∃ κ : CTorCoding β (ctorProj (cnegPt β (r * W - u₀) v)) (u₀ + W),
      κ.word.drop u₀ = cnegNegWord β v r W := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  have hx : 0 ≤ v * β ^ ((r + 1) * W) := mul_nonneg hv (pow_nonneg hβ0.le _)
  obtain ⟨κ, hκ, -⟩ := (ctor_code_statement hP).1 (v * β ^ ((r + 1) * W)) hx (W + u₀) (u₀ + W)
    (by omega)
  have hpt : cnegPt β (r * W - u₀) v =
      physPoint β (-(v * β ^ ((r + 1) * W) / β ^ (W + u₀))) := by
    unfold cnegPt
    congr 2
    have e : (r + 1) * W = (r * W - u₀) + (W + u₀) := by
      rw [add_mul, one_mul]; omega
    rw [e, pow_add]
    have : (β : ℝ) ^ (W + u₀) ≠ 0 := pow_ne_zero _ hβ0.ne'
    field_simp
  rw [hpt]
  refine ⟨κ, ?_⟩
  rw [hκ, clow_drop_map_range, show u₀ + W - u₀ = W by omega]
  unfold cnegNegWord clocWord
  refine List.map_congr_left fun j hj => ?_
  congr 1
  have := List.mem_range.1 hj
  omega

/-- The negative affine condition as a torus identity: the point at the negative height `−j` of
`v(t)` is the flow point plus a displacement of size `N^{-5}`. -/
theorem cneg_affine_rep {ε N : ℝ} {vel : Fin (dimP β - 1) → ℝ} {arg : ℤ → ℝ}
    (haff : CNegAffineV β ε N vel arg) {t : ℤ} (ht : |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ))
    {jj : ℕ} (hj : jj ≤ cnegHm β ε N * csampW β ε N) :
    ∃ ν : Fin (dimP β) → ℝ, (∀ m, |ν m| ≤ N ^ (-5 : ℝ)) ∧
      ctorProj (cnegPt β jj (arg t)) =
        ctorProj (fun m => cnegPt β jj (arg 0) m +
          t * cnegWv β (csampM0 β ε N) jj vel m) + ctorProj ν := by
  set x : Fin (dimP β) → ℝ := fun m => cnegPt β jj (arg t) m -
    cnegPt β jj (arg 0) m - cnegWv β (csampM0 β ε N) jj vel m * t with hx
  refine ⟨fun m => x m - round (x m), fun m => haff t ht jj hj m, ?_⟩
  rw [← ctorProj_add]
  have : cnegPt β jj (arg t) = ((fun m => cnegPt β jj (arg 0) m +
      t * cnegWv β (csampM0 β ε N) jj vel m) + fun m => x m - round (x m)) +
        fun m => ((round (x m) : ℤ) : ℝ) := by
    funext m; simp only [hx, Pi.add_apply]; ring
  rw [this, ctorProj_add_intVec]

/-- Paper, c:pisot-lower-elimination (proof), case (B): stability of the negative discarded
window `r` along the affine arguments, for a shift `δ` whose displacement
`δ w_{−(rW−u_0)} v ≡ z (mod ℤ^d)` and all `N^{-5}`-perturbations are admissible. -/
theorem cneg_ord_stable (hP : IsPisot β) (mk : CLowMarker β)
    {ε N : ℝ} {vel : Fin (dimP β - 1) → ℝ} {arg : ℤ → ℝ} (haff : CNegAffineV β ε N vel arg)
    (hnn : ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ) → 0 ≤ arg t)
    {r u₀ L : ℕ} (hu : u₀ ≤ r * csampW β ε N)
    (hlev : r * csampW β ε N - u₀ ≤ cnegHm β ε N * csampW β ε N)
    {e : Fin L → ℕ} (he : ∀ j, e j + mk.J₀ ≤ u₀)
    {Ng K : ℕ} (hNg : 0 < Ng) {δr : ℝ} (hδr : 0 < δr)
    (hres : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      δr ≤ dZ (dotR k (cnegWv β (csampM0 β ε N) (r * csampW β ε N - u₀) vel)))
    {τ₁ τ₂ : ℝ}
    (hgrid : ∀ δ : Fin (dimP β) → ℝ, (∀ i, |δ i| < 1 / Ng) →
      (∀ j i, |(Amul^[e j] δ) i| ≤ mk.ε / 4) ∧
        β ^ (u₀ + csampW β ε N) * |phys β δ| ≤ τ₂ - τ₁)
    (σ δ : ℤ) (hσδ : |(σ : ℝ)| + |(δ : ℝ)| + 1 ≤ 2 * (csampT β ε N : ℝ))
    (z : Fin (dimP β) → ℝ) (kz : Fin (dimP β) → ℤ)
    (hz : ∀ m, (δ : ℝ) * cnegWv β (csampM0 β ε N) (r * csampW β ε N - u₀) vel m =
      z m + kz m)
    (hsmall : ∀ w : Fin (dimP β) → ℝ, w = 0 ∨ w = z → ∀ ν : Fin (dimP β) → ℝ,
      (∀ m, |ν m| ≤ N ^ (-5 : ℝ)) →
      (∀ j i, |(Amul^[e j] (w + ν)) i| < mk.ε / 4) ∧
        β ^ (u₀ + csampW β ε N) * |phys β (w + ν)| ≤ τ₁) :
    (((range (csampT β ε N)).filter (fun n : ℕ =>
        cnegNegWord β (arg (1 + n + σ)) r (csampW β ε N) ≠
        cnegNegWord β (arg (1 + n + σ + δ)) r (csampW β ε N))).card : ℝ) / csampT β ε N ≤
      (volume {q : CTorV β | ¬ clowGood mk (u₀ + csampW β ε N) e (mk.ε / 2) τ₂ q}).toReal +
        (Ng : ℝ) ^ dimP β * (18 * dimP β / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * dimP β) / (δr * csampT β ε N)) := by
  set W := csampW β ε N
  set T := csampT β ε N
  set M₀ := csampM0 β ε N
  set h' := r * W - u₀
  set θ := cnegWv β M₀ h' vel with hθ
  set γ : Fin (dimP β) → ℝ := fun m => cnegPt β h' (arg 0) m + (1 + σ) * θ m with hγ
  have hT : 0 < T := by
    by_contra h0
    have : T = 0 := by omega
    have h1 : (T : ℝ) = 0 := by exact_mod_cast this
    rw [h1] at hσδ
    linarith [abs_nonneg (σ : ℝ), abs_nonneg (δ : ℝ)]
  refine clow_stable_count hP mk he (by omega) hNg hT hδr θ γ hres hgrid
    (fun n => cnegNegWord β (arg (1 + n + σ)) r W)
    (fun n => cnegNegWord β (arg (1 + n + σ + δ)) r W) ?_
  intro n hn b
  have hnT : (n : ℝ) < T := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  set t : ℤ := if b then 1 + n + σ else 1 + n + σ + δ with ht
  have htT : |(t : ℝ)| ≤ 3 * (T : ℝ) := by
    rw [abs_le]
    cases b <;> simp only [ht, if_true, Bool.false_eq_true, if_false] <;> push_cast <;>
      constructor <;> linarith [abs_nonneg (σ : ℝ), abs_nonneg (δ : ℝ), le_abs_self (σ : ℝ),
        neg_abs_le (σ : ℝ), le_abs_self (δ : ℝ), neg_abs_le (δ : ℝ)]
  obtain ⟨ν, hν, hrep⟩ := cneg_affine_rep haff htT (jj := h') hlev
  set w : Fin (dimP β) → ℝ := if b then 0 else z with hw
  have hflow : ctorProj (fun m => cnegPt β h' (arg 0) m + t * θ m) =
      ctorProj (fun i => γ i + n * θ i) + ctorProj w := by
    rw [← ctorProj_add]
    cases b
    · have : (fun m => cnegPt β h' (arg 0) m + t * θ m) =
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
  refine ⟨w + ν, ctorProj (cnegPt β h' (arg t)), ?_, hA, hph, ?_⟩
  · rw [hrep, hflow, ctorProj_add, add_assoc]
  · obtain ⟨κ, hκ⟩ := cneg_ord_word hP (hnn t htT) (r := r) (W := W) hu
    refine ⟨κ, ?_⟩
    rw [hκ]
    cases b <;> simp [ht]

end GelfondSarnak.PisotNumeration
