import GelfondSarnak.PisotNumeration.CNegOrd
import GelfondSarnak.PisotNumeration.CLowCent

/-!
# Case (B): stability of the central block `[−A_1 W, A_1 W)`

Paper, c:pisot-lower-elimination (proof), case (B): the central block is `[−A_1 W, A_1 W)`.
The word of `v` on this block is the word of `x = v β^{A_1 W}` on `[0, 2A_1 W)`; it is read
from a coding of depth `D_c = (2A_1+1)W` of `x` at height `D_c` after `W` places (marker in the
top `W` places). The torus point of this coding is `p_{b_0}(v)`, `b_0 = (A_1+1)W`, the point of
the case-(P) central reading (`c = 1`): along the affine arguments it is
`Ψ(π(t ω)) = π(p_{b_0}(v(0)) + G (t ω))` up to `N^{-5}`, with the central velocity
`ω = n_c v_i` and `G = calgW 1 b_0 b_0`. Only the depth (hence the strips) changes.

* `cnegCentDepth`: `D_c = (2A_1 + 1)W`;
* `cneg_cent_word`: the central word is the word after `W` places of a coding of depth `D_c` of
  `p_{b_0}(v)`;
* `cneg_cent_stable`: the proportion of times where the central word of the shifted argument
  differs is bounded by the measure of the points of the central torus without a good trial
  plus the grid cost.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- The depth `D_c = (2A_1 + 1)W` of the central reading in case (B). -/
def cnegCentDepth (ε N : ℝ) : ℕ := (2 * csampA1 β + 1) * csampW β ε N

theorem cnegCentDepth_eq (ε N : ℝ) :
    cnegCentDepth β ε N = csampB0 β ε N + csampA1 β * csampW β ε N := by
  unfold cnegCentDepth csampB0; ring

/-- The central word of `v ≥ 0` on `[−A_1 W, A_1 W)` is the word after `W` places of a coding of
depth `D_c` of the point `p_{b_0}(v)`. -/
theorem cneg_cent_word (hP : IsPisot β) {v : ℝ} (hv : 0 ≤ v) (ε N : ℝ) :
    ∃ κ : CTorCoding β (ctorProj (csampPt β ((1 : Fld β) : ℝ) (csampB0 β ε N) v))
        (cnegCentDepth β ε N),
      κ.word.drop (csampW β ε N) = cnegCentWord β ε N v := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  have hx : 0 ≤ v * β ^ (csampA1 β * csampW β ε N) := mul_nonneg hv (pow_nonneg hβ0.le _)
  obtain ⟨κ, hκ, -⟩ := (ctor_code_statement hP).1 (v * β ^ (csampA1 β * csampW β ε N)) hx
    (cnegCentDepth β ε N) (cnegCentDepth β ε N) le_rfl
  have hpt : csampPt β ((1 : Fld β) : ℝ) (csampB0 β ε N) v =
      physPoint β (-(v * β ^ (csampA1 β * csampW β ε N) / β ^ (cnegCentDepth β ε N))) := by
    unfold csampPt
    congr 1
    rw [cnegCentDepth_eq, pow_add]
    have h1 : (β : ℝ) ^ csampB0 β ε N ≠ 0 := pow_ne_zero _ hβ0.ne'
    have h2 : (β : ℝ) ^ (csampA1 β * csampW β ε N) ≠ 0 := pow_ne_zero _ hβ0.ne'
    simp only [IntermediateField.coe_one, div_one]
    field_simp
  rw [hpt]
  refine ⟨κ, ?_⟩
  have e1 : cnegCentDepth β ε N = 2 * (csampA1 β * csampW β ε N) + csampW β ε N := by
    unfold cnegCentDepth; ring
  have hD : cnegCentDepth β ε N - csampW β ε N = 2 * (csampA1 β * csampW β ε N) := by omega
  rw [hκ, clow_drop_map_range, hD]
  unfold cnegCentWord clocWord
  refine List.map_congr_left fun j hj => ?_
  congr 1
  have := List.mem_range.1 hj
  omega

open Classical in
/-- Paper, c:pisot-lower-elimination (proof), case (B): stability of the central word on
`[−A_1 W, A_1 W)` along the affine arguments. -/
theorem cneg_cent_stable (hP : IsPisot β) (mk : CLowMarker β)
    {ε N : ℝ} {vel : Fin (dimP β - 1) → ℝ} {arg : ℤ → ℝ}
    (haff : CLocAffine (1 : Fld β) ε N vel arg)
    {Lt : ℕ} {e : Fin Lt → ℕ} (he : ∀ j, e j + mk.J₀ ≤ csampW β ε N)
    (hb0 : csampB0 β ε N ≤ csampM0 β ε N)
    {Ng K : ℕ} (hNg : 0 < Ng) {δr : ℝ} (hδr : 0 < δr)
    (hres : ∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      δr ≤ dZ (dotR k ((((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N) : ℤ) : ℝ) • vel)))
    {τ₁ τ₂ : ℝ}
    (hgrid : ∀ δ : Fin (dimP β - 1) → ℝ, (∀ i, |δ i| < 1 / Ng) →
      (∀ j i, |(Amul^[e j] (((calgW (1 : Fld β) (csampB0 β ε N) (csampB0 β ε N)).map
        (fun z : ℤ => (z : ℝ))) *ᵥ δ)) i| ≤ mk.ε / 4) ∧
        β ^ cnegCentDepth β ε N * |phys β (((calgW (1 : Fld β) (csampB0 β ε N)
          (csampB0 β ε N)).map (fun z : ℤ => (z : ℝ))) *ᵥ δ)| ≤ τ₂ - τ₁)
    (σ δ : ℤ) (hσδ : |(σ : ℝ)| + |(δ : ℝ)| + 1 ≤ 2 * (csampT β ε N : ℝ))
    (z : Fin (dimP β - 1) → ℝ) (kz : Fin (dimP β - 1) → ℤ)
    (hz : ∀ m, (δ : ℝ) * ((((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N) : ℤ) : ℝ) • vel) m =
      z m + kz m)
    {sΔ : ℝ}
    (hzs : ∀ i, |(((calgW (1 : Fld β) (csampB0 β ε N) (csampB0 β ε N)).map
      (fun z : ℤ => (z : ℝ))) *ᵥ z) i| + N ^ (-5 : ℝ) ≤ sΔ) (hN5 : N ^ (-5 : ℝ) ≤ sΔ)
    (hsmall : ∀ Δ : Fin (dimP β) → ℝ, (∀ i, |Δ i| ≤ sΔ) →
      (∀ j i, |(Amul^[e j] Δ) i| < mk.ε / 4) ∧ β ^ cnegCentDepth β ε N * |phys β Δ| ≤ τ₁) :
    (((range (csampT β ε N)).filter (fun n : ℕ =>
        cnegCentWord β ε N (arg (1 + n + σ)) ≠ cnegCentWord β ε N (arg (1 + n + σ + δ)))).card :
          ℝ) / csampT β ε N ≤
      (volume {x : UnitAddTorus (Fin (dimP β - 1)) |
          ¬ clowGood mk (cnegCentDepth β ε N) e (mk.ε / 2) τ₂
            (clowPsi (csampPt β ((1 : Fld β) : ℝ) (csampB0 β ε N) (arg 0))
              (calgW (1 : Fld β) (csampB0 β ε N) (csampB0 β ε N)) x)}).toReal +
        (Ng : ℝ) ^ (dimP β - 1) * (18 * (dimP β - 1 : ℕ) / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * (dimP β - 1)) / (δr * csampT β ε N)) := by
  set W := csampW β ε N
  set T := csampT β ε N
  set M₀ := csampM0 β ε N
  set b₀ := csampB0 β ε N with hb₀
  set Dc := cnegCentDepth β ε N with hDc
  set G := calgW (1 : Fld β) b₀ b₀
  set Gr := G.map (fun z : ℤ => (z : ℝ)) with hGr
  set ω : Fin (dimP β - 1) → ℝ := (((calgNβ β : ℤ) ^ (M₀ - b₀) : ℤ) : ℝ) • vel with hω
  set P := csampPt β ((1 : Fld β) : ℝ) b₀ (arg 0) with hP0
  set γ : Fin (dimP β - 1) → ℝ := fun i => (1 + σ) * ω i with hγ
  have hT : 0 < T := by
    by_contra h0
    have : T = 0 := by omega
    have h1 : (T : ℝ) = 0 := by exact_mod_cast this
    rw [h1] at hσδ
    linarith [abs_nonneg (σ : ℝ), abs_nonneg (δ : ℝ)]
  have hWD : W ≤ Dc := by
    rw [hDc]; unfold cnegCentDepth; exact Nat.le_mul_of_pos_left _ (by omega)
  have hGint : ∀ k : Fin (dimP β - 1) → ℤ,
      Gr *ᵥ (fun i => (k i : ℝ)) = fun m => ((G *ᵥ k) m : ℝ) := by
    intro k; funext m
    simp only [hGr, Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast; rfl
  have hread : ∀ m < T, (∀ a : Unit, clowGood mk Dc e (3 * mk.ε / 4) τ₁
      (clowPsi (P + (fun _ : Unit => (0 : Fin (dimP β) → ℝ)) a) G
        (ctorProj fun i => γ i + m * ω i))) →
      cnegCentWord β ε N (arg (1 + m + σ)) = cnegCentWord β ε N (arg (1 + m + σ + δ)) := by
    intro n hn hgood
    have hrep : ∀ b : Bool, ∃ Δ : Fin (dimP β) → ℝ, (∀ i, |Δ i| ≤ sΔ) ∧
        0 ≤ arg (if b then 1 + n + σ else 1 + n + σ + δ) ∧
        ctorProj (csampPt β ((1 : Fld β) : ℝ) b₀
            (arg (if b then 1 + n + σ else 1 + n + σ + δ))) =
          clowPsi P G (ctorProj fun i => γ i + n * ω i) + ctorProj Δ := by
      intro b
      set t : ℤ := if b then 1 + n + σ else 1 + n + σ + δ with ht
      have htT : |(t : ℝ)| ≤ 3 * (T : ℝ) := by
        rw [abs_le]
        cases b <;> simp only [ht, if_true, Bool.false_eq_true, if_false] <;> push_cast <;>
          constructor <;> linarith [abs_nonneg (σ : ℝ), abs_nonneg (δ : ℝ), le_abs_self (σ : ℝ),
            neg_abs_le (σ : ℝ), le_abs_self (δ : ℝ), neg_abs_le (δ : ℝ),
            (Nat.cast_nonneg n : (0 : ℝ) ≤ n), (show (n : ℝ) < T by exact_mod_cast hn)]
      obtain ⟨ν, hν, hrepν⟩ := clow_affine_rep (1 : Fld β) haff htT (b := b₀) hb0
      obtain ⟨v, hv⟩ := (haff t htT).1
      set w : Fin (dimP β - 1) → ℝ := if b then 0 else z with hw
      set kb : Fin (dimP β - 1) → ℤ := if b then 0 else kz with hkb
      have htω : (fun i => (t : ℝ) * ω i) =
          ((fun i => γ i + n * ω i) + w) + fun i => (kb i : ℝ) := by
        funext i
        cases b
        · simp only [ht, hw, hkb, Bool.false_eq_true, if_false, Pi.add_apply, hγ]
          have := hz i
          push_cast
          linarith
        · simp only [ht, hw, hkb, if_true, Pi.add_apply, Pi.zero_apply, hγ]
          push_cast; ring
      have hflow : (fun m => P m + t * csampWv β (1 : Fld β) M₀ b₀ vel m) =
          ((P + Gr *ᵥ (fun i => γ i + n * ω i)) + Gr *ᵥ w) + fun m => ((G *ᵥ kb) m : ℝ) := by
        have h1 : (fun m => P m + t * csampWv β (1 : Fld β) M₀ b₀ vel m) =
            P + Gr *ᵥ (fun i => (t : ℝ) * ω i) := by
          rw [clow_csampWv_eq]
          funext m
          simp only [Pi.add_apply]
          rw [show (fun i => (t : ℝ) * ω i) = (t : ℝ) • ω from rfl, Matrix.mulVec_smul]
          simp only [hGr, hω, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          rfl
        rw [h1, htω, Matrix.mulVec_add, Matrix.mulVec_add, hGint]
        abel
      refine ⟨Gr *ᵥ w + ν, fun i => ?_, by rw [hv]; exact Nat.cast_nonneg _, ?_⟩
      · cases b
        · simp only [hw, Bool.false_eq_true, if_false, Pi.add_apply]
          refine (abs_add_le _ _).trans ?_
          have := hzs i
          linarith [hν i]
        · simp only [hw, if_true, Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add]
          exact (hν i).trans hN5
      · rw [hrepν, clowPsi_proj, hflow, ctorProj_add_intVec]
        simp only [ctorProj_add]
        abel
    obtain ⟨Δ₁, hΔ₁, hv₁, hpt₁⟩ := hrep true
    obtain ⟨Δ₂, hΔ₂, hv₂, hpt₂⟩ := hrep false
    simp only [if_true, Bool.false_eq_true, if_false] at hv₁ hv₂ hpt₁ hpt₂
    obtain ⟨hA₁, hph₁⟩ := hsmall Δ₁ hΔ₁
    obtain ⟨hA₂, hph₂⟩ := hsmall Δ₂ hΔ₂
    have hg := hgood ()
    simp only [add_zero] at hg
    obtain ⟨w, hw⟩ := clow_good_reads hP mk (n₁ := W) (D := Dc) he hWD
      (by linarith [mk.ε_pos]) hg
    obtain ⟨κ₁, hκ₁⟩ := cneg_cent_word hP hv₁ ε N
    obtain ⟨κ₂, hκ₂⟩ := cneg_cent_word hP hv₂ ε N
    obtain ⟨κ₁', -, hκ₁'w⟩ := CTorCoding.castPt hpt₁ κ₁
    obtain ⟨κ₂', -, hκ₂'w⟩ := CTorCoding.castPt hpt₂ κ₂
    have r₁ := hw Δ₁ (fun j i => by have := hA₁ j i; linarith) hph₁ κ₁'
    have r₂ := hw Δ₂ (fun j i => by have := hA₂ j i; linarith) hph₂ κ₂'
    rw [hκ₁'w, hκ₁] at r₁
    rw [hκ₂'w, hκ₂] at r₂
    rw [r₁, r₂]
  have key := clow_cent_stable_count hP mk (D := Dc) (fun j => (he j).trans hWD) P G
    (fun _ : Unit => (0 : Fin (dimP β) → ℝ)) hNg hT hδr ω γ hres hgrid
    (fun n : ℕ => cnegCentWord β ε N (arg (1 + n + σ)))
    (fun n : ℕ => cnegCentWord β ε N (arg (1 + n + σ + δ))) hread
  simp only [Finset.univ_unique, Finset.sum_singleton, add_zero] at key
  convert key using 4
  ext n
  simp only [Finset.mem_filter]

end GelfondSarnak.PisotNumeration
