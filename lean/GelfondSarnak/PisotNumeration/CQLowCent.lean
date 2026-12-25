import GelfondSarnak.PisotNumeration.CQLowSlots
import GelfondSarnak.PisotNumeration.CLowCent
import GelfondSarnak.PisotNumeration.CQLocAct

/-!
# Paired lower elimination: stability of the central word along the central flow

Paper, proof of Proposition `c:quadratic-local`, paragraph "Central word": the digits
`|i| < A_1 W` are read from a coding of depth `b_0 + A_1 W − 1` of the same point `p_{b_0}(v)`
as the central factor of case (P), and the strip margins become `O(Q^{3(A_1+1)−B_1})`.

The central word of `v` (the digits `|i| < A_1 W`, `cqlocCentWord`) is the word after `W` places
(marker in the top `W` places) of a coding of depth `D' = b_0 + A_1 W − 1` of the *same* point
`p_{b_0}(v)`, `b_0 = (A_1 + 1)W`, as the case-(P) central block (`cqlow_cent_code`): the digits of
`v β^{A_1 W − 1}` on `[0, 2A_1 W − 1)`. Along the affine arguments this point is
`Ψ(π(t ω)) = π(p_{b_0}(v(0)) + G(tω))` up to `N^{-5}` with the central velocity `ω = n_c v_i`
and `G = calgW 1 b_0 b_0`, exactly as in `clow_cent_stable`, only the depth of the coding is
larger.

* `cqlowCentDepth`, `cqlow_cent_code`, `cqlow_cent_stable` (the analogue of `clow_cent_stable`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- The depth `D' = b_0 + A_1 W − 1` of the central coding. -/
def cqlowCentDepth (ε N : ℝ) : ℕ := csampB0 β ε N + csampA1 β * csampW β ε N - 1

theorem cqlow_centDepth_eq (ε N : ℝ) (hW : 1 ≤ csampW β ε N) (hA : 1 ≤ csampA1 β) :
    cqlowCentDepth β ε N - csampW β ε N = 2 * (csampA1 β * csampW β ε N) - 1 ∧
      csampW β ε N ≤ cqlowCentDepth β ε N ∧
      cqlowCentDepth β ε N = csampB0 β ε N + (csampA1 β * csampW β ε N - 1) := by
  unfold cqlowCentDepth csampB0
  have : 0 < csampA1 β * csampW β ε N := Nat.mul_pos (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> rw [add_mul, one_mul] <;> omega

/-- The central word of an integer argument is the word after `W` places of a coding of depth
`D'` of its point at height `b_0`. -/
theorem cqlow_cent_code (hP : IsPisot β) (ε N : ℝ) (hW : 1 ≤ csampW β ε N)
    (hA : 1 ≤ csampA1 β) (v : ℕ) :
    ∃ κ : CTorCoding β (ctorProj (csampPt β ((1 : Fld β) : ℝ) (csampB0 β ε N) v))
        (cqlowCentDepth β ε N),
      κ.word.drop (csampW β ε N) = cqlocCentWord β ε N v := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨h1, h2, h3⟩ := cqlow_centDepth_eq (β := β) ε N hW hA
  set D := cqlowCentDepth β ε N
  set x : ℝ := (v : ℝ) * β ^ (csampA1 β * csampW β ε N - 1) with hx
  have hx0 : 0 ≤ x := by positivity
  obtain ⟨κ, hκ, -⟩ := (ctor_code_statement hP).1 x hx0 D D le_rfl
  have hq : ctorProj (physPoint β (-(x / β ^ D))) =
      ctorProj (csampPt β ((1 : Fld β) : ℝ) (csampB0 β ε N) v) := by
    unfold csampPt
    rw [cqloc_one_div, hx, h3, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ hβ0.ne'), neg_div]
  obtain ⟨κ', -, hκ'⟩ := CTorCoding.castPt hq κ
  refine ⟨κ', ?_⟩
  rw [hκ', hκ, clow_word_drop x le_rfl h2, h1]
  rfl

open Classical in
/-- Paper, c:quadratic-local (proof): stability of the central word along the affine
arguments. -/
theorem cqlow_cent_stable (hP : IsPisot β) (mk : CLowMarker β)
    {ε N : ℝ} {vel : Fin (dimP β - 1) → ℝ} {arg : ℤ → ℝ}
    (haff : CLocAffine (1 : Fld β) ε N vel arg) (hW1 : 1 ≤ csampW β ε N) (hA1 : 1 ≤ csampA1 β)
    {Lt : ℕ} {e : Fin Lt → ℕ} (he : ∀ j, e j + mk.J₀ ≤ csampW β ε N)
    (hb0 : csampB0 β ε N ≤ csampM0 β ε N)
    {Ng K : ℕ} (hNg : 0 < Ng) {δr : ℝ} (hδr : 0 < δr)
    (hres : ∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      δr ≤ dZ (dotR k ((((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N) : ℤ) : ℝ) • vel)))
    {τ₁ τ₂ : ℝ}
    (hgrid : ∀ δ : Fin (dimP β - 1) → ℝ, (∀ i, |δ i| < 1 / Ng) →
      (∀ j i, |(Amul^[e j] (((calgW (1 : Fld β) (csampB0 β ε N) (csampB0 β ε N)).map
        (fun z : ℤ => (z : ℝ))) *ᵥ δ)) i| ≤ mk.ε / 4) ∧
        β ^ cqlowCentDepth β ε N * |phys β (((calgW (1 : Fld β) (csampB0 β ε N)
          (csampB0 β ε N)).map (fun z : ℤ => (z : ℝ))) *ᵥ δ)| ≤ τ₂ - τ₁)
    (σ δ : ℤ) (hσδ : |(σ : ℝ)| + |(δ : ℝ)| + 1 ≤ 2 * (csampT β ε N : ℝ))
    (z : Fin (dimP β - 1) → ℝ) (kz : Fin (dimP β - 1) → ℤ)
    (hz : ∀ m, (δ : ℝ) * ((((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N) : ℤ) : ℝ) • vel) m =
      z m + kz m)
    {sΔ : ℝ}
    (hzs : ∀ i, |(((calgW (1 : Fld β) (csampB0 β ε N) (csampB0 β ε N)).map
      (fun z : ℤ => (z : ℝ))) *ᵥ z) i| + N ^ (-5 : ℝ) ≤ sΔ) (hN5 : N ^ (-5 : ℝ) ≤ sΔ)
    (hsmall : ∀ Δ : Fin (dimP β) → ℝ, (∀ i, |Δ i| ≤ sΔ) →
      (∀ j i, |(Amul^[e j] Δ) i| < mk.ε / 4) ∧ β ^ cqlowCentDepth β ε N * |phys β Δ| ≤ τ₁) :
    (((range (csampT β ε N)).filter (fun n : ℕ =>
        ¬ cqlocCentWord β ε N (arg (1 + n + σ)) =
          cqlocCentWord β ε N (arg (1 + n + σ + δ)))).card : ℝ) / csampT β ε N ≤
      (volume {x : UnitAddTorus (Fin (dimP β - 1)) |
          ¬ clowGood mk (cqlowCentDepth β ε N) e (mk.ε / 2) τ₂
            (clowPsi (csampPt β ((1 : Fld β) : ℝ) (csampB0 β ε N) (arg 0))
              (calgW (1 : Fld β) (csampB0 β ε N) (csampB0 β ε N)) x)}).toReal +
        (Ng : ℝ) ^ (dimP β - 1) * (18 * (dimP β - 1 : ℕ) / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * (dimP β - 1)) / (δr * csampT β ε N)) := by
  set W := csampW β ε N
  set T := csampT β ε N
  set M₀ := csampM0 β ε N
  set b₀ := csampB0 β ε N with hb₀
  set D := cqlowCentDepth β ε N with hD
  obtain ⟨-, hWD, -⟩ := cqlow_centDepth_eq (β := β) ε N hW1 hA1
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
  have hGint : ∀ k : Fin (dimP β - 1) → ℤ,
      Gr *ᵥ (fun i => (k i : ℝ)) = fun m => ((G *ᵥ k) m : ℝ) := by
    intro k; funext m
    simp only [hGr, Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast; rfl
  have hread : ∀ m < T, (∀ _a : Unit, clowGood mk D e (3 * mk.ε / 4) τ₁
      (clowPsi (P + (fun _ : Unit => (0 : Fin (dimP β) → ℝ)) _a) G
        (ctorProj fun i => γ i + m * ω i))) →
      cqlocCentWord β ε N (arg (1 + m + σ)) = cqlocCentWord β ε N (arg (1 + m + σ + δ)) := by
    intro n hn hgood
    have hgood' := hgood ()
    simp only [add_zero] at hgood'
    have hnT : (n : ℝ) < T := by exact_mod_cast hn
    have hrep : ∀ b : Bool, ∃ (Δ : Fin (dimP β) → ℝ) (v : ℕ), (∀ i, |Δ i| ≤ sΔ) ∧
        arg (if b then 1 + n + σ else 1 + n + σ + δ) = v ∧
        ctorProj (csampPt β ((1 : Fld β) : ℝ) b₀ v) =
          clowPsi P G (ctorProj fun i => γ i + n * ω i) + ctorProj Δ := by
      intro b
      set t : ℤ := if b then 1 + n + σ else 1 + n + σ + δ with ht
      have htT : |(t : ℝ)| ≤ 3 * (T : ℝ) := by
        rw [abs_le]
        cases b <;> simp only [ht, ite_true, Bool.false_eq_true, ite_false] <;> push_cast <;>
          constructor <;> linarith [abs_nonneg (σ : ℝ), abs_nonneg (δ : ℝ), le_abs_self (σ : ℝ),
            neg_abs_le (σ : ℝ), le_abs_self (δ : ℝ), neg_abs_le (δ : ℝ),
            (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      obtain ⟨ν, hν, hrepν⟩ := clow_affine_rep (1 : Fld β) haff htT (b := b₀) hb0
      obtain ⟨v, hv⟩ := (haff t htT).1
      set w : Fin (dimP β - 1) → ℝ := if b then 0 else z with hw
      set kb : Fin (dimP β - 1) → ℤ := if b then 0 else kz with hkb
      have htω : (fun i => (t : ℝ) * ω i) =
          ((fun i => γ i + n * ω i) + w) + fun i => (kb i : ℝ) := by
        funext i
        cases b
        · simp only [ht, hw, hkb, Bool.false_eq_true, ite_false, Pi.add_apply, hγ]
          have := hz i
          push_cast
          linarith
        · simp only [ht, hw, hkb, ite_true, Pi.add_apply, Pi.zero_apply, hγ]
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
      refine ⟨Gr *ᵥ w + ν, v, fun i => ?_, hv, ?_⟩
      · cases b
        · simp only [hw, Bool.false_eq_true, ite_false, Pi.add_apply]
          refine (abs_add_le _ _).trans ?_
          have := hzs i
          linarith [hν i]
        · simp only [hw, ite_true, Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add]
          exact (hν i).trans hN5
      · rw [← hv, hrepν, clowPsi_proj, hflow, ctorProj_add_intVec, ctorProj_add, ctorProj_add,
          ctorProj_add]
        abel
    obtain ⟨Δ₁, v₁, hΔ₁, hv₁, hpt₁⟩ := hrep true
    obtain ⟨Δ₂, v₂, hΔ₂, hv₂, hpt₂⟩ := hrep false
    simp only [ite_true, Bool.false_eq_true, ite_false] at hv₁ hv₂
    obtain ⟨hA₁, hph₁⟩ := hsmall Δ₁ hΔ₁
    obtain ⟨hA₂, hph₂⟩ := hsmall Δ₂ hΔ₂
    obtain ⟨w, hw⟩ := clow_good_reads hP mk (n₁ := W) (D := D) he hWD
      (by linarith [mk.ε_pos]) hgood'
    obtain ⟨κ₁, hκ₁w⟩ := cqlow_cent_code hP ε N hW1 hA1 v₁
    obtain ⟨κ₂, hκ₂w⟩ := cqlow_cent_code hP ε N hW1 hA1 v₂
    obtain ⟨κ₁', -, hκ₁'w⟩ := CTorCoding.castPt hpt₁ κ₁
    obtain ⟨κ₂', -, hκ₂'w⟩ := CTorCoding.castPt hpt₂ κ₂
    have r₁ := hw Δ₁ (fun j i => by have := hA₁ j i; linarith) hph₁ κ₁'
    have r₂ := hw Δ₂ (fun j i => by have := hA₂ j i; linarith) hph₂ κ₂'
    rw [hκ₁'w, hκ₁w] at r₁
    rw [hκ₂'w, hκ₂w] at r₂
    rw [hv₁, hv₂, r₁, r₂]
  have key := clow_cent_stable_count hP mk (D := D) (fun j => (he j).trans hWD) P G
    (fun _ : Unit => (0 : Fin (dimP β) → ℝ)) hNg hT hδr ω γ hres hgrid
    (fun n : ℕ => cqlocCentWord β ε N (arg (1 + n + σ)))
    (fun n : ℕ => cqlocCentWord β ε N (arg (1 + n + σ + δ))) hread
  simp only [add_zero, Finset.univ_unique, Finset.sum_singleton] at key
  convert key using 4
  ext n
  simp only [Finset.mem_filter, ne_eq]

end GelfondSarnak.PisotNumeration
