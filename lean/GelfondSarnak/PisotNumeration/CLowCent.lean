import GelfondSarnak.PisotNumeration.CLowCentStable
import GelfondSarnak.PisotNumeration.CLowCentRead
import GelfondSarnak.PisotNumeration.CLowCentLaw
import GelfondSarnak.PisotNumeration.CLowSlots

/-!
# Stability of the central readout along the affine arguments

Paper, c:pisot-lower-elimination (proof), central factor: the central words of the translates
`v + τ_a` and the integer remainder `R_L(v)` are read at the height `b_0 = (A_1 + 1)W` from codings
of depth `b_0` after `W` places (marker in the top `W` places); along the affine arguments the
point at height `b_0` is `Ψ(π(t ω)) = π(p_{b_0}(v(0)/c) + G (t ω))` up to `N^{-5}`, with the
central velocity `ω = n_c v_i` and `G = calgW c b_0 b_0` (`clow_csampWv_eq`).

`clow_cent_stable`: the proportion of times where the central readout (`clowSame` at the
central slot) of the shifted argument differs is bounded by the measure of the points of the
central torus whose shifted images have no good trial plus the grid cost.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem clow_csampPt_add (c : ℝ) (b : ℕ) (z₁ z₂ : ℝ) :
    csampPt β c b (z₁ + z₂) = csampPt β c b z₁ + csampPt β c b z₂ := by
  unfold csampPt physPoint
  funext k
  simp only [Pi.add_apply]
  ring

theorem clowPsi_proj {n : ℕ} (P : Fin (dimP β) → ℝ) (G : Matrix (Fin (dimP β)) (Fin n) ℤ)
    (y : Fin n → ℝ) :
    clowPsi P G (ctorProj y) = ctorProj (P + (G.map (fun z : ℤ => (z : ℝ))) *ᵥ y) := by
  have h := clowPsi_add_proj P G 0 y
  rw [zero_add] at h
  rw [h]
  unfold clowPsi
  have h0 : ctorLift 0 (0 : UnitAddTorus (Fin n)) = fun _ => 1 := by
    have hz0 : (0 : UnitAddTorus (Fin n)) = ctorProj (fun _ => (1 : ℝ)) := by
      funext j
      simp only [ctorProj, Pi.zero_apply]
      exact ((AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨1, by simp⟩).symm
    rw [hz0, ctorTor_lift_proj 0 (fun i => by simp)]
  rw [h0, ← ctorProj_add]
  have : P + (G.map (fun z : ℤ => (z : ℝ))) *ᵥ (fun _ => (1 : ℝ)) +
      (G.map (fun z : ℤ => (z : ℝ))) *ᵥ y =
      (P + (G.map (fun z : ℤ => (z : ℝ))) *ᵥ y) + fun k => ((G *ᵥ fun _ => (1 : ℤ)) k : ℝ) := by
    funext k
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast
    ring
  rw [this, ctorProj_add_intVec]

/-- The translate of a readout: `0` for the remainder, `τ_a` for the translates. -/
def clowCentTau {nτ : ℕ} (τ : Fin nτ → ℕ) : Option (Fin nτ) → ℕ
  | none => 0
  | some a => τ a

/-- The shift of the readout points: `0` for the remainder, `p_{b}(τ_a)` for the translates. -/
def clowCentShift (c : ℝ) {nτ : ℕ} (τ : Fin nτ → ℕ) (b : ℕ) :
    Option (Fin nτ) → Fin (dimP β) → ℝ
  | none => 0
  | some a => csampPt β c b (τ a)

open Classical in
/-- Paper, c:pisot-lower-elimination (proof): stability of the central readout along the
affine arguments. -/
theorem clow_cent_stable (hP : IsPisot β) (mk : CLowMarker β) (c : Fld β) (hc : 0 < (c : ℝ))
    (D₁ : ℕ) (hD₁c : IsIntegral ℤ ((D₁ : Fld β) * c))
    {ε N : ℝ} {vel : Fin (dimP β - 1) → ℝ} {arg : ℤ → ℝ} (haff : CLocAffine c ε N vel arg)
    {nτ : ℕ} (τ : Fin nτ → ℕ) {L Lt : ℕ} (hL : L ≤ csampA1 β * csampW β ε N)
    {e : Fin Lt → ℕ} (he : ∀ j, e j + mk.J₀ ≤ csampW β ε N)
    (hb0 : csampB0 β ε N ≤ csampM0 β ε N)
    {Ng K : ℕ} (hNg : 0 < Ng) {δr : ℝ} (hδr : 0 < δr)
    (hres : ∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      δr ≤ dZ (dotR k ((((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N) : ℤ) : ℝ) • vel)))
    {τ₁ τ₂ : ℝ}
    (hgrid : ∀ δ : Fin (dimP β - 1) → ℝ, (∀ i, |δ i| < 1 / Ng) →
      (∀ j i, |(Amul^[e j] (((calgW c (csampB0 β ε N) (csampB0 β ε N)).map
        (fun z : ℤ => (z : ℝ))) *ᵥ δ)) i| ≤ mk.ε / 4) ∧
        β ^ csampB0 β ε N * |phys β (((calgW c (csampB0 β ε N) (csampB0 β ε N)).map
          (fun z : ℤ => (z : ℝ))) *ᵥ δ)| ≤ τ₂ - τ₁)
    (σ δ : ℤ) (hσδ : |(σ : ℝ)| + |(δ : ℝ)| + 1 ≤ 2 * (csampT β ε N : ℝ))
    (z : Fin (dimP β - 1) → ℝ) (kz : Fin (dimP β - 1) → ℤ)
    (hz : ∀ m, (δ : ℝ) * ((((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N) : ℤ) : ℝ) • vel) m =
      z m + kz m)
    {sΔ : ℝ}
    (hzs : ∀ i, |(((calgW c (csampB0 β ε N) (csampB0 β ε N)).map (fun z : ℤ => (z : ℝ))) *ᵥ z) i|
      + N ^ (-5 : ℝ) ≤ sΔ) (hN5 : N ^ (-5 : ℝ) ≤ sΔ)
    (hsmall : ∀ Δ : Fin (dimP β) → ℝ, (∀ i, |Δ i| ≤ sΔ) →
      (∀ j i, |(Amul^[e j] Δ) i| < mk.ε / 4) ∧ β ^ csampB0 β ε N * |phys β Δ| ≤ τ₁)
    (hpair : ∀ (j : Fin Lt) (Δ Δ' : Fin (dimP β) → ℝ), (∀ i, |Δ i| ≤ sΔ) → (∀ i, |Δ' i| ≤ sΔ) →
      |∑ i, (Amul^[mk.J₀] (Amul^[e j] Δ - Amul^[e j] Δ')) i *
        clowTr c D₁ (csampB0 β ε N - e j - mk.J₀) i| < 1) :
    (((range (csampT β ε N)).filter (fun n : ℕ =>
        ¬ (clowCentWords c ε N τ (arg (1 + n + σ)) = clowCentWords c ε N τ (arg (1 + n + σ + δ)) ∧
          clocRem β c D₁ L (arg (1 + n + σ)) = clocRem β c D₁ L (arg (1 + n + σ + δ))))).card :
          ℝ) / csampT β ε N ≤
      ∑ a, (volume {x : UnitAddTorus (Fin (dimP β - 1)) |
          ¬ clowGood mk (csampB0 β ε N) e (mk.ε / 2) τ₂
            (clowPsi (csampPt β (c : ℝ) (csampB0 β ε N) (arg 0) +
              clowCentShift (β := β) (c : ℝ) τ (csampB0 β ε N) a)
              (calgW c (csampB0 β ε N) (csampB0 β ε N)) x)}).toReal +
        (Ng : ℝ) ^ (dimP β - 1) * (18 * (dimP β - 1 : ℕ) / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * (dimP β - 1)) / (δr * csampT β ε N)) := by
  set W := csampW β ε N
  set T := csampT β ε N
  set M₀ := csampM0 β ε N
  set b₀ := csampB0 β ε N with hb₀
  set G := calgW c b₀ b₀
  set Gr := G.map (fun z : ℤ => (z : ℝ)) with hGr
  set ω : Fin (dimP β - 1) → ℝ := (((calgNβ β : ℤ) ^ (M₀ - b₀) : ℤ) : ℝ) • vel with hω
  set P := csampPt β (c : ℝ) b₀ (arg 0) with hP0
  set s := clowCentShift (β := β) (c : ℝ) τ b₀ with hs
  set γ : Fin (dimP β - 1) → ℝ := fun i => (1 + σ) * ω i with hγ
  have hT : 0 < T := by
    by_contra h0
    have : T = 0 := by omega
    have h1 : (T : ℝ) = 0 := by exact_mod_cast this
    rw [h1] at hσδ
    linarith [abs_nonneg (σ : ℝ), abs_nonneg (δ : ℝ)]
  have hA1W : csampA1 β * W + W = b₀ := by rw [hb₀]; unfold csampB0; ring
  have hsa : ∀ a, s a = csampPt β (c : ℝ) b₀ (clowCentTau τ a) := by
    intro a
    cases a
    · simp only [hs, clowCentShift, clowCentTau, Nat.cast_zero]
      unfold csampPt physPoint; funext k; simp
    · rfl
  have hGint : ∀ k : Fin (dimP β - 1) → ℤ,
      Gr *ᵥ (fun i => (k i : ℝ)) = fun m => ((G *ᵥ k) m : ℝ) := by
    intro k; funext m
    simp only [hGr, Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast; rfl
  have hread : ∀ m < T, (∀ a, clowGood mk b₀ e (3 * mk.ε / 4) τ₁
      (clowPsi (P + s a) G (ctorProj fun i => γ i + m * ω i))) →
      (clowCentWords c ε N τ (arg (1 + m + σ)), clocRem β c D₁ L (arg (1 + m + σ))) =
        (clowCentWords c ε N τ (arg (1 + m + σ + δ)), clocRem β c D₁ L (arg (1 + m + σ + δ))) := by
    intro n hn hgood
    have hnT : (n : ℝ) < T := by exact_mod_cast hn
    -- the two times and their points
    have hrep : ∀ b : Bool, ∃ (Δ : Fin (dimP β) → ℝ) (v : ℕ), (∀ i, |Δ i| ≤ sΔ) ∧
        arg (if b then 1 + n + σ else 1 + n + σ + δ) = v ∧
        ∀ a, ctorProj (csampPt β (c : ℝ) b₀ (v + ((clowCentTau τ a : ℕ) : ℝ))) =
          clowPsi (P + s a) G (ctorProj fun i => γ i + n * ω i) + ctorProj Δ := by
      intro b
      set t : ℤ := if b then 1 + n + σ else 1 + n + σ + δ with ht
      have htT : |(t : ℝ)| ≤ 3 * (T : ℝ) := by
        rw [abs_le]
        cases b <;> simp only [ht, if_true, Bool.false_eq_true, if_false] <;> push_cast <;>
          constructor <;> linarith [abs_nonneg (σ : ℝ), abs_nonneg (δ : ℝ), le_abs_self (σ : ℝ),
            neg_abs_le (σ : ℝ), le_abs_self (δ : ℝ), neg_abs_le (δ : ℝ),
            (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      obtain ⟨ν, hν, hrepν⟩ := clow_affine_rep c haff htT (b := b₀) hb0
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
      have hflow : (fun m => P m + t * csampWv β c M₀ b₀ vel m) =
          ((P + Gr *ᵥ (fun i => γ i + n * ω i)) + Gr *ᵥ w) + fun m => ((G *ᵥ kb) m : ℝ) := by
        have h1 : (fun m => P m + t * csampWv β c M₀ b₀ vel m) =
            P + Gr *ᵥ (fun i => (t : ℝ) * ω i) := by
          rw [clow_csampWv_eq]
          funext m
          simp only [Pi.add_apply]
          rw [show (fun i => (t : ℝ) * ω i) = (t : ℝ) • ω from rfl, Matrix.mulVec_smul]
          simp only [hGr, hω, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          rfl
        rw [h1, htω, Matrix.mulVec_add, Matrix.mulVec_add, hGint]
        abel
      refine ⟨Gr *ᵥ w + ν, v, fun i => ?_, hv, fun a => ?_⟩
      · cases b
        · simp only [hw, Bool.false_eq_true, if_false, Pi.add_apply]
          refine (abs_add_le _ _).trans ?_
          have := hzs i
          linarith [hν i]
        · simp only [hw, if_true, Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add]
          exact (hν i).trans hN5
      · rw [clow_csampPt_add, ctorProj_add, ← hv, hrepν, clowPsi_shift, clowPsi_proj, hflow,
          ctorProj_add_intVec, ← hsa a, ctorProj_add, ctorProj_add, ctorProj_add]
        abel
    obtain ⟨Δ₁, v₁, hΔ₁, hv₁, hpt₁⟩ := hrep true
    obtain ⟨Δ₂, v₂, hΔ₂, hv₂, hpt₂⟩ := hrep false
    simp only [if_true, Bool.false_eq_true, if_false] at hv₁ hv₂
    obtain ⟨hA₁, hph₁⟩ := hsmall Δ₁ hΔ₁
    obtain ⟨hA₂, hph₂⟩ := hsmall Δ₂ hΔ₂
    refine Prod.ext ?_ ?_
    · -- the central words of the translates
      funext a
      obtain ⟨w, hw⟩ := clow_good_reads hP mk (n₁ := W) (D := b₀) he (by omega)
        (by linarith [mk.ε_pos]) (hgood (some a))
      obtain ⟨κ₁, hκ₁w, -⟩ := clow_code_input hP hc (v₁ + τ a) (h := b₀) (n := b₀) le_rfl
      obtain ⟨κ₂, hκ₂w, -⟩ := clow_code_input hP hc (v₂ + τ a) (h := b₀) (n := b₀) le_rfl
      have e₁ := hpt₁ (some a)
      have e₂ := hpt₂ (some a)
      simp only [clowCentTau] at e₁ e₂
      obtain ⟨κ₁', -, hκ₁'w⟩ := CTorCoding.castPt (by push_cast; exact e₁) κ₁
      obtain ⟨κ₂', -, hκ₂'w⟩ := CTorCoding.castPt (by push_cast; exact e₂) κ₂
      have r₁ := hw Δ₁ (fun j i => by have := hA₁ j i; linarith) hph₁ κ₁'
      have r₂ := hw Δ₂ (fun j i => by have := hA₂ j i; linarith) hph₂ κ₂'
      rw [hκ₁'w, hκ₁w, clow_word_drop _ le_rfl (by omega)] at r₁
      rw [hκ₂'w, hκ₂w, clow_word_drop _ le_rfl (by omega)] at r₂
      have hb : b₀ - W = csampA1 β * W := by omega
      rw [hb] at r₁ r₂
      push_cast at r₁ r₂
      show clocWord β ((arg (1 + n + σ) + (τ a : ℝ)) / (c : ℝ)) (csampA1 β * W) (csampA1 β * W) =
        clocWord β ((arg (1 + n + σ + δ) + (τ a : ℝ)) / (c : ℝ)) (csampA1 β * W) (csampA1 β * W)
      rw [hv₁, hv₂, r₁, r₂]
    · -- the integer remainder
      obtain ⟨j, y, hy, hqy, hbad⟩ := hgood none
      have e₁ := hpt₁ none
      have e₂ := hpt₂ none
      simp only [clowCentTau, Nat.cast_zero, add_zero] at e₁ e₂
      show clocRem β c D₁ L (arg (1 + n + σ)) = clocRem β c D₁ L (arg (1 + n + σ + δ))
      rw [hv₁, hv₂]
      exact clow_good_rem hP mk c hc D₁ hD₁c (D := b₀) (m := e j) (by have := he j; omega)
        (by have := he j; omega) (by linarith [mk.ε_pos]) hy hqy hbad v₁ v₂ Δ₁ Δ₂ e₁ e₂
        (fun i => by have := hA₁ j i; linarith) hph₁ (fun i => by have := hA₂ j i; linarith) hph₂
        (hpair j Δ₁ Δ₂ hΔ₁ hΔ₂)
  have key := clow_cent_stable_count hP mk (D := b₀) (fun j => by have := he j; omega) P G s
    hNg hT hδr ω γ hres hgrid
    (fun n : ℕ => (clowCentWords c ε N τ (arg (1 + n + σ)), clocRem β c D₁ L (arg (1 + n + σ))))
    (fun n : ℕ => (clowCentWords c ε N τ (arg (1 + n + σ + δ)),
      clocRem β c D₁ L (arg (1 + n + σ + δ)))) hread
  convert key using 4
  ext n
  simp only [Finset.mem_filter, ne_eq, Prod.mk.injEq]

end GelfondSarnak.PisotNumeration
