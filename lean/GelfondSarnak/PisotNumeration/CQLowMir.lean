import GelfondSarnak.PisotNumeration.CQLowSlots
import GelfondSarnak.PisotNumeration.CQLocMir
import GelfondSarnak.PisotNumeration.CLowFOrdStab
import GelfondSarnak.PisotNumeration.CLowCentRead

/-!
# Paired lower elimination: stability of a mirror word along the reflected flow

Paper, proof of Proposition `c:quadratic-local`, paragraph "Mirror words": the mirror word of
`[h − W, h)` is read, after `u_0` places, from a coding of depth `u_0 + W` of the point
`Φ_h p_{h+u_0}(v)`, `n_0 = 2u_0 + W + 1`. The images of paired draws differ by `O(Q^{-6/5})`
physically and by `O(Q^{-1/20})` in the conjugate coordinate, and the individual slope tests
through `Q^{200d}` cover the resonant rows through `Q^{190d}`.

For the discarded window `[rW − W, rW)` the mirror word (digits on `[1 − rW, 1 − rW + W)`) is the
word after `u_0` places of a coding of depth `u_0 + W` of the point
`T p_{rW+u_0}(v)`, `T = T_{e,n} = (−1)^{e+n} M^{−n} 𝓡` (the paper's `Φ_h`) with `e = rW − 1 − (u_0 + W)`,
`n = 2u_0 + W + 1` (`CQuadData.cqlowTm`, `CQuadData.cqlow_mir_word`, from
`CQuadData.cqloc_T_point`). Along the affine arguments the point at height `rW + u_0` moves on
the linear flow of `c:pisot-affine`; its image under `T` moves on the reflected linear flow
`t ↦ T γ + t T θ`, whose resonances are the individual rows `k T` at height `rW + u_0`
(`CQuadData.cqlow_dotR_act`).

* `CQuadData.cqlow_coord_le`: coordinates from the physical and the conjugate coordinates;
* `CQuadData.cqlow_mir_stable`: the analogue of `clow_ord_stable` for the mirror word.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory Matrix Finset

namespace CQuadData

variable (q : CQuadData)

/-- Coordinates from the physical and the conjugate coordinate: `|l_i| ≤ (β|l'| + |l|)/(β − γ)`. -/
theorem cqlow_coord_le (h : q.σ = -1) (l : Fin (dimP q.β) → ℝ) (i : Fin (dimP q.β)) :
    |l i| ≤ (q.β * |cqnC q l| + |phys q.β l|) / (q.β - q.γ) := by
  have hb := q.one_lt
  have hb0 := q.beta_pos
  have hbg := q.cqloc_beta_sub_gamma h
  obtain ⟨-, -, -, hg1, hg0⟩ := q.neg_range h
  have hga : |q.γ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hu0 : l (cqnI0 q) = (q.β * cqnC q l - q.γ * phys q.β l) / (q.β - q.γ) := by
    rw [cqn_phys]; unfold cqnC; field_simp; ring
  have hu1 : l (cqnI1 q) = (phys q.β l - cqnC q l) / (q.β - q.γ) := by
    rw [cqn_phys]; unfold cqnC; field_simp; ring
  rw [le_div_iff₀ hbg]
  have hc0 := abs_nonneg (cqnC q l)
  have hp0 := abs_nonneg (phys q.β l)
  rcases cqn_cases q i with rfl | rfl
  · rw [hu0, abs_div, abs_of_pos hbg, div_mul_cancel₀ _ hbg.ne']
    calc |q.β * cqnC q l - q.γ * phys q.β l| ≤ q.β * |cqnC q l| + |q.γ| * |phys q.β l| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos hb0]
      _ ≤ q.β * |cqnC q l| + 1 * |phys q.β l| := by gcongr
      _ = _ := by ring
  · rw [hu1, abs_div, abs_of_pos hbg, div_mul_cancel₀ _ hbg.ne']
    calc |phys q.β l - cqnC q l| ≤ |phys q.β l| + |cqnC q l| := abs_sub _ _
      _ ≤ q.β * |cqnC q l| + |phys q.β l| := by nlinarith

/-- The mirror map of the discarded window `r` at the reading height `rW + u_0`:
`T_{e,n}` with `e = rW − 1 − (u_0 + W)`, `n = 2u_0 + W + 1`. -/
def cqlowTm (r W u₀ : ℕ) : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ :=
  q.cqlocT (r * W - 1 - (u₀ + W)) (2 * u₀ + W + 1)

theorem cqlow_dotR_act (M : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ)
    (k : Fin (dimP q.β) → ℤ) (θ : Fin (dimP q.β) → ℝ) :
    dotR k (cqnAct q M θ) = dotR (k ᵥ* M) θ := by
  unfold dotR cqnAct
  simp only [mulVec, dotProduct, vecMul, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cqlow_vecMul_ne_zero {M : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ} (hM : M.det ≠ 0)
    {k : Fin (dimP q.β) → ℤ} (hk : k ≠ 0) : k ᵥ* M ≠ 0 := by
  intro h0
  apply hk
  have h1 : (k ᵥ* M) ᵥ* M.adjugate = M.det • k := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [h0, Matrix.zero_vecMul] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left hM

theorem cqlow_T_entry (h : q.σ = -1) (e n : ℕ) (i j : Fin (dimP q.β)) :
    |((q.cqlocT e n i j : ℤ) : ℝ)| ≤ q.cqlocLip * q.β ^ n := by
  have hδ : ∀ k, |(Pi.single j (1 : ℝ) : Fin (dimP q.β) → ℝ) k| ≤ 1 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have h1 := q.cqloc_T_lip h e n hδ i
  have h2 : cqnAct q (q.cqlocT e n) (Pi.single j 1) i = ((q.cqlocT e n i j : ℤ) : ℝ) := by
    unfold cqnAct
    rw [Matrix.mulVec_single]
    simp
  rw [h2, mul_one] at h1
  exact h1

theorem cqlow_vecMul_le (M : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ) {C K : ℝ}
    (hM : ∀ i j, |((M i j : ℤ) : ℝ)| ≤ C) (k : Fin (dimP q.β) → ℤ)
    (hk : ∀ i, |((k i : ℤ) : ℝ)| ≤ K) (j : Fin (dimP q.β)) :
    |(((k ᵥ* M) j : ℤ) : ℝ)| ≤ dimP q.β * (K * C) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hk (cqnI0 q))
  simp only [vecMul, dotProduct, Int.cast_sum, Int.cast_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |((k i : ℤ) : ℝ) * ((M i j : ℤ) : ℝ)| ≤ ∑ _i : Fin (dimP q.β), K * C := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hk i) (hM i j) (abs_nonneg _) hK
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The mirror word of the window `r` is the word after `u_0` places of a coding of depth
`u_0 + W` of the mirror image `T p_{rW+u_0}(v)`. -/
theorem cqlow_mir_word (h : q.σ = -1) (v : ℕ) {r W u₀ : ℕ} (hr : u₀ + W + 1 ≤ r * W) :
    ∃ κ : CTorCoding q.β (ctorEndo (q.cqlowTm r W u₀)
        (ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) (r * W + u₀) v))) (u₀ + W),
      κ.word.drop u₀ = cqlocMirWord q.β v r W := by
  have hb0 := q.beta_pos
  set e := r * W - 1 - (u₀ + W) with he
  set n := 2 * u₀ + W + 1 with hn
  have hen : e + n = r * W + u₀ := by omega
  have hpt : csampPt q.β ((1 : Fld q.β) : ℝ) (r * W + u₀) v =
      physPoint q.β (-((v : ℝ) / q.β ^ (e + n))) := by
    unfold csampPt
    rw [hen]
    simp [neg_div]
  have hT := q.cqloc_T_point h v e n
  set x : ℝ := (v : ℝ) * q.β ^ (r * W - 1) with hx
  have hx0 : 0 ≤ x := by positivity
  obtain ⟨κ, hκ, -⟩ := (ctor_code_statement q.isPisot).1 x hx0 (u₀ + W) (u₀ + W) le_rfl
  have hxe : x / q.β ^ (u₀ + W) = (v : ℝ) * q.β ^ e := by
    rw [hx, show r * W - 1 = e + (u₀ + W) by omega, pow_add]
    field_simp
  have hq : ctorProj (physPoint q.β (-(x / q.β ^ (u₀ + W)))) =
      ctorEndo (q.cqlowTm r W u₀) (ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) (r * W + u₀) v)) := by
    rw [hxe, hpt, ← hT]
    rfl
  obtain ⟨κ', -, hκ'⟩ := CTorCoding.castPt hq κ
  refine ⟨κ', ?_⟩
  rw [hκ', hκ, clow_word_drop x le_rfl (by omega), show u₀ + W - u₀ = W by omega]
  rfl

theorem cqlow_act_flow (M : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ)
    (γ θ : Fin (dimP q.β) → ℝ) (n : ℝ) :
    cqnAct q M (fun i => γ i + n * θ i) = fun i => cqnAct q M γ i + n * cqnAct q M θ i := by
  have : (fun i => γ i + n * θ i) = γ + n • θ := by
    funext i; simp [smul_eq_mul]
  rw [this]
  unfold cqnAct
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  funext i
  simp [smul_eq_mul]

/-- Paper, c:quadratic-local (proof): stability of the mirror word of the discarded window `r`
along the affine arguments, for a shift `δ` whose displacement `δ w_{rW+u_0} v ≡ z (mod ℤ²)` has
admissible mirror images. -/
theorem cqlow_mir_stable (h : q.σ = -1) (mk : CLowMarker q.β)
    {ε N : ℝ} {vel : Fin (dimP q.β - 1) → ℝ} {arg : ℤ → ℝ}
    (haff : CLocAffine (1 : Fld q.β) ε N vel arg)
    {r u₀ L : ℕ} (hr : u₀ + csampW q.β ε N + 1 ≤ r * csampW q.β ε N)
    (hlev : r * csampW q.β ε N + u₀ ≤ csampM0 q.β ε N)
    {e : Fin L → ℕ} (he : ∀ j, e j + mk.J₀ ≤ u₀)
    {Ng K : ℕ} (hNg : 0 < Ng) {δr : ℝ} (hδr : 0 < δr)
    (hres : ∀ k : Fin (dimP q.β) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      δr ≤ dZ (dotR k (cqnAct q (q.cqlowTm r (csampW q.β ε N) u₀)
        (csampWv q.β 1 (csampM0 q.β ε N) (r * csampW q.β ε N + u₀) vel))))
    {τ₁ τ₂ : ℝ}
    (hgrid : ∀ δ : Fin (dimP q.β) → ℝ, (∀ i, |δ i| < 1 / Ng) →
      (∀ j i, |(Amul^[e j] δ) i| ≤ mk.ε / 4) ∧
        q.β ^ (u₀ + csampW q.β ε N) * |phys q.β δ| ≤ τ₂ - τ₁)
    (σ δ : ℤ) (hσδ : |(σ : ℝ)| + |(δ : ℝ)| + 1 ≤ 2 * (csampT q.β ε N : ℝ))
    (z : Fin (dimP q.β) → ℝ) (kz : Fin (dimP q.β) → ℤ)
    (hz : ∀ m, (δ : ℝ) * csampWv q.β 1 (csampM0 q.β ε N) (r * csampW q.β ε N + u₀) vel m =
      z m + kz m)
    (hsmall : ∀ w : Fin (dimP q.β) → ℝ, w = 0 ∨ w = z → ∀ ν : Fin (dimP q.β) → ℝ,
      (∀ m, |ν m| ≤ N ^ (-5 : ℝ)) →
      (∀ j i, |(Amul^[e j] (cqnAct q (q.cqlowTm r (csampW q.β ε N) u₀) (w + ν))) i| <
          mk.ε / 4) ∧
        q.β ^ (u₀ + csampW q.β ε N) *
          |phys q.β (cqnAct q (q.cqlowTm r (csampW q.β ε N) u₀) (w + ν))| ≤ τ₁) :
    (((range (csampT q.β ε N)).filter (fun n : ℕ =>
        cqlocMirWord q.β (arg (1 + n + σ)) r (csampW q.β ε N) ≠
        cqlocMirWord q.β (arg (1 + n + σ + δ)) r (csampW q.β ε N))).card : ℝ) /
          csampT q.β ε N ≤
      (volume {x : CTorV q.β | ¬ clowGood mk (u₀ + csampW q.β ε N) e (mk.ε / 2) τ₂ x}).toReal +
        (Ng : ℝ) ^ dimP q.β * (18 * dimP q.β / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * dimP q.β) / (δr * csampT q.β ε N)) := by
  set W := csampW q.β ε N
  set T := csampT q.β ε N
  set M₀ := csampM0 q.β ε N
  set h' := r * W + u₀
  set Tm := q.cqlowTm r W u₀ with hTm
  set θ := csampWv q.β 1 M₀ h' vel with hθ
  set γ : Fin (dimP q.β) → ℝ := fun m =>
    csampPt q.β ((1 : Fld q.β) : ℝ) h' (arg 0) m + (1 + σ) * θ m with hγ
  have hT : 0 < T := by
    by_contra h0
    have : T = 0 := by omega
    have h1 : (T : ℝ) = 0 := by exact_mod_cast this
    rw [h1] at hσδ
    linarith [abs_nonneg (σ : ℝ), abs_nonneg (δ : ℝ)]
  refine clow_stable_count q.isPisot mk he (by omega) hNg hT hδr (cqnAct q Tm θ) (cqnAct q Tm γ)
    hres hgrid
    (fun n => cqlocMirWord q.β (arg (1 + n + σ)) r W)
    (fun n => cqlocMirWord q.β (arg (1 + n + σ + δ)) r W) ?_
  intro n hn b
  have hnT : (n : ℝ) < T := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  set t : ℤ := if b then 1 + n + σ else 1 + n + σ + δ with ht
  have htT : |(t : ℝ)| ≤ 3 * (T : ℝ) := by
    rw [abs_le]
    cases b <;> simp only [ht, ite_true, Bool.false_eq_true, ite_false] <;> push_cast <;>
      constructor <;> linarith [abs_nonneg (σ : ℝ), abs_nonneg (δ : ℝ), le_abs_self (σ : ℝ),
        neg_abs_le (σ : ℝ), le_abs_self (δ : ℝ), neg_abs_le (δ : ℝ)]
  obtain ⟨ν, hν, hrep⟩ := clow_affine_rep (1 : Fld q.β) haff htT (b := h') hlev
  obtain ⟨v, hv⟩ := (haff t htT).1
  set w : Fin (dimP q.β) → ℝ := if b then 0 else z with hw
  have hflow : ctorProj (fun m => csampPt q.β ((1 : Fld q.β) : ℝ) h' (arg 0) m + t * θ m) =
      ctorProj (fun i => γ i + n * θ i) + ctorProj w := by
    rw [← ctorProj_add]
    cases b
    · have : (fun m => csampPt q.β ((1 : Fld q.β) : ℝ) h' (arg 0) m + t * θ m) =
          ((fun i => γ i + n * θ i) + w) + fun m => (kz m : ℝ) := by
        funext m
        simp only [ht, hw, hγ, Pi.add_apply, Bool.false_eq_true, ite_false]
        have := hz m
        push_cast
        linarith
      rw [this, ctorProj_add_intVec]
    · congr 1
      funext m
      simp only [ht, hw, hγ, Pi.add_apply, ite_true, Pi.zero_apply]
      push_cast; ring
  obtain ⟨hA, hph⟩ := hsmall w (by cases b <;> simp [hw]) ν hν
  refine ⟨cqnAct q Tm (w + ν),
    ctorEndo Tm (ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) h' (arg t))), ?_, hA, hph, ?_⟩
  · rw [hrep, hflow, add_assoc, ← ctorProj_add, ← ctorProj_add, cqn_endo_proj, cqnAct,
      Matrix.mulVec_add, ctorProj_add, ← cqnAct, cqlow_act_flow]
    rfl
  · obtain ⟨κ, hκ⟩ := q.cqlow_mir_word h v (r := r) (W := W) (u₀ := u₀) hr
    obtain ⟨κ', -, hκ'⟩ := CTorCoding.castPt
      (q₂ := ctorEndo Tm (ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) h' (arg t))))
      (by rw [hv]) κ
    refine ⟨κ', ?_⟩
    rw [hκ', hκ, ← hv]
    cases b <;> simp [ht]

end CQuadData

end GelfondSarnak.PisotNumeration
