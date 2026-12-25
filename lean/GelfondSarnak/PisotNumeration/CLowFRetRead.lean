import GelfondSarnak.PisotNumeration.CLowFHaar
import GelfondSarnak.PisotNumeration.CLowFOrdStab
import GelfondSarnak.PisotNumeration.CTorWindow
import GelfondSarnak.PisotNumeration.CCubeKExist
import GelfondSarnak.PisotNumeration.CCubeSquare

/-!
# Reading the retained window at height `R`

Paper, c:pisot-lower-elimination (proof): the retained window `[K, K+W)` of `v/c` is the word
after `W` places of a coding of depth `2W` of the point at height `R = K + 2W`; by
`c:window-reading` (a) it is the same word for all points near a point off the exceptional set,
and there it is the canonical digit sum `ccubeZs W` of `c:cube`.

* `clowF_ccubeProd_S`: the cube product as a product over subsets;
* `clowF_dist_proj`: `dist(p + π z, p) ≤ |z|` coordinatewise;
* `clowF_window_read`: off the exceptional set the window and `ccubeZs` agree near the point;
* `clowF_ret_word`: the retained window word of an integer argument as a coding word at `R`;
* `clowF_affine_point`: the point at height `R` of `v(1 + n + σ)` as flow point plus offset plus
  direction plus an `N^{-5}` error.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The cube product as a product over the subsets of the directions. -/
theorem clowF_ccubeProd_S {a r : ℕ} (Z : CTorV β → ℤ) (θ : Fin r → ℝ) (c : Fin r → CTorV β)
    (y : Fin a → CTorV β) (x : CTorV β) :
    ccubeProd Z θ c y x = ∏ S : Finset (Fin a),
      ccubeConj S.card (∏ j, eR (θ j * (Z (x + ∑ i ∈ S, y i + c j) : ℝ))) := by
  unfold ccubeProd
  rw [← Equiv.prod_comp (clowFBoolEquiv a)]
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hw : ccubeWeight ω = ((clowFBoolEquiv a) ω).card := rfl
  rw [hw]
  congr 1
  unfold ccubeF
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 4
  unfold ccubeVertex
  congr 1
  simp only [clowFBoolEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_filter]

theorem clowF_dist_proj (p : CTorV β) (z : Fin (dimP β) → ℝ) (i : Fin (dimP β)) :
    dist ((p + ctorProj z) i) (p i) ≤ |z i| := by
  rw [dist_eq_norm, Pi.add_apply, add_sub_cancel_left]
  simp only [ctorProj]
  rw [UnitAddCircle.norm_eq]
  have h0 := round_le (z i) 0
  simpa using h0

/-- The projection as an additive homomorphism. -/
def clowFProjHom : (Fin (dimP β) → ℝ) →+ CTorV β where
  toFun := ctorProj
  map_zero' := ctorProj_zero
  map_add' := ctorProj_add

theorem clowF_proj_sum {ι : Type} (S : Finset ι) (f : ι → Fin (dimP β) → ℝ) :
    ∑ i ∈ S, ctorProj (f i) = ctorProj (∑ i ∈ S, f i) :=
  (map_sum (clowFProjHom (β := β)) f S).symm

/-- Paper: c:window-reading (a), in the form used for the retained cube: off the exceptional
set `E`, all codings of depth `2W` of all points within `s` have the same window `w`, and
`ccubeZs W` is its digit sum there. -/
theorem clowF_window_read (hP : IsPisot β) {W : ℕ} {E : Set (CTorV β)} {s : ℝ}
    (hEw : ∀ q ∉ E, ∃ w : List ℕ, ∀ q' : CTorV β, (∀ i, dist (q' i) (q i) ≤ s) →
      ∀ κ : CTorCoding β q' (2 * W), κ.word.drop W = w)
    {q₀ : CTorV β} (hq₀ : q₀ ∉ E) :
    ∃ w : List ℕ, (∀ z : Fin (dimP β) → ℝ, (∀ i, |z i| ≤ s) →
        ccubeZs W (q₀ + ctorProj z) = ((w.sum : ℕ) : ℤ)) ∧
      ∀ z : Fin (dimP β) → ℝ, (∀ i, |z i| ≤ s) →
        ∀ κ : CTorCoding β (q₀ + ctorProj z) (2 * W), κ.word.drop W = w := by
  obtain ⟨w, hw⟩ := hEw q₀ hq₀
  have hnear : ∀ z : Fin (dimP β) → ℝ, (∀ i, |z i| ≤ s) →
      ∀ κ : CTorCoding β (q₀ + ctorProj z) (2 * W), κ.word.drop W = w :=
    fun z hz κ => hw _ (fun i => (clowF_dist_proj q₀ z i).trans (hz i)) κ
  refine ⟨w, fun z hz => ?_, hnear⟩
  obtain ⟨l, hl⟩ := ccubeK_codings_exist hP (2 * W) (q₀ + ctorProj z)
  obtain ⟨κ, hκ⟩ := hl
  rw [ccubeZs_eq_of_agree κ fun l' hl' => ?_, hnear z hz κ]
  obtain ⟨κ', rfl⟩ := hl'
  rw [hnear z hz κ', hnear z hz κ]

/-- The retained window `[K, K+W)` of an integer argument is the word after `W` places of a
coding of depth `2W` of its point at height `R = K + 2W`. -/
theorem clowF_ret_word (hP : IsPisot β) {c : ℝ} (hc : 0 < c) (ε N : ℝ) (m : ℕ) :
    ∃ κ : CTorCoding β (ctorProj (csampPt β c (csampR β ε N) m)) (2 * csampW β ε N),
      κ.word.drop (csampW β ε N) =
        clocWord β (m / c) (csampK β ε N + csampW β ε N) (csampW β ε N) := by
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, csampK β ε N = csampW β ε N * m₁ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ := clow_ord_word hP hc m (r := m₁ + 1) (W := csampW β ε N)
    (u₀ := csampW β ε N) (by omega)
  have hR : csampR β ε N = (m₁ + 1) * csampW β ε N + csampW β ε N := by
    unfold csampR; rw [hm₁]; ring
  have hKW : csampK β ε N + csampW β ε N = (m₁ + 1) * csampW β ε N := by rw [hm₁]; ring
  rw [hR, hKW, two_mul]
  exact ⟨κ, hκ⟩

theorem clowF_csampPt_add (c : ℝ) (b : ℕ) (z₁ z₂ : ℝ) :
    csampPt β c b (z₁ + z₂) = csampPt β c b z₁ + csampPt β c b z₂ := by
  unfold csampPt physPoint
  funext k
  simp only [Pi.add_apply]
  ring

/-- The point at height `b` of `v(1 + n + σ)` is the flow point of `v` relative to the base copy
plus the offset plus the direction, up to `N^{-5}`. -/
theorem clowF_affine_point (c : Fld β) {ε N : ℝ} {vel : Fin (dimP β - 1) → ℝ} {arg : ℤ → ℝ}
    (haff : CLocAffine c ε N vel arg) {b : ℕ} (hb : b ≤ csampM0 β ε N) (z₀ : ℝ) (n : ℕ)
    {a : ℕ} (δ : Fin a → ℤ) (S : Finset (Fin a))
    (hs : |((1 + n + ∑ i ∈ S, δ i : ℤ) : ℝ)| ≤ 3 * (csampT β ε N : ℝ)) :
    ∃ ν : Fin (dimP β) → ℝ, (∀ m, |ν m| ≤ N ^ (-5 : ℝ)) ∧
      ctorProj (csampPt β (c : ℝ) b (arg (1 + n + ∑ i ∈ S, δ i))) =
        ctorProj (fun i => (csampPt β (c : ℝ) b z₀ + csampWv β c (csampM0 β ε N) b vel) i +
            n * csampWv β c (csampM0 β ε N) b vel i) +
          ∑ i ∈ S, ctorProj (((δ i : ℤ) : ℝ) • csampWv β c (csampM0 β ε N) b vel) +
          ctorProj (csampPt β (c : ℝ) b (arg 0 - z₀)) + ctorProj ν := by
  obtain ⟨ν, hν, hrep⟩ := clow_affine_rep c haff hs hb
  refine ⟨ν, hν, ?_⟩
  rw [hrep, clowF_proj_sum, ← ctorProj_add, ← ctorProj_add, ← ctorProj_add, ← ctorProj_add]
  congr 1
  have hsplit : csampPt β (c : ℝ) b (arg 0) =
      csampPt β (c : ℝ) b z₀ + csampPt β (c : ℝ) b (arg 0 - z₀) := by
    rw [← clowF_csampPt_add, add_sub_cancel]
  funext m
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsplit]
  simp only [Pi.add_apply]
  push_cast
  rw [add_mul, Finset.sum_mul]
  ring

end GelfondSarnak.PisotNumeration
