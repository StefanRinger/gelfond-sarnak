import GelfondSarnak.Pisot.TableFun

/-!
# Grid count of the boundary set (Appendix E, Lemma `d:low-boundary`)

The table function is locally constant away from the set `Bad` of points that lie near a box
boundary in some coordinate, or whose chart remainder at a passed trial lies near one of finitely
many cuts (`tableFun_locally_const`). The grid points near `Bad` are few: near a box boundary by
the annulus count in that coordinate, near a cut by the slab count in the coordinate `k = 0` of
the trial, where the remainder has slope `−β^{J₀}D₀` (`card_chartRem_near_le`); the union bound
gives `e2_grid_le`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem dimP_pos : 0 < dimP β := by
  rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)

theorem boxTest_mono {D : ℕ} {P : Fin (dimP β) → ℝ} {ε ε' : ℝ} (h : ε ≤ ε')
    {y : Fin (dimP β) → ℝ} (hy : boxTest D P ε y) : boxTest D P ε' y := fun k =>
  lt_of_lt_of_le (hy k) h

/-- Slab count: on a line in the coordinate `k = 0`, at most `(D + 5)(4δβ^{−J₀}G + 1)` grid
points have chart remainder within `δ` of `q`. -/
theorem card_chartRem_near_le (hβ : 1 < β) {D : ℕ} (hD : 0 < D) (P : Fin (dimP β) → ℝ) (J₀ : ℕ)
    (t : ℝ) (y : Fin (dimP β) → ℝ) (q : ℝ) {δ : ℝ} (hδ : 0 < δ) {G : ℕ} (hG : 0 < G) :
    (((univ : Finset (Fin G)).filter fun g : Fin G =>
      |chartRem β D P J₀ t (Function.update y ⟨0, dimP_pos⟩ (((g : ℕ) : ℝ) / G)) - q| ≤ δ).card
        : ℝ) ≤ (D + 5) * (2 * (2 * δ / β ^ J₀) * G + 1) := by
  classical
  have hβ0 : 0 < β := by linarith
  have hpJ : 0 < β ^ J₀ := pow_pos hβ0 _
  set k0 : Fin (dimP β) := ⟨0, dimP_pos⟩
  -- the rest of the remainder, independent of the coordinate `k0`
  set Supplements : ℝ := ∑ k ∈ (univ : Finset (Fin (dimP β))).erase k0,
    ((D : ℝ) * y k - (boxVec D P y k : ℝ)) * β ^ (k : ℕ) with hRest
  set α : ℝ := -q / β ^ J₀ - Supplements - t with hα
  have hsub : ((univ : Finset (Fin G)).filter fun g : Fin G =>
      |chartRem β D P J₀ t (Function.update y k0 (((g : ℕ) : ℝ) / G)) - q| ≤ δ) ⊆
      (univ : Finset (Fin G)).filter fun g : Fin G =>
        dZ ((D : ℝ) * ((g : ℕ) : ℝ) / G - α) < 2 * δ / β ^ J₀ := by
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    set y' := Function.update y k0 (((g : ℕ) : ℝ) / G)
    have hphys : phys β (fun k => (D : ℝ) * y' k - (boxVec D P y' k : ℝ)) =
        ((D : ℝ) * (((g : ℕ) : ℝ) / G) - (boxVec D P y' k0 : ℝ)) + Supplements := by
      unfold phys
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      congr 1
      · simp [y', k0]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ k0 := Finset.ne_of_mem_erase hk
        simp only [y', boxVec, Function.update_of_ne hk0]
    have h1 := hg.2
    unfold chartRem at h1
    rw [hphys] at h1
    -- `|β^{J₀}(w − α')| ≤ δ` with `w = D s − round(D s − P₀)`
    have h2 : |(D : ℝ) * (((g : ℕ) : ℝ) / G) - (boxVec D P y' k0 : ℝ) - α| ≤ δ / β ^ J₀ := by
      rw [le_div_iff₀ hpJ]
      have : (D : ℝ) * (((g : ℕ) : ℝ) / G) - (boxVec D P y' k0 : ℝ) - α =
          -((-(β ^ J₀ * ((D : ℝ) * (((g : ℕ) : ℝ) / G) - (boxVec D P y' k0 : ℝ) + Supplements + t))) - q)
            / β ^ J₀ := by
        rw [hα]; field_simp; ring
      rw [this, abs_div, abs_neg, abs_of_pos hpJ, div_mul_cancel₀ _ hpJ.ne']
      exact h1
    refine lt_of_le_of_lt (dZ_le _ (boxVec D P y' k0)) ?_
    rw [show (D : ℝ) * ((g : ℕ) : ℝ) / G - α - (boxVec D P y' k0 : ℝ) =
      (D : ℝ) * (((g : ℕ) : ℝ) / G) - (boxVec D P y' k0 : ℝ) - α by ring]
    refine lt_of_le_of_lt h2 ?_
    rw [div_lt_div_iff_of_pos_right hpJ]
    linarith
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
  exact card_near_scaled_le hG hD α (by positivity)

/-- The boundary set of the table function: a coordinate near a box boundary, or a passed trial
whose chart remainder is within `δ` of one of the cuts `Cs i`. -/
def e2Bad (D : ℕ) (P : Fin (dimP β) → ℝ) (ε : ℝ) (J₀ : ℕ) (t : ℝ) {T : ℕ}
    (Cs : Fin T → Finset ℝ) (ρ δ : ℝ) (Y : Fin T × Fin (dimP β) → ℝ) : Prop :=
  (∃ i k, |dZ ((D : ℝ) * Y (i, k) - P k) - ε| < D * ρ) ∨
    ∃ i, boxTest D P ε (fun k => Y (i, k)) ∧
      ∃ q ∈ Cs i, |chartRem β D P J₀ t (fun k => Y (i, k)) - q| ≤ δ

theorem row_gridPt_update {T G : ℕ} (c : Fin T × Fin (dimP β) → Fin G) (i : Fin T)
    (k0 : Fin (dimP β)) (g : Fin G) :
    (fun k => gridPt G (Function.update c (i, k0) g) (i, k)) =
      Function.update (fun k => gridPt G c (i, k)) k0 (((g : ℕ) : ℝ) / G) := by
  funext k
  by_cases hk : k = k0
  · subst hk; simp [gridPt]
  · have hne : (i, k) ≠ (i, k0) := fun h => hk (Prod.mk.inj h).2
    simp [gridPt, Function.update_of_ne hne, Function.update_of_ne hk]

open Classical in
/-- Paper, Appendix E, Lemma `d:low-boundary` (grid count): the grid points within `ρ` of the
boundary set are at most `G^{|X|−1}` times a bound that is `O(ρG + 1)`. -/
theorem e2_grid_le (hβ : 1 < β) {D : ℕ} (hD : 0 < D) (P : Fin (dimP β) → ℝ) {ε : ℝ}
    (hε : ε ≤ 1 / 8) (J₀ : ℕ) (t : ℝ) {T : ℕ} (Cs : Fin T → Finset ℝ) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hDρ : (D : ℝ) * ρ ≤ 1 / 8) (hδ : 0 < δ) {G : ℕ} (hG : 0 < G) :
    (((univ : Finset (Fin T × Fin (dimP β) → Fin G)).filter fun c =>
      ∃ e ∈ {Y | e2Bad D P ε J₀ t Cs ρ δ Y}, Near ρ e (gridPt G c)).card : ℝ) ≤
      (G : ℝ) ^ (Fintype.card (Fin T × Fin (dimP β)) - 1) *
        ((Fintype.card (Fin T × Fin (dimP β)) : ℝ) * (2 * ((D + 5) * (2 * (2 * (D * ρ)) * G + 1)))
          + ∑ i, ((Cs i).card : ℝ) * ((D + 5) * (2 * (2 * (δ + β ^ J₀ * ((D : ℝ) * ρ *
            ∑ k : Fin (dimP β), β ^ (k : ℕ))) / β ^ J₀) * G + 1))) := by
  have hβ0 : 0 < β := by linarith
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  set X := Fin T × Fin (dimP β)
  set k0 : Fin (dimP β) := ⟨0, dimP_pos⟩
  set Lip : ℝ := β ^ J₀ * ((D : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ)) with hLip
  set A : X → Finset (X → Fin G) := fun x => (univ : Finset (X → Fin G)).filter fun c =>
    |dZ ((D : ℝ) * (((c x : ℕ) : ℝ) / G) - P x.2) - ε| < 2 * (D * ρ) with hA
  set B : (Σ _ : Fin T, ℝ) → Finset (X → Fin G) := fun p =>
    (univ : Finset (X → Fin G)).filter fun c =>
      |chartRem β D P J₀ t (fun k => gridPt G c (p.1, k)) - p.2| ≤ δ + Lip with hB
  have hsub : ((univ : Finset (X → Fin G)).filter fun c =>
      ∃ e ∈ {Y | e2Bad D P ε J₀ t Cs ρ δ Y}, Near ρ e (gridPt G c)) ⊆
      (univ.biUnion A) ∪ ((univ.sigma Cs).biUnion B) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨-, e, he, hnear⟩ := hc
    rcases he with ⟨i, k, hik⟩ | ⟨i, hbox, q, hq, hrq⟩
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨(i, k), Finset.mem_univ _, ?_⟩)
      rw [hA, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := abs_dZ_sub_dZ_le ((D : ℝ) * (((c (i, k) : ℕ) : ℝ) / G) - P k)
        ((D : ℝ) * e (i, k) - P k)
      rw [show (D : ℝ) * (((c (i, k) : ℕ) : ℝ) / G) - P k - ((D : ℝ) * e (i, k) - P k) =
        (D : ℝ) * (((c (i, k) : ℕ) : ℝ) / G - e (i, k)) by ring] at h1
      have h2 := dZ_natMul_le D (((c (i, k) : ℕ) : ℝ) / G - e (i, k))
      have h3 := hnear (i, k)
      rw [dZ_sub_comm] at h3
      have h4 := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < D by exact_mod_cast hD)
      have h5 := abs_sub_le (dZ ((D : ℝ) * (((c (i, k) : ℕ) : ℝ) / G) - P k))
        (dZ ((D : ℝ) * e (i, k) - P k)) ε
      simp only [gridPt] at h4
      linarith
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨i, q⟩,
        Finset.mem_sigma.2 ⟨Finset.mem_univ _, hq⟩, ?_⟩)
      rw [hB, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hnear_i : ∀ k, dZ (gridPt G c (i, k) - e (i, k)) < ρ := fun k => by
        rw [dZ_sub_comm]; exact hnear (i, k)
      have hbox' : boxTest D P (1 / 4) (fun k => gridPt G c (i, k)) := by
        intro k
        have h1 := abs_dZ_sub_dZ_le ((D : ℝ) * gridPt G c (i, k) - P k) ((D : ℝ) * e (i, k) - P k)
        rw [show (D : ℝ) * gridPt G c (i, k) - P k - ((D : ℝ) * e (i, k) - P k) =
          (D : ℝ) * (gridPt G c (i, k) - e (i, k)) by ring] at h1
        have h2 := dZ_natMul_le D (gridPt G c (i, k) - e (i, k))
        have h4 := mul_lt_mul_of_pos_left (hnear_i k) (show (0 : ℝ) < D by exact_mod_cast hD)
        have h6 := hbox k
        rw [abs_le] at h1
        linarith
      have hsh := abs_chartRem_shift_le hβ (show (1 : ℝ) / 4 ≤ 1 / 4 from le_rfl)
        (by linarith) J₀ t (boxTest_mono (by linarith) hbox) hbox' hnear_i
      have := abs_sub_le (chartRem β D P J₀ t (fun k => gridPt G c (i, k)))
        (chartRem β D P J₀ t (fun k => e (i, k))) q
      linarith
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hA1 := Finset.card_biUnion_le (s := (univ : Finset X)) (t := A)
  have hB1 := Finset.card_biUnion_le (s := univ.sigma Cs) (t := B)
  have hAx : ∀ x : X, ((A x).card : ℝ) ≤ (G : ℝ) ^ (Fintype.card X - 1) *
      (2 * ((D + 5) * (2 * (2 * (D * ρ)) * G + 1))) := by
    intro x
    refine card_filter_le_fiber x _ (by positivity) fun c => ?_
    have e1 : ((univ : Finset (Fin G)).filter fun g : Fin G =>
        |dZ ((D : ℝ) * ((((Function.update c x g) x : ℕ) : ℝ) / G) - P x.2) - ε| <
          2 * (D * ρ)) = (univ : Finset (Fin G)).filter fun g : Fin G =>
        |dZ ((D : ℝ) * ((g : ℕ) : ℝ) / G - P x.2) - ε| < 2 * (D * ρ) := by
      refine Finset.filter_congr fun g _ => ?_
      rw [Function.update_self, mul_div_assoc]
    rw [e1]
    exact card_annulus_le hG hD (P x.2) ε (by positivity)
  have hBp : ∀ p : (Σ _ : Fin T, ℝ), ((B p).card : ℝ) ≤ (G : ℝ) ^ (Fintype.card X - 1) *
      ((D + 5) * (2 * (2 * (δ + Lip) / β ^ J₀) * G + 1)) := by
    intro p
    have hLip0 : 0 ≤ Lip := by positivity
    refine card_filter_le_fiber (p.1, k0) _ (by positivity) fun c => ?_
    have e1 : ((univ : Finset (Fin G)).filter fun g : Fin G =>
        |chartRem β D P J₀ t (fun k => gridPt G (Function.update c (p.1, k0) g) (p.1, k)) - p.2|
          ≤ δ + Lip) = (univ : Finset (Fin G)).filter fun g : Fin G =>
        |chartRem β D P J₀ t (Function.update (fun k => gridPt G c (p.1, k)) k0
          (((g : ℕ) : ℝ) / G)) - p.2| ≤ δ + Lip := by
      refine Finset.filter_congr fun g _ => ?_
      rw [row_gridPt_update]
    rw [e1]
    exact card_chartRem_near_le hβ hD P J₀ t _ p.2 (by positivity) hG
  have hsumA : (∑ x ∈ (univ : Finset X), ((A x).card : ℝ)) ≤
      (Fintype.card X : ℝ) * ((G : ℝ) ^ (Fintype.card X - 1) *
        (2 * ((D + 5) * (2 * (2 * (D * ρ)) * G + 1)))) := by
    refine (Finset.sum_le_sum fun x _ => hAx x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsumB : (∑ p ∈ univ.sigma Cs, ((B p).card : ℝ)) ≤
      ∑ i, ((Cs i).card : ℝ) * ((G : ℝ) ^ (Fintype.card X - 1) *
        ((D + 5) * (2 * (2 * (δ + Lip) / β ^ J₀) * G + 1))) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Finset.sum_le_sum fun q _ => hBp ⟨i, q⟩).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hA1' : (((univ : Finset X).biUnion A).card : ℝ) ≤ ∑ x ∈ (univ : Finset X), ((A x).card : ℝ) := by
    exact_mod_cast hA1
  have hB1' : (((univ.sigma Cs).biUnion B).card : ℝ) ≤ ∑ p ∈ univ.sigma Cs, ((B p).card : ℝ) := by
    exact_mod_cast hB1
  have hcard' : (((univ : Finset (X → Fin G)).filter fun c =>
      ∃ e ∈ {Y | e2Bad D P ε J₀ t Cs ρ δ Y}, Near ρ e (gridPt G c)).card : ℝ) ≤
      (((univ : Finset X).biUnion A).card : ℝ) + (((univ.sigma Cs).biUnion B).card : ℝ) := by
    exact_mod_cast hcard
  have hfin : ∑ i, ((Cs i).card : ℝ) * ((G : ℝ) ^ (Fintype.card X - 1) *
      ((D + 5) * (2 * (2 * (δ + Lip) / β ^ J₀) * G + 1))) = (G : ℝ) ^ (Fintype.card X - 1) *
      ∑ i, ((Cs i).card : ℝ) * ((D + 5) * (2 * (2 * (δ + Lip) / β ^ J₀) * G + 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [mul_add]
  nlinarith [hfin]

end

end GelfondSarnak.Pisot
