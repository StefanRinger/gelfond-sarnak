import GelfondSarnak.PisotNumeration.COstLCube

/-!
# Ostrowski local estimate: the differencing core

Paper, c:ostrowski-local (proof): one application of the `J`-fold van der Corput inequality
with the direction laws, followed by the Haar replacement of the base and the domination of the
increment laws, for unit-modulus discarded factors `U_j` and a retained factor `R` which agrees
with the flow function `t ↦ B_c(y₀ + t v)` at the cube vertices for most bases.

`costl_core` is the abstract form: the bad-edge proportion (`E₁`) and the replacement proportion
(`E₂`) are hypotheses, checked for the Ostrowski words in `COstLSlot`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory GelfondSarnak

variable {a : ℕ → ℕ} {A : ℕ}

lemma costl_real_mono_support {X : Type} [Fintype X] (p : FiniteLaw X) {f g : X → ℝ}
    (hfg : ∀ x, p.weight x ≠ 0 → f x ≤ g x) : p.real f ≤ p.real g := by
  unfold FiniteLaw.real
  refine sum_le_sum fun x _ => ?_
  by_cases hx : p.weight x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (hfg x hx) (p.nonneg x)

/-- The Haar replacement for one cube: the flow mean of the cube product is within
`n D + 2^J r (2 q_h) (2/n + D)` of `Ψ(z) = ‖∫ ∏_ξ 𝒞^{|ξ|} B_c(y + ξ·z) dy‖`. -/
lemma costl_cube_haar (hb : Bounded a A) {T : ℕ} (hT : 0 < T) {v D : ℝ} (hD : 0 ≤ D)
    (hdisc : ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      |(((Icc 1 T).filter (fun t : ℕ => Int.fract ((t : ℝ) * v - b) < ℓ)).card : ℝ) / T - ℓ| ≤
        D)
    (h : ℕ) {r J : ℕ} (θ c : Fin r → ℝ) (z : Fin J → ℝ) {n : ℕ} (hn : 0 < n) (y₀ : ℝ) :
    ‖cupMean T (fun t => costcCubeProd a h θ c z (y₀ + t * v))‖ ≤
      ‖∫ y in Set.Ico (0 : ℝ) 1, costcCubeProd a h θ c z y‖ +
        (n * D + 2 ^ J * r * (2 * q a h) * (2 / n + D)) := by
  classical
  set Br : Finset ℝ := ((univ : Finset (Fin J → Bool)) ×ˢ (univ : Finset (Fin r)) ×ˢ
    costlEnds a h).image (fun x => x.2.2 - (∑ l, if x.1 l then z l else 0) - c x.2.1) with hBr
  have hBrc : (Br.card : ℝ) ≤ 2 ^ J * r * (2 * q a h) := by
    have h1 := card_image_le (s := (univ : Finset (Fin J → Bool)) ×ˢ (univ : Finset (Fin r)) ×ˢ
      costlEnds a h) (f := fun x => x.2.2 - (∑ l, if x.1 l then z l else 0) - c x.2.1)
    rw [card_product, card_product, card_univ, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin] at h1
    have h2 := costl_ends_card (a := a) h
    have h3 : (Br.card : ℝ) ≤ (2 ^ J * (r * (costlEnds a h).card) : ℕ) := by exact_mod_cast h1
    calc (Br.card : ℝ) ≤ (2 ^ J * (r * (costlEnds a h).card) : ℕ) := h3
      _ ≤ (2 ^ J * (r * (2 * q a h)) : ℕ) := by gcongr
      _ = 2 ^ J * r * (2 * q a h) := by push_cast; ring
  have hconst : ∀ x x', x ≤ x' → costlNoEnd Br x x' →
      costcCubeProd a h θ c z x' = costcCubeProd a h θ c z x := by
    intro x x' hxx hno
    unfold costcCubeProd costcB
    refine prod_congr rfl fun ξ _ => ?_
    congr 1
    refine prod_congr rfl fun j _ => ?_
    have hc : cellIndex a h (x' + (∑ l, if ξ l then z l else 0) + c j) =
        cellIndex a h (x + (∑ l, if ξ l then z l else 0) + c j) := by
      refine costl_cell_const hb (by linarith) fun e he m hm => ?_
      have hmem : e - (∑ l, if ξ l then z l else 0) - c j ∈ Br :=
        mem_image.2 ⟨(ξ, j, e), mem_product.2 ⟨mem_univ _, mem_product.2 ⟨mem_univ _, he⟩⟩, rfl⟩
      exact hno _ hmem m ⟨by linarith [hm.1], by linarith [hm.2]⟩
    rw [costl_Z_of_cell hb hc]
  have hH := costl_haar_base hT hdisc (costcCubeProd a h θ c z)
    (fun y => (costk_cubeProd_norm h θ c z y).le)
    (fun y m => by
      unfold costcCubeProd
      refine prod_congr rfl fun ξ _ => ?_
      rw [show y + m + (∑ l, if ξ l then z l else 0) =
        (y + ∑ l, if ξ l then z l else 0) + m by ring, costl_B_add_int hb])
    (costl_cubeProd_meas hb h θ c z) Br hconst hn y₀
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc ‖cupMean T (fun t => costcCubeProd a h θ c z (y₀ + t * v))‖ ≤
      ‖∫ y in Set.Ico (0 : ℝ) 1, costcCubeProd a h θ c z y‖ +
        ‖cupMean T (fun t => costcCubeProd a h θ c z (y₀ + t * v)) -
          ∫ y in Set.Ico (0 : ℝ) 1, costcCubeProd a h θ c z y‖ := by
        rw [add_comm]; exact norm_le_norm_sub_add _ _
    _ ≤ _ := by
        refine add_le_add le_rfl (hH.trans ?_)
        gcongr

open Classical in
/-- Paper, c:ostrowski-local (proof): the differencing core. -/
lemma costl_core (hb : Bounded a A) {J T P r : ℕ} (hJ : 0 < J) (hT : 0 < T)
    (p : Fin J → FiniteLaw (Fin P)) (R : ℤ → ℂ) (hR : ∀ y, ‖R y‖ ≤ 1) (U : Fin J → ℤ → ℂ)
    (hU : ∀ j y, ‖U j y‖ = 1) (h : ℕ) (θ c : Fin r → ℝ) (y₀ v : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hdisc : ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      |(((Icc 1 T).filter (fun t : ℕ => Int.fract ((t : ℝ) * v - b) < ℓ)).card : ℝ) / T - ℓ| ≤
        D)
    {n : ℕ} (hn : 0 < n) (hJn : (J : ℝ) * (1 / n) ≤ 1) {B E₁ E₂ : ℝ} (hB : 0 ≤ B)
    (harc : ∀ (j : Fin J) (b : ℝ), ((p j).prod (p j)).real (fun pp =>
      if Int.fract (((drawDifference pp : ℤ) : ℝ) * v - b) < 1 / (n : ℝ) then 1 else 0) ≤ B)
    (hbad : ∀ w : Fin J → Fin P × Fin P,
      (FiniteLaw.independent (fun j => (p j).prod (p j))).weight w ≠ 0 →
      ∀ (j : Fin J) (ω : Finset (Fin J)), j ∉ ω →
        (T : ℝ)⁻¹ * ((range T).filter (fun m : ℕ =>
          U j (1 + (m : ℤ) + ∑ i ∈ ω, drawDifference (w i)) ≠
            U j (1 + (m : ℤ) + ∑ i ∈ ω, drawDifference (w i) + drawDifference (w j)))).card ≤
          E₁)
    (hrep : ∀ w : Fin J → Fin P × Fin P,
      (FiniteLaw.independent (fun j => (p j).prod (p j))).weight w ≠ 0 →
      ∀ ω : Finset (Fin J),
        (T : ℝ)⁻¹ * ((Icc 1 T).filter (fun m : ℕ =>
          R ((m : ℤ) + ∑ i ∈ ω, drawDifference (w i)) ≠
            costcB a h θ c (y₀ + (((m : ℤ) + ∑ i ∈ ω, drawDifference (w i) : ℤ) : ℝ) * v))).card
          ≤ E₂) :
    ‖cupMean T (fun t => R t * ∏ j, U j t)‖ ^ (2 ^ J) ≤
      (B * n) ^ J * costcCubeA a h θ c J + 2 * (2 ^ J * r * (2 * q a h) * (J * (1 / n))) +
        (n * D + 2 ^ J * r * (2 * q a h) * (2 / n + D)) + 2 * (2 ^ J * E₂) +
          2 * (J * (2 ^ J * E₁)) + vdError J P T := by
  set law := FiniteLaw.independent (fun j => (p j).prod (p j)) with hlaw
  set bb : (Fin J → Fin P × Fin P) → Fin J → ℤ := fun w j => drawDifference (w j) with hbb
  set Ψ : (Fin J → ℝ) → ℝ := fun z => ‖∫ y in Set.Ico (0 : ℝ) 1, costcCubeProd a h θ c z y‖
    with hΨ
  set G' : ℤ → ℂ := fun τ => costcB a h θ c (y₀ + τ * v) with hG'
  have hG'1 : ∀ τ, ‖G' τ‖ ≤ 1 := fun τ => by
    simp only [hG', costcB]
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by rw [ccube_norm_eR]
  have hvdc := clow_vdc hJ hT p R hR U hU (fun b y => CLocEdgeGood U b y) (fun b y hy => hy)
  -- the first term
  have h1 : law.real (fun w => ‖intervalMean 1 T (complexCube R (bb w))‖) ≤
      law.real (fun w => Ψ (fun l => (bb w l : ℝ) * v)) +
        ((n * D + 2 ^ J * r * (2 * q a h) * (2 / n + D)) + 2 * (2 ^ J * E₂)) := by
    rw [← FiniteLaw.real_const law ((n * D + 2 ^ J * r * (2 * q a h) * (2 / n + D)) +
      2 * (2 ^ J * E₂)), ← FiniteLaw.real_add]
    refine costl_real_mono_support law fun w hw => ?_
    rw [← clow_cupMean_eq]
    have hrepl := costl_cubeMean_replace (T := T) R G' hR hG'1 (bb w)
    have hcube : cupMean T (complexCube G' (bb w)) =
        cupMean T (fun t => costcCubeProd a h θ c (fun l => (bb w l : ℝ) * v) (y₀ + t * v)) := by
      unfold cupMean
      congr 1
      refine sum_congr rfl fun t _ => ?_
      exact costl_cube_eq h θ c (bb w) y₀ v t
    have hhaar := costl_cube_haar hb hT hD hdisc h θ c (fun l => (bb w l : ℝ) * v) hn y₀
    rw [hcube] at hrepl
    have hE : 2 * ∑ ω : Finset (Fin J), (T : ℝ)⁻¹ * ((Icc 1 T).filter (fun m : ℕ =>
        R ((m : ℤ) + ∑ i ∈ ω, bb w i) ≠ G' ((m : ℤ) + ∑ i ∈ ω, bb w i))).card ≤
          2 * (2 ^ J * E₂) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc ∑ ω : Finset (Fin J), (T : ℝ)⁻¹ * ((Icc 1 T).filter (fun m : ℕ =>
          R ((m : ℤ) + ∑ i ∈ ω, bb w i) ≠ G' ((m : ℤ) + ∑ i ∈ ω, bb w i))).card ≤
            ∑ _ω : Finset (Fin J), E₂ := sum_le_sum fun ω _ => hrep w hw ω
        _ = 2 ^ J * E₂ := by
          rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
    have := norm_le_norm_sub_add (cupMean T (complexCube R (bb w)))
      (cupMean T (fun t => costcCubeProd a h θ c (fun l => (bb w l : ℝ) * v) (y₀ + t * v)))
    simp only [hΨ]
    linarith
  -- the domination
  have h2 : law.real (fun w => Ψ (fun l => (bb w l : ℝ) * v)) ≤
      (B * n) ^ J * costcCubeA a h θ c J + 2 * (2 ^ J * r * (2 * q a h) * (J * (1 / n))) := by
    have hd := costl_dom p (fun _ => v) hn hB harc Ψ (costk_cubeInt_measurable hb h θ c)
      (fun z => norm_nonneg _) (fun z => costk_cubeInt_le h θ c z)
      (fun z => by simp only [hΨ, costl_cubeProd_fract hb])
      (fun z z' hzz => costl_cubeInt_lip hb h θ c hJn hzz)
    exact hd
  -- the bad edges
  have h3 : law.real (fun w => (T : ℝ)⁻¹ * ((range T).filter
      fun m : ℕ => ¬ CLocEdgeGood U (bb w) (1 + (m : ℤ))).card) ≤ J * (2 ^ J * E₁) := by
    refine costl_real_le_of_support law fun w hw => ?_
    have hsub : (range T).filter (fun m : ℕ => ¬ CLocEdgeGood U (bb w) (1 + (m : ℤ))) ⊆
        univ.biUnion fun j : Fin J => (univ.filter fun ω : Finset (Fin J) => j ∉ ω).biUnion
          fun ω => (range T).filter (fun m : ℕ =>
            U j (1 + (m : ℤ) + ∑ i ∈ ω, bb w i) ≠ U j (1 + (m : ℤ) + ∑ i ∈ ω, bb w i + bb w j)) := by
      intro m hm
      obtain ⟨hmr, hng⟩ := mem_filter.1 hm
      unfold CLocEdgeGood at hng
      push Not at hng
      obtain ⟨j, ω, hjω, hne⟩ := hng
      exact mem_biUnion.2 ⟨j, mem_univ _, mem_biUnion.2 ⟨ω, mem_filter.2 ⟨mem_univ _, hjω⟩,
        mem_filter.2 ⟨hmr, hne⟩⟩⟩
    have hcard := (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun j _ => card_biUnion_le))
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    calc (T : ℝ)⁻¹ * ((range T).filter
          fun m : ℕ => ¬ CLocEdgeGood U (bb w) (1 + (m : ℤ))).card ≤
        (T : ℝ)⁻¹ * ∑ j : Fin J, ∑ ω ∈ univ.filter (fun ω : Finset (Fin J) => j ∉ ω),
          (((range T).filter (fun m : ℕ => U j (1 + (m : ℤ) + ∑ i ∈ ω, bb w i) ≠
            U j (1 + (m : ℤ) + ∑ i ∈ ω, bb w i + bb w j))).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast hcard
      _ = ∑ j : Fin J, ∑ ω ∈ univ.filter (fun ω : Finset (Fin J) => j ∉ ω),
          (T : ℝ)⁻¹ * (((range T).filter (fun m : ℕ => U j (1 + (m : ℤ) + ∑ i ∈ ω, bb w i) ≠
            U j (1 + (m : ℤ) + ∑ i ∈ ω, bb w i + bb w j))).card : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [mul_sum]
      _ ≤ ∑ _j : Fin J, ∑ _ω : Finset (Fin J), E₁ := by
          refine sum_le_sum fun j _ => ?_
          refine (sum_le_sum fun ω hω => hbad w hw j ω (mem_filter.1 hω).2).trans ?_
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => ?_
          have h0 := hbad w hw j ∅ (by simp)
          exact le_trans (by positivity) h0
      _ = J * (2 ^ J * E₁) := by
          rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul, nsmul_eq_mul]
          push_cast; ring
  refine hvdc.trans ?_
  linarith

end GelfondSarnak.PisotNumeration.COst
