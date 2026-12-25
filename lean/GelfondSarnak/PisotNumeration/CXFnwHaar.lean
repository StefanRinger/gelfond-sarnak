import GelfondSarnak.PisotNumeration.CFLocHaar
import GelfondSarnak.PisotNumeration.CNegOrd
import GelfondSarnak.PisotNumeration.CXFnwStatement

/-!
# Haar replacement of the negative retained cube

Paper, proof of Lemma `c:negative-window`, "Retained window": the retained window
`[K_-, K_- + W)` of an argument `v ≥ 0` is read at the torus point of the top level
`R_- = K_- + 2W`, i.e. at the negative depth `|K_-| − 2W` (`cxfnwTop`), by codings of depth `2W`
(`cxfnw_ret_word`, from `CTorCodeStatement` (a) via `cneg_ord_word`); the negative
`c:pisot-affine` makes these points an affine flow (`cxfnw_affine_point`); `c:window-reading` (a)
and the equidistribution of the flow (the slope tests of the top level) replace the retained cube
of the arguments by its Haar integral (`cxfnw_ret_haar`, the proof of `cfloc_ret_haar` at the
negative height).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cxfnw_cnegPt_add (j : ℕ) (z₁ z₂ : ℝ) :
    cnegPt β j (z₁ + z₂) = cnegPt β j z₁ + cnegPt β j z₂ := by
  unfold cnegPt physPoint
  funext k
  simp only [Pi.add_apply]
  ring

/-- The geometry of the negative retained window for `m_- ≥ 2`: `|K_-| = W m_-`,
`|K_-| − 2W = (m_- − 2) W` and `(r + 1) W = |K_-|` for `r = m_- − 1`. -/
theorem cxfnw_geom {ε N : ℝ} (hM2 : 2 ≤ cxfnwM β ε N) :
    csampW β ε N ≤ cxfnwR β ε N * csampW β ε N ∧
      cxfnwR β ε N * csampW β ε N - csampW β ε N = cxfnwTop β ε N ∧
      (cxfnwR β ε N + 1) * csampW β ε N = cxfnwK β ε N ∧
      2 * csampW β ε N ≤ cxfnwK β ε N := by
  obtain ⟨m', hm'⟩ : ∃ m', cxfnwM β ε N = m' + 2 := ⟨cxfnwM β ε N - 2, by omega⟩
  have hR : cxfnwR β ε N = m' + 1 := by unfold cxfnwR; omega
  have hK : cxfnwK β ε N = csampW β ε N * m' + 2 * csampW β ε N := by
    unfold cxfnwK; rw [hm']; ring
  have hTop : cxfnwTop β ε N = csampW β ε N * m' := by unfold cxfnwTop; omega
  rw [hR, hTop, hK]
  refine ⟨by nlinarith, ?_, by ring, by omega⟩
  have : (m' + 1) * csampW β ε N = csampW β ε N * m' + csampW β ε N := by ring
  omega

/-- The retained window `[K_-, K_- + W)` of an argument `m ≥ 0` is the word after `W` places of
a coding of depth `2W` of its point at the top level, depth `|K_-| − 2W`. -/
theorem cxfnw_ret_word (hP : IsPisot β) {ε N : ℝ} (hM2 : 2 ≤ cxfnwM β ε N) (m : ℕ) :
    ∃ κ : CTorCoding β (ctorProj (cnegPt β (cxfnwTop β ε N) m)) (2 * csampW β ε N),
      κ.word.drop (csampW β ε N) = cxfnwWord β ε N m := by
  obtain ⟨hu, htop, hK, -⟩ := cxfnw_geom hM2
  obtain ⟨κ, hκ⟩ := cneg_ord_word hP (Nat.cast_nonneg m) (r := cxfnwR β ε N)
    (W := csampW β ε N) (u₀ := csampW β ε N) hu
  rw [← htop, two_mul]
  refine ⟨κ, ?_⟩
  rw [hκ]
  unfold cnegNegWord cxfnwWord
  rw [hK]

/-- The point at the negative depth `b` of `v(1 + n + σ)` is the flow point of `v` relative to the
base value plus the offset plus the direction, up to `N^{-5}`. -/
theorem cxfnw_affine_point {ε N : ℝ} {vel : Fin (dimP β - 1) → ℝ} {arg : ℤ → ℝ}
    (haff : CNegAffineV β ε N vel arg) {b : ℕ} (hb : b ≤ cnegHm β ε N * csampW β ε N)
    (z₀ : ℝ) (n : ℕ) {a : ℕ} (δ : Fin a → ℤ) (S : Finset (Fin a))
    (hs : |((1 + n + ∑ i ∈ S, δ i : ℤ) : ℝ)| ≤ 3 * (csampT β ε N : ℝ)) :
    ∃ ν : Fin (dimP β) → ℝ, (∀ m, |ν m| ≤ N ^ (-5 : ℝ)) ∧
      ctorProj (cnegPt β b (arg (1 + n + ∑ i ∈ S, δ i))) =
        ctorProj (fun i => (cnegPt β b z₀ + cnegWv β (csampM0 β ε N) b vel) i +
            n * cnegWv β (csampM0 β ε N) b vel i) +
          ∑ i ∈ S, ctorProj (((δ i : ℤ) : ℝ) • cnegWv β (csampM0 β ε N) b vel) +
          ctorProj (cnegPt β b (arg 0 - z₀)) + ctorProj ν := by
  obtain ⟨ν, hν, hrep⟩ := cneg_affine_rep haff hs hb
  refine ⟨ν, hν, ?_⟩
  rw [hrep, clowF_proj_sum, ← ctorProj_add, ← ctorProj_add, ← ctorProj_add, ← ctorProj_add]
  congr 1
  have hsplit : cnegPt β b (arg 0) = cnegPt β b z₀ + cnegPt β b (arg 0 - z₀) := by
    rw [← cxfnw_cnegPt_add, add_sub_cancel]
  funext m
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsplit]
  simp only [Pi.add_apply]
  push_cast
  rw [add_mul, Finset.sum_mul]
  ring

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper, c:pisot-lower-elimination (proof): Haar replacement of the retained cube of word
functions `ρ_j` (bounded by one) for one datum (velocity `v` of the distinguished group,
arguments `v_j` of its copies, base value `z₀`) and one set of differencing shifts `δ`; the
offsets are `c_j = π p_R(v_j(0) − z₀)` and the directions `y_i = π(δ_i w_R v)`. -/
theorem cxfnw_ret_haar (hW : WeakFiniteness) (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ cR CR : ℝ, 0 < cR ∧ 0 ≤ CR ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW β ε N → 1 ≤ N →
      N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) → 2 ≤ cxfnwM β ε N →
      cxfnwTop β ε N ≤ cnegHm β ε N * csampW β ε N →
      ∀ vel : Fin (dimP β - 1) → ℝ,
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
        csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
          distZ (cnegRowW β (csampM0 β ε N) (cxfnwTop β ε N) k vel)) →
      ∀ {r : ℕ} (ρ : Fin r → List ℕ → ℂ), (∀ j w, ‖ρ j w‖ ≤ 1) →
      ∀ (argj : Fin r → ℤ → ℝ), (∀ j, CNegAffineV β ε N vel (argj j)) →
      (∀ j (t : ℤ), |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ) → ∃ n : ℕ, argj j t = n) →
      ∀ (z₀ : ℝ) {a : ℕ} (δ : Fin a → ℤ),
      (∑ i, |(δ i : ℝ)|) + 1 ≤ 2 * (csampT β ε N : ℝ) →
      ‖intervalMean 1 (csampT β ε N) (complexCube (fun s => ∏ j, ρ j
          (cxfnwWord β ε N (argj j s))) δ) -
        ∫ x, cflocCube (csampW β ε N) ρ
          (fun j => ctorProj (cnegPt β (cxfnwTop β ε N) (argj j 0 - z₀)))
          (fun i => ctorProj (((δ i : ℤ) : ℝ) • cnegWv β (csampM0 β ε N) (cxfnwTop β ε N) vel))
          x‖ ≤ CR * (r * 2 ^ a + 1) * csampQ β ε N ^ (-cR) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  have hF1p : (1 : ℝ) ≤ csampF1 β := by rw [hF1, hB1]; nlinarith
  have hF2p : (10 : ℝ) ≤ csampF2 β := by rw [hF2]; nlinarith
  obtain ⟨cw, Cw, hcw, Ww, hWw⟩ := ctor_window_a hW hP 2 (by norm_num)
  have hdn : 1 ≤ dimP β := by omega
  obtain ⟨W₂, hW₂⟩ := clowF_grid_cost hβ 10 (200 * dimP β) (dimP β)
    (10 * (dimP β : ℝ) * csampF1 β) (csampF2 β) hdn (by push_cast; nlinarith)
    (by rw [hF2]; push_cast; nlinarith)
  refine ⟨min cw 1, 4 * max Cw 0 + 6, lt_min hcw one_pos, by positivity, max Ww W₂, ?_⟩
  intro ε N hW hN1 hN5 hM2 hTopH vel htest r ρ hρ argj haff hnat z₀ a δ hδ
  have hWa : Ww ≤ csampW β ε N := le_trans (le_max_left _ _) hW
  have hWb : W₂ ≤ csampW β ε N := le_trans (le_max_right _ _) hW
  obtain ⟨E, hEvol, hEw⟩ := hWw _ hWa
  have hT0 : (0 : ℝ) < csampT β ε N := by
    have : (0 : ℝ) ≤ ∑ i, |(δ i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hT : 0 < csampT β ε N := by exact_mod_cast hT0
  have hgridc := hW₂ _ hWb (csampT β ε N) (clowF_T_bounds hβ ε N).1
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, csampQ β ε N = Q := ⟨_, rfl⟩
  have hQW : (β : ℝ) ^ csampW β ε N = Q := hQdef
  rw [hQW] at hEvol hEw
  rw [hQdef] at htest hN5 ⊢
  have hQ1 : 1 ≤ Q := hQW ▸ clowF_Q_ge_one hβ _
  have hQ0 : 0 < Q := by linarith
  -- the grid
  obtain ⟨Ng, hNg⟩ : ∃ n : ℕ, ⌈((β : ℝ) ^ csampW β ε N) ^ 10⌉₊ = n := ⟨_, rfl⟩
  have hQ10 : (0 : ℝ) < Q ^ (10 : ℕ) := pow_pos hQ0 _
  have hNgQ : Q ^ (10 : ℕ) ≤ (Ng : ℝ) := by rw [← hNg, hQW]; exact Nat.le_ceil _
  have hNgr : (0 : ℝ) < Ng := lt_of_lt_of_le hQ10 hNgQ
  have hNg0 : 0 < Ng := by exact_mod_cast hNgr
  have hNgi : 1 / (Ng : ℝ) ≤ Q ^ (-10 : ℝ) := by
    rw [Real.rpow_neg hQ0.le, one_div, show Q ^ (10 : ℝ) = Q ^ (10 : ℕ) by norm_cast]
    exact inv_anti₀ hQ10 hNgQ
  have hN10 : N ^ (-5 : ℝ) ≤ Q ^ (-10 : ℝ) := hN5.trans (clowF_rpow_mono hQ1 (by linarith))
  obtain ⟨K, hK⟩ : ∃ n : ℕ, ⌊((β : ℝ) ^ csampW β ε N) ^ (200 * dimP β)⌋₊ = n := ⟨_, rfl⟩
  obtain ⟨δr, hδr⟩ : ∃ t : ℝ, Q ^ (-(10 * (dimP β : ℝ) * csampF1 β)) = t := ⟨_, rfl⟩
  rw [hδr] at htest
  have hδr0 : 0 < δr := hδr ▸ Real.rpow_pos_of_pos hQ0 _
  rw [hK, hNg, hQW, hδr] at hgridc
  -- the flow
  obtain ⟨θv, hθv⟩ : ∃ t : Fin (dimP β) → ℝ,
      cnegWv β (csampM0 β ε N) (cxfnwTop β ε N) vel = t := ⟨_, rfl⟩
  have hres : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      δr ≤ dZ (dotR k θv) := by
    intro k hk hki
    rw [← hθv, cneg_dotR_cnegWv]
    refine htest k hk ?_
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg hQ0.le _)).2 fun i => ?_
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    have h1 : ((|k i| : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hki i
    refine h1.trans ?_
    rw [← hK, hQW]
    exact Nat.floor_le (pow_nonneg hQ0.le _)
  rw [hθv]
  set γ : Fin (dimP β) → ℝ := cnegPt β (cxfnwTop β ε N) z₀ + θv with hγ
  set cof : Fin r → CTorV β :=
    fun j => ctorProj (cnegPt β (cxfnwTop β ε N) (argj j 0 - z₀)) with hcof
  set yv : Fin a → CTorV β := fun i => ctorProj (((δ i : ℤ) : ℝ) • θv) with hyv
  set Fc : CTorV β → ℂ := cflocCube (csampW β ε N) ρ cof yv with hFc
  -- the cells
  set B : Finset (Fin (dimP β) → Fin Ng) := Finset.univ.filter fun g =>
    ∀ q ∈ clowCell Ng g, ∃ (j : Fin r) (S : Finset (Fin a)), q + ∑ i ∈ S, yv i + cof j ∈ E
    with hB
  have hs2 : ∀ z : Fin (dimP β) → ℝ, (∀ i, |z i| < 1 / Ng) →
      ∀ i, |z i| ≤ 2 * Q ^ (-10 : ℝ) := fun z hz i => by
    have := (hz i).le.trans hNgi
    have : 0 ≤ Q ^ (-10 : ℝ) := Real.rpow_nonneg hQ0.le _
    linarith
  -- the reading on a good cell
  have hgood : ∀ g ∉ B, ∃ q₀ ∈ clowCell Ng g, ∀ (j : Fin r) (S : Finset (Fin a)),
      ∃ w : List ℕ, (∀ x ∈ clowCell Ng g,
          cmatCan (csampW β ε N) (x + ∑ i ∈ S, yv i + cof j) = w) ∧
        ∀ z : Fin (dimP β) → ℝ, (∀ i, |z i| ≤ 2 * Q ^ (-10 : ℝ)) →
          ∀ κ : CTorCoding β (q₀ + ∑ i ∈ S, yv i + cof j + ctorProj z) (2 * csampW β ε N),
            κ.word.drop (csampW β ε N) = w := by
    intro g hg
    have hg' : ¬ ∀ q ∈ clowCell Ng g, ∃ (j : Fin r) (S : Finset (Fin a)),
        q + ∑ i ∈ S, yv i + cof j ∈ E := by
      intro h; exact hg (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    push Not at hg'
    obtain ⟨q₀, hq₀, hall⟩ := hg'
    refine ⟨q₀, hq₀, fun j S => ?_⟩
    obtain ⟨w, hwZ, hwκ⟩ := cfloc_window_read hP hEw (hall j S)
    refine ⟨w, fun x hx => ?_, hwκ⟩
    obtain ⟨δ', hδ'x, hδ'⟩ := clow_cell_disp hq₀ hx
    have : x + ∑ i ∈ S, yv i + cof j = (q₀ + ∑ i ∈ S, yv i + cof j) + ctorProj δ' := by
      rw [hδ'x]; abel
    rw [this]
    exact hwZ δ' (hs2 δ' hδ')
  have hconst : ∀ g ∉ B, ∀ x ∈ clowCell Ng g, ∀ x' ∈ clowCell Ng g, Fc x = Fc x' := by
    intro g hg x hx x' hx'
    obtain ⟨q₀, -, hrd⟩ := hgood g hg
    rw [hFc, cflocCube_S, cflocCube_S]
    refine Finset.prod_congr rfl fun S _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨w, hw, -⟩ := hrd j S
    rw [hw x hx, hw x' hx']
  -- the readings along the flow
  set V : ℤ → ℂ := fun s => ∏ j, ρ j (cxfnwWord β ε N (argj j s)) with hVdef
  set Gs : ℕ → ℂ := fun n => complexCube V δ (1 + (n : ℤ)) with hGs
  have hagree : ∀ n < csampT β ε N, ∀ g ∉ B,
      ctorProj (fun i => γ i + n * θv i) ∈ clowCell Ng g →
        Gs n = Fc (ctorProj fun i => γ i + n * θv i) := by
    intro n hn g hg hxg
    obtain ⟨q₀, hq₀, hrd⟩ := hgood g hg
    obtain ⟨δ', hδ'x, hδ'⟩ := clow_cell_disp hq₀ hxg
    refine cfloc_complexCube_eq _ ρ _ δ _ cof yv _ fun S j => ?_
    obtain ⟨w, hwZ, hwκ⟩ := hrd j S
    rw [hwZ _ hxg]
    -- the actual point
    have hsS : |((∑ i ∈ S, δ i : ℤ) : ℝ)| ≤ ∑ i, |(δ i : ℝ)| := by
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => abs_nonneg _
    have hnT : (n : ℝ) + 1 ≤ csampT β ε N := by
      have : n + 1 ≤ csampT β ε N := hn
      exact_mod_cast this
    have hs : |((1 + n + ∑ i ∈ S, δ i : ℤ) : ℝ)| ≤ 3 * (csampT β ε N : ℝ) := by
      have h1 : |((1 + n + ∑ i ∈ S, δ i : ℤ) : ℝ)| ≤ 1 + n + |((∑ i ∈ S, δ i : ℤ) : ℝ)| := by
        push_cast
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + n)]
      linarith
    obtain ⟨m, hm⟩ := hnat j _ hs
    obtain ⟨ν, hν, hpt⟩ := cxfnw_affine_point (haff j) hTopH z₀ n δ S hs
    rw [hθv] at hpt
    have hpt' : ctorProj (cnegPt β (cxfnwTop β ε N) (m : ℝ)) =
        (q₀ + ∑ i ∈ S, yv i + cof j) + ctorProj (δ' + ν) := by
      rw [← hm, hpt, ctorProj_add, ← hγ, hδ'x]
      simp only [hyv, hcof]
      abel
    obtain ⟨κc, hκc⟩ := cxfnw_ret_word hP hM2 m
    obtain ⟨κc', -, hκc'w⟩ := CTorCoding.castPt hpt' κc
    have hz : ∀ i, |(δ' + ν) i| ≤ 2 * Q ^ (-10 : ℝ) := fun i => by
      simp only [Pi.add_apply]
      have h1 := (hδ' i).le.trans hNgi
      have h2 := (hν i).trans hN10
      linarith [abs_add_le (δ' i) (ν i)]
    have hword := hwκ _ hz κc'
    rw [hκc'w, hκc] at hword
    show cxfnwWord β ε N (argj j (1 + n + ∑ i ∈ S, δ i)) = w
    rw [hm, hword]
  -- the bad cells
  have hcardS : (Fintype.card (Finset (Fin a)) : ℝ) = 2 ^ a := by
    rw [Fintype.card_finset, Fintype.card_fin]; push_cast; ring
  have hBmeas : (B.card : ℝ) * (1 / (Ng : ℝ)) ^ dimP β ≤
      r * 2 ^ a * (max Cw 0 * Q ^ (-cw)) := by
    have hsub : (⋃ g ∈ B, clowCell Ng g) ⊆ ⋃ j : Fin r, ⋃ S : Finset (Fin a),
        (fun q => q + (∑ i ∈ S, yv i + cof j)) ⁻¹' E := by
      intro q hq
      simp only [Set.mem_iUnion] at hq
      obtain ⟨g, hgB, hqg⟩ := hq
      obtain ⟨j, S, hjS⟩ := (Finset.mem_filter.1 hgB).2 q hqg
      simp only [Set.mem_iUnion, Set.mem_preimage]
      exact ⟨j, S, by rw [← add_assoc]; exact hjS⟩
    have h1 : volume (⋃ g ∈ B, clowCell Ng g) = ∑ g ∈ B, volume (clowCell Ng g) :=
      measure_biUnion_finset (fun g _ g' _ hgg' => clow_cell_disjoint hgg')
        fun g _ => clowCell_measurable Ng g
    have h2 : volume (⋃ j : Fin r, ⋃ S : Finset (Fin a),
        (fun q => q + (∑ i ∈ S, yv i + cof j)) ⁻¹' E) ≤ ∑ _j : Fin r, ∑ _S : Finset (Fin a),
          volume E := by
      refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (measure_iUnion_fintype_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun S _ => ?_))
      exact measure_preimage_add_right _ _ _
    have h3 : volume E ≤ ENNReal.ofReal (max Cw 0 * Q ^ (-cw)) :=
      hEvol.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hQ0.le _)))
    have h4 : ∑ g ∈ B, volume (clowCell Ng g) =
        ENNReal.ofReal ((B.card : ℝ) * (1 / (Ng : ℝ)) ^ dimP β) := by
      simp_rw [clowCell_volume hNg0, Fintype.card_fin]
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    have h5 : ∑ _j : Fin r, ∑ _S : Finset (Fin a), volume E ≤
        ENNReal.ofReal (r * 2 ^ a * (max Cw 0 * Q ^ (-cw))) := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul,
        nsmul_eq_mul, Fintype.card_fin]
      have hpos : (0 : ℝ) ≤ max Cw 0 * Q ^ (-cw) :=
        mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hQ0.le _)
      rw [show (r : ℝ) * 2 ^ a * (max Cw 0 * Q ^ (-cw)) =
        (r : ℝ) * ((Fintype.card (Finset (Fin a)) : ℝ) * (max Cw 0 * Q ^ (-cw))) by
          rw [hcardS]; ring]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      gcongr
    have hfin := (h4 ▸ h1 ▸ measure_mono hsub).trans (h2.trans h5)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
  -- the flow replacement
  have hFcm : Measurable Fc := cflocCube_measurable _ ρ cof yv
  have hFc1 : ∀ x, ‖Fc x‖ ≤ 1 := fun x => cflocCube_norm_le _ hρ cof yv x
  have hV1 : ∀ y, ‖V y‖ ≤ 1 := fun y => by
    simp only [hVdef]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hρ j _
  have hGs1 : ∀ n, ‖Gs n‖ ≤ 1 := fun n => cloc_norm_complexCube_le _ hV1 _ _
  have hflow := clowF_flow_replace hNg0 hT hδr0 θv γ hres Fc hFcm hFc1 Gs hGs1 B hconst hagree
  rw [Fintype.card_fin] at hflow
  have hmean : intervalMean 1 (csampT β ε N) (complexCube V δ) =
      ((csampT β ε N : ℕ) : ℂ)⁻¹ * ∑ n ∈ range (csampT β ε N), Gs n := by
    unfold intervalMean intervalSum
    rfl
  rw [hmean]
  refine hflow.trans ?_
  have hκ1 : Q ^ (-cw) ≤ Q ^ (-min cw 1) := clowF_rpow_mono hQ1 (neg_le_neg (min_le_left _ _))
  have hκ2 : Q ^ (-1 : ℝ) ≤ Q ^ (-min cw 1) := clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
  have hr2 : (0 : ℝ) ≤ r * 2 ^ a := by positivity
  have hQk : 0 ≤ Q ^ (-min cw 1) := Real.rpow_nonneg hQ0.le _
  have hCw0 : 0 ≤ max Cw 0 := le_max_right _ _
  calc 4 * ((B.card : ℝ) * (1 / (Ng : ℝ)) ^ dimP β) + 3 * ((Ng : ℝ) ^ dimP β *
        (18 * (dimP β : ℝ) / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * dimP β) / (δr * csampT β ε N)))
      ≤ 4 * (r * 2 ^ a * (max Cw 0 * Q ^ (-cw))) + 3 * (2 * Q ^ (-1 : ℝ)) := by
        gcongr
    _ ≤ 4 * (r * 2 ^ a * (max Cw 0 * Q ^ (-min cw 1))) + 3 * (2 * Q ^ (-min cw 1)) := by
        gcongr
    _ ≤ (4 * max Cw 0 + 6) * (r * 2 ^ a + 1) * Q ^ (-min cw 1) := by
        nlinarith [mul_nonneg hr2 (mul_nonneg hCw0 hQk), mul_nonneg hCw0 hQk,
          mul_nonneg hr2 hQk]

end GelfondSarnak.PisotNumeration
