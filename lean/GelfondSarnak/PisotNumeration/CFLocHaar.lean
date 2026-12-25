import GelfondSarnak.PisotNumeration.CFLocSplit
import GelfondSarnak.PisotNumeration.CLowFRet

/-!
# Haar replacement of a retained cube of word functions

Paper, c:pisot-lower-elimination (proof): "What remains is the retained cube. At height `R`,
its linear base can be replaced by Haar measure with a power error: use discrepancy on a grid …
and Lemma c:window-reading … This is uniform in all offsets and draws." In the centred
finite-state case the retained factors are transition entries, i.e. functions of the retained
window word; the argument of `clowF_ret_haar` only uses that the retained factors are functions
of this word bounded by one.

* `cflocF`, `cflocCube`: the cube product `∏_ω 𝒞^{|ω|} ∏_j ρ_j(w(x + ω·y + c_j))` of arbitrary
  word functions `ρ_j`, read on the canonical window word `cmatCan W`; for transition entries it
  is `cmatProd` of `c:matrix-cube` (`cfloc_cmatProd_eq`);
* `cfloc_complexCube_eq`: the differenced product along the flow is this cube product as soon as
  every vertex reads the canonical words;
* `cfloc_window_read`: off the exceptional set of `c:window-reading` (a) the canonical word is
  the common window word of all nearby points;
* `cfloc_ret_haar`: the Haar replacement for one datum and one set of differencing shifts.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- `F(x) = ∏_j ρ_j(w(x + c_j))` with the canonical window word `w = cmatCan W`. -/
def cflocF {r : ℕ} (W : ℕ) (ρ : Fin r → List ℕ → ℂ) (c : Fin r → CTorV β) (x : CTorV β) : ℂ :=
  ∏ j, ρ j (cmatCan W (x + c j))

/-- The retained cube product `∏_{ω ∈ {0,1}^J} 𝒞^{|ω|} F(x + ω·y)`. -/
def cflocCube {r J : ℕ} (W : ℕ) (ρ : Fin r → List ℕ → ℂ) (c : Fin r → CTorV β)
    (y : Fin J → CTorV β) (x : CTorV β) : ℂ :=
  ∏ ω : Fin J → Bool, ccubeConj (ccubeWeight ω) (cflocF W ρ c (ccubeVertex x y ω))

/-- For transition entries the retained cube is the cube product of `c:matrix-cube`. -/
theorem cfloc_cmatProd_eq {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
    (Fr : PisotFrame Nm β) {r J : ℕ} (E : Fin r → Option (CMatEntry Q)) (W : ℕ)
    (c : Fin r → CTorV β) (y : Fin J → CTorV β) (x : CTorV β) :
    cmatProd Fr E (cmatCan W) c y x =
      cflocCube W (fun j w => ((cmatFactor Fr (E j) (cmatLetters β w) : ℝ) : ℂ)) c y x := rfl

theorem cflocCube_norm_le {r J : ℕ} (W : ℕ) {ρ : Fin r → List ℕ → ℂ}
    (hρ : ∀ j w, ‖ρ j w‖ ≤ 1) (c : Fin r → CTorV β) (y : Fin J → CTorV β) (x : CTorV β) :
    ‖cflocCube W ρ c y x‖ ≤ 1 := by
  unfold cflocCube
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
  rw [ccubeConj_norm]
  unfold cflocF
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hρ j _

theorem cflocCube_measurable {r J : ℕ} (W : ℕ) (ρ : Fin r → List ℕ → ℂ) (c : Fin r → CTorV β)
    (y : Fin J → CTorV β) : Measurable (cflocCube W ρ c y) := by
  unfold cflocCube
  refine Finset.measurable_prod _ fun ω _ => (ccubeConj_measurable _).comp ?_
  unfold cflocF
  refine Finset.measurable_prod _ fun j _ => ?_
  have h1 : Measurable fun q : CTorV β => ρ j (cmatCan W q) :=
    cmat_measurable_sel (cmatCan_fibre W) (ρ j)
  exact h1.comp ((ccubeVertex_measurable measurable_id measurable_const ω).add measurable_const)

/-- The retained cube as a product over the subsets of the directions. -/
theorem cflocCube_S {a r : ℕ} (W : ℕ) (ρ : Fin r → List ℕ → ℂ) (c : Fin r → CTorV β)
    (y : Fin a → CTorV β) (x : CTorV β) :
    cflocCube W ρ c y x = ∏ S : Finset (Fin a),
      ccubeConj S.card (∏ j, ρ j (cmatCan W (x + ∑ i ∈ S, y i + c j))) := by
  unfold cflocCube
  rw [← Equiv.prod_comp (clowFBoolEquiv a)]
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hw : ccubeWeight ω = ((clowFBoolEquiv a) ω).card := rfl
  rw [hw]
  congr 1
  unfold cflocF
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 3
  unfold ccubeVertex
  congr 1
  simp only [clowFBoolEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_filter]

/-- The differenced product of word functions is the retained cube when every vertex reads the
canonical words at the translated points. -/
theorem cfloc_complexCube_eq {a r : ℕ} (W : ℕ) (ρ : Fin r → List ℕ → ℂ) (Dg : Fin r → ℤ → List ℕ)
    (δ : Fin a → ℤ) (t : ℤ) (c : Fin r → CTorV β) (y : Fin a → CTorV β) (x : CTorV β)
    (hread : ∀ (S : Finset (Fin a)) (j : Fin r),
      Dg j (t + ∑ i ∈ S, δ i) = cmatCan W (x + ∑ i ∈ S, y i + c j)) :
    complexCube (fun s => ∏ j, ρ j (Dg j s)) δ t = cflocCube W ρ c y x := by
  rw [cflocCube_S]
  unfold complexCube
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [clowF_conjugatePow_eq]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hread]

/-- Paper: c:window-reading (a), canonical form: off the exceptional set `E`, all codings of
depth `2W` of all points within `s` have the same window `w`, and the canonical word is `w`
there. -/
theorem cfloc_window_read (hP : IsPisot β) {W : ℕ} {E : Set (CTorV β)} {s : ℝ}
    (hEw : ∀ q ∉ E, ∃ w : List ℕ, ∀ q' : CTorV β, (∀ i, dist (q' i) (q i) ≤ s) →
      ∀ κ : CTorCoding β q' (2 * W), κ.word.drop W = w)
    {q₀ : CTorV β} (hq₀ : q₀ ∉ E) :
    ∃ w : List ℕ, (∀ z : Fin (dimP β) → ℝ, (∀ i, |z i| ≤ s) →
        cmatCan W (q₀ + ctorProj z) = w) ∧
      ∀ z : Fin (dimP β) → ℝ, (∀ i, |z i| ≤ s) →
        ∀ κ : CTorCoding β (q₀ + ctorProj z) (2 * W), κ.word.drop W = w := by
  obtain ⟨w, hw⟩ := hEw q₀ hq₀
  have hnear : ∀ z : Fin (dimP β) → ℝ, (∀ i, |z i| ≤ s) →
      ∀ κ : CTorCoding β (q₀ + ctorProj z) (2 * W), κ.word.drop W = w :=
    fun z hz κ => hw _ (fun i => (clowF_dist_proj q₀ z i).trans (hz i)) κ
  refine ⟨w, fun z hz => ?_, hnear⟩
  obtain ⟨l, hl⟩ := ccubeK_codings_exist hP (2 * W) (q₀ + ctorProj z)
  obtain ⟨κ, -⟩ := hl
  exact cmatCan_eq κ (hnear z hz)

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper, c:pisot-lower-elimination (proof): Haar replacement of the retained cube of word
functions `ρ_j` (bounded by one) for one datum (velocity `v` of the distinguished group,
arguments `v_j` of its copies, base value `z₀`) and one set of differencing shifts `δ`; the
offsets are `c_j = π p_R(v_j(0) − z₀)` and the directions `y_i = π(δ_i w_R v)`. -/
theorem cfloc_ret_haar (hW : WeakFiniteness) (hP : IsPisot β) (hd : 2 ≤ dimP β) (c : Fld β)
    (hc : 0 < (c : ℝ)) :
    ∃ cR CR : ℝ, 0 < cR ∧ 0 ≤ CR ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW β ε N → 1 ≤ N →
      N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) → csampR β ε N ≤ csampM0 β ε N →
      ∀ vel : Fin (dimP β - 1) → ℝ,
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
        csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
          distZ (csampRowW β c (csampM0 β ε N) (csampR β ε N) k vel)) →
      ∀ {r : ℕ} (ρ : Fin r → List ℕ → ℂ), (∀ j w, ‖ρ j w‖ ≤ 1) →
      ∀ (argj : Fin r → ℤ → ℝ), (∀ j, CLocAffine c ε N vel (argj j)) →
      ∀ (z₀ : ℝ) {a : ℕ} (δ : Fin a → ℤ),
      (∑ i, |(δ i : ℝ)|) + 1 ≤ 2 * (csampT β ε N : ℝ) →
      ‖intervalMean 1 (csampT β ε N) (complexCube (fun s => ∏ j, ρ j
          (clocWord β (argj j s / (c : ℝ)) (csampK β ε N + csampW β ε N) (csampW β ε N))) δ) -
        ∫ x, cflocCube (csampW β ε N) ρ
          (fun j => ctorProj (csampPt β (c : ℝ) (csampR β ε N) (argj j 0 - z₀)))
          (fun i => ctorProj (((δ i : ℤ) : ℝ) • csampWv β c (csampM0 β ε N) (csampR β ε N) vel))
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
  intro ε N hW hN1 hN5 hRM vel htest r ρ hρ argj haff z₀ a δ hδ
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
      csampWv β c (csampM0 β ε N) (csampR β ε N) vel = t := ⟨_, rfl⟩
  have hres : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      δr ≤ dZ (dotR k θv) := by
    intro k hk hki
    rw [← hθv, clow_dotR_csampWv]
    refine htest k hk ?_
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg hQ0.le _)).2 fun i => ?_
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    have h1 : ((|k i| : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hki i
    refine h1.trans ?_
    rw [← hK, hQW]
    exact Nat.floor_le (pow_nonneg hQ0.le _)
  rw [hθv]
  set γ : Fin (dimP β) → ℝ := csampPt β (c : ℝ) (csampR β ε N) z₀ + θv with hγ
  set cof : Fin r → CTorV β :=
    fun j => ctorProj (csampPt β (c : ℝ) (csampR β ε N) (argj j 0 - z₀)) with hcof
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
  set V : ℤ → ℂ := fun s => ∏ j, ρ j
    (clocWord β (argj j s / (c : ℝ)) (csampK β ε N + csampW β ε N) (csampW β ε N)) with hVdef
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
    have haffκ := haff j
    obtain ⟨m, hm⟩ := (haffκ _ hs).1
    obtain ⟨ν, hν, hpt⟩ := clowF_affine_point c haffκ hRM z₀ n δ S hs
    rw [hθv] at hpt
    have hpt' : ctorProj (csampPt β (c : ℝ) (csampR β ε N) (m : ℝ)) =
        (q₀ + ∑ i ∈ S, yv i + cof j) + ctorProj (δ' + ν) := by
      rw [← hm, hpt, ctorProj_add, ← hγ, hδ'x]
      simp only [hyv, hcof]
      abel
    obtain ⟨κc, hκc⟩ := clowF_ret_word hP hc ε N m
    obtain ⟨κc', -, hκc'w⟩ := CTorCoding.castPt hpt' κc
    have hz : ∀ i, |(δ' + ν) i| ≤ 2 * Q ^ (-10 : ℝ) := fun i => by
      simp only [Pi.add_apply]
      have h1 := (hδ' i).le.trans hNgi
      have h2 := (hν i).trans hN10
      linarith [abs_add_le (δ' i) (ν i)]
    have hword := hwκ _ hz κc'
    rw [hκc'w, hκc] at hword
    show clocWord β (argj j (1 + n + ∑ i ∈ S, δ i) / (c : ℝ))
      (csampK β ε N + csampW β ε N) (csampW β ε N) = w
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
