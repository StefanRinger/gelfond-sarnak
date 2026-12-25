import GelfondSarnak.PisotNumeration.CQLowRetRead

/-!
# Paired lower elimination: Haar replacement of the retained pair

Paper, proof of Proposition `c:quadratic-local`, paragraph "Retained pair": the words on
`[K, K+W)` and `[1−K−W, 1−K)` form the paired digit sum of Lemma `c:quadratic-cube` at the
retained point, read by a grid function of denominator `⌈Q^{14}⌉`.

`CQuadData.cqlow_ret_haar`: for one datum and differencing shifts `δ`, the mean over `t ∈ [T]`
of the cube of the paired retained product `cqlowR` is the Haar integral of the cube product of
`c:quadratic-cube` with `Z₂ = cqnPair W ((−1)^K) (ccubeZs W)`, offsets
`π p_R(v_{e j}(0) − v_{κ₀}(0))` and directions `π(δ_i w_R v_{g₀})`, up to
`O((r 2^a + 1) Q^{-c})`. Grid of denominator `⌈Q^{14}⌉` (the mirror map expands by
`O(β^{3W+1}) = O(Q^3)`), bad cells inside the translates of `E` and of `Φ^{-1} E`
(`c:window-reading`), flow replacement `clowF_flow_replace`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory Matrix Finset

namespace CQuadData

variable (q : CQuadData)

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper, c:quadratic-local (proof): Haar replacement of the retained pair for one datum and
one set of differencing shifts. -/
theorem cqlow_ret_haar (hW : WeakFiniteness) (h : q.σ = -1) :
    ∃ cR CR : ℝ, 0 < cR ∧ 0 ≤ CR ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW q.β ε N → 1 ≤ N →
      N ^ (-5 : ℝ) ≤ csampQ q.β ε N ^ (-(csampF2 q.β : ℝ)) →
      csampR q.β ε N ≤ csampM0 q.β ε N →
      ∀ vel : Fin (dimP q.β - 1) → ℝ,
      (∀ k : Fin (dimP q.β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ q.β ε N ^ (200 * dimP q.β) →
        csampQ q.β ε N ^ (-(10 * (dimP q.β : ℝ) * csampF1 q.β)) ≤
          distZ (csampRowW q.β 1 (csampM0 q.β ε N) (csampR q.β ε N) k vel)) →
      ∀ {ng : ℕ} (g₀ : Fin ng) {Cp : Type} [Fintype Cp] (grp : Cp → Fin ng)
        (F : Cp → CQLocFactors) (arg : Cp → ℤ → ℝ),
      (∀ κ, grp κ = g₀ → CLocAffine (1 : Fld q.β) ε N vel (arg κ)) →
      ∀ (r : ℕ) (e : Fin r ≃ {κ // grp κ = g₀}) (κ₀ : Cp) {a : ℕ} (δ : Fin a → ℤ),
      (∑ i, |(δ i : ℝ)|) + 1 ≤ 2 * (csampT q.β ε N : ℝ) →
      ‖intervalMean 1 (csampT q.β ε N) (complexCube (cqlowR q.β g₀ ε N grp F arg) δ) -
        ∫ x, ccubeProd (cqnPair q (csampW q.β ε N) ((-1) ^ csampK q.β ε N)
            (ccubeZs (csampW q.β ε N))) (fun j => (F (e j).1).θ)
          (fun j => ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) (csampR q.β ε N)
            (arg (e j).1 0 - arg κ₀ 0)))
          (fun i => ctorProj (((δ i : ℤ) : ℝ) •
            csampWv q.β 1 (csampM0 q.β ε N) (csampR q.β ε N) vel))
          x‖ ≤ CR * (r * 2 ^ a + 1) * csampQ q.β ε N ^ (-cR) := by
  classical
  have hP := q.isPisot
  have hd : 2 ≤ dimP q.β := by rw [q.dimP_eq_two]
  have hβ : 1 < q.β := hP.2.1
  have hβ0 : 0 < q.β := by linarith
  have h1pos : (0 : ℝ) < ((1 : Fld q.β) : ℝ) := by simp
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  have hF1p : (1 : ℝ) ≤ csampF1 q.β := by rw [hF1, hB1]; nlinarith
  have hF2p : (50 : ℝ) ≤ csampF2 q.β := by rw [hF2]; nlinarith
  obtain ⟨cw, Cw, hcw, Ww, hWw⟩ := ctor_window_a hW hP 2 (by norm_num)
  have hdn : 1 ≤ dimP q.β := by omega
  obtain ⟨W₂, hW₂⟩ := clowF_grid_cost hβ 14 (200 * dimP q.β) (dimP q.β)
    (10 * (dimP q.β : ℝ) * csampF1 q.β) (csampF2 q.β) hdn (by push_cast; nlinarith)
    (by rw [hF2]; push_cast; nlinarith)
  obtain ⟨W₃, hW₃⟩ := clowF_absorb_const hβ (q.cqlocLip * q.β) (show (0 : ℝ) < 1 by norm_num)
  refine ⟨min cw 1, 8 * max Cw 0 + 6, lt_min hcw one_pos, by positivity,
    max (max Ww W₂) (max W₃ 1), ?_⟩
  intro ε N hWl hN1 hN5 hRM vel htest ng g₀ Cp _ grp F arg haff r e κ₀ a δ hδ
  have hWa : Ww ≤ csampW q.β ε N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hWl
  have hWb : W₂ ≤ csampW q.β ε N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hWl
  have hWc : W₃ ≤ csampW q.β ε N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hWl
  have hW1 : 1 ≤ csampW q.β ε N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hWl
  have hK2 := cqlow_K_ge hβ hW1 hN1 hN5 hF2p
  have hK1 : csampW q.β ε N + 1 ≤ csampK q.β ε N := by omega
  obtain ⟨E, hEvol, hEw⟩ := hWw _ hWa
  have hT0 : (0 : ℝ) < csampT q.β ε N := by
    have : (0 : ℝ) ≤ ∑ i, |(δ i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hT : 0 < csampT q.β ε N := by exact_mod_cast hT0
  have hgridc := hW₂ _ hWb (csampT q.β ε N) (clowF_T_bounds hβ ε N).1
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, csampQ q.β ε N = Q := ⟨_, rfl⟩
  have hQW : (q.β : ℝ) ^ csampW q.β ε N = Q := hQdef
  rw [hQW] at hEvol hEw
  rw [hQdef] at htest hN5 ⊢
  have hQ1 : 1 ≤ Q := hQW ▸ clowF_Q_ge_one hβ _
  have hQ0 : 0 < Q := by linarith
  have hab := hW₃ _ hWc
  rw [Real.rpow_one, hQW] at hab
  -- the grid
  obtain ⟨Ng, hNg⟩ : ∃ n : ℕ, ⌈((q.β : ℝ) ^ csampW q.β ε N) ^ 14⌉₊ = n := ⟨_, rfl⟩
  have hQ14 : (0 : ℝ) < Q ^ (14 : ℕ) := pow_pos hQ0 _
  have hNgQ : Q ^ (14 : ℕ) ≤ (Ng : ℝ) := by rw [← hNg, hQW]; exact Nat.le_ceil _
  have hNgr : (0 : ℝ) < Ng := lt_of_lt_of_le hQ14 hNgQ
  have hNg0 : 0 < Ng := by exact_mod_cast hNgr
  have hNgi : 1 / (Ng : ℝ) ≤ Q ^ (-14 : ℝ) := by
    rw [Real.rpow_neg hQ0.le, one_div, show Q ^ (14 : ℝ) = Q ^ (14 : ℕ) by norm_cast]
    exact inv_anti₀ hQ14 hNgQ
  have hN14 : N ^ (-5 : ℝ) ≤ Q ^ (-14 : ℝ) := hN5.trans (clowF_rpow_mono hQ1 (by linarith))
  obtain ⟨K, hK⟩ : ∃ n : ℕ, ⌊((q.β : ℝ) ^ csampW q.β ε N) ^ (200 * dimP q.β)⌋₊ = n := ⟨_, rfl⟩
  obtain ⟨δr, hδr⟩ : ∃ t : ℝ, Q ^ (-(10 * (dimP q.β : ℝ) * csampF1 q.β)) = t := ⟨_, rfl⟩
  rw [hδr] at htest
  have hδr0 : 0 < δr := hδr ▸ Real.rpow_pos_of_pos hQ0 _
  rw [hK, hNg, hQW, hδr] at hgridc
  -- the flow
  obtain ⟨θv, hθv⟩ : ∃ t : Fin (dimP q.β) → ℝ,
      csampWv q.β 1 (csampM0 q.β ε N) (csampR q.β ε N) vel = t := ⟨_, rfl⟩
  have hres : ∀ k : Fin (dimP q.β) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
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
  set s : ℤ := (-1) ^ csampK q.β ε N with hs
  have hs1 : s = 1 ∨ s = -1 := neg_one_pow_eq_or ℤ _
  set Φ := cqnPhi q (csampW q.β ε N) s with hΦ
  set Tm := q.cqlocT (csampK q.β ε N - csampW q.β ε N - 1) (3 * csampW q.β ε N + 1) with hTm
  have hΦadd : ∀ (x : CTorV q.β) (z : Fin (dimP q.β) → ℝ),
      Φ (x + ctorProj z) = Φ x + ctorProj (cqnAct q Tm z) := fun x z =>
    q.cqlow_phi_add_proj (csampW q.β ε N) (csampK q.β ε N) hK1 x z
  set γ : Fin (dimP q.β) → ℝ := csampPt q.β ((1 : Fld q.β) : ℝ) (csampR q.β ε N) (arg κ₀ 0) + θv
    with hγ
  set cof : Fin r → CTorV q.β := fun j => ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ)
    (csampR q.β ε N) (arg (e j).1 0 - arg κ₀ 0)) with hcof
  set yv : Fin a → CTorV q.β := fun i => ctorProj (((δ i : ℤ) : ℝ) • θv) with hyv
  set θ' : Fin r → ℝ := fun j => (F (e j).1).θ with hθ'
  set Zs : CTorV q.β → ℤ := ccubeZs (csampW q.β ε N) with hZs
  set Z₂ : CTorV q.β → ℤ := cqnPair q (csampW q.β ε N) s Zs with hZ₂
  set Fc : CTorV q.β → ℂ := ccubeProd Z₂ θ' cof yv with hFc
  have htol : ∀ z : Fin (dimP q.β) → ℝ, (∀ i, |z i| ≤ 2 * Q ^ (-14 : ℝ)) →
      (∀ i, |z i| ≤ 2 * Q ^ (-10 : ℝ)) ∧ ∀ i, |cqnAct q Tm z i| ≤ 2 * Q ^ (-10 : ℝ) :=
    fun z hz => q.cqlow_ret_tol h (K := csampK q.β ε N) hQW hQ1 hab z hz
  -- the cells
  set B : Finset (Fin (dimP q.β) → Fin Ng) := Finset.univ.filter fun g =>
    ∀ p ∈ clowCell Ng g, ∃ (j : Fin r) (S : Finset (Fin a)),
      p + ∑ i ∈ S, yv i + cof j ∈ E ∨ Φ (p + ∑ i ∈ S, yv i + cof j) ∈ E with hB
  have hs2 : ∀ z : Fin (dimP q.β) → ℝ, (∀ i, |z i| < 1 / Ng) →
      ∀ i, |z i| ≤ 2 * Q ^ (-14 : ℝ) := fun z hz i => by
    have := (hz i).le.trans hNgi
    have : 0 ≤ Q ^ (-14 : ℝ) := Real.rpow_nonneg hQ0.le _
    linarith
  -- the reading on a good cell
  have hgood : ∀ g ∉ B, ∃ p₀ ∈ clowCell Ng g, ∀ (j : Fin r) (S : Finset (Fin a)),
      ∃ w₁ w₂ : List ℕ,
        (∀ x ∈ clowCell Ng g, Z₂ (x + ∑ i ∈ S, yv i + cof j) =
          ((w₁.sum : ℕ) : ℤ) + ((w₂.sum : ℕ) : ℤ)) ∧
        (∀ z : Fin (dimP q.β) → ℝ, (∀ i, |z i| ≤ 2 * Q ^ (-14 : ℝ)) →
          ∀ κ : CTorCoding q.β (p₀ + ∑ i ∈ S, yv i + cof j + ctorProj z)
            (2 * csampW q.β ε N), κ.word.drop (csampW q.β ε N) = w₁) ∧
        (∀ z : Fin (dimP q.β) → ℝ, (∀ i, |z i| ≤ 2 * Q ^ (-14 : ℝ)) →
          ∀ κ : CTorCoding q.β (Φ (p₀ + ∑ i ∈ S, yv i + cof j + ctorProj z))
            (2 * csampW q.β ε N), κ.word.drop (csampW q.β ε N) = w₂) := by
    intro g hg
    have hg' : ¬ ∀ p ∈ clowCell Ng g, ∃ (j : Fin r) (S : Finset (Fin a)),
        p + ∑ i ∈ S, yv i + cof j ∈ E ∨ Φ (p + ∑ i ∈ S, yv i + cof j) ∈ E := by
      intro h'; exact hg (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    push Not at hg'
    obtain ⟨p₀, hp₀, hall⟩ := hg'
    refine ⟨p₀, hp₀, fun j S => ?_⟩
    obtain ⟨w₁, hwZ₁, hwκ₁⟩ := clowF_window_read hP hEw (hall j S).1
    obtain ⟨w₂, hwZ₂, hwκ₂⟩ := clowF_window_read hP hEw (hall j S).2
    refine ⟨w₁, w₂, fun x hx => ?_, fun z hz κ => hwκ₁ z (htol z hz).1 κ, fun z hz κ => ?_⟩
    · obtain ⟨δ', hδ'x, hδ'⟩ := clow_cell_disp hp₀ hx
      have hx' : x + ∑ i ∈ S, yv i + cof j = (p₀ + ∑ i ∈ S, yv i + cof j) + ctorProj δ' := by
        rw [hδ'x]; abel
      have hz := hs2 δ' hδ'
      rw [hx']
      show Zs _ + Zs (Φ _) = _
      rw [hΦadd]
      have e1 : Zs ((p₀ + ∑ i ∈ S, yv i + cof j) + ctorProj δ') = ((w₁.sum : ℕ) : ℤ) :=
        hwZ₁ δ' (htol δ' hz).1
      have e2 : Zs (Φ (p₀ + ∑ i ∈ S, yv i + cof j) + ctorProj (cqnAct q Tm δ')) =
          ((w₂.sum : ℕ) : ℤ) := hwZ₂ _ (htol δ' hz).2
      rw [e1, e2]
    · obtain ⟨κ', -, hκ'⟩ := CTorCoding.castPt (hΦadd (p₀ + ∑ i ∈ S, yv i + cof j) z) κ
      rw [← hκ']
      exact hwκ₂ _ (htol z hz).2 κ'
  have hconst : ∀ g ∉ B, ∀ x ∈ clowCell Ng g, ∀ x' ∈ clowCell Ng g, Fc x = Fc x' := by
    intro g hg x hx x' hx'
    obtain ⟨p₀, -, hrd⟩ := hgood g hg
    rw [hFc, clowF_ccubeProd_S, clowF_ccubeProd_S]
    refine Finset.prod_congr rfl fun S _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨w₁, w₂, hw, -, -⟩ := hrd j S
    rw [hw x hx, hw x' hx']
  -- the readings along the flow
  set Dg : Fin r → ℤ → ℤ := fun j t =>
    (((clocWord q.β (arg (e j).1 t) (csampK q.β ε N + csampW q.β ε N)
      (csampW q.β ε N)).sum : ℕ) : ℤ) +
    (((cqlocMirWord q.β (arg (e j).1 t) ((csampK q.β ε N + csampW q.β ε N) / csampW q.β ε N)
      (csampW q.β ε N)).sum : ℕ) : ℤ) with hDg
  set Gs : ℕ → ℂ := fun n => complexCube (cqlowR q.β g₀ ε N grp F arg) δ (1 + (n : ℤ)) with hGs
  have hV : ∀ t : ℤ, cqlowR q.β g₀ ε N grp F arg t = ∏ j : Fin r, eR (θ' j * (Dg j t : ℝ)) := by
    intro t
    unfold cqlowR cqlowRet
    rw [Finset.prod_subtype (Finset.univ.filter fun κ => grp κ = g₀)
      (p := fun κ => grp κ = g₀) (fun κ => by simp)]
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [hθ', hDg, Int.cast_add, Int.cast_natCast]
  have hagree : ∀ n < csampT q.β ε N, ∀ g ∉ B,
      ctorProj (fun i => γ i + n * θv i) ∈ clowCell Ng g →
        Gs n = Fc (ctorProj fun i => γ i + n * θv i) := by
    intro n hn g hg hxg
    obtain ⟨p₀, hp₀, hrd⟩ := hgood g hg
    obtain ⟨δ', hδ'x, hδ'⟩ := clow_cell_disp hp₀ hxg
    refine clowF_complexCube_eq _ δ _ Z₂ θ' cof yv _ Dg hV fun S j => ?_
    obtain ⟨w₁, w₂, hwZ, hwκ₁, hwκ₂⟩ := hrd j S
    rw [hwZ _ hxg]
    have hnT : (n : ℝ) + 1 ≤ csampT q.β ε N := by
      have : n + 1 ≤ csampT q.β ε N := hn
      exact_mod_cast this
    have hsS : |((∑ i ∈ S, δ i : ℤ) : ℝ)| ≤ ∑ i, |(δ i : ℝ)| := by
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => abs_nonneg _
    have hsb : |((1 + n + ∑ i ∈ S, δ i : ℤ) : ℝ)| ≤ 3 * (csampT q.β ε N : ℝ) := by
      have h1 : |((1 + n + ∑ i ∈ S, δ i : ℤ) : ℝ)| ≤ 1 + n + |((∑ i ∈ S, δ i : ℤ) : ℝ)| := by
        push_cast
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + n)]
      linarith
    have haffκ := haff (e j).1 (e j).2
    obtain ⟨m, hm⟩ := (haffκ _ hsb).1
    obtain ⟨ν, hν, hpt⟩ := clowF_affine_point (1 : Fld q.β) haffκ hRM (arg κ₀ 0) n δ S hsb
    rw [hθv] at hpt
    have hpt' : ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) (csampR q.β ε N) (m : ℝ)) =
        (p₀ + ∑ i ∈ S, yv i + cof j) + ctorProj (δ' + ν) := by
      rw [← hm, hpt, ctorProj_add, ← hγ, hδ'x]
      simp only [hyv, hcof]
      abel
    have hz : ∀ i, |(δ' + ν) i| ≤ 2 * Q ^ (-14 : ℝ) := fun i => by
      simp only [Pi.add_apply]
      have h1 := (hδ' i).le.trans hNgi
      have h2 := (hν i).trans hN14
      linarith [abs_add_le (δ' i) (ν i)]
    -- the word of `[K, K+W)`
    obtain ⟨κc, hκc⟩ := clowF_ret_word hP h1pos ε N m
    obtain ⟨κc', -, hκc'w⟩ := CTorCoding.castPt hpt' κc
    have hword := hwκ₁ _ hz κc'
    rw [hκc'w, hκc, cqloc_one_div] at hword
    -- the mirror word of `[1−K−W, 1−K)`
    obtain ⟨κm, hκm⟩ := q.cqlow_ret_mir_word h ε N hW1 hK2 m
    have hptΦ : Φ (ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) (csampR q.β ε N) (m : ℝ))) =
        Φ ((p₀ + ∑ i ∈ S, yv i + cof j) + ctorProj (δ' + ν)) := by rw [hpt']
    obtain ⟨κm', -, hκm'w⟩ := CTorCoding.castPt hptΦ κm
    have hmir := hwκ₂ _ hz κm'
    rw [hκm'w, hκm] at hmir
    show (((clocWord q.β (arg (e j).1 (1 + n + ∑ i ∈ S, δ i)) (csampK q.β ε N + csampW q.β ε N)
      (csampW q.β ε N)).sum : ℕ) : ℤ) + (((cqlocMirWord q.β (arg (e j).1 (1 + n + ∑ i ∈ S, δ i))
        ((csampK q.β ε N + csampW q.β ε N) / csampW q.β ε N) (csampW q.β ε N)).sum : ℕ) : ℤ) = _
    rw [hm, hword, hmir]
  -- the bad cells
  have hcardS : (Fintype.card (Finset (Fin a)) : ℝ) = 2 ^ a := by
    rw [Fintype.card_finset, Fintype.card_fin]; push_cast; ring
  have hΦmp := cqn_phi_mp q (csampW q.β ε N) hs1
  have hBmeas : (B.card : ℝ) * (1 / (Ng : ℝ)) ^ dimP q.β ≤
      r * 2 ^ a * (2 * (max Cw 0 * Q ^ (-cw))) := by
    have hsub : (⋃ g ∈ B, clowCell Ng g) ⊆ ⋃ j : Fin r, ⋃ S : Finset (Fin a),
        ((fun p => p + (∑ i ∈ S, yv i + cof j)) ⁻¹' E ∪
          (fun p => p + (∑ i ∈ S, yv i + cof j)) ⁻¹' (Φ ⁻¹' E)) := by
      intro p hp
      simp only [Set.mem_iUnion] at hp
      obtain ⟨g, hgB, hpg⟩ := hp
      obtain ⟨j, S, hjS⟩ := (Finset.mem_filter.1 hgB).2 p hpg
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_preimage]
      refine ⟨j, S, ?_⟩
      rw [← add_assoc]
      exact hjS
    have h1 : volume (⋃ g ∈ B, clowCell Ng g) = ∑ g ∈ B, volume (clowCell Ng g) :=
      measure_biUnion_finset (fun g _ g' _ hgg' => clow_cell_disjoint hgg')
        fun g _ => clowCell_measurable Ng g
    have hΦE : volume (Φ ⁻¹' E) ≤ volume E :=
      calc volume (Φ ⁻¹' E) ≤ volume (Φ ⁻¹' toMeasurable volume E) :=
            measure_mono (Set.preimage_mono (subset_toMeasurable _ _))
        _ = volume (toMeasurable volume E) :=
            hΦmp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
        _ = volume E := measure_toMeasurable _
    have h2 : volume (⋃ j : Fin r, ⋃ S : Finset (Fin a),
        ((fun p => p + (∑ i ∈ S, yv i + cof j)) ⁻¹' E ∪
          (fun p => p + (∑ i ∈ S, yv i + cof j)) ⁻¹' (Φ ⁻¹' E))) ≤
        ∑ _j : Fin r, ∑ _S : Finset (Fin a), (volume E + volume E) := by
      refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
      refine (measure_union_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · exact measure_preimage_add_right _ _ _
      · rw [measure_preimage_add_right]
        exact hΦE
    have h3 : volume E ≤ ENNReal.ofReal (max Cw 0 * Q ^ (-cw)) :=
      hEvol.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hQ0.le _)))
    have h4 : ∑ g ∈ B, volume (clowCell Ng g) =
        ENNReal.ofReal ((B.card : ℝ) * (1 / (Ng : ℝ)) ^ dimP q.β) := by
      simp_rw [clowCell_volume hNg0, Fintype.card_fin]
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    have hpos : (0 : ℝ) ≤ max Cw 0 * Q ^ (-cw) :=
      mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hQ0.le _)
    have h5 : ∑ _j : Fin r, ∑ _S : Finset (Fin a), (volume E + volume E) ≤
        ENNReal.ofReal (r * 2 ^ a * (2 * (max Cw 0 * Q ^ (-cw)))) := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul,
        nsmul_eq_mul, Fintype.card_fin]
      rw [show (r : ℝ) * 2 ^ a * (2 * (max Cw 0 * Q ^ (-cw))) =
        (r : ℝ) * ((Fintype.card (Finset (Fin a)) : ℝ) *
          (max Cw 0 * Q ^ (-cw) + max Cw 0 * Q ^ (-cw))) by rw [hcardS]; ring]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_add hpos hpos]
      gcongr
    have hfin := (h4 ▸ h1 ▸ measure_mono hsub).trans (h2.trans h5)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
  -- the flow replacement
  have hFcm : Measurable Fc := ccubeProd_measurable
    (cqnk_pair_measurable q (csampW q.β ε N) s (ccubeZs_measurable _)) θ' measurable_const
    measurable_id measurable_const
  have hFc1 : ∀ x, ‖Fc x‖ ≤ 1 := fun x => (ccubeProd_norm _ _ _ _ _).le
  have hGs1 : ∀ n, ‖Gs n‖ ≤ 1 := fun n =>
    cloc_norm_complexCube_le _ (fun y => (cqlowR_norm g₀ ε N grp F arg y).le) _ _
  have hflow := clowF_flow_replace hNg0 hT hδr0 θv γ hres Fc hFcm hFc1 Gs hGs1 B hconst hagree
  rw [Fintype.card_fin] at hflow
  have hmean : intervalMean 1 (csampT q.β ε N) (complexCube (cqlowR q.β g₀ ε N grp F arg) δ) =
      ((csampT q.β ε N : ℕ) : ℂ)⁻¹ * ∑ n ∈ range (csampT q.β ε N), Gs n := by
    unfold intervalMean intervalSum
    rfl
  rw [hmean]
  refine hflow.trans ?_
  have hκ1 : Q ^ (-cw) ≤ Q ^ (-min cw 1) := clowF_rpow_mono hQ1 (neg_le_neg (min_le_left _ _))
  have hκ2 : Q ^ (-1 : ℝ) ≤ Q ^ (-min cw 1) := clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
  have hr2 : (0 : ℝ) ≤ r * 2 ^ a := by positivity
  have hQk : 0 ≤ Q ^ (-min cw 1) := Real.rpow_nonneg hQ0.le _
  have hCw0 : 0 ≤ max Cw 0 := le_max_right _ _
  calc 4 * ((B.card : ℝ) * (1 / (Ng : ℝ)) ^ dimP q.β) + 3 * ((Ng : ℝ) ^ dimP q.β *
        (18 * (dimP q.β : ℝ) / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * dimP q.β) / (δr * csampT q.β ε N)))
      ≤ 4 * (r * 2 ^ a * (2 * (max Cw 0 * Q ^ (-cw)))) + 3 * (2 * Q ^ (-1 : ℝ)) := by
        gcongr
    _ ≤ 4 * (r * 2 ^ a * (2 * (max Cw 0 * Q ^ (-min cw 1)))) + 3 * (2 * Q ^ (-min cw 1)) := by
        gcongr
    _ ≤ (8 * max Cw 0 + 6) * (r * 2 ^ a + 1) * Q ^ (-min cw 1) := by
        nlinarith [mul_nonneg hr2 (mul_nonneg hCw0 hQk), mul_nonneg hCw0 hQk,
          mul_nonneg hr2 hQk]

end CQuadData

end GelfondSarnak.PisotNumeration
