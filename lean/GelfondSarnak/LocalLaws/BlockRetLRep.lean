import GelfondSarnak.LocalLaws.BlockRetLCore
import GelfondSarnak.PisotNumeration.COstLConcB

/-!
# Retained first-window functions: the lower bound with explicit errors

Paper, c:ostrowski-local (proof) for unit-modulus discarded factors, with the retained factor
of the distinguished group kept as a bounded function `ret` of the first window `[0, h_1)`
(Section `cllt:block-transfer`):

* `brl_rep_bound`: the retained functions agree with the flow model `B(y₀ + t v)` (`brlB`) except
  for a proportion `O(r q_h (N^{-4} + D))` of bases; only the `O(q_h)` endpoints of the level-`h`
  cells enter (`costl_word_of_cell`);
* `brl_unit_bound`: the lower bound with explicit errors and the retained cube `brlCubeA`.

Adapted from `PisotNumeration/COstLConcA.lean` (`costl_rep_bound`) and `PisotNumeration/COstLConcB.lean`
(`costl_unit_bound`); the bad-edge proportion `costl_copy_bound` is used unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-- The first lower window is the word on `[0, h_1)`. -/
lemma brl_win_one (a : ℕ → ℕ) (ε N x : ℝ) :
    costlWin a ε N 1 x = costlWord a 0 (costlh a ε N 1) x := by
  unfold costlWin
  rw [Nat.sub_self, costl_h_zero]

/-- Paper, c:ostrowski-local (proof): the retained characters agree with the flow model
`B_c(y₀ + t v)` except for a proportion `O(r q_h (N^{-4} + D))` of bases. -/
lemma brl_rep_bound (hb : Bounded a A) {ε N : ℝ} (hN : 0 < N) (hT : 0 < costlT ε N)
    (hN3 : 3 * N ^ (-4 : ℝ) ≤ 1) {v D : ℝ}
    (hdisc : ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      |((((Icc 1 (costlT ε N)).filter (fun t : ℕ => Int.fract ((t : ℝ) * v - b) < ℓ)).card :
        ℝ) / costlT ε N) - ℓ| ≤ D)
    (h : ℕ) {r : ℕ} (G : Fin r → List ℕ → ℂ) (argj : Fin r → ℤ → ℝ)
    (haff : ∀ j, COstLAffine a ε N v (argj j)) (Rf : ℤ → ℂ)
    (hR : ∀ τ, Rf τ = ∏ j, G j (costlWord a 0 h (alpha a * argj j τ)))
    (y₀ : ℝ) (c : Fin r → ℝ) (hc : ∀ j, y₀ + c j = alpha a * argj j 0) {s : ℤ}
    (hs : (costlT ε N : ℝ) + |(s : ℝ)| ≤ 3 * costlT ε N) :
    (costlT ε N : ℝ)⁻¹ * ((Icc 1 (costlT ε N)).filter (fun m : ℕ =>
      Rf ((m : ℤ) + s) ≠ brlB a h G c (y₀ + (((m : ℤ) + s : ℤ) : ℝ) * v))).card ≤
      r * (2 * q a h * (3 * N ^ (-4 : ℝ) + D)) := by
  classical
  set T := costlT ε N with hTdef
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hN0 : 0 < N ^ (-4 : ℝ) := Real.rpow_pos_of_pos hN _
  have hsub : (Icc 1 T).filter (fun m : ℕ =>
      Rf ((m : ℤ) + s) ≠ brlB a h G c (y₀ + (((m : ℤ) + s : ℤ) : ℝ) * v)) ⊆
      univ.biUnion fun j : Fin r => (Icc 1 T).filter (fun m : ℕ => ∃ e ∈ costlEnds a h,
        ∃ n : ℤ, |(alpha a * argj j 0 + s * v) + m * v - (e + n)| ≤ N ^ (-4 : ℝ)) := by
    intro m hm
    obtain ⟨hmI, hne⟩ := mem_filter.1 hm
    have hmT : (m : ℝ) ≤ T := by exact_mod_cast (mem_Icc.1 hmI).2
    have hτ : |(((m : ℤ) + s : ℤ) : ℝ)| ≤ 3 * (T : ℝ) := by
      push_cast
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (Nat.cast_nonneg m)]
      linarith
    rw [hR] at hne
    unfold brlB at hne
    have hex : ∃ j, G j (costlWord a 0 h (alpha a * argj j ((m : ℤ) + s))) ≠
        G j (costlWord a 0 h (y₀ + (((m : ℤ) + s : ℤ) : ℝ) * v + c j)) := by
      by_contra hall
      push Not at hall
      exact hne (prod_congr rfl fun j _ => hall j)
    obtain ⟨j, hj⟩ := hex
    refine mem_biUnion.2 ⟨j, mem_univ j, mem_filter.2 ⟨hmI, ?_⟩⟩
    obtain ⟨η, k, hη, hk⟩ := costl_affine_split (haff j) hτ
    set model := alpha a * argj j 0 + s * v + m * v with hmodel
    have hmod : y₀ + (((m : ℤ) + s : ℤ) : ℝ) * v + c j = model := by
      rw [hmodel]; push_cast; linarith [hc j]
    have hact : alpha a * argj j ((m : ℤ) + s) = (model + η) + k := by
      rw [hk, hmodel]; push_cast; ring
    have hZ : costlWord a 0 h (alpha a * argj j ((m : ℤ) + s)) ≠ costlWord a 0 h model := by
      intro hZ
      apply hj
      rw [hmod, hZ]
    have hcell : cellIndex a h (model + η) ≠ cellIndex a h model := by
      intro hcell
      apply hZ
      rw [hact, brl_word_add_int hb]
      exact costl_word_of_cell hb le_rfl hcell
    obtain ⟨e, he, n, hn⟩ := costl_cell_ne hb hcell
    refine ⟨e, he, n, ?_⟩
    rw [show model + η - model = η by ring] at hn
    exact hn.trans hη
  have hcount : ∀ j : Fin r, (T : ℝ)⁻¹ * ((Icc 1 T).filter (fun m : ℕ => ∃ e ∈ costlEnds a h,
      ∃ n : ℤ, |(alpha a * argj j 0 + s * v) + m * v - (e + n)| ≤ N ^ (-4 : ℝ))).card ≤
        2 * q a h * (3 * N ^ (-4 : ℝ) + N ^ (-4 : ℝ) * 0 + D) := by
    intro j
    have := costl_count_near hT hN0 hN3 hdisc (costlEnds a h) (alpha a * argj j 0 + s * v)
    have hE : ((costlEnds a h).card : ℝ) ≤ 2 * q a h := by exact_mod_cast costl_ends_card h
    have hD : 0 ≤ D := le_trans (abs_nonneg _) (hdisc 0 0 le_rfl zero_le_one)
    rw [inv_mul_eq_div]
    refine this.trans ?_
    rw [mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right hE (by positivity)
  calc (T : ℝ)⁻¹ * ((Icc 1 T).filter (fun m : ℕ =>
        Rf ((m : ℤ) + s) ≠ brlB a h G c (y₀ + (((m : ℤ) + s : ℤ) : ℝ) * v))).card ≤
      (T : ℝ)⁻¹ * ∑ j : Fin r, (((Icc 1 T).filter (fun m : ℕ => ∃ e ∈ costlEnds a h,
        ∃ n : ℤ, |(alpha a * argj j 0 + s * v) + m * v - (e + n)| ≤ N ^ (-4 : ℝ))).card : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ = ∑ j : Fin r, (T : ℝ)⁻¹ * (((Icc 1 T).filter (fun m : ℕ => ∃ e ∈ costlEnds a h,
        ∃ n : ℤ, |(alpha a * argj j 0 + s * v) + m * v - (e + n)| ≤ N ^ (-4 : ℝ))).card : ℝ) :=
        mul_sum _ _ _
    _ ≤ ∑ _j : Fin r, 2 * q a h * (3 * N ^ (-4 : ℝ) + N ^ (-4 : ℝ) * 0 + D) :=
        sum_le_sum fun j _ => hcount j
    _ = r * (2 * q a h * (3 * N ^ (-4 : ℝ) + D)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

open Classical in
/-- Paper, c:ostrowski-lower-bound (unit-modulus discarded factors, explicit errors). -/
lemma brl_unit_bound (hb : Bounded a A) {ε N : ℝ} (hN : 0 < N) {ng : ℕ} {g₀ : Fin ng}
    {Cp : Type} [Fintype Cp] [DecidableEq Cp] {grp : Cp → Fin ng}
    {vel : Fin ng → ℝ} {arg : Cp → ℤ → ℝ}
    (haff : ∀ κ, COstLAffine a ε N (vel (grp κ)) (arg κ))
    {F : Cp → COstRFactors} (hF : ∀ κ r w, ‖(F κ).disc r w‖ = 1)
    (hret : ∀ κ w, ‖(F κ).ret w‖ ≤ 1)
    {r : ℕ} {e : Fin r → Cp} (he : Function.Injective e)
    (hg : ∀ j, grp (e j) = g₀) (hs : ∀ κ, grp κ = g₀ → ∃ j, e j = κ) (κ₀ : Cp)
    (hJ : 0 < costlJ g₀ ε)
    {Δ B₀ D K ρq : ℝ} (hΔ0 : 0 < Δ) (h9 : 9 * Δ ≤ 1) (hJΔ : 2 * (costlJ g₀ ε : ℝ) * Δ ≤ 1)
    (hB₀ : 0 ≤ B₀) (hK : 0 ≤ K) (hρq : 0 ≤ ρq) (hT : 0 < costlT ε N)
    (hrange : 1 + (costlT ε N : ℝ) + ((costlJ g₀ ε : ℝ) + 1) * costcP (costlQ ε N) ≤
      3 * costlT ε N)
    (hN4 : N ^ (-4 : ℝ) ≤ Δ / 2) (hN3 : 3 * N ^ (-4 : ℝ) ≤ 1)
    (hq : ∀ r', 2 ≤ r' → r' ≤ costlH ε → 2 * N ^ (-4 : ℝ) * q a (costlh a ε N r') < Δ)
    (hh : ∀ r', 2 ≤ r' → r' ≤ costlH ε → 1 ≤ costlh a ε N (r' - 1) ∧
      costlh a ε N (r' - 1) < costlh a ε N r' ∧
      (q a (costlh a ε N r') : ℝ) / q a (costlh a ε N (r' - 1)) ≤ ρq)
    (hlaw1 : ∀ i, i ≠ g₀ →
      DirLaw (costcP (costlQ ε N)) (fun _ : Fin 1 => vel i) (vel g₀) Δ B₀)
    (hlaw2 : ∀ r', 2 ≤ r' → r' ≤ costlH ε → ∀ i,
      DirLaw (costcP (costlQ ε N)) (costcL a (costlh a ε N r') (vel i)) (vel g₀) Δ B₀)
    (hdisc : ∀ (i : Fin ng) (b ℓ : ℝ), 0 ≤ ℓ → ℓ ≤ 1 →
      |((((Icc 1 (costlT ε N)).filter (fun t : ℕ => Int.fract ((t : ℝ) * vel i - b) < ℓ)).card :
        ℝ) / costlT ε N) - ℓ| ≤ D)
    (hsq : ∀ r', 2 ≤ r' → r' ≤ costlH ε → ∀ (i : Fin ng) (y : Fin 2 → ℝ),
      (((Icc 1 (costlT ε N)).filter (fun t : ℕ => ∀ k : Fin 2,
        Int.fract ((t : ℝ) * costcL a (costlh a ε N r') (vel i) k - y k) <
          1 / (⌊1 / Δ⌋₊ : ℝ))).card : ℝ) / costlT ε N ≤ K) :
    ‖cupMean (costlT ε N) (fun t =>
        ∏ κ, costrLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t))‖ ^ (2 ^ costlJ g₀ ε) ≤
      (2 * B₀ * ⌊1 / Δ⌋₊) ^ costlJ g₀ ε *
          brlCubeA a (costlh a ε N 1) (fun j => (F (e j)).ret)
            (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) (costlJ g₀ ε) +
        2 * (2 ^ costlJ g₀ ε * r * (2 * q a (costlh a ε N 1)) *
          (costlJ g₀ ε * (1 / ⌊1 / Δ⌋₊))) +
        (⌊1 / Δ⌋₊ * D + 2 ^ costlJ g₀ ε * r * (2 * q a (costlh a ε N 1)) *
          (2 / ⌊1 / Δ⌋₊ + D)) +
        2 * (2 ^ costlJ g₀ ε * (r * (2 * q a (costlh a ε N 1) * (3 * N ^ (-4 : ℝ) + D)))) +
        2 * (costlJ g₀ ε * (2 ^ costlJ g₀ ε * (Fintype.card Cp *
          (2 * q a (costlh a ε N 1) * (9 * Δ + D) +
            K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2)))) +
        vdError (costlJ g₀ ε) (costcP (costlQ ε N)) (costlT ε N) := by
  set Q := costlQ ε N with hQ
  set T := costlT ε N with hTdef
  set P := costcP Q with hP
  set J := costlJ g₀ ε with hJdef
  set h₁ := costlh a ε N 1 with hh₁
  set n := ⌊1 / Δ⌋₊ with hn
  obtain ⟨hn0, hu1, hu2, hnle⟩ := costl_mesh_bounds hΔ0 (by linarith : Δ ≤ 1 / 2)
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (hdisc g₀ 0 0 le_rfl zero_le_one)
  set sl := costlSlot g₀ ε with hsl
  -- the direction laws of the slots
  have hlaw : ∀ j : Fin J, ∃ E : Finset ℕ, E.Nonempty ∧ E ⊆ Icc 1 P ∧
      (∀ p ∈ E, ∀ p' ∈ E, ((sl j).2 = 1 → distZ (((p : ℝ) - p') * vel (sl j).1) ≤ Δ) ∧
        (2 ≤ (sl j).2 → ∀ k : Fin 2, distZ (((p : ℝ) - p') *
          costcL a (costlh a ε N (sl j).2) (vel (sl j).1) k) ≤ Δ)) ∧
      ∀ b : ℝ, pairProb E (vel g₀) b Δ ≤ B₀ := by
    intro j
    obtain ⟨h1, hH', hng⟩ := costl_slot_props g₀ ε j
    by_cases hr1 : (sl j).2 = 1
    · have hi : (sl j).1 ≠ g₀ := fun hi => hng ⟨hi, hr1⟩
      obtain ⟨E, hE1, hE2, hE3, hE4⟩ := hlaw1 _ hi
      exact ⟨E, hE1, hE2, fun p hp p' hp' => ⟨fun _ => hE3 p hp p' hp' 0,
        fun h2 => by rw [hr1] at h2; norm_num at h2⟩, hE4⟩
    · have h2 : 2 ≤ (sl j).2 := by
        have h1' : 1 ≤ (sl j).2 := h1
        omega
      obtain ⟨E, hE1, hE2, hE3, hE4⟩ := hlaw2 _ h2 hH' (sl j).1
      exact ⟨E, hE1, hE2, fun p hp p' hp' => ⟨fun h => absurd h hr1,
        fun _ k => hE3 p hp p' hp' k⟩, hE4⟩
  choose E hEne hEP hloc hpair using hlaw
  set p : Fin J → FiniteLaw (Fin P) := fun j => costlUnif (E j) (hEne j) (hEP j) with hp
  set law := FiniteLaw.independent (fun j => (p j).prod (p j)) with hlawdef
  have hsupp : ∀ w : Fin J → Fin P × Fin P, law.weight w ≠ 0 → ∀ j,
      ((sl j).2 = 1 → distZ (((drawDifference (w j) : ℤ) : ℝ) * vel (sl j).1) ≤ Δ) ∧
      (2 ≤ (sl j).2 → ∀ k : Fin 2, distZ (((drawDifference (w j) : ℤ) : ℝ) *
        costcL a (costlh a ε N (sl j).2) (vel (sl j).1) k) ≤ Δ) := by
    intro w hw j
    have hj := costl_independent_support _ hw j
    have h12 : (p j).weight (w j).1 * (p j).weight (w j).2 ≠ 0 := hj
    rw [costl_drawDifference_cast]
    exact hloc j _ (costl_unif_support (left_ne_zero_of_mul h12)) _
      (costl_unif_support (right_ne_zero_of_mul h12))
  -- the retained and discarded factors
  set R : ℤ → ℂ := fun τ => ∏ κ, (if grp κ = g₀ then
    (F κ).ret (costlWord a 0 h₁ (alpha a * arg κ τ)) else 1) with hR
  set U : Fin J → ℤ → ℂ := fun j τ => ∏ κ ∈ univ.filter (fun κ => grp κ = (sl j).1),
    (F κ).disc (sl j).2 (costlWin a ε N (sl j).2 (alpha a * arg κ τ)) with hU
  have hprod : ∀ t : ℤ, ∏ κ, costrLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t) =
      R t * ∏ j, U j t := by
    intro t
    simp only [costrLowerValue, brl_win_one]
    rw [prod_mul_distrib, costl_prod_slots g₀ ε grp
      (fun κ r => (F κ).disc r (costlWin a ε N r (alpha a * arg κ t))),
      costl_prod_enum g₀ ε (fun s => ∏ κ ∈ univ.filter (fun κ => grp κ = s.1),
        (F κ).disc s.2 (costlWin a ε N s.2 (alpha a * arg κ t))), mul_comm]
  have hcup : cupMean T (fun t => ∏ κ, costrLowerValue a g₀ ε N (grp κ) (F κ) (arg κ t)) =
      cupMean T (fun t => R t * ∏ j, U j t) := by
    unfold cupMean; congr 1; exact sum_congr rfl fun t _ => hprod t
  rw [hcup]
  have hR1 : ∀ y, ‖R y‖ ≤ 1 := by
    intro y; simp only [hR]; rw [norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun κ _ => ?_
    split_ifs
    · exact hret _ _
    · simp
  have hU1 : ∀ j y, ‖U j y‖ = 1 := by
    intro j y; simp only [hU]; rw [norm_prod]; exact prod_eq_one fun κ _ => hF _ _ _
  have hJn : (J : ℝ) * (1 / n) ≤ 1 := by
    have : (J : ℝ) * (1 / n) ≤ J * (2 * Δ) :=
      mul_le_mul_of_nonneg_left hu2 (Nat.cast_nonneg J)
    linarith
  have harc : ∀ (j : Fin J) (b : ℝ), ((p j).prod (p j)).real (fun pp =>
      if Int.fract (((drawDifference pp : ℤ) : ℝ) * vel g₀ - b) < 1 / (n : ℝ) then 1 else 0)
        ≤ 2 * B₀ := by
    intro j b
    refine (costl_unif_arc (hEne j) (hEP j) (vel g₀) b (1 / n)).trans ?_
    refine (costl_pairProb_double _ _ _ hu2).trans ?_
    linarith [hpair j b, hpair j (b + Δ)]
  have hbc : 0 ≤ 2 * q a h₁ * (9 * Δ + D) +
      K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2 := by positivity
  have hbad : ∀ w : Fin J → Fin P × Fin P, law.weight w ≠ 0 →
      ∀ (j : Fin J) (ω : Finset (Fin J)), j ∉ ω →
        (T : ℝ)⁻¹ * ((range T).filter (fun m : ℕ =>
          U j (1 + (m : ℤ) + ∑ i ∈ ω, drawDifference (w i)) ≠
            U j (1 + (m : ℤ) + ∑ i ∈ ω, drawDifference (w i) + drawDifference (w j)))).card ≤
          Fintype.card Cp * (2 * q a h₁ * (9 * Δ + D) +
            K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2) := by
    intro w hw j ω _
    set s := ∑ i ∈ ω, drawDifference (w i) with hsdef
    set b := drawDifference (w j) with hbdef
    obtain ⟨hr1, hrH, -⟩ := costl_slot_props g₀ ε j
    have hsb : 1 + (T : ℝ) + |(s : ℝ)| + |(b : ℝ)| ≤ 3 * T := by
      have h1 := costl_draw_sum_abs w ω
      have h2 := costl_draw_abs (w j)
      linarith
    set fib := univ.filter (fun κ => grp κ = (sl j).1) with hfib
    have hsub : (range T).filter (fun m : ℕ => U j (1 + (m : ℤ) + s) ≠ U j (1 + (m : ℤ) + s + b))
        ⊆ fib.biUnion (fun κ => (range T).filter (fun m : ℕ =>
          costlWin a ε N (sl j).2 (alpha a * arg κ (1 + (m : ℤ) + s + b)) ≠
            costlWin a ε N (sl j).2 (alpha a * arg κ (1 + (m : ℤ) + s)))) := by
      intro m hm
      obtain ⟨hmr, hne⟩ := mem_filter.1 hm
      by_contra hc
      apply hne
      simp only [hU]
      refine prod_congr rfl fun κ hκ => ?_
      have hk : ¬ (costlWin a ε N (sl j).2 (alpha a * arg κ (1 + (m : ℤ) + s + b)) ≠
          costlWin a ε N (sl j).2 (alpha a * arg κ (1 + (m : ℤ) + s))) := fun h =>
        hc (mem_biUnion.2 ⟨κ, hκ, mem_filter.2 ⟨hmr, h⟩⟩)
      push Not at hk
      rw [hk]
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    calc (T : ℝ)⁻¹ * ((range T).filter (fun m : ℕ =>
          U j (1 + (m : ℤ) + s) ≠ U j (1 + (m : ℤ) + s + b))).card ≤
        (T : ℝ)⁻¹ * ∑ κ ∈ fib, (((range T).filter (fun m : ℕ =>
          costlWin a ε N (sl j).2 (alpha a * arg κ (1 + (m : ℤ) + s + b)) ≠
            costlWin a ε N (sl j).2 (alpha a * arg κ (1 + (m : ℤ) + s)))).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ = ∑ κ ∈ fib, (T : ℝ)⁻¹ * (((range T).filter (fun m : ℕ =>
          costlWin a ε N (sl j).2 (alpha a * arg κ (1 + (m : ℤ) + s + b)) ≠
            costlWin a ε N (sl j).2 (alpha a * arg κ (1 + (m : ℤ) + s)))).card : ℝ) :=
          mul_sum _ _ _
      _ ≤ ∑ _κ ∈ fib, (2 * q a h₁ * (9 * Δ + D) +
            K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2) := by
          refine sum_le_sum fun κ hκ => ?_
          have hκ' : grp κ = (sl j).1 := (mem_filter.1 hκ).2
          have haffκ := haff κ
          rw [hκ'] at haffκ
          exact costl_copy_bound hb hN hT haffκ hr1 hsb hΔ0 h9 hK hρq hN4
            (fun h2 => hq _ h2 hrH) (fun h2 => hh _ h2 hrH) (hsupp w hw j).1 (hsupp w hw j).2
            (hdisc (sl j).1) (fun h2 => hsq _ h2 hrH (sl j).1)
      _ ≤ Fintype.card Cp * (2 * q a h₁ * (9 * Δ + D) +
            K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hbc
          exact_mod_cast card_le_univ fib
  have hrep : ∀ w : Fin J → Fin P × Fin P, law.weight w ≠ 0 → ∀ ω : Finset (Fin J),
      (T : ℝ)⁻¹ * ((Icc 1 T).filter (fun m : ℕ =>
        R ((m : ℤ) + ∑ i ∈ ω, drawDifference (w i)) ≠
          brlB a h₁ (fun j => (F (e j)).ret) (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0))
            (alpha a * arg κ₀ 0 + (((m : ℤ) + ∑ i ∈ ω, drawDifference (w i) : ℤ) : ℝ) *
              vel g₀))).card ≤ r * (2 * q a h₁ * (3 * N ^ (-4 : ℝ) + D)) := by
    intro w _ ω
    have h1 := costl_draw_sum_abs w ω
    refine brl_rep_bound hb hN hT hN3 (hdisc g₀) h₁ (fun j => (F (e j)).ret)
      (fun j τ => arg (e j) τ) (fun j => by have := haff (e j); rwa [hg j] at this) R
      (fun τ => costl_prod_retained he hg hs _) (alpha a * arg κ₀ 0)
      (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) (fun j => by ring) ?_
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    nlinarith
  have hcore := brl_core hb hJ hT p R hR1 U hU1 h₁ (fun j w => hret (e j) w)
    (fun j => alpha a * (arg (e j) 0 - arg κ₀ 0)) (alpha a * arg κ₀ 0) (vel g₀) hD (hdisc g₀)
    hn0 hJn (by positivity) harc hbad hrep
  refine hcore.trans (le_of_eq ?_)
  ring

end GelfondSarnak.LocalLaws
