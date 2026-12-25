import GelfondSarnak.PisotNumeration.COstLPrep

/-!
# Ostrowski local estimate: the two proportions of the lower bound

Paper, c:ostrowski-local (proof), for the Ostrowski words read along arguments which satisfy
test 2:

* `costl_copy_bound`: the bad-edge proportion of one copy in one slot (`O(QΔ)`), from the
  localization of the direction law, `costl_slot_circle` and `costl_slot_torus`;
* `costl_rep_bound`: the proportion of bases at which the retained characters differ from the
  flow model `B_c(y₀ + t v)` (test 2 moves the arguments by `≤ N^{-4}`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory GelfondSarnak

variable {a : ℕ → ℕ} {A : ℕ}

lemma costl_abs_add3 (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| :=
  (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans (le_of_eq (by ring))

open Classical in
/-- Paper, c:ostrowski-local (proof): the bad-edge proportion of one copy in one slot. -/
lemma costl_copy_bound (hb : Bounded a A) {ε N : ℝ} (hN : 0 < N) (hT : 0 < costlT ε N)
    {vi Δ D K ρq : ℝ} {argκ : ℤ → ℝ} (haff : COstLAffine a ε N vi argκ) {r' : ℕ}
    (hr1 : 1 ≤ r') {s b : ℤ}
    (hsb : 1 + (costlT ε N : ℝ) + |(s : ℝ)| + |(b : ℝ)| ≤ 3 * costlT ε N)
    (hΔ0 : 0 < Δ) (h9 : 9 * Δ ≤ 1) (hK : 0 ≤ K) (hρq : 0 ≤ ρq)
    (hN4 : N ^ (-4 : ℝ) ≤ Δ / 2)
    (hq : 2 ≤ r' → 2 * N ^ (-4 : ℝ) * q a (costlh a ε N r') < Δ)
    (hh : 2 ≤ r' → 1 ≤ costlh a ε N (r' - 1) ∧ costlh a ε N (r' - 1) < costlh a ε N r' ∧
      (q a (costlh a ε N r') : ℝ) / q a (costlh a ε N (r' - 1)) ≤ ρq)
    (hloc1 : r' = 1 → distZ ((b : ℝ) * vi) ≤ Δ)
    (hloc2 : 2 ≤ r' → ∀ k : Fin 2, distZ ((b : ℝ) * costcL a (costlh a ε N r') vi k) ≤ Δ)
    (hdisc : ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      |((((Icc 1 (costlT ε N)).filter (fun t : ℕ => Int.fract ((t : ℝ) * vi - b) < ℓ)).card :
        ℝ) / costlT ε N) - ℓ| ≤ D)
    (hsq : 2 ≤ r' → ∀ y : Fin 2 → ℝ, (((Icc 1 (costlT ε N)).filter (fun t : ℕ => ∀ k : Fin 2,
        Int.fract ((t : ℝ) * costcL a (costlh a ε N r') vi k - y k) <
          1 / (⌊1 / Δ⌋₊ : ℝ))).card : ℝ) / costlT ε N ≤ K) :
    (costlT ε N : ℝ)⁻¹ * ((range (costlT ε N)).filter (fun m : ℕ =>
      costlWin a ε N r' (alpha a * argκ (1 + (m : ℤ) + s + b)) ≠
        costlWin a ε N r' (alpha a * argκ (1 + (m : ℤ) + s)))).card ≤
      2 * q a (costlh a ε N 1) * (9 * Δ + D) +
        K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2 := by
  set T := costlT ε N with hTdef
  have hN0 : 0 ≤ N ^ (-4 : ℝ) := Real.rpow_nonneg hN.le _
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (hdisc 0 0 le_rfl zero_le_one)
  have hbc : 0 ≤ 2 * q a (costlh a ε N 1) * (9 * Δ + D) := by positivity
  have hbt : 0 ≤ K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2 := by positivity
  have hτ : ∀ m, m < T → |(((1 + (m : ℤ) + s : ℤ)) : ℝ)| ≤ 3 * (T : ℝ) ∧
      |(((1 + (m : ℤ) + s + b : ℤ)) : ℝ)| ≤ 3 * (T : ℝ) := by
    intro m hm
    have hmT : (m : ℝ) ≤ T := by exact_mod_cast hm.le
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast
    constructor
    · refine (costl_abs_add3 _ _ _).trans ?_
      rw [abs_one, abs_of_nonneg hm0]
      linarith [abs_nonneg (b : ℝ)]
    · refine (abs_add_le _ _).trans ?_
      refine (add_le_add (costl_abs_add3 _ _ _) le_rfl).trans ?_
      rw [abs_one, abs_of_nonneg hm0]
      linarith
  rcases (show r' = 1 ∨ 2 ≤ r' by omega) with h1 | h2
  · -- the first window, on the circle
    subst h1
    obtain ⟨η₃, k₃, hη₃, hk₃⟩ := costl_distZ_split (hloc1 rfl)
    have hc := costl_slot_circle (a := a) hb hT hΔ0 h9 hdisc (lo := costlh a ε N (1 - 1))
      (hi := costlh a ε N 1) (h := costlh a ε N 1) le_rfl
      (fun m => alpha a * argκ (1 + (m : ℤ) + s))
      (fun m => alpha a * argκ (1 + (m : ℤ) + s + b)) (alpha a * argκ 0 + s * vi)
      (fun m hm => by
        obtain ⟨η₁, k₁, hη₁, h₁⟩ := costl_affine_split haff (hτ m hm).1
        obtain ⟨η₂, k₂, hη₂, h₂⟩ := costl_affine_split haff (hτ m hm).2
        refine ⟨η₂ - η₁ + η₃, k₂ - k₁ + k₃, ?_, ?_⟩
        · refine (abs_add_le _ _).trans ?_
          refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
          linarith
        · rw [h₁, h₂]
          push_cast at hk₃ ⊢
          linear_combination hk₃)
      (fun m hm => by
        obtain ⟨η₁, k₁, hη₁, h₁⟩ := costl_affine_split haff (hτ m hm).1
        refine ⟨η₁, k₁, by linarith, ?_⟩
        rw [h₁]
        push_cast
        ring)
    unfold costlWin
    exact hc.trans (le_add_of_nonneg_right hbt)
  · -- a later window, on the torus
    obtain ⟨hlo, hlh, hrat⟩ := hh h2
    set lo := costlh a ε N (r' - 1)
    set h := costlh a ε N r'
    have hqh := hq h2
    choose η₃ k₃ hη₃ hk₃ using fun k => costl_distZ_split (hloc2 h2 k)
    have hlv := costl_lvec_le hb h
    have hc := costl_slot_torus (a := a) hb hlo hlh hT hΔ0 (by linarith) hK (costcL a h vi)
      (fun k => (alpha a * argκ 0 + s * vi) * lvec a h k) (hsq h2)
      (fun m => alpha a * argκ (1 + (m : ℤ) + s))
      (fun m => alpha a * argκ (1 + (m : ℤ) + s + b))
      (fun m hm => by
        obtain ⟨η₁, k₁, hη₁, h₁⟩ := costl_affine_split haff (hτ m hm).1
        obtain ⟨η₂, k₂, hη₂, h₂⟩ := costl_affine_split haff (hτ m hm).2
        refine ⟨fun k => (k₂ - k₁) * lInt a h k + k₃ k, ?_⟩
        rw [pi_norm_lt_iff (by positivity)]
        intro k
        have e : ((alpha a * argκ (1 + (m : ℤ) + s + b)) • lvec a h -
            (alpha a * argκ (1 + (m : ℤ) + s)) • lvec a h -
              castZ2 (fun k => (k₂ - k₁) * lInt a h k + k₃ k)) k =
            η₃ k + (η₂ - η₁) * lvec a h k := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, castZ2]
          rw [h₁, h₂]
          push_cast
          rw [← costl_lvec_int]
          have := hk₃ k
          simp only [costcL] at this
          push_cast at this ⊢
          linear_combination this
        rw [e, Real.norm_eq_abs]
        refine lt_of_le_of_lt (abs_add_le _ _) ?_
        rw [abs_mul]
        have h3 : |η₂ - η₁| ≤ 2 * N ^ (-4 : ℝ) := by
          refine (abs_sub _ _).trans ?_; linarith
        have h4 : |η₂ - η₁| * |lvec a h k| ≤ 2 * N ^ (-4 : ℝ) * q a h :=
          mul_le_mul h3 (hlv k) (abs_nonneg _) (by positivity)
        linarith [hη₃ k])
      (fun m hm => by
        obtain ⟨η₁, k₁, hη₁, h₁⟩ := costl_affine_split haff (hτ m hm).1
        refine ⟨fun k => k₁ * lInt a h k, fun k => ?_⟩
        have e : ((alpha a * argκ 0 + s * vi) * lvec a h k +
            ((m + 1 : ℕ) : ℝ) * costcL a h vi k) -
              (alpha a * argκ (1 + (m : ℤ) + s) * lvec a h k - ((k₁ * lInt a h k : ℤ) : ℝ)) =
            -(η₁ * lvec a h k) := by
          rw [h₁]
          push_cast
          rw [← costl_lvec_int]
          simp only [costcL]
          ring
        rw [e, abs_neg, abs_mul]
        have h4 : |η₁| * |lvec a h k| ≤ N ^ (-4 : ℝ) * q a h :=
          mul_le_mul hη₁ (hlv k) (abs_nonneg _) hN0
        linarith)
    unfold costlWin
    refine hc.trans ?_
    have hrat' : (q a h : ℝ) / q a lo ≤ ρq := hrat
    have : K * (88 * (A + 7) + 1) * (q a h / q a lo) * (4 * Δ + 2 * Δ) / Δ ^ 2 ≤
        K * (88 * (A + 7) + 1) * ρq * (4 * Δ + 2 * Δ) / Δ ^ 2 := by
      gcongr
    linarith

/-- Paper, c:ostrowski-local (proof): the retained characters agree with the flow model
`B_c(y₀ + t v)` except for a proportion `O(r q_h (N^{-4} + D))` of bases. -/
lemma costl_rep_bound (hb : Bounded a A) {ε N : ℝ} (hN : 0 < N) (hT : 0 < costlT ε N)
    (hN3 : 3 * N ^ (-4 : ℝ) ≤ 1) {v D : ℝ}
    (hdisc : ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      |((((Icc 1 (costlT ε N)).filter (fun t : ℕ => Int.fract ((t : ℝ) * v - b) < ℓ)).card :
        ℝ) / costlT ε N) - ℓ| ≤ D)
    (h : ℕ) {r : ℕ} (θ : Fin r → ℝ) (argj : Fin r → ℤ → ℝ)
    (haff : ∀ j, COstLAffine a ε N v (argj j)) (Rf : ℤ → ℂ)
    (hR : ∀ τ, Rf τ = ∏ j, eR (θ j * (costcZ a h (alpha a * argj j τ) : ℝ)))
    (y₀ : ℝ) (c : Fin r → ℝ) (hc : ∀ j, y₀ + c j = alpha a * argj j 0) {s : ℤ}
    (hs : (costlT ε N : ℝ) + |(s : ℝ)| ≤ 3 * costlT ε N) :
    (costlT ε N : ℝ)⁻¹ * ((Icc 1 (costlT ε N)).filter (fun m : ℕ =>
      Rf ((m : ℤ) + s) ≠ costcB a h θ c (y₀ + (((m : ℤ) + s : ℤ) : ℝ) * v))).card ≤
      r * (2 * q a h * (3 * N ^ (-4 : ℝ) + D)) := by
  classical
  set T := costlT ε N with hTdef
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hN0 : 0 < N ^ (-4 : ℝ) := Real.rpow_pos_of_pos hN _
  have hsub : (Icc 1 T).filter (fun m : ℕ =>
      Rf ((m : ℤ) + s) ≠ costcB a h θ c (y₀ + (((m : ℤ) + s : ℤ) : ℝ) * v)) ⊆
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
    unfold costcB at hne
    have hex : ∃ j, eR (θ j * (costcZ a h (alpha a * argj j ((m : ℤ) + s)) : ℝ)) ≠
        eR (θ j * (costcZ a h (y₀ + (((m : ℤ) + s : ℤ) : ℝ) * v + c j) : ℝ)) := by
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
    have hZ : costcZ a h (alpha a * argj j ((m : ℤ) + s)) ≠ costcZ a h model := by
      intro hZ
      apply hj
      rw [hmod, hZ]
    have hcell : cellIndex a h (model + η) ≠ cellIndex a h model := by
      intro hcell
      apply hZ
      rw [hact, costk_Z_add_int hb]
      exact costl_Z_of_cell hb hcell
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
        Rf ((m : ℤ) + s) ≠ costcB a h θ c (y₀ + (((m : ℤ) + s : ℤ) : ℝ) * v))).card ≤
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

end GelfondSarnak.PisotNumeration.COst
