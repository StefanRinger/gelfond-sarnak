import GelfondSarnak.PisotNumeration.COstLCore

/-!
# Ostrowski local estimate: bad edges of one slot

Paper, c:ostrowski-local (proof): "Apply c:ostrowski-cell with `δ = 3Δ`. For `i ≠ g` the first
window is a level-zero cell. The arc discrepancy bound then gives `O(QΔ)`. For later windows,
cover the boundary `δ`-neighbourhood by `O(Q/Δ)` translated squares of side `Δ`. Each has
probability `O(Δ²)`, so the bad-edge proportion is again `O(QΔ)`."

* `costl_slot_circle`: the first window (`r = 1`), on the circle;
* `costl_slot_torus`: the later windows, on the torus `𝕋²` through `L_{h_r}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory GelfondSarnak

variable {a : ℕ → ℕ} {A : ℕ}

lemma costl_distZ_split {x δ : ℝ} (hx : distZ x ≤ δ) : ∃ (η : ℝ) (k : ℤ), |η| ≤ δ ∧ x = η + k :=
  ⟨x - round x, round x, hx, by ring⟩

/-- The shift `m ↦ m + 1` from `[0, T)` to `[1, T]`. -/
lemma costl_card_shift {T : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ((range T).filter (fun m => P (m + 1))).card ≤ ((Icc 1 T).filter P).card := by
  refine card_le_card_of_injOn (fun m => m + 1) (fun m hm => ?_) (fun m _ m' _ h => by
    simpa using h)
  obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
  rw [mem_range] at hm1
  show m + 1 ∈ (Icc 1 T).filter P
  exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hm2⟩

open Classical in
/-- Paper, c:ostrowski-local (proof): bad edges of the first window on the circle. -/
lemma costl_slot_circle (hb : Bounded a A) {T : ℕ} (hT : 0 < T) {v D Δ : ℝ} (hΔ0 : 0 < Δ)
    (h9 : 9 * Δ ≤ 1)
    (hdisc : ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      |(((Icc 1 T).filter (fun t : ℕ => Int.fract ((t : ℝ) * v - b) < ℓ)).card : ℝ) / T - ℓ| ≤
        D)
    {lo hi h : ℕ} (hhi : hi ≤ h) (X X' : ℕ → ℝ) (y : ℝ)
    (hclose : ∀ m, m < T → ∃ (η : ℝ) (k : ℤ), |η| ≤ 2 * Δ ∧ X' m = X m + η + k)
    (hX : ∀ m, m < T → ∃ (η : ℝ) (k : ℤ), |η| ≤ Δ ∧ X m = y + ((m + 1 : ℕ) : ℝ) * v + η + k) :
    (T : ℝ)⁻¹ * ((range T).filter (fun m => costlWord a lo hi (X' m) ≠
      costlWord a lo hi (X m))).card ≤ 2 * q a h * (9 * Δ + D) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hsub : ∀ m, m < T → costlWord a lo hi (X' m) ≠ costlWord a lo hi (X m) →
      ∃ e ∈ costlEnds a h, ∃ n : ℤ, |y + ((m + 1 : ℕ) : ℝ) * v - (e + n)| ≤ 3 * Δ := by
    intro m hmT hne
    obtain ⟨η, k, hη, hX'⟩ := hclose m hmT
    obtain ⟨η₁, k₁, hη₁, hXm⟩ := hX m hmT
    have hc : cellIndex a h (X m + η) ≠ cellIndex a h (X m) := by
      intro hc
      apply hne
      rw [hX']
      refine costl_word_of_cell hb hhi ?_
      rw [costk_cellIndex_add_int hb]; exact hc
    obtain ⟨e, he, n, hn⟩ := costl_cell_ne hb hc
    refine ⟨e, he, n - k₁, ?_⟩
    rw [show X m + η - X m = η by ring, hXm] at hn
    have e1 : y + ((m + 1 : ℕ) : ℝ) * v - (e + ((n - k₁ : ℤ) : ℝ)) =
        (y + ((m + 1 : ℕ) : ℝ) * v + η₁ + k₁ - (e + n)) - η₁ := by push_cast; ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    linarith
  have hcount := costl_count_near hT (by positivity : (0 : ℝ) < 3 * Δ) (by linarith) hdisc
    (costlEnds a h) y
  have hcard : ((range T).filter (fun m => costlWord a lo hi (X' m) ≠
      costlWord a lo hi (X m))).card ≤ ((Icc 1 T).filter (fun t : ℕ => ∃ e ∈ costlEnds a h,
        ∃ n : ℤ, |y + t * v - (e + n)| ≤ 3 * Δ)).card := by
    refine (card_le_card fun m hm => ?_).trans (costl_card_shift (fun t : ℕ => ∃ e ∈ costlEnds a h,
        ∃ n : ℤ, |y + t * v - (e + n)| ≤ 3 * Δ))
    obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
    exact mem_filter.2 ⟨hm1, hsub m (mem_range.1 hm1) hm2⟩
  have hE := costl_ends_card (a := a) h
  have hEr : ((costlEnds a h).card : ℝ) ≤ 2 * q a h := by exact_mod_cast hE
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (hdisc 0 0 le_rfl zero_le_one)
  calc (T : ℝ)⁻¹ * ((range T).filter (fun m => costlWord a lo hi (X' m) ≠
        costlWord a lo hi (X m))).card ≤ (T : ℝ)⁻¹ * ((Icc 1 T).filter (fun t : ℕ =>
          ∃ e ∈ costlEnds a h, ∃ n : ℤ, |y + t * v - (e + n)| ≤ 3 * Δ)).card :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
    _ = (((Icc 1 T).filter (fun t : ℕ => ∃ e ∈ costlEnds a h, ∃ n : ℤ,
          |y + t * v - (e + n)| ≤ 3 * Δ)).card : ℝ) / T := by rw [inv_mul_eq_div]
    _ ≤ (costlEnds a h).card * (3 * (3 * Δ) + D) := hcount
    _ ≤ 2 * q a h * (9 * Δ + D) := by
        rw [show 3 * (3 * Δ) + D = 9 * Δ + D by ring]
        exact mul_le_mul_of_nonneg_right hEr (by positivity)

open Classical in
/-- Paper, c:ostrowski-local (proof): bad edges of a later window on the torus. -/
lemma costl_slot_torus (hb : Bounded a A) {lo h : ℕ} (hlo : 1 ≤ lo) (hlh : lo < h) {T : ℕ}
    (hT : 0 < T) {Δ K : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 1 / 2) (hK : 0 ≤ K) (W y₀ : Fin 2 → ℝ)
    (hsq : ∀ y : Fin 2 → ℝ, (((Icc 1 T).filter (fun t : ℕ => ∀ k : Fin 2,
        Int.fract ((t : ℝ) * W k - y k) < 1 / (⌊1 / Δ⌋₊ : ℝ))).card : ℝ) / T ≤ K)
    (X X' : ℕ → ℝ)
    (hclose : ∀ m, m < T → ∃ n : Fin 2 → ℤ,
      ‖X' m • lvec a h - X m • lvec a h - castZ2 n‖ < 3 * Δ)
    (hX : ∀ m, m < T → ∃ n : Fin 2 → ℤ, ∀ k : Fin 2,
      |(y₀ k + ((m + 1 : ℕ) : ℝ) * W k) - (X m * lvec a h k - n k)| < Δ) :
    (T : ℝ)⁻¹ * ((range T).filter (fun m => costlWord a lo h (X' m) ≠
      costlWord a lo h (X m))).card ≤
        K * (88 * (A + 7) + 1) * (q a h / q a lo) * (4 * Δ + 2 * Δ) / Δ ^ 2 := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hsub : ∀ m, m < T → costlWord a lo h (X' m) ≠ costlWord a lo h (X m) →
      y₀ + ((m + 1 : ℕ) : ℝ) • W ∈ costlNearB a lo h (4 * Δ) := by
    intro m hmT hne
    obtain ⟨n, hn⟩ := hclose m hmT
    have hin : X m • lvec a h ∈ costlNearB a lo h (3 * Δ) := by
      by_contra hc
      exact hne (costl_torus_word hb hlo hlh hn hc)
    obtain ⟨n₁, hn₁⟩ := hX m hmT
    have h1 := costl_nearB_periodic hin n₁
    have h2 := costl_nearB_mono (y := y₀ + ((m + 1 : ℕ) : ℝ) • W) h1 (ρ := Δ) fun k => by
      have := hn₁ k
      simpa [castZ2] using this
    rwa [show 3 * Δ + Δ = 4 * Δ by ring] at h2
  have hcount := costl_count_nearB hb hlo hlh hT hΔ0 hΔ (by positivity : (0 : ℝ) < 4 * Δ) hK
    W y₀ hsq
  have hcard : ((range T).filter (fun m => costlWord a lo h (X' m) ≠
      costlWord a lo h (X m))).card ≤ ((Icc 1 T).filter (fun t : ℕ =>
        y₀ + (t : ℝ) • W ∈ costlNearB a lo h (4 * Δ))).card := by
    refine (card_le_card fun m hm => ?_).trans (costl_card_shift (fun t : ℕ =>
        y₀ + (t : ℝ) • W ∈ costlNearB a lo h (4 * Δ)))
    obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
    exact mem_filter.2 ⟨hm1, hsub m (mem_range.1 hm1) hm2⟩
  calc (T : ℝ)⁻¹ * ((range T).filter (fun m => costlWord a lo h (X' m) ≠
        costlWord a lo h (X m))).card ≤ (T : ℝ)⁻¹ * ((Icc 1 T).filter (fun t : ℕ =>
          y₀ + (t : ℝ) • W ∈ costlNearB a lo h (4 * Δ))).card :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
    _ = _ := by rw [inv_mul_eq_div]
    _ ≤ _ := hcount

end GelfondSarnak.PisotNumeration.COst
