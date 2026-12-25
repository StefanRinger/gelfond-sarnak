import GelfondSarnak.LocalLaws.MixedSparseBCore

/-!
# Mixed laws: weights of height windows for mixed modes

Paper, proof of Lemma `cllt:sparse` (`appendices/pisot-laws.tex`): "there are at most
`O_q(log D)` possible heights since the interval has length `6 log D` and we use two fixed
arithmetic grids. Each costs at most `(log L)^{10}` in modes." Here: the weight of the modes of
`M` with height in `[x, x + Δ]` is at most `(Δ/log φ + Δ/log q + 2) W` when every level carries
weight at most `W`. Also: elementary facts about `D₁ = ⌊exp((log L)³)⌋` and the passage from
lists to the tuples of `MixedSparseBakerStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open scoped BigOperators
open Classical

namespace SparseB

/-- `φ > 1` (copied from `mixedPhi_gt_one` in `MixedInversion.lean`). -/
theorem phi_gt_one : 1 < mixedPhi := by
  unfold mixedPhi
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem log_phi_pos : 0 < Real.log mixedPhi := Real.log_pos phi_gt_one

theorem log_q_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log (q : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < q))

/-- The number of naturals in `[u, v]` is at most `v − u + 1`. -/
theorem card_Icc_ceil_floor_le (u v : ℝ) (huv : u ≤ v) :
    ((Finset.Icc ⌈u⌉₊ ⌊v⌋₊).card : ℝ) ≤ v - u + 1 := by
  rw [Nat.card_Icc]
  by_cases hv : 0 ≤ v
  · rcases le_or_gt ⌈u⌉₊ (⌊v⌋₊ + 1) with h | h
    · rw [Nat.cast_sub h]
      push_cast
      have h1 := Nat.floor_le hv
      have h2 := Nat.le_ceil u
      linarith
    · rw [Nat.sub_eq_zero_of_le h.le]
      simp only [Nat.cast_zero]
      linarith
  · have hv' : v < 0 := lt_of_not_ge hv
    rw [Nat.floor_of_nonpos hv'.le, Nat.ceil_eq_zero.2 (by linarith)]
    simp only [zero_add, Nat.sub_zero, Nat.cast_one]
    linarith

/-- The weight of a height window (paper: "two fixed arithmetic grids"). -/
theorem mixed_win_le (q : ℕ) (hq : 2 ≤ q) (M : Finset MixedMode) (ω : MixedMode → ℝ)
    (hω : ∀ μ, 0 ≤ ω μ) (W : ℝ)
    (hW : ∀ ℓ : Bool × ℕ, ∑ μ ∈ M.filter (fun μ => μ.level = ℓ), ω μ ≤ W) (x Δ : ℝ)
    (hΔ : 0 ≤ Δ) :
    ∑ ν ∈ M, (if x ≤ ν.height q ∧ ν.height q ≤ x + Δ then ω ν else 0) ≤
      (Δ / Real.log mixedPhi + Δ / Real.log q + 2) * W := by
  have hlφ := log_phi_pos
  have hlq := log_q_pos hq
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun μ _ => hω μ).trans (hW (false, 0))
  set Zs := Finset.Icc ⌈x / Real.log mixedPhi⌉₊ ⌊(x + Δ) / Real.log mixedPhi⌋₊ with hZs
  set Os := Finset.Icc ⌈x / Real.log q⌉₊ ⌊(x + Δ) / Real.log q⌋₊ with hOs
  set Lev : Finset (Bool × ℕ) :=
    Zs.image (fun h => (false, h)) ∪ Os.image (fun j => (true, j)) with hLev
  have hmaps : ∀ ν ∈ M.filter (fun ν => x ≤ ν.height q ∧ ν.height q ≤ x + Δ),
      ν.level ∈ Lev := by
    intro ν hν
    rw [Finset.mem_filter] at hν
    obtain ⟨-, h1, h2⟩ := hν
    cases ν with
    | zeck h a b =>
      simp only [MixedMode.height] at h1 h2
      apply Finset.mem_union_left
      refine Finset.mem_image.2 ⟨h, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
      · exact Nat.ceil_le.2 ((div_le_iff₀ hlφ).2 h1)
      · exact Nat.le_floor ((le_div_iff₀ hlφ).2 h2)
    | ord j c =>
      simp only [MixedMode.height] at h1 h2
      apply Finset.mem_union_right
      refine Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
      · exact Nat.ceil_le.2 ((div_le_iff₀ hlq).2 h1)
      · exact Nat.le_floor ((le_div_iff₀ hlq).2 h2)
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hZc : (Zs.card : ℝ) ≤ Δ / Real.log mixedPhi + 1 := by
    have := card_Icc_ceil_floor_le (x / Real.log mixedPhi) ((x + Δ) / Real.log mixedPhi)
      (by gcongr; linarith)
    rw [show (x + Δ) / Real.log mixedPhi - x / Real.log mixedPhi = Δ / Real.log mixedPhi by
      ring] at this
    exact this
  have hOc : (Os.card : ℝ) ≤ Δ / Real.log q + 1 := by
    have := card_Icc_ceil_floor_le (x / Real.log q) ((x + Δ) / Real.log q)
      (by gcongr; linarith)
    rw [show (x + Δ) / Real.log q - x / Real.log q = Δ / Real.log q by ring] at this
    exact this
  have hLc : (Lev.card : ℝ) ≤ Zs.card + Os.card := by
    exact_mod_cast (Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le)
  calc ∑ ℓ ∈ Lev, ∑ ν ∈ M.filter (fun ν => x ≤ ν.height q ∧ ν.height q ≤ x + Δ) with
          ν.level = ℓ, ω ν
      ≤ ∑ ℓ ∈ Lev, W := by
        refine Finset.sum_le_sum fun ℓ _ => le_trans ?_ (hW ℓ)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hω _)
        intro ν hν
        simp only [Finset.mem_filter] at hν ⊢
        exact ⟨hν.1.1, hν.2⟩
    _ = Lev.card * W := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Δ / Real.log mixedPhi + 1 + (Δ / Real.log q + 1)) * W := by
        refine mul_le_mul_of_nonneg_right ?_ hW0
        linarith
    _ = (Δ / Real.log mixedPhi + Δ / Real.log q + 2) * W := by ring

/-! ## `D₁ = ⌊exp((log L)³)⌋` -/

theorem mixedD1_le (L : ℝ) : (mixedD1 L : ℝ) ≤ Real.exp (Real.log L ^ 3) :=
  Nat.floor_le (Real.exp_pos _).le

theorem le_mixedD1 (L : ℝ) (n : ℕ) (h : (n : ℝ) ≤ Real.exp (Real.log L ^ 3)) :
    n ≤ mixedD1 L :=
  Nat.le_floor h

theorem log_mixedD1_le (L : ℝ) (hD : 1 ≤ (mixedD1 L : ℝ)) :
    Real.log (mixedD1 L) ≤ Real.log L ^ 3 := by
  have := Real.log_le_log (by linarith) (mixedD1_le L)
  rwa [Real.log_exp] at this

/-! ## Lists and tuples -/

theorem sum_getElem_eq (v : List MixedMode) (f : MixedMode → ℝ) :
    ∑ i : Fin v.length, f v[i.val] = (v.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  have h := List.map_ofFn (f := fun i : Fin v.length => v[i.val]) (g := f)
  rw [List.ofFn_getElem] at h
  rw [h]
  rfl

end SparseB

end GelfondSarnak.LocalLaws
