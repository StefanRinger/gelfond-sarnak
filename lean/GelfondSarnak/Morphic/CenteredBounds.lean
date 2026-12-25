import GelfondSarnak.Morphic.CenteredParts

/-!
# Cell sums of `G' − V`, the discarded classes, the two-ends exceptions

Paper, proof of Lemma d:integral-pair: "For this partition, `E_N(G' − V) → 0` in `L²`. On a
part its sum is a finite sum of progression sums of `A − V_A`, bounded by `O(N^{1−η₁})` in
Corollary b:aut-progressions." (`cellSum_centeredY_le`), "The upper density discarded is at
most `(a + a')H/L₀`" (`card_badClass_le`), and the counts of the two-ends exceptions at both
ends (`card_ends_le`).
-/

set_option autoImplicit false

open Filter ComplexConjugate Topology

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

section Rows

variable {K : ℕ} (hK : 2 ≤ K) {S' : Type} [Fintype S'] [DecidableEq S'] (A : Automaton K S')

open Classical in
/-- `G' − V`: the row of a kept class minus its orbit average, zero on discarded classes. -/
def centeredY (ΨG : ℕ → S' → ℂ) (a' bY L0 HG : ℕ) (n : ℕ) : ℂ :=
  if (bY + a' * n) % L0 + HG ≤ L0 then
    A.lsdOutput hK (ΨG ((bY + a' * n) % L0)) ((bY + a' * n) / L0) -
      rowMean hK A (ΨG ((bY + a' * n) % L0)) ((bY + a' * n) / L0)
  else 0

theorem norm_centeredY_le (ΨG : ℕ → S' → ℂ) (hΨb : ∀ e s, ‖ΨG e s‖ ≤ 1) (a' bY L0 HG n : ℕ) :
    ‖centeredY hK A ΨG a' bY L0 HG n‖ ≤ 2 := by
  unfold centeredY
  split_ifs
  · refine (norm_sub_le _ _).trans ?_
    have h1 : ‖A.lsdOutput hK (ΨG ((bY + a' * n) % L0)) ((bY + a' * n) / L0)‖ ≤ 1 := hΨb _ _
    have h2 := norm_rowMean_le hK A (ΨG ((bY + a' * n) % L0)) (hΨb _) ((bY + a' * n) / L0)
    linarith
  · simp

/-- On a cell `lo + t + L₀Q m` the sum of `G' − V` is a progression sum of one row minus its
orbit average. -/
theorem cellSum_centeredY_le (ΨG : ℕ → S' → ℂ) (CR sR : ℕ → ℝ) (hCR : ∀ e, 0 ≤ CR e)
    (hrow : ∀ e (W start step len : ℕ), 0 < step → (∀ m < len, start + step * m < K ^ W) →
      ‖∑ m ∈ Finset.range len,
        (A.lsdOutput hK (ΨG e) (start + step * m) - rowMean hK A (ΨG e) (start + step * m))‖ ≤
        CR e * ((K : ℝ) ^ W) ^ (1 - sR e))
    (a' bY L0 HG W N Q : ℕ) (ha' : 1 ≤ a') (hL0 : 1 ≤ L0) (hQ : 1 ≤ Q)
    (hW : ∀ n < N, (bY + a' * n) / L0 < K ^ W)
    (lo t len : ℕ) (hcell : ∀ m < len, lo + t + L0 * Q * m < N) :
    ‖∑ m ∈ Finset.range len, centeredY hK A ΨG a' bY L0 HG (lo + t + L0 * Q * m)‖ ≤
      ∑ e ∈ Finset.range L0, CR e * ((K : ℝ) ^ W) ^ (1 - sR e) := by
  classical
  have hnonneg : ∀ e ∈ Finset.range L0, 0 ≤ CR e * ((K : ℝ) ^ W) ^ (1 - sR e) :=
    fun e _ => mul_nonneg (hCR e) (Real.rpow_nonneg (by positivity) _)
  have e1 : ∀ m, bY + a' * (lo + t + L0 * Q * m) = (bY + a' * (lo + t)) + L0 * (a' * Q * m) := by
    intro m; ring
  have hterm : ∀ m, centeredY hK A ΨG a' bY L0 HG (lo + t + L0 * Q * m) =
      if (bY + a' * (lo + t)) % L0 + HG ≤ L0 then
        A.lsdOutput hK (ΨG ((bY + a' * (lo + t)) % L0))
            ((bY + a' * (lo + t)) / L0 + a' * Q * m) -
          rowMean hK A (ΨG ((bY + a' * (lo + t)) % L0)) ((bY + a' * (lo + t)) / L0 + a' * Q * m)
      else 0 := by
    intro m
    unfold centeredY
    rw [e1, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega)]
  rw [Finset.sum_congr rfl fun m _ => hterm m]
  split_ifs with hgood
  · set e₀ := (bY + a' * (lo + t)) % L0
    have he₀ : e₀ < L0 := Nat.mod_lt _ (by omega)
    have hstep : 0 < a' * Q := Nat.mul_pos (by omega) (by omega)
    refine (hrow e₀ W ((bY + a' * (lo + t)) / L0) (a' * Q) len hstep ?_).trans ?_
    · intro m hm
      have := hW _ (hcell m hm)
      rwa [e1, Nat.add_mul_div_left _ _ (by omega)] at this
    · exact Finset.single_le_sum hnonneg (Finset.mem_range.mpr he₀)
  · simp only [Finset.sum_const_zero, norm_zero]
    exact Finset.sum_nonneg hnonneg

/-- The two-ends exceptions among `[0, N)`. -/
theorem card_ends_le (a' bY L0 T W N : ℕ) (ha' : 1 ≤ a') (hL0 : 1 ≤ L0) :
    ((Finset.range N).filter fun n => EndsBad hK A T W ((bY + a' * n) / L0)).card ≤
      L0 * (((bY + a' * N) / L0 + 1) / K ^ T + 2) * (frameBad hK A T).card +
        L0 * (K ^ (W - T) * (frameBad hK A T).card) := by
  classical
  set Bd := frameBad hK A T
  have hKT : 1 ≤ K ^ T := Nat.one_le_pow _ _ (by omega)
  have hKW : 1 ≤ K ^ (W - T) := Nat.one_le_pow _ _ (by omega)
  have hsub : ((Finset.range N).filter fun n => EndsBad hK A T W ((bY + a' * n) / L0)) ⊆
      ((Finset.range N).filter fun n => (bY + a' * n) / L0 % K ^ T ∈ Bd) ∪
        ((Finset.range N).filter fun n => (bY + a' * n) / L0 / K ^ (W - T) ∈ Bd) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hn.2 with h | h
    · exact Or.inl ⟨hn.1, h⟩
    · exact Or.inr ⟨hn.1, h⟩
  have hlow : ((Finset.range N).filter fun n => (bY + a' * n) / L0 % K ^ T ∈ Bd).card ≤
      L0 * (((bY + a' * N) / L0 + 1) / K ^ T + 2) * Bd.card := by
    calc _ ≤ ((Finset.Ico bY (bY + a' * N)).filter fun v => v / L0 % K ^ T ∈ Bd).card :=
          card_affine_le (fun v => v / L0 % K ^ T ∈ Bd) a' bY N ha'
      _ ≤ L0 * ((Finset.range ((bY + a' * N) / L0 + 1)).filter fun h => h % K ^ T ∈ Bd).card :=
          card_div_le (fun h => h % K ^ T ∈ Bd) bY (a' * N) L0 hL0
      _ ≤ L0 * ((((bY + a' * N) / L0 + 1) / K ^ T + 2) * Bd.card) := by
          apply Nat.mul_le_mul_left
          have := card_mod_le 0 ((bY + a' * N) / L0 + 1) (K ^ T) hKT Bd
          simpa only [zero_add, Finset.range_eq_Ico] using this
      _ = _ := by ring
  have hhigh : ((Finset.range N).filter fun n => (bY + a' * n) / L0 / K ^ (W - T) ∈ Bd).card ≤
      L0 * (K ^ (W - T) * Bd.card) := by
    calc _ ≤ ((Finset.Ico bY (bY + a' * N)).filter fun v => v / L0 / K ^ (W - T) ∈ Bd).card :=
          card_affine_le (fun v => v / L0 / K ^ (W - T) ∈ Bd) a' bY N ha'
      _ ≤ L0 * ((Finset.range ((bY + a' * N) / L0 + 1)).filter
            fun h => h / K ^ (W - T) ∈ Bd).card :=
          card_div_le (fun h => h / K ^ (W - T) ∈ Bd) bY (a' * N) L0 hL0
      _ ≤ L0 * (K ^ (W - T) * Bd.card) :=
          Nat.mul_le_mul_left _ (card_quot_le _ _ hKW Bd)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add hlow hhigh

end Rows

/-- The discarded classes among `[0, N)`. -/
theorem card_badClass_le (a b L0 H N : ℕ) (ha : 1 ≤ a) (hL0 : 1 ≤ L0) :
    ((Finset.range N).filter fun n => ¬ ((b + a * n) % L0 + H ≤ L0)).card ≤
      (a * N / L0 + 2) * H := by
  classical
  set Bad := (Finset.range L0).filter fun r => L0 < r + H
  have hBad : Bad.card ≤ H := by
    calc Bad.card ≤ (Finset.Ico (L0 + 1 - H) L0).card := by
          apply Finset.card_le_card
          intro r hr
          simp only [Bad, Finset.mem_filter, Finset.mem_range] at hr
          simp only [Finset.mem_Ico]
          omega
      _ ≤ H := by rw [Nat.card_Ico]; omega
  calc _ ≤ ((Finset.Ico b (b + a * N)).filter fun v => ¬ (v % L0 + H ≤ L0)).card :=
        card_affine_le (fun v => ¬ (v % L0 + H ≤ L0)) a b N ha
    _ = ((Finset.Ico b (b + a * N)).filter fun v => v % L0 ∈ Bad).card := by
        congr 1
        apply Finset.filter_congr
        intro v _
        simp only [Bad, Finset.mem_filter, Finset.mem_range]
        have := Nat.mod_lt v (show 0 < L0 by omega)
        omega
    _ ≤ (a * N / L0 + 2) * Bad.card := card_mod_le b (a * N) L0 hL0 Bad
    _ ≤ (a * N / L0 + 2) * H := Nat.mul_le_mul_left _ hBad

/-- Power savings beat linear growth. -/
theorem eventually_rpow_le (C c₁ η s : ℝ) (hc₁ : 0 < c₁) (hη : 0 < η) (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, C * (c₁ * N) ^ (1 - s) ≤ η * N := by
  set κ := |C| * c₁ ^ (1 - s)
  have ht : Tendsto (fun N : ℕ => κ * ((N : ℝ) ^ (-s))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop).const_mul κ
    simpa using this
  filter_upwards [ht.eventually (gt_mem_nhds hη), eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsplit : (c₁ * N) ^ (1 - s) = c₁ ^ (1 - s) * ((N : ℝ) ^ (-s) * N) := by
    rw [Real.mul_rpow hc₁.le hNpos.le, sub_eq_add_neg, add_comm (1 : ℝ),
      Real.rpow_add hNpos, Real.rpow_one]
  calc C * (c₁ * N) ^ (1 - s) ≤ |C| * (c₁ * N) ^ (1 - s) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (by positivity) _)
    _ = κ * (N : ℝ) ^ (-s) * N := by rw [hsplit]; ring
    _ ≤ η * N := mul_le_mul_of_nonneg_right hN.le hNpos.le

end

end GelfondSarnak.Morphic
