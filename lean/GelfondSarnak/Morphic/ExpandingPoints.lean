import GelfondSarnak.Morphic.ExpandingGraphs
import GelfondSarnak.Morphic.ExpandingValues

/-!
# Points with margins near a given parameter

Paper, proof of Proposition d:translation-configurations when `ρ > 1`: "At depth `k` replace
each by the midpoint of the longest cut-free piece in the interval of length `24δΛ^{-k}`
centered there. Each stream has consecutive cuts separated by at least that length, so there
are at most two interior cuts in the combined streams, and the new point has the required
margins."

* `exists_marginPoint_near`: a point with depth-`k` margins within `12δΛ^{-k}` of `t`;
* `marginPoint_cellIdx`: its positions are the cells of its coordinates.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable {D : MorphicPresentation}

set_option maxHeartbeats 1000000 in
/-- A point with depth-`k` margins within `12δΛ^{-k}` of `t`. -/
theorem exists_marginPoint_near {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hP : D.PerronVec a₀ Λ r) {rmin δ : ℝ} (hrmin : ∀ c, D.Active a₀ c → rmin ≤ r c)
    {Dm p q : ℕ} (hDm : 1 ≤ Dm) (hp : 1 ≤ p) (hpq : p < q)
    (hδ : 24 * ((Dm : ℝ) * q) * δ = rmin) (hδpos : 0 < δ)
    {A B : D.Letter} (hA : D.Active a₀ A) (hB : D.Active a₀ B) {b₁ b₂ j₀ j₁ : ℝ}
    (hX₁ : ∀ t ∈ Ioo j₀ j₁, 0 < (Dm * p : ℝ) * t + b₁ ∧ (Dm * p : ℝ) * t + b₁ < r A)
    (hX₂ : ∀ t ∈ Ioo j₀ j₁, 0 < (Dm * q : ℝ) * t + b₂ ∧ (Dm * q : ℝ) * t + b₂ < r B)
    (k : ℕ) {t : ℝ} (ht₀ : j₀ < t - 12 * δ / Λ ^ k) (ht₁ : t + 12 * δ / Λ ^ k < j₁) :
    ∃ x : CellPt D.Letter, D.MarginPoint a₀ Dm p q Λ δ r A B b₁ b₂ j₀ j₁ k x ∧
      |x.t - t| ≤ 12 * δ / Λ ^ k := by
  have hΛ := hP.pos_Λ
  have hΛk : 0 < Λ ^ k := pow_pos hΛ k
  have hDm' : (1 : ℝ) ≤ Dm := by exact_mod_cast hDm
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  set P1 : ℝ := (Dm : ℝ) * p with hP1def
  set Q1 : ℝ := (Dm : ℝ) * q with hQ1def
  have hP1 : 0 < P1 := mul_pos (by linarith) (by linarith)
  have hQ1 : 0 < Q1 := mul_pos (by linarith) (by linarith)
  have hPQ : P1 ≤ Q1 := mul_le_mul_of_nonneg_left hpq'.le (by positivity)
  set wk : ℝ := 24 * δ / Λ ^ k with hwk
  have hwk0 : 0 < wk := by positivity
  have hhalf : wk / 2 = 12 * δ / Λ ^ k := by rw [hwk]; ring
  set u : ℝ := t - wk / 2 with hu
  have hu0 : j₀ < u := by rw [hu, hhalf]; exact ht₀
  have hu1 : u + wk < j₁ := by
    have : u + wk = t + 12 * δ / Λ ^ k := by rw [hu, ← hhalf]; ring
    rw [this]; exact ht₁
  have hα₁w : Λ ^ k * P1 * wk = 24 * P1 * δ := by rw [hwk]; field_simp
  have hα₂w : Λ ^ k * Q1 * (wk / 2) = 12 * Q1 * δ := by rw [hwk]; field_simp; ring
  have hPδ : P1 * δ ≤ Q1 * δ := mul_le_mul_of_nonneg_right hPQ hδpos.le
  have hQδ : 0 < Q1 * δ := mul_pos hQ1 hδpos
  have h24P : 24 * P1 * δ ≤ rmin := by
    rw [← hδ]
    linarith
  have h12Q : 12 * Q1 * δ ≤ rmin := by
    rw [← hδ]
    linarith
  -- stream 1 on `[u, u + wk]`
  have hX₁u := hX₁ u ⟨hu0, by linarith⟩
  have hX₁w := hX₁ (u + wk) ⟨by linarith, hu1⟩
  have m1 := mul_pos hΛk hX₁u.1
  have m2 := mul_lt_mul_of_pos_left hX₁u.2 hΛk
  have m3 := mul_lt_mul_of_pos_left hX₁w.2 hΛk
  have hF₁0 : (0 : ℝ) ≤ Λ ^ k * P1 * u + Λ ^ k * b₁ := by linarith
  have hF₁1 : Λ ^ k * P1 * u + Λ ^ k * b₁ < 0 + Λ ^ k * r A := by linarith
  obtain ⟨a0, e0, hC0, ha0, he0⟩ :=
    D.blockCell_cover hP.zero hP.eig hA (h := k) (base := 0) hF₁0 hF₁1
  obtain ⟨s, a', e', hus, hsw, hC', ha', he'⟩ :=
    one_cut (C := D.BlockCell a₀ r k A 0) (α := Λ ^ k * P1) (c := Λ ^ k * b₁) (u := u)
      (w := wk) (mul_pos hΛk hP1) hwk0.le hC0 ha0 he0 (fun he => by
        obtain ⟨e'', hC'', he''⟩ := D.blockCell_next hP.zero hP.nonneg hP.eig hrmin hA hC0
          (by linarith)
        exact ⟨e'', hC'', by linarith⟩)
  -- stream 2 on `[s, s + wk/2]`
  have hX₂s := hX₂ s ⟨by linarith, by linarith⟩
  have hX₂w := hX₂ (s + wk / 2) ⟨by linarith, by linarith⟩
  have n1 := mul_pos hΛk hX₂s.1
  have n2 := mul_lt_mul_of_pos_left hX₂s.2 hΛk
  have n3 := mul_lt_mul_of_pos_left hX₂w.2 hΛk
  have hF₂0 : (0 : ℝ) ≤ Λ ^ k * Q1 * s + Λ ^ k * b₂ := by linarith
  have hF₂1 : Λ ^ k * Q1 * s + Λ ^ k * b₂ < 0 + Λ ^ k * r B := by linarith
  obtain ⟨a1, e1, hC1, ha1, he1⟩ :=
    D.blockCell_cover hP.zero hP.eig hB (h := k) (base := 0) hF₂0 hF₂1
  obtain ⟨s', a'', e'', hss', hsw', hC'', ha'', he''⟩ :=
    one_cut (C := D.BlockCell a₀ r k B 0) (α := Λ ^ k * Q1) (c := Λ ^ k * b₂) (u := s)
      (w := wk / 2) (mul_pos hΛk hQ1) (by linarith) hC1 ha1 he1 (fun he => by
        obtain ⟨e₂, hC₂, he₂⟩ := D.blockCell_next hP.zero hP.nonneg hP.eig hrmin hB hC1
          (by linarith)
        exact ⟨e₂, hC₂, by linarith⟩)
  obtain ⟨jA, βA, hjA, hβA, ha'eq, he'eq⟩ := hC'
  obtain ⟨jB, βB, hjB, hβB, ha''eq, he''eq⟩ := hC''
  rw [zero_add] at ha'eq ha''eq
  -- the point
  set t' : ℝ := s' + wk / 8 with ht'
  have hrad : 2 * δ / Λ ^ k = wk / 12 := by rw [hwk]; ring
  have hmono₁ : ∀ x y, x ≤ y → Λ ^ k * P1 * x + Λ ^ k * b₁ ≤ Λ ^ k * P1 * y + Λ ^ k * b₁ :=
    fun x y hxy => by
      have := mul_le_mul_of_nonneg_left hxy (mul_pos hΛk hP1).le
      linarith
  have hmono₂ : ∀ x y, x ≤ y → Λ ^ k * Q1 * x + Λ ^ k * b₂ ≤ Λ ^ k * Q1 * y + Λ ^ k * b₂ :=
    fun x y hxy => by
      have := mul_le_mul_of_nonneg_left hxy (mul_pos hΛk hQ1).le
      linarith
  have e₁ : ∀ x, Λ ^ k * (P1 * x + b₁) = Λ ^ k * P1 * x + Λ ^ k * b₁ := fun x => by ring
  have e₂ : ∀ x, Λ ^ k * (Q1 * x + b₂) = Λ ^ k * Q1 * x + Λ ^ k * b₂ := fun x => by ring
  refine ⟨⟨t', jA, jB, βA, βB⟩, marginPoint_of_endpoints hΛ hβA hβB hjA hjB ?_ ?_ ?_ ?_ ?_ ?_,
    ?_⟩
  · show j₀ ≤ t' - 2 * δ / Λ ^ k
    rw [hrad]; linarith
  · show t' + 2 * δ / Λ ^ k ≤ j₁
    rw [hrad]; linarith
  · show D.rowVal (D.prefixRow k A jA) r ≤ Λ ^ k * (P1 * (t' - 2 * δ / Λ ^ k) + b₁)
    rw [hrad, e₁, ← ha'eq]
    exact ha'.trans (hmono₁ _ _ (by linarith))
  · show Λ ^ k * (P1 * (t' + 2 * δ / Λ ^ k) + b₁) ≤ D.rowVal (D.prefixRow k A jA) r + r βA
    rw [hrad, e₁, ← ha'eq, ← he'eq]
    exact (hmono₁ _ _ (by linarith)).trans he'
  · show D.rowVal (D.prefixRow k B jB) r ≤ Λ ^ k * (Q1 * (t' - 2 * δ / Λ ^ k) + b₂)
    rw [hrad, e₂, ← ha''eq]
    exact ha''.trans (hmono₂ _ _ (by linarith))
  · show Λ ^ k * (Q1 * (t' + 2 * δ / Λ ^ k) + b₂) ≤ D.rowVal (D.prefixRow k B jB) r + r βB
    rw [hrad, e₂, ← ha''eq, ← he''eq]
    exact (hmono₂ _ _ (by linarith)).trans he''
  · show |t' - t| ≤ 12 * δ / Λ ^ k
    rw [← hhalf, abs_le]
    constructor <;> linarith

/-- The positions of a point with margins are the cells of its two coordinates. -/
theorem marginPoint_cellIdx {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hP : D.PerronVec a₀ Λ r) {δ : ℝ} (hδpos : 0 < δ) {Dm p q : ℕ} (hDm : 1 ≤ Dm) (hp : 1 ≤ p)
    (hpq : p < q) {A B : D.Letter} {b₁ b₂ j₀ j₁ : ℝ} {k : ℕ} {x : CellPt D.Letter}
    (hx : D.MarginPoint a₀ Dm p q Λ δ r A B b₁ b₂ j₀ j₁ k x) :
    D.cellIdx a₀ r k A (Λ ^ k * ((Dm * p : ℝ) * x.t + b₁)) = x.i₁ ∧
      D.cellIdx a₀ r k B (Λ ^ k * ((Dm * q : ℝ) * x.t + b₂)) = x.i₂ := by
  obtain ⟨h1, h2, h3, h4, _, h7⟩ := hx
  have hΛk : 0 < Λ ^ k := pow_pos hP.pos_Λ k
  have hDm' : (1 : ℝ) ≤ Dm := by exact_mod_cast hDm
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hP1 : 0 < (Dm : ℝ) * p := mul_pos (by linarith) (by linarith)
  have hQ1 : 0 < (Dm : ℝ) * q := mul_pos (by linarith) (by linarith)
  have hrad : 0 < 2 * δ / Λ ^ k := by positivity
  obtain ⟨l1, -, l3, -⟩ := h7 x.t (by simp; positivity)
  obtain ⟨-, u2, -, u4⟩ := h7 (x.t + 2 * δ / Λ ^ k) (by
    rw [add_sub_cancel_left, abs_of_pos hrad])
  have ea : Λ ^ k * ((Dm * p : ℝ) * (x.t + 2 * δ / Λ ^ k) + b₁) =
      Λ ^ k * ((Dm * p : ℝ) * x.t + b₁) + (Dm * p : ℝ) * (2 * δ) := by
    field_simp
    ring
  have eb : Λ ^ k * ((Dm * q : ℝ) * (x.t + 2 * δ / Λ ^ k) + b₂) =
      Λ ^ k * ((Dm * q : ℝ) * x.t + b₂) + (Dm * q : ℝ) * (2 * δ) := by
    field_simp
    ring
  have hpd : 0 < (Dm * p : ℝ) * (2 * δ) := by positivity
  have hqd : 0 < (Dm * q : ℝ) * (2 * δ) := by positivity
  rw [ea] at u2
  rw [eb] at u4
  exact ⟨cellIdx_eq hP ⟨x.β₁, h3, h1, l1, by linarith⟩,
    cellIdx_eq hP ⟨x.β₂, h4, h2, l3, by linarith⟩⟩

end MorphicPresentation

end

end GelfondSarnak.Morphic
