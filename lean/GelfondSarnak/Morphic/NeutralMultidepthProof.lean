import GelfondSarnak.Morphic.NeutralGeometry

/-!
# Lemma d:neutral-multidepth from Lemma d:neutral-diameters

Paper, subsection d:returns, case `ρ = 1`.

* `neutralDiam`: the neutral prefix diameter `D_k(z) = max_a max_{P,P'} |(P − P')g(S^{-k}z)|` over
  active letters `a` and prefix rows `P, P'` of `σ^k(a)` before active occurrences;
* `NeutralDiameters` (proved in `NeutralIteration.lean` from its lower half): Lemma
  d:neutral-diameters, (d:neutral-size), (d:neutral-lip), (d:neutral-level);
* `complete_cell_of_type`, `marginPoint_in_block`: the geometry of the proof of
  Lemma d:neutral-multidepth (a complete cell of every active type inside a long joint cell
  interval; endpoints in its depth-`k` cells with joint margins);
* `neutralMultidepth_of`: Lemma d:neutral-multidepth.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- An active position of `σ^k(a)`. -/
def ActPos (a₀ : D.Letter) (k : ℕ) (a : D.Letter) (j : ℕ) : Prop :=
  ∃ β, (D.letterIter k a)[j]? = some β ∧ D.Active a₀ β

open Classical in
/-- The triples `(a, j, j')` of an active letter and two active positions of `σ^k(a)`. -/
def diamTriples (a₀ : D.Letter) (k : ℕ) : Finset (Σ _ : D.Letter, ℕ × ℕ) :=
  (Finset.univ.filter (D.Active a₀)).sigma fun a =>
    ((Finset.range (D.letterIter k a).length) ×ˢ (Finset.range (D.letterIter k a).length)).filter
      fun jj => D.ActPos a₀ k a jj.1 ∧ D.ActPos a₀ k a jj.2

/-- `|(P_k(a, j) − P_k(a, j'))g(S^{-k}w)|`. -/
def prefDiff {n : ℕ} (k : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (w : Fin n → ℂ)
    (x : Σ _ : D.Letter, ℕ × ℕ) : ℝ :=
  |∑ c, ((D.prefixRow k x.1 x.2.1 c : ℝ) - D.prefixRow k x.1 x.2.2 c) *
    gCol v (rotZ ζ (-(k : ℤ)) w) c|

/-- Paper, Lemma d:neutral-diameters:
`D_k(z) = max_{a∈𝓒} max_{P,P'∈Pref_k(a)} |(P − P')g(S^{-k}z)|`, with the prefix rows before active
occurrences. -/
def neutralDiam (a₀ : D.Letter) {n : ℕ} (k : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ)
    (w : Fin n → ℂ) : ℝ :=
  if hne : (D.diamTriples a₀ k).Nonempty then
    (D.diamTriples a₀ k).sup' hne (D.prefDiff k ζ v w) else 0

theorem le_neutralDiam {a₀ : D.Letter} {n : ℕ} {k : ℕ} {ζ : Fin n → ℂ}
    {v : Fin n → D.Letter → ℂ} {w : Fin n → ℂ} {x : Σ _ : D.Letter, ℕ × ℕ}
    (hx : x ∈ D.diamTriples a₀ k) : D.prefDiff k ζ v w x ≤ D.neutralDiam a₀ k ζ v w := by
  unfold neutralDiam
  rw [dif_pos ⟨x, hx⟩]
  exact Finset.le_sup' _ hx

theorem exists_eq_neutralDiam {a₀ : D.Letter} {n : ℕ} {k : ℕ} {ζ : Fin n → ℂ}
    {v : Fin n → D.Letter → ℂ} {w : Fin n → ℂ} (hne : (D.diamTriples a₀ k).Nonempty) :
    ∃ x ∈ D.diamTriples a₀ k, D.prefDiff k ζ v w x = D.neutralDiam a₀ k ζ v w := by
  unfold neutralDiam
  rw [dif_pos hne]
  obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' hne (D.prefDiff k ζ v w)
  exact ⟨x, hx, hxeq.symm⟩

theorem mem_diamTriples {a₀ : D.Letter} {k : ℕ} {a β β' : D.Letter} {j j' : ℕ}
    (ha : D.Active a₀ a) (hj : (D.letterIter k a)[j]? = some β) (hβ : D.Active a₀ β)
    (hj' : (D.letterIter k a)[j']? = some β') (hβ' : D.Active a₀ β') :
    (⟨a, (j, j')⟩ : Σ _ : D.Letter, ℕ × ℕ) ∈ D.diamTriples a₀ k := by
  classical
  have hl : ∀ {i : ℕ} {γ : D.Letter}, (D.letterIter k a)[i]? = some γ →
      i < (D.letterIter k a).length := fun {i γ} h => by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  simp only [diamTriples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_product, Finset.mem_range]
  exact ⟨ha, ⟨hl hj, hl hj'⟩, ⟨β, hj, hβ⟩, ⟨β', hj', hβ'⟩⟩

/-- An active letter occurs in `σ^m(c)` for every active `c` and `m ≥ 1` (positive active
block). -/
theorem active_mem_letterIter (hD : D.Decorated) {a₀ c a : D.Letter} (hc : D.Active a₀ c)
    (ha : D.Active a₀ a) {m : ℕ} (hm : 1 ≤ m) : a ∈ D.letterIter m c := by
  have hreach : D.Reaches c a := D.reaches_trans hc.2 ha.1
  have h1 : a ∈ D.subst c := (D.reaches_iff_mem_subst hD.2.1).mp hreach
  rw [D.mem_subst_iff_occurrences, ← hD.2.1 m c hm] at h1
  simpa [occurrences] using h1

end MorphicPresentation

open MorphicPresentation

/-- Statement, proved (`neutralDiameters_of` in `NeutralIteration.lean`, from the lower half
`NeutralDiameterLower`, itself proved, `neutralDiameterLower_holds` in `NeutralLower.lean`). Paper,
subsection d:returns, Lemma d:neutral-diameters: "If `ρ = 1`, let
`D_k(z) = max_{a∈𝓒} max_{P,P'∈Pref_k(a)} |(P − P')g(S^{-k}z)|`. There are `c > 0`, `C₁ < ∞` such
that, uniformly in `z`, (d:neutral-size) `ck ≤ D_k(z) ≤ C₁k` (`k` sufficiently large),
(d:neutral-lip) `|D_k(z) − D_k(z')| ≤ C₁k‖z − z'‖_∞`, (d:neutral-level) `D_k(z) ≤ D_{k−L}(z) + C₁L`
(`1 ≤ L ≤ k`)." Here for spectral data with `ρ = 1` and `z, z' ∈ Z`, prefix rows before active
occurrences, and all three bounds for `k` beyond a threshold. -/
def NeutralDiameters : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν], Ergodic D.orbitShift ν →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ →
    ∀ (n : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ), D.ReturnSpectralData a₀ Λ 1 ζ v →
    ∃ (c C₁ : ℝ) (k₁ : ℕ), 0 < c ∧ ∀ k : ℕ, k₁ ≤ k → ∀ z ∈ orbitZ ζ, ∀ z' ∈ orbitZ ζ,
      c * k ≤ D.neutralDiam a₀ k ζ v z ∧ D.neutralDiam a₀ k ζ v z ≤ C₁ * k ∧
      |D.neutralDiam a₀ k ζ v z - D.neutralDiam a₀ k ζ v z'| ≤ C₁ * k * ‖z - z'‖ ∧
      ∀ L : ℕ, 1 ≤ L → L ≤ k →
        D.neutralDiam a₀ k ζ v z ≤ D.neutralDiam a₀ (k - L) ζ v z + C₁ * L

namespace MorphicPresentation

variable {D : MorphicPresentation}

/-- Paper, proof of Lemma d:neutral-multidepth: "Choose a fixed `L` so large that every such
interval contains complete depth-`L` cells of all active types, by the mesh bound and
primitivity." If the stream `Λ^m(Pt + o)` covers at least `2r₊` over `[s, s + w]` at depth
`m = l + L₁`, then for every active `a` and `L > L₁` there is a complete depth-`(l+L)` cell of
type `a` inside. -/
theorem complete_cell_of_type (hD : D.Decorated) {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0) (hrnn : ∀ c, 0 ≤ r c)
    (heig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b)
    (hΛ : 0 < Λ) {rp : ℝ} (hrp : ∀ c, r c ≤ rp) (hrp0 : 0 < rp)
    {A a : D.Letter} (hA : D.Active a₀ A) (ha : D.Active a₀ a) {P o s w : ℝ} {l L₁ L : ℕ}
    (hL : L₁ + 1 ≤ L) (h0 : 0 ≤ P * s + o) (hrA : P * (s + w) + o ≤ r A)
    (hlen : 2 * rp ≤ Λ ^ (l + L₁) * (P * (s + w) + o) - Λ ^ (l + L₁) * (P * s + o)) :
    ∃ π : ℕ, (D.letterIter (l + L) A)[π]? = some a ∧
      Λ ^ (l + L) * (P * s + o) ≤ D.rowVal (D.prefixRow (l + L) A π) r ∧
      D.rowVal (D.prefixRow (l + L) A π) r + r a ≤ Λ ^ (l + L) * (P * (s + w) + o) := by
  set m := l + L₁ with hm
  have hΛm : 0 < Λ ^ m := pow_pos hΛ m
  set x := Λ ^ m * (P * s + o) + rp with hx
  have hx0 : 0 ≤ x := by have := mul_nonneg hΛm.le h0; linarith
  have hxA : x < Λ ^ m * r A := by
    have := mul_le_mul_of_nonneg_left hrA hΛm.le
    linarith
  obtain ⟨π₁, c, hπ₁, hc, h1, h2⟩ := D.exists_cell hr0 heig hA m hx0 hxA
  have hrc := hrp c
  -- `a` occurs in `σ^{L-L₁}(c)`
  have hmem := D.active_mem_letterIter hD hc ha (m := L - L₁) (by omega)
  obtain ⟨j, hjlt, hjget⟩ := List.getElem_of_mem hmem
  have hj : (D.letterIter (L - L₁) c)[j]? = some a := by
    rw [List.getElem?_eq_getElem hjlt, hjget]
  have hdepth : L - L₁ + m = l + L := by omega
  have hlet := D.block_letter (h := L - L₁) (l := m) hπ₁ hjlt
  have hrow := D.block_rowVal hr0 heig (h := L - L₁) (l := m) hA hπ₁ hjlt.le
  have hend := D.rowVal_add_le hr0 hrnn heig hc hj
  have hP0 : 0 ≤ D.rowVal (D.prefixRow (L - L₁) c j) r := by
    unfold rowVal
    exact Finset.sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (hrnn c)
  rw [hdepth] at hlet hrow
  refine ⟨D.blockStart (L - L₁) m A π₁ + j, by rw [hlet, hj], ?_, ?_⟩
  · rw [hrow]
    have hpow : Λ ^ (l + L) = Λ ^ (L - L₁) * Λ ^ m := by rw [← pow_add, hdepth]
    rw [hpow, mul_assoc]
    have : Λ ^ m * (P * s + o) ≤ D.rowVal (D.prefixRow m A π₁) r := by linarith
    have := mul_le_mul_of_nonneg_left this (pow_pos hΛ (L - L₁)).le
    linarith
  · rw [hrow]
    have hpow : Λ ^ (l + L) = Λ ^ (L - L₁) * Λ ^ m := by rw [← pow_add, hdepth]
    rw [hpow, mul_assoc]
    have h3 : D.rowVal (D.prefixRow m A π₁) r + r c ≤ Λ ^ m * (P * (s + w) + o) := by linarith
    have := mul_le_mul_of_nonneg_left h3 (pow_pos hΛ (L - L₁)).le
    nlinarith

/-- Paper, proof of Lemma d:neutral-multidepth: "Choose endpoints in its depth-`k` cells with
joint margins; these exist by the same two-cut argument and do not alter the first prefix." For
an active position `j` of `σ^{h₁}(a')` inside the complete depth-`m₁` cell `π'` of type `a'` of the
first stream, lying in the interval `[s, s + w]` on which the second stream stays in the
depth-`l` cell `ι` of type `b₂`, there is a point with depth-`k` margins whose first position is
`blockStart + j` and whose second position lies in the block of `ι`. -/
theorem marginPoint_in_block {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0) (hrnn : ∀ c, 0 ≤ r c)
    (heig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b)
    {rmin δ : ℝ} (hrmin : ∀ c, D.Active a₀ c → rmin ≤ r c) (hΛ : 0 < Λ)
    {Dm p q : ℕ} (hDm : 1 ≤ Dm) (hp : 1 ≤ p) (hpq : p < q)
    (hδ : 24 * ((Dm : ℝ) * q) * δ = rmin) (hδpos : 0 < δ)
    {A B a' b₂ β : D.Letter} (hA : D.Active a₀ A) (hB : D.Active a₀ B) (hb₂ : D.Active a₀ b₂)
    (ha' : D.Active a₀ a') (hβ : D.Active a₀ β)
    {o₁ o₂ j₀ j₁ s w : ℝ} {m₁ h₁ l h k : ℕ} (hk₁ : h₁ + m₁ = k) (hk₂ : h + l = k)
    {π' ι j : ℕ} (hπ' : (D.letterIter m₁ A)[π']? = some a')
    (hι : (D.letterIter l B)[ι]? = some b₂) (hj : (D.letterIter h₁ a')[j]? = some β)
    (hc₁ : Λ ^ m₁ * ((Dm * p : ℝ) * s + o₁) ≤ D.rowVal (D.prefixRow m₁ A π') r)
    (hc₁' : D.rowVal (D.prefixRow m₁ A π') r + r a' ≤ Λ ^ m₁ * ((Dm * p : ℝ) * (s + w) + o₁))
    (hc₂ : D.rowVal (D.prefixRow l B ι) r ≤ Λ ^ l * ((Dm * q : ℝ) * s + o₂))
    (hc₂' : Λ ^ l * ((Dm * q : ℝ) * (s + w) + o₂) ≤ D.rowVal (D.prefixRow l B ι) r + r b₂)
    (hj₀ : j₀ ≤ s) (hj₁ : s + w ≤ j₁) :
    ∃ (x : CellPt D.Letter) (j₂ : ℕ),
      D.MarginPoint a₀ Dm p q Λ δ r A B o₁ o₂ j₀ j₁ k x ∧
      x.i₁ = D.blockStart h₁ m₁ A π' + j ∧ x.i₂ = D.blockStart h l B ι + j₂ ∧
      j ≤ (D.letterIter h₁ a').length ∧ j₂ ≤ (D.letterIter h b₂).length ∧
      (D.letterIter h b₂)[j₂]? = some x.β₂ := by
  set P1 : ℝ := (Dm : ℝ) * p with hP1def
  set Q1 : ℝ := (Dm : ℝ) * q with hQ1def
  have hDm' : (1 : ℝ) ≤ Dm := by exact_mod_cast hDm
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hP1 : 0 < P1 := mul_pos (by linarith) (by linarith)
  have hQ1 : 0 < Q1 := mul_pos (by linarith) (by linarith)
  have hPQ : P1 ≤ Q1 := mul_le_mul_of_nonneg_left hpq'.le (by positivity)
  have hΛk : 0 < Λ ^ k := pow_pos hΛ k
  have hjlt : j < (D.letterIter h₁ a').length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hj
    cases hj
  have hpow₁ : Λ ^ k = Λ ^ h₁ * Λ ^ m₁ := by rw [← hk₁, pow_add]
  have hpow₂ : Λ ^ k = Λ ^ h * Λ ^ l := by rw [← hk₂, pow_add]
  have hΛh₁ : 0 < Λ ^ h₁ := pow_pos hΛ h₁
  have hΛh : 0 < Λ ^ h := pow_pos hΛ h
  -- the first stream at depth `k`
  set xL : ℝ := Λ ^ h₁ * D.rowVal (D.prefixRow m₁ A π') r + D.rowVal (D.prefixRow h₁ a' j) r
    with hxL
  have hend := D.rowVal_add_le hr0 hrnn heig ha' hj
  have hPj0 : 0 ≤ D.rowVal (D.prefixRow h₁ a' j) r := by
    unfold rowVal
    exact Finset.sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (hrnn c)
  set F : ℝ → ℝ := fun t => Λ ^ k * (P1 * t + o₁) with hF
  set wk : ℝ := 24 * δ / Λ ^ k with hwk
  have hwk0 : 0 < wk := by positivity
  set uk : ℝ := (xL / Λ ^ k - o₁) / P1 with huk
  have hFuk : F uk = xL := by
    simp only [hF, huk]
    field_simp
    ring
  have hFlin : ∀ t t', F t' - F t = Λ ^ k * P1 * (t' - t) := fun t t' => by simp only [hF]; ring
  have hFwk : Λ ^ k * P1 * wk = 24 * P1 * δ := by simp only [hwk]; field_simp
  have h24 : 24 * P1 * δ ≤ rmin := by
    rw [← hδ]
    have := mul_le_mul_of_nonneg_right hPQ (le_of_lt hδpos)
    nlinarith
  -- `s ≤ uk` and `uk + wk ≤ s + w`
  have hFs : F s ≤ xL := by
    simp only [hF, hpow₁, hxL, mul_assoc]
    have := mul_le_mul_of_nonneg_left hc₁ hΛh₁.le
    linarith
  have hFsw : xL + r β ≤ F (s + w) := by
    simp only [hF, hpow₁, hxL, mul_assoc]
    have := mul_le_mul_of_nonneg_left hc₁' hΛh₁.le
    nlinarith
  have hsuk : s ≤ uk := by
    have := hFlin s uk
    rw [hFuk] at this
    by_contra hc
    push Not at hc
    have : Λ ^ k * P1 * (uk - s) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hΛk hP1) (by linarith)
    linarith
  have hrβ := hrmin β hβ
  have hukw : uk + wk ≤ s + w := by
    have h1 := hFlin uk (uk + wk)
    have h2 := hFlin (uk + wk) (s + w)
    rw [hFuk, show uk + wk - uk = wk by ring, hFwk] at h1
    by_contra hc
    push Not at hc
    have : Λ ^ k * P1 * (s + w - (uk + wk)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hΛk hP1) (by linarith)
    linarith
  -- the second stream at depth `k`, inside the block of `ι`
  set G : ℝ → ℝ := fun t => Λ ^ k * (Q1 * t + o₂) with hG
  set base : ℝ := Λ ^ h * D.rowVal (D.prefixRow l B ι) r with hbase
  have hGlin : ∀ t t', G t' - G t = Λ ^ k * Q1 * (t' - t) := fun t t' => by simp only [hG]; ring
  have hGs : base ≤ G s := by
    simp only [hG, hpow₂, hbase, mul_assoc]
    exact mul_le_mul_of_nonneg_left hc₂ hΛh.le
  have hGsw : G (s + w) ≤ base + Λ ^ h * r b₂ := by
    simp only [hG, hpow₂, hbase, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left hc₂' hΛh.le
  have hGuk0 : base ≤ G uk := by
    have := hGlin s uk
    have : 0 ≤ Λ ^ k * Q1 * (uk - s) := mul_nonneg (mul_pos hΛk hQ1).le (by linarith)
    linarith
  have hGukw : G (uk + wk) ≤ G (s + w) := by
    have := hGlin (uk + wk) (s + w)
    have : 0 ≤ Λ ^ k * Q1 * (s + w - (uk + wk)) := mul_nonneg (mul_pos hΛk hQ1).le (by linarith)
    linarith
  have hGuk1 : G uk < base + Λ ^ h * r b₂ := by
    have := hGlin uk (uk + wk)
    have : 0 < Λ ^ k * Q1 * (uk + wk - uk) := mul_pos (mul_pos hΛk hQ1) (by linarith)
    linarith
  obtain ⟨a0, e0, hC0, ha0, he0⟩ := D.blockCell_cover hr0 heig hb₂ hGuk0 hGuk1
  have hQwk : Λ ^ k * Q1 * wk = rmin := by simp only [hwk]; rw [← hδ]; field_simp
  obtain ⟨s', a'', e'', hus', hsw', hC'', ha'', he''⟩ :=
    one_cut (C := D.BlockCell a₀ r h b₂ base) (α := Λ ^ k * Q1) (c := Λ ^ k * o₂) (u := uk)
      (w := wk) (mul_pos hΛk hQ1) hwk0.le hC0 (by simp only [hG] at ha0; linarith)
      (by simp only [hG] at he0; linarith) (fun he => by
        obtain ⟨e', hC', he'⟩ := D.blockCell_next hr0 hrnn heig hrmin hb₂ hC0 (by
          have : G (uk + wk) = Λ ^ k * Q1 * (uk + wk) + Λ ^ k * o₂ := by simp only [hG]; ring
          linarith)
        exact ⟨e', hC', by linarith⟩)
  obtain ⟨j₂, β₂, hj₂, hβ₂, rfl, rfl⟩ := hC''
  have hj₂lt : j₂ < (D.letterIter h b₂).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hj₂
    cases hj₂
  -- the point
  set t' : ℝ := s' + wk / 4 with ht'
  have hrad : 2 * δ / Λ ^ k = wk / 12 := by simp only [hwk]; ring
  have hlet₁ := D.block_letter (h := h₁) (l := m₁) hπ' hjlt
  have hrow₁ := D.block_rowVal hr0 heig (h := h₁) (l := m₁) hA hπ' hjlt.le
  have hlet₂ := D.block_letter (h := h) (l := l) hι hj₂lt
  have hrow₂ := D.block_rowVal hr0 heig (h := h) (l := l) hB hι hj₂lt.le
  rw [hk₁] at hlet₁ hrow₁
  rw [hk₂] at hlet₂ hrow₂
  refine ⟨⟨t', D.blockStart h₁ m₁ A π' + j, D.blockStart h l B ι + j₂, β, β₂⟩, j₂,
    marginPoint_of_endpoints hΛ hβ hβ₂ (by rw [hlet₁, hj]) (by rw [hlet₂, hj₂])
      ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl, hjlt.le, hj₂lt.le, hj₂⟩
  · show j₀ ≤ t' - 2 * δ / Λ ^ k
    rw [hrad]; linarith
  · show t' + 2 * δ / Λ ^ k ≤ j₁
    rw [hrad]; linarith
  · show D.rowVal (D.prefixRow k A (D.blockStart h₁ m₁ A π' + j)) r ≤
      Λ ^ k * (P1 * (t' - 2 * δ / Λ ^ k) + o₁)
    rw [hrow₁, hrad]
    have := hFlin uk (t' - wk / 12)
    rw [hFuk] at this
    have : 0 ≤ Λ ^ k * P1 * (t' - wk / 12 - uk) := mul_nonneg (mul_pos hΛk hP1).le (by linarith)
    simp only [hF] at *
    linarith
  · show Λ ^ k * (P1 * (t' + 2 * δ / Λ ^ k) + o₁) ≤
      D.rowVal (D.prefixRow k A (D.blockStart h₁ m₁ A π' + j)) r + r β
    rw [hrow₁, hrad]
    have h1 := hFlin uk (uk + wk)
    rw [hFuk, show uk + wk - uk = wk by ring, hFwk] at h1
    have h2 := hFlin (t' + wk / 12) (uk + wk)
    have : 0 ≤ Λ ^ k * P1 * (uk + wk - (t' + wk / 12)) :=
      mul_nonneg (mul_pos hΛk hP1).le (by linarith)
    simp only [hF] at *
    linarith
  · show D.rowVal (D.prefixRow k B (D.blockStart h l B ι + j₂)) r ≤
      Λ ^ k * (Q1 * (t' - 2 * δ / Λ ^ k) + o₂)
    rw [hrow₂, hrad]
    have := hGlin s' (t' - wk / 12)
    have : 0 ≤ Λ ^ k * Q1 * (t' - wk / 12 - s') := mul_nonneg (mul_pos hΛk hQ1).le (by linarith)
    simp only [hG] at *
    linarith
  · show Λ ^ k * (Q1 * (t' + 2 * δ / Λ ^ k) + o₂) ≤
      D.rowVal (D.prefixRow k B (D.blockStart h l B ι + j₂)) r + r β₂
    rw [hrow₂, hrad]
    have := hGlin (t' + wk / 12) (s' + wk / 2)
    have : 0 ≤ Λ ^ k * Q1 * (s' + wk / 2 - (t' + wk / 12)) :=
      mul_nonneg (mul_pos hΛk hQ1).le (by linarith)
    simp only [hG] at *
    linarith

/-- `‖S^{-L}z − z‖ ≤ max_i ‖ζ_i^L − 1‖` on `Z`. -/
theorem norm_rotZ_sub_le {n : ℕ} {ζ : Fin n → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    {L : ℕ} (hL : ∀ i, ‖ζ i ^ L - 1‖ < ε) {z : Fin n → ℂ} (hz : z ∈ orbitZ ζ) :
    ‖rotZ ζ (-(L : ℤ)) z - z‖ ≤ ε := by
  have hz1 := norm_le_one_of_mem_orbitZ hζ hz
  refine (pi_norm_le_iff_of_nonneg hε).2 fun i => ?_
  have hne : ζ i ^ L ≠ 0 := pow_ne_zero _ (ne_zero_of_norm_one (hζ i))
  have hnorm : ‖ζ i ^ L‖ = 1 := by rw [norm_pow, hζ i, one_pow]
  have heq : rotZ ζ (-(L : ℤ)) z i - z i = ((1 - ζ i ^ L) / ζ i ^ L) * z i := by
    simp only [rotZ, zpow_neg, zpow_natCast]
    field_simp
  rw [Pi.sub_apply, heq, norm_mul, norm_div, hnorm, div_one, norm_sub_rev]
  calc ‖ζ i ^ L - 1‖ * ‖z i‖ ≤ ‖ζ i ^ L - 1‖ * 1 :=
        mul_le_mul_of_nonneg_left ((norm_le_pi_norm z i).trans hz1) (norm_nonneg _)
    _ ≤ ε := by rw [mul_one]; exact (hL i).le

end MorphicPresentation

/-- The arithmetic of the last step of Lemma d:neutral-multidepth. -/
theorem multidepth_bounds {p q c C₁ ε h L Δ₁ Δ₂ D' Dz Dh : ℝ} (hp0 : 0 ≤ p) (hqp : p < q)
    (hC₁ : 0 < C₁) (hLh : L ≤ h) (hL0 : 0 ≤ L) (hε : 0 ≤ ε)
    (hεmul : ε * (2 * (p * C₁ + 1)) = (q - p) * c)
    (hΔ₁ : |Δ₁| = D') (hΔ₂ : |Δ₂| ≤ Dh) (hs1 : c * (h - L) ≤ D') (hs2 : D' ≤ C₁ * (h - L))
    (hh2 : Dh ≤ C₁ * h) (hlev : Dh ≤ Dz + C₁ * L) (e1 : Dz ≤ D' + C₁ * (h - L) * ε)
    (key : (q - p) * c * (2 * L) + 4 * (p * C₁ * L) ≤ (q - p) * c * h) :
    (q - p) * c / 4 * h ≤ |q * Δ₁ - p * Δ₂| ∧ |q * Δ₁ - p * Δ₂| ≤ (p + q) * C₁ * h := by
  have hq0 : 0 ≤ q := by linarith
  have hpc : p * C₁ * ε ≤ (q - p) * c / 2 := by linarith
  have e3 : (h - L) * (p * C₁ * ε) ≤ (h - L) * ((q - p) * c / 2) :=
    mul_le_mul_of_nonneg_left hpc (by linarith)
  have habs_lo : q * |Δ₁| - p * |Δ₂| ≤ |q * Δ₁ - p * Δ₂| := by
    have := abs_sub_abs_le_abs_sub (q * Δ₁) (p * Δ₂)
    rwa [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hp0] at this
  have habs_hi : |q * Δ₁ - p * Δ₂| ≤ q * |Δ₁| + p * |Δ₂| := by
    have := abs_sub (q * Δ₁) (p * Δ₂)
    rwa [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hp0] at this
  rw [hΔ₁] at habs_lo habs_hi
  constructor
  · have i1 : p * |Δ₂| ≤ p * Dh := mul_le_mul_of_nonneg_left hΔ₂ hp0
    have i2 : p * Dh ≤ p * (Dz + C₁ * L) := mul_le_mul_of_nonneg_left hlev hp0
    have i2' : p * Dz ≤ p * (D' + C₁ * (h - L) * ε) := mul_le_mul_of_nonneg_left e1 hp0
    have i3 : (q - p) * (c * (h - L)) ≤ (q - p) * D' :=
      mul_le_mul_of_nonneg_left hs1 (by linarith)
    linarith
  · have u1 : q * D' ≤ q * (C₁ * (h - L)) := mul_le_mul_of_nonneg_left hs2 hq0
    have u2 : p * |Δ₂| ≤ p * (C₁ * h) := mul_le_mul_of_nonneg_left (hΔ₂.trans hh2) hp0
    have u3 : q * (C₁ * (h - L)) ≤ q * (C₁ * h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hC₁.le) hq0
    linarith

set_option maxHeartbeats 1000000 in
/-- Paper, subsection d:returns, Lemma d:neutral-multidepth from Lemma
d:neutral-diameters: "Set `l = k − h`. For sufficiently large fixed `l₀`, `J` contains an interval
of length `24δΛ^{-l}`. Removing at most two cuts leaves a joint cell interval […]. Choose a fixed
`L` so large that every such interval contains complete depth-`L` cells of all active types […]
and also `qC₁‖S^{-L}z − z‖_∞ < (q−p)c/2`. […] In the first stream a complete depth-`L` cell of
the maximizing type has oscillation `D_{h−L}(S^{-L}z')`. Choose endpoints in its depth-`k` cells
with joint margins […]. The second-stream oscillation is at most `D_h(z')`. Equations
(d:neutral-size)–(d:neutral-level) therefore give a difference at least `(q−p)c(h−L)/2 − pC₁L`,
and at most `(p+q)C₁h`. Increase `h₀` to absorb the fixed losses." Here
`δ = r₋/(24Dq)`, the joint interval comes from one cut of the second stream (the first stream
only needs the complete cell), and `c₁ = (q−p)c/4`, `c₂ = (p+q)C₁`. -/
theorem neutralMultidepth_of (hND : NeutralDiameters) : NeutralMultidepth := by
  classical
  intro D hD ν _ hν a₀ hgr hmass hpred Dm hDm p q hp hpq Λ hΛ hroot r hr0 hr
  obtain ⟨heig, hrnn, hrpos⟩ := D.eigen_of_limit hD ν hν hgr hmass hpred hΛ hr0 hr
  have hΛ1 : 1 < Λ := hΛ.1
  have hΛ0 : 0 < Λ := by linarith
  have hT := hν.toMeasurePreserving
  have ha₀ : D.Active a₀ a₀ :=
    D.active_self_of_mass hD ν hT (D.ae_noPred ν hT a₀ hpred) hmass
  set act := Finset.univ.filter (D.Active a₀) with hact
  have hne : act.Nonempty := ⟨a₀, by simp [hact, ha₀]⟩
  set rmin := act.inf' hne r with hrmin_def
  have hrmin : ∀ c, D.Active a₀ c → rmin ≤ r c := fun c hc =>
    Finset.inf'_le _ (by simp [hact, hc])
  have hrmin0 : 0 < rmin := by
    obtain ⟨c, hc, hceq⟩ := Finset.exists_mem_eq_inf' hne r
    rw [hrmin_def, hceq]
    exact hrpos c (by simpa [hact] using hc)
  set rp : ℝ := ∑ c, |r c| + 1 with hrp_def
  have hrp : ∀ c, r c ≤ rp := fun c => by
    have := (le_abs_self (r c)).trans
      (Finset.single_le_sum (fun c _ => abs_nonneg (r c)) (Finset.mem_univ c))
    linarith
  have hrp0 : 0 < rp := by
    have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => abs_nonneg (r c)
    linarith
  have hDm' : (1 : ℝ) ≤ Dm := by exact_mod_cast hDm
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hP1 : 0 < (Dm : ℝ) * p := mul_pos (by linarith) (by linarith)
  have hQ1 : 0 < (Dm : ℝ) * q := mul_pos (by linarith) (by linarith)
  set δ : ℝ := rmin / (24 * ((Dm : ℝ) * q)) with hδdef
  have hδ : 24 * ((Dm : ℝ) * q) * δ = rmin := by
    rw [hδdef, mul_comm]
    exact div_mul_cancel₀ rmin (by positivity)
  have hδpos : 0 < δ := div_pos hrmin0 (by positivity)
  refine ⟨δ, hδpos, ?_⟩
  intro n ζ v hdata z hz A B hA hB o₁ o₂ j₀ j₁ hj hX₁ hX₂
  obtain ⟨c, C₁, k₁, hc, hNDk⟩ := hND D hD ν hν a₀ hgr hmass hpred Λ hΛ n ζ v hdata
  have hζ : ∀ i, ‖ζ i‖ = 1 := hdata.2.2.1
  have hC₁ : 0 < C₁ := by
    obtain ⟨h1, h2, -, -⟩ := hNDk (k₁ + 1) (by omega) z hz z hz
    have hk : (0 : ℝ) < ((k₁ + 1 : ℕ) : ℝ) := by positivity
    exact lt_of_lt_of_le hc (le_of_mul_le_mul_right (h1.trans h2) hk)
  have hqp : (0 : ℝ) < q - p := by linarith
  -- the fixed depths
  obtain ⟨L₁, hL₁⟩ := pow_unbounded_of_one_lt (2 * rp / (12 * ((Dm : ℝ) * p) * δ)) hΛ1
  set ε : ℝ := (q - p) * c / (2 * (p * C₁ + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨L, hLL₁, hLret⟩ := exists_large_return hζ hε (L₁ + 1)
  obtain ⟨l₀', hl₀'⟩ := pow_unbounded_of_one_lt (48 * δ / (j₁ - j₀)) hΛ1
  set h₀ : ℕ := k₁ + L + ⌈2 * (L : ℝ) + 4 * p * C₁ * L / ((q - p) * c)⌉₊ + 1 with hh₀def
  refine ⟨(q - p) * c / 4, (p + q) * C₁, h₀, l₀' + 1, by positivity, by positivity, by omega,
    by omega, ?_⟩
  intro k h hh₀ hk
  set l := k - h with hldef
  have hkl : h + l = k := by omega
  have hLh : L ≤ h := by omega
  -- Step 1: the joint interval at depth `l`
  set w : ℝ := 24 * δ / Λ ^ l with hwdef
  have hΛl : 0 < Λ ^ l := pow_pos hΛ0 l
  have hw0 : 0 < w := by positivity
  have hwJ : w ≤ (j₁ - j₀) / 2 := by
    have h1 : Λ ^ l₀' ≤ Λ ^ l := pow_le_pow_right₀ hΛ1.le (by omega)
    have h2 : 48 * δ / (j₁ - j₀) < Λ ^ l := hl₀'.trans_le h1
    rw [div_lt_iff₀ (by linarith)] at h2
    rw [hwdef, div_le_iff₀ hΛl]
    nlinarith
  set u : ℝ := (j₀ + j₁) / 2 - w / 2 with hudef
  have hju : j₀ < u := by linarith
  have huj : u + w < j₁ := by linarith
  have hXin : ∀ t, u ≤ t → t ≤ u + w → t ∈ Set.Ioo j₀ j₁ := fun t h1 h2 =>
    ⟨by linarith, by linarith⟩
  set f₂ : ℝ → ℝ := fun t => Λ ^ l * ((Dm * q : ℝ) * t + o₂) with hf₂
  have hf₂u0 : (0 : ℝ) ≤ f₂ u := mul_nonneg hΛl.le (hX₂ u (hXin u le_rfl (by linarith))).1.le
  have hf₂lt : ∀ t, u ≤ t → t ≤ u + w → f₂ t < 0 + Λ ^ l * r B := fun t h1 h2 => by
    simp only [hf₂, zero_add]
    exact mul_lt_mul_of_pos_left (hX₂ t (hXin t h1 h2)).2 hΛl
  obtain ⟨a0, e0, hC0, ha0, he0⟩ := D.blockCell_cover hr0 heig hB (base := 0)
    (by simpa using hf₂u0) (hf₂lt u le_rfl (by linarith))
  have hαw : Λ ^ l * ((Dm : ℝ) * q) * w = rmin := by rw [hwdef, ← hδ]; field_simp
  obtain ⟨s, a₂, e₂, hus, hsw, hC₂, ha₂, he₂⟩ :=
    one_cut (C := D.BlockCell a₀ r l B 0) (α := Λ ^ l * ((Dm : ℝ) * q)) (c := Λ ^ l * o₂)
      (u := u) (w := w) (mul_pos hΛl hQ1) hw0.le hC0
      (by simp only [hf₂] at ha0; linarith) (by simp only [hf₂] at he0; linarith)
      (fun he => by
        obtain ⟨e', hC', he'⟩ := D.blockCell_next hr0 hrnn heig hrmin hB hC0 (by
          have := hf₂lt (u + w) (by linarith) le_rfl
          simp only [hf₂] at this
          linarith)
        exact ⟨e', hC', by linarith⟩)
  obtain ⟨ι, b₂, hι, hb₂, rfl, rfl⟩ := hC₂
  -- Step 3: the maximizer at depth `h − L`
  set z' := rotZ ζ (-(l : ℤ)) z with hz'
  have hz'Z : z' ∈ orbitZ ζ := rotZ_mem_orbitZ hζ _ hz
  set wst := rotZ ζ (-(L : ℤ)) z' with hwst
  have hwstZ : wst ∈ orbitZ ζ := rotZ_mem_orbitZ hζ _ hz'Z
  have hTne : (D.diamTriples a₀ (h - L)).Nonempty := by
    obtain ⟨j, β, hjget, hβ, -, -⟩ := D.exists_cell hr0 heig hA (h - L) le_rfl
      (mul_pos (pow_pos hΛ0 _) (hrpos A hA))
    exact ⟨_, D.mem_diamTriples hA hjget hβ hjget hβ⟩
  obtain ⟨⟨as, jj⟩, hxT, hxeq⟩ := D.exists_eq_neutralDiam (ζ := ζ) (v := v) (w := wst) hTne
  obtain ⟨j, j'⟩ := jj
  have hxT' := hxT
  simp only [diamTriples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_product, Finset.mem_range] at hxT'
  obtain ⟨has, -, ⟨β, hjβ, hβ⟩, ⟨β', hjβ', hβ'⟩⟩ := hxT'
  -- Step 2: a complete depth-`(l+L)` cell of type `as` inside the joint interval
  have hsJ : j₀ ≤ s := by linarith
  have hsJ' : s + w / 2 ≤ j₁ := by linarith
  have hX₁s := hX₁ s (hXin s hus (by linarith))
  have hX₁e := hX₁ (s + w / 2) (hXin (s + w / 2) (by linarith) hsw)
  obtain ⟨π', hπ', hc₁, hc₁'⟩ := D.complete_cell_of_type hD hr0 hrnn heig hΛ0 hrp hrp0 hA has
    (P := (Dm : ℝ) * p) (o := o₁) (s := s) (w := w / 2) (l := l) (L₁ := L₁) (L := L) hLL₁
    hX₁s.1.le hX₁e.2.le (by
      have hpow : Λ ^ (l + L₁) = Λ ^ L₁ * Λ ^ l := by rw [pow_add, mul_comm]
      have : Λ ^ (l + L₁) * ((Dm : ℝ) * p * (s + w / 2) + o₁) -
          Λ ^ (l + L₁) * ((Dm : ℝ) * p * s + o₁) = Λ ^ L₁ * (12 * ((Dm : ℝ) * p) * δ) := by
        rw [hpow, hwdef]; field_simp; ring
      rw [this]
      have h12 : 0 < 12 * ((Dm : ℝ) * p) * δ := by positivity
      have := hL₁
      rw [div_lt_iff₀ h12] at this
      linarith)
  -- Step 4: the two endpoints
  have hk₁ : h - L + (l + L) = k := by omega
  have hc₂ : D.rowVal (D.prefixRow l B ι) r ≤ Λ ^ l * ((Dm : ℝ) * q * s + o₂) := by
    rw [zero_add] at ha₂
    rw [mul_add, ← mul_assoc]
    exact ha₂
  have hc₂' : Λ ^ l * ((Dm : ℝ) * q * (s + w / 2) + o₂) ≤
      D.rowVal (D.prefixRow l B ι) r + r b₂ := by
    rw [zero_add] at he₂
    rw [mul_add, ← mul_assoc]
    exact he₂
  obtain ⟨x, j₂, hx, hxi₁, hxi₂, hjle, hj₂le, hj₂get⟩ := D.marginPoint_in_block hr0 hrnn heig hrmin hΛ0
    hDm hp hpq hδ hδpos hA hB hb₂ has hβ (o₁ := o₁) (o₂ := o₂) (j₀ := j₀) (j₁ := j₁) (s := s)
    (w := w / 2) (m₁ := l + L) (h₁ := h - L) (l := l) (h := h)
    hk₁ hkl hπ' hι hjβ hc₁ hc₁' hc₂ hc₂' hsJ hsJ'
  obtain ⟨x', j₂', hx', hxi₁', hxi₂', hjle', hj₂le', hj₂get'⟩ := D.marginPoint_in_block hr0 hrnn heig hrmin
    hΛ0 hDm hp hpq hδ hδpos hA hB hb₂ has hβ' (o₁ := o₁) (o₂ := o₂) (j₀ := j₀) (j₁ := j₁)
    (s := s) (w := w / 2) (m₁ := l + L) (h₁ := h - L) (l := l) (h := h)
    hk₁ hkl hπ' hι hjβ' hc₁ hc₁' hc₂ hc₂' hsJ hsJ'
  refine ⟨x, x', hx, hx', ?_⟩
  -- Step 5: the inequality chain
  set g : D.Letter → ℝ := gCol v (rotZ ζ (-(k : ℤ)) z) with hg
  have hd₁ : ∀ c, (D.prefixRow k A x.i₁ c : ℝ) - D.prefixRow k A x'.i₁ c =
      (D.prefixRow (h - L) as j c : ℝ) - D.prefixRow (h - L) as j' c := by
    intro c
    rw [hxi₁, hxi₁']
    have := D.block_prefixRow_sub (h := h - L) (l := l + L) hπ' hjle hjle' c
    rw [hk₁] at this
    exact this
  have hd₂ : ∀ c, (D.prefixRow k B x.i₂ c : ℝ) - D.prefixRow k B x'.i₂ c =
      (D.prefixRow h b₂ j₂ c : ℝ) - D.prefixRow h b₂ j₂' c := by
    intro c
    rw [hxi₂, hxi₂']
    have := D.block_prefixRow_sub (h := h) (l := l) hι hj₂le hj₂le' c
    rw [hkl] at this
    exact this
  have hrot₁ : rotZ ζ (-(k : ℤ)) z = rotZ ζ (-((h - L : ℕ) : ℤ)) wst := by
    rw [hwst, hz', rotZ_rotZ hζ, rotZ_rotZ hζ]
    congr 1
    push_cast [Nat.cast_sub hLh]
    omega
  have hrot₂ : rotZ ζ (-(k : ℤ)) z = rotZ ζ (-(h : ℤ)) z' := by
    rw [hz', rotZ_rotZ hζ]
    congr 1
    omega
  set Δ₁ : ℝ := ∑ c, ((D.prefixRow (h - L) as j c : ℝ) - D.prefixRow (h - L) as j' c) * g c
    with hΔ₁def
  set Δ₂ : ℝ := ∑ c, ((D.prefixRow h b₂ j₂ c : ℝ) - D.prefixRow h b₂ j₂' c) * g c with hΔ₂def
  have hwdiff : D.wVal p q k A B g x - D.wVal p q k A B g x' = q * Δ₁ - p * Δ₂ := by
    simp only [MorphicPresentation.wVal, ← Finset.sum_sub_distrib, ← sub_mul]
    rw [sum_combo]
    simp only [hd₁, hd₂, hΔ₁def, hΔ₂def]
  have hΔ₁ : |Δ₁| = D.neutralDiam a₀ (h - L) ζ v wst := by
    rw [← hxeq]
    simp only [prefDiff, hΔ₁def, hg, hrot₁]
  have hΔ₂ : |Δ₂| ≤ D.neutralDiam a₀ h ζ v z' := by
    have hmem := D.mem_diamTriples hb₂ hj₂get hx.2.1 hj₂get' hx'.2.1
    have := D.le_neutralDiam (ζ := ζ) (v := v) (w := z') hmem
    simp only [prefDiff] at this
    simp only [hΔ₂def, hg, hrot₂]
    exact this
  obtain ⟨hs1, hs2, hlip, -⟩ := hNDk (h - L) (by omega) wst hwstZ z' hz'Z
  obtain ⟨-, hh2, -, hlev⟩ := hNDk h (by omega) z' hz'Z z' hz'Z
  have hlev' := hlev L (by omega) hLh
  have hη : ‖wst - z'‖ ≤ ε := norm_rotZ_sub_le hζ hε.le hLret hz'Z
  have hhL : ((h - L : ℕ) : ℝ) = (h : ℝ) - L := Nat.cast_sub hLh
  rw [hhL] at hs1 hs2 hlip
  set D' := D.neutralDiam a₀ (h - L) ζ v wst with hD'
  set Dz := D.neutralDiam a₀ (h - L) ζ v z' with hDz
  set Dh := D.neutralDiam a₀ h ζ v z' with hDh
  have hLr : (L : ℝ) ≤ h := by exact_mod_cast hLh
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have e1 : Dz ≤ D' + C₁ * ((h : ℝ) - L) * ε := by
    have h1 := (abs_le.mp hlip).1
    have h2 : C₁ * ((h : ℝ) - L) * ‖wst - z'‖ ≤ C₁ * ((h : ℝ) - L) * ε :=
      mul_le_mul_of_nonneg_left hη (mul_nonneg hC₁.le (by linarith))
    linarith
  have hεmul : ε * (2 * (p * C₁ + 1)) = (q - p) * c := by
    rw [hεdef]; field_simp
  have key : (q - p) * c * (2 * L) + 4 * (p * C₁ * L) ≤ (q - p) * c * h := by
    have hceil := Nat.le_ceil (2 * (L : ℝ) + 4 * p * C₁ * L / ((q - p) * c))
    have hh : (⌈2 * (L : ℝ) + 4 * p * C₁ * L / ((q - p) * c)⌉₊ : ℝ) ≤ h := by
      exact_mod_cast (show ⌈2 * (L : ℝ) + 4 * p * C₁ * L / ((q - p) * c)⌉₊ ≤ h by omega)
    have hqc : 0 < (q - p) * c := by positivity
    have h3 : 2 * (L : ℝ) + 4 * p * C₁ * L / ((q - p) * c) ≤ h := hceil.trans hh
    have h4 := mul_le_mul_of_nonneg_left h3 hqc.le
    rw [mul_add, mul_div_cancel₀ _ hqc.ne'] at h4
    linarith
  rw [hwdiff]
  exact multidepth_bounds hp0 hpq' hC₁ hLr (Nat.cast_nonneg L) hε.le hεmul hΔ₁ hΔ₂ hs1 hs2 hh2
    hlev' e1 key

end

end GelfondSarnak.Morphic
