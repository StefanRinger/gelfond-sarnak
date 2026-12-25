import GelfondSarnak.Morphic.NeutralCase

/-!
# The Perron subdivision into cells

Paper, subsection d:returns, "Configurations in Perron subdivisions": "Subdivide `[0, r_a]`
into the active depth-`k` cells `Λ^{-k}(Pr + [0, r_b])`, where `P` is the full prefix row before
the occurrence of `b` in `σ^k(a)`. Passive letters have zero width. The cells have disjoint
interiors and cover the interval."

Proved here, for `SecondarySeparationExpanding` and `NeutralMultidepth`:
* `prefixRow_succ`, `rowVal_prefixRow_succ`: one more letter in the prefix;
* `Closed₀`, `closed₀_of_mem_letterIter`: the component and the letters below it (not reaching
  `a₀`) are closed under taking children;
* `sum_letterIter_eq`: `Σ_{σ^k(a)} r = Λ^k r_a` on these letters, for an eigenvector `r` of the
  active block vanishing off the component;
* `exists_cell`: every point of `[0, Λ^k r_A)` lies in the depth-`k` cell of an active letter;
* `eigen_of_limit`: the limit vector `r` of `Λ^{-m}L_m` is such an eigenvector;
* `marginPoint_of_endpoints`: the margins of a point follow from its two interval endpoints.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- One more letter in the prefix row. -/
theorem prefixRow_succ {k : ℕ} {a b : D.Letter} {i : ℕ} (h : (D.letterIter k a)[i]? = some b)
    (c : D.Letter) :
    D.prefixRow k a (i + 1) c = D.prefixRow k a i c + if b = c then 1 else 0 := by
  unfold prefixRow
  rw [List.take_succ, h]
  simp [List.count_append, List.count_singleton]

/-- One more letter in the prefix value. -/
theorem rowVal_prefixRow_succ {k : ℕ} {a b : D.Letter} {i : ℕ}
    (h : (D.letterIter k a)[i]? = some b) (v : D.Letter → ℝ) :
    D.rowVal (D.prefixRow k a (i + 1)) v = D.rowVal (D.prefixRow k a i) v + v b := by
  unfold rowVal
  simp only [D.prefixRow_succ h, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The prefix value as a sum over the prefix word. -/
theorem rowVal_prefixRow_eq (k : ℕ) (a : D.Letter) (i : ℕ) (v : D.Letter → ℝ) :
    D.rowVal (D.prefixRow k a i) v = (((D.letterIter k a).take i).map v).sum := by
  unfold rowVal prefixRow
  exact (D.sum_map_eq_sum_count_real _ v).symm

/-- The active component of `a₀` together with the letters below it (not reaching `a₀`). -/
def Closed₀ (a₀ c : D.Letter) : Prop := D.Active a₀ c ∨ ¬ D.Reaches c a₀

theorem closed₀_of_mem_subst {a₀ b c : D.Letter} (hb : D.Closed₀ a₀ b) (hc : c ∈ D.subst b) :
    D.Closed₀ a₀ c := by
  by_cases hca : D.Reaches c a₀
  · left
    rcases hb with hb | hb
    · exact ⟨D.reaches_trans hb.1 (D.reaches_of_mem_subst hc), hca⟩
    · exact (hb (D.reaches_trans (D.reaches_of_mem_subst hc) hca)).elim
  · exact Or.inr hca

theorem closed₀_of_mem_letterIter {a₀ a : D.Letter} (ha : D.Closed₀ a₀ a) :
    ∀ (k : ℕ) (c : D.Letter), c ∈ D.letterIter k a → D.Closed₀ a₀ c := by
  intro k
  induction k with
  | zero =>
    intro c hc
    rw [D.mem_letterIter_zero] at hc
    exact hc ▸ ha
  | succ k ih =>
    intro c hc
    rw [D.letterIter_succ', List.mem_flatMap] at hc
    obtain ⟨b, hb, hcb⟩ := hc
    exact D.closed₀_of_mem_subst (ih b hb) hcb

/-- The eigenvector relation on the closed letters. -/
theorem sum_incidence_closed {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0)
    (heig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b)
    {b : D.Letter} (hb : D.Closed₀ a₀ b) :
    ((D.subst b).map r).sum = Λ * r b := by
  rw [D.sum_map_eq_sum_count_real]
  rcases hb with hb | hb
  · rw [← heig b hb]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [incidence]
  · rw [hr0 b (fun h => hb h.2), mul_zero]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c ∈ D.subst b
    · rw [hr0 c (fun h => hb (D.reaches_trans (D.reaches_of_mem_subst hc) h.2)), mul_zero]
    · rw [List.count_eq_zero_of_not_mem hc]
      simp

theorem sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- `Σ_{σ^k(a)} r = Λ^k r_a` for a closed letter `a`. -/
theorem sum_letterIter_eq {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0)
    (heig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b)
    {a : D.Letter} (ha : D.Closed₀ a₀ a) (k : ℕ) :
    ((D.letterIter k a).map r).sum = Λ ^ k * r a := by
  induction k with
  | zero => simp [letterIter]
  | succ k ih =>
    rw [D.letterIter_succ', sum_map_flatMap]
    have : ∀ b ∈ D.letterIter k a, ((D.subst b).map r).sum = Λ * r b := fun b hb =>
      D.sum_incidence_closed hr0 heig (D.closed₀_of_mem_letterIter ha k b hb)
    rw [List.map_congr_left this, List.sum_map_mul_left, ih, pow_succ]
    ring

/-- Paper: "The cells have disjoint interiors and cover the interval." Every point of
`[0, Λ^k r_A)` lies in the depth-`k` cell `Pr + [0, r_β)` of an active letter `β` at some
position of `σ^k(A)`. -/
theorem exists_cell {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0)
    (heig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b)
    {A : D.Letter} (hA : D.Active a₀ A) (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < Λ ^ k * r A) :
    ∃ (i : ℕ) (β : D.Letter), (D.letterIter k A)[i]? = some β ∧ D.Active a₀ β ∧
      D.rowVal (D.prefixRow k A i) r ≤ x ∧ x < D.rowVal (D.prefixRow k A i) r + r β := by
  classical
  set L := D.letterIter k A with hL
  set f : ℕ → ℝ := fun i => D.rowVal (D.prefixRow k A i) r with hf
  have hfull : f L.length = Λ ^ k * r A := by
    simp only [hf, rowVal_prefixRow_eq, ← hL, List.take_length]
    exact D.sum_letterIter_eq hr0 heig (Or.inl hA) k
  have hf0 : f 0 = 0 := by simp [hf, rowVal_prefixRow_eq]
  have hn : 0 < L.length := by
    by_contra h0
    push Not at h0
    have : L.length = 0 := by omega
    rw [this, hf0] at hfull
    linarith
  set S := (Finset.range L.length).filter (fun i => f i ≤ x) with hS
  have h0S : 0 ∈ S := by simp [hS, hn, hf0, hx0]
  set i := S.max' ⟨0, h0S⟩ with hi
  have hiS : i ∈ S := S.max'_mem _
  have hilt : i < L.length := (Finset.mem_range.mp (Finset.mem_filter.mp hiS).1)
  have hfi : f i ≤ x := (Finset.mem_filter.mp hiS).2
  set β := L[i] with hβ
  have hget : (D.letterIter k A)[i]? = some β := by
    rw [← hL, List.getElem?_eq_getElem hilt]
  have hsucc : f (i + 1) = f i + r β := D.rowVal_prefixRow_succ hget r
  have hnext : x < f (i + 1) := by
    by_cases h1 : i + 1 < L.length
    · by_contra hle
      push Not at hle
      have hmem : i + 1 ∈ S := by simp [hS, h1, hle]
      have := S.le_max' _ hmem
      omega
    · have : i + 1 = L.length := by omega
      rw [this, hfull]
      exact hx
  refine ⟨i, β, hget, ?_, hfi, by rw [← hsucc]; exact hnext⟩
  by_contra hna
  have : r β = 0 := hr0 β hna
  rw [this, add_zero] at hsucc
  linarith

/-- The limit vector of `Λ^{-m}L_m` is an eigenvector of the active block. -/
theorem eigen_of_limit (hD : D.Decorated) (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν]
    (hν : Ergodic D.orbitShift ν) {a₀ : D.Letter} (hgr : D.Growing a₀)
    (hmass : 0 < D.letterMass ν a₀) (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0)
    {Λ : ℝ} (hΛ : D.ComponentPerron a₀ Λ) {r : D.Letter → ℝ}
    (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0)
    (hr : ∀ a, D.Active a₀ a →
      Tendsto (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) atTop (𝓝 (r a))) :
    (∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b) ∧ (∀ c, 0 ≤ r c) ∧
      (∀ c, D.Active a₀ c → 0 < r c) := by
  obtain ⟨hΛ1, r₀, hr₀pos, hr₀0, heig₀⟩ := hΛ
  obtain ⟨κ₀, hκ₀, hlim⟩ :=
    tendsto_tileLen_div_pow D hD ν hν a₀ hgr hmass hpred Λ r₀ hΛ1 hr₀pos hr₀0 heig₀
  have hreq : ∀ c, r c = κ₀ * r₀ c := by
    intro c
    by_cases hc : D.Active a₀ c
    · exact tendsto_nhds_unique (hr c hc) (hlim c hc)
    · rw [hr0 c hc, hr₀0 c hc, mul_zero]
  refine ⟨fun b hb => ?_, fun c => ?_, fun c hc => ?_⟩
  · rw [hreq b, show Λ * (κ₀ * r₀ b) = κ₀ * (Λ * r₀ b) by ring, ← heig₀ b hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hreq c]
    ring
  · rw [hreq]
    by_cases hc : D.Active a₀ c
    · exact mul_nonneg hκ₀.le (hr₀pos c hc).le
    · rw [hr₀0 c hc, mul_zero]
  · rw [hreq]
    exact mul_pos hκ₀ (hr₀pos c hc)

variable {D}

/-- The margins of a point follow from the cell conditions at its two interval endpoints (the
coordinates `X₁, X₂` are increasing in `t`). -/
theorem marginPoint_of_endpoints {a₀ : D.Letter} {Dm p q : ℕ} {Λ δ : ℝ} {r : D.Letter → ℝ}
    {A B : D.Letter} {b₁ b₂ j₀ j₁ : ℝ} {k : ℕ} {x : CellPt D.Letter} (hΛ : 0 < Λ)
    (h1 : D.Active a₀ x.β₁) (h2 : D.Active a₀ x.β₂)
    (h3 : (D.letterIter k A)[x.i₁]? = some x.β₁) (h4 : (D.letterIter k B)[x.i₂]? = some x.β₂)
    (h5 : j₀ ≤ x.t - 2 * δ / Λ ^ k) (h6 : x.t + 2 * δ / Λ ^ k ≤ j₁)
    (hlo₁ : D.rowVal (D.prefixRow k A x.i₁) r ≤
      Λ ^ k * ((Dm * p : ℝ) * (x.t - 2 * δ / Λ ^ k) + b₁))
    (hhi₁ : Λ ^ k * ((Dm * p : ℝ) * (x.t + 2 * δ / Λ ^ k) + b₁) ≤
      D.rowVal (D.prefixRow k A x.i₁) r + r x.β₁)
    (hlo₂ : D.rowVal (D.prefixRow k B x.i₂) r ≤
      Λ ^ k * ((Dm * q : ℝ) * (x.t - 2 * δ / Λ ^ k) + b₂))
    (hhi₂ : Λ ^ k * ((Dm * q : ℝ) * (x.t + 2 * δ / Λ ^ k) + b₂) ≤
      D.rowVal (D.prefixRow k B x.i₂) r + r x.β₂) :
    D.MarginPoint a₀ Dm p q Λ δ r A B b₁ b₂ j₀ j₁ k x := by
  refine ⟨h1, h2, h3, h4, ⟨h5, h6⟩, fun s hs => ?_⟩
  have hΛk : 0 < Λ ^ k := pow_pos hΛ k
  have hs' := abs_le.mp hs
  have hp : (0 : ℝ) ≤ Dm * p := by positivity
  have hq : (0 : ℝ) ≤ Dm * q := by positivity
  have e1 : Λ ^ k * ((Dm * p : ℝ) * (x.t - 2 * δ / Λ ^ k) + b₁) ≤
      Λ ^ k * ((Dm * p : ℝ) * s + b₁) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hΛk.le
  have e2 : Λ ^ k * ((Dm * p : ℝ) * s + b₁) ≤
      Λ ^ k * ((Dm * p : ℝ) * (x.t + 2 * δ / Λ ^ k) + b₁) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hΛk.le
  have e3 : Λ ^ k * ((Dm * q : ℝ) * (x.t - 2 * δ / Λ ^ k) + b₂) ≤
      Λ ^ k * ((Dm * q : ℝ) * s + b₂) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hΛk.le
  have e4 : Λ ^ k * ((Dm * q : ℝ) * s + b₂) ≤
      Λ ^ k * ((Dm * q : ℝ) * (x.t + 2 * δ / Λ ^ k) + b₂) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hΛk.le
  exact ⟨hlo₁.trans e1, e2.trans hhi₁, hlo₂.trans e3, e4.trans hhi₂⟩

end MorphicPresentation

end

end GelfondSarnak.Morphic
