import GelfondSarnak.Morphic.ReturnSpectral

/-!
# The two cases of the secondary separation; the selection in the neutral case

Paper, subsection d:returns, the proofs of Proposition d:translation-configurations when
`ρ > 1` and when `ρ = 1`.

* `CellPt`, `MarginPoint`, `wVal`: a point `t` with depth-`k` positions and terminal active
  letters in `σ^k(A), σ^k(B)`, the required margins, and the value `W(t)g = (qP₁ − pP₂)g`;
* `SecondarySeparationExpanding` (proved in `ExpandingCase.lean` from Lemma d:local-modulus,
  `LocalModulus`, itself proved in `ModulusProof.lean`): the case `ρ > 1` (Lemmas d:prefix-graphs,
  d:local-modulus and the proof "when `ρ > 1`" up to the pigeonhole step);
* `NeutralMultidepth` (proved in `NeutralMultidepthProof.lean` from `NeutralDiameters`):
  Lemma d:neutral-multidepth;
* `exists_separated_points_of_multidepth`: the proof "when `ρ = 1`": increasing depths
  `h_i` with `c₁h_{i+1} > c₂h_i + 4(R+1)`, a maximal set of endpoint values with pairwise
  distances `> R+1`, distinct differences need distinct pairs;
* `secondarySeparation_of`: the case distinction `ρ > 1` / `ρ = 1`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

/-- A candidate point: a parameter `t`, positions `i₁, i₂` in `σ^k(A), σ^k(B)` and their letters. -/
structure CellPt (α : Type*) where
  /-- The parameter in `J` -/
  t : ℝ
  /-- The position in `σ^k(A)` -/
  i₁ : ℕ
  /-- The position in `σ^k(B)` -/
  i₂ : ℕ
  /-- The letter at `i₁` -/
  β₁ : α
  /-- The letter at `i₂` -/
  β₂ : α

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- The point carries active letters at its positions, its interval of radius `2δΛ^{-k}` lies in
`(j₀, j₁)` and inside the depth-`k` cells `Λ^{-k}(Pr + [0, r_β])` of both coordinates. -/
def MarginPoint (a₀ : D.Letter) (Dm p q : ℕ) (Λ δ : ℝ) (r : D.Letter → ℝ) (A B : D.Letter)
    (b₁ b₂ j₀ j₁ : ℝ) (k : ℕ) (x : CellPt D.Letter) : Prop :=
  D.Active a₀ x.β₁ ∧ D.Active a₀ x.β₂ ∧
  (D.letterIter k A)[x.i₁]? = some x.β₁ ∧ (D.letterIter k B)[x.i₂]? = some x.β₂ ∧
  (j₀ ≤ x.t - 2 * δ / Λ ^ k ∧ x.t + 2 * δ / Λ ^ k ≤ j₁) ∧
  ∀ s : ℝ, |s - x.t| ≤ 2 * δ / Λ ^ k →
    D.rowVal (D.prefixRow k A x.i₁) r ≤ Λ ^ k * ((Dm * p : ℝ) * s + b₁) ∧
    Λ ^ k * ((Dm * p : ℝ) * s + b₁) ≤ D.rowVal (D.prefixRow k A x.i₁) r + r x.β₁ ∧
    D.rowVal (D.prefixRow k B x.i₂) r ≤ Λ ^ k * ((Dm * q : ℝ) * s + b₂) ∧
    Λ ^ k * ((Dm * q : ℝ) * s + b₂) ≤ D.rowVal (D.prefixRow k B x.i₂) r + r x.β₂

/-- The value `W(t)g = (qP₁ − pP₂)g` at a point. -/
def wVal (p q k : ℕ) (A B : D.Letter) (g : D.Letter → ℝ) (x : CellPt D.Letter) : ℝ :=
  ∑ c, ((q : ℝ) * D.prefixRow k A x.i₁ c - p * D.prefixRow k B x.i₂ c) * g c

variable {D}

/-- Smaller margins are weaker. -/
theorem MarginPoint.mono {a₀ : D.Letter} {Dm p q : ℕ} {Λ δ δ' : ℝ} {r : D.Letter → ℝ}
    {A B : D.Letter} {b₁ b₂ j₀ j₁ : ℝ} {k : ℕ} {x : CellPt D.Letter} (hΛ : 0 < Λ)
    (hδ : δ' ≤ δ) (h : D.MarginPoint a₀ Dm p q Λ δ r A B b₁ b₂ j₀ j₁ k x) :
    D.MarginPoint a₀ Dm p q Λ δ' r A B b₁ b₂ j₀ j₁ k x := by
  have hle : 2 * δ' / Λ ^ k ≤ 2 * δ / Λ ^ k :=
    div_le_div_of_nonneg_right (by linarith) (pow_pos hΛ k).le
  obtain ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨by linarith, by linarith⟩, fun s hs => h7 s (hs.trans hle)⟩

end MorphicPresentation

open MorphicPresentation

/-- Statement, proved (`secondarySeparationExpanding_of` in `ExpandingCase.lean`, from Lemma
d:local-modulus, `LocalModulus`, proved as `localModulus_holds` in `ModulusProof.lean`). Paper,
subsection d:returns, Lemmas d:prefix-graphs and d:local-modulus and the proof of Proposition
d:translation-configurations when `ρ > 1`, up to the pigeonhole step: "On every compactly contained
open subinterval of `J`, the function `Φ(t) = qF_{z,A}(X₁(t)) − pF_{z,B}(X₂(t))` cannot be constant
almost everywhere. […] Choose `KB₀` points with distinct values. At depth `k` replace each by the
midpoint of the longest cut-free piece […]. Reference rows cancel in differences, so multiplying by
`ρ^k` proves (d:secondary-separation) for large fixed `k`."

`SecondarySeparation` restricted to spectral data with `ρ > 1`, the points as `MarginPoint`s. -/
def SecondarySeparationExpanding : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν], Ergodic D.orbitShift ν →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Dm : ℕ, 1 ≤ Dm → ∀ p q : ℕ, 1 ≤ p → p < q →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ → (∃ z ∈ D.returnRoots a₀, z ≠ (Λ : ℂ) ∧ 1 ≤ ‖z‖) →
    ∀ r : D.Letter → ℝ, (∀ c, ¬ D.Active a₀ c → r c = 0) →
      (∀ a, D.Active a₀ a →
        Tendsto (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) atTop (𝓝 (r a))) →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (ρ : ℝ) (n : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ),
      D.ReturnSpectralData a₀ Λ ρ ζ v → 1 < ρ → ∀ z ∈ orbitZ ζ,
    ∀ A B : D.Letter, D.Active a₀ A → D.Active a₀ B →
    ∀ b₁ b₂ j₀ j₁ : ℝ, j₀ < j₁ →
      (∀ t ∈ Set.Ioo j₀ j₁, 0 < (Dm * p : ℝ) * t + b₁ ∧ (Dm * p : ℝ) * t + b₁ < r A) →
      (∀ t ∈ Set.Ioo j₀ j₁, 0 < (Dm * q : ℝ) * t + b₂ ∧ (Dm * q : ℝ) * t + b₂ < r B) →
      ∀ (M : ℕ) (R : ℝ), ∃ (k : ℕ) (x : Fin M → CellPt D.Letter),
        (∀ j, D.MarginPoint a₀ Dm p q Λ δ r A B b₁ b₂ j₀ j₁ k (x j)) ∧
        ∀ i j, i ≠ j →
          R < |D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) (x j) -
            D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) (x i)|

/-- Statement, proved (`neutralMultidepth_of` in `NeutralMultidepthProof.lean`, from Lemma
d:neutral-diameters, `NeutralDiameters`). Paper, subsection d:returns, Lemma
d:neutral-multidepth (with Lemma d:neutral-diameters): "For `Ψ_k(t) = W(t)g(S^{-k}z)` there are
constants `c₁, c₂ > 0` and `h₀, l₀ ≥ 1` such that, whenever `h₀ ≤ h ≤ k − l₀`, two points with the
required depth-`k` margins satisfy `c₁h ≤ |Ψ_k(t) − Ψ_k(t')| ≤ c₂h`" (the proof chooses the two
points inside a joint cell of depth `k − h`), for spectral data with `ρ = 1`. -/
def NeutralMultidepth : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν], Ergodic D.orbitShift ν →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Dm : ℕ, 1 ≤ Dm → ∀ p q : ℕ, 1 ≤ p → p < q →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ → (∃ z ∈ D.returnRoots a₀, z ≠ (Λ : ℂ) ∧ 1 ≤ ‖z‖) →
    ∀ r : D.Letter → ℝ, (∀ c, ¬ D.Active a₀ c → r c = 0) →
      (∀ a, D.Active a₀ a →
        Tendsto (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) atTop (𝓝 (r a))) →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ),
      D.ReturnSpectralData a₀ Λ 1 ζ v → ∀ z ∈ orbitZ ζ,
    ∀ A B : D.Letter, D.Active a₀ A → D.Active a₀ B →
    ∀ b₁ b₂ j₀ j₁ : ℝ, j₀ < j₁ →
      (∀ t ∈ Set.Ioo j₀ j₁, 0 < (Dm * p : ℝ) * t + b₁ ∧ (Dm * p : ℝ) * t + b₁ < r A) →
      (∀ t ∈ Set.Ioo j₀ j₁, 0 < (Dm * q : ℝ) * t + b₂ ∧ (Dm * q : ℝ) * t + b₂ < r B) →
      ∃ (c₁ c₂ : ℝ) (h₀ l₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ h₀ ∧ 1 ≤ l₀ ∧
        ∀ k h : ℕ, h₀ ≤ h → h + l₀ ≤ k →
          ∃ x x' : CellPt D.Letter,
            D.MarginPoint a₀ Dm p q Λ δ r A B b₁ b₂ j₀ j₁ k x ∧
            D.MarginPoint a₀ Dm p q Λ δ r A B b₁ b₂ j₀ j₁ k x' ∧
            c₁ * h ≤ |D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) x -
              D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) x'| ∧
            |D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) x -
              D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) x'| ≤ c₂ * h

/-! ### The selection in the neutral case -/

/-- A maximal `d`-separated set of values: every value lies within `d` of it. -/
theorem exists_maximal_separated {E : Type*} [Fintype E] [DecidableEq E] (val : E → ℝ) {d : ℝ}
    (hd : 0 ≤ d) :
    ∃ S : Finset E, (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → d < |val s - val s'|) ∧
      ∀ e, ∃ s ∈ S, |val e - val s| ≤ d := by
  set 𝒮 : Finset (Finset E) := (Finset.univ : Finset E).powerset.filter
    (fun S => ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → d < |val s - val s'|) with h𝒮
  have hne : 𝒮.Nonempty := ⟨∅, by simp [h𝒮]⟩
  obtain ⟨S, hS, hmax⟩ := 𝒮.exists_max_image Finset.card hne
  have hSsep := (Finset.mem_filter.mp hS).2
  refine ⟨S, hSsep, fun e => ?_⟩
  by_contra hcon
  push Not at hcon
  have he : e ∉ S := fun heS => by
    have := hcon e heS
    rw [sub_self, abs_zero] at this
    linarith
  have hins : insert e S ∈ 𝒮 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    intro s hs s' hs' hss'
    rcases Finset.mem_insert.mp hs with h1 | h1 <;> rcases Finset.mem_insert.mp hs' with h2 | h2
    · exact (hss' (h1.trans h2.symm)).elim
    · rw [h1]; exact hcon s' h2
    · rw [h2, abs_sub_comm]; exact hcon s h1
    · exact hSsep s h1 s' h2 hss'
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem he] at this
  omega

/-- Distinct differences need distinct pairs: if the `N` differences `|val(e₁ i) − val(e₂ i)|`
are pairwise more than `4d` apart, a maximal `d`-separated set has at least `√N` elements. -/
theorem exists_separated_of_pairs {E : Type*} [Fintype E] [DecidableEq E] (val : E → ℝ) {d : ℝ}
    (hd : 0 ≤ d) {N : ℕ} (e₁ e₂ : Fin N → E)
    (hsep : ∀ i j, i ≠ j →
      4 * d < |(|val (e₁ i) - val (e₂ i)|) - (|val (e₁ j) - val (e₂ j)|)|) :
    ∃ S : Finset E, (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → d < |val s - val s'|) ∧
      N ≤ S.card * S.card := by
  obtain ⟨S, hSsep, hcov⟩ := exists_maximal_separated val hd
  choose sel hselS hsel using hcov
  refine ⟨S, hSsep, ?_⟩
  have hclose : ∀ i, |(|val (e₁ i) - val (e₂ i)|) - (|val (sel (e₁ i)) - val (sel (e₂ i))|)| ≤
      2 * d := by
    intro i
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have h1 := hsel (e₁ i)
    have h2 := hsel (e₂ i)
    calc |val (e₁ i) - val (e₂ i) - (val (sel (e₁ i)) - val (sel (e₂ i)))|
        = |(val (e₁ i) - val (sel (e₁ i))) - (val (e₂ i) - val (sel (e₂ i)))| := by ring_nf
      _ ≤ |val (e₁ i) - val (sel (e₁ i))| + |val (e₂ i) - val (sel (e₂ i))| := abs_sub _ _
      _ ≤ 2 * d := by linarith
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin N)))
    (t := S ×ˢ S) (fun i => (sel (e₁ i), sel (e₂ i)))
    (fun i _ => Finset.mem_product.mpr ⟨hselS _, hselS _⟩) (by
      intro i _ j _ hij
      by_contra hne
      have hi := hclose i
      have hj := hclose j
      simp only [Prod.mk.injEq] at hij
      rw [hij.1, hij.2] at hi
      have h4 := hsep i j hne
      have : |(|val (e₁ i) - val (e₂ i)|) - (|val (e₁ j) - val (e₂ j)|)| ≤ 4 * d := by
        calc _ = |((|val (e₁ i) - val (e₂ i)|) - (|val (sel (e₁ j)) - val (sel (e₂ j))|)) -
              ((|val (e₁ j) - val (e₂ j)|) - (|val (sel (e₁ j)) - val (sel (e₂ j))|))| := by
                ring_nf
          _ ≤ _ := abs_sub _ _
          _ ≤ 4 * d := by linarith
      linarith)
  simpa [Finset.card_product] using hcard

/-- Paper, proof of Proposition d:translation-configurations when `ρ = 1`: "Let `M_* = KB₀`.
Choose `M_*²` increasing integers `h_i ≥ h₀` with `c₁h_{i+1} > c₂h_i + 4(R+1)`, and fix
`k = l₀ + h_{M_*²}`. The preceding lemma gives that many absolute differences at this same
level, pairwise separated by more than `4(R+1)`. Choose a maximal set of their endpoint values
with pairwise distances `> R+1`. […] Distinct differences need distinct pairs. Hence at least
`M_*` endpoint values were selected." Abstract form for points of any type. -/
theorem exists_separated_points_of_multidepth {P : Type*} (MP : ℕ → P → Prop) (W : ℕ → P → ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) {h₀ l₀ : ℕ}
    (hpairs : ∀ k h : ℕ, h₀ ≤ h → h + l₀ ≤ k →
      ∃ x x', MP k x ∧ MP k x' ∧ c₁ * h ≤ |W k x - W k x'| ∧ |W k x - W k x'| ≤ c₂ * h)
    (M : ℕ) (R : ℝ) :
    ∃ (k : ℕ) (y : Fin M → P), (∀ j, MP k (y j)) ∧ ∀ i j, i ≠ j → R < |W k (y j) - W k (y i)| := by
  classical
  set d : ℝ := |R| + 1 with hd
  have hd0 : 0 ≤ d := by positivity
  have hRd : R < d := by linarith [le_abs_self R]
  set N : ℕ := M * M + 1 with hN
  set f : ℕ → ℕ := fun a => a + ⌈(c₂ * a + 4 * d) / c₁⌉₊ + 1 with hf
  set hs : ℕ → ℕ := fun i => f^[i] h₀ with hhs
  have hs_succ : ∀ i, hs (i + 1) = hs i + ⌈(c₂ * hs i + 4 * d) / c₁⌉₊ + 1 := fun i => by
    simp only [hhs]
    rw [Function.iterate_succ_apply']
  have hs_zero : hs 0 = h₀ := rfl
  have hs_mono : Monotone hs := monotone_nat_of_le_succ fun i => by rw [hs_succ]; omega
  have hs_ge : ∀ i, h₀ ≤ hs i := fun i => hs_zero ▸ hs_mono (Nat.zero_le i)
  have hs_gap : ∀ i j, i < j → c₂ * hs i + 4 * d < c₁ * hs j := by
    intro i j hij
    have h1 : ((hs (i + 1) : ℕ) : ℝ) ≤ hs j := by exact_mod_cast hs_mono hij
    have h2 : (c₂ * hs i + 4 * d) / c₁ < hs (i + 1) := by
      rw [hs_succ]
      push_cast
      linarith [Nat.le_ceil ((c₂ * hs i + 4 * d) / c₁), (Nat.cast_nonneg (hs i) : (0 : ℝ) ≤ hs i)]
    rw [div_lt_iff₀ hc₁] at h2
    nlinarith
  set k : ℕ := hs N + l₀ with hk
  have hpk : ∀ i : Fin N, ∃ x x', MP k x ∧ MP k x' ∧ c₁ * hs i ≤ |W k x - W k x'| ∧
      |W k x - W k x'| ≤ c₂ * hs i := fun i =>
    hpairs k (hs i) (hs_ge i) (by have := hs_mono (le_of_lt i.2); omega)
  choose x x' hx hx' hlo hhi using hpk
  let pt : Fin N × Bool → P := fun e => if e.2 then x e.1 else x' e.1
  have hpt : ∀ e, MP k (pt e) := fun e => by
    by_cases he : e.2
    · simp only [pt, he, if_true]; exact hx e.1
    · simp only [pt, he]; exact hx' e.1
  obtain ⟨S, hSsep, hNS⟩ := exists_separated_of_pairs (fun e => W k (pt e)) hd0
    (fun i => (i, true)) (fun i => (i, false)) (by
      intro i j hij
      simp only [pt, if_true, Bool.false_eq_true, if_false]
      rcases lt_or_gt_of_ne hij with h | h
      · have := hs_gap i j h
        rw [abs_sub_comm, abs_of_pos (by linarith [hlo j, hhi i])]
        linarith [hlo j, hhi i]
      · have := hs_gap j i h
        rw [abs_of_pos (by linarith [hlo i, hhi j])]
        linarith [hlo i, hhi j])
  have hMS : M ≤ S.card := by
    have : M * M < S.card * S.card := by omega
    exact (Nat.mul_self_lt_mul_self_iff.mp this).le
  let e : Fin M → Fin N × Bool := fun j => (S.equivFin.symm (Fin.castLE hMS j) : Fin N × Bool)
  have he_mem : ∀ j, e j ∈ S := fun j => (S.equivFin.symm (Fin.castLE hMS j)).2
  have he_inj : Function.Injective e := by
    intro a b hab
    have := Subtype.ext hab
    exact Fin.castLE_injective hMS (S.equivFin.symm.injective this)
  refine ⟨k, fun j => pt (e j), fun j => hpt (e j), fun i j hij => ?_⟩
  have := hSsep (e j) (he_mem j) (e i) (he_mem i) (he_inj.ne (Ne.symm hij))
  linarith

/-- Paper, subsection d:returns: the secondary separation in both cases, `ρ > 1`
(`SecondarySeparationExpanding`) and `ρ = 1` (`NeutralMultidepth` and the selection
`exists_separated_points_of_multidepth`), with the smaller of the two margins. -/
theorem secondarySeparation_of (hE : SecondarySeparationExpanding) (hN : NeutralMultidepth) :
    SecondarySeparation := by
  intro D hD ν _ hν a₀ hgr hmass hpred Dm hDm p q hp hpq Λ hΛ hroot r hr0 hr
  obtain ⟨δ₁, hδ₁, hE'⟩ := hE D hD ν hν a₀ hgr hmass hpred Dm hDm p q hp hpq Λ hΛ hroot r hr0 hr
  obtain ⟨δ₂, hδ₂, hN'⟩ := hN D hD ν hν a₀ hgr hmass hpred Dm hDm p q hp hpq Λ hΛ hroot r hr0 hr
  have hΛ0 : 0 < Λ := by linarith [hΛ.1]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro ρ n ζ v hdata z hz A B hA hB b₁ b₂ j₀ j₁ hj hX₁ hX₂ M R
  -- the points of either case, as `MarginPoint`s for `min δ₁ δ₂`
  have key : ∃ (k : ℕ) (x : Fin M → CellPt D.Letter),
      (∀ j, D.MarginPoint a₀ Dm p q Λ (min δ₁ δ₂) r A B b₁ b₂ j₀ j₁ k (x j)) ∧
      ∀ i j, i ≠ j →
        R < |D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) (x j) -
          D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) (x i)| := by
    rcases eq_or_lt_of_le hdata.1 with hρ | hρ
    · subst hρ
      obtain ⟨c₁, c₂, h₀, l₀, hc₁, -, -, -, hpairs⟩ :=
        hN' n ζ v hdata z hz A B hA hB b₁ b₂ j₀ j₁ hj hX₁ hX₂
      obtain ⟨k, y, hy, hsep⟩ := exists_separated_points_of_multidepth
        (fun k x => D.MarginPoint a₀ Dm p q Λ δ₂ r A B b₁ b₂ j₀ j₁ k x)
        (fun k x => D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) x) hc₁ hpairs M R
      exact ⟨k, y, fun j => (hy j).mono hΛ0 (min_le_right _ _), hsep⟩
    · obtain ⟨k, y, hy, hsep⟩ :=
        hE' ρ n ζ v hdata hρ z hz A B hA hB b₁ b₂ j₀ j₁ hj hX₁ hX₂ M R
      exact ⟨k, y, fun j => (hy j).mono hΛ0 (min_le_left _ _), hsep⟩
  obtain ⟨k, x, hx, hsep⟩ := key
  refine ⟨k, fun j => (x j).t, fun j => (x j).i₁, fun j => (x j).i₂, fun j => (x j).β₁,
    fun j => (x j).β₂, fun j => ⟨(hx j).1, (hx j).2.1⟩,
    fun j => ⟨(hx j).2.2.1, (hx j).2.2.2.1⟩, fun j => (hx j).2.2.2.2.1,
    fun j => (hx j).2.2.2.2.2, fun i j hij => ?_⟩
  have h := hsep i j hij
  simp only [MorphicPresentation.wVal, ← Finset.sum_sub_distrib, ← sub_mul] at h
  exact h

end

end GelfondSarnak.Morphic
