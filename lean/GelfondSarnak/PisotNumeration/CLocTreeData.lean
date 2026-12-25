import GelfondSarnak.PisotNumeration.CLocSeq

/-!
# The data of the lower elimination produced by the upper tree

Paper, c:pisot-local (proof): after Lemma c:upper-tree the remaining arguments are
`P_ij(z_σ + d_st t)` at the cube vertices `z_σ`. For the lower elimination these are copies
`κ = (σ, i, j)` of group `i`; the data measure lives on the data `ι`, the base `b` of the
history and the pair sequence `s` (`clocΩ`), with mass `m(ι) · w(b) · W(s)`. The conjugation of
the vertex `σ` is absorbed into the factors of the copy (`clocConjF`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot
open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### The conclusion of the upper tree for a fixed history -/

/-- The body of `UpperTreeConclusion` for one history (`clocTreeGood_iff`). -/
def ClocTreeGood {ι : Type} [Fintype ι] {ng nS d dstar : ℕ} (s A B : ℕ) (N Q C c : ℝ)
    (T dst R₀ : ℕ) (tw : MvPolynomial (Fin 2) ℝ) (P : Fin ng → Fin nS → Polynomial ℝ)
    (grp : ι → Fin ng) (v : ι → Fin d → ℝ) (f : ι → Fin nS → (Fin d → ℝ) → ℂ)
    (αC : Fin dstar → ℝ) (hist : CUpHistory A B) : Prop :=
    (∀ φ : ℤ → ℝ, hist.base.real (fun b => φ (hist.x b)) = cupRealMean ⌊N ^ 2⌋₊ φ) ∧
    (∀ E : Set ℤ, |hist.base.real (fun b => E.indicator 1 (hist.X b)) -
        cupRealMean ⌊N ^ 2⌋₊ (E.indicator 1)| ≤ C * Q ^ (-5 : ℝ)) ∧
    (∀ b, hist.base.weight b ≠ 0 →
      hist.X b ≡ hist.x b [ZMOD (R₀ : ℤ)] ∧ ∀ k, (R₀ : ℤ) ∣ hist.D b k) ∧
    hist.AlmostSurely (fun b pairs => ∀ σ, |(hist.point b pairs σ : ℝ)| ≤ 2 * N ^ 2) ∧
    (s = 1 → ∀ b, hist.base.weight b ≠ 0 → hist.X b = hist.x b ∧ ∀ k, hist.D b k = R₀) ∧
    (∀ b, hist.base.weight b ≠ 0 → ∀ k : Fin A, ∀ pre : List (Fin B × Fin B),
      pre.length = k.val → ∀ a' : Fin dstar → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ Q ^ 6) →
      ∀ H : Polynomial ℝ, H.natDegree ≤ s →
        H.coeff s = cupRow a' αC * (hist.D b k : ℝ) ^ s →
        ‖(hist.law b pre).complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤ C * Q ^ (-20 : ℝ)) ∧
    ∀ Fl : Fin ng → Fin nS → ℝ → ℂ, (∀ i j y, ‖Fl i j y‖ ≤ 1) →
      ‖cupOriginalMean ⌊N ^ 2⌋₊ T dst tw P grp v f Fl‖ ^ (2 ^ A) ≤
        hist.mean (fun b pairs => cupLowerMean T dst P Fl (hist.point b pairs)) +
          C * Q ^ (-c)

theorem clocTreeGood_iff {ι : Type} [Fintype ι] {ng nS d dstar : ℕ} (s A B : ℕ) (N Q C c : ℝ)
    (T dst R₀ : ℕ) (tw : MvPolynomial (Fin 2) ℝ) (P : Fin ng → Fin nS → Polynomial ℝ)
    (grp : ι → Fin ng) (v : ι → Fin d → ℝ) (f : ι → Fin nS → (Fin d → ℝ) → ℂ)
    (αC : Fin dstar → ℝ) :
    UpperTreeConclusion s A B N Q C c T dst R₀ tw P grp v f αC ↔
      ∃ hist : CUpHistory A B, ClocTreeGood s A B N Q C c T dst R₀ tw P grp v f αC hist :=
  Iff.rfl

/-- A trivial history (used for the data not handled at a given number of directions). -/
def clocTrivHist (A : ℕ) : CUpHistory A 1 where
  Base := Unit
  base := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  x := fun _ => 0
  X := fun _ => 0
  D := fun _ _ => 0
  law := fun _ _ => ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

/-! ### Conjugated factors -/

/-- The factors of a copy at a vertex of odd parity: conjugated functions, frequency `−θ`. -/
def clocConjF {nτ : ℕ} (F : CLocFactors nτ) : CLocFactors nτ where
  disc := fun r w => conj (F.disc r w)
  cent := fun ws z => conj (F.cent ws z)
  θ := -F.θ

open Classical in
/-- The factors of the copy `(σ, i, j)`. -/
def clocVertexF {nτ A : ℕ} (σ : Fin A → Bool) (F : CLocFactors nτ) : CLocFactors nτ :=
  if Odd (Finset.univ.filter fun k => σ k = true).card then clocConjF F else F

theorem clocConjF_bounded {nτ : ℕ} {F : CLocFactors nτ} (hF : F.Bounded) :
    (clocConjF F).Bounded :=
  ⟨fun r w => by simpa [clocConjF] using hF.1 r w, fun ws z => by simpa [clocConjF] using hF.2 ws z⟩

theorem clocVertexF_bounded {nτ A : ℕ} (σ : Fin A → Bool) {F : CLocFactors nτ}
    (hF : F.Bounded) : (clocVertexF σ F).Bounded := by
  unfold clocVertexF; split_ifs
  · exact clocConjF_bounded hF
  · exact hF

theorem cloc_eR_neg (x : ℝ) : eR (-x) = conj (eR x) := by
  unfold eR
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem cloc_lowerValue_conj (c : Fld β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (D₁ L : ℕ) (i : Fin ng) (F : CLocFactors nτ) (v : ℝ) :
    conj (clocLowerValue c g₀ ε N τ D₁ L i F v) =
      clocLowerValue c g₀ ε N τ D₁ L i (clocConjF F) v := by
  unfold clocLowerValue clocConjF
  simp only [map_mul, map_prod]
  congr 1
  split_ifs
  · rw [neg_mul, cloc_eR_neg]
  · simp

theorem cloc_lowerValue_vertex (c : Fld β) {ng nτ A : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (D₁ L : ℕ) (i : Fin ng) (σ : Fin A → Bool) (F : CLocFactors nτ) (v : ℝ) :
    cupConj σ (clocLowerValue c g₀ ε N τ D₁ L i F v) =
      clocLowerValue c g₀ ε N τ D₁ L i (clocVertexF σ F) v := by
  unfold cupConj clocVertexF
  split_ifs
  · exact cloc_lowerValue_conj c g₀ ε N τ D₁ L i F v
  · rfl

theorem cloc_cupConj_prod {A : ℕ} (σ : Fin A → Bool) {X : Type} (s : Finset X) (g : X → ℂ) :
    cupConj σ (∏ x ∈ s, g x) = ∏ x ∈ s, cupConj σ (g x) := by
  unfold cupConj; split_ifs
  · exact map_prod _ _ _
  · rfl

theorem cloc_lowerValue_norm_le (c : Fld β) {ng nτ : ℕ} (g₀ : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (D₁ L : ℕ) (i : Fin ng) {F : CLocFactors nτ} (hF : F.Bounded) (v : ℝ) :
    ‖clocLowerValue c g₀ ε N τ D₁ L i F v‖ ≤ 1 := by
  unfold clocLowerValue
  rw [norm_mul, norm_mul]
  have h1 : ‖∏ r ∈ clocDiscSet β g₀ ε N i,
      F.disc r (clocWord β (v / (c : ℝ)) (r * csampW β ε N) (csampW β ε N))‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun r _ => hF.1 _ _)
  have h3 : ‖(if i = g₀ then
      eR (F.θ * ((clocWord β (v / (c : ℝ)) (csampK β ε N + csampW β ε N)
        (csampW β ε N)).sum : ℝ)) else 1)‖ ≤ 1 := by
    split_ifs
    · unfold eR
      rw [Complex.norm_exp]
      simp
    · simp
  have h2 := hF.2 (fun a => clocWord β ((v + (τ a : ℝ)) / (c : ℝ))
        (csampA1 β * csampW β ε N) (csampA1 β * csampW β ε N)) (clocRem β c D₁ L v)
  have := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _)
    (by norm_num)
  simpa using this

/-! ### The data measure on bases and pair sequences -/

section Omega

variable {sh : CSampLocalShape β} (data : CSampLocalData sh) {A : ℕ}
  (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι))

/-- The configurations: a datum, a base of its history and a pair sequence. -/
abbrev clocΩ : Type := Σ ι : Fin data.count, (hist ι).Base × (Fin A → Fin (B ι) × Fin (B ι))

/-- The copies `(σ, i, j)`. -/
abbrev clocCp (A : ℕ) (sh : CSampLocalShape β) : Type := (Fin A → Bool) × Fin sh.ng × Fin sh.nS

variable (p : Fin data.count → Prop) [DecidablePred p]

/-- The mass `m(ι) w(b) W(s)` (zero off the selected data `p`). -/
def clocΩmass (ω : clocΩ data B hist) : ℝ :=
  (if p ω.1 then data.mass ω.1 else 0) * (hist ω.1).base.weight ω.2.1 *
    clocSeqW A ((hist ω.1).law ω.2.1) ω.2.2

/-- The velocities of a configuration. -/
def clocΩvel (ω : clocΩ data B hist) : Fin sh.ng → Fin (dimP β - 1) → ℝ :=
  (data.datum ω.1).vel

/-- The argument `t ↦ P_ij(z_σ + d_st t)` of the copy `(σ, i, j)`. -/
def clocΩarg (ω : clocΩ data B hist) (κ : clocCp A sh) (t : ℤ) : ℝ :=
  ((data.datum ω.1).P κ.2.1 κ.2.2).eval
    (((hist ω.1).point ω.2.1 (List.ofFn ω.2.2) κ.1 : ℤ) + ((data.datum ω.1).step : ℝ) * t)

theorem clocΩmass_nonneg (ω : clocΩ data B hist) : 0 ≤ clocΩmass data B hist p ω := by
  unfold clocΩmass
  refine mul_nonneg (mul_nonneg ?_ ((hist ω.1).base.nonneg _)) (clocSeqW_nonneg _ _ _)
  split_ifs
  · exact data.mass_nonneg _
  · exact le_rfl

theorem clocΩmass_sum_inner (ι : Fin data.count) (g : (hist ι).Base → List (Fin (B ι) × Fin (B ι)) → ℝ) :
    ∑ x : (hist ι).Base × (Fin A → Fin (B ι) × Fin (B ι)),
        clocΩmass data B hist p ⟨ι, x⟩ * g x.1 (List.ofFn x.2) =
      (if p ι then data.mass ι else 0) * (hist ι).mean g := by
  rw [CUpHistory.cloc_mean_eq_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [clocΩmass]
  ring

theorem clocΩmass_sum :
    ∑ ω, clocΩmass data B hist p ω = ∑ ι, (if p ι then data.mass ι else 0) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have h := clocΩmass_sum_inner data B hist p ι (fun _ _ => 1)
  simp only [mul_one] at h
  rw [h]
  have : (hist ι).mean (fun _ _ => 1) = 1 := by
    rw [CUpHistory.cloc_mean_eq_sum]
    simp_rw [mul_one, ← Finset.mul_sum, clocSeqW_sum, mul_one]
    exact (hist ι).base.total
  rw [this, mul_one]

/-- The integrated lower mean of the copies is the integrated lower mean of the histories. -/
theorem cloc_lowerMean_eq (c : Fld β) (ε N : ℝ) {nτ : ℕ} (τ : Fin nτ → ℕ) (D₁ L : ℕ)
    (F : Fin sh.ng → Fin sh.nS → CLocFactors nτ) :
    clocLowerMean c sh.g₀ ε N τ D₁ L (fun κ : clocCp A sh => κ.2.1)
        (fun κ => clocVertexF κ.1 (F κ.2.1 κ.2.2)) (clocΩmass data B hist p)
        (clocΩarg data B hist) =
      ∑ ι, (if p ι then data.mass ι else 0) * (hist ι).mean (fun b pairs =>
        cupLowerMean (csampT β ε N) (data.datum ι).step (data.datum ι).P
          (fun i j => clocLowerValue c sh.g₀ ε N τ D₁ L i (F i j)) ((hist ι).point b pairs)) := by
  unfold clocLowerMean
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [← clocΩmass_sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  unfold cupLowerMean
  congr 2
  funext t
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [cloc_cupConj_prod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cloc_cupConj_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [cloc_lowerValue_vertex]
  rfl

end Omega

end GelfondSarnak.PisotNumeration
