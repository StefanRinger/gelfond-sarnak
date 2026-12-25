import GelfondSarnak.PisotNumeration.CNegLowHyp
import GelfondSarnak.PisotNumeration.CLocTreeHyp

/-!
# Case (B): the data produced by the upper tree

Paper, c:pisot-local (proof), case (B): the copies `(σ, i, j)` at the cube vertices of the
histories of c:upper-tree, with conjugated factors at the vertices of odd parity
(`cnegVertexF`), carry an integrated lower mean equal to the integrated mean of the tree's lower
means (`cneg_lowerMean_eq`), and satisfy the hypotheses of the case-(B) lower elimination
(`cneg_tree_lowerHyp`, from the case-(P) part `cloc_tree_lowerHyp` with `c = 1` and the
negative tests at the vertices).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### Conjugated factors -/

/-- The factors of a copy at a vertex of odd parity: conjugated functions, frequency `−θ`. -/
def cnegConjF (F : CNegFactors) : CNegFactors where
  disc := fun r w => conj (F.disc r w)
  ndisc := fun r w => conj (F.ndisc r w)
  cent := fun w => conj (F.cent w)
  θ := -F.θ

open Classical in
/-- The factors of the copy `(σ, i, j)`. -/
def cnegVertexF {A : ℕ} (σ : Fin A → Bool) (F : CNegFactors) : CNegFactors :=
  if Odd (Finset.univ.filter fun k => σ k = true).card then cnegConjF F else F

theorem cnegConjF_bounded {F : CNegFactors} (hF : F.Bounded) : (cnegConjF F).Bounded :=
  ⟨fun r w => by simpa [cnegConjF] using hF.1 r w, fun r w => by simpa [cnegConjF] using hF.2.1 r w,
    fun w => by simpa [cnegConjF] using hF.2.2 w⟩

theorem cnegVertexF_bounded {A : ℕ} (σ : Fin A → Bool) {F : CNegFactors} (hF : F.Bounded) :
    (cnegVertexF σ F).Bounded := by
  unfold cnegVertexF; split_ifs
  · exact cnegConjF_bounded hF
  · exact hF

theorem cnegVertexF_zero {A : ℕ} (F : CNegFactors) :
    cnegVertexF (A := A) (fun _ => false) F = F := by
  unfold cnegVertexF
  simp

theorem cneg_lowerValue_conj {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng) (F : CNegFactors)
    (v : ℝ) :
    conj (cnegLowerValue β g₀ ε N i F v) = cnegLowerValue β g₀ ε N i (cnegConjF F) v := by
  unfold cnegLowerValue cnegConjF
  simp only [map_mul, map_prod]
  congr 1
  split_ifs
  · rw [neg_mul, cloc_eR_neg]
  · simp

theorem cneg_lowerValue_vertex {ng A : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng)
    (σ : Fin A → Bool) (F : CNegFactors) (v : ℝ) :
    cupConj σ (cnegLowerValue β g₀ ε N i F v) = cnegLowerValue β g₀ ε N i (cnegVertexF σ F) v := by
  unfold cupConj cnegVertexF
  split_ifs
  · exact cneg_lowerValue_conj g₀ ε N i F v
  · rfl

theorem cneg_lowerValue_norm_le {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) (i : Fin ng) {F : CNegFactors}
    (hF : F.Bounded) (v : ℝ) : ‖cnegLowerValue β g₀ ε N i F v‖ ≤ 1 := by
  unfold cnegLowerValue
  rw [norm_mul, norm_mul, norm_mul]
  have h1 : ‖∏ r ∈ clocDiscSet β g₀ ε N i,
      F.disc r (clocWord β v (r * csampW β ε N) (csampW β ε N))‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun r _ => hF.1 _ _)
  have h1' : ‖∏ r ∈ cnegNegSet β ε N, F.ndisc r (cnegNegWord β v r (csampW β ε N))‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun r _ => hF.2.1 _ _)
  have h3 : ‖(if i = g₀ then
      eR (F.θ * ((clocWord β v (csampK β ε N + csampW β ε N) (csampW β ε N)).sum : ℝ))
      else 1)‖ ≤ 1 := by
    split_ifs
    · exact (cchar_norm_eR _).le
    · simp
  have h2 := hF.2.2 (cnegCentWord β ε N v)
  have := mul_le_mul (mul_le_mul (mul_le_mul h1 h1' (norm_nonneg _) zero_le_one) h2
    (norm_nonneg _) (by norm_num)) h3 (norm_nonneg _) (by norm_num)
  simpa using this

/-! ### The data measure of the vertex copies -/

section Omega

variable {sh : CSampLocalShape β} (data : CSampLocalData sh) {A : ℕ}
  (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι))
  (p : Fin data.count → Prop) [DecidablePred p]

/-- The integrated lower mean of the copies is the integrated lower mean of the histories,
case (B). -/
theorem cneg_lowerMean_eq (ε N : ℝ) (F : Fin sh.ng → Fin sh.nS → CNegFactors) :
    cnegLowerMean β sh.g₀ ε N (fun κ : clocCp A sh => κ.2.1)
        (fun κ => cnegVertexF κ.1 (F κ.2.1 κ.2.2)) (clocΩmass data B hist p)
        (clocΩarg data B hist) =
      ∑ ι, (if p ι then data.mass ι else 0) * (hist ι).mean (fun b pairs =>
        cupLowerMean (csampT β ε N) (data.datum ι).step (data.datum ι).P
          (fun i j => cnegLowerValue β sh.g₀ ε N i (F i j)) ((hist ι).point b pairs)) := by
  unfold cnegLowerMean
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
  rw [cneg_lowerValue_vertex]
  rfl

end Omega

/-! ### The hypotheses of the lower elimination -/

section Hyp

variable (sh : CSampLocalShape β) (ε N : ℝ) (data : CSampLocalData sh) {A : ℕ}
  (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι)) (p : Fin data.count → Prop)
  [DecidablePred p]

theorem cneg_mass_pos (ω : clocΩ data B hist) (hω : 0 < clocΩmass data B hist p ω) :
    p ω.1 ∧ 0 < (hist ω.1).base.weight ω.2.1 * clocSeqW A ((hist ω.1).law ω.2.1) ω.2.2 := by
  unfold clocΩmass at hω
  by_cases hpω : p ω.1
  · rw [if_pos hpω, mul_assoc] at hω
    exact ⟨hpω, pos_of_mul_pos_right hω (data.mass_nonneg _)⟩
  · rw [if_neg hpω] at hω; simp at hω

/-- Paper, c:pisot-local (proof), case (B): the data produced by the upper tree satisfy the
hypotheses of the case-(B) lower elimination. -/
theorem cneg_tree_lowerHyp (hyp : CNegLocalHyp sh ε N data)
    (bad bad' : Finset (Fin data.count))
    (hbad : ∀ ι, 0 < data.mass ι → ι ∉ bad → CSampSlopeTests (1 : Fld β) sh ε N (data.datum ι))
    (hbad' : ∀ ι, 0 < data.mass ι → ι ∉ bad' → CNegSlopeTests sh ε N (data.datum ι))
    (hp : ∀ ι, p ι → 0 < data.mass ι ∧ ι ∉ bad ∧ ι ∉ bad')
    {CU : ℝ} (hCU : 0 ≤ CU) (hQ : 0 ≤ csampQ β ε N)
    (hQ20 : CU * csampQ β ε N ^ (-20 : ℝ) ≤ csampQ β ε N ^ (-5 : ℝ))
    (hQ5 : sh.massBound * (CU * csampQ β ε N ^ (-5 : ℝ)) ≤ csampQ β ε N ^ (-1 : ℝ))
    (hQη : csampQ β ε N ^ csampEtaStar β ≤ csampQ β ε N ^ 6)
    (h2 : ∀ ι, p ι → ∀ E : Set ℤ, |(hist ι).base.real (fun b => E.indicator 1 ((hist ι).X b)) -
        cupRealMean ⌊N ^ 2⌋₊ (E.indicator 1)| ≤ CU * csampQ β ε N ^ (-5 : ℝ))
    (h4 : ∀ ι, p ι → (hist ι).AlmostSurely
      (fun b pairs => ∀ σ, |((hist ι).point b pairs σ : ℝ)| ≤ 2 * N ^ 2))
    (h6 : ∀ ι, p ι → ∀ b, (hist ι).base.weight b ≠ 0 → ∀ k : Fin A,
      ∀ pre : List (Fin (B ι) × Fin (B ι)),
      pre.length = k.val → ∀ a' : Fin (dimP β) → ℤ, a' ≠ 0 →
      (∀ m, |(a' m : ℝ)| ≤ csampQ β ε N ^ 6) →
      ∀ H : Polynomial ℝ, H.natDegree ≤ sh.s →
        H.coeff sh.s = cupRow a' (fun m => (data.datum ι).lead sh.g₀ *
          csampPt β ((1 : Fld β) : ℝ) (csampRstar β ε N) 1 m) * ((hist ι).D b k : ℝ) ^ sh.s →
        ‖((hist ι).law b pre).complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤
          CU * csampQ β ε N ^ (-20 : ℝ)) :
    CNegLowerHyp sh.g₀ (fun κ : clocCp A sh => κ.2.1) (clocκ₀ sh) sh.massBound
      (max |sh.Cdom| sh.massBound) (|sh.C₁| + 1) (max sh.CF 1) ε N
      (clocΩmass data B hist p) (clocΩvel data B hist) (clocΩarg data B hist) := by
  classical
  refine ⟨cloc_tree_lowerHyp (1 : Fld β) sh ε N data B hist p hyp.pos bad hbad
    (fun ι h => ⟨(hp ι h).1, (hp ι h).2.1⟩) hCU hQ hQ20 hQ5 hQη h2 h4 h6, ?_, ?_⟩
  · intro ω hω
    obtain ⟨hpω, _⟩ := cneg_mass_pos sh data B hist p ω hω
    obtain ⟨hm, -, hnb⟩ := hp ω.1 hpω
    exact (cnegSlopeTests_iff sh ε N _).1 (hbad' ω.1 hm hnb)
  · intro ω hω κ t ht jj hjj m
    obtain ⟨hpω, hw⟩ := cneg_mass_pos sh data B hist p ω hω
    obtain ⟨hm, -⟩ := hp ω.1 hpω
    have hz := (hist ω.1).cloc_of_almostSurely (h4 ω.1 hpω) ω.2.1 ω.2.2 hw κ.1
    have hT := hyp.affine ω.1 hm κ.2.1 κ.2.2 ((hist ω.1).point ω.2.1 (List.ofFn ω.2.2) κ.1) t
      hz ht jj hjj m
    simpa [clocΩarg, clocΩvel] using hT

end Hyp

end GelfondSarnak.PisotNumeration
