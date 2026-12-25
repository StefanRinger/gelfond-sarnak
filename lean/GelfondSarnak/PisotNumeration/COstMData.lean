import GelfondSarnak.PisotNumeration.COstLBand
import GelfondSarnak.PisotNumeration.CLocFinal

/-!
# Ostrowski local estimate (assembly): the data of the lower elimination after the upper tree

Paper, c:ostrowski-local (proof): after Lemma c:upper-tree the remaining arguments are
`R_ij(z_σ + u₀ t)` at the cube vertices `z_σ`. For the lower elimination these are copies
`κ = (σ, i, j)` of group `i`; the data measure lives on the data `ι`, the base `b` of the history
and the pair sequence `s` (`costmΩ`), with mass `m(ι) · w(b) · W(s)`. The conjugation of the
vertex `σ` is absorbed into the factors of the copy (`costlVertexF`).

We also record that the paper's retained first-prefix characters `e((−1)^{i−1} θ_j Z_{h_1}(αv))`
in the groups `i ≠ g` are bounded functions of the first word `[h_0, h_1) = [0, h_1)`
(`costm_firstZ_eq_sum`, `costm_paper_lowerValue`), so the formal statement of
c:ostrowski-local, which discards the first window in these groups, contains the paper's.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak

/-! ### The paper's retained characters in the groups `i ≠ g` -/

/-- `Z_{h_1}(x)` is the digit sum of the first word `[h_0, h_1) = [0, h_1)`. -/
lemma costm_firstZ_eq_sum (a : ℕ → ℕ) (ε N x : ℝ) :
    costcZ a (costlh a ε N 1) x = (costlWin a ε N 1 x).sum := by
  unfold costcZ costlWin costlWord
  rw [costl_h_zero, Nat.sub_zero]
  simp only [zero_add]
  induction costlh a ε N 1 with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

/-- Paper, c:ostrowski-local: in a group `i ≠ g` the paper's retained character
`e(θ Z_{h_1}(αv))` is the factor of the discarded first window `w ↦ e(θ ∑ w)`. -/
lemma costm_paper_lowerValue (a : ℕ → ℕ) {ng : ℕ} (g₀ i : Fin ng) (hi : i ≠ g₀) (ε N : ℝ)
    (hε : 0 < ε) (D : ℕ → List ℕ → ℂ) (θ v : ℝ) :
    costlLowerValue a g₀ ε N i
        ⟨fun r w => if r = 1 then eR (θ * (w.sum : ℝ)) else D r w, 0⟩ v =
      (∏ r ∈ Icc 2 (costlH ε), D r (costlWin a ε N r (alpha a * v))) *
        eR (θ * (costcZ a (costlh a ε N 1) (alpha a * v) : ℝ)) := by
  unfold costlLowerValue
  rw [if_neg hi, mul_one]
  have hH : 1 ≤ costlH ε := by
    unfold costlH; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hdisc : costlDisc g₀ ε i = insert 1 (Icc 2 (costlH ε)) := by
    ext r
    simp only [costlDisc, mem_filter, mem_Icc, mem_insert, hi, false_and, not_false_eq_true,
      and_true]
    omega
  rw [hdisc, prod_insert (by simp)]
  dsimp only
  rw [if_pos rfl, costm_firstZ_eq_sum, mul_comm]
  congr 1
  refine prod_congr rfl fun r hr => ?_
  rw [if_neg (by simp only [mem_Icc] at hr; omega)]

/-! ### Exponentials -/

lemma costm_ePhase_eq_e (x : ℝ) : Pisot.ePhase x = GelfondSarnak.e x := by
  rw [Pisot.ePhase_eq_exp, GelfondSarnak.e_eq_exp]
  congr 1
  push_cast
  ring

lemma costm_vertexF_zero {A ng nS : ℕ} (F : Fin ng → Fin nS → COstLFactors) (i : Fin ng)
    (j : Fin nS) : costlVertexF (A := A) F ((fun _ => false), i, j) = F i j := by
  unfold costlVertexF
  simp

/-! ### The data measure on bases and pair sequences -/

section Omega

variable {sh : COstLShape} (data : COstLData sh) {A : ℕ}
  (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι))

/-- The configurations: a datum, a base of its history and a pair sequence. -/
abbrev costmΩ : Type := Σ ι : Fin data.count, (hist ι).Base × (Fin A → Fin (B ι) × Fin (B ι))

/-- The copies `(σ, i, j)`. -/
abbrev costmCp (A : ℕ) (sh : COstLShape) : Type := (Fin A → Bool) × Fin sh.ng × Fin sh.nS

/-- The distinguished copy `(0, g, j_*)`. -/
def costmκ₀ (A : ℕ) (sh : COstLShape) : costmCp A sh := (fun _ => false, sh.g₀, sh.jstar)

variable (p : Fin data.count → Prop) [DecidablePred p]

/-- The mass `m(ι) w(b) W(s)` (zero off the selected data `p`). -/
def costmMass (ω : costmΩ data B hist) : ℝ :=
  (if p ω.1 then data.mass ω.1 else 0) * (hist ω.1).base.weight ω.2.1 *
    clocSeqW A ((hist ω.1).law ω.2.1) ω.2.2

/-- The velocities of a configuration. -/
def costmVel (ω : costmΩ data B hist) : Fin sh.ng → ℝ := (data.datum ω.1).vel

/-- The argument `t ↦ R_ij(z_σ + u₀ t)` of the copy `(σ, i, j)`. -/
def costmArg (ω : costmΩ data B hist) (κ : costmCp A sh) (t : ℤ) : ℝ :=
  ((data.datum ω.1).P κ.2.1 κ.2.2).eval
    (((hist ω.1).point ω.2.1 (List.ofFn ω.2.2) κ.1 : ℤ) + ((data.datum ω.1).step : ℝ) * t)

lemma costm_mass_nonneg (ω : costmΩ data B hist) : 0 ≤ costmMass data B hist p ω := by
  unfold costmMass
  refine mul_nonneg (mul_nonneg ?_ ((hist ω.1).base.nonneg _)) (clocSeqW_nonneg _ _ _)
  split_ifs
  · exact data.mass_nonneg _
  · exact le_rfl

lemma costm_mass_sum_inner (ι : Fin data.count)
    (g : (hist ι).Base → List (Fin (B ι) × Fin (B ι)) → ℝ) :
    ∑ x : (hist ι).Base × (Fin A → Fin (B ι) × Fin (B ι)),
        costmMass data B hist p ⟨ι, x⟩ * g x.1 (List.ofFn x.2) =
      (if p ι then data.mass ι else 0) * (hist ι).mean g := by
  rw [CUpHistory.cloc_mean_eq_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [costmMass]
  ring

lemma costm_mass_sum :
    ∑ ω, costmMass data B hist p ω = ∑ ι, (if p ι then data.mass ι else 0) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have h := costm_mass_sum_inner data B hist p ι (fun _ _ => 1)
  simp only [mul_one] at h
  rw [h]
  have : (hist ι).mean (fun _ _ => 1) = 1 := by
    rw [CUpHistory.cloc_mean_eq_sum]
    simp_rw [mul_one, ← Finset.mul_sum, clocSeqW_sum, mul_one]
    exact (hist ι).base.total
  rw [this, mul_one]

/-- A configuration of positive mass is selected and has a base and a pair sequence of positive
weight. -/
lemma costm_mass_pos {ω : costmΩ data B hist} (hω : 0 < costmMass data B hist p ω) :
    p ω.1 ∧ 0 < (hist ω.1).base.weight ω.2.1 * clocSeqW A ((hist ω.1).law ω.2.1) ω.2.2 := by
  unfold costmMass at hω
  by_cases hpω : p ω.1
  · rw [if_pos hpω, mul_assoc] at hω
    exact ⟨hpω, pos_of_mul_pos_right hω (data.mass_nonneg _)⟩
  · rw [if_neg hpω] at hω; simp at hω

/-- The integrated lower mean of the copies is the integrated lower mean of the histories. -/
theorem costm_lowerMean_eq (a : ℕ → ℕ) (ε N : ℝ) (F : Fin sh.ng → Fin sh.nS → COstLFactors) :
    costlLowerMean a sh.g₀ ε N (fun κ : costmCp A sh => κ.2.1) (costlVertexF F)
        (costmMass data B hist p) (costmArg data B hist) =
      ∑ ι, (if p ι then data.mass ι else 0) * (hist ι).mean (fun b pairs =>
        cupLowerMean (costlT ε N) (data.datum ι).step (data.datum ι).P
          (fun i j => costlLowerValue a sh.g₀ ε N i (F i j)) ((hist ι).point b pairs)) := by
  unfold costlLowerMean
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [← costm_mass_sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  unfold cupLowerMean
  congr 2
  funext t
  rw [costl_vertex_prod]
  rfl

end Omega

end GelfondSarnak.PisotNumeration.COst
