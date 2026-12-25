import GelfondSarnak.PisotNumeration.CQNegKWords

/-!
# The progression of `c:quadratic-cube`

Paper, Appendix `pisot.tex`, proof of Lemma `c:quadratic-cube`: "Choose a progression
`z₀, …, z_N` in `𝒢` from the first witness set to the second, with the first `J` points in the
first witness set and total step small compared with the margin of the externals. Modulo the
integer span of the `L_j`, their recurrence and the first `J` equal costs force every cost to
agree. The endpoint difference `a` therefore belongs to that span."

`cqnk_progression`: for every margin `ρ > 0` and depth `k₀` there are a lift `Z₀`, a step `S`
with `|M^{−k₀}S|, |M^{−k₀}𝓡S| < ρ`, and costs `C j` such that every point `π(Z₀ + jS)`,
`j ≤ N`, has a paired change of cost `C j`, the first `J` costs agree and `C N − C 0 = −a`.
The intermediate points lie in the full-measure set of `cqnk_pair_ae`: a small random shift
of the progression avoids the null set (translation invariance of Haar measure).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable (q : CQuadData)

theorem cqnk_proj_nsmul (n : ℕ) (y : Fin (dimP q.β) → ℝ) :
    ctorProj (n • y) = n • ctorProj y := by
  induction n with
  | zero => simp [ctorProj_zero]
  | succ n ih => rw [succ_nsmul, ctorProj_add, ih, succ_nsmul]

theorem cqnk_act_smul (M : Matrix (Fin (dimP q.β)) (Fin (dimP q.β)) ℤ) (t : ℝ)
    (l : Fin (dimP q.β) → ℝ) : cqnAct q M (t • l) = t • cqnAct q M l := by
  unfold cqnAct; rw [Matrix.mulVec_smul]

/-- A point of an open set has a box of lifts in it. -/
theorem cqnk_open_box {U : Set (CTorV q.β)} (hU : IsOpen U) {w : Fin (dimP q.β) → ℝ}
    (hw : ctorProj w ∈ U) : ∃ r : ℝ, 0 < r ∧ ∀ y : Fin (dimP q.β) → ℝ,
      (∀ i, |y i - w i| < r) → ctorProj y ∈ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.preimage ctorProj_continuous) w hw
  refine ⟨r, hr, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i; rw [Real.dist_eq]; exact hy i

set_option maxHeartbeats 1000000 in
/-- Paper: c:quadratic-cube (the progression between the witnesses). -/
theorem cqnk_progression (hW : WeakFiniteness) (hq : q.σ = -1) {J₀ : ℕ}
    {am : Fin (dimP q.β) → ℝ} {ε : ℝ} {c₀ : Fin (dimP q.β) → ℤ}
    (hmark : CCubeKMarker q.β J₀ am ε c₀) (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) (k₀ : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ (N : ℕ) (Z₀ S : Fin (dimP q.β) → ℝ) (C : ℕ → ℤ), J ≤ N ∧
      (∀ j, j ≤ N → CQNegKPair q (ctorProj (Z₀ + j • S)) (C j)) ∧
      (∀ j, j < J → C j = C 0) ∧ C N - C 0 = -q.a ∧
      (∀ k, |cqnAct q (calgAinvN q.β ^ k₀) S k| < ρ) ∧
      (∀ k, |cqnAct q (calgAinvN q.β ^ k₀) (cqnAct q (cqnRefl q) S) k| < ρ) := by
  classical
  obtain ⟨z₁, z₂, c₁, c₂, hz₁, hz₂, hc⟩ := cqnk_witnesses q hq hmark hε
  obtain ⟨U₁, hU₁o, hzU₁, hU₁⟩ := cqnk_pair_open q hz₁
  obtain ⟨U₂, hU₂o, hzU₂, hU₂⟩ := cqnk_pair_open q hz₂
  obtain ⟨w₁, rfl⟩ := ctorProj_surjective z₁
  obtain ⟨w₂, rfl⟩ := ctorProj_surjective z₂
  obtain ⟨r₁, hr₁, hb₁⟩ := cqnk_open_box q hU₁o hzU₁
  obtain ⟨r₂, hr₂, hb₂⟩ := cqnk_open_box q hU₂o hzU₂
  set d := w₂ - w₁ with hd
  set M := calgAinvN q.β ^ k₀ with hM
  set B : ℝ := ∑ k, (|d k| + |cqnAct q M d k| + |cqnAct q M (cqnAct q (cqnRefl q) d) k|) with hB
  have hBk : ∀ k, |d k| + |cqnAct q M d k| + |cqnAct q M (cqnAct q (cqnRefl q) d) k| ≤ B :=
    fun k => Finset.single_le_sum (f := fun k => |d k| + |cqnAct q M d k| +
      |cqnAct q M (cqnAct q (cqnRefl q) d) k|) (fun k _ => by positivity) (Finset.mem_univ k)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => by positivity
  set δ₀ := min (min r₁ r₂ / 2) ρ with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (by positivity) hρ
  obtain ⟨N', hN'⟩ := exists_nat_gt ((J + 1) * (B + 1) / δ₀)
  set N := N' + J + 1 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hNbig : (J + 1) * (B + 1) / δ₀ < N := by
    have : (N' : ℝ) ≤ N := by exact_mod_cast (show N' ≤ N by omega)
    linarith
  have hJB : ((J : ℝ) + 1) * B / N < δ₀ := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ₀0] at hNbig
    nlinarith
  set S : Fin (dimP q.β) → ℝ := (N : ℝ)⁻¹ • d with hS
  have hNS : N • S = d := by
    rw [hS, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]
  have hSk : ∀ k, |S k| ≤ B / N ∧ |cqnAct q M S k| ≤ B / N ∧
      |cqnAct q M (cqnAct q (cqnRefl q) S) k| ≤ B / N := by
    intro k
    have h := hBk k
    rw [hS, cqnk_act_smul, cqnk_act_smul, cqnk_act_smul]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hNpos]
    have a1 := abs_nonneg (d k)
    have a2 := abs_nonneg (cqnAct q M d k)
    have a3 := abs_nonneg (cqnAct q M (cqnAct q (cqnRefl q) d) k)
    have hdiv : ∀ x : ℝ, x ≤ B → (N : ℝ)⁻¹ * x ≤ B / N := fun x hx => by
      rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right hx hNpos.le
    exact ⟨hdiv _ (by linarith), hdiv _ (by linarith), hdiv _ (by linarith)⟩
  have hBN : B / N < δ₀ := by
    have : B / N ≤ ((J : ℝ) + 1) * B / N := by
      rw [mul_div_assoc]; nlinarith [div_nonneg hB0 hNpos.le]
    linarith
  -- the random shift
  set G : Set (CTorV q.β) := {z | ∀ c : ℤ, ¬ CQNegKPair q z c} with hG
  have hG0 : volume G = 0 := cqnk_pair_ae q hW
  set r := min r₁ r₂ / 2 with hr
  have hr0 : 0 < r := by positivity
  set T : Set (CTorV q.β) := ctorProj '' ctorBox (0 : Fin (dimP q.β) → ℝ) r with hT
  have hTpos : 0 < volume T := ctorTor_box_measure_pos 0 hr0
  set Bad : Set (CTorV q.β) := ⋃ j ∈ Finset.range (N + 1),
    (fun τ => τ + (ctorProj w₁ + j • ctorProj S)) ⁻¹' G with hBad
  have hBad0 : volume Bad = 0 := by
    refine (measure_biUnion_null_iff (Finset.range (N + 1)).countable_toSet).2 fun j _ => ?_
    rw [measure_preimage_add_right]; exact hG0
  obtain ⟨τ, hτT, hτB⟩ : ∃ τ ∈ T, τ ∉ Bad := by
    by_contra h
    push Not at h
    have := measure_mono (μ := volume) h
    rw [hBad0] at this
    exact absurd (lt_of_lt_of_le hTpos this) (lt_irrefl _)
  obtain ⟨τ', hτ'box, rfl⟩ := hτT
  set Z₀ := w₁ + τ' with hZ₀
  have hτ' : ∀ i, |τ' i| < r := fun i => by simpa using hτ'box i
  -- the points
  have hpt : ∀ j : ℕ, ctorProj (Z₀ + j • S) = ctorProj τ' + (ctorProj w₁ + j • ctorProj S) := by
    intro j
    rw [hZ₀, ctorProj_add, ctorProj_add, cqnk_proj_nsmul]; abel
  have hgood : ∀ j, j ≤ N → ∃ c, CQNegKPair q (ctorProj (Z₀ + j • S)) c := by
    intro j hj
    by_contra h
    push Not at h
    refine hτB (Set.mem_biUnion (x := j) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) ?_)
    show ctorProj τ' + (ctorProj w₁ + j • ctorProj S) ∈ G
    rw [← hpt]; exact h
  have hfirst : ∀ j, j < J → CQNegKPair q (ctorProj (Z₀ + j • S)) c₁ := by
    intro j hj
    refine hU₁ _ (hb₁ _ fun i => ?_)
    have h1 := hτ' i
    have h2 := (hSk i).1
    have hj' : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    have e : (Z₀ + j • S) i - w₁ i = τ' i + j * S i := by
      rw [hZ₀, Pi.add_apply, Pi.add_apply, show (j • S) i = j • S i from rfl, nsmul_eq_mul]
      ring
    rw [e]
    calc |τ' i + j * S i| ≤ |τ' i| + j * |S i| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, Nat.abs_cast]
      _ < r + (J + 1) * B / N := by
          have : (j : ℝ) * |S i| ≤ ((J : ℝ) + 1) * B / N := by
            rw [mul_div_assoc]
            exact mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
          linarith
      _ ≤ min r₁ r₂ / 2 + min r₁ r₂ / 2 := by
          have : δ₀ ≤ min r₁ r₂ / 2 := min_le_left _ _
          linarith
      _ ≤ r₁ := by have := min_le_left r₁ r₂; linarith
  have hlast : CQNegKPair q (ctorProj (Z₀ + N • S)) c₂ := by
    refine hU₂ _ (hb₂ _ fun i => ?_)
    rw [hNS, hZ₀, hd]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show w₁ i + τ' i + (w₂ i - w₁ i) - w₂ i = τ' i by ring]
    have := hτ' i
    have : r ≤ r₂ := by have := min_le_right r₁ r₂; linarith
    linarith
  set C : ℕ → ℤ := fun j => if j < J then c₁ else if j = N then c₂ else
    if h : ∃ c, CQNegKPair q (ctorProj (Z₀ + j • S)) c then h.choose else 0 with hCd
  have hNJ : ¬ N < J := by omega
  refine ⟨N, Z₀, S, C, by omega, fun j hj => ?_, fun j hj => ?_, ?_, fun k => ?_, fun k => ?_⟩
  · simp only [hCd]
    split_ifs with h1 h2 h3
    · exact hfirst j h1
    · rw [h2]; exact hlast
    · exact h3.choose_spec
    · exact absurd (hgood j hj) h3
  · simp only [hCd]
    rw [if_pos hj, if_pos (by omega : 0 < J)]
  · simp only [hCd]
    rw [if_neg hNJ, if_pos (by omega : 0 < J)]
    simp only [↓reduceIte]
    rw [← hc]; ring
  · exact lt_of_le_of_lt (hSk k).2.1 (lt_of_lt_of_le hBN (min_le_right _ _))
  · exact lt_of_le_of_lt (hSk k).2.2 (lt_of_lt_of_le hBN (min_le_right _ _))

end GelfondSarnak.PisotNumeration
