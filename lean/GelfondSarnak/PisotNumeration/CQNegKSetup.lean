import GelfondSarnak.PisotNumeration.CQNegKChart

/-!
# The paired local structure of one window in `c:quadratic-cube`

Paper, Appendix `pisot.tex`, proof of Lemma `c:quadratic-cube`: the window `z_j, …, z_{j+J}`
of the progression carries, for each vertex weight `i`, the paired change at `z_{j+i}`. In the
first reading it is placed at the chart depth `K₁ − k_{j+i}` (relative shift `β^{−K₁}`), in the
second reading at `K₂ − k'_{j+i}` (relative shift `β^{−K₂}`); the external changes are placed
at `K₁ − k₀` and `K₂ − k₀`.

`cqnk_setup` produces the two local structures `L₁, L₂` with all hypotheses of `cqn_L_inner`
that do not involve the level `W`: validity, the reference windows of both readings (from the
robust changes via `cqnk_chart₁`, `cqnk_chart₂` and `cqnk_ref_point`), the margins of the
externals (from the small step of the progression) and the chart box bound.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable (q : CQuadData)

theorem cqnk_cost_sh (b : ℕ) (e : ℕ × List ℕ × List ℕ) : cqnkCost (ccubeLSh b e) = cqnkCost e :=
  rfl

/-- A small numerical bound: `D t < X` for `t (4(D+1)Y) = X`, `Y ≥ 1`. -/
theorem cqnk_num {D Y t X : ℝ} (hD : 0 ≤ D) (hY : 1 ≤ Y) (ht : 0 < t)
    (h : t * (4 * (D + 1) * Y) = X) : D * t < X / 4 := by
  have : (D + 1) * t ≤ (D + 1) * Y * t := by
    have := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ (D + 1) * t)
    nlinarith
  nlinarith

set_option maxHeartbeats 4000000 in
/-- Paper: c:quadratic-cube (the paired local structure of a window). -/
theorem cqnk_setup (hq : q.σ = -1) {J : ℕ} {k₀ n₀ : ℕ} {E₀ : Finset (ℕ × List ℕ × List ℕ)}
    {σ ρ : ℝ} (hσ : 0 < σ)
    (hE₀ : ∀ e ∈ E₀, CCubeKChange q.β n₀ e ∧ ccubeKDelta q.β e = 1 / q.β ^ k₀)
    (hρ : (J : ℝ) * ρ ≤ σ / 2)
    {Z₀ S : Fin (dimP q.β) → ℝ} {Cf : ℕ → ℤ}
    (hpair : ∀ i : Fin (J + 1), CQNegKPair q (ctorProj (Z₀ + (i : ℕ) • S)) (Cf i))
    (hS₁ : ∀ k, |cqnAct q (calgAinvN q.β ^ k₀) S k| ≤ ρ)
    (hS₂ : ∀ k, |cqnAct q (calgAinvN q.β ^ k₀) (cqnAct q (cqnRefl q) S) k| ≤ ρ) :
    ∃ (L₁ L₂ : CCubeLLoc J) (K₁ K₂ h h₂ : ℕ) (ξ υ : Fin (dimP q.β) → ℝ) (r₀ r₂ : ℝ),
      0 < r₀ ∧ 0 < r₂ ∧ CCubeLLocValid q.β L₁ ∧ CCubeLLocValid q.β L₂ ∧
      L₁.s = 1 / q.β ^ K₁ ∧ L₂.s = 1 / q.β ^ K₂ ∧ k₀ + h = K₁ ∧ k₀ + h₂ = K₂ ∧
      L₁.ext = E₀.image (ccubeLSh h) ∧ L₂.ext = E₀.image (ccubeLSh h₂) ∧
      h + n₀ ≤ L₁.len ∧ h₂ + n₀ ≤ L₂.len ∧
      (∀ i : Fin (J + 1), cqnkCost (L₁.ref i) + cqnkCost (L₂.ref i) = Cf i) ∧
      (∀ i : Fin (J + 1), ∀ (p : CTorV q.β) (m n : ℕ) (yy : Fin (dimP q.β) → ℝ),
        (∀ k, |yy k - (ξ k + ((i : ℕ) • υ) k)| < (J + 1) * r₀) →
        (ctorA q.β)^[m] p = ctorProj yy → m + L₁.len ≤ n →
        ∀ w ∈ ccubeWords n p, CCubeHas (m + (L₁.ref i).1) (L₁.ref i).2.1 w) ∧
      (∀ i : Fin (J + 1), ∀ (p : CTorV q.β) (m n : ℕ) (yy : Fin (dimP q.β) → ℝ),
        (∀ k, |yy k - (cqnPsi q ((-1) ^ K₂) (K₁ + K₂) ξ k +
          ((i : ℕ) • cqnPsi q ((-1) ^ K₂) (K₁ + K₂) υ) k)| < (J + 1) * r₂) →
        (ctorA q.β)^[m] p = ctorProj yy → m + L₂.len ≤ n →
        ∀ w ∈ ccubeWords n p, CCubeHas (m + (L₂.ref i).1) (L₂.ref i).2.1 w) ∧
      (∀ e : Fin (dimP q.β) → ℝ, (∀ k, |e k| < (J + 1) * r₀) → ∀ n : ℕ, n ≤ J →
        ∀ k, |(Amul^[h] (e + n • υ)) k| < σ) ∧
      (∀ e : Fin (dimP q.β) → ℝ, (∀ k, |e k| < (J + 1) * r₂) → ∀ n : ℕ, n ≤ J →
        ∀ k, |(Amul^[h₂] (e + n • cqnPsi q ((-1) ^ K₂) (K₁ + K₂) υ)) k| < σ) ∧
      (∀ e : Fin (dimP q.β) → ℝ, (∀ k, |e k| < r₀) → ∀ k,
        |cqnPsi q ((-1) ^ K₂) (K₁ + K₂) e k| < r₂) := by
  classical
  have hP := q.isPisot
  have hβ : 1 < q.β := q.one_lt
  have hβ0 := q.beta_pos
  choose kk nn ee σ₁ kk' nn' ee' σ₂ hrob hrob' hcost using hpair
  set h : ℕ := ∑ i, kk i with hh
  set h₂ : ℕ := ∑ i, kk' i with hh₂
  set K₁ := k₀ + h with hK₁
  set K₂ := k₀ + h₂ with hK₂
  have hk : ∀ i, kk i ≤ K₁ := fun i => by
    have := Finset.single_le_sum (f := kk) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hk' : ∀ i, kk' i ≤ K₂ := fun i => by
    have := Finset.single_le_sum (f := kk') (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  set len₁ : ℕ := h + n₀ + ∑ i, (K₁ - kk i + nn i) with hlen₁
  set len₂ : ℕ := h₂ + n₀ + ∑ i, (K₂ - kk' i + nn' i) with hlen₂
  have hlen₁i : ∀ i, K₁ - kk i + nn i ≤ len₁ := fun i => by
    have := Finset.single_le_sum (f := fun i => K₁ - kk i + nn i) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hlen₂i : ∀ i, K₂ - kk' i + nn' i ≤ len₂ := fun i => by
    have := Finset.single_le_sum (f := fun i => K₂ - kk' i + nn' i) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  set L₁ : CCubeLLoc J := ⟨1 / q.β ^ K₁, len₁, fun i => ccubeLSh (K₁ - kk i) (ee i),
    E₀.image (ccubeLSh h)⟩ with hL₁
  set L₂ : CCubeLLoc J := ⟨1 / q.β ^ K₂, len₂, fun i => ccubeLSh (K₂ - kk' i) (ee' i),
    E₀.image (ccubeLSh h₂)⟩ with hL₂
  set ξ := cqnAct q (calgAinvN q.β ^ K₁) Z₀ with hξ
  set υ := cqnAct q (calgAinvN q.β ^ K₁) S with hυ
  set ψ := cqnPsi q ((-1) ^ K₂) (K₁ + K₂) with hψ
  have hvert : ∀ i : ℕ, ξ + i • υ = cqnAct q (calgAinvN q.β ^ K₁) (Z₀ + i • S) := fun i => by
    rw [cqnk_act_add, cqnk_act_nsmul]
  -- constants
  obtain ⟨CA, hCA, hCAb⟩ := ctorTor_Amul_iter_bound hP
  obtain ⟨Cr, hCr, hCrb⟩ := cqnk_act_bound q ((-1 : ℤ) ^ K₂ • cqnRefl q)
  obtain ⟨i₁, -, hi₁⟩ := Finset.univ.exists_min_image σ₁ Finset.univ_nonempty
  obtain ⟨i₂, -, hi₂⟩ := Finset.univ.exists_min_image σ₂ Finset.univ_nonempty
  have hσ₁ : 0 < σ₁ i₁ := (hrob i₁).2.2.1
  have hσ₂ : 0 < σ₂ i₂ := (hrob' i₂).2.2.1
  set m := min (min (σ₁ i₁) (σ₂ i₂)) σ with hm
  have hm0 : 0 < m := lt_min (lt_min hσ₁ hσ₂) hσ
  have hm1 : ∀ i, m ≤ σ₁ i := fun i => (min_le_left _ _).trans ((min_le_left _ _).trans
    (hi₁ i (Finset.mem_univ _)))
  have hm2 : ∀ i, m ≤ σ₂ i := fun i => (min_le_left _ _).trans ((min_le_right _ _).trans
    (hi₂ i (Finset.mem_univ _)))
  have hm3 : m ≤ σ := min_le_right _ _
  set D₁ : ℝ := dimP q.β * (CA * q.β ^ K₁) with hD₁
  set D₂ : ℝ := dimP q.β * (CA * q.β ^ K₂) with hD₂
  set Cψ : ℝ := Cr * (dimP q.β * (CA * q.β ^ (K₁ + K₂))) with hCψ
  have hD₁0 : 0 ≤ D₁ := by positivity
  have hD₂0 : 0 ≤ D₂ := by positivity
  have hCψ0 : 0 ≤ Cψ := by positivity
  set t₀ : ℝ := m / (4 * (D₁ + 1) * (D₂ + 1) * (Cψ + 1)) with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  set r₀ : ℝ := t₀ / (J + 1) with hr₀
  set r₂ : ℝ := (Cψ + 1) * r₀ with hr₂
  have hJ1 : (0 : ℝ) < J + 1 := by positivity
  have hr₀0 : 0 < r₀ := by positivity
  have hr₂0 : 0 < r₂ := by positivity
  have hJr₀ : (J + 1) * r₀ = t₀ := by rw [hr₀]; field_simp
  have hJr₂ : (J + 1) * r₂ = (Cψ + 1) * t₀ := by rw [hr₂, ← hJr₀]; ring
  -- the bounds of the iterates
  have hiter : ∀ (K hh : ℕ), hh ≤ K → ∀ (e' : Fin (dimP q.β) → ℝ) (s : ℝ), (∀ k, |e' k| ≤ s) →
      ∀ k, |(Amul^[hh] e') k| ≤ dimP q.β * (CA * q.β ^ K) * s := by
    intro K hh hhK e' s hs k
    have h1 := hCAb hh e' s hs k
    have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs k)
    have h2 : q.β ^ hh ≤ q.β ^ K := pow_le_pow_right₀ hβ.le hhK
    calc |(Amul^[hh] e') k| ≤ dimP q.β * (CA * q.β ^ hh) * s := h1
      _ ≤ dimP q.β * (CA * q.β ^ K) * s := by gcongr
  have hB1 : ∀ hh, hh ≤ K₁ → ∀ e' : Fin (dimP q.β) → ℝ, (∀ k, |e' k| < t₀) →
      ∀ k, |(Amul^[hh] e') k| < m / 4 := by
    intro hh hhK e' he' k
    refine (hiter K₁ hh hhK e' t₀ (fun k => (he' k).le) k).trans_lt ?_
    refine cqnk_num hD₁0 (Y := (D₂ + 1) * (Cψ + 1)) (by nlinarith) ht₀0 ?_
    rw [ht₀, div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
  have hB2 : ∀ hh, hh ≤ K₂ → ∀ e' : Fin (dimP q.β) → ℝ, (∀ k, |e' k| < (Cψ + 1) * t₀) →
      ∀ k, |(Amul^[hh] e') k| < m / 4 := by
    intro hh hhK e' he' k
    refine (hiter K₂ hh hhK e' ((Cψ + 1) * t₀) (fun k => (he' k).le) k).trans_lt ?_
    refine cqnk_num hD₂0 (Y := (D₁ + 1)) (by linarith) (by positivity) ?_
    rw [ht₀]; field_simp; rw [hD₂]; ring
  -- validity
  have hval : ∀ (K : ℕ) (hh : ℕ) (len : ℕ) (kf nf : Fin (J + 1) → ℕ)
      (ef : Fin (J + 1) → ℕ × List ℕ × List ℕ), K = k₀ + hh → (∀ i, kf i ≤ K) →
      (∀ i, CCubeKChange q.β (nf i) (ef i) ∧ ccubeKDelta q.β (ef i) = 1 / q.β ^ kf i) →
      (∀ i, K - kf i + nf i ≤ len) → hh + n₀ ≤ len →
      CCubeLLocValid q.β (⟨1 / q.β ^ K, len, fun i => ccubeLSh (K - kf i) (ef i),
        E₀.image (ccubeLSh hh)⟩ : CCubeLLoc J) := by
    intro K hh len kf nf ef hK hkf hef hlen hlen'
    refine ⟨by positivity, fun i => ⟨?_, ?_⟩, fun e he => ?_⟩
    · obtain ⟨⟨g1, g2, g3, g4⟩, -⟩ := hef i
      refine ⟨g1, g2, g3, ?_⟩
      have := hlen i
      simp only [ccubeLSh]; omega
    · simp only
      rw [ccubeL_delta_sh hβ0, (hef i).2, div_div, ← pow_add, Nat.add_sub_cancel' (hkf i)]
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
      obtain ⟨⟨g1, g2, g3, g4⟩, hd⟩ := hE₀ e' he'
      refine ⟨⟨g1, g2, g3, ?_⟩, ?_⟩
      · simp only [ccubeLSh]; omega
      · simp only
        rw [ccubeL_delta_sh hβ0, hd, div_div, ← pow_add, hK]
  have hL₁v : CCubeLLocValid q.β L₁ := hval K₁ h len₁ kk nn ee rfl hk
    (fun i => ⟨(hrob i).1, (hrob i).2.1⟩) hlen₁i (by omega)
  have hL₂v : CCubeLLocValid q.β L₂ := hval K₂ h₂ len₂ kk' nn' ee' rfl hk'
    (fun i => ⟨(hrob' i).1, (hrob' i).2.1⟩) hlen₂i (by omega)
  refine ⟨L₁, L₂, K₁, K₂, h, h₂, ξ, υ, r₀, r₂, hr₀0, hr₂0, hL₁v, hL₂v, rfl, rfl, rfl, rfl, rfl,
    rfl, by simp only [hL₁, hlen₁]; omega, by simp only [hL₂, hlen₂]; omega,
    fun i => hcost i, ?_, ?_, ?_, ?_, ?_⟩
  · -- the first reading
    intro i
    have hX : Amul^[K₁ - kk i] (ξ + (i : ℕ) • υ) =
        cqnAct q (calgAinvN q.β ^ kk i) (Z₀ + (i : ℕ) • S) := by
      rw [hvert, cqnk_chart₁ q (hk i)]
    refine cqnk_ref_point q (X := ξ + (i : ℕ) • υ) (R := (J + 1) * r₀) (σ := σ₁ i)
      (hh := K₁ - kk i) (n₀ := nn i) (e := ee i) (hrob i).1.2.2.2 ?_ ?_ (hlen₁i i)
    · intro p' hp'
      refine (hrob i).2.2.2 p' ?_
      rw [cqnkInv_proj, ← hX]; exact hp'
    · intro e' he' k
      rw [hJr₀] at he'
      have := hB1 (K₁ - kk i) (Nat.sub_le _ _) e' he' k
      have := hm1 i
      linarith
  · -- the second reading
    intro i
    have hX : Amul^[K₂ - kk' i] (ψ ξ + (i : ℕ) • ψ υ) =
        cqnAct q (calgAinvN q.β ^ kk' i) (cqnAct q (cqnRefl q) (Z₀ + (i : ℕ) • S)) := by
      rw [← cqnk_psi_nsmul, ← cqnPsi_add, hvert, cqnk_chart₂ q hq (hk' i)]
    intro p m n yy hyy
    refine cqnk_ref_point q (X := ψ ξ + (i : ℕ) • ψ υ) (R := (J + 1) * r₂) (σ := σ₂ i)
      (hh := K₂ - kk' i) (n₀ := nn' i) (e := ee' i) (hrob' i).1.2.2.2 ?_ ?_ (hlen₂i i)
      p m n yy hyy
    · intro p' hp'
      refine (hrob' i).2.2.2 p' ?_
      rw [cqnkR_proj, cqnkInv_proj, ← hX]; exact hp'
    · intro e' he' k
      rw [hJr₂] at he'
      have := hB2 (K₂ - kk' i) (Nat.sub_le _ _) e' he' k
      have := hm2 i
      linarith
  · -- the margin of the first reading
    intro e he n hn k
    have hυh : Amul^[h] υ = cqnAct q (calgAinvN q.β ^ k₀) S := by
      have := cqnk_chart₁ q (show k₀ ≤ K₁ by omega) S
      rwa [show K₁ - k₀ = h by omega] at this
    rw [ctorTor_Amul_iter_add, cqnk_Amul_nsmul, hυh, Pi.add_apply]
    rw [hJr₀] at he
    have h1 := hB1 h (by omega) e he k
    have h2 : |(n • cqnAct q (calgAinvN q.β ^ k₀) S) k| ≤ J * ρ := by
      rw [Pi.smul_apply, nsmul_eq_mul, abs_mul, Nat.abs_cast]
      have hnJ : (n : ℝ) ≤ J := by exact_mod_cast hn
      exact mul_le_mul hnJ (hS₁ k) (abs_nonneg _) (by positivity)
    calc _ ≤ |(Amul^[h] e) k| + |(n • cqnAct q (calgAinvN q.β ^ k₀) S) k| := abs_add_le _ _
      _ < σ := by linarith
  · -- the margin of the second reading
    intro e he n hn k
    have hυh : Amul^[h₂] (ψ υ) = cqnAct q (calgAinvN q.β ^ k₀) (cqnAct q (cqnRefl q) S) := by
      have := cqnk_chart₂ q hq (K₁ := K₁) (show k₀ ≤ K₂ by omega) S
      rwa [show K₂ - k₀ = h₂ by omega] at this
    rw [ctorTor_Amul_iter_add, cqnk_Amul_nsmul, hυh, Pi.add_apply]
    rw [hJr₂] at he
    have h1 := hB2 h₂ (by omega) e he k
    have h2 : |(n • cqnAct q (calgAinvN q.β ^ k₀) (cqnAct q (cqnRefl q) S)) k| ≤ J * ρ := by
      rw [Pi.smul_apply, nsmul_eq_mul, abs_mul, Nat.abs_cast]
      have hnJ : (n : ℝ) ≤ J := by exact_mod_cast hn
      exact mul_le_mul hnJ (hS₂ k) (abs_nonneg _) (by positivity)
    calc _ ≤ |(Amul^[h₂] e) k| +
          |(n • cqnAct q (calgAinvN q.β ^ k₀) (cqnAct q (cqnRefl q) S)) k| := abs_add_le _ _
      _ < σ := by linarith
  · -- the chart box
    intro e he k
    have h1 : ∀ k, |(Amul^[K₁ + K₂] e) k| ≤ dimP q.β * (CA * q.β ^ (K₁ + K₂)) * r₀ :=
      fun k => hCAb _ e r₀ (fun k => (he k).le) k
    have h2 := hCrb _ _ h1 k
    have h3 : Cr * (dimP q.β * (CA * q.β ^ (K₁ + K₂)) * r₀) = Cψ * r₀ := by rw [hCψ]; ring
    rw [h3] at h2
    calc |ψ e k| ≤ Cψ * r₀ := h2
      _ < r₂ := by rw [hr₂]; nlinarith

end GelfondSarnak.PisotNumeration
