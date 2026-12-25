import GelfondSarnak.PisotNumeration.CQNegKInt

/-!
# The bound for one window of the progression (`c:quadratic-cube`)

Paper, Appendix `pisot.tex`, proof of Lemma `c:quadratic-cube`, for one window of `J + 1`
consecutive points of the progression: centres at depths `b_v = s_d + p + vG` (first reading) and
`3W + 1 − (K₁ + K₂) − b_v` (second reading), regular bases and good offsets of both readings, joint
hits and `cqn_L_inner`, integrated by `cqnk_integrate`: `𝔼|∫G| ≤ C Q^{−c ‖L θ₀‖²}`, `L` the
order-`J` difference of the paired costs.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory ProbabilityTheory

variable (q : CQuadData)

/-- The parity of the centres: `s = (−1)^{sd + p + K}` for some `p ≤ 1`. -/
theorem cqnk_parity {s : ℤ} (hs : s = 1 ∨ s = -1) (n : ℕ) : ∃ p : ℕ, p ≤ 1 ∧ s = (-1) ^ (n + p) := by
  rcases neg_one_pow_eq_or ℤ n with h | h <;> rcases hs with rfl | rfl
  · exact ⟨0, by omega, by rw [add_zero, h]⟩
  · exact ⟨1, le_rfl, by rw [pow_succ, h]; norm_num⟩
  · exact ⟨1, le_rfl, by rw [pow_succ, h]; norm_num⟩
  · exact ⟨0, by omega, by rw [add_zero, h]⟩

theorem cqnk_sign_sq {s : ℤ} {n : ℕ} (hs : s = (-1) ^ n) (m : ℕ) :
    s * (-1) ^ (n + m) = (-1) ^ m := by
  rw [hs, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

set_option maxHeartbeats 8000000 in
/-- Paper: c:quadratic-cube (the bound for one window of the progression). -/
theorem cqnk_elem (hq : q.σ = -1) {J₀ : ℕ} {am : Fin (dimP q.β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP q.β) → ℤ} (hmark : CCubeKMarker q.β J₀ am ε c₀) (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4)
    (hUpos : 0 < volume (ctorProj '' ctorBox am (ε / 2) : Set (CTorV q.β)))
    {r J : ℕ} (hr : 1 ≤ r) (hJ : 1 ≤ J) {η : ℝ} (hη : 0 < η) (Cdom C₁ CF M : ℝ) {a₀ : ℝ}
    (hbad : ∀ K : Set (CTorV q.β), IsClosed K → volume K ≤ ENNReal.ofReal a₀ →
      ∃ G : ℕ, ∀ lam : ℝ, 0 < lam → ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
        ∀ ν : Measure (CTorV q.β), IsProbabilityMeasure ν →
          CTorFourierSmall ν ((q.β : ℝ) ^ W) η →
        ∀ (L : ℕ) (e : Fin L → ℕ), (∀ i j : Fin L, i < j → e i + G ≤ e j) →
          (∀ j, (e j : ℝ) ≤ η / 2 * W) → lam * W ≤ L → ∀ τ : Fin L → CTorV q.β,
            ν.real {x | 1 / (2 * r) * L ≤ (ctorHits (ctorEndo (calgA q.β)) e τ K x : ℝ)} ≤
              C * ((q.β : ℝ) ^ W) ^ (-c))
    {k₀ n₀ : ℕ} {E₀ : Finset (ℕ × List ℕ × List ℕ)} {O : Set (CTorV q.β)} {σ : ℝ}
    (hσ : 0 < σ) (hOo : IsOpen O) (hOc : volume Oᶜ ≤ ENNReal.ofReal (a₀ / 2))
    (hE₀ : ∀ e ∈ E₀, CCubeKChange q.β n₀ e ∧ ccubeKDelta q.β e = 1 / q.β ^ k₀)
    (hOp : ∀ p ∈ O, ∃ e ∈ E₀, ∀ p' : CTorV q.β, (∀ i, dist (p' i) (p i) < σ) →
      ∀ w ∈ ccubeWords n₀ p', CCubeHas e.1 e.2.1 w)
    {ρ : ℝ} (hρ : (J : ℝ) * ρ ≤ σ / 2) {Z₀ S : Fin (dimP q.β) → ℝ} {Cf : ℕ → ℤ}
    (hpair : ∀ i : Fin (J + 1), CQNegKPair q (ctorProj (Z₀ + (i : ℕ) • S)) (Cf i))
    (hS₁ : ∀ k, |cqnAct q (calgAinvN q.β ^ k₀) S k| ≤ ρ)
    (hS₂ : ∀ k, |cqnAct q (calgAinvN q.β ^ k₀) (cqnAct q (cqnRefl q) S) k| ≤ ρ) :
    ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ∀ (θ : Fin r → ℝ) (μ : Measure (Fin r → CTorV q.β))
        (ν : Fin J → Kernel (Fin r → CTorV q.β) (CTorV q.β)),
      CCubeOffsetLaw q.β r W η Cdom C₁ CF M μ → CCubeDirectionLaw q.β r J W η CF ν →
      ∫ c, ∫ y, ‖∫ x, ccubeProd (cqnPair q W s (ccubeZs W)) θ c y x‖
          ∂(Measure.pi fun i => ν i c) ∂μ ≤
        C * ((q.β : ℝ) ^ W) ^ (-(c * distZ (θ ⟨0, hr⟩ * (cqnOrderDiff J Cf 0 : ℝ)) ^ 2)) := by
  classical
  have hP := q.isPisot
  have hβ : 1 < q.β := hP.2.1
  have hβ0 : 0 < q.β := by linarith
  have hlogβ : 0 < Real.log q.β := Real.log_pos hβ
  set Ss : ℝ := ∑ k, |eta q.β k| with hSs
  have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨L₁, L₂, K₁, K₂, h, h₂, ξ, υ, r₀, r₂, hr₀, hr₂, hL₁v, hL₂v, hs₁, hs₂, hK₁, hK₂, hext₁,
    hext₂, hhn₁, hhn₂, hcost, href₁, href₂, hmarg₁, hmarg₂, hψr⟩ :=
    cqnk_setup q hq hσ hE₀ hρ hpair hS₁ hS₂
  set ψ := cqnPsi q ((-1) ^ K₂) (K₁ + K₂) with hψ
  set δ := K₁ + K₂ with hδ
  have hE₀len : ∀ e ∈ E₀, e.1 + e.2.1.length ≤ n₀ := fun e he => (hE₀ e he).1.2.2.2
  have hLs₁ : 0 ≤ L₁.s := hL₁v.1.le
  have hLs₂ : 0 ≤ L₂.s := hL₂v.1.le
  -- the joint offset set
  set τ : CTorV q.β := ctorProj (Amul^[h] ξ) with hτ
  set τ₂ : CTorV q.β := ctorProj (Amul^[h₂] (ψ ξ)) with hτ₂
  set O' := cqnkO q O τ τ₂ k₀ with hO'
  obtain ⟨hO'o, hO'c⟩ := cqnk_offset_set q hOo hOc τ τ₂ k₀
  -- the trial constants
  have hκ : 0 < η / 2 := by positivity
  have hκη : η / 2 < η := by linarith
  obtain ⟨δj, hδj, Gj, hGj⟩ := ccubeL_joint_trials (J := J) hP ξ υ hr₀ hκ hκη
  obtain ⟨Gd, hGd⟩ := hbad O'ᶜ hO'o.isClosed_compl hO'c
  obtain ⟨Gr, hGr⟩ := ccubeK_vertex_marker hP hmark hε hε4 hUpos
  set Gc := 2 * (Gj + Gd + L₁.len + L₂.len + 1) with hGc
  obtain ⟨A₀, hA₀⟩ := exists_nat_ge (4 / η + 8)
  have h4η : 0 < 4 / η := by positivity
  have hA₀4 : 4 / η ≤ A₀ := by linarith
  have hA₀8 : 8 ≤ A₀ := by
    have : (8 : ℝ) ≤ A₀ := by linarith
    exact_mod_cast this
  have hAG0 : 0 < A₀ * Gc := Nat.mul_pos (by omega) (by omega)
  set Gr' := Gr + 1 with hGr'
  have hGr'0 : (0 : ℝ) < Gr' := by positivity
  obtain ⟨cr, Cr, hcr, Wr, hWr⟩ := hGr (1 / (16 * (Gr' : ℝ))) (by positivity)
  obtain ⟨cd, Cd, hcd, Wd, hWd⟩ := hGd (1 / (2 * ((A₀ * Gc : ℕ) : ℝ))) (by positivity)
  obtain ⟨cj, Cj, hcj, Wj, hWj⟩ := hGj (1 / (4 * ((A₀ * Gc : ℕ) : ℝ))) (by positivity)
  obtain ⟨w₀, hw₀⟩ := pow_unbounded_of_one_lt CF hβ
  have hCF : CF ≤ (q.β : ℝ) ^ w₀ := hw₀.le
  obtain ⟨Wl, hWl⟩ := ctorTor_lin_le_exp hlogβ (4 * ((L₁.s + L₂.s) * Ss + 1) / ε) 0
  set Hη : ℕ := ⌈4 * ((h + 1 : ℕ) : ℝ) / η⌉₊ with hHη
  -- the constants
  set ce : ℝ := δj / ((A₀ : ℝ) * Gc) / Real.log q.β with hce
  have hce0 : 0 < ce := by positivity
  set c : ℝ := min ce (min cr (min cj (min cd 1))) with hcdef
  have hc0 : 0 < c := lt_min hce0 (lt_min hcr (lt_min hcj (lt_min hcd one_pos)))
  have hcce : c ≤ ce := min_le_left _ _
  have hccr : c ≤ cr := (min_le_right _ _).trans (min_le_left _ _)
  have hccj : c ≤ cj := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hccd : c ≤ cd := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hc1 : c ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  set Mp := max M 0 with hMp
  set C : ℝ := Mp * (Real.exp (δj + 2) + 2 * (((2 ^ J * r : ℕ) : ℝ) * max Cr 0) +
      max Cj 0 * ((q.β : ℝ) ^ w₀) ^ cj) +
    r * (max Cdom 0 * (max Cd 0 * ((q.β : ℝ) ^ w₀) ^ cd) + max C₁ 0) with hCdef
  refine ⟨c, C, hc0, Wr + Wd + Wj + Wl + 2 * (A₀ * Gc) + 16 * Gr' + 8 * L₁.len + 8 * L₂.len +
    8 * δ + 2 * J₀ + Hη + 3 * w₀ + 32, fun W hW s hs θ μ ν hμ hν => ?_⟩
  have hw₀W : w₀ ≤ W := by omega
  have hWpos : 4 * ((h + 1 : ℕ) : ℝ) / η + 2 * w₀ ≤ W := by
    have h1 : 4 * ((h + 1 : ℕ) : ℝ) / η ≤ Hη := Nat.le_ceil _
    have h2 : ((Hη + 2 * w₀ : ℕ) : ℝ) ≤ W := by exact_mod_cast (show Hη + 2 * w₀ ≤ W by omega)
    push_cast at h1 h2 ⊢
    linarith
  obtain ⟨hμfin, hμM, hμ0, hμdom⟩ := hμ
  obtain ⟨hνM, hνF⟩ := hν
  have := hμfin
  have : ∀ i, IsMarkovKernel (ν i) := hνM
  set sd := ccubeStarDepth W with hsd
  have hsd' : sd = 2 * W - W / 2 := rfl
  obtain ⟨par, hpar1, hspar⟩ := cqnk_parity hs (sd + K₁)
  set N := W / (A₀ * Gc) with hN
  set b : Fin N → ℕ := fun v => sd + par + (v : ℕ) * Gc with hb
  set b₂ : Fin N → ℕ := fun v => 3 * W + 1 - δ - b v with hb₂
  set W' := W - w₀ with hW'
  set Q : ℝ := (q.β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ.le
  set mph : ℤ := cqnOrderDiff J Cf 0 with hmph
  set t : ℝ := distZ (θ ⟨0, hr⟩ * (mph : ℝ)) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := ccube_distZ_sq_le _
  -- the centres
  have hvG : ∀ v : Fin N, 8 * ((v : ℕ) * Gc) < W := by
    intro v
    have h1 := ccubeL_mul_lt hAG0 v.2
    have h2 : (v : ℕ) * Gc * 8 ≤ (v : ℕ) * Gc * A₀ := Nat.mul_le_mul_left _ hA₀8
    have h3 : (v : ℕ) * Gc * A₀ = (v : ℕ) * (A₀ * Gc) := by ring
    omega
  have hbv : ∀ v, W ≤ b v ∧ b v + L₁.len ≤ 2 * W := by
    intro v
    have := hvG v
    simp only [hb]
    constructor <;> omega
  have hb₂sum : ∀ v, b v + K₁ + (b₂ v + K₂) = 3 * W + 1 := by
    intro v
    have := hvG v
    simp only [hb₂, hb, hδ]
    omega
  have hb₂v : ∀ v, W + W / 8 ≤ b₂ v ∧ b₂ v + L₂.len ≤ 2 * W := by
    intro v
    have := hvG v
    simp only [hb₂, hb, hδ]
    constructor <;> omega
  have hsep : ∀ v v' : Fin N, v < v' → b v + L₁.len ≤ b v' := by
    intro v v' hvv
    have h1 : (v : ℕ) + 1 ≤ v' := hvv
    have h2 := Nat.mul_le_mul_right Gc h1
    rw [add_mul, one_mul] at h2
    simp only [hb]; omega
  have hsep₂ : ∀ v v' : Fin N, v ≠ v' → b₂ v + L₂.len ≤ b₂ v' ∨ b₂ v' + L₂.len ≤ b₂ v := by
    intro v v' hvv
    rcases lt_or_gt_of_ne hvv with hlt | hlt
    · right
      have h1 : (v : ℕ) + 1 ≤ v' := hlt
      have h2 := Nat.mul_le_mul_right Gc h1
      rw [add_mul, one_mul] at h2
      have := hvG v'
      simp only [hb₂, hb, hδ]; omega
    · left
      have h1 : (v' : ℕ) + 1 ≤ v := hlt
      have h2 := Nat.mul_le_mul_right Gc h1
      rw [add_mul, one_mul] at h2
      have := hvG v
      simp only [hb₂, hb, hδ]; omega
  have hD₁ := ccubeL_valid hβ0 hL₁v hbv hsep
  have hD₂ := cqn_valid hL₂v (fun v => ⟨by have := (hb₂v v).1; omega, (hb₂v v).2⟩) hsep₂
  have hn₀ : ∀ v, b v + h + n₀ ≤ 2 * W := fun v => by have := (hbv v).2; omega
  have hlen : ∀ v, b v + L₁.len ≤ 2 * W := fun v => (hbv v).2
  have hn₀₂ : ∀ v, b₂ v + h₂ + n₀ ≤ 2 * W := fun v => by have := (hb₂v v).2; omega
  have hlen₂ : ∀ v, b₂ v + L₂.len ≤ 2 * W := fun v => (hb₂v v).2
  -- the sign
  have hGc2 : Gc = 2 * (Gj + Gd + L₁.len + L₂.len + 1) := rfl
  have hsv : ∀ v, s = (-1) ^ (b v + K₁) := by
    intro v
    rw [hspar]
    simp only [hb]
    rw [show sd + par + (v : ℕ) * Gc + K₁ = sd + K₁ + par + 2 * ((v : ℕ) *
      (Gj + Gd + L₁.len + L₂.len + 1)) by rw [hGc2]; ring, pow_add (-1 : ℤ) (sd + K₁ + par),
      pow_mul]
    norm_num
  have htr : ∀ v, cqnPhi q W s (ccubeKTrans (ccubeLData q.β L₁ N b) v) =
      ccubeKTrans (ccubeLData q.β L₂ N b₂) v :=
    fun v => cqn_trans_compat hq hs₁ hs₂ hb₂sum hsv v
  -- the phases
  set k₁ : ℕ → ℤ := fun i => if hi : i < J + 1 then cqnkCost (L₁.ref ⟨i, hi⟩) else 0 with hk₁
  set k₂ : ℕ → ℤ := fun i => if hi : i < J + 1 then cqnkCost (L₂.ref ⟨i, hi⟩) else 0 with hk₂
  have hm : ∀ v, ccubeKPh (θ ⟨0, hr⟩) (ccubeLData q.β L₁ N b) v +
      ccubeKPh (θ ⟨0, hr⟩) (ccubeLData q.β L₂ N b₂) v = θ ⟨0, hr⟩ * (mph : ℝ) := by
    intro v
    rw [ccubeL_phase L₁ b (θ ⟨0, hr⟩) k₁ (fun i => by simp only [hk₁, dif_pos i.2]; rfl) v,
      ccubeL_phase L₂ b₂ (θ ⟨0, hr⟩) k₂ (fun i => by simp only [hk₂, dif_pos i.2]; rfl) v,
      ← mul_add, ← Int.cast_add, ← Finset.sum_add_distrib]
    congr 2
    rw [hmph, cqnOrderDiff]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < J + 1 := Finset.mem_range.1 hi
    simp only [hk₁, hk₂, dif_pos hi', zero_add]
    rw [← hcost ⟨i, hi'⟩]
    ring
  -- the chart of the second reading
  have hψc : ∀ v (z : CTorV q.β) (l : Fin (dimP q.β) → ℝ), (ctorA q.β)^[b v] z = ctorProj l →
      (ctorA q.β)^[b₂ v] (cqnPhi q W s z) = ctorProj (ψ l) := by
    intro v z l hz
    have hbb : b v + δ + b₂ v = 3 * W + 1 := by have := hb₂sum v; simp only [hδ]; omega
    rw [cqn_chart hq W s hbb z l hz, hδ, ← Nat.add_assoc, cqnk_sign_sq (hsv v) K₂]
  -- regular bases
  set Lr : ℕ := W / (8 * Gr') with hLr
  have hLr1 : 1 ≤ Lr := by rw [hLr, Nat.le_div_iff_mul_le (by omega)]; omega
  set er : Fin Lr → ℕ := fun j => (j : ℕ) * Gr' with her
  have hgap_r : ∀ i j : Fin Lr, i < j → er i + Gr ≤ er j :=
    ccubeL_gap (G := Gr') (G' := Gr) (h := 0) (by omega) er (fun j => by simp [her])
  have he8 : ∀ j : Fin Lr, 8 * er j ≤ W := by
    intro j
    have h1 : (j : ℕ) < W / (8 * Gr') := j.2
    simp only [her]
    calc 8 * ((j : ℕ) * Gr') = (j : ℕ) * (8 * Gr') := by ring
      _ ≤ (W / (8 * Gr')) * (8 * Gr') := Nat.mul_le_mul_right _ h1.le
      _ ≤ W := Nat.div_mul_le_self _ _
  have heκ : ∀ j : Fin Lr, (er j : ℝ) ≤ 1 / 2 * W := by
    intro j
    have : ((8 * er j : ℕ) : ℝ) ≤ W := by exact_mod_cast he8 j
    push_cast at this
    have : (0 : ℝ) ≤ er j := Nat.cast_nonneg _
    linarith
  have hlam_r : 1 / (16 * (Gr' : ℝ)) * W ≤ Lr := by
    have hdm := Nat.div_add_mod W (8 * Gr')
    have hmod := Nat.mod_lt W (show 8 * Gr' > 0 by omega)
    have hGL := Nat.mul_le_mul_left Gr' hLr1
    have h2 : W ≤ 16 * Gr' * Lr := by rw [hLr]; nlinarith
    have h3 : (W : ℝ) ≤ 16 * Gr' * Lr := by exact_mod_cast h2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨Ev, hEvm, hEv, hEvr⟩ := hWr W (by omega) Lr er hgap_r heκ hlam_r 0
    (fun j => 2 * W - (0 + er j + J₀))
  have hWl' : 4 * ((L₁.s + L₂.s) * Ss + 1) / ε * W ≤ q.β ^ W := by
    have := hWl W (by omega)
    rw [add_zero, Real.exp_mul, Real.exp_log hβ0, Real.rpow_natCast, mul_comm] at this
    linarith
  have hWls : ∀ s' : ℝ, 0 ≤ s' → s' ≤ L₁.s + L₂.s → 4 * (s' * Ss + 1) / ε * W ≤ q.β ^ W := by
    intro s' hs' hs''
    refine le_trans ?_ hWl'
    have : s' * Ss ≤ (L₁.s + L₂.s) * Ss := mul_le_mul_of_nonneg_right hs'' hSs0
    have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    gcongr
  have hdepth₁ : ∀ j, 0 + er j + J₀ ≤ 2 * W ∧
      (∀ v, 0 + er j + J₀ ≤ (ccubeLData q.β L₁ N b).lo v) ∧
      ∀ k, q.β ^ (0 + er j) * (∑ v, (ccubeLData q.β L₁ N b).s v) * |eta q.β k| < ε / 2 := by
    intro j
    have hej := he8 j
    refine ⟨by omega, fun v => ?_, fun k => ?_⟩
    · show 0 + er j + J₀ ≤ b v
      have := (hbv v).1
      simp only [hb]; omega
    · show q.β ^ (0 + er j) * (∑ v, L₁.s / q.β ^ b v) * |eta q.β k| < ε / 2
      rw [zero_add]
      refine ccubeL_reg_small (e := er j) (W := W) (sd := sd) hβ hLs₁ hSs0 hε b
        (fun v => by simp only [hb]; omega) ?_ (by omega) (hWls _ hLs₁ (by linarith))
        (Finset.single_le_sum (f := fun k => |eta q.β k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ k))
      exact (Nat.div_le_self _ _)
  have hdepth₂ : ∀ j, 0 + er j + J₀ ≤ 2 * W ∧
      (∀ v, 0 + er j + J₀ ≤ (ccubeLData q.β L₂ N b₂).lo v) ∧
      ∀ k, q.β ^ (0 + er j) * (∑ v, (ccubeLData q.β L₂ N b₂).s v) * |eta q.β k| < ε / 2 := by
    intro j
    have hej := he8 j
    refine ⟨by omega, fun v => ?_, fun k => ?_⟩
    · show 0 + er j + J₀ ≤ b₂ v
      have := (hb₂v v).1
      omega
    · show q.β ^ (0 + er j) * (∑ v, L₂.s / q.β ^ b₂ v) * |eta q.β k| < ε / 2
      rw [zero_add]
      refine ccubeL_reg_small (e := er j) (W := W) (sd := W + W / 8) hβ hLs₂ hSs0 hε b₂
        (fun v => (hb₂v v).1) ?_ (by omega) (hWls _ hLs₂ (by linarith))
        (Finset.single_le_sum (f := fun k => |eta q.β k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ k))
      exact (Nat.div_le_self _ _)
  -- the offsets
  choose! νo hνo using hμdom
  set ed : Fin N → ℕ := fun v => (v : ℕ) * Gc + (h + par) with hed
  set Sd : Set (CTorV q.β) := {z | 1 / (2 * r) * N ≤
    (ctorHits (ctorEndo (calgA q.β)) ed (fun _ => (0 : CTorV q.β)) O'ᶜ z : ℝ)} with hSd
  have hSdm : MeasurableSet Sd := ccubeL_hits_measurable (ctorEndo_continuous _).measurable ed _
    hO'o.isClosed_compl.measurableSet _
  set Bad : Set (Fin r → CTorV q.β) :=
    {c | ∃ j : Fin r, j.val ≠ 0 ∧ (ctorA q.β)^[sd] (c j) ∈ Sd} with hBad
  have hgap_d : ∀ i j : Fin N, i < j → ed i + Gd ≤ ed j :=
    ccubeL_gap (G := Gc) (G' := Gd) (h := h + par) (by omega) ed (fun j => rfl)
  have hed_le : ∀ v : Fin N, (ed v : ℝ) ≤ η / 2 * (W' : ℕ) := fun v => by
    have hWpos' : 4 * ((h + par : ℕ) : ℝ) / η + 2 * w₀ ≤ W := by
      have : ((h + par : ℕ) : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have : 4 * ((h + par : ℕ) : ℝ) / η ≤ 4 * ((h + 1 : ℕ) : ℝ) / η := by gcongr
      linarith
    exact ccubeL_pos_bound hη hA₀4 hAG0 v.2 hWpos' hw₀W
  have hlam_d : 1 / (2 * ((A₀ * Gc : ℕ) : ℝ)) * (W' : ℕ) ≤ N :=
    ccubeL_lam_bound hAG0 (by omega)
  have hνoS : ∀ j : Fin r, j.val ≠ 0 →
      νo j Sd ≤ ENNReal.ofReal (Cd * ((q.β : ℝ) ^ W') ^ (-cd)) := by
    intro j hj
    obtain ⟨hprob, hfour, -⟩ := hνo j hj
    have := hWd W' (by omega) (νo j) hprob (ccubeL_fourier_shift hβ hw₀W hη.le hCF hfour) N ed
      hgap_d hed_le hlam_d (fun _ => 0)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal this
  have hBadm := ccubeL_bad_mass μ sd Sd νo (fun j hj => (hνo j hj).2.2 Sd hSdm) hνoS
  -- the good centres of an offset
  set Sc : (Fin r → CTorV q.β) → Finset (Fin N) := fun c => Finset.univ.filter fun v : Fin N =>
    ∀ j : Fin r, j.val ≠ 0 → (ctorA q.β)^[sd + ed v] (c j) + 0 ∈ O' with hScd
  have hScard : ∀ c ∉ Bad, (N : ℝ) / 2 ≤ (Sc c).card := by
    intro c hc
    refine ccubeL_good_card hr O' 0 sd ed c fun j hj => ?_
    by_contra hh
    push Not at hh
    exact hc ⟨j, hj, hh⟩
  set f : (c : Fin r → CTorV q.β) → Fin (Sc c).card ↪o Fin N := fun c =>
    (Sc c).orderEmbOfFin rfl with hfd
  set ec : (c : Fin r → CTorV q.β) → Fin (Sc c).card → ℕ := fun c j => (f c j : ℕ) * Gc + par
    with hecd
  set P : (Fin r → CTorV q.β) → Set ((Fin J → CTorV q.β) × CTorV q.β) := fun c =>
    ccubeLJointBad q.β ξ υ r₀ δj sd (ec c) with hPd
  set N₀ : ℕ := ⌊δj * (N : ℝ) / 2⌋₊ with hN₀
  have hN₀le : ∀ c ∉ Bad, (N₀ : ℝ) ≤ δj * (Sc c).card := by
    intro c hc
    have h1 : (N₀ : ℝ) ≤ δj * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h2 := hScard c hc
    nlinarith
  -- the integration
  set A : ℝ := Real.exp (-2 * N₀ * t) + 2 * (((2 ^ J * r : ℕ) : ℝ) * max Cr 0 * Q ^ (-cr))
    with hA
  set B : ℝ := max Cj 0 * ((q.β : ℝ) ^ W') ^ (-cj) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hint := cqnk_integrate (cqnPair q W s (ccubeZs W)) θ μ ν hA0 hB0 Bad P
    (fun c => ccubeL_jointBad_measurable ξ υ r₀ δj sd (ec c)) ?_ ?_
  rotate_left
  · filter_upwards [hμ0] with c hc0 hcb y
    obtain ⟨E₁, hE₁m, hE₁vol, hE₁reg⟩ := ccubeK_reg_set (ccubeLData q.β L₁ N b) c y er 0 Ev _
      hEvm hEv hEvr hdepth₁
    obtain ⟨E₂, hE₂m, hE₂vol, hE₂reg⟩ := ccubeK_reg_set (ccubeLData q.β L₂ N b₂)
      (fun j => cqnPhi q W s (c j)) (fun i => cqnPhi q W s (y i)) er 0 Ev _ hEvm hEv hEvr hdepth₂
    set E := E₁ ∪ cqnPhi q W s ⁻¹' E₂ with hEdef
    have hEm : MeasurableSet E := hE₁m.union (hE₂m.preimage (cqn_phi_measurable q W s))
    have hEreg : ∀ x ∉ E, CCubeKReg q.β J₀ am ε c₀ W (ccubeLData q.β L₁ N b) c y x ∧
        CCubeKReg q.β J₀ am ε c₀ W (ccubeLData q.β L₂ N b₂) (fun j => cqnPhi q W s (c j))
          (fun i => cqnPhi q W s (y i)) (cqnPhi q W s x) := by
      intro x hx
      simp only [hEdef, Set.mem_union, Set.mem_preimage, not_or] at hx
      exact ⟨hE₁reg x hx.1, hE₂reg _ hx.2⟩
    have hS : ∀ j, ∀ j' : Fin r, j'.val ≠ 0 →
        (ctorA q.β)^[b (f c j) + h] (c j') + ctorProj (Amul^[h] ξ) ∈ O ∧
        (ctorA q.β)^[b₂ (f c j) + h₂] (cqnPhi q W s (c j')) + ctorProj (Amul^[h₂] (ψ ξ)) ∈ O := by
      intro j j' hj'
      have hmem := (Sc c).orderEmbOfFin_mem rfl j
      simp only [hScd, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have e1 : b (f c j) + h = sd + ed (f c j) := by simp only [hb, hed]; ring
      have hp := hmem j' hj'
      rw [add_zero, ← e1] at hp
      refine ⟨hp.1, ?_⟩
      have hnm : b₂ (f c j) + h₂ + (b (f c j) + K₁ + k₀) = 3 * W + 1 := by
        have := hb₂sum (f c j); omega
      have key : (ctorA q.β)^[b₂ (f c j) + h₂] (cqnPhi q W s (c j')) =
          ctorEndo (((-1 : ℤ) ^ k₀) • cqnRefl q)
            ((ctorA q.β)^[2 * k₀] ((ctorA q.β)^[b (f c j) + h] (c j'))) := by
        rw [cqn_comm hq W s hnm, cqnk_sign_sq (hsv (f c j)) k₀,
          show b (f c j) + K₁ + k₀ = 2 * k₀ + (b (f c j) + h) by omega,
          Function.iterate_add_apply]
      rw [key]
      exact hp.2
    have h1 := cqn_L_inner hmark hD₁ hD₂ htr (by omega) hJ θ _ hm hext₁ hOp hE₀len hn₀ href₁ hlen
      hmarg₁ hext₂ hOp hE₀len hn₀₂ href₂ hlen₂ hmarg₂ ψ hψc (cqnPsi_add _ _) rfl
      (fun l => rfl) hψr c y hc0 E hEm hEreg (f c) (f c).injective hS sd (ec c)
      (fun j => by simp only [hb, hecd]; ring) N₀ (hN₀le c hcb)
    have h2 : (volume E).toReal ≤ 2 * (((2 ^ J * r : ℕ) : ℝ) * max Cr 0 * Q ^ (-cr)) := by
      have hle : ENNReal.ofReal (Cr * Q ^ (-cr)) ≤ ENNReal.ofReal (max Cr 0 * Q ^ (-cr)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (by positivity) _))
      have h3 : volume E₁ ≤ ((2 ^ J * r : ℕ) : ENNReal) * ENNReal.ofReal (max Cr 0 * Q ^ (-cr)) :=
        hE₁vol.trans (by gcongr)
      have h4 : volume (cqnPhi q W s ⁻¹' E₂) ≤
          ((2 ^ J * r : ℕ) : ENNReal) * ENNReal.ofReal (max Cr 0 * Q ^ (-cr)) := by
        rw [(cqn_phi_mp q W hs).measure_preimage hE₂m.nullMeasurableSet]
        exact hE₂vol.trans (by gcongr)
      have h5 : volume E ≤ 2 * (((2 ^ J * r : ℕ) : ENNReal) *
          ENNReal.ofReal (max Cr 0 * Q ^ (-cr))) := by
        refine (measure_union_le _ _).trans ?_
        rw [two_mul]; exact add_le_add h3 h4
      refine (ENNReal.toReal_mono (by finiteness) h5).trans ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity), mul_assoc]
      norm_num
    simp only [hA]
    linarith
  · intro c hcb
    have hlamj : 1 / (4 * ((A₀ * Gc : ℕ) : ℝ)) * (W' : ℕ) ≤ (Sc c).card := by
      have h1 := hScard c hcb
      have h2 := hlam_d
      have : 1 / (4 * ((A₀ * Gc : ℕ) : ℝ)) * (W' : ℕ) =
          (1 / (2 * ((A₀ * Gc : ℕ) : ℝ)) * (W' : ℕ)) / 2 := by ring
      rw [this]; linarith
    have hgapj : ∀ i j : Fin (Sc c).card, i < j → ec c i + Gj ≤ ec c j := by
      intro i j hij
      have h1 : (f c i : ℕ) + 1 ≤ f c j := (f c).strictMono hij
      have h2 := Nat.mul_le_mul_right Gc h1
      rw [add_mul, one_mul] at h2
      simp only [hecd]; omega
    have hej : ∀ j, (ec c j : ℝ) ≤ η / 2 * (W' : ℕ) := fun j => by
      have hWpos' : 4 * ((par : ℕ) : ℝ) / η + 2 * w₀ ≤ W := by
        have : ((par : ℕ) : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        have : 4 * ((par : ℕ) : ℝ) / η ≤ 4 * ((h + 1 : ℕ) : ℝ) / η := by gcongr
        linarith
      exact ccubeL_pos_bound (h := par) hη hA₀4 hAG0 (f c j).2 hWpos' hw₀W
    have hF : ∀ i, CTorFourierSmall ((ν i c).map ((ctorA q.β)^[sd])) ((q.β : ℝ) ^ W') η :=
      fun i => ccubeL_fourier_shift hβ hw₀W hη.le hCF (hνF i c)
    have h1 := hWj W' (by omega) sd (fun i => ν i c) hF (Sc c).card (ec c) hgapj hej hlamj
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans ?_))
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by positivity) _))
  -- the arithmetic
  have hMu : (μ Set.univ).toReal ≤ Mp :=
    ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (hμM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hBd : (μ Bad).toReal ≤ r * (max Cdom 0 * max (Cd * ((q.β : ℝ) ^ W') ^ (-cd)) 0 +
      max (C₁ * Q ^ (-1 : ℝ)) 0) := ENNReal.toReal_le_of_le_ofReal (by positivity) hBadm
  set X : ℝ := Q ^ (-(c * t)) with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hmono : ∀ x : ℝ, c ≤ x → Q ^ (-x) ≤ X := fun x hx => by
    have := ccubeL_rpow_le hQ1 ht0 ht1 hc0.le hx zero_le_one
    simpa using this
  have hexp : Real.exp (-2 * N₀ * t) ≤ Real.exp (δj + 2) * X := by
    have h1 := ccubeL_exp_N₀ (W := W) (A := A₀) (G := Gc) hδj ht0 ht1 hAG0
    rw [ccubeL_exp_rpow hβ] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    refine ccube_rpow_neg_mono hQ1 ?_
    have : c * t ≤ ce * t := mul_le_mul_of_nonneg_right hcce ht0
    simpa [hce] using this
  have hW'r : ∀ x : ℝ, ((q.β : ℝ) ^ W') ^ (-x) = Q ^ (-x) * ((q.β : ℝ) ^ w₀) ^ x :=
    fun x => ccubeL_rpow_shift hβ0 hw₀W x
  have hpw : ∀ x : ℝ, 0 ≤ ((q.β : ℝ) ^ w₀) ^ x := fun x => Real.rpow_nonneg (by positivity) _
  have hAX : A ≤ (Real.exp (δj + 2) + 2 * (((2 ^ J * r : ℕ) : ℝ) * max Cr 0)) * X := by
    have := hmono cr hccr
    have h2 : ((2 ^ J * r : ℕ) : ℝ) * max Cr 0 * Q ^ (-cr) ≤
        ((2 ^ J * r : ℕ) : ℝ) * max Cr 0 * X := mul_le_mul_of_nonneg_left this (by positivity)
    simp only [hA]; nlinarith
  have hBX : B ≤ max Cj 0 * ((q.β : ℝ) ^ w₀) ^ cj * X := by
    simp only [hB]
    rw [hW'r, mul_comm (Q ^ (-cj)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmono cj hccj) (mul_nonneg (le_max_right _ _) (hpw _))
  have hCdX : max (Cd * ((q.β : ℝ) ^ W') ^ (-cd)) 0 ≤ max Cd 0 * ((q.β : ℝ) ^ w₀) ^ cd * X := by
    refine max_le ?_ (by positivity)
    rw [hW'r, mul_comm (Q ^ (-cd)), ← mul_assoc]
    calc Cd * ((q.β : ℝ) ^ w₀) ^ cd * Q ^ (-cd) ≤
          max Cd 0 * ((q.β : ℝ) ^ w₀) ^ cd * Q ^ (-cd) := by
          gcongr
          exact le_max_left _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono cd hccd) (mul_nonneg (le_max_right _ _) (hpw _))
  have hC₁X : max (C₁ * Q ^ (-1 : ℝ)) 0 ≤ max C₁ 0 * X := by
    refine max_le ?_ (by positivity)
    calc C₁ * Q ^ (-1 : ℝ) ≤ max C₁ 0 * Q ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
      _ ≤ max C₁ 0 * X := mul_le_mul_of_nonneg_left (hmono 1 hc1) (le_max_right _ _)
  have hr' : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  calc _ ≤ (A + B) * (μ Set.univ).toReal + (μ Bad).toReal := hint
    _ ≤ (A + B) * Mp + r * (max Cdom 0 * max (Cd * ((q.β : ℝ) ^ W') ^ (-cd)) 0 +
          max (C₁ * Q ^ (-1 : ℝ)) 0) := by
        gcongr
    _ ≤ ((Real.exp (δj + 2) + 2 * (((2 ^ J * r : ℕ) : ℝ) * max Cr 0)) * X +
          max Cj 0 * ((q.β : ℝ) ^ w₀) ^ cj * X) * Mp +
        r * (max Cdom 0 * (max Cd 0 * ((q.β : ℝ) ^ w₀) ^ cd * X) + max C₁ 0 * X) := by
        gcongr
    _ = C * X := by simp only [hCdef]; ring

end GelfondSarnak.PisotNumeration
