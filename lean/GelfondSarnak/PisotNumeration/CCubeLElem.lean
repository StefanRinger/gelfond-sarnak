import GelfondSarnak.PisotNumeration.CCubeLSetup

/-!
# The bound for one list element (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`, assembled for one element
`(Δ, y₀, u)` of the list of order-`J` colour differences: `N ≍ W` centres at the depths
`b_v = s_d + vG` (`s_d = T − R_*`), the change data of `ccubeL_setup` at every centre, regular
bases off a set of measure `O(Q^{−c})` (`ccubeK_vertex_marker`, `ccubeK_reg_set`), good offsets
off mass `O(Q^{−c})` (`ccubeL_good_card`, `ccubeL_bad_mass`), joint hits of the base point and the
directions (`ccubeL_joint_trials`), and `ccubeL_inner`, integrated by `ccubeL_integrate`:
`𝔼|∫G| ≤ C Q^{−c ‖m θ₀‖²}` with `m = ∑_i (−1)^i C(J,i) R(y₀ + iu)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory ProbabilityTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

set_option maxHeartbeats 4000000 in
/-- Paper: c:cube (the bound for one list element). -/
theorem ccubeL_elem (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hUpos : 0 < volume (ctorProj '' ctorBox a (ε / 2) : Set (CTorV β)))
    {r J : ℕ} (hr : 1 ≤ r) (hJ : 1 ≤ J) {η : ℝ} (hη : 0 < η) (Cdom C₁ CF M : ℝ) {a₀ : ℝ}
    (hbad : ∀ K : Set (CTorV β), IsClosed K → volume K ≤ ENNReal.ofReal a₀ →
      ∃ G : ℕ, ∀ lam : ℝ, 0 < lam → ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
        ∀ ν : Measure (CTorV β), IsProbabilityMeasure ν → CTorFourierSmall ν ((β : ℝ) ^ W) η →
        ∀ (L : ℕ) (e : Fin L → ℕ), (∀ i j : Fin L, i < j → e i + G ≤ e j) →
          (∀ j, (e j : ℝ) ≤ η / 2 * W) → lam * W ≤ L → ∀ τ : Fin L → CTorV β,
            ν.real {x | 1 / (2 * r) * L ≤ (ctorHits (ctorEndo (calgA β)) e τ K x : ℝ)} ≤
              C * ((β : ℝ) ^ W) ^ (-c))
    {Δ y₀ u : ℝ} (hΔ : 0 < Δ) (hdom : ∀ i : Fin (J + 1), y₀ + (i : ℕ) * u ∈ ccarryDom β Δ)
    {k₀ n₀ : ℕ} {E₀ : Finset (ℕ × List ℕ × List ℕ)} {O : Set (CTorV β)} {σ : ℝ}
    (hσ : 0 < σ) (hOo : IsOpen O) (hOc : volume Oᶜ ≤ ENNReal.ofReal a₀)
    (hE₀ : ∀ e ∈ E₀, CCubeKChange β n₀ e ∧ ccubeKDelta β e = Δ / β ^ k₀)
    (hOp : ∀ p ∈ O, ∃ e ∈ E₀, ∀ p' : CTorV β, (∀ i, dist (p' i) (p i) < σ) →
      ∀ w ∈ ccubeWords n₀ p', CCubeHas e.1 e.2.1 w)
    (hu : (J : ℝ) * |u| * (∑ k, |eta β k|) ≤ σ / 2 * β ^ k₀) :
    ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ (θ : Fin r → ℝ)
      (μ : Measure (Fin r → CTorV β)) (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β)),
      CCubeOffsetLaw β r W η Cdom C₁ CF M μ → CCubeDirectionLaw β r J W η CF ν →
      ∫ c, ∫ y, ‖∫ x, ccubeProd (ccubeZs W) θ c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
        C * ((β : ℝ) ^ W) ^ (-(c * distZ (θ ⟨0, hr⟩ *
          (ccarryOrderDiff (ccarryR β Δ) J y₀ u : ℝ)) ^ 2)) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  set Ss : ℝ := ∑ k, |eta β k| with hSs
  have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨Lc, ξ, υ, r₁, h, hr₁, hLv, hext, hhn, hcol, href, hmargin⟩ :=
    ccubeL_setup hP hmark hε hΔ hdom hσ hE₀ hu
  have hE₀len : ∀ e ∈ E₀, e.1 + e.2.1.length ≤ n₀ := fun e he => (hE₀ e he).1.2.2.2
  have hLs : 0 ≤ Lc.s := hLv.1.le
  -- the trial constants
  have hκ : 0 < η / 2 := by positivity
  have hκη : η / 2 < η := by linarith
  obtain ⟨δj, hδj, Gj, hGj⟩ := ccubeL_joint_trials (J := J) hP ξ υ hr₁ hκ hκη
  obtain ⟨Gd, hGd⟩ := hbad Oᶜ hOo.isClosed_compl hOc
  obtain ⟨Gr, hGr⟩ := ccubeK_vertex_marker hP hmark hε hε4 hUpos
  set Gc := Gj + Gd + Lc.len + 1 with hGc
  obtain ⟨A₀, hA₀⟩ := exists_nat_ge (4 / η + 4)
  have h4η : 0 < 4 / η := by positivity
  have hA₀4 : 4 / η ≤ A₀ := by linarith
  have hA₀4' : 4 ≤ A₀ := by
    have : (4 : ℝ) ≤ A₀ := by linarith
    exact_mod_cast this
  have hAG0 : 0 < A₀ * Gc := Nat.mul_pos (by omega) (by omega)
  set Gr' := Gr + 1 with hGr'
  have hGr'0 : (0 : ℝ) < Gr' := by positivity
  obtain ⟨cr, Cr, hcr, Wr, hWr⟩ := hGr (1 / (4 * (Gr' : ℝ))) (by positivity)
  obtain ⟨cd, Cd, hcd, Wd, hWd⟩ := hGd (1 / (2 * ((A₀ * Gc : ℕ) : ℝ))) (by positivity)
  obtain ⟨cj, Cj, hcj, Wj, hWj⟩ := hGj (1 / (4 * ((A₀ * Gc : ℕ) : ℝ))) (by positivity)
  obtain ⟨w₀, hw₀⟩ := pow_unbounded_of_one_lt CF hβ
  have hCF : CF ≤ (β : ℝ) ^ w₀ := hw₀.le
  obtain ⟨Wl, hWl⟩ := ctorTor_lin_le_exp hlogβ (4 * (Lc.s * Ss + 1) / ε) 0
  set Hη : ℕ := ⌈4 * (h : ℝ) / η⌉₊ with hHη
  -- the constants
  set ce : ℝ := δj / ((A₀ : ℝ) * Gc) / Real.log β with hce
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
  set C : ℝ := Mp * (Real.exp (δj + 2) + ((2 ^ J * r : ℕ) : ℝ) * max Cr 0 +
      max Cj 0 * ((β : ℝ) ^ w₀) ^ cj) +
    r * (max Cdom 0 * (max Cd 0 * ((β : ℝ) ^ w₀) ^ cd) + max C₁ 0) with hCdef
  refine ⟨c, C, hc0, Wr + Wd + Wj + Wl + 2 * (A₀ * Gc) + 4 * Gr' + 4 * Lc.len + 2 * J₀ + Hη +
    3 * w₀ + 4, fun W hW θ μ ν hμ hν => ?_⟩
  have hw₀W : w₀ ≤ W := by omega
  have hWpos : 4 * (h : ℝ) / η + 2 * w₀ ≤ W := by
    have h1 : 4 * (h : ℝ) / η ≤ Hη := Nat.le_ceil _
    have h2 : ((Hη + 2 * w₀ : ℕ) : ℝ) ≤ W := by exact_mod_cast (show Hη + 2 * w₀ ≤ W by omega)
    push_cast at h2
    linarith
  have hWpos0 : 4 * ((0 : ℕ) : ℝ) / η + 2 * w₀ ≤ W := by
    have : (0 : ℝ) ≤ 4 * (h : ℝ) / η := by positivity
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]
    linarith
  obtain ⟨hμfin, hμM, hμ0, hμdom⟩ := hμ
  obtain ⟨hνM, hνF⟩ := hν
  have := hμfin
  have : ∀ i, IsMarkovKernel (ν i) := hνM
  set sd := ccubeStarDepth W with hsd
  have hsd' : sd = 2 * W - W / 2 := rfl
  set N := W / (A₀ * Gc) with hN
  set b : Fin N → ℕ := fun v => sd + (v : ℕ) * Gc with hb
  set W' := W - w₀ with hW'
  set Q : ℝ := (β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ.le
  set t : ℝ := distZ (θ ⟨0, hr⟩ * (ccarryOrderDiff (ccarryR β Δ) J y₀ u : ℝ)) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := ccube_distZ_sq_le _
  -- the centres
  have hvG : ∀ v : Fin N, 4 * ((v : ℕ) * Gc) < W := by
    intro v
    have h1 := ccubeL_mul_lt hAG0 v.2
    have h2 : (v : ℕ) * Gc * 4 ≤ (v : ℕ) * Gc * A₀ := Nat.mul_le_mul_left _ hA₀4'
    have h3 : (v : ℕ) * Gc * A₀ = (v : ℕ) * (A₀ * Gc) := by ring
    omega
  have hbv : ∀ v, W ≤ b v ∧ b v + Lc.len ≤ 2 * W := by
    intro v
    have := hvG v
    simp only [hb]
    constructor <;> omega
  have hsep : ∀ v v' : Fin N, v < v' → b v + Lc.len ≤ b v' := by
    intro v v' hvv
    have h1 : (v : ℕ) + 1 ≤ v' := hvv
    have h2 := Nat.mul_le_mul_right Gc h1
    rw [add_mul, one_mul] at h2
    simp only [hb]; omega
  have hDv := ccubeL_valid hβ0 hLv hbv hsep
  have hn₀ : ∀ v, b v + h + n₀ ≤ 2 * W := fun v => by have := (hbv v).2; omega
  have hlen : ∀ v, b v + Lc.len ≤ 2 * W := fun v => (hbv v).2
  have hm : ∀ v, ccubeKPh (θ ⟨0, hr⟩) (ccubeLData β Lc N b) v =
      θ ⟨0, hr⟩ * (ccarryOrderDiff (ccarryR β Δ) J y₀ u : ℝ) :=
    ccubeL_phase_diff Lc b (θ ⟨0, hr⟩) hcol
  -- regular bases
  set Lr : ℕ := W / (2 * Gr') with hLr
  have hLr1 : 1 ≤ Lr := by rw [hLr, Nat.le_div_iff_mul_le (by omega)]; omega
  set er : Fin Lr → ℕ := fun j => (j : ℕ) * Gr' with her
  have hgap_r : ∀ i j : Fin Lr, i < j → er i + Gr ≤ er j :=
    ccubeL_gap (G := Gr') (G' := Gr) (h := 0) (by omega) er (fun j => by simp [her])
  have he2 : ∀ j : Fin Lr, 2 * er j ≤ W := by
    intro j
    have h1 : (j : ℕ) < W / (2 * Gr') := j.2
    simp only [her]
    calc 2 * ((j : ℕ) * Gr') = (j : ℕ) * (2 * Gr') := by ring
      _ ≤ (W / (2 * Gr')) * (2 * Gr') := Nat.mul_le_mul_right _ h1.le
      _ ≤ W := Nat.div_mul_le_self _ _
  have heκ : ∀ j : Fin Lr, (er j : ℝ) ≤ 1 / 2 * W := by
    intro j
    have : ((2 * er j : ℕ) : ℝ) ≤ W := by exact_mod_cast he2 j
    push_cast at this
    linarith
  have hlam_r : 1 / (4 * (Gr' : ℝ)) * W ≤ Lr := by
    have hdm := Nat.div_add_mod W (2 * Gr')
    have hmod := Nat.mod_lt W (show 2 * Gr' > 0 by omega)
    have hGL := Nat.mul_le_mul_left Gr' hLr1
    have h2 : W ≤ 4 * Gr' * Lr := by rw [hLr]; nlinarith
    have h3 : (W : ℝ) ≤ 4 * Gr' * Lr := by exact_mod_cast h2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨Ev, hEvm, hEv, hEvr⟩ := hWr W (by omega) Lr er hgap_r heκ hlam_r 0
    (fun j => 2 * W - (0 + er j + J₀))
  have hWl' : 4 * (Lc.s * Ss + 1) / ε * W ≤ β ^ W := by
    have := hWl W (by omega)
    rw [add_zero, Real.exp_mul, Real.exp_log hβ0, Real.rpow_natCast, mul_comm] at this
    linarith
  have hdepth : ∀ j, 0 + er j + J₀ ≤ 2 * W ∧
      (∀ v, 0 + er j + J₀ ≤ (ccubeLData β Lc N b).lo v) ∧
      ∀ k, β ^ (0 + er j) * (∑ v, (ccubeLData β Lc N b).s v) * |eta β k| < ε / 2 := by
    intro j
    have hej := he2 j
    refine ⟨by omega, fun v => ?_, fun k => ?_⟩
    · show 0 + er j + J₀ ≤ b v
      have := (hbv v).1
      simp only [hb]; omega
    · show β ^ (0 + er j) * (∑ v, Lc.s / β ^ b v) * |eta β k| < ε / 2
      rw [zero_add]
      refine ccubeL_reg_small (e := er j) (W := W) (sd := sd) hβ hLs hSs0 hε b
        (fun v => by simp [hb]) ?_ (by omega) hWl'
        (Finset.single_le_sum (f := fun k => |eta β k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ k))
      exact (Nat.div_le_self _ _)
  -- the offsets
  choose! νo hνo using hμdom
  set ed : Fin N → ℕ := fun v => (v : ℕ) * Gc + h with hed
  set τ : CTorV β := ctorProj (Amul^[h] ξ) with hτ
  set Sd : Set (CTorV β) :=
    {z | 1 / (2 * r) * N ≤ (ctorHits (ctorEndo (calgA β)) ed (fun _ => τ) Oᶜ z : ℝ)} with hSd
  have hSdm : MeasurableSet Sd := ccubeL_hits_measurable (ctorEndo_continuous _).measurable ed _
    hOo.isClosed_compl.measurableSet _
  set Bad : Set (Fin r → CTorV β) :=
    {c | ∃ j : Fin r, j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ Sd} with hBad
  have hgap_d : ∀ i j : Fin N, i < j → ed i + Gd ≤ ed j :=
    ccubeL_gap (G := Gc) (G' := Gd) (h := h) (by omega) ed (fun j => rfl)
  have hed_le : ∀ v : Fin N, (ed v : ℝ) ≤ η / 2 * (W' : ℕ) := fun v =>
    ccubeL_pos_bound hη hA₀4 hAG0 v.2 hWpos hw₀W
  have hlam_d : 1 / (2 * ((A₀ * Gc : ℕ) : ℝ)) * (W' : ℕ) ≤ N :=
    ccubeL_lam_bound hAG0 (by omega)
  have hνoS : ∀ j : Fin r, j.val ≠ 0 →
      νo j Sd ≤ ENNReal.ofReal (Cd * ((β : ℝ) ^ W') ^ (-cd)) := by
    intro j hj
    obtain ⟨hprob, hfour, -⟩ := hνo j hj
    have := hWd W' (by omega) (νo j) hprob (ccubeL_fourier_shift hβ hw₀W hη.le hCF hfour) N ed
      hgap_d hed_le hlam_d (fun _ => τ)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal this
  have hBadm := ccubeL_bad_mass μ sd Sd νo (fun j hj => (hνo j hj).2.2 Sd hSdm) hνoS
  -- the good centres of an offset
  set Sc : (Fin r → CTorV β) → Finset (Fin N) := fun c => Finset.univ.filter fun v : Fin N =>
    ∀ j : Fin r, j.val ≠ 0 → (ctorA β)^[sd + ed v] (c j) + τ ∈ O with hScd
  have hScard : ∀ c ∉ Bad, (N : ℝ) / 2 ≤ (Sc c).card := by
    intro c hc
    refine ccubeL_good_card hr O τ sd ed c fun j hj => ?_
    by_contra hh
    push Not at hh
    exact hc ⟨j, hj, hh⟩
  set f : (c : Fin r → CTorV β) → Fin (Sc c).card ↪o Fin N := fun c => (Sc c).orderEmbOfFin rfl
    with hfd
  set ec : (c : Fin r → CTorV β) → Fin (Sc c).card → ℕ := fun c j => (f c j : ℕ) * Gc with hecd
  set P : (Fin r → CTorV β) → Set ((Fin J → CTorV β) × CTorV β) := fun c =>
    ccubeLJointBad β ξ υ r₁ δj sd (ec c) with hPd
  set N₀ : ℕ := ⌊δj * (N : ℝ) / 2⌋₊ with hN₀
  have hN₀le : ∀ c ∉ Bad, (N₀ : ℝ) ≤ δj * (Sc c).card := by
    intro c hc
    have h1 : (N₀ : ℝ) ≤ δj * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h2 := hScard c hc
    nlinarith
  -- the integration
  set A : ℝ := Real.exp (-2 * N₀ * t) + ((2 ^ J * r : ℕ) : ℝ) * max Cr 0 * Q ^ (-cr) with hA
  set B : ℝ := max Cj 0 * ((β : ℝ) ^ W') ^ (-cj) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hint := ccubeL_integrate (W := W) θ μ ν hA0 hB0 Bad P
    (fun c => ccubeL_jointBad_measurable ξ υ r₁ δj sd (ec c)) ?_ ?_
  rotate_left
  · filter_upwards [hμ0] with c hc0 hcb y
    obtain ⟨E, hEm, hEvol, hEreg⟩ := ccubeK_reg_set (ccubeLData β Lc N b) c y er 0 Ev _ hEvm hEv
      hEvr hdepth
    have hS : ∀ j, ∀ j' : Fin r, j'.val ≠ 0 →
        (ctorA β)^[b (f c j) + h] (c j') + τ ∈ O := by
      intro j j' hj'
      have hmem := (Sc c).orderEmbOfFin_mem rfl j
      simp only [hScd, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have e1 : b (f c j) + h = sd + ed (f c j) := by simp only [hb, hed]; ring
      rw [e1]; exact hmem j' hj'
    have h1 := ccubeL_inner hP hmark hDv hr hJ θ _ hm hext hOp hE₀len hn₀ href hlen hmargin c y
      hc0 E hEm hEreg (f c) (f c).injective hS sd (ec c) (fun j => rfl) N₀ (hN₀le c hcb)
    have h2 : (volume E).toReal ≤ ((2 ^ J * r : ℕ) : ℝ) * max Cr 0 * Q ^ (-cr) := by
      have hle : ENNReal.ofReal (Cr * Q ^ (-cr)) ≤ ENNReal.ofReal (max Cr 0 * Q ^ (-cr)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (by positivity) _))
      have h3 : volume E ≤ ((2 ^ J * r : ℕ) : ENNReal) * ENNReal.ofReal (max Cr 0 * Q ^ (-cr)) :=
        hEvol.trans (by gcongr)
      refine (ENNReal.toReal_mono (by finiteness) h3).trans ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
        mul_assoc]
    simp only [hA]
    linarith
  · intro c hcb
    have hlamj : 1 / (4 * ((A₀ * Gc : ℕ) : ℝ)) * (W' : ℕ) ≤ (Sc c).card := by
      have h1 := hScard c hcb
      have h2 := hlam_d
      have : 1 / (4 * ((A₀ * Gc : ℕ) : ℝ)) * (W' : ℕ) =
          (1 / (2 * ((A₀ * Gc : ℕ) : ℝ)) * (W' : ℕ)) / 2 := by ring
      rw [this]; linarith
    have hgapj : ∀ i j : Fin (Sc c).card, i < j → ec c i + Gj ≤ ec c j :=
      ccubeL_gap_mono (G := Gc) (G' := Gj) (by omega) (f c) (f c).strictMono (ec c)
        (fun j => rfl)
    have hej : ∀ j, (ec c j : ℝ) ≤ η / 2 * (W' : ℕ) := fun j => by
      have := ccubeL_pos_bound (h := 0) hη hA₀4 hAG0 (f c j).2 hWpos0 hw₀W
      simpa [hecd] using this
    have hF : ∀ i, CTorFourierSmall ((ν i c).map ((ctorA β)^[sd])) ((β : ℝ) ^ W') η :=
      fun i => ccubeL_fourier_shift hβ hw₀W hη.le hCF (hνF i c)
    have h1 := hWj W' (by omega) sd (fun i => ν i c) hF (Sc c).card (ec c) hgapj hej hlamj
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans ?_))
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by positivity) _))
  -- the arithmetic
  have hMu : (μ Set.univ).toReal ≤ Mp :=
    ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (hμM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hBd : (μ Bad).toReal ≤ r * (max Cdom 0 * max (Cd * ((β : ℝ) ^ W') ^ (-cd)) 0 +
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
  have hW'r : ∀ x : ℝ, ((β : ℝ) ^ W') ^ (-x) = Q ^ (-x) * ((β : ℝ) ^ w₀) ^ x :=
    fun x => ccubeL_rpow_shift hβ0 hw₀W x
  have hpw : ∀ x : ℝ, 0 ≤ ((β : ℝ) ^ w₀) ^ x := fun x => Real.rpow_nonneg (by positivity) _
  have hAX : A ≤ (Real.exp (δj + 2) + ((2 ^ J * r : ℕ) : ℝ) * max Cr 0) * X := by
    have := hmono cr hccr
    have h2 : ((2 ^ J * r : ℕ) : ℝ) * max Cr 0 * Q ^ (-cr) ≤
        ((2 ^ J * r : ℕ) : ℝ) * max Cr 0 * X := mul_le_mul_of_nonneg_left this (by positivity)
    simp only [hA]; nlinarith
  have hBX : B ≤ max Cj 0 * ((β : ℝ) ^ w₀) ^ cj * X := by
    simp only [hB]
    rw [hW'r, mul_comm (Q ^ (-cj)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmono cj hccj) (mul_nonneg (le_max_right _ _) (hpw _))
  have hCdX : max (Cd * ((β : ℝ) ^ W') ^ (-cd)) 0 ≤ max Cd 0 * ((β : ℝ) ^ w₀) ^ cd * X := by
    refine max_le ?_ (by positivity)
    rw [hW'r, mul_comm (Q ^ (-cd)), ← mul_assoc]
    calc Cd * ((β : ℝ) ^ w₀) ^ cd * Q ^ (-cd) ≤ max Cd 0 * ((β : ℝ) ^ w₀) ^ cd * Q ^ (-cd) := by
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
    _ ≤ (A + B) * Mp + r * (max Cdom 0 * max (Cd * ((β : ℝ) ^ W') ^ (-cd)) 0 +
          max (C₁ * Q ^ (-1 : ℝ)) 0) := by
        gcongr
    _ ≤ ((Real.exp (δj + 2) + ((2 ^ J * r : ℕ) : ℝ) * max Cr 0) * X +
          max Cj 0 * ((β : ℝ) ^ w₀) ^ cj * X) * Mp +
        r * (max Cdom 0 * (max Cd 0 * ((β : ℝ) ^ w₀) ^ cd * X) + max C₁ 0 * X) := by
        gcongr
    _ = C * X := by simp only [hCdef]; ring

end GelfondSarnak.PisotNumeration
