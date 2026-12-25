import GelfondSarnak.PisotNumeration.CMatKInner
import GelfondSarnak.PisotNumeration.CCubeLElem

/-!
# The bound for large `W` (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`, assembled: `N ≍ W` contiguous
bands at the depths `b_v ≥ R_*`, the class data of `cmatK_setup` at every band, regular bases and
resets off a set of measure `O(Q^{−c})` (`cmatK_reg_set`, `cmatK_reset_set`), good offsets off
mass `O(Q^{−c})` (`cmatK_good_card`, `cmatK_bad_mass`), joint hits of the base point and the
directions (`ccubeL_joint_trials`), and `cmatK_inner`, integrated by `cmatK_integrate`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory ProbabilityTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

set_option maxHeartbeats 8000000 in
/-- Paper: c:matrix-cube (the bound for large `W`, given the class data). -/
theorem cmatK_elem (F : PisotFrame Nm β) (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ}
    {ε : ℝ} {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (hUpos : 0 < volume (ctorProj '' ctorBox a (ε / 2) : Set (CTorV β)))
    {r J : ℕ} (hr : 1 ≤ r) (hJ : 1 ≤ J) {η : ℝ} (hη : 0 < η) (Cdom C₁ CF M : ℝ)
    {ne : ℕ} {L : CMatKLoc ne} (hL : CMatKLocOK β L)
    (Y : Fin ne → Bool → Bool → List (Dig β)) (hY : ∀ e a b, FullLegal β (Y e a b))
    (hK : F.frameK ≤ Subgroup.closure (Set.range fun e => F.certGen (Y e)))
    (t : Fin ne → List (Dig β)) (ht : ∀ e, FullLegal β (t e))
    (hcomp : ∀ e : Fin ne,
      CMatKComp F (t e) ((List.ofFn fun e => (Y e false false, t e)).drop (e + 1)))
    {Zg Zk : List (Dig β)}
    (hrw : ∀ s, cmatLetters β (L.rword s) = Zg ++ cmatKLay F Y t s ++ cmatReset F ++ Zk)
    (hR : cmatLetters β L.rhf = cmatReset F)
    (hk nk : Option (Fin ne × Fin 3) → ℕ)
    (Ek : Option (Fin ne × Fin 3) → Finset (ℕ × List ℕ × List ℕ))
    (Ok : Option (Fin ne × Fin 3) → Set (CTorV β)) (σk dk : Option (Fin ne × Fin 3) → ℝ)
    (hRk : ∀ k, CMatKRob β (nk k) (Ek k) (Ok k) (σk k) (dk k))
    (hlenk : ∀ k, hk k + nk k ≤ L.len)
    (haltk : ∀ k, ∀ e ∈ Ek k, ∃ a ∈ (cmatKExtC L k).alts, a.1 = hk k + e.1 ∧
      a.2 (cmatKS0 ne) = e.2.1)
    (hOpos : 0 < volume (Ok none))
    {ξr : Fin (dimP β) → ℝ} {rr : ℝ}
    (hbox : ∀ (q : CTorV β) (m n : ℕ), (ctorA β)^[m] q ∈ ctorProj '' ctorBox ξr rr →
      m + L.len ≤ n → ∀ w ∈ ccubeWords n q, CCubeHas (m + L.rpos) (L.rword (cmatKS0 ne)) w)
    {υ : Fin (dimP β) → ℝ} {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀ : r₀ ≤ rr)
    (hυ : ∀ n : ℕ, 1 ≤ n → n ≤ J → ∀ k, (ctorA β)^[hk k] (ctorProj (ξr + n • υ)) ∈ Ok k)
    (hmargin : ∀ e : Fin (dimP β) → ℝ, (∀ i, |e i| < (J + 1) * r₀) →
      ∀ k i, |(Amul^[hk k] e) i| < σk k)
    {Gd : ℕ} (hGd : ∀ lam : ℝ, 0 < lam → ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
      ∀ ν : Measure (CTorV β), IsProbabilityMeasure ν → CTorFourierSmall ν ((β : ℝ) ^ W) η →
      ∀ (L : ℕ) (e : Fin L → ℕ), (∀ i j : Fin L, i < j → e i + Gd ≤ e j) →
        (∀ j, (e j : ℝ) ≤ η / 2 * W) → lam * W ≤ L → ∀ τ : Fin L → CTorV β,
          ν.real {x | 1 / (2 * ((r : ℝ) * ((J : ℝ) + 1))) * L ≤
            (ctorHits (ctorEndo (calgA β)) e τ (⋂ k, ((ctorA β)^[hk k]) ⁻¹' Ok k)ᶜ x : ℝ)} ≤
            C * ((β : ℝ) ^ W) ^ (-c)) :
    ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
      ∀ (E : Fin r → Option (CMatEntry Q)) (E₀ : CMatEntry Q)
        (μ : Measure (Fin r → CTorV β)) (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β)),
        E ⟨0, hr⟩ = some E₀ → E₀.centred = true → (∀ j, CMatOptOK (β := β) Nm (E j)) →
        CCubeOffsetLaw β r W η Cdom C₁ CF M μ → CCubeDirectionLaw β r J W η CF ν →
        ∫ c, ∫ y, ‖∫ x, cmatProd F E (cmatCan W) c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
          C * ((β : ℝ) ^ W) ^ (-c) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  set Ss : ℝ := ∑ k, |eta β k| with hSs
  have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun k _ => abs_nonneg _
  set Og : Set (CTorV β) := ⋂ k, ((ctorA β)^[hk k]) ⁻¹' Ok k with hOg
  -- the trial constants
  have hκ : 0 < η / 2 := by positivity
  have hκη : η / 2 < η := by linarith
  obtain ⟨δj, hδj, Gj, hGj⟩ := ccubeL_joint_trials (J := J) hP ξr υ hr₀0 hκ hκη
  obtain ⟨Gr, hGr⟩ := ccubeK_vertex_marker hP hmark hε hε4 hUpos
  obtain ⟨ch, Ch, hch, Uh, hUh⟩ := ccubeL_hits hP (Ok none) (hRk none).2.1 hOpos
  obtain ⟨εc, hεc0, hεc1, Bm, hBm0, hcon⟩ := cmatK_contr_unif F J hr
    (n := Fintype.card (CMatKSt ne)) Fintype.card_pos
  obtain ⟨Dab, hDab0, hDab⟩ := cmatK_Dab L
  -- the enlarged band
  set len : ℕ := L.len + Gj + Gd + 1 with hlen
  set L' : CMatKLoc ne := { L with len := len } with hL'd
  have hL' : CMatKLocOK β L' := cmatK_locOK_len hL (by omega)
  have hlenL' : L'.len = len := rfl
  have hOgo : IsOpen Og := isOpen_iInter_of_finite fun k => (hRk k).2.1.preimage
    (by unfold ctorA; exact (ctorEndo_continuous _).iterate _)
  set nR : ℕ := nk none with hnR
  -- the constants
  obtain ⟨A₀, hA₀⟩ := exists_nat_ge (4 / η + 8)
  have h4η : 0 < 4 / η := by positivity
  have hA₀4 : 4 / η ≤ A₀ := by linarith
  have hA₀8 : 8 ≤ A₀ := by
    have : (8 : ℝ) ≤ A₀ := by linarith
    exact_mod_cast this
  have hAG0 : 0 < A₀ * len := Nat.mul_pos (by omega) (by omega)
  set Gr' := Gr + 1 with hGr'
  have hGr'0 : (0 : ℝ) < Gr' := by positivity
  obtain ⟨cr, Cr, hcr, Wr, hWr⟩ := hGr (1 / (4 * (Gr' : ℝ))) (by positivity)
  obtain ⟨cd, Cd, hcd, Wd, hWd⟩ := hGd (1 / (2 * ((A₀ * len : ℕ) : ℝ))) (by positivity)
  obtain ⟨cj, Cj, hcj, Wj, hWj⟩ := hGj (1 / (4 * ((A₀ * len : ℕ) : ℝ))) (by positivity)
  obtain ⟨w₀, hw₀⟩ := pow_unbounded_of_one_lt CF hβ
  have hCF : CF ≤ (β : ℝ) ^ w₀ := hw₀.le
  obtain ⟨Wl, hWl⟩ := ctorTor_lin_le_exp hlogβ (4 * (Dab * Ss + 1) / ε) 0
  set ce : ℝ := δj / ((A₀ : ℝ) * len) / Real.log β * (εc / 2) with hce
  have hce0 : 0 < ce := by positivity
  set c : ℝ := min ce (min cr (min cj (min cd (min ch 1)))) with hcdef
  have hc0 : 0 < c :=
    lt_min hce0 (lt_min hcr (lt_min hcj (lt_min hcd (lt_min hch one_pos))))
  have hcce : c ≤ ce := min_le_left _ _
  have hccr : c ≤ cr := (min_le_right _ _).trans (min_le_left _ _)
  have hccj : c ≤ cj := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hccd : c ≤ cd := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hcch : c ≤ ch := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hc1 : c ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  set Nι : ℝ := ((1 + 2 ^ J * r : ℕ) : ℝ) with hNι
  have hNι0 : 0 ≤ Nι := Nat.cast_nonneg _
  set Mp := max M 0 with hMp
  set C : ℝ := Mp * (Bm * Real.exp (δj + 2) + Nι * (max Cr 0 + 2 * max Ch 0) +
      max Cj 0 * ((β : ℝ) ^ w₀) ^ cj) +
    (J + 1) * (r * (max Cdom 0 * (max Cd 0 * ((β : ℝ) ^ w₀) ^ cd) + max C₁ 0)) with hCdef
  refine ⟨c, C, hc0, Wr + Wd + Wj + Wl + Uh + 2 * (A₀ * len) + 4 * Gr' + 8 * len + 2 * J₀ +
    3 * w₀ + 8 * nR + 16, fun W hW E E₀ μ ν hE₀ h₀ hEok hμ hν => ?_⟩
  have hw₀W : w₀ ≤ W := by omega
  have hWpos0 : 4 * ((0 : ℕ) : ℝ) / η + 2 * w₀ ≤ W := by
    have h2 : ((2 * w₀ : ℕ) : ℝ) ≤ W := by exact_mod_cast (show 2 * w₀ ≤ W by omega)
    push_cast at h2
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]
    linarith
  obtain ⟨hμfin, hμM, hμ0, hμdom⟩ := hμ
  obtain ⟨hνM, hνF⟩ := hν
  have := hμfin
  have : ∀ i, IsMarkovKernel (ν i) := hνM
  set sd := ccubeStarDepth W with hsd
  have hsd' : sd = 2 * W - W / 2 := rfl
  set N := W / (A₀ * len) with hN
  set NL := N * len with hNL
  have h8 : 8 * NL ≤ W := by
    have h1 : N * (A₀ * len) ≤ W := Nat.div_mul_le_self _ _
    have h2 : 8 * (N * len) ≤ A₀ * (N * len) := Nat.mul_le_mul_right _ hA₀8
    have h3 : A₀ * (N * len) = N * (A₀ * len) := by ring
    simp only [hNL]; omega
  have hNW : N ≤ W := Nat.div_le_self _ _
  set b : Fin N → ℕ := fun v => sd + (N - 1 - v) * len with hb
  have hbL : ∀ v : Fin N, b v = sd + (N - 1 - v) * L'.len := fun v => rfl
  obtain ⟨hband, hbd⟩ := cmatK_bands_disj hbL
  have hbsd : ∀ v, sd ≤ b v := fun v => (hband v).1
  have hbn : ∀ v, b v + L'.len ≤ 2 * W := fun v => by
    have := (hband v).2
    simp only [hlenL'] at this ⊢
    have : sd + N * len ≤ 2 * W := by simp only [hNL] at h8; omega
    omega
  have hWt : W ≤ sd := by omega
  have htn : sd + N * L'.len ≤ 2 * W := by simp only [hlenL']; simp only [hNL] at h8; omega
  set W' := W - w₀ with hW'
  set Q : ℝ := (β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ.le
  set Dsum : ℝ := ∑ v, Dab / β ^ b v with hDsum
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
  have hWl' : 4 * (Dab * Ss + 1) / ε * W ≤ β ^ W := by
    have := hWl W (by omega)
    rw [add_zero, Real.exp_mul, Real.exp_log hβ0, Real.rpow_natCast, mul_comm] at this
    linarith
  have hdepth : ∀ j, er j + J₀ ≤ W ∧ ∀ k, β ^ (er j) * Dsum * |eta β k| < ε / 2 := by
    intro j
    have hej := he2 j
    refine ⟨by omega, fun k => ?_⟩
    exact ccubeL_reg_small (e := er j) (W := W) (sd := sd) hβ hDab0 hSs0 hε b hbsd hNW
      (by omega) hWl' (Finset.single_le_sum (f := fun k => |eta β k|) (fun k _ => abs_nonneg _)
        (Finset.mem_univ k))
  -- the offsets
  choose! νo hνo using hμdom
  set ed : Fin N → ℕ := fun v => (v : ℕ) * len with hed
  set τn : Fin (J + 1) → CTorV β := fun n => ctorProj (ξr + (n : ℕ) • υ) with hτn
  set δo : ℝ := 1 / (2 * ((r : ℝ) * ((J : ℝ) + 1))) with hδo
  set Sd : Fin (J + 1) → Set (CTorV β) := fun n =>
    {z | δo * N ≤ (ctorHits (ctorEndo (calgA β)) ed (fun _ => τn n) Ogᶜ z : ℝ)} with hSd
  have hSdm : ∀ n, MeasurableSet (Sd n) := fun n =>
    ccubeL_hits_measurable (ctorEndo_continuous _).measurable ed _
      hOgo.isClosed_compl.measurableSet _
  set Bad : Set (Fin r → CTorV β) :=
    {c | ∃ j : Fin r, j.val ≠ 0 ∧ ∃ n, (ctorA β)^[sd] (c j) ∈ Sd n} with hBad
  have hgap_d : ∀ i j : Fin N, i < j → ed i + Gd ≤ ed j :=
    ccubeL_gap (G := len) (G' := Gd) (h := 0) (by omega) ed (fun j => by simp [hed])
  have hed_le : ∀ v : Fin N, (ed v : ℝ) ≤ η / 2 * (W' : ℕ) := fun v => by
    have := ccubeL_pos_bound (h := 0) hη hA₀4 hAG0 v.2 hWpos0 hw₀W
    simpa [hed] using this
  have hlam_d : 1 / (2 * ((A₀ * len : ℕ) : ℝ)) * (W' : ℕ) ≤ N :=
    ccubeL_lam_bound hAG0 (by omega)
  have hνoS : ∀ j : Fin r, j.val ≠ 0 → ∀ n,
      νo j (Sd n) ≤ ENNReal.ofReal (Cd * ((β : ℝ) ^ W') ^ (-cd)) := by
    intro j hj n
    obtain ⟨hprob, hfour, -⟩ := hνo j hj
    have := hWd W' (by omega) (νo j) hprob (ccubeL_fourier_shift hβ hw₀W hη.le hCF hfour) N ed
      hgap_d hed_le hlam_d (fun _ => τn n)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal this
  have hBadm := cmatK_bad_mass μ sd Sd νo (fun j hj n => (hνo j hj).2.2 (Sd n) (hSdm n)) hνoS
  -- the good centres of an offset
  set Sc : (Fin r → CTorV β) → Finset (Fin N) := fun c => Finset.univ.filter fun v : Fin N =>
    ∀ j : Fin r, j.val ≠ 0 → ∀ n, (ctorA β)^[sd + ed v] (c j) + τn n ∈ Og with hScd
  have hScard : ∀ c ∉ Bad, (N : ℝ) / 2 ≤ (Sc c).card := by
    intro c hc
    refine cmatK_good_card hr Og τn sd ed c fun j hj n => ?_
    by_contra hh
    push Not at hh
    exact hc ⟨j, hj, n, hh⟩
  set f : (c : Fin r → CTorV β) → Fin (Sc c).card ↪o Fin N := fun c => (Sc c).orderEmbOfFin rfl
    with hfd
  set ec : (c : Fin r → CTorV β) → Fin (Sc c).card → ℕ := fun c j => (f c j : ℕ) * len
    with hecd
  set P : (Fin r → CTorV β) → Set ((Fin J → CTorV β) × CTorV β) := fun c =>
    ccubeLJointBad β ξr υ r₀ δj sd (ec c) with hPd
  set N₀ : ℕ := ⌊δj * (N : ℝ) / 2⌋₊ with hN₀
  have hN₀le : ∀ c ∉ Bad, (N₀ : ℝ) ≤ δj * (Sc c).card := by
    intro c hc
    have h1 : (N₀ : ℝ) ≤ δj * (N : ℝ) / 2 := Nat.floor_le (by positivity)
    have h2 := hScard c hc
    nlinarith
  -- the integration
  set Aw : ℝ := Bm * (1 - εc) ^ N₀ + Nι * (max Cr 0 * Q ^ (-cr) + 2 * (max Ch 0 * Q ^ (-ch)))
    with hAw
  set Bw : ℝ := max Cj 0 * ((β : ℝ) ^ W') ^ (-cj) with hBw
  have hAw0 : 0 ≤ Aw := by
    have : 0 ≤ (1 - εc) ^ N₀ := pow_nonneg (by linarith) _
    positivity
  have hBw0 : 0 ≤ Bw := by positivity
  have hint := cmatK_integrate (W := W) F E μ ν hAw0 hBw0 Bad P
    (fun c => ccubeL_jointBad_measurable ξr υ r₀ δj sd (ec c)) ?_ ?_
  rotate_left
  · filter_upwards [hμ0] with c hc0 hcb y
    have hc0' : c ⟨0, hr⟩ = 0 := hc0 ⟨0, hr⟩ rfl
    set pt : CTorV β → Unit ⊕ CMatKIdx J hr (cmatKSupp E) → CTorV β :=
      fun x => cmatKPt (hr := hr) c y x with hptd
    have hpt : ∀ x t i, pt (x + t) i = pt x i + t := fun x t i => cmatK_pt_add c y x t i
    -- regular bases and resets
    obtain ⟨Er, hErm, hErv, hErreg⟩ := cmatK_reg_set hpt er Ev _ hEvm hEv hEvr hdepth
    have hOres : ∀ p ∈ Ok none, ∃ q, q + L.rhf.length ≤ nR ∧
        ∀ w ∈ ccubeWords nR p, CCubeHas q L.rhf w := by
      intro p hp
      obtain ⟨e, he, hhas⟩ := (hRk none).2.2.2 p hp
      obtain ⟨a', ha', -, ha2⟩ := haltk none e he
      have hrhf : e.2.1 = L.rhf := by rw [← ha2]; exact cmatK_extC_top ha' _
      have hlen0 := ((hRk none).2.2.1 e he).1.2.2.2
      refine ⟨e.1, by rw [← hrhf]; exact hlen0, fun w hw => ?_⟩
      rw [← hrhf]
      exact hhas p (fun i => by rw [dist_self]; exact (hRk none).1) w hw
    have hUW : Uh ≤ W := by omega
    obtain ⟨Es, hEsm, hEsv, hEsres⟩ := cmatK_reset_set hP hpt (hRk none).2.1.measurableSet
      hOres (sd + NL) W W (2 * W) (by omega) (by omega)
      (B := ENNReal.ofReal (Ch * Q ^ (-ch))) (fun m => hUh W hUW m)
    set Ebad := Er ∪ Es with hEbad
    have hEbadm : MeasurableSet Ebad := hErm.union hEsm
    have hreg : ∀ x ∉ Ebad, CMatKReg β J₀ a ε c₀ (2 * W) W Dsum (pt x) :=
      fun x hx => hErreg x (fun h => hx (Or.inl h))
    have hlow : ∀ x ∉ Ebad, ∀ i, ∃ L₁ L₂ : List (Dig β),
        cmatKLF β (ccubeDig (ccubeWords (2 * W) (pt x i))) (sd + NL)
          (2 * W - (sd + NL)) = L₁ ++ cmatReset F ++ L₂ := by
      intro x hx i
      obtain ⟨⟨q, hq1, hq2, hhas⟩, -⟩ := hEsres x (fun h => hx (Or.inr h)) i
      exact cmatK_region_reset hP F hR hhas hq1 (by omega) (by omega)
    have hhigh : ∀ x ∉ Ebad, ∀ i, ∃ H₁ H₂ : List (Dig β),
        cmatKLF β (ccubeDig (ccubeWords (2 * W) (pt x i))) W (sd - W) =
          H₁ ++ cmatReset F ++ H₂ := by
      intro x hx i
      obtain ⟨-, ⟨q, hq1, hq2, hhas⟩⟩ := hEsres x (fun h => hx (Or.inr h)) i
      exact cmatK_region_reset hP F hR hhas hq1 (by omega) (by omega)
    -- the active centres
    have hS : ∀ j, ∀ j' : Fin r, j'.val ≠ 0 → ∀ n : ℕ, n ≤ J → ∀ k,
        (ctorA β)^[hk k] ((ctorA β)^[b (Fin.rev (f c j))] (c j') + ctorProj (ξr + n • υ)) ∈
          Ok k := by
      intro j j' hj' n hn k
      have hmem := (Sc c).orderEmbOfFin_mem rfl j
      simp only [hScd, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have h1 := hmem j' hj' ⟨n, by omega⟩
      have e1 : b (Fin.rev (f c j)) = sd + ed (f c j) := cmatK_rev_b (fun v => rfl) _
      rw [e1]
      exact Set.mem_iInter.1 h1 k
    have hP0 : ∀ x ∉ Ebad, cmatActive (cmatKPos (2 * W) pt (cmatKC L') b) x < N₀ →
        x ∈ Prod.mk y ⁻¹' P c := fun x _ hact =>
      cmatK_active_ge (L := L') hP hk nk Ek Ok σk dk hRk
        (fun k => (hlenk k).trans (by simp only [hlenL']; omega)) haltk
        (fun q m n h1 h2 => hbox q m n h1 (by simp only [hlenL'] at h2; omega)) hr₀ hυ hmargin
        c y hc0' hbn (fun j => Fin.rev (f c j)) (Fin.rev_injective.comp (f c).injective) sd
        (ec c) (fun j => (cmatK_rev_b (fun v => rfl) _).symm) hS N₀ (hN₀le c hcb) x hact
    have h1 := cmatK_inner F hP hmark hL' hbL hWt htn hDab Y hY hK t ht hcomp hrw hR hE₀ h₀ hEok
      hεc0.le hεc1 (hcon (cmatKSupp E)).2 c y Ebad hEbadm hreg hlow hhigh N₀
      (Prod.mk y ⁻¹' P c) hP0
    have hcard : (Fintype.card (Unit ⊕ CMatKIdx J hr (cmatKSupp E)) : ENNReal) ≤
        ((1 + 2 ^ J * r : ℕ) : ENNReal) := by exact_mod_cast cmatK_idx_card J hr _
    have hvE : (volume Ebad).toReal ≤
        Nι * (max Cr 0 * Q ^ (-cr) + 2 * (max Ch 0 * Q ^ (-ch))) := by
      have h2 : volume Ebad ≤ ((1 + 2 ^ J * r : ℕ) : ENNReal) * ENNReal.ofReal (max Cr 0 * Q ^ (-cr)) +
          ((1 + 2 ^ J * r : ℕ) : ENNReal) * (ENNReal.ofReal (max Ch 0 * Q ^ (-ch)) +
            ENNReal.ofReal (max Ch 0 * Q ^ (-ch))) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
        · refine hErv.trans (mul_le_mul' hcard ?_)
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · refine hEsv.trans (mul_le_mul' hcard (add_le_add ?_ ?_)) <;>
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      refine (ENNReal.toReal_mono (by finiteness) h2).trans (le_of_eq ?_)
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
      ring
    have hB : cmatB F (Unit ⊕ CMatKIdx J hr (cmatKSupp E)) * (1 - εc) ^ N₀ ≤
        Bm * (1 - εc) ^ N₀ :=
      mul_le_mul_of_nonneg_right (hcon _).1 (pow_nonneg (by linarith) _)
    simp only [hAw]
    linarith
  · intro c hcb
    have hlamj : 1 / (4 * ((A₀ * len : ℕ) : ℝ)) * (W' : ℕ) ≤ (Sc c).card := by
      have h1 := hScard c hcb
      have h2 := hlam_d
      have : 1 / (4 * ((A₀ * len : ℕ) : ℝ)) * (W' : ℕ) =
          (1 / (2 * ((A₀ * len : ℕ) : ℝ)) * (W' : ℕ)) / 2 := by ring
      rw [this]; linarith
    have hgapj : ∀ i j : Fin (Sc c).card, i < j → ec c i + Gj ≤ ec c j :=
      ccubeL_gap_mono (G := len) (G' := Gj) (by omega) (f c) (f c).strictMono (ec c)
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
  have hBd : (μ Bad).toReal ≤ (J + 1) * (r * (max Cdom 0 * max (Cd * ((β : ℝ) ^ W') ^ (-cd)) 0 +
      max (C₁ * Q ^ (-1 : ℝ)) 0)) := ENNReal.toReal_le_of_le_ofReal (by positivity) hBadm
  set X : ℝ := Q ^ (-c) with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hmono : ∀ x : ℝ, c ≤ x → Q ^ (-x) ≤ X := fun x hx => ccube_rpow_neg_mono hQ1 hx
  have hexp : (1 - εc) ^ N₀ ≤ Real.exp (δj + 2) * X := by
    have h0 := cmatK_pow_exp hεc1 N₀
    have h1 := ccubeL_exp_N₀ (W := W) (A := A₀) (G := len) hδj (t := εc / 2) (by positivity)
      (by linarith) hAG0
    rw [ccubeL_exp_rpow hβ] at h1
    refine h0.trans (h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
    refine hmono _ ?_
    simpa [hce] using hcce
  have hW'r : ∀ x : ℝ, ((β : ℝ) ^ W') ^ (-x) = Q ^ (-x) * ((β : ℝ) ^ w₀) ^ x :=
    fun x => ccubeL_rpow_shift hβ0 hw₀W x
  have hpw : ∀ x : ℝ, 0 ≤ ((β : ℝ) ^ w₀) ^ x := fun x => Real.rpow_nonneg (by positivity) _
  have hAX : Aw ≤ (Bm * Real.exp (δj + 2) + Nι * (max Cr 0 + 2 * max Ch 0)) * X := by
    have h3 : Bm * (1 - εc) ^ N₀ ≤ Bm * (Real.exp (δj + 2) * X) :=
      mul_le_mul_of_nonneg_left hexp hBm0
    have h4 : max Cr 0 * Q ^ (-cr) ≤ max Cr 0 * X :=
      mul_le_mul_of_nonneg_left (hmono cr hccr) (le_max_right _ _)
    have h5 : max Ch 0 * Q ^ (-ch) ≤ max Ch 0 * X :=
      mul_le_mul_of_nonneg_left (hmono ch hcch) (le_max_right _ _)
    have h6 : Nι * (max Cr 0 * Q ^ (-cr) + 2 * (max Ch 0 * Q ^ (-ch))) ≤
        Nι * (max Cr 0 * X + 2 * (max Ch 0 * X)) :=
      mul_le_mul_of_nonneg_left (by linarith) hNι0
    calc Aw ≤ Bm * (Real.exp (δj + 2) * X) + Nι * (max Cr 0 * X + 2 * (max Ch 0 * X)) :=
          add_le_add h3 h6
      _ = _ := by ring
  have hBX : Bw ≤ max Cj 0 * ((β : ℝ) ^ w₀) ^ cj * X := by
    simp only [hBw]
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
  have hJ1 : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
  calc _ ≤ (Aw + Bw) * (μ Set.univ).toReal + (μ Bad).toReal := hint
    _ ≤ (Aw + Bw) * Mp + (J + 1) * (r * (max Cdom 0 * max (Cd * ((β : ℝ) ^ W') ^ (-cd)) 0 +
          max (C₁ * Q ^ (-1 : ℝ)) 0)) :=
        add_le_add (mul_le_mul_of_nonneg_left hMu (by linarith)) hBd
    _ ≤ ((Bm * Real.exp (δj + 2) + Nι * (max Cr 0 + 2 * max Ch 0)) * X +
          max Cj 0 * ((β : ℝ) ^ w₀) ^ cj * X) * Mp +
        (J + 1) * (r * (max Cdom 0 * (max Cd 0 * ((β : ℝ) ^ w₀) ^ cd * X) + max C₁ 0 * X)) :=
        add_le_add (mul_le_mul_of_nonneg_right (add_le_add hAX hBX) (le_max_right _ _))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hCdX (le_max_right _ _)) hC₁X) hr') hJ1)
    _ = C * X := by simp only [hCdef]; ring

end GelfondSarnak.PisotNumeration
