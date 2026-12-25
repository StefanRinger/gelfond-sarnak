import GelfondSarnak.PisotNumeration.CUpUChoice

/-!
# The returns and the inherited leading condition along the tree

Paper: c:upper-tree, c:inherited-leading and c:adaptive-return. For all large `N` the
returns of `cup_root_return` / `cup_nonroot_step` hold simultaneously at every node of the
fixed tree; then every chosen step satisfies c:inherited-leading at the scale of its node, is
divisible by `R₀`, and reads only the internal variables created before its parent.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets Filter
open scoped BigOperators
open Classical

namespace CUpUPar

variable (p : CUpUPar) (dstar : ℕ) (τL : Fin p.K → ℝ)

/-- The leaf scales are positive and small against the parent scale. -/
def LeafScaleOK : Prop :=
  ∀ e : Fin p.K, 0 < τL e ∧
    τL e ≤ p.lam / 2 ^ p.s * p.nuI (p.par (p.leafNode e)) / 1000000

theorem tau_ok (hτ : p.LeafScaleOK τL) (i : Fin p.n) :
    0 < p.tau τL i ∧ p.tau τL i ≤ p.lam / 2 ^ p.s * p.nuI (p.par i) / 1000000 := by
  unfold tau
  split_ifs with h
  · refine ⟨p.nuI_pos _, ?_⟩
    have h1 := p.nuI_child i
    have h2 := p.kappa_le_kappa'
    have h3 := (p.nuI_pos (p.par i)).le
    have : p.fixed.kappa * p.nuI (p.par i) ≤ p.lam / 2 ^ p.s * p.nuI (p.par i) :=
      mul_le_mul_of_nonneg_right h2 h3
    linarith
  · have hi : p.leafNode ⟨i.val - p.P, by have := i.isLt; have := p.n_eq; omega⟩ = i :=
      Fin.ext (by simp only [leafNode]; omega)
    have := hτ ⟨i.val - p.P, by have := i.isLt; have := p.n_eq; omega⟩
    rw [hi] at this
    exact this

/-- The analytic returns at every node of the tree, at the scale `N`. -/
def ReturnsAt (N : ℝ) : Prop :=
  ∀ i : Fin p.n,
    (p.par i = 0 → ∀ (R₀ : ℕ) (Ci : ℝ) (w : Fin p.d → ℝ) (αC : Fin dstar → ℝ),
      CUpRootTest p.s R₀ N p.υ (fun m => Ci * w m) αC →
        ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ N ∧
          CUpAdaptiveReturn p.s w (fun _ : Fin 1 => (R₀ : ℝ) ^ p.s * Ci) N
            (nodeGamma (p.lam / 2 ^ p.s) 1 p.d p.s) l ∧
          CUpInheritedLeading p.d p.s N (p.tau τL i) αC ((R₀ : ℤ) * l)) ∧
    (∀ u : Fin p.P, p.par i = u.val + 1 →
      ∀ (c : Fin (CUpUDat.cnt u) → ℝ) (αC : Fin dstar → ℝ) (Du : ℤ),
        CUpInheritedLeading p.d p.s N (p.nuI (u.val + 1)) αC Du →
          ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ N ^ p.nuI (u.val + 1) ∧
            (∀ j, circleNorm (c j * (l : ℝ) ^ CUpUDat.ordR u) ≤
              N ^ (-nodeGamma (p.lam / 2 ^ p.s) (p.nuI (u.val + 1)) (CUpUDat.cnt u)
                (CUpUDat.ordR u))) ∧
            CUpInheritedLeading p.d p.s N (p.tau τL i) αC (Du * l))

/-- Paper: c:adaptive-return. The returns hold at every node for all large `N`. -/
theorem eventually_returnsAt (hdstar : dstar ≤ p.d) (hτ : p.LeafScaleOK τL) :
    ∀ᶠ N : ℝ in atTop, p.ReturnsAt dstar τL N := by
  unfold ReturnsAt
  rw [Filter.eventually_all]
  intro i
  obtain ⟨hτ0, hτs⟩ := p.tau_ok τL hτ i
  refine Filter.Eventually.and ?_ ?_
  · by_cases hp : p.par i = 0
    · have hτs' : p.tau τL i ≤ p.lam / 2 ^ p.s / 1000000 := by
        rw [hp, nuI_zero, mul_one] at hτs; exact hτs
      filter_upwards [cup_root_return (dstar := dstar) p.hs p.hd hdstar p.lam_pos p.hυ
        p.lam_s_le p.hυ1 hτ0 hτs'] with N hN
      intro _ R₀ Ci w αC hroot
      exact hN R₀ Ci w αC hroot
    · exact Filter.Eventually.of_forall (fun N h => (hp h).elim)
  · rw [Filter.eventually_all]
    intro u
    by_cases hp : p.par i = u.val + 1
    · have hord := p.recd_order u
      have hτs' : p.tau τL i ≤ p.lam / 2 ^ p.s * p.nuI (u.val + 1) / 1000000 := by
        rw [hp] at hτs; exact hτs
      filter_upwards [cup_nonroot_step (dstar := dstar) p.hs hord.1 hord.2 p.hd hdstar p.lam_pos
        p.lam_s_le' (p.nuI_pos (u.val + 1)) hτ0 hτs' (CUpUDat.cnt u)] with N hN
      intro _ c αC Du hinh
      exact hN c αC Du hinh
    · exact Filter.Eventually.of_forall (fun N h => (hp h).elim)

end CUpUPar

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ)

/-- The root tests of the datum at the scale `N`. -/
def RootTests : Prop :=
  ∀ b, CUpRootTest p.s D.R₀ D.N p.υ (fun m => D.Cl (D.grp b) * D.v b m) D.αC

theorem lroot_spec (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests) (i : Fin p.n)
    (hp : p.par i = 0) : D.SpecRoot τL i (D.lroot τL i) := by
  have hex : ∃ l, D.SpecRoot τL i l :=
    (hR i).1 hp D.R₀ (D.Cl (D.grp (D.rep i))) (D.v (D.rep i)) D.αC (hroot (D.rep i))
  unfold lroot
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem lnon_spec (hR : p.ReturnsAt dstar τL D.N) (i : Fin p.n) (u : Fin p.P)
    (hp : p.par i = u.val + 1) (A : ℤ) (zp : ℝ) (steps : Fin (1 + p.pend u) → ℝ)
    (hA : CUpInheritedLeading p.d p.s D.N (p.nuI (u.val + 1)) D.αC A) :
    D.SpecNon τL i u A zp steps (D.lnon τL i u A zp steps) := by
  have hex : ∃ l, D.SpecNon τL i u A zp steps l :=
    (hR i).2 u hp (D.coefs i u A zp steps) D.αC A hA
  unfold lnon
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem tau_recNode (u : Fin p.P) : p.tau τL (p.recNode u) = p.nuI (u.val + 1) := by
  unfold CUpUPar.tau
  rw [dif_pos (by simp [CUpUPar.recNode])]
  rfl

/-- Paper: c:inherited-leading. Every chosen step satisfies the inherited leading condition
at the scale of its node. -/
theorem Dn_inherited (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests) (ι0 : D.IntV) :
    ∀ i : Fin p.n, CUpInheritedLeading p.d p.s D.N (p.tau τL i) D.αC (D.Dn τL ι0 i) := by
  have key : ∀ k : ℕ, ∀ i : Fin p.n, i.val = k →
      CUpInheritedLeading p.d p.s D.N (p.tau τL i) D.αC (D.Dn τL ι0 i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      by_cases hp : p.par i = 0
      · rw [D.Dn_root τL ι0 i hp]
        exact (D.lroot_spec τL hR hroot i hp).2.2.2
      · obtain ⟨u, hu, -⟩ := p.parent_record i hp
        have hu' : p.par i = u.val + 1 := hu.symm
        have hlt : u.val < k := by have := p.par_le i; omega
        have hA := ih u.val hlt (p.recNode u) rfl
        rw [tau_recNode τL u] at hA
        rw [D.Dn_child τL ι0 i u hu']
        exact (D.lnon_spec τL hR i u hu' _ _ _ hA).2.2.2
  exact fun i => key i.val i rfl

/-- Paper: c:upper-tree. Every step is divisible by `R₀`. -/
theorem Dn_dvd (ι0 : D.IntV) : ∀ i : Fin p.n, (D.R₀ : ℤ) ∣ D.Dn τL ι0 i := by
  have key : ∀ k : ℕ, ∀ i : Fin p.n, i.val = k → (D.R₀ : ℤ) ∣ D.Dn τL ι0 i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      by_cases hp : p.par i = 0
      · rw [D.Dn_root τL ι0 i hp]; exact dvd_mul_right _ _
      · obtain ⟨u, hu, -⟩ := p.parent_record i hp
        have hlt : u.val < k := by have := p.par_le i; omega
        rw [D.Dn_child τL ι0 i u hu.symm]
        exact dvd_mul_of_dvd_left (ih u.val hlt (p.recNode u) rfl) _
  exact fun i => key i.val i rfl

theorem stepN_eq_Dn (ι0 : D.IntV) (j : ℕ) (hj : j < p.n) :
    D.stepN τL ι0 j = D.Dn τL ι0 ⟨j, hj⟩ := rfl

/-- Paper: c:upper-tree, "using only the data and `x_z`, `z ∈ B_u`". A step reads only the
internal variables created before its parent. -/
theorem Dn_causal (ι0 ι0' : D.IntV) :
    ∀ i : Fin p.n, (∀ c : Fin (p.P + 1), c.val < p.par i → ι0 c = ι0' c) →
      D.Dn τL ι0 i = D.Dn τL ι0' i := by
  have key : ∀ k : ℕ, ∀ i : Fin p.n, i.val = k →
      (∀ c : Fin (p.P + 1), c.val < p.par i → ι0 c = ι0' c) →
      D.Dn τL ι0 i = D.Dn τL ι0' i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik hag
      by_cases hp : p.par i = 0
      · rw [D.Dn_root τL ι0 i hp, D.Dn_root τL ι0' i hp]
      · obtain ⟨u, hu, -⟩ := p.parent_record i hp
        have hu' : p.par i = u.val + 1 := hu.symm
        have hafter := p.child_after u i hu'
        have hlt : u.val < k := by have := p.par_le i; omega
        have hDu : D.Dn τL ι0 (p.recNode u) = D.Dn τL ι0' (p.recNode u) := by
          apply ih u.val hlt _ rfl
          intro c hc
          apply hag
          have : p.par (p.recNode u) ≤ u.val := p.par_le (p.recNode u)
          omega
        have hxv : ∀ c, c < p.par i → D.xv ι0 c = D.xv ι0' c := by
          intro c hc
          unfold xv
          split_ifs with h
          · rw [hag ⟨c, h⟩ hc]
          · rfl
        have hzp : D.zpt (D.stepN τL ι0) ι0 u = D.zpt (D.stepN τL ι0') ι0' u := by
          unfold zpt
          rw [hxv 0 (by omega)]
          congr 1
          apply Finset.sum_congr rfl
          intro m _
          have hm := m.isLt
          have hmn : m.val < p.n := by have := u.isLt; have := p.P_le_n; omega
          rw [stepN_eq_Dn _ _ _ _ hmn, stepN_eq_Dn _ _ _ _ hmn, hxv (m.val + 1) (by omega)]
          congr 2
          apply ih m.val (by omega) _ rfl
          intro c hc
          apply hag
          have := p.par_le ⟨m.val, hmn⟩
          simp only at this
          omega
        have hst : D.stepsAt (D.stepN τL ι0) u = D.stepsAt (D.stepN τL ι0') u := by
          funext q
          unfold stepsAt
          split_ifs with hq
          · rfl
          · have hwn : u.val + q.val < p.n := by have := q.isLt; omega
            rw [stepN_eq_Dn _ _ _ _ hwn, stepN_eq_Dn _ _ _ _ hwn]
            congr 1
            apply ih (u.val + q.val) (by have := q.isLt; omega) _ rfl
            intro c hc
            apply hag
            have hfr := ((p.frontier u).2.2.2 ⟨u.val + q.val, hwn⟩).2
              (by simp only; have := q.isLt; omega)
            omega
        rw [D.Dn_child τL ι0 i u hu', D.Dn_child τL ι0' i u hu', hDu, hzp, hst]
  exact fun i => key i.val i rfl

end CUpUDat

end GelfondSarnak.PisotNumeration
