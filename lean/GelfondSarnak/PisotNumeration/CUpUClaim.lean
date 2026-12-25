import GelfondSarnak.PisotNumeration.CUpUNew

/-!
# The claims along the tree of c:upper-tree

Paper: c:upper-tree, "Induction down a path gives, on an edge of parent order `k`,
`‖q_b(D_v^i Φ_{ι,i}(z(v)))‖ ≤ N^{-γ_u/2}` (`k ≤ i ≤ s`)". The claim is proved for all
internal variables, all leaf values in the robust ranges and all `t ∈ [1, T]`, by induction
over the creation order, with abstract numerical budgets which are verified separately.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets Filter Polynomial
open scoped BigOperators
open Classical

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ)

/-- The claim at a nonroot node. -/
def Claim (Tmax : ℕ) (Ybd : Fin p.K → ℝ) (δ : Fin p.n → ℝ) (i : Fin p.n) : Prop :=
  ∀ (ι0 : D.IntV) (y : Fin p.K → ℤ), (∀ e, |(y e : ℝ)| ≤ Ybd e) →
  ∀ t : ℤ, 1 ≤ t → t ≤ Tmax → ∀ b, D.inBand b i → ∀ j : Fin p.nS, ∀ i' : ℕ,
    (p.nd i).order + 1 ≤ i' → i' ≤ p.s → ∀ m,
      circleNorm ((D.Dn τL ι0 i : ℝ) ^ i' * (hasseDeriv i' (D.P (D.grp b) j)).eval
        ((D.zO τL ι0 y i : ℝ) + D.dst * t) * D.v b m) ≤ δ i

theorem inBand_parent {b : D.ι} {v : Fin p.n} {u : Fin p.P} (hv : p.par v = u.val + 1)
    (hb : D.inBand b v) : D.inBand b (p.recNode u) := by
  obtain ⟨u', hu', -, -, hlo, hhi, hbase⟩ := p.parent_record v (by omega)
  have huu : u' = u := Fin.ext (by omega)
  subst huu
  rw [p.recd_node] at hlo hhi hbase
  exact ⟨hbase ▸ hb.1, lt_of_le_of_lt hlo hb.2.1, hb.2.2.trans hhi⟩

theorem order_child {v : Fin p.n} {u : Fin p.P} (hv : p.par v = u.val + 1) :
    (p.nd v).order + 1 = ordR u ∧ (p.nd (p.recNode u)).order = ordR u := by
  obtain ⟨u', hu', -, hord, -⟩ := p.parent_record v (by omega)
  have huu : u' = u := Fin.ext (by omega)
  subst huu
  have := p.recd_order u'
  refine ⟨by show _ = (p.recd u').node.order; rw [hord]; omega, ?_⟩
  rw [← p.recd_node]

/-- The numerical budgets of the claims. -/
structure ClaimBudget (Tmax : ℕ) (Ybd : Fin p.K → ℝ) (δ : Fin p.n → ℝ) where
  bnd : Fin p.n → ℝ
  hbnd : ∀ (ι0 : D.IntV) (y : Fin p.K → ℤ), (∀ e, |(y e : ℝ)| ≤ Ybd e) →
    ∀ i, |(D.Tv τL ι0 y i : ℝ)| ≤ bnd i
  U : Fin p.P → ℝ
  hU1 : ∀ u, 1 ≤ U u
  hUT : ∀ u, (Tmax : ℝ) ≤ U u
  hUw : ∀ (u : Fin p.P) (q : ℕ) (hq : u.val + q < p.n), 1 ≤ q → bnd ⟨u.val + q, hq⟩ ≤ U u
  T0 : Fin p.P → ℝ
  hT01 : ∀ u, 1 ≤ T0 u
  ht0 : ∀ (ι0 : D.IntV) (y : Fin p.K → ℤ), (∀ e, |(y e : ℝ)| ≤ Ybd e) →
    ∀ (u : Fin p.P) (v : Fin p.n), p.par v = u.val + 1 →
      |((D.inp ι0 y (p.recNode u) + ∑ j ∈ Finset.univ.erase v,
        if p.par j = (p.recNode u).val + 1 then
          D.mult τL ι0 j * D.Tv τL ι0 y j else 0 : ℤ) : ℝ)| ≤ T0 u
  hδ0 : ∀ i, 0 ≤ δ i
  hCA : 0 ≤ D.CA
  hQ : 0 < D.Q
  hroot : ∀ v, p.par v = 0 →
    p.d * (D.CA * D.Q ^ D.C₀ * D.N ^ ((p.nd v).parentGamma / 20)) *
      D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) 1 p.d p.s) ≤ δ v
  hrec : ∀ (v : Fin p.n) (u : Fin p.P), p.par v = u.val + 1 →
    p.d * (D.CA * D.Q ^ D.C₀ * D.N ^ ((p.nd v).parentGamma / 20)) *
        (((1 + p.pend u + (p.s - ordR u)).choose (p.s - ordR u) : ℝ) * U u ^ (p.s - ordR u) *
          D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) (p.nuI (u.val + 1)) (cnt u) (ordR u))) +
      (p.s + 1) * 2 ^ p.s * (D.N ^ p.nuI (u.val + 1)) ^ p.s * T0 u ^ p.s * p.d * 1 *
        δ (p.recNode u) ≤ δ v

/-- Paper: c:upper-tree. The claims hold at every nonroot node. -/
theorem claims (hN : 0 < D.N) (hR : p.ReturnsAt dstar τL D.N) (hroot : D.RootTests)
    (hrep : ∀ i, D.RepOK i (D.rep i))
    (hP : ∀ g j, (D.P g j).natDegree ≤ p.s ∧ (D.P g j).coeff p.s = D.Cl g)
    {Tmax : ℕ} {Ybd : Fin p.K → ℝ} {δ : Fin p.n → ℝ} (B : D.ClaimBudget τL Tmax Ybd δ) :
    ∀ i, D.Claim τL Tmax Ybd δ i := by
  have key : ∀ k : ℕ, ∀ i : Fin p.n, i.val = k → D.Claim τL Tmax Ybd δ i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hvk ι0 y hy t ht1 htT b hb j i' hi'1 hi'2 m
      by_cases hp : p.par v = 0
      · have hord := (p.root_child v hp).2
        have hi's : i' = p.s := by have := p.hs; omega
        subst hi's
        exact (D.root_term τL hR hroot hrep hP ι0 v hp b (D.inBand_hyp hb) j _ m).trans
          (B.hroot v hp)
      · obtain ⟨u, hu, -⟩ := p.parent_record v hp
        have hv : p.par v = u.val + 1 := hu.symm
        obtain ⟨hordv, hordu⟩ := order_child hv
        have hlt : u.val < k := by have := p.par_le v; omega
        have hpar := ih u.val hlt (p.recNode u) rfl ι0 y hy t ht1 htT b (D.inBand_parent hv hb) j
        set l := D.lnonAt τL ι0 v u
        have hinh := D.Dn_inherited τL hR hroot ι0 (p.recNode u)
        rw [tau_recNode τL u] at hinh
        have hspec := D.lnon_spec τL hR v u hv _ (D.zpt (D.stepN τL ι0) ι0 u)
          (D.stepsAt (D.stepN τL ι0) u) hinh
        have hl1 : 1 ≤ l := hspec.1
        have hlN : (l : ℝ) ≤ D.N ^ p.nuI (u.val + 1) := hspec.2.1
        set t0 : ℤ := D.inp ι0 y (p.recNode u) + ∑ j ∈ Finset.univ.erase v,
          if p.par j = (p.recNode u).val + 1 then D.mult τL ι0 j * D.Tv τL ι0 y j else 0
        have hz : ∀ q, |(D.varsAt τL ι0 y u t q : ℝ)| ≤ B.U u := by
          intro q
          unfold varsAt
          split_ifs with hq
          · rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ t by omega))]
            exact (show (t : ℝ) ≤ Tmax by exact_mod_cast htT).trans (B.hUT u)
          · exact (B.hbnd ι0 y hy _).trans (B.hUw u q.val _ (by omega))
        have hnew := D.new_term τL hN hR hroot hrep (fun g j => (hP g j).1) ι0 y t u v hv b
          (D.inBand_hyp hb) j (B.hU1 u) hz
        have hprop := cup_taylor_propagation (k := ordR u) (D.P (D.grp b) j) (hP _ _).1 (D.v b) 1
          (μ := 1) cupU_one_entry ((D.zO τL ι0 y (p.recNode u) : ℝ) + D.dst * t)
          (D.Dn τL ι0 (p.recNode u)) l hl1 t0 (B.ht0 ι0 y hy u v hv) (B.hT01 u)
          (δnew := p.d * (D.CA * D.Q ^ D.C₀ * D.N ^ ((p.nd v).parentGamma / 20)) *
            (((1 + p.pend u + (p.s - ordR u)).choose (p.s - ordR u) : ℝ) * B.U u ^ (p.s - ordR u) *
              D.N ^ (-nodeGamma (p.lam / 2 ^ p.s) (p.nuI (u.val + 1)) (cnt u) (ordR u))))
          (B.hδ0 _) (by have := B.hCA; have := B.hQ; have := B.hU1 u; positivity)
          (fun j' hj' hj's n => by
            have := hpar j' (by rw [hordu]; omega) hj's n
            exact this)
          (fun m' => by rw [cupU_one_mulVec]; exact hnew m')
          i' (by omega) hi'2 m
        rw [cupU_one_mulVec] at hprop
        have hDv : D.Dn τL ι0 v = D.Dn τL ι0 (p.recNode u) * (l : ℤ) := by
          rw [D.Dn_mult τL ι0 (p.recNode u) v hv, D.mult_child τL ι0 v u hv]
        have hzv : (D.zO τL ι0 y v : ℝ) + D.dst * t =
            (D.zO τL ι0 y (p.recNode u) : ℝ) + D.dst * t + (D.Dn τL ι0 (p.recNode u) : ℝ) * t0 := by
          rw [D.zO_child τL ι0 y (p.recNode u) v hv, Int.cast_add, Int.cast_mul]
          ring
        rw [hDv, hzv]
        refine hprop.trans (le_trans ?_ (B.hrec v u hv))
        have hT0 := zero_le_one.trans (B.hT01 u)
        have hδ := B.hδ0 (p.recNode u)
        gcongr
  exact fun i => key i.val i rfl

end CUpUDat

end GelfondSarnak.PisotNumeration
