import GelfondSarnak.PisotNumeration.CUpTLeafCube
import GelfondSarnak.PisotNumeration.CUpLeafLinear

/-!
# The cancellation at one leaf of a leaf system

Paper: c:upper-tree, c:leaf-linearization and "Cancellation and marginal laws". The
hypotheses of a leaf system: the leaf claims at the shifted points (inherited from the tree),
the returns of the leaf laws, the grid functions and the margins. Under them the factors of the
labels of leaf `e` are removed by `a_e` shifted Cauchy–Schwarz steps.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

namespace CUpTLeaf

variable {ι : Type} [Fintype ι] {nS : ℕ} (L : CUpTLeaf ι nS) (d₀ : ℕ)
variable {ng d : ℕ} (Dt : CUpTData ι ng nS d) (Fl : Fin ng → Fin nS → ℝ → ℂ)

/-- Paper: c:upper-tree, the hypotheses of the leaf iteration for a leaf system. -/
structure Hyp (s : ℕ) (R : ι → ℕ) (σ : Fin L.K → ι → ℝ) (δ : Fin L.K → ℝ) (errL : ℝ) :
    Prop where
  hT : 0 < Dt.T
  hs : 1 ≤ s
  htw : Dt.tw.totalDegree ≤ d₀
  hP : ∀ i j, (Dt.P i j).natDegree ≤ s
  hgrid : ∀ b j, CUpGridFunction d (R b) (Dt.f b j)
  hunit : ∀ b j y, ‖Dt.f b j y‖ = 1
  hR : ∀ b, 4 ≤ R b
  hr : ∀ e, 0 < L.r e
  hBl : ∀ e, 0 < L.Bl e
  hRL : ∀ e b, R b ^ 6 * (L.r e * L.Bl e) ≤ L.Y e
  hmargin : ∀ e : Fin L.K, 1 + ((L.na d₀ e : ℝ) + 1) * ((L.r e * L.Bl e : ℕ) : ℝ) ≤ L.Y e
  hshift : ∀ e : Fin L.K, L.r e * L.na d₀ e * L.Bl e ≤ L.Y e
  hδ : ∀ e, 0 ≤ δ e
  hδR : ∀ e b, (s : ℝ) * δ e * (3 * (L.Y e : ℝ)) ^ s ≤ 1 / (R b : ℝ) ^ 10
  hσ : ∀ e b, 1 / (R b : ℝ) ≤ σ e b
  hσ1 : ∀ e b, σ e b ≤ 1
  hlin : ∀ (e : Fin L.K) (b : ι), L.leafOf b = e → ∀ (j : Fin nS) (ι0 : L.Int),
    L.intLaw.weight ι0 ≠ 0 → ∀ u : Fin L.K → ℤ, u e = 0 → (∀ e', |u e'| ≤ 2 * (L.Y e' : ℤ)) →
    ∀ t : ℤ, 1 ≤ t → t ≤ Dt.T → ∀ i, 2 ≤ i → i ≤ s → ∀ m,
      circleNorm ((L.S ι0 e : ℝ) ^ i * (Polynomial.hasseDeriv i (Dt.P (Dt.grp b) j)).eval
        (((L.Xint ι0 + ∑ e', L.S ι0 e' * u e' : ℤ) : ℝ) + (Dt.dst : ℝ) * t) * Dt.v b m) ≤ δ e
  hret : ∀ (e : Fin L.K) (b : ι), L.leafOf b = e → ∀ (j : Fin nS) (ι0 : L.Int),
    L.intLaw.weight ι0 ≠ 0 → ∀ (z : ℤ) (p p' : Fin (L.Bl e)),
    (L.lawOf e b j ι0 z).weight p ≠ 0 → (L.lawOf e b j ι0 z).weight p' ≠ 0 →
    ∀ yv : Fin L.K → ℤ, (∀ e', 1 ≤ yv e' ∧ yv e' ≤ L.Y e') →
    ∀ t : ℤ, 1 ≤ t → t ≤ Dt.T → ∀ m,
      circleNorm (((L.r e : ℝ) * ((p.val : ℝ) - p'.val)) * ((L.S ι0 e : ℝ) *
        (Polynomial.hasseDeriv 1 (Dt.P (Dt.grp b) j)).eval
          (((z + ∑ e' ∈ Finset.univ.filter (fun e' : Fin L.K => e.val < e'.val),
            L.S ι0 e' * yv e' : ℤ) : ℝ) + (Dt.dst : ℝ) * t) * Dt.v b m)) ≤ σ e b / R b
  herr : ∀ e : Fin L.K, ((2 : ℝ) ^ L.off d₀ e * nS) * ∑ b, (2 : ℝ) ^ (L.na d₀ e - 1) *
      (2 * (d * (80 * ((s : ℝ) + 1) * σ e b))) +
      vdError (L.na d₀ e) (L.r e * L.Bl e) (L.Y e) ≤ errL

theorem yvals_mem (ω : L.LeafV) (e : Fin L.K) : 1 ≤ L.yvals ω e ∧ L.yvals ω e ≤ L.Y e := by
  unfold yvals; have := (ω e).isLt; constructor <;> omega

theorem map_support {α β : Type*} [Fintype α] [Fintype β] (μ : FiniteLaw α) (g : α → β) (x : β)
    (h : (μ.map g).weight x ≠ 0) : ∃ a, μ.weight a ≠ 0 ∧ g a = x := by
  unfold FiniteLaw.map at h
  simp only at h
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hga : g a = x
  · exact ⟨a, by simpa [hga] using ha, hga⟩
  · simp [hga] at ha

theorem fac_grid {R : ι → ℕ} (hgrid : ∀ b j, CUpGridFunction d (R b) (Dt.f b j))
    (e : Fin L.K) (i : L.Fac d₀ e) : CUpGridFunction d (R i.1) (L.fac d₀ Dt e i) := by
  intro y y' h
  unfold fac
  rw [hgrid i.1 i.2.1 y y' h]

variable {s : ℕ} {R : ι → ℕ} {σ : Fin L.K → ι → ℝ} {δ : Fin L.K → ℝ} {errL : ℝ}

/-- Paper: c:upper-tree, cancellation at leaf `e`: the factors of the labels of leaf `e` are
removed by the `a_e` directions of leaf `e`; the result is the next stage, averaged over the
block law and the value of leaf `e`. -/
theorem elim_leaf (H : L.Hyp d₀ Dt s R σ δ errL) (hFl : ∀ i j y, ‖Fl i j y‖ ≤ 1)
    (e : Fin L.K) (ι0 : L.Int) (hι0 : L.intLaw.weight ι0 ≠ 0) (ω : L.LeafV)
    (pre : List (Fin L.B × Fin L.B)) (hlen : pre.length = L.off d₀ e) (hadm : L.Adm d₀ pre) :
    ‖L.leafLaw.complex (fun ω' => L.V d₀ Dt Fl e.val ι0 (L.mergeL e.val ω ω') pre)‖ ^
      (2 ^ L.na d₀ e) ≤
      (L.blockLaw d₀ e ι0 ω pre).real (fun v => (FiniteLaw.uniform (Fin (L.Y e))).real (fun n =>
        ‖L.leafLaw.complex (fun ω'' => L.V d₀ Dt Fl (e.val + 1) ι0
          (L.mergeL (e.val + 1) (Function.update ω e n) ω'') (pre ++ L.newPairs d₀ e v))‖)) +
        errL := by
  letI : Nonempty (Fin Dt.T) := ⟨⟨0, H.hT⟩⟩
  rw [L.stage_rearrange d₀ Dt Fl H.hT e ι0 ω pre]
  let yv : L.LeafV × Fin Dt.T → Fin L.K → ℤ := fun q => L.yvals (L.mergeL e.val ω q.1)
  let zq : L.Fac d₀ e → L.LeafV × Fin Dt.T → ℝ := fun i q =>
    ((L.vert d₀ e ι0 ω pre q.1 0 i.2.2 : ℤ) : ℝ) + Dt.dst * (((q.2.val : ℤ) + 1 : ℤ) : ℝ)
  let cc : L.Fac d₀ e → L.LeafV × Fin Dt.T → Fin d → ℝ := fun i q m =>
    (Dt.P (Dt.grp i.1) i.2.1).eval (zq i q) * Dt.v i.1 m
  let vv : L.Fac d₀ e → L.LeafV × Fin Dt.T → Fin d → ℝ := fun i q m =>
    (L.S ι0 e : ℝ) * (Polynomial.hasseDeriv 1 (Dt.P (Dt.grp i.1) i.2.1)).eval (zq i q) *
      Dt.v i.1 m
  have hvert : ∀ (i : L.Fac d₀ e) q (y : ℤ), ((L.vert d₀ e ι0 ω pre q.1 y i.2.2 : ℤ) : ℝ) +
      Dt.dst * (((q.2.val : ℤ) + 1 : ℤ) : ℝ) = zq i q + (L.S ι0 e : ℝ) * y := by
    intro i q y
    simp only [zq]
    unfold vert
    rw [L.pt_update d₀ e]
    push_cast; ring
  have hY3 : (1 : ℝ) ≤ 3 * (L.Y e : ℝ) := by
    have : (1 : ℝ) ≤ L.Y e := by exact_mod_cast L.hY e
    linarith
  have hclaim : ∀ i ∈ L.assigned d₀ e, ∀ q, ∀ i', 2 ≤ i' → i' ≤ s → ∀ m,
      circleNorm ((L.S ι0 e : ℝ) ^ i' *
        (Polynomial.hasseDeriv i' (Dt.P (Dt.grp i.1) i.2.1)).eval (zq i q) * Dt.v i.1 m) ≤
        δ e := by
    intro i hi q i' h2 hs' m
    have hb : L.leafOf i.1 = e := (Finset.mem_filter.mp hi).2
    let u : Fin L.K → ℤ := fun e' =>
      Function.update (yv q) e 0 e' + L.ptShift d₀ e pre i.2.2 e'
    have hu0 : u e = 0 := by simp [u, L.ptShift_of_le d₀ e.val pre _ e le_rfl]
    have hub : ∀ e', |u e'| ≤ 2 * (L.Y e' : ℤ) := by
      intro e'
      have h1 : |Function.update (yv q) e 0 e'| ≤ L.Y e' := by
        by_cases he : e' = e
        · subst he; simp
        · rw [Function.update_of_ne he]
          have := L.yvals_mem (L.mergeL e.val ω q.1) e'
          rw [abs_le]; constructor <;> simp only [yv] <;> omega
      have h2 := L.ptShift_abs_le d₀ e.val pre hadm i.2.2 e'
      have h3 : ((L.r e' * L.na d₀ e' * L.Bl e' : ℕ) : ℤ) ≤ L.Y e' := by
        exact_mod_cast H.hshift e'
      push_cast at h3
      calc |u e'| ≤ |Function.update (yv q) e 0 e'| + |L.ptShift d₀ e pre i.2.2 e'| :=
            abs_add_le _ _
        _ ≤ _ := by linarith
    have ht := q.2.isLt
    exact H.hlin e i.1 hb i.2.1 ι0 hι0 u hu0 hub ((q.2.val : ℤ) + 1) (by omega)
      (by omega) i' h2 hs' m
  have hE : ∀ (i : L.Fac d₀ e) (q : L.LeafV × Fin Dt.T), ∃ E : Fin d → Polynomial ℝ,
      (∀ m, (E m).natDegree ≤ s) ∧ (i ∈ L.assigned d₀ e →
        (∀ m (y : ℝ), |y| ≤ 3 * (L.Y e : ℝ) → |(E m).eval y| ≤ s * δ e * (3 * (L.Y e : ℝ)) ^ s) ∧
        ∀ y : ℤ, ∃ n : Fin d → ℤ, ∀ m, L.phase d₀ Dt e ι0 ω pre i q y m =
          cc i q m + vv i q m * (y : ℝ) + (E m).eval (y : ℝ) + n m) := by
    intro i q
    by_cases hi : i ∈ L.assigned d₀ e
    · obtain ⟨E, h1, h2, h3⟩ := cup_leaf_linearization H.hs (Dt.P (Dt.grp i.1) i.2.1)
        (H.hP _ _) (Dt.v i.1) (zq i q) (L.S ι0 e) (δ e) (L.Y e) hY3 (H.hδ e) (hclaim i hi q)
      refine ⟨E, h1, fun _ => ⟨h2, fun y => ?_⟩⟩
      obtain ⟨n, hn⟩ := h3 y
      refine ⟨n, fun m => ?_⟩
      unfold phase
      rw [hvert, hn m]
      simp only [vv, cc]
      ring
    · exact ⟨0, fun m => by simp, fun h => absurd h hi⟩
  choose g hg1 hg2 using hE
  have hunit' : ∀ b j y, ‖Dt.f b j y‖ ≤ 1 := fun b j y => (H.hunit b j y).le
  have hmain := cupT_block_elimination (Ω := L.LeafV × Fin Dt.T) (κ := L.Fac d₀ e) (d := d)
    (a := L.na d₀ e) (B := L.r e * L.Bl e) (L := L.Y e) (s := s) (cupTA_pos _ _ _) (L.hY e)
    (Nat.mul_pos (H.hr e) (H.hBl e)) (fun i => R i.1) (fun i => H.hR i.1)
    (fun i => H.hRL e i.1) H.hs (L.leafLaw.prod (FiniteLaw.uniform (Fin Dt.T)))
    (fun j => (L.lawAt d₀ e ι0 (L.yvals ω) pre j).map (L.mulr e (H.hr e))) 1
    (by have := H.hmargin e; simpa using this) (L.assigned d₀ e) (L.Rt d₀ Dt Fl e ι0 ω pre)
    (fun q y => norm_cubeConj_le _ (fun σ' => L.norm_G_le Dt Fl hunit' hFl _ _ _))
    (L.fac d₀ Dt e) (fun i _ => L.fac_grid d₀ Dt H.hgrid e i)
    (fun i _ y => by unfold fac; rw [norm_cupConj, H.hunit]) (L.phase d₀ Dt e ι0 ω pre) cc vv g
    (fun i _ q m => hg1 i q m) (fun i hi q y _ => (hg2 i q hi).2 y)
    (fun i hi q m y hy => ((hg2 i q hi).1 m y hy).trans (H.hδR e i.1))
    (fun i => σ e i.1) (fun i => H.hσ e i.1) (fun i => H.hσ1 e i.1)
    (fun i => cupTDirEquiv ι nS (L.off d₀ e) d₀ (Sum.inl i)) (by
      intro w hw i hi q m
      set k := cupTDirEquiv ι nS (L.off d₀ e) d₀ (Sum.inl i)
      obtain ⟨p, hp, hpw⟩ := map_support _ _ _ (hw k).1
      obtain ⟨p', hp', hpw'⟩ := map_support _ _ _ (hw k).2
      rw [L.lawAt_inl d₀] at hp hp'
      have hwk : w k = (L.mulr e (H.hr e) p, L.mulr e (H.hr e) p') := Prod.ext hpw.symm hpw'.symm
      show circleNorm (((drawDifference (w k)) : ℝ) * vv i q m) ≤ σ e i.1 / R i.1
      rw [hwk, drawDifference_mulr]
      have hb : L.leafOf i.1 = e := (Finset.mem_filter.mp hi).2
      have ht := q.2.isLt
      have h := H.hret e i.1 hb i.2.1 ι0 hι0 _ p p' hp hp' (yv q)
        (fun e' => L.yvals_mem _ e') ((q.2.val : ℤ) + 1) (by omega) (by omega) m
      have hz : L.vert d₀ e ι0 ω pre q.1 0 i.2.2 = L.zc d₀ e ι0 (L.yvals ω) pre i.2.2 +
          ∑ e' ∈ Finset.univ.filter (fun e' : Fin L.K => e.val < e'.val),
            L.S ι0 e' * yv q e' := by
        unfold vert; rw [L.pt_zero_eq d₀ e, zc_merge]
      calc circleNorm (((((L.r e : ℤ) * ((p.val : ℤ) - p'.val)) : ℤ) : ℝ) * vv i q m)
          = circleNorm (((L.r e : ℝ) * ((p.val : ℝ) - p'.val)) * ((L.S ι0 e : ℝ) *
            (Polynomial.hasseDeriv 1 (Dt.P (Dt.grp i.1) i.2.1)).eval
              (((L.zc d₀ e ι0 (L.yvals ω) pre i.2.2 + ∑ e' ∈ Finset.univ.filter
                (fun e' : Fin L.K => e.val < e'.val), L.S ι0 e' * yv q e' : ℤ) : ℝ) +
                (Dt.dst : ℝ) * (((q.2.val : ℤ) + 1 : ℤ) : ℝ)) * Dt.v i.1 m)) := by
            simp only [vv, zq, hz]
            push_cast; ring_nf
        _ ≤ _ := h)
  refine hmain.trans ?_
  rw [cupT_independent_pairs_map]
  have hX : (FiniteLaw.independent (fun j => (L.lawAt d₀ e ι0 (L.yvals ω) pre j).prod
      (L.lawAt d₀ e ι0 (L.yvals ω) pre j))).real (fun v =>
        (FiniteLaw.uniform (Fin (L.Y e))).real (fun n => ‖(L.leafLaw.prod
          (FiniteLaw.uniform (Fin Dt.T))).complex (fun q => complexCube (L.Rt d₀ Dt Fl e ι0 ω pre q)
          (fun j => drawDifference (L.mulr e (H.hr e) (v j).1, L.mulr e (H.hr e) (v j).2))
          (1 + n.val))‖)) =
      (L.blockLaw d₀ e ι0 ω pre).real (fun v => (FiniteLaw.uniform (Fin (L.Y e))).real (fun n =>
        ‖L.leafLaw.complex (fun ω'' => L.V d₀ Dt Fl (e.val + 1) ι0
          (L.mergeL (e.val + 1) (Function.update ω e n) ω'') (pre ++ L.newPairs d₀ e v))‖)) := by
    unfold blockLaw
    congr 1; funext v; congr 1; funext n
    rw [← L.cube_next d₀ Dt Fl H.hT e ι0 ω pre hlen v n]
    have hfun : (fun j => drawDifference (L.mulr e (H.hr e) (v j).1, L.mulr e (H.hr e) (v j).2)) =
        (fun j : Fin (L.na d₀ e) => (L.r e : ℤ) * cupTPd (L.newPairs d₀ e v) j.val) := by
      funext j; rw [drawDifference_mulr, cupTPd_newPairs]
    rw [hfun]
  rw [hX]
  have hc : ∀ b, 0 ≤ (2 : ℝ) ^ (L.na d₀ e - 1) * (2 * (d * (80 * ((s : ℝ) + 1) * σ e b))) := by
    intro b
    have : 0 ≤ σ e b := le_trans (by positivity) (H.hσ e b)
    positivity
  have hS : ∑ i ∈ L.assigned d₀ e, (2 : ℝ) ^ (L.na d₀ e - 1) *
      (2 * (d * (80 * ((s : ℝ) + 1) * σ e i.1))) ≤ ((2 : ℝ) ^ L.off d₀ e * nS) *
      ∑ b, (2 : ℝ) ^ (L.na d₀ e - 1) * (2 * (d * (80 * ((s : ℝ) + 1) * σ e b))) := by
    calc _ ≤ ∑ i : L.Fac d₀ e, (2 : ℝ) ^ (L.na d₀ e - 1) *
          (2 * (d * (80 * ((s : ℝ) + 1) * σ e i.1))) :=
          Finset.sum_le_univ_sum_of_nonneg (fun i => hc i.1)
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_pi, Fintype.card_bool, Finset.prod_const, nsmul_eq_mul]
        push_cast
        ring
  linarith [H.herr e]

end CUpTLeaf

end GelfondSarnak.PisotNumeration
