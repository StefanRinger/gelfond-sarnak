import GelfondSarnak.PisotNumeration.CUpTLeafStage

/-!
# The remaining history expectation and the last stage

Paper: c:upper-tree. The history law of a block of directions is the independent product of
the leaf laws; the remaining history expectation splits accordingly. At the last stage the twist
cancels and the stage integrand is the lower mean.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

namespace CUpTLeaf

variable {ι : Type} [Fintype ι] {nS : ℕ} (L : CUpTLeaf ι nS) (d₀ : ℕ)
variable {ng d : ℕ} (Dt : CUpTData ι ng nS d) (Fl : Fin ng → Fin nS → ℝ → ℂ)

theorem lawAt_congr (e : Fin L.K) (ι0 : L.Int) (yv yv' : Fin L.K → ℤ)
    (pre pre' : List (Fin L.B × Fin L.B))
    (h : ∀ σ, L.zc d₀ e ι0 yv pre σ = L.zc d₀ e ι0 yv' pre' σ) :
    L.lawAt d₀ e ι0 yv pre = L.lawAt d₀ e ι0 yv' pre' := by
  funext j
  unfold lawAt
  simp only [h]

theorem lawAt_inl (e : Fin L.K) (ι0 : L.Int) (yv : Fin L.K → ℤ)
    (pre : List (Fin L.B × Fin L.B)) (b : ι) (j : Fin nS) (σ : Fin (L.off d₀ e) → Bool) :
    L.lawAt d₀ e ι0 yv pre (cupTDirEquiv ι nS (L.off d₀ e) d₀ (Sum.inl (b, j, σ))) =
      L.lawOf e b j ι0 (L.zc d₀ e ι0 yv pre σ) := by
  unfold lawAt
  rw [Equiv.symm_apply_apply]

theorem histLaw_block_aux (bs : L.Base) (pre' : List (Fin L.B × Fin L.B)) (e E : Fin L.K) (j : ℕ)
    (hj : j < L.na d₀ e) (hlen : pre'.length = L.off d₀ e + j) (hE : E = e)
    (h : L.off d₀ E ≤ pre'.length ∧ pre'.length - L.off d₀ E < L.na d₀ E) :
    (L.lawAt d₀ E bs.1 (L.yvals bs.2) pre' ⟨pre'.length - L.off d₀ E, h.2⟩).map
      (Fin.castLE (L.hBl E)) =
      (L.lawAt d₀ e bs.1 (L.yvals bs.2) pre' ⟨j, hj⟩).map (Fin.castLE (L.hBl e)) := by
  subst hE
  congr 2
  ext; simp; omega

/-- The history law inside the block of leaf `e`. -/
theorem histLaw_block (bs : L.Base) (pre' : List (Fin L.B × Fin L.B)) (e : Fin L.K) (j : ℕ)
    (hj : j < L.na d₀ e) (hlen : pre'.length = L.off d₀ e + j) :
    L.histLaw d₀ bs pre' =
      (L.lawAt d₀ e bs.1 (L.yvals bs.2) pre' ⟨j, hj⟩).map (Fin.castLE (L.hBl e)) := by
  have he : L.leafFin d₀ pre'.length = e := by rw [hlen]; exact L.leafFin_block d₀ e j hj
  have hcond : L.off d₀ (L.leafFin d₀ pre'.length) ≤ pre'.length ∧
      pre'.length - L.off d₀ (L.leafFin d₀ pre'.length) < L.na d₀ (L.leafFin d₀ pre'.length) := by
    rw [he]; omega
  unfold histLaw
  simp only []
  rw [dif_pos hcond]
  exact L.histLaw_block_aux d₀ bs pre' e _ j hj hlen he hcond

/-- Earlier coordinates of a merge. -/
theorem zc_merge (e : Fin L.K) (ι0 : L.Int) (ω ω' : L.LeafV) (pre : List (Fin L.B × Fin L.B))
    (σ : Fin (L.off d₀ e) → Bool) :
    L.zc d₀ e ι0 (L.yvals (L.mergeL e.val ω ω')) pre σ = L.zc d₀ e ι0 (L.yvals ω) pre σ := by
  apply zc_congr_yv
  intro e' he'
  simp [yvals, mergeL, he']

/-- The pairs of a block. -/
def newPairs (e : Fin L.K) (v : Fin (L.na d₀ e) → Fin (L.Bl e) × Fin (L.Bl e)) :
    List (Fin L.B × Fin L.B) :=
  List.ofFn (fun j => (Fin.castLE (L.hBl e) (v j).1, Fin.castLE (L.hBl e) (v j).2))

theorem newPairs_length (e : Fin L.K) (v : Fin (L.na d₀ e) → Fin (L.Bl e) × Fin (L.Bl e)) :
    (L.newPairs d₀ e v).length = L.na d₀ e := by simp [newPairs]

theorem cupTPd_newPairs (e : Fin L.K) (v : Fin (L.na d₀ e) → Fin (L.Bl e) × Fin (L.Bl e))
    (j : Fin (L.na d₀ e)) :
    cupTPd (L.newPairs d₀ e v) j.val = ((v j).1.val : ℤ) - (v j).2.val := by
  unfold newPairs
  rw [cupTPd_ofFn]
  simp

/-- The block law of leaf `e`. -/
def blockLaw (e : Fin L.K) (ι0 : L.Int) (ω : L.LeafV) (pre : List (Fin L.B × Fin L.B)) :
    FiniteLaw (Fin (L.na d₀ e) → Fin (L.Bl e) × Fin (L.Bl e)) :=
  FiniteLaw.independent (fun j => (L.lawAt d₀ e ι0 (L.yvals ω) pre j).prod
    (L.lawAt d₀ e ι0 (L.yvals ω) pre j))

theorem AT_sub (e : Fin L.K) :
    L.AT d₀ - L.off d₀ e.val = L.na d₀ e + (L.AT d₀ - L.off d₀ (e.val + 1)) := by
  have h1 : L.off d₀ (e.val + 1) ≤ L.AT d₀ := cupTOff_mono _ _ (by have := e.isLt; omega)
  have h2 : L.off d₀ (e.val + 1) = L.off d₀ e.val + L.na d₀ e := rfl
  omega

/-- Paper: c:upper-tree, the remaining history expectation splits over the block of leaf
`e` and the value of leaf `e`. -/
theorem W_split (e : Fin L.K) (ι0 : L.Int) (ω : L.LeafV) (pre : List (Fin L.B × Fin L.B))
    (hlen : pre.length = L.off d₀ e) :
    L.W d₀ Dt Fl e.val ι0 ω pre = (L.blockLaw d₀ e ι0 ω pre).real (fun v =>
      (FiniteLaw.uniform (Fin (L.Y e))).real (fun n =>
        L.W d₀ Dt Fl (e.val + 1) ι0 (Function.update ω e n) (pre ++ L.newPairs d₀ e v))) := by
  unfold W
  rw [L.AT_sub d₀ e]
  set M := L.AT d₀ - L.off d₀ (e.val + 1)
  let lam : ℕ → FiniteLaw (Fin L.B) := fun j => if h : j < L.na d₀ e then
    (L.lawAt d₀ e ι0 (L.yvals ω) pre ⟨j, h⟩).map (Fin.castLE (L.hBl e)) else
    FiniteLaw.dirac ⟨0, L.hB⟩
  have hstep : ∀ ω' : L.LeafV, cupSeqMean (L.na d₀ e + M)
      (fun l => L.histLaw d₀ (ι0, L.mergeL e.val ω ω') (pre ++ l))
      (fun l => L.lowerAt d₀ Dt Fl ι0 (L.mergeL e.val ω ω') (pre ++ l)) =
      (L.blockLaw d₀ e ι0 ω pre).real (fun v => cupSeqMean M
        (fun l => L.histLaw d₀ (ι0, L.mergeL e.val ω ω') ((pre ++ L.newPairs d₀ e v) ++ l))
        (fun l => L.lowerAt d₀ Dt Fl ι0 (L.mergeL e.val ω ω') ((pre ++ L.newPairs d₀ e v) ++ l)))
      := by
    intro ω'
    rw [cupSeqMean_add]
    rw [cupSeqMean_block (L.na d₀ e) lam]
    · have hlam : (fun j : Fin (L.na d₀ e) => (lam j).prod (lam j)) = fun j =>
          ((L.lawAt d₀ e ι0 (L.yvals ω) pre j).map (Fin.castLE (L.hBl e))).prod
          ((L.lawAt d₀ e ι0 (L.yvals ω) pre j).map (Fin.castLE (L.hBl e))) := by
        funext j; simp only [lam, dif_pos j.isLt]
      rw [hlam, cupT_independent_pairs_map]
      unfold blockLaw newPairs
      congr 1; funext v
      simp only [List.append_assoc]
    · intro l hl
      rw [L.histLaw_block d₀ _ (pre ++ l) e l.length hl (by simp [hlen])]
      simp only [lam, dif_pos hl]
      congr 1
      rw [L.lawAt_congr d₀ e ι0 _ (L.yvals ω) _ pre (fun σ => by
        rw [zc_append _ _ _ _ _ _ _ (by omega), zc_merge])]
  simp_rw [hstep]
  rw [FiniteLaw.real_commute]
  congr 1; funext v
  unfold leafLaw
  rw [FiniteLaw.independentPi_resample_real _ e, FiniteLaw.real_commute]
  congr 1; funext n
  congr 1; funext ω'
  rw [mergeL_update_right, ← mergeL_succ_update]

/-- The stage integrands are bounded by one. -/
theorem norm_G_le (hunit : ∀ b j y, ‖Dt.f b j y‖ ≤ 1) (hFl : ∀ i j y, ‖Fl i j y‖ ≤ 1)
    (k : ℕ) (z t : ℤ) : ‖L.G Dt Fl k z t‖ ≤ 1 := by
  unfold G lowerF labelF
  rw [norm_mul, norm_mul, norm_e, one_mul]
  apply mul_le_one₀ _ (norm_nonneg _)
  · rw [norm_prod]; apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro b _; rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j _ => hunit b j _)
  · rw [norm_prod]; apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i _; rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j _ => hFl i j _)

theorem norm_cupMean_le (T : ℕ) (hT : 0 < T) (F : ℤ → ℂ) (hF : ∀ t, ‖F t‖ ≤ 1) :
    ‖cupMean T F‖ ≤ 1 := by
  rw [cupT_cupMean_eq T hT]
  exact FiniteLaw.norm_complex_le_const _ _ _ (fun t => hF _)

theorem norm_cubeConj_le {a : ℕ} (F : (Fin a → Bool) → ℂ) (hF : ∀ σ, ‖F σ‖ ≤ 1) :
    ‖∏ σ, cupConj σ (F σ)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun σ _ => by rw [norm_cupConj]; exact hF σ)

theorem norm_V_le (hT : 0 < Dt.T) (hunit : ∀ b j y, ‖Dt.f b j y‖ ≤ 1)
    (hFl : ∀ i j y, ‖Fl i j y‖ ≤ 1) (k : ℕ) (ι0 : L.Int) (ω : L.LeafV)
    (pre : List (Fin L.B × Fin L.B)) : ‖L.V d₀ Dt Fl k ι0 ω pre‖ ≤ 1 :=
  norm_cupMean_le _ hT _ (fun t => norm_cubeConj_le _ (fun σ => L.norm_G_le Dt Fl hunit hFl _ _ _))

/-- Paper: c:upper-tree, the last stage: the twist cancels on the whole cube and the stage
integrand is the lower mean at the history points. -/
theorem last_stage (htw : Dt.tw.totalDegree < L.AT d₀) (ι0 : L.Int) (ω : L.LeafV)
    (pre : List (Fin L.B × Fin L.B)) :
    ‖L.leafLaw.complex (fun ω' => L.V d₀ Dt Fl L.K ι0 (L.mergeL L.K ω ω') pre)‖ ^
      (2 ^ (L.AT d₀ - L.off d₀ L.K)) = L.W d₀ Dt Fl L.K ι0 ω pre := by
  unfold W
  simp only [mergeL_K, Nat.sub_self, pow_zero, pow_one, FiniteLaw.complex_const]
  simp only [cupSeqMean, List.append_nil, FiniteLaw.real_const]
  unfold V lowerAt cupLowerMean
  congr 2
  funext t
  have hG : ∀ z, L.G Dt Fl L.K z t = e (MvPolynomial.eval ![(z : ℝ), (t : ℝ)] Dt.tw) *
      lowerF Dt Fl z t := by
    intro z
    unfold G
    have : Finset.univ.filter (fun b => L.K ≤ (L.leafOf b).val) = ∅ := by
      ext b; simp [(L.leafOf b).isLt]
    rw [this, Finset.prod_empty, mul_one]
  simp only [hG, cupConj_mul, Finset.prod_mul_distrib]
  have htw1 : ∏ σ : Fin (L.off d₀ L.K) → Bool, cupConj σ (e (MvPolynomial.eval
      ![((L.pt d₀ L.K ι0 (L.yvals ω) pre σ : ℤ) : ℝ), (t : ℝ)] Dt.tw)) = 1 := by
    have := cupT_twist_cube_eq_one Dt.tw htw
      (((L.Xint ι0 + ∑ e, L.S ι0 e * L.yvals ω e : ℤ)) : ℝ) (t : ℝ)
      (fun k => ((L.S ι0 (L.leafFin d₀ k) * L.r (L.leafFin d₀ k) * cupTPd pre k.val : ℤ) : ℝ))
    rw [← this]
    refine Finset.prod_congr rfl (fun σ _ => ?_)
    rw [L.pt_K d₀]
    push_cast
    rfl
  rw [htw1, one_mul]
  rfl

end CUpTLeaf

end GelfondSarnak.PisotNumeration
