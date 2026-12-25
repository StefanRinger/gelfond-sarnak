import GelfondSarnak.PisotNumeration.CMatChain

/-!
# The cube product along class moves as a framed chain (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "Use the framed permutation
representation on `ℂ^{V₀}`. Normality makes the `K`-invariant projection commute with `G`; a
centred boundary vector lies in `𝓗 = ((ℂ^{V₀})^K)^⊥`. In the tensor product keep `𝓗` at the
full reference vertex, full spaces elsewhere, and boundary norms at most one."

For one entry on a window word `L · stk(m) · H` (lower cut, stacked stages, upper word) whose
input image is carried onto the minimal image of the cut (`Q_in·L = Q·L`), the entry value is
`1[exit condition] · f(π_H ∘ comp_m (ρ δ_L u))` with the boundary function `f` = the centred
point mass `c_{ρu'}` (centred entry) or the point mass `δ_{ρu'}` (ordinary entry)
(`cmat_entry_chain`). For a family of factors `ι` with the reference factor `i₀` centred and
exit conditions constant along the moves, the product of the entries along the move `m` is
`c · Φ(comp_m s)` (`cmat_prod_chain`) for the stage permutations `cmatStages` on
`V₀ × (ι → V₀)`, the boundary tensor `Φ = cmatPhi ∈ 𝓗 ⊗ ℂ^{ι → V₀}` (`cmat_phi_mem`),
`‖Φ‖ ≤ |V₀|^{|ι|+1} 2^{|ι|}` (`cmat_phi_norm`), and stages normalizing `K`
(`cmat_stages_normalizes`). This is the hypothesis `CMatFramed` of `cmat_inner_bound` up to
the class condition `CMatGen` at the positioned centres.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β)

/-- The exit condition of an entry on a word: exit type and exit image. -/
def CMatCond (E : CMatEntry Q) (w : List (Dig β)) : Prop :=
  typeAfter β E.inp.a (w.map Fin.val) = E.out.a ∧ Nm.image E.inp.U w = E.out.U

open Classical in
/-- The boundary function of an entry in frame coordinates, after the upper action `π`. -/
def cmatFinal (E : CMatEntry Q) (π : Equiv.Perm F.V0) (t : F.V0) : ℂ :=
  if E.centred = true then F.centeredVec (cmatRho F E.out.u) (π t)
  else if π t = cmatRho F E.out.u then 1 else 0

theorem cmat_centeredVec_norm_le (y a : F.V0) : ‖F.centeredVec y a‖ ≤ 2 := by
  classical
  unfold PisotFrame.centeredVec
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(if a = y then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  have hK : (0 : ℝ) < (Fintype.card F.frameK : ℝ) := by exact_mod_cast Fintype.card_pos
  have h2 : ‖((Fintype.card F.frameK : ℕ) : ℂ)⁻¹ *
      ∑ k : F.frameK, if a = (k : Equiv.Perm F.V0) y then (1 : ℂ) else 0‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hK, mul_one]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : F.frameK, ‖if a = (k : Equiv.Perm F.V0) y then (1 : ℂ) else 0‖
        ≤ ∑ _k : F.frameK, (1 : ℝ) := Finset.sum_le_sum fun k _ => by split_ifs <;> simp
      _ = (Fintype.card F.frameK : ℝ) := by simp
  linarith

theorem cmat_final_norm_le (E : CMatEntry Q) (π : Equiv.Perm F.V0) (t : F.V0) :
    ‖cmatFinal F E π t‖ ≤ 2 := by
  classical
  unfold cmatFinal
  split_ifs
  · exact cmat_centeredVec_norm_le F _ _
  · simp
  · simp

variable {n : ℕ} [NeZero n]

open Classical in
/-- Paper: c:frame-projection / c:matrix-cube (one entry along a class move). -/
theorem cmat_entry_chain (hP : IsPisot β) (E : CMatEntry Q) (hEu : E.out.u ∈ E.out.U) (N : ℕ)
    (L H : List (Dig β)) (P : Fin N → Fin n → List (Dig β)) (hL : CMatCut F L)
    (hleg : ∀ m, LegalLF β (L ++ cmatStk N P m ++ H))
    (hX : CMatStkImg (Nm := Nm) (Nm.image Finset.univ L) N P)
    (hU : Nm.image E.inp.U L = Nm.image Finset.univ L) (m : Fin N → Fin n) :
    ((cmatEntryVal F E (L ++ cmatStk N P m ++ H) : ℝ) : ℂ) =
      (if CMatCond (Nm := Nm) E (L ++ cmatStk N P m ++ H) then 1 else 0) *
        cmatFinal F E (cmatPiImg F (cmatImgRec (Nm := Nm) (Nm.image Finset.univ L) N P) H)
          (cmatCompS N (cmatPiRec F (Nm.image Finset.univ L) N P) m
            (cmatRho F (Nm.run L E.inp.u))) := by
  classical
  set w := L ++ cmatStk N P m ++ H with hw
  by_cases hc : CMatCond (Nm := Nm) E w
  · rw [if_pos hc, one_mul]
    have hwL : w = L ++ (cmatStk N P m ++ H) := by rw [hw, List.append_assoc]
    have hcut : CMatCut F w := by
      rw [hwL]; exact cmat_cut_append F hL (by rw [← List.append_assoc]; exact hleg m)
    have himg : E.out.U = Nm.image Finset.univ w := by
      rw [← hc.2, hwL, Nm.image_append E.inp.U, hU, ← Nm.image_append]
    have hu' : E.out.u ∈ Nm.image Finset.univ w := himg ▸ hEu
    have hs : Nm.run w E.inp.u ∈ Nm.image Finset.univ w := Nm.run_mem_image _ (Finset.mem_univ _)
    have hmin : CMatMinImage F E.out.U := himg ▸ cmat_cut_minImage F hcut
    have hrun := cmat_run_window F hP N L H P hL hleg hX m E.inp.u
    have hc' : typeAfter β E.inp.a (w.map Fin.val) = E.out.a ∧ Nm.image E.inp.U w = E.out.U := hc
    unfold cmatEntryVal
    rw [if_pos hc']
    unfold cmatFinal
    by_cases hcen : E.centred = true
    · rw [if_pos (show E.centred = true ∧ CMatMinImage F E.out.U from ⟨hcen, hmin⟩), if_pos hcen, cmat_centred_eq F hP hcut hs hu', hw, hrun]
    · rw [if_neg (show ¬ (E.centred = true ∧ CMatMinImage F E.out.U) from fun h => hcen h.1),
        if_neg hcen, sub_zero, cmat_ord_eq F hP hcut hs hu', hrun]
      split_ifs <;> simp
  · rw [if_neg hc, zero_mul]
    have hc' : ¬ (typeAfter β E.inp.a (w.map Fin.val) = E.out.a ∧ Nm.image E.inp.U w = E.out.U) :=
      hc
    unfold cmatEntryVal
    rw [if_neg hc']
    simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The stage permutations on `V₀ × (ι → V₀)`: the reference factor `i₀` on the first
coordinate, the other factors on the second (trivially at the unused coordinate `i₀`). -/
def cmatStages (N : ℕ) (L : ι → List (Dig β)) (P : ι → Fin N → Fin n → List (Dig β)) (i₀ : ι) :
    Fin N → Fin n → Equiv.Perm F.V0 × Equiv.Perm (ι → F.V0) := fun v a =>
  (cmatPiRec F (Nm.image Finset.univ (L i₀)) N (P i₀) v a,
    Equiv.piCongrRight fun i =>
      if i = i₀ then 1 else cmatPiRec F (Nm.image Finset.univ (L i)) N (P i) v a)

/-- The upper action of the factor `i`. -/
def cmatPiH (N : ℕ) (L H : ι → List (Dig β)) (P : ι → Fin N → Fin n → List (Dig β)) (i : ι) :
    Equiv.Perm F.V0 :=
  cmatPiImg F (cmatImgRec (Nm := Nm) (Nm.image Finset.univ (L i)) N (P i)) (H i)

/-- The boundary tensor: the boundary function of `i₀` on the first coordinate, those of the
other factors on the second. -/
def cmatPhi (N : ℕ) (E : ι → CMatEntry Q) (L H : ι → List (Dig β))
    (P : ι → Fin N → Fin n → List (Dig β)) (i₀ : ι) : EuclideanSpace ℂ (F.V0 × (ι → F.V0)) :=
  WithLp.toLp 2 fun x => cmatFinal F (E i₀) (cmatPiH F N L H P i₀) x.1 *
    ∏ i ∈ Finset.univ.erase i₀, cmatFinal F (E i) (cmatPiH F N L H P i) (x.2 i)

/-- The starting frame coordinates `ρ(δ_L u)`. -/
def cmatStart (E : ι → CMatEntry Q) (L : ι → List (Dig β)) (i₀ : ι) : F.V0 × (ι → F.V0) :=
  (cmatRho F (Nm.run (L i₀) (E i₀).inp.u), fun i => cmatRho F (Nm.run (L i) (E i).inp.u))

omit [Fintype ι] in
theorem cmat_stages_normalizes (hP : IsPisot β) (N : ℕ) (L : ι → List (Dig β))
    (P : ι → Fin N → Fin n → List (Dig β)) (i₀ : ι) (v : Fin N) (a : Fin n) :
    ∀ k ∈ F.frameK, (cmatStages F N L P i₀ v a).1 * k * (cmatStages F N L P i₀ v a).1⁻¹ ∈
      F.frameK :=
  cmat_frameGroup_normalizes F (cmat_piRec_mem F hP N _ _ v a)

theorem cmat_phi_mem (hP : IsPisot β) (N : ℕ) (E : ι → CMatEntry Q) (L H : ι → List (Dig β))
    (P : ι → Fin N → Fin n → List (Dig β)) (i₀ : ι) (h₀ : (E i₀).centred = true) :
    cmatPhi F N E L H P i₀ ∈ perpSub (V₂ := ι → F.V0) F.frameK := by
  have hπ : (cmatPiH F N L H P i₀)⁻¹ ∈ F.frameGroup := by
    unfold cmatPiH; exact F.frameGroup.inv_mem (cmat_piImg_mem F hP _ _)
  set y := (cmatPiH F N L H P i₀)⁻¹ (cmatRho F (E i₀).out.u)
  set g : (ι → F.V0) → ℂ := fun f => ∏ i ∈ Finset.univ.erase i₀,
    cmatFinal F (E i) (cmatPiH F N L H P i) (f i)
  have e : ∀ t : F.V0, cmatFinal F (E i₀) (cmatPiH F N L H P i₀) t = F.centeredVec y t := by
    intro t
    unfold cmatFinal
    rw [if_pos h₀, F.centeredVec_perm hπ, inv_inv]
  have key : (fun x : F.V0 × (ι → F.V0) => cmatPhi F N E L H P i₀ x) =
      fun x => F.centeredVec y x.1 * g x.2 := by
    funext x
    unfold cmatPhi
    rw [PiLp.toLp_apply, e]
  rw [mem_perpSub, key]
  exact cmat_centred_tensor_mem F y g

theorem cmat_phi_norm (N : ℕ) (E : ι → CMatEntry Q) (L H : ι → List (Dig β))
    (P : ι → Fin N → Fin n → List (Dig β)) (i₀ : ι) :
    ‖cmatPhi F N E L H P i₀‖ ≤
      (Fintype.card (F.V0 × (ι → F.V0)) : ℝ) * 2 ^ (Fintype.card ι + 1) := by
  set M : ℝ := 2 ^ (Fintype.card ι + 1)
  have hpt : ∀ x, ‖cmatPhi F N E L H P i₀ x‖ ≤ M := by
    intro x
    simp only [cmatPhi, PiLp.toLp_apply, norm_mul, norm_prod]
    have h1 := cmat_final_norm_le F (E i₀) (cmatPiH F N L H P i₀) x.1
    have h2 : ∏ i ∈ Finset.univ.erase i₀, ‖cmatFinal F (E i) (cmatPiH F N L H P i) (x.2 i)‖ ≤
        2 ^ (Finset.univ.erase i₀).card :=
      (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => cmat_final_norm_le F _ _ _).trans
        (by rw [Finset.prod_const])
    have h3 : (2 : ℝ) ^ (Finset.univ.erase i₀).card ≤ 2 ^ Fintype.card ι :=
      pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ _)
    calc ‖cmatFinal F (E i₀) (cmatPiH F N L H P i₀) x.1‖ *
          ∏ i ∈ Finset.univ.erase i₀, ‖cmatFinal F (E i) (cmatPiH F N L H P i) (x.2 i)‖
        ≤ 2 * 2 ^ Fintype.card ι :=
          mul_le_mul h1 (h2.trans h3) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (by norm_num)
      _ = M := by simp only [M, pow_succ]; ring
  have hM : 0 ≤ M := by positivity
  rw [EuclideanSpace.norm_eq]
  set c := Fintype.card (F.V0 × (ι → F.V0))
  have hsum : ∑ x, ‖cmatPhi F N E L H P i₀ x‖ ^ 2 ≤ ((c : ℝ) * M) ^ 2 := by
    calc ∑ x, ‖cmatPhi F N E L H P i₀ x‖ ^ 2 ≤ ∑ _x : F.V0 × (ι → F.V0), M ^ 2 :=
          Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2
      _ = (c : ℝ) * M ^ 2 := by simp [c]
      _ ≤ ((c : ℝ) * (c : ℝ)) * M ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.le_mul_self c
      _ = ((c : ℝ) * M) ^ 2 := by ring
  calc Real.sqrt (∑ x, ‖cmatPhi F N E L H P i₀ x‖ ^ 2) ≤ Real.sqrt (((c : ℝ) * M) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = (c : ℝ) * M := Real.sqrt_sq (by positivity)

open Classical in
/-- Paper: c:matrix-cube (the product of the entries along a class move is a framed chain). -/
theorem cmat_prod_chain (hP : IsPisot β) (N : ℕ) (E : ι → CMatEntry Q)
    (hEu : ∀ i, (E i).out.u ∈ (E i).out.U) (L H : ι → List (Dig β))
    (P : ι → Fin N → Fin n → List (Dig β)) (i₀ : ι) (hL : ∀ i, CMatCut F (L i))
    (hleg : ∀ i m, LegalLF β (L i ++ cmatStk N (P i) m ++ H i))
    (hX : ∀ i, CMatStkImg (Nm := Nm) (Nm.image Finset.univ (L i)) N (P i))
    (hU : ∀ i, Nm.image (E i).inp.U (L i) = Nm.image Finset.univ (L i)) (m₀ : Fin N → Fin n)
    (hcond : ∀ i m, CMatCond (Nm := Nm) (E i) (L i ++ cmatStk N (P i) m ++ H i) ↔
      CMatCond (Nm := Nm) (E i) (L i ++ cmatStk N (P i) m₀ ++ H i)) (m : Fin N → Fin n) :
    ∏ i, ((cmatEntryVal F (E i) (L i ++ cmatStk N (P i) m ++ H i) : ℝ) : ℂ) =
      (∏ i, if CMatCond (Nm := Nm) (E i) (L i ++ cmatStk N (P i) m₀ ++ H i) then 1 else 0) *
        cmatPhi F N E L H P i₀ (cmatComp N (cmatStages F N L P i₀) m (cmatStart F E L i₀)) := by
  classical
  have hv : ∀ i, ((cmatEntryVal F (E i) (L i ++ cmatStk N (P i) m ++ H i) : ℝ) : ℂ) =
      (if CMatCond (Nm := Nm) (E i) (L i ++ cmatStk N (P i) m₀ ++ H i) then 1 else 0) *
        cmatFinal F (E i) (cmatPiH F N L H P i)
          (cmatCompS N (cmatPiRec F (Nm.image Finset.univ (L i)) N (P i)) m
            (cmatRho F (Nm.run (L i) (E i).inp.u))) := by
    intro i
    rw [cmat_entry_chain F hP (E i) (hEu i) N (L i) (H i) (P i) (hL i) (hleg i) (hX i) (hU i) m]
    congr 2
    exact propext (hcond i m)
  rw [Finset.prod_congr rfl fun i _ => hv i, Finset.prod_mul_distrib]
  congr 1
  rw [cmat_comp_split]
  simp only [cmatPhi, PiLp.toLp_apply, cmatStages, cmatStart]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [cmat_compS_piCongr]
  have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
  have : (fun v a => if i = i₀ then (1 : Equiv.Perm F.V0) else
      cmatPiRec F (Nm.image Finset.univ (L i)) N (P i) v a) =
      cmatPiRec F (Nm.image Finset.univ (L i)) N (P i) := by
    funext v a; rw [if_neg hne]
  rw [this]

end GelfondSarnak.PisotNumeration
