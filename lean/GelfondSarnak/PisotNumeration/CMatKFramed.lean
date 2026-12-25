import GelfondSarnak.PisotNumeration.CMatKForms
import GelfondSarnak.PisotNumeration.CMatKCond
import GelfondSarnak.PisotNumeration.CMatKStage
import GelfondSarnak.PisotNumeration.CMatChainFr
import GelfondSarnak.PisotNumeration.CCubeLZero

/-!
# Framed chain points (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: at a regular base point the
class moves at the active centres act on the integrand by a framed chain: the window word of every
factor is `L_i · stk_i(m) · H_i`, the lower word `L_i` contains a reset (so it is a cut), the
upper word `H_i` contains a reset, and the stage words at the active centres have the forms of
`CMatKForms`.

* `cmatK_legalLF_letters`, `cmatK_can_legal`: the window words along the orbit are legal.
* `cmatK_type_eq`: the exit type does not depend on the middle part.
* `cmatK_framed`: the base point is a framed chain point (`CMatFramed`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory

variable {β : ℝ}

theorem cmatK_legalLF_letters [Fact (IsIntegral ℤ β)] (hβ0 : 0 < β) {w : List ℕ}
    (hw : Legal β w) : LegalLF β (cmatLetters β w) := by
  unfold LegalLF cmatLetters
  rw [List.map_reverse, List.reverse_reverse, toLetters_val (ctorTor_legal_digit_le hβ0 hw)]
  exact hw

section Legal

variable [Fact (IsIntegral ℤ β)] {ι St : Type} {κ : ι → Type} {N W len : ℕ}
  {pt : CTorV β → ι → CTorV β} {C : (i : ι) → κ i → CMatKCnd St} {b : Fin N → ℕ}
  {D : St → ℝ}

/-- The window words along the orbit are legal. -/
theorem cmatK_can_legal [Fintype St] [Inhabited St] [∀ i, Fintype (κ i)] (hP : IsPisot β)
    {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ} {c₀ : Fin (dimP β) → ℤ}
    (hmark : CCubeKMarker β J₀ a ε c₀) {top : ℕ}
    (hb : ∀ v : Fin N, b v = top + (N - 1 - v) * len) (hWt : W ≤ top)
    (htn : top + N * len ≤ 2 * W) {Dab : ℝ} (hDab : ∀ s s', |D s' - D s| ≤ Dab)
    (hC : CMatKSpecOK β len D C) (hpt : ∀ x t i, pt (x + t) i = pt x i + t)
    {x : CTorV β} (hreg : CMatKReg β J₀ a ε c₀ (2 * W) W (∑ v, Dab / β ^ b v) (pt x))
    (m : Fin N → Fin (Fintype.card St)) (i : ι) :
    LegalLF β (cmatLetters β (cmatCan W
      (pt (cmatShift (cmatKT (β := β) D b) (cmatKPos (2 * W) pt C b) x m) i))) := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨hband, hbd⟩ := cmatK_bands_disj hb
  have hbW : ∀ v, W ≤ b v := fun v => le_trans hWt (hband v).1
  have hbn : ∀ v, b v + len ≤ 2 * W := fun v => le_trans (hband v).2 htn
  have hO := (cmatK_orbit_pt hP hmark hbW hbn hbd hDab hC hpt hreg m i).2.2
  obtain ⟨w₀, hw₀⟩ := ccubeK_codings_exist hP (2 * W)
    (pt (cmatShift (cmatKT (β := β) D b) (cmatKPos (2 * W) pt C b) x m) i)
  have hd : ∀ w ∈ ccubeWords (2 * W)
      (pt (cmatShift (cmatKT (β := β) D b) (cmatKPos (2 * W) pt C b) x m) i),
      ∀ q, W ≤ q → q < 2 * W → ccubeAt w q = ccubeAt w₀ q := fun w hw q h1 h2 => by
    rw [hO w hw q h1 h2, hO w₀ hw₀ q h1 h2]
  rw [cmatK_can_eq hP le_rfl rfl hd]
  obtain ⟨κ₀, rfl⟩ := hw₀
  have e : (List.range W).map (fun j => ccubeAt κ₀.word (W + j)) = (κ₀.word.drop W).take W := by
    have hl := κ₀.length_word
    refine List.ext_getElem (by simp [hl]; omega) fun j h1 h2 => ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      ccubeAt]
    rw [List.getD_eq_getElem _ _ (by omega)]
  rw [e]
  exact cmatK_legalLF_letters hβ0 (ccubeL_legal_factor hβ0 κ₀.legal_word W W)

end Legal

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β)

/-- The exit type does not depend on the legal middle part. -/
theorem cmatK_type_eq (hP : IsPisot β) (E : CMatEntry Q) (hEa : E.inp.a ⊆ caps β)
    {L₁ L₂ M M' H₁ H₂ : List (Dig β)}
    (hl : LegalLF β (L₁ ++ cmatReset F ++ L₂ ++ M ++ H₁ ++ cmatReset F ++ H₂))
    (hl' : LegalLF β (L₁ ++ cmatReset F ++ L₂ ++ M' ++ H₁ ++ cmatReset F ++ H₂)) :
    typeAfter β E.inp.a ((L₁ ++ cmatReset F ++ L₂ ++ M ++ H₁ ++ cmatReset F ++ H₂).map Fin.val) =
      typeAfter β E.inp.a
        ((L₁ ++ cmatReset F ++ L₂ ++ M' ++ H₁ ++ cmatReset F ++ H₂).map Fin.val) := by
  have hβ : 1 < β := hP.2.1
  set hf : List (Dig β) → List ℕ := fun w => (w.map Fin.val).reverse with hhf
  have hrev : ∀ Z : List (Dig β),
      (L₁ ++ cmatReset F ++ L₂ ++ Z ++ H₁ ++ cmatReset F ++ H₂).map Fin.val =
        (hf H₂ ++ hf (cmatReset F) ++ hf (L₂ ++ Z ++ H₁) ++ hf (cmatReset F) ++ hf L₁).reverse := by
    intro Z
    simp [hhf, List.reverse_append, List.map_append, List.append_assoc]
  have hmid : ∀ Z : List (Dig β),
      LegalLF β (L₁ ++ cmatReset F ++ L₂ ++ Z ++ H₁ ++ cmatReset F ++ H₂) →
      LegalFrom β 1 (hf (L₂ ++ Z ++ H₁)) := by
    intro Z hZ
    have : LegalLF β (L₂ ++ Z ++ H₁) :=
      LegalLF.infix hβ (a := L₁ ++ cmatReset F) (c := cmatReset F ++ H₂)
        (by simpa [List.append_assoc] using hZ)
    exact this
  rw [hrev M, hrev M', cmatK_type_two_blocks hP hEa (T := hf H₂) (Y := hf L₁)
    (cmatK_reset_guarded F hP) (cmatK_reset_guarded F hP) (hmid M hl) (hmid M' hl')]

/-- An entry value vanishes if the exit type is empty. -/
theorem cmatK_val_zero {E : CMatEntry Q} (hE : CMatEntryOK (β := β) Nm E) {w : List (Dig β)}
    (h : typeAfter β E.inp.a (w.map Fin.val) = ∅) : cmatEntryVal F E w = 0 := by
  unfold cmatEntryVal
  rw [ite_eq_right_iff.2 fun h' => absurd h' ?_]
  rintro ⟨h1, -⟩
  obtain ⟨-, hne, -⟩ := hE
  rw [← h1, h] at hne
  exact Set.not_nonempty_empty hne

variable [Fact (IsIntegral ℤ β)]

/-- Paper: c:matrix-cube (a regular base point is a framed chain point). At a regular base point
whose lower and upper words contain resets, the class moves at the active centres act by framed
chains on the product of the entries. -/
theorem cmatK_framed (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀)
    {ne N W top : ℕ} {b : Fin N → ℕ} {L : CMatKLoc ne} (hL : CMatKLocOK β L)
    (hb : ∀ v : Fin N, b v = top + (N - 1 - v) * L.len) (hWt : W ≤ top)
    (htn : top + N * L.len ≤ 2 * W) {Dab : ℝ}
    (hDab : ∀ s s', |cmatKLD L s' - cmatKLD L s| ≤ Dab)
    {ι' : Type} [Fintype ι'] [DecidableEq ι'] {pt : CTorV β → Unit ⊕ ι' → CTorV β}
    (hpt : ∀ x t i, pt (x + t) i = pt x i + t)
    (E : Unit ⊕ ι' → CMatEntry Q) (hE : ∀ i, CMatEntryOK (β := β) Nm (E i))
    (h₀ : (E (Sum.inl ())).centred = true)
    (Y : Fin ne → Bool → Bool → List (Dig β)) (hY : ∀ e a b, FullLegal β (Y e a b))
    (hK : F.frameK ≤ Subgroup.closure (Set.range fun e => F.certGen (Y e)))
    (t : Fin ne → List (Dig β)) (ht : ∀ e, FullLegal β (t e))
    (hcomp : ∀ e : Fin ne,
      CMatKComp F (t e) ((List.ofFn fun e => (Y e false false, t e)).drop (e + 1)))
    {Zg Zk : List (Dig β)}
    (hrw : ∀ s, cmatLetters β (L.rword s) = Zg ++ cmatKLay F Y t s ++ cmatReset F ++ Zk)
    (hR : cmatLetters β L.rhf = cmatReset F)
    {x : CTorV β} (hreg : CMatKReg β J₀ a ε c₀ (2 * W) W (∑ v, Dab / β ^ b v) (pt x))
    (hlow : ∀ i, ∃ L₁ L₂ : List (Dig β), cmatKLF β (ccubeDig (ccubeWords (2 * W) (pt x i)))
      (top + N * L.len) (2 * W - (top + N * L.len)) = L₁ ++ cmatReset F ++ L₂)
    (hhigh : ∀ i, ∃ H₁ H₂ : List (Dig β),
      cmatKLF β (ccubeDig (ccubeWords (2 * W) (pt x i))) W (top - W) = H₁ ++ cmatReset F ++ H₂) :
    CMatFramed (V₂ := Unit ⊕ ι' → F.V0) F.frameK (cmatKT (β := β) (cmatKLD L) b)
      (cmatKPos (2 * W) pt (cmatKC L) b)
      (fun z => ∏ i, ((cmatEntryVal F (E i) (cmatLetters β (cmatCan W (pt z i))) : ℝ) : ℂ))
      (cmatB F (Unit ⊕ ι')) x := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have : NeZero (Fintype.card (CMatKSt ne)) := ⟨Fintype.card_ne_zero⟩
  have hC := cmatK_specOK hL ι'
  obtain ⟨hband, hbd⟩ := cmatK_bands_disj hb
  set Lw : Unit ⊕ ι' → List (Dig β) := fun i => cmatKLF β (ccubeDig (ccubeWords (2 * W) (pt x i)))
    (top + N * L.len) (2 * W - (top + N * L.len)) with hLw
  set Hw : Unit ⊕ ι' → List (Dig β) := fun i =>
    cmatKLF β (ccubeDig (ccubeWords (2 * W) (pt x i))) W (top - W) with hHw
  set P := fun i => cmatKP (2 * W) pt (cmatKC L) b L.len x i with hPd
  have hword : ∀ m i, cmatLetters β (cmatCan W
      (pt (cmatShift (cmatKT (β := β) (cmatKLD L) b) (cmatKPos (2 * W) pt (cmatKC L) b) x m) i)) =
      Lw i ++ cmatStk N (P i) m ++ Hw i := fun m i =>
    cmatK_word_eq hP hmark hb hWt htn hDab hC hpt hreg m i
  have hleg : ∀ i m, LegalLF β (Lw i ++ cmatStk N (P i) m ++ Hw i) := fun i m => by
    rw [← hword]; exact cmatK_can_legal hP hmark hb hWt htn hDab hC hpt hreg m i
  have hleg' : ∀ i m, LegalLF β (Lw i ++ cmatStk N (P i) m) := fun i m =>
    cmatK_legalLF_prefix hβ (hleg i m)
  have hcut : ∀ i, CMatCut F (Lw i) := by
    intro i
    obtain ⟨L₁, L₂, h⟩ := hlow i
    have hl : LegalLF β (Lw i) := cmatK_legalLF_prefix hβ (hleg' i 0)
    change Lw i = _ at h
    rw [h] at hl ⊢
    exact cmat_cut_append F (cmat_cut_reset F hP (cmatK_legalLF_prefix hβ
      (cmatK_legalLF_prefix hβ hl))) hl
  -- the band words
  have hPbw : ∀ i v k, P i v k = cmatKBW (2 * W) pt b L x i v
      (fun _ => (Fintype.equivFin (CMatKSt ne)).symm (Fintype.equivFin (CMatKSt ne)
        (cmatKCur (2 * W) pt (cmatKC L) b v x) + k)) := fun i v k => rfl
  have hX : ∀ i, CMatStkImg (Nm := Nm) (Nm.image Finset.univ (Lw i)) N (P i) := by
    intro i
    refine cmatK_stkImg F hP N (Lw i) (P i) (hleg' i) fun v => ?_
    by_cases hv : v ∈ cmatKAct (2 * W) pt (cmatKC L) b x
    · right
      rcases i with u | i'
      · obtain ⟨f₁, f₂, hf⟩ := cmatK_ref_form (pt := pt) hL hbd hv
        refine ⟨fun k => f₁ ++ Zg ++ cmatKLay F Y t ((Fintype.equivFin (CMatKSt ne)).symm
          (Fintype.equivFin (CMatKSt ne) (cmatKCur (2 * W) pt (cmatKC L) b v x) + k)),
          Zk ++ f₂, fun k => ?_⟩
        rw [hPbw, hf, hrw]
        simp only [List.append_assoc]
      · obtain ⟨Qw, T, hf⟩ := cmatK_top_form hL hbd hv i' hR
        exact ⟨fun k => Qw _, T, fun k => by rw [hPbw, hf]⟩
    · left
      intro k
      rw [hPbw, hPbw]
      exact cmatK_inact_form hL hbd hv i _ _
  -- the class condition at the active centres
  have hgen : ∀ v, cmatKPos (2 * W) pt (cmatKC L) b v x ≠ none → CMatGen F.frameK
      (fun a => (cmatStages F N Lw P (Sum.inl ()) v a).1⁻¹)
      (fun a => (cmatStages F N Lw P (Sum.inl ()) v a).2⁻¹) := by
    intro v hv'
    have hv : v ∈ cmatKAct (2 * W) pt (cmatKC L) b x :=
      cmatK_mem_act.2 (cmatK_pos_ne_none.1 hv')
    obtain ⟨f₁, f₂, hf⟩ := cmatK_ref_form (pt := pt) hL hbd hv
    refine cmatK_stages_gen F hP Lw P (Sum.inl ()) hcut hleg' hX v Y hY hK t ht hcomp
      (enc := cmatKEnc (cmatKCur (2 * W) pt (cmatKC L) b v x)) (f₁ := f₁ ++ Zg)
      (f₂ := cmatReset F ++ Zk ++ f₂) (fun s => ?_) fun i hi e => ?_
    · refine (cmatK_P_enc _ _).trans ?_
      rw [hf, hrw]
      simp only [List.append_assoc]
    · rcases i with u | i'
      · exact absurd rfl hi
      · obtain ⟨Lo, M₁, M₂, Hi, A, T, hw⟩ := cmatK_slot_form hL hbd hv i' hR e
        exact ⟨Lo, M₁, M₂, Hi, A, T, fun a c => (cmatK_P_enc _ _).trans (hw a c)⟩
  have hG : ∀ m, (fun z => ∏ i, ((cmatEntryVal F (E i) (cmatLetters β (cmatCan W (pt z i))) : ℝ) :
      ℂ)) (cmatShift (cmatKT (β := β) (cmatKLD L) b) (cmatKPos (2 * W) pt (cmatKC L) b) x m) =
      ∏ i, ((cmatEntryVal F (E i) (Lw i ++ cmatStk N (P i) m ++ Hw i) : ℝ) : ℂ) := by
    intro m
    simp only [hword]
  -- the words with resets
  have hform : ∀ i, ∃ L₁ L₂ H₁ H₂ : List (Dig β), Lw i = L₁ ++ cmatReset F ++ L₂ ∧
      Hw i = H₁ ++ cmatReset F ++ H₂ := by
    intro i
    obtain ⟨L₁, L₂, hl⟩ := hlow i
    obtain ⟨H₁, H₂, hh⟩ := hhigh i
    exact ⟨L₁, L₂, H₁, H₂, hl, hh⟩
  have hshape : ∀ (L₁ L₂ H₁ H₂ M : List (Dig β)),
      (L₁ ++ cmatReset F ++ L₂) ++ M ++ (H₁ ++ cmatReset F ++ H₂) =
        L₁ ++ cmatReset F ++ L₂ ++ M ++ H₁ ++ cmatReset F ++ H₂ := by
    intro L₁ L₂ H₁ H₂ M
    simp only [List.append_assoc]
  by_cases hall : ∀ i, (typeAfter β (E i).inp.a
      ((Lw i ++ (cmatStk N (P i) 0 ++ Hw i)).map Fin.val)).Nonempty
  · have hU : ∀ i, Nm.image (E i).inp.U (Lw i) = Nm.image Finset.univ (Lw i) := fun i =>
      cmatK_image_eq_of_type F hP (hE i) (hcut i) (hall i)
    have hcond : ∀ i m, CMatCond (Nm := Nm) (E i) (Lw i ++ cmatStk N (P i) m ++ Hw i) ↔
        CMatCond (Nm := Nm) (E i) (Lw i ++ cmatStk N (P i) 0 ++ Hw i) := by
      intro i m
      obtain ⟨L₁, L₂, H₁, H₂, hl, hh⟩ := hform i
      have h1 := hleg i m
      have h2 := hleg i 0
      have hU' := hU i
      rw [hl, hh, hshape] at h1 h2
      rw [hl] at hU'
      rw [hl, hh, hshape, hshape]
      exact cmatK_cond_eq F hP (E i) (cmatK_inp_sub (hE i)) h1 h2 hU'
    exact cmat_framed_of_chain F hP _ _ _ x E (fun i => (hE i).2.2.2) Lw Hw P (Sum.inl ()) h₀
      hcut hleg hX hU 0 hcond hG hgen
  · push Not at hall
    obtain ⟨i₁, hi₁⟩ := hall
    obtain ⟨L₁, L₂, H₁, H₂, hl, hh⟩ := hform i₁
    have hz : ∀ m, cmatEntryVal F (E i₁) (Lw i₁ ++ cmatStk N (P i₁) m ++ Hw i₁) = 0 := by
      intro m
      refine cmatK_val_zero F (hE i₁) ?_
      have h1 := hleg i₁ m
      have h2 := hleg i₁ 0
      rw [hl, hh, hshape] at h1 h2
      rw [← List.append_assoc, hl, hh, hshape] at hi₁
      rw [hl, hh, hshape, cmatK_type_eq F hP (E i₁) (cmatK_inp_sub (hE i₁)) h1 h2]
      exact hi₁
    refine ⟨cmatStages F N Lw P (Sum.inl ()), 0, cmatStart F E Lw (Sum.inl ()), 0, by simp,
      Submodule.zero_mem _, by rw [norm_zero]; exact cmat_B_nonneg F,
      fun v a => cmat_stages_normalizes F hP N Lw P (Sum.inl ()) v a, hgen, fun m => ?_⟩
    rw [hG m, zero_mul]
    exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by rw [hz m]; simp)

end GelfondSarnak.PisotNumeration
