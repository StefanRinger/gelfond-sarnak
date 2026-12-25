import GelfondSarnak.PisotNumeration.CMatChainFr
import GelfondSarnak.Pisot.TrialChain
import GelfondSarnak.Pisot.FrameQuotient

/-!
# Frame actions of reset segments (`c:contact-edges`, `c:matrix-cube`)

Paper, Appendix `pisot.tex`, Lemma `c:contact-edges` and the proof of Theorem `c:matrix-cube`:
"A certificate for `y, y + Δ` consists of their two words …, followed below by a common reset.
… Their left frame quotient is the color."

The frame action `π_{c,P} = π(δ_{cPR}) π(δ_{cR})⁻¹` (`cmatPi`) of a continuation `P` at a cut
`c` is a cocycle (`cmatK_pi_append`). The reset `R = 0^{g₀} z` acts by the fixed element
`ζ = π(δ_R) ∈ G` (`cmatK_pi_reset`), and a segment `R · Y · z · t · z` with words `Y, t` of full
type acts by `ζ g(V₀,t) g(V₀,Y)` at every cut (`cmatK_pi_seg`); a concatenation of segments acts
by the product of the segment actions (`cmatK_pi_segs`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β)

/-- A map of states preserving `V₀` and injective on it. -/
def CMatKLoop (f : Q → Q) : Prop := (∀ x ∈ F.V0, f x ∈ F.V0) ∧ Set.InjOn f (F.V0 : Set Q)

theorem cmatK_toPerm_comp {f g : Q → Q} (hf : CMatKLoop F f) (hg : CMatKLoop F g) :
    F.toPerm (f ∘ g) = F.toPerm f * F.toPerm g := by
  have hfg : CMatKLoop F (f ∘ g) :=
    ⟨fun x hx => hf.1 _ (hg.1 x hx), hf.2.comp hg.2 (fun _ hx => hg.1 _ hx)⟩
  refine Equiv.ext fun x => Subtype.ext ?_
  rw [Equiv.Perm.mul_apply, F.toPerm_apply hfg.1 hfg.2, F.toPerm_apply hf.1 hf.2,
    F.toPerm_apply hg.1 hg.2]
  rfl

omit [Fintype Q] [DecidableEq Q] in
theorem cmatK_run_comp (u v : List (Dig β)) : Nm.run (u ++ v) = Nm.run v ∘ Nm.run u :=
  funext fun s => Nm.run_append u v s

/-- A legal word mapping `V₀` into `V₀` is a loop at `V₀`. -/
theorem cmatK_loop_run {w : List (Dig β)} (hw : LegalLF β w) (hsub : Nm.image F.V0 w ⊆ F.V0) :
    CMatKLoop F (Nm.run w) := by
  refine ⟨fun x hx => hsub (Nm.run_mem_image w hx), ?_⟩
  have hc : (Nm.image F.V0 w).card = F.V0.card := by
    refine le_antisymm (Nm.image_card_le _ _) ?_
    rw [← cmat_image_univ_z_append]
    exact cmat_card_ge F (cmat_legal_z_append F hw)
  exact Finset.injOn_of_card_image_eq hc

theorem cmatK_image_z_sub (w : List (Dig β)) (U : Finset Q) :
    Nm.image U (w ++ F.z) ⊆ F.V0 := by
  intro y hy
  obtain ⟨x, -, rfl⟩ := Nm.mem_image_iff.1 hy
  rw [Nm.run_append]
  exact F.run_z_mem _

theorem cmatK_loop_run_z {w : List (Dig β)} (hw : LegalLF β (w ++ F.z)) :
    CMatKLoop F (Nm.run (w ++ F.z)) :=
  cmatK_loop_run F hw (cmatK_image_z_sub F w F.V0)

/-- The image of a cut is `V₀` as soon as it lies in `V₀`. -/
theorem cmatK_cut_image_eq {c : List (Dig β)} (hc : CMatCut F c)
    (hsub : Nm.image Finset.univ c ⊆ F.V0) : Nm.image Finset.univ c = F.V0 :=
  Finset.eq_of_subset_of_card_le hsub hc.2.ge

theorem cmatK_reset_append_z : cmatReset F = List.replicate (g0 β) ⟨0, Nat.succ_pos _⟩ ++ F.z :=
  rfl

theorem cmatK_fullLegal_reset (hP : IsPisot β) : FullLegal β (cmatReset F) := by
  have := cmat_fullLegal_reset F hP (w := []) (by
    unfold LegalLF Legal; exact trivial)
  simpa using this

/-- The fixed action `ζ = π(δ_R)` of the reset. -/
def cmatKZeta : Equiv.Perm F.V0 := F.toPerm (Nm.run (cmatReset F))

theorem cmatK_loop_reset (hP : IsPisot β) : CMatKLoop F (Nm.run (cmatReset F)) := by
  rw [cmatK_reset_append_z]
  refine cmatK_loop_run_z F ?_
  rw [← cmatK_reset_append_z]
  exact (cmatK_fullLegal_reset F hP).legalLF

theorem cmatK_zeta_mem (hP : IsPisot β) : cmatKZeta F ∈ F.frameGroup := by
  have hR := cmatK_fullLegal_reset F hP
  refine Subgroup.subset_closure ⟨cmatReset F, hR.legalLF, hR.endsFull, ?_, rfl⟩
  have hl := cmatK_loop_reset F hP
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := Nm.mem_image_iff.1 hy
    exact hl.1 x hx
  · have : (Nm.image F.V0 (cmatReset F)).card = F.V0.card :=
      Finset.card_image_of_injOn hl.2
    rw [this]

/-- The frame action is a cocycle: `π_{v,PP'} = π_{vP,P'} π_{v,P}`. -/
theorem cmatK_pi_append (v P P' : List (Dig β)) :
    cmatPi F v (P ++ P') = cmatPi F (v ++ P) P' * cmatPi F v P := by
  simp only [cmatPi, List.append_assoc]
  group

/-- The reset acts by `ζ` at every cut. -/
theorem cmatK_pi_reset (hP : IsPisot β) {c : List (Dig β)} (hc : CMatCut F c) :
    cmatPi F c (cmatReset F) = cmatKZeta F := by
  have h1 := cmat_loop_spec F hP hc
  unfold cmatPi cmatKZeta
  rw [cmatK_run_comp (c ++ cmatReset F) (cmatReset F),
    cmatK_toPerm_comp F (cmatK_loop_reset F hP) h1]
  group

/-- `g(V₀, Y)` is the action of `Y z` on `V₀`. -/
theorem cmatK_gAct_eq (Y : List (Dig β)) :
    F.toPerm (F.gAct F.V0 Y) = F.toPerm (Nm.run (Y ++ F.z)) := by
  refine F.toPerm_congr fun x hx => ?_
  unfold PisotFrame.gAct
  rw [F.frameMap_V0 hx, Nm.run_append]

/-- At a cut with image `V₀`, `Y z` acts by `ζ g(V₀,Y) ζ⁻¹`. -/
theorem cmatK_pi_Yz (hP : IsPisot β) {c : List (Dig β)} (hc : CMatCut F c)
    (himg : Nm.image Finset.univ c = F.V0) {Y : List (Dig β)} (hY : FullLegal β Y) :
    cmatPi F c (Y ++ F.z) =
      cmatKZeta F * F.toPerm (F.gAct F.V0 Y) * (cmatKZeta F)⁻¹ := by
  have hz : FullLegal β F.z := F.endsFull.fullLegal
  have hR := cmatK_fullLegal_reset F hP
  have hc' : CMatKLoop F (Nm.run c) :=
    cmatK_loop_run F hc.1 (himg ▸ Nm.image_mono (Finset.subset_univ _) c)
  have hYz : CMatKLoop F (Nm.run (Y ++ F.z)) := cmatK_loop_run_z F (hY.append hz).legalLF
  have hYzR : CMatKLoop F (Nm.run (Y ++ F.z ++ cmatReset F)) := by
    refine cmatK_loop_run F ((hY.append hz).append hR).legalLF ?_
    rw [cmatK_reset_append_z, ← List.append_assoc]
    exact cmatK_image_z_sub F _ _
  have e1 : Nm.run (c ++ (Y ++ F.z) ++ cmatReset F) =
      Nm.run (Y ++ F.z ++ cmatReset F) ∘ Nm.run c := by
    rw [List.append_assoc, cmatK_run_comp, List.append_assoc]
  have e2 : Nm.run (Y ++ F.z ++ cmatReset F) = Nm.run (cmatReset F) ∘ Nm.run (Y ++ F.z) :=
    cmatK_run_comp _ _
  unfold cmatPi
  rw [e1, cmatK_toPerm_comp F hYzR hc', cmatK_run_comp c (cmatReset F),
    cmatK_toPerm_comp F (cmatK_loop_reset F hP) hc', e2,
    cmatK_toPerm_comp F (cmatK_loop_reset F hP) hYz, cmatK_gAct_eq]
  unfold cmatKZeta
  group

/-- A segment `R · Y · z · t · z`. -/
def cmatKSeg (Y t : List (Dig β)) : List (Dig β) := cmatReset F ++ Y ++ F.z ++ t ++ F.z

theorem cmatK_fullLegal_seg (hP : IsPisot β) {Y t : List (Dig β)} (hY : FullLegal β Y)
    (ht : FullLegal β t) : FullLegal β (cmatKSeg F Y t) := by
  have hz : FullLegal β F.z := F.endsFull.fullLegal
  exact ((((cmatK_fullLegal_reset F hP).append hY).append hz).append ht).append hz

/-- The action of a segment at any cut: `ζ g(V₀,t) g(V₀,Y)`. -/
theorem cmatK_pi_seg (hP : IsPisot β) {c : List (Dig β)} (hc : CMatCut F c)
    {Y t : List (Dig β)} (hY : FullLegal β Y) (ht : FullLegal β t) :
    cmatPi F c (cmatKSeg F Y t) =
      cmatKZeta F * F.toPerm (F.gAct F.V0 t) * F.toPerm (F.gAct F.V0 Y) := by
  have hz : FullLegal β F.z := F.endsFull.fullLegal
  have hcR : FullLegal β (c ++ cmatReset F) := cmat_fullLegal_reset F hP hc.1
  have hcut1 : CMatCut F (c ++ cmatReset F) := cmat_cut_reset F hP hc.1
  have himg1 : Nm.image Finset.univ (c ++ cmatReset F) = F.V0 := by
    refine cmatK_cut_image_eq F hcut1 ?_
    rw [cmatK_reset_append_z, ← List.append_assoc]
    exact cmatK_image_z_sub F _ _
  have hl2 : FullLegal β (c ++ cmatReset F ++ (Y ++ F.z)) := hcR.append (hY.append hz)
  have hcut2 : CMatCut F (c ++ cmatReset F ++ (Y ++ F.z)) := cmat_cut_append F hcut1 hl2.legalLF
  have himg2 : Nm.image Finset.univ (c ++ cmatReset F ++ (Y ++ F.z)) = F.V0 := by
    refine cmatK_cut_image_eq F hcut2 ?_
    rw [← List.append_assoc]
    exact cmatK_image_z_sub F _ _
  have e : cmatKSeg F Y t = cmatReset F ++ (Y ++ F.z) ++ (t ++ F.z) := by
    simp [cmatKSeg]
  rw [e, cmatK_pi_append F c (cmatReset F ++ (Y ++ F.z)) (t ++ F.z),
    cmatK_pi_append F c (cmatReset F) (Y ++ F.z), ← List.append_assoc c (cmatReset F) (Y ++ F.z),
    cmatK_pi_reset F hP hc, cmatK_pi_Yz F hP hcut1 himg1 hY, cmatK_pi_Yz F hP hcut2 himg2 ht]
  group

/-! ### Concatenations of segments -/

/-- The concatenation of the segments of a list of pairs `(Y, t)`, the first lowest. -/
def cmatKSegs : List (List (Dig β) × List (Dig β)) → List (Dig β)
  | [] => []
  | p :: l => cmatKSeg F p.1 p.2 ++ cmatKSegs l

/-- The action of a segment pair. -/
def cmatKSegAct (p : List (Dig β) × List (Dig β)) : Equiv.Perm F.V0 :=
  cmatKZeta F * F.toPerm (F.gAct F.V0 p.2) * F.toPerm (F.gAct F.V0 p.1)

/-- The product of the segment actions, the highest leftmost. -/
def cmatKSegsAct : List (List (Dig β) × List (Dig β)) → Equiv.Perm F.V0
  | [] => 1
  | p :: l => cmatKSegsAct l * cmatKSegAct F p

theorem cmatK_segs_append (l l' : List (List (Dig β) × List (Dig β))) :
    cmatKSegs F (l ++ l') = cmatKSegs F l ++ cmatKSegs F l' := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [cmatKSegs, ih]

theorem cmatK_segsAct_append (l l' : List (List (Dig β) × List (Dig β))) :
    cmatKSegsAct F (l ++ l') = cmatKSegsAct F l' * cmatKSegsAct F l := by
  induction l with
  | nil => simp [cmatKSegsAct]
  | cons p l ih => simp only [List.cons_append, cmatKSegsAct, ih, mul_assoc]

theorem cmatK_fullLegal_segs (hP : IsPisot β) (l : List (List (Dig β) × List (Dig β)))
    (hl : ∀ p ∈ l, FullLegal β p.1 ∧ FullLegal β p.2) : FullLegal β (cmatKSegs F l) := by
  induction l with
  | nil => exact fullLegal_nil β
  | cons p l ih =>
    have hp := hl p (List.mem_cons_self ..)
    exact (cmatK_fullLegal_seg F hP hp.1 hp.2).append
      (ih fun p' hp' => hl p' (List.mem_cons_of_mem _ hp'))

/-- A concatenation of segments acts at every cut by the product of the segment actions. -/
theorem cmatK_pi_segs (hP : IsPisot β) (l : List (List (Dig β) × List (Dig β)))
    (hl : ∀ p ∈ l, FullLegal β p.1 ∧ FullLegal β p.2) {c : List (Dig β)} (hc : CMatCut F c) :
    cmatPi F c (cmatKSegs F l) = cmatKSegsAct F l := by
  induction l generalizing c with
  | nil => simp [cmatKSegs, cmatKSegsAct, cmatPi]
  | cons p l ih =>
    have hp := hl p (List.mem_cons_self ..)
    have hseg := cmatK_fullLegal_seg F hP hp.1 hp.2
    have hcR : FullLegal β (c ++ cmatReset F) := cmat_fullLegal_reset F hP hc.1
    have hcut : CMatCut F (c ++ cmatKSeg F p.1 p.2) := by
      have e : c ++ cmatKSeg F p.1 p.2 =
          c ++ cmatReset F ++ (p.1 ++ F.z ++ p.2 ++ F.z) := by
        simp [cmatKSeg]
      rw [e]
      have hz : FullLegal β F.z := F.endsFull.fullLegal
      exact cmat_cut_append F (cmat_cut_reset F hP hc.1)
        (hcR.append (((hp.1.append hz).append hp.2).append hz)).legalLF
    rw [cmatKSegs, cmatK_pi_append, ih (fun p' hp' => hl p' (List.mem_cons_of_mem _ hp')) hcut,
      cmatK_pi_seg F hP hc hp.1 hp.2, cmatKSegsAct, cmatKSegAct]

theorem cmatK_gAct_mem {Y : List (Dig β)} (hY : FullLegal β Y) :
    F.toPerm (F.gAct F.V0 Y) ∈ F.frameGroup := F.toPerm_gAct_V0_mem hY

theorem cmatK_segAct_mem (hP : IsPisot β) {p : List (Dig β) × List (Dig β)}
    (hp : FullLegal β p.1 ∧ FullLegal β p.2) : cmatKSegAct F p ∈ F.frameGroup :=
  F.frameGroup.mul_mem (F.frameGroup.mul_mem (cmatK_zeta_mem F hP) (cmatK_gAct_mem F hp.2))
    (cmatK_gAct_mem F hp.1)

theorem cmatK_segsAct_mem (hP : IsPisot β) (l : List (List (Dig β) × List (Dig β)))
    (hl : ∀ p ∈ l, FullLegal β p.1 ∧ FullLegal β p.2) : cmatKSegsAct F l ∈ F.frameGroup := by
  induction l with
  | nil => exact F.frameGroup.one_mem
  | cons p l ih =>
    exact F.frameGroup.mul_mem (ih fun p' hp' => hl p' (List.mem_cons_of_mem _ hp'))
      (cmatK_segAct_mem F hP (hl p (List.mem_cons_self ..)))

end GelfondSarnak.PisotNumeration
