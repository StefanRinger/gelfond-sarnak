import GelfondSarnak.PisotNumeration.CMatFrame
import GelfondSarnak.PisotNumeration.CMatAlg

/-!
# Stacked stages in frame coordinates (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "Use the framed permutation
representation on `ℂ^{V₀}` … For the selected tuple actions … The lower common path cancels …
Independently cycle at all centres and average in low-to-high order. The resulting product of
class averages and intervening permutations …"

A window word along a class move `m` is `L · P_0(m_0) ⋯ P_{N−1}(m_{N−1}) · H` (low first): a
lower cut `L` (containing the forced reset), the stage words at the `N` centres
(`cmatStk`, each stage containing the exterior part below the centre and the class member) and
an upper word `H`. If all class members of a stage map the current image to the same image
(`CMatStkImg`, the class condition "identical … minimal image"), then in frame coordinates the
word acts by a composition of stage permutations that do not depend on the history
(`cmat_run_stk`): `ρ(δ_{stk(m)} s) = π_{N−1}(m_{N−1}) ⋯ π_0(m_0) (ρ s)`, with
`π_v(a) = π_{X_v, P_v(a)}` (`cmatPiImg`, the frame action of `P_v(a)` at the image `X_v`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

/-- The stacked stage words `P_0(m_0) ⋯ P_{N−1}(m_{N−1})`, the lowest first. -/
def cmatStk {α : Type*} {n : ℕ} : (N : ℕ) → (Fin N → Fin n → List α) → (Fin N → Fin n) → List α
  | 0, _, _ => []
  | N + 1, P, m => P 0 (m 0) ++ cmatStk N (fun i => P i.succ) (fun i => m i.succ)

/-- The composition of permutations `π_v(m_v)` of one coordinate, the lowest first. -/
def cmatCompS {V : Type*} {n : ℕ} :
    (N : ℕ) → (Fin N → Fin n → Equiv.Perm V) → (Fin N → Fin n) → V → V
  | 0, _, _, t => t
  | N + 1, π, m, t => cmatCompS N (fun i => π i.succ) (fun i => m i.succ) (π 0 (m 0) t)

theorem cmat_stk_cons {α : Type*} {n N : ℕ} (P : Fin (N + 1) → Fin n → List α) (a : Fin n)
    (m : Fin N → Fin n) :
    cmatStk (N + 1) P (Fin.cons a m) = P 0 a ++ cmatStk N (fun i => P i.succ) m := by
  simp only [cmatStk, Fin.cons_zero, Fin.cons_succ]

theorem cmat_comp_split {V V₂ : Type*} {n : ℕ} (N : ℕ)
    (S : Fin N → Fin n → Equiv.Perm V × Equiv.Perm V₂) (m : Fin N → Fin n) (t : V × V₂) :
    cmatComp N S m t =
      (cmatCompS N (fun v a => (S v a).1) m t.1, cmatCompS N (fun v a => (S v a).2) m t.2) := by
  induction N generalizing t with
  | zero => rfl
  | succ N ih =>
    simp only [cmatComp, cmatCompS]
    rw [ih]
    rfl

theorem cmat_compS_piCongr {ι V : Type*} {n : ℕ} (N : ℕ) (π : ι → Fin N → Fin n → Equiv.Perm V)
    (m : Fin N → Fin n) (f : ι → V) (i : ι) :
    cmatCompS N (fun v a => Equiv.piCongrRight fun j => π j v a) m f i =
      cmatCompS N (π i) m (f i) := by
  induction N generalizing f with
  | zero => rfl
  | succ N ih =>
    simp only [cmatCompS]
    rw [ih (fun j v a => π j v.succ a)]
    rfl

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β)

open Classical in
/-- The frame action of `P` at the image `X` (`π_{v,P}` for any cut `v` with `Q·v = X` and `vP`
legal; the identity if there is none). -/
def cmatPiImg (X : Finset Q) (P : List (Dig β)) : Equiv.Perm F.V0 :=
  if h : ∃ v, CMatCut F v ∧ LegalLF β (v ++ P) ∧ Nm.image Finset.univ v = X then
    cmatPi F h.choose P else 1

theorem cmat_piImg_eq (hP : IsPisot β) {v P : List (Dig β)} (hv : CMatCut F v)
    (hvP : LegalLF β (v ++ P)) : cmatPiImg F (Nm.image Finset.univ v) P = cmatPi F v P := by
  have h : ∃ v', CMatCut F v' ∧ LegalLF β (v' ++ P) ∧
      Nm.image Finset.univ v' = Nm.image Finset.univ v := ⟨v, hv, hvP, rfl⟩
  unfold cmatPiImg
  rw [dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  exact cmat_pi_congr F hP h1 hv h2 hvP h3

theorem cmat_piImg_apply (hP : IsPisot β) {v P : List (Dig β)} (hv : CMatCut F v)
    (hvP : LegalLF β (v ++ P)) {s : Q} (hs : s ∈ Nm.image Finset.univ v) :
    cmatRho F (Nm.run P s) = cmatPiImg F (Nm.image Finset.univ v) P (cmatRho F s) := by
  rw [cmat_piImg_eq F hP hv hvP]
  exact cmat_pi_apply F hP hv hvP hs

theorem cmat_piImg_mem (hP : IsPisot β) (X : Finset Q) (P : List (Dig β)) :
    cmatPiImg F X P ∈ F.frameGroup := by
  classical
  unfold cmatPiImg
  split_ifs with h
  · obtain ⟨h1, h2, -⟩ := h.choose_spec
    exact cmat_pi_mem F hP h1 h2
  · exact F.frameGroup.one_mem

variable {n : ℕ} [NeZero n]

/-- The class condition at every stage: all members of a stage map the current image to the
same image. -/
def CMatStkImg : (X : Finset Q) → (N : ℕ) → (Fin N → Fin n → List (Dig β)) → Prop
  | _, 0, _ => True
  | X, N + 1, P => (∀ a, Nm.image X (P 0 a) = Nm.image X (P 0 0)) ∧
      CMatStkImg (Nm.image X (P 0 0)) N fun i => P i.succ

/-- The stage permutations `π_v(a)` at the images reached along the stack. -/
def cmatPiRec (X : Finset Q) : (N : ℕ) → (Fin N → Fin n → List (Dig β)) →
    Fin N → Fin n → Equiv.Perm F.V0
  | 0, _ => fun i => i.elim0
  | N + 1, P => Fin.cases (fun a => cmatPiImg F X (P 0 a))
      (cmatPiRec (Nm.image X (P 0 0)) N fun i => P i.succ)

/-- The image after the stack. -/
def cmatImgRec : (X : Finset Q) → (N : ℕ) → (Fin N → Fin n → List (Dig β)) → Finset Q
  | X, 0, _ => X
  | X, N + 1, P => cmatImgRec (Nm.image X (P 0 0)) N fun i => P i.succ

theorem cmat_piRec_mem (hP : IsPisot β) (N : ℕ) (X : Finset Q) (P : Fin N → Fin n → List (Dig β))
    (v : Fin N) (a : Fin n) : cmatPiRec F X N P v a ∈ F.frameGroup := by
  induction N generalizing X with
  | zero => exact v.elim0
  | succ N ih =>
    refine Fin.cases ?_ (fun i => ?_) v
    · simp only [cmatPiRec, Fin.cases_zero]
      exact cmat_piImg_mem F hP _ _
    · simp only [cmatPiRec, Fin.cases_succ]
      exact ih _ _ i

theorem cmat_image_stk (N : ℕ) (X : Finset Q) (P : Fin N → Fin n → List (Dig β))
    (hX : CMatStkImg (Nm := Nm) X N P) (m : Fin N → Fin n) :
    Nm.image X (cmatStk N P m) = cmatImgRec (Nm := Nm) X N P := by
  induction N generalizing X with
  | zero => simp [cmatStk, cmatImgRec]
  | succ N ih =>
    simp only [cmatStk, cmatImgRec]
    rw [Nm.image_append, hX.1 (m 0)]
    exact ih _ _ hX.2 _

/-- Paper: c:matrix-cube (the stacked stages in frame coordinates). -/
theorem cmat_run_stk (hP : IsPisot β) (N : ℕ) (L : List (Dig β))
    (P : Fin N → Fin n → List (Dig β)) (hL : CMatCut F L)
    (hleg : ∀ m, LegalLF β (L ++ cmatStk N P m))
    (hX : CMatStkImg (Nm := Nm) (Nm.image Finset.univ L) N P) (m : Fin N → Fin n) {s : Q}
    (hs : s ∈ Nm.image Finset.univ L) :
    cmatRho F (Nm.run (cmatStk N P m) s) =
      cmatCompS N (cmatPiRec F (Nm.image Finset.univ L) N P) m (cmatRho F s) := by
  induction N generalizing L s with
  | zero => rfl
  | succ N ih =>
    have hβ : 1 < β := hP.2.1
    set a := m 0
    set L' := L ++ P 0 a
    have h0 : LegalLF β (L' ++ cmatStk N (fun i => P i.succ) fun i => m i.succ) := by
      have h := hleg m
      simp only [cmatStk] at h
      rw [← List.append_assoc] at h
      exact h
    have hLa : LegalLF β L' :=
      LegalLF.infix hβ (a := []) (b := L') (c := cmatStk N (fun i => P i.succ) fun i => m i.succ)
        (by rw [List.nil_append]; exact h0)
    have hL' : CMatCut F L' := cmat_cut_append F hL hLa
    have hleg' : ∀ m', LegalLF β (L' ++ cmatStk N (fun i => P i.succ) m') := by
      intro m'
      have h := hleg (Fin.cons a m')
      rwa [cmat_stk_cons, ← List.append_assoc] at h
    have himg : Nm.image Finset.univ L' = Nm.image (Nm.image Finset.univ L) (P 0 0) := by
      rw [Nm.image_append, hX.1 a]
    have hX' : CMatStkImg (Nm := Nm) (Nm.image Finset.univ L') N fun i => P i.succ := by
      rw [himg]; exact hX.2
    have hs' : Nm.run (P 0 a) s ∈ Nm.image Finset.univ L' := by
      rw [Nm.image_append]; exact Nm.run_mem_image _ hs
    have e1 := ih L' (fun i => P i.succ) hL' hleg' hX' (fun i => m i.succ) hs'
    have e2 : cmatRho F (Nm.run (P 0 a) s) =
        cmatPiImg F (Nm.image Finset.univ L) (P 0 a) (cmatRho F s) :=
      cmat_piImg_apply F hP hL hLa hs
    simp only [cmatStk, Nm.run_append]
    rw [e1, e2, himg]
    simp only [cmatCompS, cmatPiRec, Fin.cases_zero, Fin.cases_succ]
    rfl

/-- The final frame coordinate along a whole window word `L · stk(m) · H`. -/
theorem cmat_run_window (hP : IsPisot β) (N : ℕ) (L H : List (Dig β))
    (P : Fin N → Fin n → List (Dig β)) (hL : CMatCut F L)
    (hleg : ∀ m, LegalLF β (L ++ cmatStk N P m ++ H))
    (hX : CMatStkImg (Nm := Nm) (Nm.image Finset.univ L) N P) (m : Fin N → Fin n) (u : Q) :
    cmatRho F (Nm.run (L ++ cmatStk N P m ++ H) u) =
      cmatPiImg F (cmatImgRec (Nm := Nm) (Nm.image Finset.univ L) N P) H
        (cmatCompS N (cmatPiRec F (Nm.image Finset.univ L) N P) m (cmatRho F (Nm.run L u))) := by
  have hβ : 1 < β := hP.2.1
  have hlegS : ∀ m, LegalLF β (L ++ cmatStk N P m) := fun m =>
    LegalLF.infix hβ (a := []) (c := H) (by simpa using hleg m)
  have hcut : CMatCut F (L ++ cmatStk N P m) := cmat_cut_append F hL (hlegS m)
  have hs1 : Nm.run L u ∈ Nm.image Finset.univ L := Nm.run_mem_image _ (Finset.mem_univ u)
  have hs2 : Nm.run (cmatStk N P m) (Nm.run L u) ∈ Nm.image Finset.univ (L ++ cmatStk N P m) := by
    rw [Nm.image_append]; exact Nm.run_mem_image _ hs1
  have himg : Nm.image Finset.univ (L ++ cmatStk N P m) =
      cmatImgRec (Nm := Nm) (Nm.image Finset.univ L) N P := by
    rw [Nm.image_append]; exact cmat_image_stk N _ P hX m
  rw [Nm.run_append, Nm.run_append, cmat_piImg_apply F hP hcut (hleg m) hs2, himg,
    cmat_run_stk F hP N L P hL hlegS hX m hs1]

end GelfondSarnak.PisotNumeration
