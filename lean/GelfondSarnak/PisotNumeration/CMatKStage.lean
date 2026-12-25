import GelfondSarnak.PisotNumeration.CMatKLayout

/-!
# The class condition for the stage permutations (`c:contact-edges`, `c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "For the selected tuple actions
`T_{e,a,τ}` put `L_{e,a} = T_{e,a,1} T_{e,a,0}^{-1}`. The lower common path cancels; external
actions of `L_{e,a}` are independent of `a`. … Thus `L_{e,1} L_{e,0}^{-1}` is the identity except
at the full reference vertex … These generate a group containing `K`."

The stage permutation `π_v(a)` of `cmatStages` is the frame action of the stage word at the cut
`L · P_0(0) ⋯ P_{v−1}(0)` (`cmatK_piRec_eq`). If at the reference factor the stage words are the
certificate layouts of the class states and at every other factor the four states of each slot
differ only in an `a`-window below a reset and a `τ`-window above it, then the class condition
`CMatGen` holds at the centre (`cmatK_stages_gen`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

/-- The stack of the stages below `v`, all at the member `0`. -/
def cmatKPre {α : Type*} {n : ℕ} [NeZero n] :
    (N : ℕ) → (Fin N → Fin n → List α) → Fin N → List α
  | 0, _, v => v.elim0
  | N + 1, P, v => if h : v = 0 then [] else P 0 0 ++ cmatKPre N (fun i => P i.succ) (v.pred h)

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β) {n : ℕ} [NeZero n]

/-- The stage permutation is the frame action at the explicit cut below the stage. -/
theorem cmatK_piRec_eq (hP : IsPisot β) (N : ℕ) (L : List (Dig β))
    (P : Fin N → Fin n → List (Dig β)) (hL : CMatCut F L)
    (hleg : ∀ m, LegalLF β (L ++ cmatStk N P m))
    (hX : CMatStkImg (Nm := Nm) (Nm.image Finset.univ L) N P) (v : Fin N) (a : Fin n) :
    CMatCut F (L ++ cmatKPre N P v) ∧ LegalLF β (L ++ cmatKPre N P v ++ P v a) ∧
      cmatPiRec F (Nm.image Finset.univ L) N P v a = cmatPi F (L ++ cmatKPre N P v) (P v a) := by
  have hβ : 1 < β := hP.2.1
  induction N generalizing L with
  | zero => exact v.elim0
  | succ N ih =>
    have hla : ∀ a', LegalLF β (L ++ P 0 a') := by
      intro a'
      have h := hleg (Fin.cons a' (fun _ => 0))
      rw [cmat_stk_cons, ← List.append_assoc] at h
      exact LegalLF.infix hβ (a := []) (c := _) (by simpa using h)
    by_cases hv : v = 0
    · subst hv
      refine ⟨by simpa [cmatKPre] using hL, by simpa [cmatKPre] using hla a, ?_⟩
      simp only [cmatPiRec, Fin.cases_zero, cmatKPre, dite_true, List.append_nil]
      exact cmat_piImg_eq F hP hL (hla a)
    · obtain ⟨v', rfl⟩ := Fin.exists_succ_eq.2 hv
      set L' := L ++ P 0 0 with hL'd
      have hL' : CMatCut F L' := cmat_cut_append F hL (hla 0)
      have hleg' : ∀ m', LegalLF β (L' ++ cmatStk N (fun i => P i.succ) m') := by
        intro m'
        have h := hleg (Fin.cons 0 m')
        rwa [cmat_stk_cons, ← List.append_assoc] at h
      have himg : Nm.image Finset.univ L' = Nm.image (Nm.image Finset.univ L) (P 0 0) := by
        rw [hL'd, Nm.image_append]
      have hX' : CMatStkImg (Nm := Nm) (Nm.image Finset.univ L') N fun i => P i.succ := by
        rw [himg]; exact hX.2
      obtain ⟨h1, h2, h3⟩ := ih L' (fun i => P i.succ) hL' hleg' hX' v'
      have hpre : cmatKPre (N + 1) P v'.succ = P 0 0 ++ cmatKPre N (fun i => P i.succ) v' := by
        simp [cmatKPre, Fin.succ_ne_zero]
      rw [hpre, ← List.append_assoc]
      refine ⟨h1, h2, ?_⟩
      simp only [cmatPiRec, Fin.cases_succ]
      rw [← himg]
      exact h3

/-- The four-fold product of `piCongrRight` families. -/
theorem cmatK_piCongr_four {ι : Type*} [DecidableEq ι] {V : Type*}
    (f : Bool → Bool → ι → Equiv.Perm V) :
    Equiv.piCongrRight (f true true) * (Equiv.piCongrRight (f true false))⁻¹ *
        (Equiv.piCongrRight (f false false) * (Equiv.piCongrRight (f false true))⁻¹) =
      Equiv.piCongrRight fun i =>
        f true true i * (f true false i)⁻¹ * (f false false i * (f false true i)⁻¹) := by
  ext g i
  simp [Equiv.Perm.mul_apply, Equiv.piCongrRight_apply]

open Classical in
/-- Paper: c:contact-edges (colour form: the class condition for the stage permutations at a
centre whose reference stage words are certificate layouts and whose other stage words separate
the `a`- and `τ`-windows of every slot by a reset). -/
theorem cmatK_stages_gen (hP : IsPisot β) {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (L : ι → List (Dig β)) (P : ι → Fin N → Fin n → List (Dig β)) (i₀ : ι)
    (hL : ∀ i, CMatCut F (L i)) (hleg : ∀ i m, LegalLF β (L i ++ cmatStk N (P i) m))
    (hX : ∀ i, CMatStkImg (Nm := Nm) (Nm.image Finset.univ (L i)) N (P i)) (v : Fin N)
    {ne : ℕ} (Y : Fin ne → Bool → Bool → List (Dig β)) (hY : ∀ e a b, FullLegal β (Y e a b))
    (hK : F.frameK ≤ Subgroup.closure (Set.range fun e => F.certGen (Y e)))
    (t : Fin ne → List (Dig β)) (ht : ∀ e, FullLegal β (t e))
    (hcomp : ∀ e : Fin ne,
      CMatKComp F (t e) ((List.ofFn fun e => (Y e false false, t e)).drop (e + 1)))
    (enc : (Fin ne → Bool × Bool) → Fin n) {f₁ f₂ : List (Dig β)}
    (href : ∀ s, P i₀ v (enc s) = f₁ ++ cmatKLay F Y t s ++ f₂)
    (hext : ∀ i, i ≠ i₀ → ∀ e : Fin ne, ∃ (Lo M₁ M₂ Hi : List (Dig β)) (A T : Bool → List (Dig β)),
      ∀ a b, P i v (enc (cmatKSt e a b)) = Lo ++ A a ++ M₁ ++ cmatReset F ++ M₂ ++ T b ++ Hi) :
    CMatGen F.frameK (fun a => (cmatStages F N L P i₀ v a).1⁻¹)
      (fun a => (cmatStages F N L P i₀ v a).2⁻¹) := by
  have hrec := fun i a => cmatK_piRec_eq F hP N (L i) (P i) (hL i) (hleg i) (hX i) v a
  set c₀ := L i₀ ++ cmatKPre N (P i₀) v with hc₀
  have hc₀cut : CMatCut F c₀ := (hrec i₀ 0).1
  refine cmatK_class_gen F hP Y hY hK t ht hcomp (c := c₀) (f₁ := f₁) (f₂ := f₂) hc₀cut
    (fun s => ?_) _ _ (fun e a b => enc (cmatKSt e a b)) (fun e a b => ?_) (fun e => ?_)
  · have h := (hrec i₀ (enc s)).2.1
    rw [href s, ← hc₀] at h
    simpa [List.append_assoc] using h
  · simp only [cmatStages]
    rw [(hrec i₀ _).2.2, href]
  · simp only [cmatStages]
    refine (cmatK_piCongr_four (f := fun a b i => if i = i₀ then (1 : Equiv.Perm F.V0) else
      cmatPiRec F (Nm.image Finset.univ (L i)) N (P i) v (enc (cmatKSt e a b)))).trans ?_
    refine Equiv.Perm.ext fun g => funext fun i => ?_
    rw [Equiv.piCongrRight_apply, Equiv.Perm.one_apply]
    by_cases hi : i = i₀
    · subst hi; simp
    · obtain ⟨Lo, M₁, M₂, Hi, A, T, hw⟩ := hext i hi e
      have h4 := cmatK_four_trivial F hP (c := L i ++ cmatKPre N (P i) v) (Lo := Lo) (M₁ := M₁)
        (M₂ := M₂) (Hi := Hi) A T (fun a b => by
          have h := (hrec i (enc (cmatKSt e a b))).2.1
          rw [hw a b] at h
          simpa [List.append_assoc] using h)
      simp only [Pi.map_apply, hi, ↓reduceIte]
      rw [(hrec i _).2.2, (hrec i _).2.2, (hrec i _).2.2, (hrec i _).2.2, hw, hw, hw, hw, h4]
      rfl

end GelfondSarnak.PisotNumeration
