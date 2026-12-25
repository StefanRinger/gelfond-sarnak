import GelfondSarnak.PisotNumeration.CMatKCert

/-!
# Certificate layouts and the class condition (`c:contact-edges`, `c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "Use the four-word local arrays
of all certificates in one class"; Lemma `c:contact-edges`: "Taking all conjugates therefore
includes every defining normal generator of `K`."

A class state `s : Fin n_e → Bool × Bool` selects in every slot `e` one of the four words
`Y_e(a, τ)` of the certificate `e`; the reference window is the concatenation of the segments
`R · Y_e(s_e) · z · t_e · z` (`cmatKLay`), with compensating words `t_e` chosen so that the
slots above `e` act trivially on the conjugating element (`cmatK_comp_exists`). Then for every
slot the four states differing only at `e` give the four-fold product `X c_e X⁻¹` with `X`
independent of `e`, and the class condition `CMatGen` follows (`cmatK_class_gen`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

theorem cmatK_ofFn_update {α : Type*} {n : ℕ} (f : Fin n → α) (e : Fin n) (x : α) :
    List.ofFn (Function.update f e x) =
      (List.ofFn f).take e ++ x :: (List.ofFn f).drop (e + 1) := by
  have he := e.2
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_take, List.length_cons,
      List.length_drop]
    omega
  · intro i h1 h2
    rw [List.getElem_ofFn]
    rcases lt_trichotomy i e with h | h | h
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn]
      rw [Function.update_of_ne]
      intro h'; rw [← h'] at h; exact lt_irrefl _ h
    · rw [List.getElem_append_right (by simp; omega)]
      have : i - (List.take (↑e) (List.ofFn f)).length = 0 := by
        simp only [List.length_take, List.length_ofFn]; omega
      simp only [this, List.getElem_cons_zero]
      have hi : (⟨i, by simpa using h1⟩ : Fin n) = e := Fin.ext h
      rw [hi, Function.update_self]
    · rw [List.getElem_append_right (by simp; omega)]
      have hlen : (List.take (↑e) (List.ofFn f)).length = e := by simp
      rw [List.getElem_cons, dite_eq_right (by omega), List.getElem_drop, List.getElem_ofFn,
        Function.update_of_ne]
      · congr 1; ext; simp only [hlen]; omega
      · intro h'; rw [← h'] at h; exact lt_irrefl _ h

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β)

/-- Compensating words: `t_e` acts at `V₀` by `ζ⁻¹ g(V₀, Y_{e+1})⁻¹`, and `t_{top} = 1`. -/
theorem cmatK_comp_exists (hP : IsPisot β) {ne : ℕ} (Y0 : Fin ne → List (Dig β))
    (hY0 : ∀ e, FullLegal β (Y0 e)) :
    ∃ t : Fin ne → List (Dig β), (∀ e, FullLegal β (t e)) ∧
      ∀ e : Fin ne, CMatKComp F (t e) ((List.ofFn fun e => (Y0 e, t e)).drop (e + 1)) := by
  have hw : ∀ e : Fin ne, ∃ s, FullLegal β s ∧ F.toPerm (F.gAct F.V0 s) =
      if h : e.val + 1 < ne then
        (cmatKZeta F)⁻¹ * (F.toPerm (F.gAct F.V0 (Y0 ⟨e.val + 1, h⟩)))⁻¹ else 1 := by
    intro e
    apply F.exists_word_of_mem
    split_ifs
    · exact F.frameGroup.mul_mem (F.frameGroup.inv_mem (cmatK_zeta_mem F hP))
        (F.frameGroup.inv_mem (cmatK_gAct_mem F (hY0 _)))
    · exact F.frameGroup.one_mem
  choose t ht hgt using hw
  refine ⟨t, ht, ?_⟩
  set l := List.ofFn fun e => (Y0 e, t e) with hl
  have hlen : l.length = ne := by simp [hl]
  suffices H : ∀ k : ℕ, ∀ e : Fin ne, e.val + 1 + k = ne → CMatKComp F (t e) (l.drop (e + 1)) from
    fun e => H (ne - (e.val + 1)) e (by omega)
  intro k
  induction k with
  | zero =>
    intro e he
    have hd : l.drop (e + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have hg := hgt e
    simp only [show ¬(e.val + 1 < ne) by omega, ↓reduceDIte] at hg
    rw [hd]
    unfold CMatKComp
    rw [hg]
    simp [cmatKSegsAct]
  | succ k ih =>
    intro e he
    have hlt : e.val + 1 < ne := by omega
    set e' : Fin ne := ⟨e.val + 1, hlt⟩ with he'
    have hd : l.drop (e + 1) = (Y0 e', t e') :: l.drop (e' + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      simp [hl, he']
    have hg := hgt e
    simp only [hlt, ↓reduceDIte] at hg
    have hih := ih e' (by simp [he']; omega)
    rw [hd]
    unfold CMatKComp at hih ⊢
    simp only [cmatKSegsAct, cmatKSegAct]
    rw [hg]
    calc cmatKSegsAct F (List.drop (↑e' + 1) l) *
          (cmatKZeta F * F.toPerm (F.gAct F.V0 (t e')) * F.toPerm (F.gAct F.V0 (Y0 e'))) *
          cmatKZeta F * ((cmatKZeta F)⁻¹ * (F.toPerm (F.gAct F.V0 (Y0 e')))⁻¹)
        = cmatKSegsAct F (List.drop (↑e' + 1) l) * cmatKZeta F *
            F.toPerm (F.gAct F.V0 (t e')) := by group
      _ = cmatKZeta F := hih

/-- The reference window of a class state: the segments of the selected certificate words. -/
def cmatKLay {ne : ℕ} (Y : Fin ne → Bool → Bool → List (Dig β)) (t : Fin ne → List (Dig β))
    (s : Fin ne → Bool × Bool) : List (Dig β) :=
  cmatKSegs F (List.ofFn fun e => (Y e (s e).1 (s e).2, t e))

/-- The state with all slots at `(0, 0)` but slot `e` at `(a, b)`. -/
def cmatKSt {ne : ℕ} (e : Fin ne) (a b : Bool) : Fin ne → Bool × Bool :=
  Function.update (fun _ => (false, false)) e (a, b)

theorem cmatK_lay_st {ne : ℕ} (Y : Fin ne → Bool → Bool → List (Dig β))
    (t : Fin ne → List (Dig β)) (e : Fin ne) (a b : Bool) :
    cmatKLay F Y t (cmatKSt e a b) = cmatKSegs F
      ((List.ofFn fun e => (Y e false false, t e)).take e ++ (Y e a b, t e) ::
        (List.ofFn fun e => (Y e false false, t e)).drop (e + 1)) := by
  unfold cmatKLay
  rw [← cmatK_ofFn_update]
  congr 2
  funext e'
  by_cases h : e' = e
  · subst h; simp [cmatKSt]
  · simp [cmatKSt, Function.update_of_ne h]

theorem cmatK_lay_fullLegal (hP : IsPisot β) {ne : ℕ} {Y : Fin ne → Bool → Bool → List (Dig β)}
    (hY : ∀ e a b, FullLegal β (Y e a b)) {t : Fin ne → List (Dig β)}
    (ht : ∀ e, FullLegal β (t e)) (s : Fin ne → Bool × Bool) :
    FullLegal β (cmatKLay F Y t s) := by
  refine cmatK_fullLegal_segs F hP _ fun p hp => ?_
  obtain ⟨e, rfl⟩ := List.mem_ofFn.1 hp
  exact ⟨hY _ _ _, ht e⟩

/-- Paper: c:contact-edges (colour form: a certificate class satisfies the class condition). -/
theorem cmatK_class_gen (hP : IsPisot β) {ne n : ℕ} (Y : Fin ne → Bool → Bool → List (Dig β))
    (hY : ∀ e a b, FullLegal β (Y e a b))
    (hK : F.frameK ≤ Subgroup.closure (Set.range fun e => F.certGen (Y e)))
    (t : Fin ne → List (Dig β)) (ht : ∀ e, FullLegal β (t e))
    (hcomp : ∀ e : Fin ne,
      CMatKComp F (t e) ((List.ofFn fun e => (Y e false false, t e)).drop (e + 1)))
    {c f₁ f₂ : List (Dig β)} (hc : CMatCut F c)
    (hleg : ∀ s, LegalLF β (c ++ (f₁ ++ cmatKLay F Y t s ++ f₂)))
    {V₂ : Type*} (σ : Fin n → Equiv.Perm F.V0) (τ : Fin n → Equiv.Perm V₂)
    (mem : Fin ne → Bool → Bool → Fin n)
    (hσ : ∀ e a b, σ (mem e a b) = cmatPi F c (f₁ ++ cmatKLay F Y t (cmatKSt e a b) ++ f₂))
    (hτ : ∀ e, τ (mem e true true) * (τ (mem e true false))⁻¹ *
      (τ (mem e false false) * (τ (mem e false true))⁻¹) = 1) :
    CMatGen F.frameK (fun a => (σ a)⁻¹) (fun a => (τ a)⁻¹) := by
  set X := cmatPiImg F F.V0 f₂ * cmatKZeta F with hX
  have hXm : X ∈ F.frameGroup :=
    F.frameGroup.mul_mem (cmat_piImg_mem F hP _ _) (cmatK_zeta_mem F hP)
  refine cmatK_gen_crit F.frameK _ hK X (fun k hk => ?_) σ τ fun e =>
    ⟨mem e true true, mem e true false, mem e false false, mem e false true, ?_, hτ e⟩
  · have := F.conj_mem_frameK (F.frameGroup.inv_mem hXm) hk
    simpa using this
  · set l := List.ofFn fun e => (Y e false false, t e) with hl
    have hlf : ∀ p ∈ l, FullLegal β p.1 ∧ FullLegal β p.2 := by
      intro p hp
      obtain ⟨e, rfl⟩ := List.mem_ofFn.1 hp
      exact ⟨hY _ _ _, ht e⟩
    have hA : ∀ p ∈ l.take e, FullLegal β p.1 ∧ FullLegal β p.2 :=
      fun p hp => hlf p (List.mem_of_mem_take hp)
    have hB : ∀ p ∈ l.drop (e + 1), FullLegal β p.1 ∧ FullLegal β p.2 :=
      fun p hp => hlf p (List.mem_of_mem_drop hp)
    have hs : ∀ a b, σ (mem e a b) = X * F.toPerm (F.gAct F.V0 (Y e a b)) *
        (cmatKSegsAct F (l.take e) * cmatPi F c f₁) := by
      intro a b
      have hlg := hleg (cmatKSt e a b)
      rw [hσ, cmatK_lay_st] at *
      rw [cmatK_ref_act F hP hc _ _ hA hB (hY e a b) (ht e) (hcomp e) hlg, hX]
    rw [hs, hs, hs, hs]
    exact cmatK_ref_four F X _ (Y e)

end GelfondSarnak.PisotNumeration
