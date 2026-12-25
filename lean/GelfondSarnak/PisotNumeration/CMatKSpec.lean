import GelfondSarnak.PisotNumeration.CMatKWin

/-!
# The local class data at a centre (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: "Choose the contact edges at
separated sites. At the reference vertex the four reference words of every certificate; at every
other vertex an external window realising the `τ`-change, a reset, and below it an external
window realising the `a`-change; a reset above all windows."

`CMatKLoc` collects the data of one centre (places relative to the band top): the reference
word of every state, the families of external `A`- and `T`-windows and the reset places of every
slot, the top resets, their ranges and the elementary displacements. `cmatKC` are the window
conditions of the factors `Unit ⊕ ι'` (the reference factor `inl ()` and the others), and
`cmatK_specOK` checks `CMatKSpecOK`; `cmatK_uniq` is the uniqueness of the state.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

/-- The local data of the class at a centre. -/
structure CMatKLoc (ne : ℕ) where
  len : ℕ
  rpos : ℕ
  rword : (Fin ne → Bool × Bool) → List ℕ
  famA : Fin ne → Finset (ℕ × List ℕ × List ℕ)
  famT : Fin ne → Finset (ℕ × List ℕ × List ℕ)
  midR : Fin ne → Finset ℕ
  topR : Finset ℕ
  rngA : Fin ne → ℕ × ℕ
  rngT : Fin ne → ℕ × ℕ
  rngM : Fin ne → ℕ × ℕ
  rngTop : ℕ × ℕ
  dA : Fin ne → ℝ
  dT : Fin ne → ℝ
  rhf : List ℕ

variable {ne : ℕ}

/-- The class states. -/
abbrev CMatKSt (ne : ℕ) := Fin ne → Bool × Bool

/-- The displacement of a state. -/
def cmatKLD (L : CMatKLoc ne) (s : CMatKSt ne) : ℝ :=
  ∑ e, ((if (s e).1 then L.dA e else 0) + (if (s e).2 then L.dT e else 0))

/-- The reference condition. -/
def cmatKRefC (L : CMatKLoc ne) : CMatKCnd (CMatKSt ne) :=
  ⟨{(L.rpos, L.rword)}, cmatKLD L, L.rpos, L.rpos + (L.rword fun _ => (false, false)).length⟩

open Classical in
/-- The conditions of a nonreference factor: `none` the top reset, `(e, 0)` the `T`-window,
`(e, 1)` the reset and `(e, 2)` the `A`-window of the slot `e`. -/
def cmatKExtC (L : CMatKLoc ne) : Option (Fin ne × Fin 3) → CMatKCnd (CMatKSt ne)
  | none => ⟨L.topR.image fun q => (q, fun _ => L.rhf), fun _ => 0, L.rngTop.1, L.rngTop.2⟩
  | some (e, j) =>
    if j = 0 then
      ⟨(L.famT e).image fun ch => (ch.1, fun s => if (s e).2 then ch.2.2 else ch.2.1),
        fun s => if (s e).2 then L.dT e else 0, (L.rngT e).1, (L.rngT e).2⟩
    else if j = 1 then
      ⟨(L.midR e).image fun q => (q, fun _ => L.rhf), fun _ => 0, (L.rngM e).1, (L.rngM e).2⟩
    else
      ⟨(L.famA e).image fun ch => (ch.1, fun s => if (s e).1 then ch.2.2 else ch.2.1),
        fun s => if (s e).1 then L.dA e else 0, (L.rngA e).1, (L.rngA e).2⟩

/-- The condition index types of the factors `Unit ⊕ ι'`. -/
def CMatKKap (ne : ℕ) {ι' : Type} : Unit ⊕ ι' → Type
  | Sum.inl _ => Unit
  | Sum.inr _ => Option (Fin ne × Fin 3)

instance cmatKKap_fintype {ι' : Type} : ∀ i : Unit ⊕ ι', Fintype (CMatKKap ne i)
  | Sum.inl _ => inferInstanceAs (Fintype Unit)
  | Sum.inr _ => inferInstanceAs (Fintype (Option (Fin ne × Fin 3)))

instance cmatKKap_decEq {ι' : Type} : ∀ i : Unit ⊕ ι', DecidableEq (CMatKKap ne i)
  | Sum.inl _ => inferInstanceAs (DecidableEq Unit)
  | Sum.inr _ => inferInstanceAs (DecidableEq (Option (Fin ne × Fin 3)))

/-- The window conditions of all factors. -/
def cmatKC (L : CMatKLoc ne) {ι' : Type} :
    (i : Unit ⊕ ι') → CMatKKap ne i → CMatKCnd (CMatKSt ne)
  | Sum.inl _, _ => cmatKRefC L
  | Sum.inr _, k => cmatKExtC L k

variable (β : ℝ) in
/-- Validity of an external change family with displacement `d` in the range `r`. -/
def CMatKFamOK (F : Finset (ℕ × List ℕ × List ℕ)) (r : ℕ × ℕ) (d : ℝ) : Prop :=
  ∀ ch ∈ F, CCubeGuarded β ch.2.1 ∧ CCubeGuarded β ch.2.2 ∧ ch.2.2.length = ch.2.1.length ∧
    r.1 ≤ ch.1 ∧ ch.1 + ch.2.1.length ≤ r.2 ∧ ccubeKDelta β ch = d

variable (β : ℝ) in
/-- Validity of the local data. -/
def CMatKLocOK (L : CMatKLoc ne) : Prop :=
  ((∀ s, CCubeGuarded β (L.rword s)) ∧
      (∀ s s', (L.rword s').length = (L.rword s).length) ∧
      (∀ s, L.rpos + (L.rword s).length ≤ L.len) ∧
      (∀ s s', ccubeKDelta β (L.rpos, L.rword s, L.rword s') = cmatKLD L s' - cmatKLD L s) ∧
      Function.Injective L.rword) ∧
    CCubeGuarded β L.rhf ∧
    (∀ e, CMatKFamOK β (L.famA e) (L.rngA e) (L.dA e)) ∧
    (∀ e, CMatKFamOK β (L.famT e) (L.rngT e) (L.dT e)) ∧
    (∀ e, ∀ q ∈ L.midR e, (L.rngM e).1 ≤ q ∧ q + L.rhf.length ≤ (L.rngM e).2) ∧
    (∀ q ∈ L.topR, L.rngTop.1 ≤ q ∧ q + L.rhf.length ≤ L.rngTop.2) ∧
    (∀ e, (L.rngT e).1 ≤ (L.rngT e).2 ∧ (L.rngT e).2 ≤ (L.rngM e).1 ∧
      (L.rngM e).1 ≤ (L.rngM e).2 ∧ (L.rngM e).2 ≤ (L.rngA e).1 ∧ (L.rngA e).1 ≤ (L.rngA e).2 ∧
      L.rngTop.2 ≤ (L.rngT e).1 ∧ (L.rngA e).2 ≤ L.len) ∧ L.rngTop.1 ≤ L.rngTop.2 ∧
    L.rngTop.2 ≤ L.len ∧
    ∀ e e', e ≠ e' → (L.rngA e).2 ≤ (L.rngT e').1 ∨ (L.rngA e').2 ≤ (L.rngT e).1

section Valid

variable {β : ℝ}

theorem cmatK_delta_bool {p : ℕ} {P P' : List ℕ} (hlen : P'.length = P.length) {d : ℝ}
    (hd : ccubeKDelta β (p, P, P') = d) (u u' : Bool) :
    ccubeKDelta β (p, (if u then P' else P), (if u' then P' else P)) =
      (if u' then d else 0) - (if u then d else 0) := by
  cases u <;> cases u' <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, zero_sub,
    sub_self]
  · unfold ccubeKDelta; simp
  · exact hd
  · rw [← hd]; unfold ccubeKDelta; simp only; rw [hlen]; ring
  · unfold ccubeKDelta; simp

theorem cmatK_delta_const (p : ℕ) (P : List ℕ) : ccubeKDelta β (p, P, P) = 0 := by
  unfold ccubeKDelta; simp

theorem cmatK_famC_ok {F : Finset (ℕ × List ℕ × List ℕ)} {r : ℕ × ℕ} {d : ℝ}
    (hF : CMatKFamOK β F r d) (e : Fin ne) (sel : Bool × Bool → Bool) :
    CMatKCndOK β (⟨F.image fun ch => (ch.1, fun s => if sel (s e) then ch.2.2 else ch.2.1),
      fun s => if sel (s e) then d else 0, r.1, r.2⟩ : CMatKCnd (CMatKSt ne)) := by
  classical
  intro a ha
  obtain ⟨ch, hch, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨g1, g2, hlen, hlo, hhi, hd⟩ := hF ch hch
  refine ⟨fun s => ?_, fun s s' => ?_, fun s => ?_, fun s s' => ?_⟩
  · dsimp only; split_ifs <;> assumption
  · dsimp only; split_ifs <;> simp [hlen]
  · dsimp only
    split_ifs
    · exact ⟨hlo, by rw [hlen]; exact hhi⟩
    · exact ⟨hlo, hhi⟩
  · exact cmatK_delta_bool hlen hd _ _

theorem cmatK_resetC_ok {R : Finset ℕ} {r : ℕ × ℕ} {P : List ℕ} (hP : CCubeGuarded β P)
    (hR : ∀ q ∈ R, r.1 ≤ q ∧ q + P.length ≤ r.2) :
    CMatKCndOK β (⟨R.image fun q => (q, fun _ => P), fun _ => 0, r.1, r.2⟩ :
      CMatKCnd (CMatKSt ne)) := by
  classical
  intro a ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
  exact ⟨fun _ => hP, fun _ _ => rfl, fun _ => hR q hq, fun _ _ => by
    rw [sub_self]; exact cmatK_delta_const q P⟩

/-- The conditions of the local data are valid. -/
theorem cmatK_specOK {L : CMatKLoc ne} (hL : CMatKLocOK β L) (ι' : Type) :
    CMatKSpecOK β L.len (cmatKLD L) (cmatKC L (ι' := ι')) := by
  classical
  obtain ⟨⟨r1, r2, r3, r4, -⟩, hR, hA, hT, hM, hTop, hord, hTop1, hTop2, hslot⟩ := hL
  -- the ranges of the slot conditions lie in the slot
  have hslotr : ∀ (e : Fin ne) (j : Fin 3), (L.rngT e).1 ≤ (cmatKExtC L (some (e, j))).lo ∧
      (cmatKExtC L (some (e, j))).hi ≤ (L.rngA e).2 := by
    intro e j
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hord e
    fin_cases j <;> simp [cmatKExtC] <;> omega
  intro i
  cases i with
  | inl u =>
    refine ⟨fun k => ⟨?_, ?_⟩, fun k k' hk => ?_, fun s => ?_⟩
    · intro a ha
      simp only [cmatKC, cmatKRefC, Finset.mem_singleton] at ha ⊢
      subst ha
      exact ⟨r1, r2, fun s => ⟨le_rfl, by rw [r2]⟩, r4⟩
    · exact r3 _
    · change Unit at k k'
      exact absurd (Subsingleton.elim k k') hk
    · change ∑ k : Unit, (cmatKRefC L).disp s = cmatKLD L s
      simp [cmatKRefC]
  | inr i' =>
    simp only [cmatKC]
    refine ⟨fun k => ⟨?_, ?_⟩, fun k k' hk => ?_, fun s => ?_⟩
    · rcases k with _ | ⟨e, j⟩
      · exact cmatK_resetC_ok hR hTop
      · fin_cases j
        · exact cmatK_famC_ok (hT e) e Prod.snd
        · exact cmatK_resetC_ok hR (hM e)
        · exact cmatK_famC_ok (hA e) e Prod.fst
    · rcases k with _ | ⟨e, j⟩
      · exact hTop2
      · have h1 := (hslotr e j).2
        have h2 := (hord e).2.2.2.2.2.2
        exact le_trans h1 h2
    · rcases k with _ | ⟨e, j⟩ <;> rcases k' with _ | ⟨e', j'⟩
      · exact absurd rfl hk
      · left
        have h1 := (hslotr e' j').1
        have h2 := (hord e').2.2.2.2.2.1
        exact le_trans h2 h1
      · right
        have h1 := (hslotr e j).1
        have h2 := (hord e).2.2.2.2.2.1
        exact le_trans h2 h1
      · by_cases he : e = e'
        · subst he
          have hj : j ≠ j' := fun h => hk (by rw [h])
          obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hord e
          fin_cases j <;> fin_cases j' <;> simp [cmatKExtC] at hj ⊢ <;> omega
        · rcases hslot e e' he with h | h
          · left
            exact le_trans (hslotr e j).2 (le_trans h (hslotr e' j').1)
          · right
            exact le_trans (hslotr e' j').2 (le_trans h (hslotr e j).1)
    · change ∑ k : Option (Fin ne × Fin 3), (cmatKExtC L k).disp s = cmatKLD L s
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp only [cmatKExtC, Fin.sum_univ_three, cmatKLD]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_add, add_zero]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring

/-- The state is unique: the reference factor carries the reference word of the state. -/
theorem cmatK_uniq [Fact (IsIntegral ℤ β)] (hP : IsPisot β) {L : CMatKLoc ne}
    (hL : CMatKLocOK β L) {ι' : Type} {n N : ℕ} {pt : CTorV β → Unit ⊕ ι' → CTorV β}
    {b : Fin N → ℕ} :
    ∀ q v s s', CMatKDom n (pt q) (cmatKC L) (b v) s →
      CMatKDom n (pt q) (cmatKC L) (b v) s' → s = s' := by
  intro q v s s' h h'
  obtain ⟨a, ha, hw⟩ := h (Sum.inl ()) ()
  obtain ⟨a', ha', hw'⟩ := h' (Sum.inl ()) ()
  simp only [cmatKC, cmatKRefC, Finset.mem_singleton] at ha ha'
  subst ha; subst ha'
  obtain ⟨w, hwm⟩ := ccubeK_codings_exist hP n (pt q (Sum.inl ()))
  exact hL.1.2.2.2.2 (ccubeK_has_unique (hL.1.2.1 s s') (hw w hwm) (hw' w hwm))

end Valid

end GelfondSarnak.PisotNumeration
