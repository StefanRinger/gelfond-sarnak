import GelfondSarnak.PisotNumeration.CMatKForms
import GelfondSarnak.PisotNumeration.CMatKCond
import GelfondSarnak.PisotNumeration.CMatKStage
import GelfondSarnak.Pisot.FrameQuotient

/-!
# The reference words of the class states (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: the reference factor carries the
window `0^g · Lay(s) · R · 0^{g+K}` (low first) whose segments are the selected certificate words
`Y_e(s_e)`. The value of the window changes by `a A_e + τ β^{m_e} δ_e` at the depth of the slot `e`.

* `cmatK_lay_val`: the value of the layout changes slotwise.
* `cmatKRW`: the reference word (high first); `cmatK_RW_letters`, `cmatK_RW_length`,
  `cmatK_RW_guarded`, `cmatK_RW_delta` (the shift of a state change), `cmatK_RW_inj`.
* `cmatK_comp_pad`: the compensating words may be padded by copies of `z`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ}

/-- `n` zero letters. -/
noncomputable def cmatKZeros (β : ℝ) (n : ℕ) : List (Dig β) := List.replicate n ⟨0, Nat.succ_pos _⟩

theorem cmatK_zeros_val (n : ℕ) : valLF β (cmatKZeros β n) = 0 :=
  PisotFrame.valLF_replicate_zero β n _

theorem cmatK_zeros_length (n : ℕ) : (cmatKZeros β n).length = n := List.length_replicate

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
  (F : PisotFrame Nm β)

/-! ### The layout -/

theorem cmatK_lay_succ {ne : ℕ} (Y : Fin (ne + 1) → Bool → Bool → List (Dig β))
    (t : Fin (ne + 1) → List (Dig β)) (s : CMatKSt (ne + 1)) :
    cmatKLay F Y t s = cmatKSeg F (Y 0 (s 0).1 (s 0).2) (t 0) ++
      cmatKLay F (fun e => Y e.succ) (fun e => t e.succ) (fun e => s e.succ) := by
  simp [cmatKLay, List.ofFn_succ, cmatKSegs]

theorem cmatK_seg_length (Y Y' t : List (Dig β)) (h : Y'.length = Y.length) :
    (cmatKSeg F Y' t).length = (cmatKSeg F Y t).length := by
  simp [cmatKSeg, h]

theorem cmatK_seg_val (Y Y' t : List (Dig β)) (h : Y'.length = Y.length) :
    valLF β (cmatKSeg F Y' t) - valLF β (cmatKSeg F Y t) =
      β ^ (cmatReset F).length * (valLF β Y' - valLF β Y) := by
  unfold cmatKSeg
  simp only [List.append_assoc, valLF_append, h]
  ring

/-- The offset of the slot `e` in the layout. -/
def cmatKOff {ne : ℕ} (Y : Fin ne → Bool → Bool → List (Dig β)) (t : Fin ne → List (Dig β))
    (e : Fin ne) : ℕ :=
  (cmatKSegs F ((List.ofFn fun e => (Y e false false, t e)).take e)).length

theorem cmatK_off_zero {ne : ℕ} (Y : Fin (ne + 1) → Bool → Bool → List (Dig β))
    (t : Fin (ne + 1) → List (Dig β)) : cmatKOff F Y t 0 = 0 := by
  simp [cmatKOff, cmatKSegs]

theorem cmatK_off_succ {ne : ℕ} (Y : Fin (ne + 1) → Bool → Bool → List (Dig β))
    (t : Fin (ne + 1) → List (Dig β)) (e : Fin ne) :
    cmatKOff F Y t e.succ = (cmatKSeg F (Y 0 false false) (t 0)).length +
      cmatKOff F (fun e => Y e.succ) (fun e => t e.succ) e := by
  simp [cmatKOff, List.ofFn_succ, cmatKSegs]

theorem cmatK_lay_length {ne : ℕ} (Y : Fin ne → Bool → Bool → List (Dig β))
    (t : Fin ne → List (Dig β))
    (hY : ∀ e a b a' b', (Y e a' b').length = (Y e a b).length) (s s' : CMatKSt ne) :
    (cmatKLay F Y t s').length = (cmatKLay F Y t s).length := by
  induction ne with
  | zero => simp [cmatKLay, cmatKSegs]
  | succ ne ih =>
    rw [cmatK_lay_succ, cmatK_lay_succ, List.length_append, List.length_append,
      cmatK_seg_length F _ _ _ (hY 0 _ _ _ _),
      ih (fun e => Y e.succ) (fun e => t e.succ) (fun e => hY e.succ)]

/-- The value of the layout changes slotwise. -/
theorem cmatK_lay_val {ne : ℕ} (Y : Fin ne → Bool → Bool → List (Dig β))
    (t : Fin ne → List (Dig β))
    (hY : ∀ e a b a' b', (Y e a' b').length = (Y e a b).length) (s s' : CMatKSt ne) :
    valLF β (cmatKLay F Y t s') - valLF β (cmatKLay F Y t s) =
      ∑ e, β ^ (cmatKOff F Y t e + (cmatReset F).length) *
        (valLF β (Y e (s' e).1 (s' e).2) - valLF β (Y e (s e).1 (s e).2)) := by
  induction ne with
  | zero => simp [cmatKLay, cmatKSegs, valLF_nil]
  | succ ne ih =>
    have hl : (cmatKSeg F (Y 0 (s 0).1 (s 0).2) (t 0)).length =
        (cmatKSeg F (Y 0 false false) (t 0)).length := cmatK_seg_length F _ _ _ (hY 0 _ _ _ _)
    have hl' : (cmatKSeg F (Y 0 (s' 0).1 (s' 0).2) (t 0)).length =
        (cmatKSeg F (Y 0 false false) (t 0)).length := cmatK_seg_length F _ _ _ (hY 0 _ _ _ _)
    rw [cmatK_lay_succ, cmatK_lay_succ, valLF_append, valLF_append, hl, hl',
      Fin.sum_univ_succ, cmatK_off_zero]
    have h1 := cmatK_seg_val F (Y 0 (s 0).1 (s 0).2) (Y 0 (s' 0).1 (s' 0).2) (t 0)
      (hY 0 _ _ _ _)
    have h2 := ih (fun e => Y e.succ) (fun e => t e.succ) (fun e => hY e.succ)
      (fun e => s e.succ) (fun e => s' e.succ)
    simp only [cmatK_off_succ]
    have h4 : ∑ e : Fin ne, β ^ ((cmatKSeg F (Y 0 false false) (t 0)).length +
        cmatKOff F (fun e => Y e.succ) (fun e => t e.succ) e + (cmatReset F).length) *
        (valLF β (Y e.succ (s' e.succ).1 (s' e.succ).2) -
          valLF β (Y e.succ (s e.succ).1 (s e.succ).2)) =
        β ^ (cmatKSeg F (Y 0 false false) (t 0)).length *
          ∑ e : Fin ne, β ^ (cmatKOff F (fun e => Y e.succ) (fun e => t e.succ) e +
            (cmatReset F).length) * (valLF β (Y e.succ (s' e.succ).1 (s' e.succ).2) -
              valLF β (Y e.succ (s e.succ).1 (s e.succ).2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [add_assoc, pow_add]
      ring
    rw [h4, ← h2, zero_add]
    linear_combination h1

/-- Equal layouts have equal certificate words. -/
theorem cmatK_lay_inj {ne : ℕ} (Y : Fin ne → Bool → Bool → List (Dig β))
    (t : Fin ne → List (Dig β))
    (hY : ∀ e a b a' b', (Y e a' b').length = (Y e a b).length) {s s' : CMatKSt ne}
    (h : cmatKLay F Y t s = cmatKLay F Y t s') :
    ∀ e, Y e (s e).1 (s e).2 = Y e (s' e).1 (s' e).2 := by
  induction ne with
  | zero => exact fun e => e.elim0
  | succ ne ih =>
    rw [cmatK_lay_succ, cmatK_lay_succ] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (cmatK_seg_length F _ _ _ (hY 0 _ _ _ _)).symm
    have h0 : Y 0 (s 0).1 (s 0).2 = Y 0 (s' 0).1 (s' 0).2 := by
      unfold cmatKSeg at h1
      simp only [List.append_assoc, List.append_cancel_left_eq] at h1
      exact (List.append_inj h1 (hY 0 _ _ _ _).symm).1
    have hs := ih (fun e => Y e.succ) (fun e => t e.succ) (fun e => hY e.succ) h2
    intro e
    refine Fin.cases h0 (fun e => hs e) e

/-! ### The reference word -/

/-- The reference word of a state (high first): `0^g · Lay(s) · R · 0^{g+K}` read low first. -/
def cmatKRW {ne : ℕ} (Y : Fin ne → Bool → Bool → List (Dig β)) (t : Fin ne → List (Dig β))
    (K : ℕ) (s : CMatKSt ne) : List ℕ :=
  ((cmatKZeros β (g0 β) ++ cmatKLay F Y t s ++ cmatReset F ++ cmatKZeros β (g0 β + K)).map
    Fin.val).reverse

variable {ne : ℕ} (Y : Fin ne → Bool → Bool → List (Dig β)) (t : Fin ne → List (Dig β)) (K : ℕ)

theorem cmatK_RW_letters (s : CMatKSt ne) :
    cmatLetters β (cmatKRW F Y t K s) =
      cmatKZeros β (g0 β) ++ cmatKLay F Y t s ++ cmatReset F ++ cmatKZeros β (g0 β + K) :=
  cmatK_letters_val _

theorem cmatK_RW_length (hY : ∀ e a b a' b', (Y e a' b').length = (Y e a b).length)
    (s s' : CMatKSt ne) : (cmatKRW F Y t K s').length = (cmatKRW F Y t K s).length := by
  simp [cmatKRW, cmatK_lay_length F Y t hY s s']

theorem cmatK_zeros_fullLegal (hβ0 : 0 < β) (n : ℕ) : FullLegal β (cmatKZeros β n) := by
  intro c hc
  unfold cmatKZeros
  rw [List.map_replicate, List.reverse_replicate]
  exact legalFrom_zeros hβ0 (caps_mem hc).1 n

theorem cmatK_RW_guarded (hP : IsPisot β) (hY : ∀ e a b, FullLegal β (Y e a b))
    (ht : ∀ e, FullLegal β (t e)) (s : CMatKSt ne) : CCubeGuarded β (cmatKRW F Y t K s) := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  refine ⟨((cmatKLay F Y t s ++ cmatReset F ++ cmatKZeros β K).map Fin.val).reverse, ?_, ?_⟩
  · exact (((cmatK_lay_fullLegal F hP hY ht s).append (cmatK_fullLegal_reset F hP)).append
      (cmatK_zeros_fullLegal hβ0 K)).legalLF
  · unfold cmatKRW cmatKZeros
    simp only [List.map_append, List.reverse_append, List.map_replicate, List.reverse_replicate,
      List.append_assoc]
    rw [List.replicate_add]
    simp only [List.append_assoc]

theorem cmatK_RW_val (s : CMatKSt ne) :
    hornerR β (cmatKRW F Y t K s) = β ^ g0 β * valLF β (cmatKLay F Y t s) +
      β ^ (g0 β + (cmatKLay F Y t s).length) * valLF β (cmatReset F) := by
  rw [cmatKRW, ← valLF_eq_hornerR]
  simp only [valLF_append, cmatK_zeros_val, List.length_append, cmatK_zeros_length]
  ring

/-- The shift of a state change of the reference word. -/
theorem cmatK_RW_delta (hY : ∀ e a b a' b', (Y e a' b').length = (Y e a b).length) (rpos : ℕ)
    (s s' : CMatKSt ne) :
    ccubeKDelta β (rpos, cmatKRW F Y t K s, cmatKRW F Y t K s') =
      ∑ e, β ^ (g0 β + cmatKOff F Y t e + (cmatReset F).length) /
        β ^ (rpos + (cmatKRW F Y t K s).length) *
        (valLF β (Y e (s' e).1 (s' e).2) - valLF β (Y e (s e).1 (s e).2)) := by
  unfold ccubeKDelta
  simp only
  rw [cmatK_RW_val, cmatK_RW_val, cmatK_lay_length F Y t hY s s']
  have h := cmatK_lay_val F Y t hY s s'
  have e1 : β ^ g0 β * valLF β (cmatKLay F Y t s') + β ^ (g0 β + (cmatKLay F Y t s).length) *
      valLF β (cmatReset F) - (β ^ g0 β * valLF β (cmatKLay F Y t s) +
        β ^ (g0 β + (cmatKLay F Y t s).length) * valLF β (cmatReset F)) =
      β ^ g0 β * (valLF β (cmatKLay F Y t s') - valLF β (cmatKLay F Y t s)) := by ring
  rw [e1, h, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [add_assoc, pow_add]
  ring

/-- Distinct certificate words give distinct reference words. -/
theorem cmatK_RW_inj (hY : ∀ e a b a' b', (Y e a' b').length = (Y e a b).length)
    (hd : ∀ e a b a' b', Y e a b = Y e a' b' → a = a' ∧ b = b') :
    Function.Injective (cmatKRW F Y t K) := by
  intro s s' h
  unfold cmatKRW at h
  rw [List.reverse_inj] at h
  have h' := List.map_injective_iff.2 Fin.val_injective h
  simp only [List.append_assoc, List.append_cancel_left_eq, List.append_cancel_right_eq] at h'
  have hl := cmatK_lay_inj F Y t hY h'
  funext e
  obtain ⟨h1, h2⟩ := hd e _ _ _ _ (hl e)
  exact Prod.ext h1 h2

/-! ### Padding the compensating words -/

theorem cmatK_gAct_z (u : List (Dig β)) : F.gAct F.V0 (u ++ F.z) = F.gAct F.V0 u := by
  funext y
  unfold PisotFrame.gAct
  rw [cmatK_run_comp]
  exact F.fixes _ (F.run_z_mem _)

/-- `u` followed by `k` copies of `z`. -/
def cmatKPad (u : List (Dig β)) (k : ℕ) : List (Dig β) := u ++ (List.replicate k F.z).flatten

theorem cmatK_gAct_pad (u : List (Dig β)) (k : ℕ) :
    F.gAct F.V0 (cmatKPad F u k) = F.gAct F.V0 u := by
  induction k with
  | zero => simp [cmatKPad]
  | succ k ih =>
    rw [cmatKPad, List.replicate_succ', List.flatten_append, List.flatten_singleton,
      ← List.append_assoc, cmatK_gAct_z]
    exact ih

theorem cmatK_pad_fullLegal {u : List (Dig β)} (hu : FullLegal β u) (k : ℕ) :
    FullLegal β (cmatKPad F u k) := by
  induction k with
  | zero => simpa [cmatKPad] using hu
  | succ k ih =>
    rw [cmatKPad, List.replicate_succ', List.flatten_append, List.flatten_singleton,
      ← List.append_assoc]
    exact ih.append F.endsFull.fullLegal

theorem cmatK_pad_length (u : List (Dig β)) (k : ℕ) :
    (cmatKPad F u k).length = u.length + k * F.z.length := by
  simp [cmatKPad]

theorem cmatK_segsAct_pad (k : ℕ) (l : List (List (Dig β) × List (Dig β))) :
    cmatKSegsAct F (l.map fun p => (p.1, cmatKPad F p.2 k)) = cmatKSegsAct F l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, cmatKSegsAct, ih, cmatKSegAct, cmatK_gAct_pad]

/-- Paper: c:matrix-cube (padded compensating words compensate). -/
theorem cmatK_comp_pad {Y0 : Fin ne → List (Dig β)}
    (hcomp : ∀ e : Fin ne, CMatKComp F (t e) ((List.ofFn fun e => (Y0 e, t e)).drop (e + 1)))
    (k : ℕ) (e : Fin ne) :
    CMatKComp F (cmatKPad F (t e) k)
      ((List.ofFn fun e => (Y0 e, cmatKPad F (t e) k)).drop (e + 1)) := by
  have h := hcomp e
  unfold CMatKComp at h ⊢
  have e1 : (List.ofFn fun e => (Y0 e, cmatKPad F (t e) k)) =
      (List.ofFn fun e => (Y0 e, t e)).map fun p => (p.1, cmatKPad F p.2 k) := by
    rw [List.map_ofFn]; rfl
  rw [e1, ← List.map_drop, cmatK_segsAct_pad, cmatK_gAct_pad]
  exact h

end GelfondSarnak.PisotNumeration
