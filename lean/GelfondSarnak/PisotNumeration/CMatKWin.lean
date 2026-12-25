import GelfondSarnak.PisotNumeration.CMatKBand

/-!
# Windows of the band words (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: the stage word of a centre is
the old word with the windows of the class replaced by the patterns of the member.

* `cmatK_dig_win`, `cmatK_LF_win`: inside the window of a condition the digits (letters) are the
  pattern of the state of the centre;
* `cmatK_dig_congr_win`: on the band of `v`, two state assignments give the same digit at `q` if
  the patterns of every window containing `q` agree;
* `cmatK_letters_val`: `cmatLetters` inverts the high-first digit list of a low-first word.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

theorem cmatK_letters_val {β : ℝ} (w : List (Dig β)) :
    cmatLetters β ((w.map Fin.val).reverse) = w := by
  unfold cmatLetters toLetters
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply, id]
  exact Fin.ext (digitLetter_val (Nat.lt_succ_iff.1 d.isLt))

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable {ι St : Type} {κ : ι → Type} {N n len : ℕ}
  {pt : CTorV β → ι → CTorV β} {C : (i : ι) → κ i → CMatKCnd St} {b : Fin N → ℕ}
  {D : St → ℝ}

theorem cmatK_win_eq [Inhabited St] [∀ i, Fintype (κ i)] (hC : CMatKSpecOK β len D C)
    (hbd : ∀ v v', v ≠ v' → b v + len ≤ b v' ∨ b v' + len ≤ b v) {x : CTorV β} {i : ι}
    {p p' : Fin N × κ i} (hp : p.1 ∈ cmatKAct n pt C b x) (hp' : p'.1 ∈ cmatKAct n pt C b x)
    {q : ℕ} (hq : CMatKIn (cmatKWin n pt C b x i p) q)
    (hq' : CMatKIn (cmatKWin n pt C b x i p') q) : p = p' := by
  obtain ⟨v, k⟩ := p
  obtain ⟨v', k'⟩ := p'
  have hb := cmatK_win_band hC hp hq
  have hb' := cmatK_win_band hC hp' hq'
  dsimp only at hb hb'
  have hv : v = v' := by
    by_contra hne
    rcases hbd v v' hne with h | h <;> omega
  subst hv
  by_contra hne
  have hk : k ≠ k' := fun h => hne (by rw [h])
  obtain ⟨-, -, g3, -, -⟩ := cmatK_wit_valid hC hp i k
  obtain ⟨-, -, g3', -, -⟩ := cmatK_wit_valid hC hp' i k'
  have h1 := g3 (cmatKCur n pt C b v x)
  have h2 := g3' (cmatKCur n pt C b v x)
  unfold CMatKIn cmatKWin at hq hq'
  dsimp only at hq hq' h1 h2
  rcases (hC i).2.1 k k' hk with h | h <;> omega

/-- Inside the window of a condition the digit is the pattern of the state. -/
theorem cmatK_dig_win [Inhabited St] [∀ i, Fintype (κ i)] (hC : CMatKSpecOK β len D C)
    (hbd : ∀ v v', v ≠ v' → b v + len ≤ b v' ∨ b v' + len ≤ b v) {x : CTorV β} {i : ι}
    {v : Fin N} (hv : v ∈ cmatKAct n pt C b x) (k : κ i) (σ : Fin N → St) {j : ℕ}
    (hj : j < ((cmatKWit n pt C b x i k v).2 (cmatKCur n pt C b v x)).length) :
    cmatKDig n pt C b x i σ (b v + (cmatKWit n pt C b x i k v).1 + j) =
      ccubeAt ((cmatKWit n pt C b x i k v).2 (σ v)) j := by
  classical
  have hin : CMatKIn (cmatKWin n pt C b x i (v, k)) (b v + (cmatKWit n pt C b x i k v).1 + j) := by
    unfold CMatKIn cmatKWin; dsimp only; omega
  have hex : ∃ p : Fin N × κ i, p.1 ∈ cmatKAct n pt C b x ∧
      CMatKIn (cmatKWin n pt C b x i p) (b v + (cmatKWit n pt C b x i k v).1 + j) :=
    ⟨(v, k), hv, hin⟩
  unfold cmatKDig
  rw [dite_eq_left hex]
  have hp : hex.choose = (v, k) :=
    cmatK_win_eq hC hbd hex.choose_spec.1 hv hex.choose_spec.2 hin
  rw [hp]
  dsimp only
  congr 1
  omega

/-- The letters of a window are the pattern of the state. -/
theorem cmatK_LF_win [Inhabited St] [∀ i, Fintype (κ i)] (hC : CMatKSpecOK β len D C)
    (hbd : ∀ v v', v ≠ v' → b v + len ≤ b v' ∨ b v' + len ≤ b v) {x : CTorV β} {i : ι}
    {v : Fin N} (hv : v ∈ cmatKAct n pt C b x) (k : κ i) (σ : Fin N → St) :
    cmatKLF β (cmatKDig n pt C b x i σ) (b v + (cmatKWit n pt C b x i k v).1)
        ((cmatKWit n pt C b x i k v).2 (σ v)).length =
      cmatLetters β ((cmatKWit n pt C b x i k v).2 (σ v)) := by
  refine cmatK_LF_pattern fun j hj => ?_
  have hlen := (cmatK_wit_valid hC hv i k).2.1 (cmatKCur n pt C b v x) (σ v)
  exact cmatK_dig_win hC hbd hv k σ (by omega)

/-- Two state assignments agree at a place of the band of `v` if the patterns of the windows
containing it agree. -/
theorem cmatK_dig_congr_win [Inhabited St] [∀ i, Fintype (κ i)] (hC : CMatKSpecOK β len D C)
    (hbd : ∀ v v', v ≠ v' → b v + len ≤ b v' ∨ b v' + len ≤ b v) {x : CTorV β} {i : ι}
    {v : Fin N} {q : ℕ} (hq1 : b v ≤ q) (hq2 : q < b v + len) {σ σ' : Fin N → St}
    (h : ∀ k, CMatKIn (cmatKWin n pt C b x i (v, k)) q →
      (cmatKWit n pt C b x i k v).2 (σ v) = (cmatKWit n pt C b x i k v).2 (σ' v)) :
    cmatKDig n pt C b x i σ q = cmatKDig n pt C b x i σ' q := by
  classical
  unfold cmatKDig
  split_ifs with hex
  · have hb := cmatK_win_band hC hex.choose_spec.1 hex.choose_spec.2
    have hv : hex.choose.1 = v := by
      by_contra hne
      rcases hbd _ _ hne with h' | h' <;> omega
    have hq := hex.choose_spec.2
    rw [hv, h hex.choose.2 (by rw [← hv]; exact hq)]
  · rfl

end GelfondSarnak.PisotNumeration
