import GelfondSarnak.PisotNumeration.CXFbxNeg
import GelfondSarnak.PisotNumeration.CXFbxSlot
import GelfondSarnak.PisotNumeration.CFCmSSysI

/-!
# The factors and slots of a two-sided path

Paper, proof of Theorem `c:full-automata` ("expand paths over triples at the window cuts" on
both sides of the radix point): the lower factors and the window-system slot of a path with a
positive triple sequence `trp` (windows `[(r−1)W, rW)`, `A₁ < r ≤ J_t`) and a negative triple
sequence `trn` (windows `[−(r+1)W, −rW)`, `A₁ ≤ r < J_-`):

* `cxfbxFac`: the discarded factors (step indicators), the central factor (the positive start
  indicator on `[0, A₁W)` and the negative central indicator on `[−A₁W, 0)`, read off the central
  word on `[−A₁W, A₁W)`) and the retained entry;
* `cxfbxSlotOf`: the slot with the upper indicators;
* `cxfbx_val_slotOf`: the slot value as a product over the upper windows;
* `cxfbx_cent_eq`: the central factor at the central word of `v`;
* `cxfbx_pLV_eq`, `cxfbx_nLV_eq`: the lower values `cxfcmPLowerValue`, `cxfnwLowerValue` of the
  path factors.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]

theorem cxfbx_nup_reindex (Hm Jm U : ℕ) (hJ : Jm ≤ Hm + U) (g : ℕ → ℂ) :
    ∏ k : Fin U, (if Hm + (k : ℕ) < Jm then g (Hm + k) else 1) = ∏ r ∈ Ico Hm Jm, g r := by
  classical
  rw [← Finset.prod_filter]
  have himg : Ico Hm Jm = Finset.image (fun k : Fin U => Hm + (k : ℕ))
      (univ.filter fun k : Fin U => Hm + (k : ℕ) < Jm) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨r - Hm, by omega⟩, by simp only; omega, by simp only; omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [himg, Finset.prod_image]
  intro a _ b _ h
  exact Fin.ext (by simpa using h)

open Classical in
/-- The lower factors of a two-sided path: positive and negative step indicators on the
discarded windows, the central factor and the retained entry `E`. -/
def cxfbxFac (Nm : Automaton (⌊β⌋₊ + 1) Q) (s : Q) (A₁ AW : ℕ) (trp trn : ℕ → CMatTriple Q)
    (tc : CMatTriple Q) (E : Option (CMatEntry Q)) : CXFnwFactors 1 Q where
  disc r w := cfcmSInd Nm trp r (cmatLetters β w)
  ndisc r w := cxfbxNInd Nm trn r (cmatLetters β w)
  cent ws := (if cfcmpStart Nm ((cmatLetters β (ws 0)).drop AW) s = trp A₁ then 1 else 0) *
    (if cfcmpStep Nm (trn A₁) ((cmatLetters β (ws 0)).take AW) = tc then 1 else 0)
  ent := E

theorem cxfbx_fac_bounded (Nm : Automaton (⌊β⌋₊ + 1) Q) (s : Q) (A₁ AW : ℕ)
    (trp trn : ℕ → CMatTriple Q) (tc : CMatTriple Q) (E : Option (CMatEntry Q)) :
    (cxfbxFac (β := β) Nm s A₁ AW trp trn tc E).Bounded := by
  refine ⟨fun r w => cfcmS_ind_norm _ _ _, fun r w => cxfbx_nInd_norm _ _ _, fun ws => ?_⟩
  simp only [cxfbxFac]
  rw [norm_mul]
  refine mul_le_one₀ ?_ (norm_nonneg _) ?_ <;> split_ifs <;> simp

/-- The slot of a two-sided path with lower value `Fl`, the upper indicators on the positive
windows `H < r ≤ J_t` and the negative windows `H_- ≤ r < J_-`, the deep factor and the terminal
factor. -/
def cxfbxSlotOf (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fl : ℝ → ℂ) (H Hm : ℕ)
    (trp trn : ℕ → CMatTriple Q) (deep Tm : ℝ → ℂ) : CXFbxSlot where
  Fl := Fl
  up k w := cfcmSInd Nm trp (H + 1 + k) (cmatLetters β w)
  nup k w := cxfbxNInd Nm trn (Hm + k) (cmatLetters β w)
  deep := deep
  Tm := Tm

theorem cxfbx_slotOf_bounded (Nm : Automaton (⌊β⌋₊ + 1) Q) {Fl : ℝ → ℂ} (H Hm : ℕ)
    (trp trn : ℕ → CMatTriple Q) {deep Tm : ℝ → ℂ} (hFl : ∀ x, ‖Fl x‖ ≤ 1)
    (hd : ∀ x, ‖deep x‖ ≤ 1) (hT : ∀ x, ‖Tm x‖ ≤ 1) :
    (cxfbxSlotOf (β := β) Nm Fl H Hm trp trn deep Tm).Bounded :=
  ⟨hFl, fun _ _ => cfcmS_ind_norm _ _ _, fun _ _ => cxfbx_nInd_norm _ _ _, hd, hT⟩

/-- The value of a path slot: the lower value, the upper indicators, the deep and the terminal
factor. -/
theorem cxfbx_val_slotOf (ε N : ℝ) (U U' Jt Jm : ℕ) (hJt : Jt ≤ csampH β ε N + U)
    (hJm : Jm ≤ cnegHm β ε N + U') (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fl : ℝ → ℂ)
    (trp trn : ℕ → CMatTriple Q) (deep Tm : ℝ → ℂ) (x : ℝ) :
    cxfbxVal β ε N U U' Jt Jm
        (cxfbxSlotOf Nm Fl (csampH β ε N) (cnegHm β ε N) trp trn deep Tm) x =
      Fl x * (∏ r ∈ Ioc (csampH β ε N) Jt, cfcmSInd Nm trp r
          (cmatLetters β (clocWord β x (r * csampW β ε N) (csampW β ε N)))) *
        (∏ r ∈ Ico (cnegHm β ε N) Jm, cxfbxNInd Nm trn r
          (cmatLetters β (cnegNegWord β x r (csampW β ε N)))) *
        deep (ccharRemNeg β x (Jm * csampW β ε N)) * Tm x := by
  unfold cxfbxVal cxfbxSlotOf
  dsimp only
  rw [cfcmS_up_reindex (csampH β ε N) Jt U hJt (fun r => cfcmSInd Nm trp r
      (cmatLetters β (clocWord β x (r * csampW β ε N) (csampW β ε N)))),
    cxfbx_nup_reindex (cnegHm β ε N) Jm U' hJm (fun r => cxfbxNInd Nm trn r
      (cmatLetters β (cnegNegWord β x r (csampW β ε N))))]

open Classical in
/-- The central factor of the path factors at the central word of `v`. -/
theorem cxfbx_cent_eq (hβ : 1 < β) (Nm : Automaton (⌊β⌋₊ + 1) Q) (s : Q) (A₁ : ℕ) (ε N : ℝ)
    (trp trn : ℕ → CMatTriple Q) (tc : CMatTriple Q) (E : Option (CMatEntry Q)) (v : ℕ)
    (hA : A₁ = csampA1 β) :
    (cxfbxFac (β := β) Nm s A₁ (A₁ * csampW β ε N) trp trn tc E).cent
        (fun _ : Fin 1 => cnegCentWord β ε N ((v : ℝ) + ((0 : ℕ) : ℝ))) =
      (if cfcmpStart Nm (toLetters β (digitsLF β (v : ℝ) 0 (A₁ * csampW β ε N))) s = trp A₁
        then 1 else 0) *
      (if cfcmpStep Nm (trn A₁) (cxfcmNegLFAt β v 0 (A₁ * csampW β ε N)) = tc then 1 else 0) := by
  subst hA
  simp only [cxfbxFac, Nat.cast_zero, add_zero]
  unfold cnegCentWord
  rw [cxfcm_cmatLetters_cent hβ v]
  rw [List.drop_left' (cxfcm_negLFAt_length β v 0 _),
    List.take_left' (cxfcm_negLFAt_length β v 0 _)]

/-- The lower value with the positive retained window of the path factors. -/
theorem cxfbx_pLV_eq (hβ : 1 < β) {Nm : Automaton (⌊β⌋₊ + 1) Q} (Fr : PisotFrame Nm β)
    {ng : ℕ} (g₀ i : Fin ng) (ε N : ℝ) (s : Q) (trp trn : ℕ → CMatTriple Q) (tc : CMatTriple Q)
    (E : Option (CMatEntry Q)) (v : ℕ) :
    cxfcmPLowerValue Fr g₀ ε N (fun _ => 0) i
        (cxfbxFac (β := β) Nm s (csampA1 β) (csampA1 β * csampW β ε N) trp trn tc E) v =
      (∏ r ∈ clocDiscSet β g₀ ε N i, cfcmSInd Nm trp r
          (cmatLetters β (clocWord β (v : ℝ) (r * csampW β ε N) (csampW β ε N)))) *
        (∏ r ∈ cnegNegSet β ε N, cxfbxNInd Nm trn r
          (cxfcmNegLFAt β v (r * csampW β ε N) (csampW β ε N))) *
        (cxfbxFac (β := β) Nm s (csampA1 β) (csampA1 β * csampW β ε N) trp trn tc E).cent
          (fun _ : Fin 1 => cnegCentWord β ε N ((v : ℝ) + ((0 : ℕ) : ℝ))) *
        (if i = g₀ then cxfcmPEntry Fr ε N E v else 1) := by
  unfold cxfcmPLowerValue
  simp only [cxfbxFac, cxfcm_cmatLetters_negWord hβ]

/-- The lower value with the negative retained window of the path factors. -/
theorem cxfbx_nLV_eq (hβ : 1 < β) {Nm : Automaton (⌊β⌋₊ + 1) Q} (Fr : PisotFrame Nm β)
    {ng : ℕ} (g₀ i : Fin ng) (ε N : ℝ) (s : Q) (trp trn : ℕ → CMatTriple Q) (tc : CMatTriple Q)
    (E : Option (CMatEntry Q)) (v : ℕ) :
    cxfnwLowerValue Fr g₀ ε N (fun _ => 0) i
        (cxfbxFac (β := β) Nm s (csampA1 β) (csampA1 β * csampW β ε N) trp trn tc E) v =
      (∏ r ∈ cxfnwPosSet β ε N, cfcmSInd Nm trp r
          (cmatLetters β (clocWord β (v : ℝ) (r * csampW β ε N) (csampW β ε N)))) *
        (∏ r ∈ cxfnwNegSet β g₀ ε N i, cxfbxNInd Nm trn r
          (cxfcmNegLFAt β v (r * csampW β ε N) (csampW β ε N))) *
        (cxfbxFac (β := β) Nm s (csampA1 β) (csampA1 β * csampW β ε N) trp trn tc E).cent
          (fun _ : Fin 1 => cnegCentWord β ε N ((v : ℝ) + ((0 : ℕ) : ℝ))) *
        (if i = g₀ then cxfnwEntry Fr ε N E v else 1) := by
  unfold cxfnwLowerValue
  simp only [cxfbxFac, cxfcm_cmatLetters_negWord hβ]

/-- The positive and negative window products combine over the lower and upper windows. -/
theorem cxfbx_Ico_split (f : ℕ → ℂ) {A Hm Jm : ℕ} (h1 : A ≤ Hm) (h2 : Hm ≤ Jm) :
    (∏ r ∈ Ico A Hm, f r) * ∏ r ∈ Ico Hm Jm, f r = ∏ r ∈ Ico A Jm, f r :=
  Finset.prod_Ico_consecutive f h1 h2

/-- `1 : Fld β` is `1`. -/
theorem cxfbx_one_coe : ((1 : Fld β) : ℝ) = 1 := rfl

end GelfondSarnak.PisotNumeration
