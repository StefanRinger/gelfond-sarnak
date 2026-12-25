import GelfondSarnak.PisotNumeration.CXFcmNWord
import GelfondSarnak.PisotNumeration.CFCmpDecomp

/-!
# The negative retained difference in centred form

Paper, proof of `c:full-automata`, "(c:full-centred)": for a fixed positive transformation
`T`, the difference `D_-(v, T) = tab_T(L_-(v)) − Ē_{FrN}(tab_T)(L_-(v))` between the table at the
actual negative transformation `L_-(v) = δ_{negLF(v)}` and its orbit expectation through the
closing path `u = 0^{g₀}z` is

* zero, when `δ_u` is not injective on `U = image(univ, negLF(v))` (the table is then kept);
* the centred difference `g(y) − Ē_{U·u}(g)(y)` at `y = δ_{negLF(v) u}(id)` of the transported
  table `g = tab_T ∘ (δ_u|_U)^{-1}`, otherwise. This is the right-hand side of the centred path
  expansion `cfcmp_centred_sum` for the word `negLF(v) ++ u` (legal and padded,
  `cxfcm_negClose_legal`, `cxfcm_close_padded`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

section Back

variable {q : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- `(δ_u|_U)^{-1}(δ_u x) = x` for `x ∈ U` when `δ_u` is injective on `U`. -/
theorem cxfcm_back_run (N : Automaton q Q) {U : Finset Q} {u : List (Fin q)}
    (hinj : Set.InjOn (N.run u) (U : Set Q)) {x : Q} (hx : x ∈ U) :
    cxfcmBack N U u (N.run u x) = x := by
  have h : ∃ x' ∈ U, N.run u x' = N.run u x := ⟨x, hx, rfl⟩
  unfold cxfcmBack
  rw [dite_eq_left h]
  exact hinj (Finset.mem_coe.2 h.choose_spec.1) (Finset.mem_coe.2 hx) h.choose_spec.2

end Back

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The table of the negative factor at a fixed positive transformation `T`. -/
def cxfcmNTab (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ) (T : S → S) (L : S → S) : ℂ :=
  o (L (rad (T M.initial))) (ccharEntryState β (v : ℝ))

/-- The transported table `g = tab_T ∘ (δ_u|_U)^{-1}`. -/
def cxfcmNG (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ)
    (T : S → S) (L : S → S) : ℂ :=
  cxfcmNTab (M := M) rad o v T
    (cxfcmBack (lowFirst M) ((lowFirst M).image Finset.univ (cxfcmNegLF β v))
      (cxfcmClose FrN (Nat.succ_pos _)) L)

/-- The negative difference at a fixed positive transformation. -/
def cxfcmNDiff (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ)
    (T : S → S) : ℂ :=
  cxfcmTab M rad o v T - cxfcmNegTab FrN rad o v T

theorem cxfcm_neg_eq_avg (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S)
    (o : S → ℝ → ℂ) (v : ℕ) :
    cxfcmNeg FrP FrN rad o v =
      FrP.orbitAvg (cxfcmImP M v) (cxfcmNDiff FrN rad o v) (cxfcmTp M v) := rfl

/-- If `δ_u` is not injective on `U`, the negative difference vanishes. -/
theorem cxfcm_nDiff_of_not_inj (FrN : PisotFrame (lowFirst M) β) (rad : S → S)
    (o : S → ℝ → ℂ) (v : ℕ) (T : S → S)
    (hinj : ¬ Set.InjOn ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)))
      (((lowFirst M).image Finset.univ (cxfcmNegLF β v) : Finset (S → S)) : Set (S → S))) :
    cxfcmNDiff FrN rad o v T = 0 := by
  unfold cxfcmNDiff cxfcmNegTab cxfcmCloseAvg
  rw [ite_eq_right hinj]
  unfold cxfcmTab cxfcmLm
  exact sub_self _

/-- Paper, proof of c:full-automata, "(c:full-centred)": if `δ_u` is injective on
`U = image(univ, negLF(v))`, the negative difference is the centred difference of the
transported table at `y = δ_{negLF(v) u}(id)` and the image `univ · negLF(v) u`. -/
theorem cxfcm_nDiff_centred (FrN : PisotFrame (lowFirst M) β) (rad : S → S)
    (o : S → ℝ → ℂ) (v : ℕ) (T : S → S)
    (hinj : Set.InjOn ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)))
      (((lowFirst M).image Finset.univ (cxfcmNegLF β v) : Finset (S → S)) : Set (S → S))) :
    cxfcmNDiff FrN rad o v T =
      cxfcmNG FrN rad o v T
          ((lowFirst M).run (cxfcmNegLF β v ++ cxfcmClose FrN (Nat.succ_pos _)) id) -
        FrN.orbitAvg ((lowFirst M).image Finset.univ
            (cxfcmNegLF β v ++ cxfcmClose FrN (Nat.succ_pos _)))
          (cxfcmNG FrN rad o v T)
          ((lowFirst M).run (cxfcmNegLF β v ++ cxfcmClose FrN (Nat.succ_pos _)) id) := by
  have hmem : (lowFirst M).run (cxfcmNegLF β v) id ∈
      (lowFirst M).image Finset.univ (cxfcmNegLF β v) :=
    (lowFirst M).run_mem_image _ (Finset.mem_univ _)
  unfold cxfcmNDiff cxfcmNegTab cxfcmCloseAvg
  rw [ite_eq_left hinj, (lowFirst M).run_append, (lowFirst M).image_append]
  congr 1
  unfold cxfcmNG
  rw [cxfcm_back_run (lowFirst M) hinj hmem]
  rfl

/-- The norm of the transported table is at most one. -/
theorem cxfcm_nG_norm_le (FrN : PisotFrame (lowFirst M) β) (rad : S → S) {o : S → ℝ → ℂ}
    (ho : ∀ s x, ‖o s x‖ ≤ 1) (v : ℕ) (T L : S → S) : ‖cxfcmNG FrN rad o v T L‖ ≤ 1 :=
  ho _ _

open Classical in
/-- Paper, proof of c:full-automata, "(c:full-centred)", negative retained centred
comparison, path form: for every splitting `negLF(v) u = w_pre w_r w_> w_top` of the negative
word followed by the closing path (`w_pre` from the deepest letter up to the retained window
`w_r`, the windows `w_>` above it, and the terminal word `w_top`), the negative difference is
twice the nested path sum with the centred entry at `w_r`, started at the triple of `w_pre`
(Lemma `cfcmp_centred_sum`). -/
theorem cxfcm_nDiff_paths [Fact (IsIntegral ℤ β)] (hP : IsPisot β)
    (FrN : PisotFrame (lowFirst M) β) (hfin : (caps β).Finite) (rad : S → S)
    (o : S → ℝ → ℂ) (v : ℕ) (T : S → S)
    (hinj : Set.InjOn ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)))
      (((lowFirst M).image Finset.univ (cxfcmNegLF β v) : Finset (S → S)) : Set (S → S)))
    {wpre w wtop : List (Dig β)} (ws : List (List (Dig β)))
    (hsplit : cxfcmNegLF β v ++ cxfcmClose FrN (Nat.succ_pos _) =
      wpre ++ w ++ (ws.flatten ++ wtop)) :
    cxfcmNDiff FrN rad o v T =
      2 * ∑ t' ∈ cfcmpTriples (Q := S → S) hfin,
        (cmatEntryVal FrN ⟨cfcmpStart (lowFirst M) wpre id, t', true⟩ w : ℂ) *
          cfcmpPathSum (lowFirst M) hfin ws
            (cfcmpTerm FrN wtop (cxfcmNG FrN rad o v T) (CMatMinImage FrN t'.U)) t' := by
  have hleg : LegalLF β (wpre ++ w ++ (ws.flatten ++ wtop)) := by
    rw [← hsplit]; exact cxfcm_negClose_legal hP FrN v
  have hpad : Padded β (wpre ++ w ++ (ws.flatten ++ wtop)) := by
    rw [← hsplit]; exact cxfcm_close_padded FrN _
  have h := cfcmp_centred_sum hP FrN hfin ws hleg hpad
    (cfcmp_start_mem (Nm := lowFirst M) hfin wpre id) rfl (cxfcmNG FrN rad o v T)
  rw [h, cxfcm_nDiff_centred FrN rad o v T hinj, hsplit]
  have hrun : (lowFirst M).run (wpre ++ w ++ (ws.flatten ++ wtop)) id =
      (lowFirst M).run (w ++ (ws.flatten ++ wtop)) (cfcmpStart (lowFirst M) wpre id).u := by
    rw [List.append_assoc, (lowFirst M).run_append]; rfl
  rw [hrun]
  ring

end GelfondSarnak.PisotNumeration
