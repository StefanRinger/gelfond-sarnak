import GelfondSarnak.PisotNumeration.CXFcmStatement

/-!
# The two-factor decomposition of the centred full-preperiod output

Paper, proof of Theorem `c:full-automata` ("In low-to-high order write
`a(v) = ∑_q o T_+(v) e_q e_q^t T_−(v) e_in`,
`T_+T_− − T̄_+T̄_− = (T_+ − T̄_+) T_− + T̄_+ (T_− − T̄_−)`").

With `T_+(v)` the low-first state of the padded positive word (`cxfcmTp`), `L_−(v)` the
low-first state of the negative word (`cxfcmLm`) and the table
`tab_v(T) = o(L_−(v)(rad(T s₀)), C(v))` (`cxfcmTab`):

* `cxfcm_out_eq_tab`: `a(v) = tab_v(T_+(v))` (the high zeros of the padded positive word are
  ignored, `M.step 0 s₀ = s₀`);
* `cxfcmPos` (the first term, the positive centred half):
  `D_+(v) = tab_v(T_+) − T̄_+[tab_v](T_+)`;
* `cxfcmNeg` (the second term, the negative centred half inside the positive projection):
  `D_−(v) = T̄_+[T ↦ tab_v(T) − T̄_−[tab_v](T)](T_+)`;
* `cxfcm_decomp`: `a − ā = D_+ + D_−`;
* `cxfcm_pos_norm_le`, `cxfcm_neg_norm_le`: both terms are bounded by `2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

/-! ### Linearity and bounds of the orbit projections -/

section Lin

variable {q : ℕ} {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {N : Automaton q Q}

/-- The orbit expectation is linear in the table. -/
theorem cxfcm_orbitAvg_sub (F : PisotFrame N β) (U : Finset Q) (f g : Q → ℂ) (x : Q) :
    F.orbitAvg U (fun y => f y - g y) x = F.orbitAvg U f x - F.orbitAvg U g x := by
  classical
  unfold PisotFrame.orbitAvg
  split_ifs
  · rw [Finset.sum_sub_distrib, mul_sub]
  · rfl

/-- The projection through a closing path is bounded by a bound of the table. -/
theorem cxfcm_closeAvg_norm_le (F : PisotFrame N β) (U : Finset Q) (u : List (Fin q))
    (tab : Q → ℂ) {B : ℝ} (hB : ∀ x, ‖tab x‖ ≤ B) (x : Q) :
    ‖cxfcmCloseAvg F U u tab x‖ ≤ B := by
  classical
  unfold cxfcmCloseAvg
  split_ifs
  · exact F.norm_orbitAvg_le _ _ (fun y => hB _) _
  · exact hB x

end Lin

/-! ### Reversal of the two words -/

section Words

variable {β : ℝ}

/-- The padded positive word, read high first, is the genuine word with high zeros in front. -/
theorem cxfcm_digitsLF_reverse (hβ : 1 < β) (x : ℝ) {W : ℕ} (hW : topPlace β x ≤ W) :
    (digitsLF β x 0 W).reverse = List.replicate (W - topPlace β x) 0 ++ creadWord β x := by
  apply List.ext_getElem
  · simp [creadWord, lowerDigits]; omega
  · intro j h1 h2
    have hjW : j < W := by simpa using h1
    rw [List.getElem_reverse]
    simp only [digitsLF, List.getElem_map, List.getElem_range, zero_add, List.length_map,
      List.length_range]
    by_cases hj : j < W - topPlace β x
    · rw [List.getElem_append_left (by simpa using hj)]
      simp only [List.getElem_replicate]
      exact digitAt_eq_zero hβ (by omega)
    · push Not at hj
      rw [List.getElem_append_right (by simpa using hj)]
      simp only [creadWord, lowerDigits, List.getElem_map, List.getElem_range,
        List.length_replicate]
      congr 1
      omega

/-- The negative word, read high first. -/
theorem cxfcm_negLF_reverse (β : ℝ) (v : ℕ) :
    (cxfcmNegLF β v).reverse =
      toLetters β ((List.range (ccharEntryIndex β (v : ℝ))).map (ccharNegDigit β (v : ℝ))) := by
  unfold cxfcmNegLF cxfcmNegLFAt toLetters
  rw [← List.map_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    rw [List.getElem_reverse]
    simp only [List.getElem_map, List.getElem_range, zero_add, List.length_map,
      List.length_range]
    congr 1
    simp only [List.length_reverse, List.length_map, List.length_range] at h1
    omega

/-- A word of zeros does not move a state fixed by the zero step. -/
theorem cxfcm_run_zeros {S : Type} (M : Automaton (⌊β⌋₊ + 1) S) {s : S}
    (hs : M.step 0 s = s) (n : ℕ) : M.run (List.replicate n 0) s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, Automaton.run_cons, hs, ih]

end Words

/-! ### The two factors -/

section Factors

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]

variable (M : Automaton (⌊β⌋₊ + 1) S) in
/-- The positive low-first state `T_+(v)` of the padded positive word (canonical cut). -/
def cxfcmTp (v : ℕ) : S → S :=
  (lowFirst M).run (cxfcmPosLF β v (cxfcmCut β S v)) id

variable (M : Automaton (⌊β⌋₊ + 1) S) in
/-- The negative low-first state `L_−(v)` of the negative word. -/
def cxfcmLm (v : ℕ) : S → S := (lowFirst M).run (cxfcmNegLF β v) id

variable (M : Automaton (⌊β⌋₊ + 1) S) in
/-- The positive image `Q·w_+` of the padded positive word. -/
def cxfcmImP (v : ℕ) : Finset (S → S) :=
  (lowFirst M).image Finset.univ (cxfcmPosLF β v (cxfcmCut β S v))

variable (M : Automaton (⌊β⌋₊ + 1) S) in
/-- The table `tab_v(T) = o(L_−(v)(rad(T s₀)), C(v))` on the positive low-first states. -/
def cxfcmTab (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ) (T : S → S) : ℂ :=
  o (cxfcmLm M v (rad (T M.initial))) (ccharEntryState β (v : ℝ))

variable {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper, proof of c:full-automata, the first term `o (T_+ − T̄_+) T_− e_in`: the positive
centred half `D_+(v) = tab_v(T_+) − T̄_+[tab_v](T_+)`. -/
def cxfcmPos (FrP : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ) : ℂ :=
  cxfcmTab M rad o v (cxfcmTp M v) -
    FrP.orbitAvg (cxfcmImP M v) (cxfcmTab M rad o v) (cxfcmTp M v)

/-- Paper, proof of c:full-automata, the second term `o T̄_+ (T_− − T̄_−) e_in`: the negative
centred half `D_−(v) = T̄_+[T ↦ tab_v(T) − T̄_−[tab_v](T)](T_+)`. -/
def cxfcmNeg (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    (v : ℕ) : ℂ :=
  FrP.orbitAvg (cxfcmImP M v)
    (fun T => cxfcmTab M rad o v T - cxfcmNegTab FrN rad o v T) (cxfcmTp M v)

/-- `a(v) = tab_v(T_+(v))`. -/
theorem cxfcm_out_eq_tab (hβ : 1 < β) (h0 : M.step 0 M.initial = M.initial) (rad : S → S)
    (o : S → ℝ → ℂ) (v : ℕ) :
    cxfcmOut M rad o v = cxfcmTab M rad o v (cxfcmTp M v) := by
  unfold cxfcmOut cxfcmTab cxfcmTp cxfcmLm
  rw [lowFirst_run, lowFirst_run, cxfcm_negLF_reverse]
  congr 3
  unfold cxfcmPosLF toLetters
  rw [← List.map_reverse, cxfcm_digitsLF_reverse hβ _ (by unfold cxfcmCut; omega),
    List.map_append, Automaton.run_append, List.map_replicate]
  have hz : digitLetter ⌊β⌋₊ 0 = 0 := by ext; simp [digitLetter]
  rw [hz, cxfcm_run_zeros M h0]
  rfl

/-- The negative terminal table in terms of `tab_v`. -/
theorem cxfcm_negTab_eq (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    (v : ℕ) (T : S → S) :
    cxfcmNegTab FrN rad o v T =
      cxfcmCloseAvg FrN ((lowFirst M).image Finset.univ (cxfcmNegLF β v))
        (cxfcmClose FrN (Nat.succ_pos _))
        (fun L => o (L (rad (T M.initial))) (ccharEntryState β (v : ℝ))) (cxfcmLm M v) := rfl

/-- Paper, proof of c:full-automata: the two-factor decomposition
`a − ā = o (T_+ − T̄_+) T_− e_in + o T̄_+ (T_− − T̄_−) e_in`. -/
theorem cxfcm_decomp (hβ : 1 < β) (h0 : M.step 0 M.initial = M.initial)
    (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ) :
    cxfcmOut M rad o v - cxfcmProj FrP FrN rad o v =
      cxfcmPos FrP rad o v + cxfcmNeg FrP FrN rad o v := by
  rw [cxfcm_out_eq_tab hβ h0, cxfcmPos, cxfcmNeg, cxfcm_orbitAvg_sub]
  unfold cxfcmProj cxfcmProjAt
  change _ - FrP.orbitAvg (cxfcmImP M v) (cxfcmNegTab FrN rad o v) (cxfcmTp M v) = _
  ring

theorem cxfcm_tab_norm_le (rad : S → S) {o : S → ℝ → ℂ} (ho : ∀ s x, ‖o s x‖ ≤ 1) (v : ℕ)
    (T : S → S) : ‖cxfcmTab M rad o v T‖ ≤ 1 := ho _ _

theorem cxfcm_negTab_norm_le (FrN : PisotFrame (lowFirst M) β) (rad : S → S)
    {o : S → ℝ → ℂ} (ho : ∀ s x, ‖o s x‖ ≤ 1) (v : ℕ) (T : S → S) :
    ‖cxfcmNegTab FrN rad o v T‖ ≤ 1 :=
  cxfcm_closeAvg_norm_le _ _ _ _ (fun _ => ho _ _) _

/-- `|D_+| ≤ 2`. -/
theorem cxfcm_pos_norm_le (FrP : PisotFrame (lowFirst M) β) (rad : S → S) {o : S → ℝ → ℂ}
    (ho : ∀ s x, ‖o s x‖ ≤ 1) (v : ℕ) : ‖cxfcmPos FrP rad o v‖ ≤ 2 := by
  unfold cxfcmPos
  have h1 := cxfcm_tab_norm_le (M := M) rad ho v (cxfcmTp M v)
  have h2 := FrP.norm_orbitAvg_le (cxfcmImP M v) (cxfcmTab M rad o v)
    (fun T => cxfcm_tab_norm_le rad ho v T) (cxfcmTp M v)
  exact (norm_sub_le _ _).trans (by linarith)

/-- `|D_−| ≤ 2`. -/
theorem cxfcm_neg_norm_le (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S)
    {o : S → ℝ → ℂ} (ho : ∀ s x, ‖o s x‖ ≤ 1) (v : ℕ) : ‖cxfcmNeg FrP FrN rad o v‖ ≤ 2 := by
  unfold cxfcmNeg
  refine FrP.norm_orbitAvg_le _ _ (fun T => ?_) _
  have h1 := cxfcm_tab_norm_le (M := M) rad ho v T
  have h2 := cxfcm_negTab_norm_le FrN rad ho v T
  exact (norm_sub_le _ _).trans (by linarith)

end Factors

end GelfondSarnak.PisotNumeration
