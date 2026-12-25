import GelfondSarnak.PisotNumeration.CXFtbStatement

/-!
# The negative word, (c:negative-quotient-value) and the full reading

Paper, proof of Theorem `c:full-automata` (appendix `pisot.tex`): "The intervening word has
value (c:negative-quotient-value) `∑_{l≤i<0} e_i(v)β^{i−l} = β^{−l}r_0(v) − r_l(v)`."

* `cxftb_negDigit_le`, `cxftb_remNeg_mem`, `cxftb_remNeg_succ`: the negative digits are at most
  `⌊β⌋`, the negative remainders lie in `[0, 1)` and `r_{−(i+1)} = βr_{−i} − e_{−(i+1)}`;
* `cxftbNegValue_holds : CXFtbNegValue` (c:negative-quotient-value, in window form);
* `cxftb_negLFAt_add`, `cxftb_negLFAt_succ`: splitting of the negative windows (low first);
* `cxftb_legalLF_negLFAt`: every negative window is a legal low-first word (its reversal is the
  greedy expansion of `r_{−m}(v)`);
* `cxftb_fullSeq_eq_out`: the high-first full-preperiod reading is `cxftbOut` of its
  digit machine and radix step;
* `cxftb_out_eq_run`: the actual output is the unprojected low-first expression
  `o(L_−(v)(rad(T_+(v)s₀)), C(v))`, for every padded terminal cut;
* `cxftb_norm_proj_le`: the projected output is bounded by the bound of `o`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

section Remainders

variable {β : ℝ}

theorem cxftb_remNeg_mem (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    0 ≤ ccharRemNeg β x i ∧ ccharRemNeg β x i < 1 := by
  rw [← cqRem_neg_eq hβ hx]
  exact cqRem_mem hβ hx _

theorem cxftb_negDigit_le (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    ccharNegDigit β x i ≤ ⌊β⌋₊ := by
  rw [← cqDig_neg_eq hβ hx]
  exact cqDig_le hβ hx _

/-- `r_{−(i+1)} = βr_{−i} − e_{−(i+1)}`. -/
theorem cxftb_remNeg_succ (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    ccharRemNeg β x (i + 1) = β * ccharRemNeg β x i - ccharNegDigit β x i := by
  have h := mul_eq_floor_add_betaMap (by linarith : (0 : ℝ) ≤ β) (cxftb_remNeg_mem hβ hx i).1
  have e : ccharRemNeg β x (i + 1) = betaMap β (ccharRemNeg β x i) := by
    unfold ccharRemNeg; rw [Function.iterate_succ_apply']
  rw [e, ccharNegDigit]
  linarith

/-- `r_{−(m+k)} = T^k(r_{−m})`. -/
theorem cxftb_remNeg_add (β x : ℝ) (m k : ℕ) :
    ccharRemNeg β x (m + k) = (betaMap β)^[k] (ccharRemNeg β x m) := by
  unfold ccharRemNeg
  rw [add_comm, Function.iterate_add_apply]

end Remainders

/-! ### Negative windows -/

section Windows

variable {β : ℝ}

theorem cxftb_negLFAt_length (β : ℝ) (v m n : ℕ) : (cxftbNegLFAt β v m n).length = n := by
  simp [cxftbNegLFAt]

/-- The lowest letter of a window comes first. -/
theorem cxftb_negLFAt_succ (β : ℝ) (v m n : ℕ) :
    cxftbNegLFAt β v m (n + 1) =
      digitLetter ⌊β⌋₊ (ccharNegDigit β (v : ℝ) (m + n)) :: cxftbNegLFAt β v m n := by
  unfold cxftbNegLFAt toLetters
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [Function.comp_apply]
  congr 2
  omega

/-- `[−(m+a+b), −(m+1)] = [−(m+b+a), −(m+b+1)] ++ [−(m+b), −(m+1)]` (low first). -/
theorem cxftb_negLFAt_add (β : ℝ) (v m a b : ℕ) :
    cxftbNegLFAt β v m (a + b) = cxftbNegLFAt β v (m + b) a ++ cxftbNegLFAt β v m b := by
  unfold cxftbNegLFAt
  rw [← toLetters_append, List.range_add, List.map_append, List.map_map]
  congr 2
  · refine List.map_congr_left fun i hi => ?_
    congr 1; omega
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    congr 1
    omega

/-- The values of the letters of a window are the negative digits. -/
theorem cxftb_negLFAt_map_val (hβ : 1 < β) (v m n : ℕ) :
    (cxftbNegLFAt β v m n).map Fin.val =
      (List.range n).map fun i => ccharNegDigit β (v : ℝ) (m + n - 1 - i) := by
  unfold cxftbNegLFAt
  rw [toLetters_val]
  intro d hd
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
  exact cxftb_negDigit_le hβ (Nat.cast_nonneg _) _

/-- Paper: c:negative-quotient-value (window form): the word at the places
`−(m + n), …, −(m + 1)` has value `β^n r_{−m}(v) − r_{−(m+n)}(v)`. -/
theorem cxftb_negValue (hβ : 1 < β) (v m n : ℕ) :
    valLF β (cxftbNegLFAt β v m n) =
      β ^ n * ccharRemNeg β (v : ℝ) m - ccharRemNeg β (v : ℝ) (m + n) := by
  induction n with
  | zero =>
    simp [cxftbNegLFAt, toLetters, valLF_nil]
  | succ n ih =>
    rw [cxftb_negLFAt_succ, valLF_cons, ih, digitLetter_val
      (cxftb_negDigit_le hβ (Nat.cast_nonneg _) _), show m + (n + 1) = (m + n) + 1 by ring,
      cxftb_remNeg_succ hβ (Nat.cast_nonneg _), pow_succ]
    ring

/-- Paper: c:negative-quotient-value. -/
theorem cxftbNegValue_holds : CXFtbNegValue := fun _ hβ v m n => cxftb_negValue hβ v m n

/-- The reversal of a window is the greedy expansion of `r_{−m}`. -/
theorem cxftb_negLFAt_rev (hβ : 1 < β) (v m n : ℕ) :
    ((cxftbNegLFAt β v m n).map Fin.val).reverse =
      (List.range n).map fun k => ⌊β * (betaMap β)^[k] (ccharRemNeg β (v : ℝ) m)⌋₊ := by
  rw [cxftb_negLFAt_map_val hβ]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_reverse]
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  simp only [List.length_reverse, List.length_map, List.length_range] at h1
  rw [ccharNegDigit, show m + n - 1 - (n - 1 - i) = m + i by omega, cxftb_remNeg_add]

/-- Every negative window is a legal low-first word. -/
theorem cxftb_legalLF_negLFAt (hβ : 1 < β) (v m n : ℕ) : LegalLF β (cxftbNegLFAt β v m n) := by
  unfold LegalLF Legal
  rw [cxftb_negLFAt_rev hβ]
  have h := cxftb_remNeg_mem hβ (Nat.cast_nonneg v) m
  exact legalFrom_greedy hβ n _ 1 h.1 h.2 le_rfl

/-- The reversal of the complete negative word is the negative word read high first. -/
theorem cxftb_negLF_reverse (hβ : 1 < β) (v : ℕ) :
    (cxftbNegLF β v).reverse =
      toLetters β ((List.range (ccharEntryIndex β (v : ℝ))).map (ccharNegDigit β (v : ℝ))) := by
  have hrev := cxftb_negLFAt_rev hβ v 0 (ccharEntryIndex β (v : ℝ))
  have hval : ∀ d ∈ (List.range (ccharEntryIndex β (v : ℝ))).map (ccharNegDigit β (v : ℝ)),
      d ≤ ⌊β⌋₊ := by
    intro d hd
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
    exact cxftb_negDigit_le hβ (Nat.cast_nonneg _) _
  have e : (List.range (ccharEntryIndex β (v : ℝ))).map (ccharNegDigit β (v : ℝ)) =
      (List.range (ccharEntryIndex β (v : ℝ))).map
        fun k => ⌊β * (betaMap β)^[k] (ccharRemNeg β (v : ℝ) 0)⌋₊ := by
    refine List.map_congr_left fun k _ => ?_
    rw [ccharNegDigit, ← cxftb_remNeg_add, zero_add]
  rw [← toLetters_map_val (cxftbNegLF β v).reverse, List.map_reverse]
  unfold cxftbNegLF
  rw [hrev, e]

end Windows

/-! ### The full reading -/

section Reading

variable {β : ℝ} {S : Type}

/-- The high-first full-preperiod reading is the output `cxftbOut` of its digit
machine and radix step. -/
theorem cxftb_fullSeq_eq_out (δ : CXFscLetter β → S → S) (s₀ : S) (o : S → ℝ → ℂ) (v : ℕ) :
    cxfscFullSeq β δ s₀ .highFirst o v = cxftbOut (cxfscDigitMachine δ s₀) (δ none) o v := by
  unfold cxfscFullSeq cxftbOut
  rw [(cxfsc_word_split_machine δ s₀ v).1]
  rfl

/-- The positive word up to a cut `W` above the leading place, read high first from the initial
state, is the genuine word (the machine ignores leading zeros). -/
theorem cxftb_run_posLF (hβ : 1 < β) (M : Automaton (⌊β⌋₊ + 1) S)
    (hM0 : M.step 0 M.initial = M.initial) (v : ℕ) {W : ℕ} (hW : topPlace β (v : ℝ) < W) :
    M.run (cxftbPosLF β v W).reverse M.initial =
      M.run (toLetters β (creadWord β (v : ℝ))) M.initial := by
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hK : (v : ℝ) < β ^ (W - 1 + 1) :=
    (lt_pow_topPlace hβ _).trans_le (pow_le_pow_right₀ hβ.le (by omega))
  have e1 : (cxftbPosLF β v W).reverse = toLetters β (digitsFromTo β (v : ℝ) (W - 1) 0) := by
    unfold cxftbPosLF toLetters
    rw [← List.map_reverse]
    congr 1
    rw [← List.reverse_reverse (digitsFromTo β (v : ℝ) (W - 1) 0),
      reverse_digitsFromTo (v : ℝ) (Nat.zero_le _), show W - 1 + 1 - 0 = W by omega]
  have e2 : digitsFromTo β (v : ℝ) (W - 1) 0 =
      List.replicate (W - 1 + 1 - topPlace β (v : ℝ)) 0 ++ creadWord β (v : ℝ) := by
    rw [← cread_greedy_pad hβ hx hK, greedyDigitsAt_split hβ hx (Nat.zero_le _) hK]
    simp [lowerDigits]
  rw [e1, e2, cread_toLetters_append, cread_toLetters_replicate, Automaton.run_append]
  congr 1
  have h0' : M.step ⟨0, Nat.succ_pos _⟩ M.initial = M.initial := hM0
  exact cfOrbT_run_replicate_zero (Nat.succ_pos _) M h0' _

/-- The actual output is the unprojected low-first expression `o(L_−(rad(T_+ s₀)), C(v))` at any
padded terminal cut. -/
theorem cxftb_out_eq_run [Fintype S] [DecidableEq S] (hβ : 1 < β) (M : Automaton (⌊β⌋₊ + 1) S)
    (hM0 : M.step 0 M.initial = M.initial) (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ) {W : ℕ}
    (hW : topPlace β (v : ℝ) < W) :
    cxftbOut M rad o v =
      o ((lowFirst M).run (cxftbNegLF β v) id
          (rad ((lowFirst M).run (cxftbPosLF β v W) id M.initial))) (ccharEntryState β (v : ℝ)) := by
  rw [lowFirst_run, lowFirst_run, cxftb_run_posLF hβ M hM0 v hW, cxftb_negLF_reverse hβ]
  rfl

theorem cxftb_norm_closeAvg_le {q : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    {N : Automaton q Q} (F : PisotFrame N β) (U : Finset Q) (u : List (Fin q)) (tab : Q → ℂ)
    {B : ℝ} (hB : ∀ x, ‖tab x‖ ≤ B) (x : Q) : ‖cxftbCloseAvg F U u tab x‖ ≤ B := by
  classical
  unfold cxftbCloseAvg
  split_ifs
  · exact F.norm_orbitAvg_le _ _ (fun y => hB _) _
  · exact hB x

/-- The projected output is bounded by the bound of the output `o`. -/
theorem cxftb_norm_projAt_le [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S} (FrP FrN : PisotFrame (lowFirst M) β)
    (rad : S → S) {o : S → ℝ → ℂ} {B : ℝ} (ho : ∀ s x, ‖o s x‖ ≤ B) (W v : ℕ) :
    ‖cxftbProjAt FrP FrN rad o W v‖ ≤ B :=
  FrP.norm_orbitAvg_le _ _ (fun _ => cxftb_norm_closeAvg_le FrN _ _ _ (fun _ => ho _ _) _) _

theorem cxftb_norm_proj_le [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S} (FrP FrN : PisotFrame (lowFirst M) β)
    (rad : S → S) {o : S → ℝ → ℂ} {B : ℝ} (ho : ∀ s x, ‖o s x‖ ≤ B) (v : ℕ) :
    ‖cxftbProj FrP FrN rad o v‖ ≤ B :=
  cxftb_norm_projAt_le FrP FrN rad ho _ v

end Reading

end GelfondSarnak.PisotNumeration
