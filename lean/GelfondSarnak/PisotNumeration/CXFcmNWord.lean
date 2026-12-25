import GelfondSarnak.PisotNumeration.CXFcmDecomp
import GelfondSarnak.PisotNumeration.CNegSDig
import GelfondSarnak.PisotNumeration.CNegSAlg
import GelfondSarnak.PisotNumeration.CMatFrame
import GelfondSarnak.Pisot.FiniteTail

/-!
# The words of the negative list

Paper, proof of `c:full-automata` ("Expand at every ordinary cut of both lists in case (B)"):
the negative word `e_{−j(v)}, …, e_{−1}` (low first, `cxfcmNegLF`) is cut into the deep word
below `−J_- W` (a function of the deep remainder `r_{−J_- W}(v)`, Lemma `c:preperiod-entry`), the
windows `[−(r+1)W, −rW)` and the central band `[−A_1 W, 0)`.

* `cxfcm_negLFAt_add`, `cxfcm_negLFAt_windows`: the splitting;
* `cxfcm_cmatLetters_negWord`: the low-first letters of `cnegNegWord v r W` are the window
  `[−(r+1)W, −rW)`;
* `cxfcm_cmatLetters_centWord`: the low-first letters of the central word `[−A, A)` are the
  negative central band followed by the positive one;
* `cxfcmDeepLF`, `cxfcm_deep_eq`: the deep word, the entry index and the entry state are
  functions of `r_{−J}(v)`;
* `cxfcm_legalLF_negLFAt`, `cxfcm_close_eq`, `cxfcm_negClose_legal`, `cxfcm_negClose_padded`:
  the negative word followed by the closing path `0^{g₀}z` is legal and padded.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ}

theorem cxfcm_remNeg_mem (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    0 ≤ ccharRemNeg β x i ∧ ccharRemNeg β x i < 1 := by
  rw [← cqRem_neg_eq hβ hx]
  exact cqRem_mem hβ hx _

theorem cxfcm_negDigit_le (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    ccharNegDigit β x i ≤ ⌊β⌋₊ := by
  rw [← cqDig_neg_eq hβ hx]
  exact cqDig_le hβ hx _

/-- `r_{−(m+k)} = T^k(r_{−m})`. -/
theorem cxfcm_remNeg_add (β x : ℝ) (m k : ℕ) :
    ccharRemNeg β x (m + k) = (betaMap β)^[k] (ccharRemNeg β x m) := by
  unfold ccharRemNeg
  rw [add_comm, Function.iterate_add_apply]

theorem cxfcm_negLFAt_length (β : ℝ) (v m n : ℕ) : (cxfcmNegLFAt β v m n).length = n := by
  simp [cxfcmNegLFAt, toLetters]

/-- `[−(m+a+b), −(m+1)] = [−(m+b+a), −(m+b+1)] ++ [−(m+b), −(m+1)]` (low first). -/
theorem cxfcm_negLFAt_add (β : ℝ) (v m a b : ℕ) :
    cxfcmNegLFAt β v m (a + b) = cxfcmNegLFAt β v (m + b) a ++ cxfcmNegLFAt β v m b := by
  unfold cxfcmNegLFAt
  rw [← toLetters_append, List.range_add, List.map_append, List.map_map]
  congr 2
  · refine List.map_congr_left fun i hi => ?_
    congr 1; omega
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    congr 1
    omega

/-- The windows `[−(r+1)W, −rW)`, `r = a + n − 1, …, a` (deepest first), concatenate to the word
at the places `−(a + n)W, …, −aW − 1`. -/
theorem cxfcm_negLFAt_windows (β : ℝ) (v a W : ℕ) : ∀ n : ℕ,
    cxfcmNegLFAt β v (a * W) (n * W) =
      ((List.range n).map fun i => cxfcmNegLFAt β v ((a + n - 1 - i) * W) W).flatten
  | 0 => by simp [cxfcmNegLFAt, toLetters]
  | n + 1 => by
    rw [show (n + 1) * W = W + n * W by ring, cxfcm_negLFAt_add, cxfcm_negLFAt_windows β v a W n,
      List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
    congr 1
    · congr 1; rw [show a + (n + 1) - 1 - 0 = a + n by omega]; ring
    · congr 1
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      simp only [Function.comp_apply]
      congr 2
      omega

/-- The low-first splitting of the negative word: the deep word below `−JW`, the windows
`[−(r+1)W, −rW)` for `r = J − 1, …, A` (deepest first), and the central band `[−AW, 0)`. -/
theorem cxfcm_negLF_split (β : ℝ) (v : ℕ) {A J W : ℕ} (hAJ : A ≤ J)
    (hJ : J * W ≤ ccharEntryIndex β (v : ℝ)) :
    cxfcmNegLF β v =
      cxfcmNegLFAt β v (J * W) (ccharEntryIndex β (v : ℝ) - J * W) ++
        ((List.range (J - A)).map fun i => cxfcmNegLFAt β v ((J - 1 - i) * W) W).flatten ++
          cxfcmNegLFAt β v 0 (A * W) := by
  unfold cxfcmNegLF
  have h1 : ccharEntryIndex β (v : ℝ) = (ccharEntryIndex β (v : ℝ) - J * W) + J * W := by omega
  have h2 : J * W = (J - A) * W + A * W := by rw [← Nat.add_mul, Nat.sub_add_cancel hAJ]
  rw [h1, cxfcm_negLFAt_add, zero_add, ← h1, h2, cxfcm_negLFAt_add, zero_add,
    cxfcm_negLFAt_windows β v A W (J - A), ← h2, List.append_assoc]
  congr 3
  refine List.map_congr_left fun i hi => ?_
  rw [show A + (J - A) - 1 - i = J - 1 - i by omega]

/-- The reversal of a window is the greedy expansion of `r_{−m}`. -/
theorem cxfcm_negLFAt_rev (hβ : 1 < β) (v m n : ℕ) :
    ((cxfcmNegLFAt β v m n).map Fin.val).reverse =
      (List.range n).map fun k => ⌊β * (betaMap β)^[k] (ccharRemNeg β (v : ℝ) m)⌋₊ := by
  unfold cxfcmNegLFAt
  rw [toLetters_val (fun d hd => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
    exact cxfcm_negDigit_le hβ (Nat.cast_nonneg _) _)]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_reverse]
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  simp only [List.length_reverse, List.length_map, List.length_range] at h1
  rw [ccharNegDigit, show m + n - 1 - (n - 1 - i) = m + i by omega, cxfcm_remNeg_add]

/-- Every negative window is a legal low-first word. -/
theorem cxfcm_legalLF_negLFAt (hβ : 1 < β) (v m n : ℕ) : LegalLF β (cxfcmNegLFAt β v m n) := by
  unfold LegalLF Legal
  rw [cxfcm_negLFAt_rev hβ]
  have h := cxfcm_remNeg_mem hβ (Nat.cast_nonneg v) m
  exact legalFrom_greedy hβ n _ 1 h.1 h.2 le_rfl

/-- The low-first letters of the window word `cnegNegWord v r W` (places `[−(r+1)W, −rW)`). -/
theorem cxfcm_cmatLetters_negWord [Fact (IsIntegral ℤ β)] (hβ : 1 < β) (v r W : ℕ) :
    cmatLetters β (cnegNegWord β (v : ℝ) r W) = cxfcmNegLFAt β v (r * W) W := by
  unfold cmatLetters cnegNegWord clocWord cxfcmNegLFAt toLetters
  rw [← List.map_reverse]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_reverse]
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  simp only [List.length_reverse, List.length_map, List.length_range] at h1
  have hrW : r * W + W = (r + 1) * W := by ring
  have hWle : W ≤ (r + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos r)
  rw [cnegS_digitAt_shift_lt hβ (Nat.cast_nonneg _) (by omega)]
  congr 1
  omega

/-- The low-first letters of the central word on `[−A, A)`: the negative central band followed
by the positive one. -/
theorem cxfcm_cmatLetters_cent [Fact (IsIntegral ℤ β)] (hβ : 1 < β) (v A : ℕ) :
    cmatLetters β (clocWord β ((v : ℝ) * β ^ A) (2 * A) (2 * A)) =
      cxfcmNegLFAt β v 0 A ++ toLetters β (digitsLF β (v : ℝ) 0 A) := by
  unfold cmatLetters clocWord cxfcmNegLFAt toLetters
  rw [← List.map_reverse, ← List.map_append]
  congr 1
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  rw [List.getElem_reverse]
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  simp only [List.length_reverse, List.length_map, List.length_range] at h1
  by_cases hi : i < A
  · rw [List.getElem_append_left (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
    rw [cnegS_digitAt_shift_lt hβ (Nat.cast_nonneg _) (by omega)]
    congr 1; omega
  · push Not at hi
    rw [List.getElem_append_right (by simpa using hi)]
    simp only [digitsLF, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range, zero_add]
    rw [cnegS_digitAt_shift_ge hβ (Nat.cast_nonneg _) (by omega)]
    congr 1; omega

/-! ### The deep word -/

/-- The deep word of a remainder `x` (low first): its greedy digits `⌊β T^i x⌋` down to the
first periodic state, deepest first. -/
def cxfcmDeepLF (β x : ℝ) : List (Dig β) :=
  toLetters β ((List.range (cnegSEntry β x)).map fun i =>
    ⌊β * (betaMap β)^[cnegSEntry β x - 1 - i] x⌋₊)

/-- The entry state of a remainder `x`: its first periodic state. -/
def cxfcmDeepState (β x : ℝ) : ℝ := (betaMap β)^[cnegSEntry β x] x

/-- Paper: c:preperiod-entry. If the entry index is at least `J`, the entry index is
`J + E(r_{−J})`, the entry state is the first periodic state of `r_{−J}`, and the negative word
below `−J` is the deep word of `r_{−J}`. -/
theorem cxfcm_deep_eq [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (hd : 2 ≤ dimP β) (v : ℕ)
    {J : ℕ} (hJ : J ≤ ccharEntryIndex β (v : ℝ)) :
    ccharEntryIndex β (v : ℝ) = J + cnegSEntry β (ccharRemNeg β (v : ℝ) J) ∧
      ccharEntryState β (v : ℝ) = cxfcmDeepState β (ccharRemNeg β (v : ℝ) J) ∧
      cxfcmNegLFAt β v J (ccharEntryIndex β (v : ℝ) - J) =
        cxfcmDeepLF β (ccharRemNeg β (v : ℝ) J) := by
  set x := ccharRemNeg β (v : ℝ) J with hx
  have hshift : ∀ i, ccharRemNeg β (v : ℝ) (J + i) = (betaMap β)^[i] x := fun i =>
    cxfcm_remNeg_add β _ J i
  set Sv := {j : ℕ | ∃ p : ℕ, 0 < p ∧
      (betaMap β)^[p] (ccharRemNeg β (v : ℝ) j) = ccharRemNeg β (v : ℝ) j} with hSv
  set Sx := {i : ℕ | ∃ p : ℕ, 0 < p ∧ (betaMap β)^[p] ((betaMap β)^[i] x) =
      (betaMap β)^[i] x} with hSx
  have hiff : ∀ i, i ∈ Sx ↔ J + i ∈ Sv := fun i => by
    simp only [hSx, hSv, Set.mem_ofPred_eq, hshift]
  have hne : Sv.Nonempty := by
    obtain ⟨j, p, hp, h⟩ := cnegS_exists_periodic hP hd (v := (v : ℤ)) (Int.natCast_nonneg v)
    exact ⟨j, p, hp, h⟩
  have hjv : ccharEntryIndex β (v : ℝ) = sInf Sv := rfl
  have hmem : sInf Sv ∈ Sv := Nat.sInf_mem hne
  have hE : cnegSEntry β x = ccharEntryIndex β (v : ℝ) - J := by
    have h1 : ccharEntryIndex β (v : ℝ) - J ∈ Sx := by
      rw [hiff, Nat.add_sub_cancel' hJ, hjv]; exact hmem
    have h2 : ∀ i ∈ Sx, ccharEntryIndex β (v : ℝ) - J ≤ i := fun i hi => by
      rw [hiff] at hi
      have := Nat.sInf_le hi
      rw [← hjv] at this
      omega
    exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨_, h1⟩ h2)
  refine ⟨by omega, ?_, ?_⟩
  · unfold ccharEntryState cxfcmDeepState
    rw [hE, ← hshift, Nat.add_sub_cancel' hJ]
  · unfold cxfcmNegLFAt cxfcmDeepLF
    rw [hE]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    unfold ccharNegDigit
    rw [show J + (ccharEntryIndex β (v : ℝ) - J) - 1 - i =
      J + (ccharEntryIndex β (v : ℝ) - J - 1 - i) by omega, hshift]

/-! ### The closing path -/

theorem cxfcm_close_eq {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}
    (F : PisotFrame (lowFirst M) β) : cxfcmClose F (Nat.succ_pos _) = cmatReset F := rfl

/-- The negative word followed by the closing path is legal. -/
theorem cxfcm_negClose_legal [Fact (IsIntegral ℤ β)] (hP : IsPisot β) {S : Type} [Fintype S]
    [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S} (F : PisotFrame (lowFirst M) β) (v : ℕ) :
    LegalLF β (cxfcmNegLF β v ++ cxfcmClose F (Nat.succ_pos _)) := by
  rw [cxfcm_close_eq]
  exact (cmat_fullLegal_reset F hP (cxfcm_legalLF_negLFAt hP.2.1 v 0 _)).legalLF

/-- Every word ending in the closing path is padded. -/
theorem cxfcm_close_padded {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}
    (F : PisotFrame (lowFirst M) β) (w : List (Dig β)) :
    Padded β (w ++ cxfcmClose F (Nat.succ_pos _)) :=
  Padded.append_left (Padded.append_left F.padded)

end GelfondSarnak.PisotNumeration
