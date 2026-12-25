import GelfondSarnak.PisotNumeration.CFCmpPath
import GelfondSarnak.PisotNumeration.CFCmpStatement
import GelfondSarnak.PisotNumeration.CTermMarkC5

/-!
# The centred output as a sum over paths

Paper, Appendix C, proof of Proposition `c:finite-state-comparison`, the pointwise algebra:
"Divide the difference by two. […] Expand paths over triples at the window cuts. The central
factor selects the initial state and reads through `A₁W`; lower words and upper grids give
transition entries, and the frozen high word a terminal row."

For a central cut `A ≥ L`, windows `[A + iW, A + (i+1)W)`, `i < m`, a retained window `i₀ < m`
and the frozen high word above `A + mW`, the half centred output `½ (F_L − F̄_L^{orb})(v)` equals
the nested path sum of `CFCmpPath`, started at the triple reached by the central word
(`cfcmp_half_diff_eq`). The word-level form is `cfcmp_half_centred_eq`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The retained window followed by the windows above it and the terminal row: the centred entry
from `t`, summed over exit triples. -/
def cfcmpRetained (Fr : PisotFrame Nm β) (hfin : (caps β).Finite) (wr : List (Dig β))
    (wsA : List (List (Dig β))) (wtop : List (Dig β)) (tab : Q → ℂ) (t : CMatTriple Q) : ℂ :=
  ∑ t' ∈ cfcmpTriples (Q := Q) hfin, (cmatEntryVal Fr ⟨t, t', true⟩ wr : ℂ) *
    cfcmpPathSum Nm hfin wsA (cfcmpTerm Fr wtop tab (CMatMinImage Fr t'.U)) t'

/-- The triple reached by the central word from the state `s`. -/
def cfcmpStart (Nm : Automaton (⌊β⌋₊ + 1) Q) (wc : List (Dig β)) (s : Q) : CMatTriple Q :=
  ⟨typeAfter β (caps β) (wc.map Fin.val), Nm.image Finset.univ wc, Nm.run wc s⟩

theorem cfcmp_start_mem (hfin : (caps β).Finite) (wc : List (Dig β)) (s : Q) :
    cfcmpStart Nm wc s ∈ cfcmpTriples (Q := Q) hfin :=
  (cfcmp_mem_triples hfin).2 ⟨cmatK_typeAfter_sub subset_rfl _,
    Nm.run_mem_image wc (Finset.mem_univ s)⟩

/-- Word-level form: for a legal padded word `w_c w_< w_r w_> w_top`, half the centred output
is the nested path sum over the lower windows `w_<`, the centred retained window `w_r`, the
windows `w_>` and the terminal row. -/
theorem cfcmp_half_centred_eq (hP : IsPisot β) (Fr : PisotFrame Nm β) (hfin : (caps β).Finite)
    {wc wr wtop : List (Dig β)} (wsB wsA : List (List (Dig β)))
    (hleg : LegalLF β (wc ++ (wsB.flatten ++ (wr ++ (wsA.flatten ++ wtop)))))
    (hpad : Padded β (wc ++ (wsB.flatten ++ (wr ++ (wsA.flatten ++ wtop))))) (s : Q)
    (tab : Q → ℂ) :
    (1 / 2 : ℂ) * (tab (Nm.run (wc ++ (wsB.flatten ++ (wr ++ (wsA.flatten ++ wtop)))) s) -
        Fr.orbitAvg (Nm.image Finset.univ (wc ++ (wsB.flatten ++ (wr ++ (wsA.flatten ++ wtop)))))
          tab (Nm.run (wc ++ (wsB.flatten ++ (wr ++ (wsA.flatten ++ wtop)))) s)) =
      cfcmpPathSum Nm hfin wsB (cfcmpRetained Fr hfin wr wsA wtop tab) (cfcmpStart Nm wc s) := by
  rw [cfcmp_pathSum_eq hfin wsB _ (cfcmp_start_mem hfin wc s)]
  have hW : wc ++ (wsB.flatten ++ (wr ++ (wsA.flatten ++ wtop))) =
      wc ++ wsB.flatten ++ wr ++ (wsA.flatten ++ wtop) := by simp [List.append_assoc]
  rw [hW] at hleg hpad ⊢
  have ht := cfcmp_step_mem (Nm := Nm) hfin (cfcmp_start_mem (Nm := Nm) hfin wc s) wsB.flatten
  unfold cfcmpRetained
  rw [cfcmp_centred_sum hP Fr hfin wsA hleg hpad ht (by
    simp only [cfcmpStep, cfcmpStart]; rw [Nm.image_append]) tab]
  simp only [cfcmpStep, cfcmpStart, Nm.run_append, List.append_assoc]

/-- Consecutive windows of width `W` concatenate to the digit word of length `mW`. -/
theorem cfcmp_windows_flatten (x : ℝ) (a W : ℕ) : ∀ m : ℕ,
    ((List.range m).map fun i => toLetters β (digitsLF β x (a + i * W) W)).flatten =
      toLetters β (digitsLF β x a (m * W))
  | 0 => by simp [digitsLF, toLetters]
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, cfcmp_windows_flatten x a W m,
      List.map_singleton, List.flatten_singleton, ← toLetters_append, ← digitsLF_add,
      Nat.succ_mul]

/-- A window whose top `g₀` places lie above the leading place is padded. -/
theorem cfcmp_padded_window (hβ : 1 < β) (x : ℝ) (m n : ℕ) (hg : g0 β ≤ n)
    (ht : topPlace β x ≤ m + n - g0 β) : Padded β (toLetters β (digitsLF β x m n)) := by
  refine ⟨by simpa using hg, fun d hd => ?_⟩
  have hsplit : n = (n - g0 β) + g0 β := by omega
  rw [length_toLetters, length_digitsLF] at hd
  rw [hsplit, digitsLF_add, toLetters_append] at hd
  rw [List.drop_left' (by simp)] at hd
  unfold toLetters digitsLF at hd
  rw [List.map_map, List.mem_map] at hd
  obtain ⟨i, hi, rfl⟩ := hd
  rw [List.mem_range] at hi
  simp only [Function.comp_apply]
  rw [digitAt_eq_zero hβ]
  · simp [digitLetter]
  · omega

omit [DecidableEq Q] in
/-- The word of `F_L` is legal and padded. -/
theorem cfcmp_word_legal_padded (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (L : ℕ) :
    LegalLF β (cfcmpWord β Q x L) ∧ Padded β (cfcmpWord β Q x L) := by
  refine ⟨cterm_legalLF_window hβ hx _ _, cfcmp_padded_window hβ x _ _ ?_ ?_⟩ <;>
    unfold cfcmpTop <;> omega

omit [DecidableEq Q] in
/-- The word of `F_L` split at the central cut `A`, the windows `[A + iW, A + (i+1)W)`
(`i < i₀`, the retained window `i₀`, `i₀ < i < m`) and the frozen high word above `A + mW`. -/
theorem cfcmp_word_split (x : ℝ) (L A W m i₀ : ℕ) (hLA : L ≤ A) (hi : i₀ < m)
    (htop : A + m * W ≤ cfcmpTop β Q x L) :
    cfcmpWord β Q x L = toLetters β (digitsLF β x L (A - L)) ++
      (((List.range i₀).map fun i => toLetters β (digitsLF β x (A + i * W) W)).flatten ++
        (toLetters β (digitsLF β x (A + i₀ * W) W) ++
          (((List.range (m - i₀ - 1)).map fun i =>
              toLetters β (digitsLF β x ((A + (i₀ + 1) * W) + i * W) W)).flatten ++
            toLetters β (digitsLF β x (A + m * W) (cfcmpTop β Q x L - (A + m * W)))))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = i₀ + 1 + k := ⟨m - i₀ - 1, by omega⟩
  have hk : i₀ + 1 + k - i₀ - 1 = k := by omega
  rw [hk, cfcmp_windows_flatten, cfcmp_windows_flatten]
  unfold cfcmpWord
  simp only [← toLetters_append]
  congr 1
  have e1 : (i₀ + 1 + k) * W = i₀ * W + W + k * W := by ring
  have e2 : (i₀ + 1) * W = i₀ * W + W := by ring
  rw [e1] at htop ⊢
  rw [e2]
  generalize cfcmpTop β Q x L = T at htop ⊢
  generalize i₀ * W = P at htop ⊢
  generalize k * W = P' at htop ⊢
  rw [show T - L = (A - L) + (P + (W + (P' + (T - (A + (P + W + P')))))) by omega,
    digitsLF_add, digitsLF_add, digitsLF_add, digitsLF_add]
  simp only [show L + (A - L) = A by omega, Nat.add_assoc]

/-- Paper: proof of c:finite-state-comparison ("Divide the difference by two. […] Expand paths
over triples at the window cuts"): `½ (F_L − F̄_L^{orb})(v)` is the nested path sum, started at
the triple reached by the central word `[L, A)` from the state chosen by the lower rule. -/
theorem cfcmp_half_diff_eq (hP : IsPisot β) (c : Fld β) (Fr : PisotFrame Nm β)
    (hfin : (caps β).Finite) {nτ : ℕ} (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (v : ℝ)
    (hv : 0 ≤ v / (c : ℝ)) (A W m i₀ : ℕ) (hLA : L ≤ A) (hi : i₀ < m)
    (htop : A + m * W ≤ cfcmpTop β Q (v / (c : ℝ)) L) :
    (1 / 2 : ℂ) * cfcmpDiff c Fr R τ D₁ L v =
      cfcmpPathSum Nm hfin
        ((List.range i₀).map fun i => toLetters β (digitsLF β (v / (c : ℝ)) (A + i * W) W))
        (cfcmpRetained Fr hfin (toLetters β (digitsLF β (v / (c : ℝ)) (A + i₀ * W) W))
          ((List.range (m - i₀ - 1)).map fun i =>
            toLetters β (digitsLF β (v / (c : ℝ)) ((A + (i₀ + 1) * W) + i * W) W))
          (toLetters β (digitsLF β (v / (c : ℝ)) (A + m * W)
            (cfcmpTop β Q (v / (c : ℝ)) L - (A + m * W))))
          (R.tab (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v)))
        (cfcmpStart Nm (toLetters β (digitsLF β (v / (c : ℝ)) L (A - L)))
          (R.start (cfcmpLowerWords c τ L v) (clocRem β c D₁ L v))) := by
  have hsplit := cfcmp_word_split (Q := Q) (v / (c : ℝ)) L A W m i₀ hLA hi htop
  obtain ⟨hleg, hpad⟩ := cfcmp_word_legal_padded (Q := Q) hP.2.1 hv L
  rw [hsplit] at hleg hpad
  rw [← cfcmp_half_centred_eq hP Fr hfin _ _ hleg hpad]
  unfold cfcmpDiff cfcmpF cfcmpOrb
  rw [hsplit]

end GelfondSarnak.PisotNumeration
