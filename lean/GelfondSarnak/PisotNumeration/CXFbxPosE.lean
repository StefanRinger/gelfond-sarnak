import GelfondSarnak.PisotNumeration.CXFbxPosO
import GelfondSarnak.PisotNumeration.CXFbxPath
import GelfondSarnak.PisotNumeration.CFCmSScaleI

/-!
# The slot expansions of the positive half

Paper, proof of Theorem `c:full-automata`, the first term `o (T_+ − T̄_+) T_− e_in` of
(c:full-centred): at every window parameter set, half the positive centred half has a centred
slot expansion (`cxfbx_pos_cexp`) with lower values `cxfcmPLowerValue` (the retained centred
entries are admissible or the slot vanishes: "illegal paths vanish on both sides",
`cxfbx_entryOK`) and an ordinary one (`cxfbx_pos_oexp`) with the lower values `cxfbxPLVo` of
a group without the retained window, both with at most `cxfbxPm` slots (depending on `ε` only).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

section Generic

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}

theorem cxfbx_mul_norm_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb

theorem cxfbx_prod_norm_le {s : Finset ℕ} {f : ℕ → ℂ} (h : ∀ r, ‖f r‖ ≤ 1) :
    ‖∏ r ∈ s, f r‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun r _ => h r

theorem cxfbx_pLV_norm (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ i : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) {F : CXFnwFactors nτ Q} (hF : F.Bounded) (v : ℝ) :
    ‖cxfcmPLowerValue Fr g₀ ε N τ i F v‖ ≤ 1 := by
  unfold cxfcmPLowerValue
  refine cxfbx_mul_norm_le (cxfbx_mul_norm_le (cxfbx_mul_norm_le
    (cxfbx_prod_norm_le fun r => hF.1 _ _) (cxfbx_prod_norm_le fun r => hF.2.1 _ _))
    (hF.2.2 _)) ?_
  split_ifs
  · unfold cxfcmPEntry
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact cmat_factor_abs_le Fr _ _
  · simp

theorem cxfbx_pLVo_norm (ε N : ℝ) {F : CXFnwFactors 1 Q} (hF : F.Bounded) (v : ℝ) :
    ‖cxfbxPLVo β ε N F v‖ ≤ 1 := by
  unfold cxfbxPLVo
  exact cxfbx_mul_norm_le (cxfbx_mul_norm_le
    (cxfbx_prod_norm_le fun r => hF.1 _ _) (cxfbx_prod_norm_le fun r => hF.2.1 _ _)) (hF.2.2 _)

theorem cxfbx_pLV_conj (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ i : Fin ng) (ε N : ℝ)
    (τ : Fin nτ → ℕ) (F : CXFnwFactors nτ Q) (v : ℝ) :
    cxfcmPLowerValue Fr g₀ ε N τ i (cxfbxConjF F) v = conj (cxfcmPLowerValue Fr g₀ ε N τ i F v) := by
  simp only [cxfcmPLowerValue, cxfbxConjF, map_mul, map_prod]
  split_ifs
  · unfold cxfcmPEntry; rw [Complex.conj_ofReal]
  · simp

open Classical in
/-- Paper: proof of c:finite-state-comparison ("Illegal paths vanish on both sides"), for the
positive word of `v` from the cut `0`: a nonzero start indicator, chain and centred retained
entry give an admissible entry. -/
theorem cxfbx_entryOK (hβ : 1 < β) (Fr : PisotFrame Nm β) (hfin : (caps β).Finite) {v : ℝ}
    (hv : 0 ≤ v) (tr : ℕ → CMatTriple Q) (s : Q) {A₁ W r₀ Jt : ℕ} (hA : A₁ < r₀)
    (hrJ : r₀ ≤ Jt) (htop : Jt * W ≤ cfcmpTop β Q v 0)
    (hmem : tr r₀ ∈ cfcmpTriples (Q := Q) hfin)
    (hI : cfcmpStart Nm (toLetters β (digitsLF β v 0 (A₁ * W))) s = tr A₁)
    (hc : ∏ r ∈ Ioc A₁ (r₀ - 1), cfcmSInd Nm tr r (cmatLetters β (clocWord β v (r * W) W)) ≠ 0)
    (he : cmatEntryVal Fr ⟨tr (r₀ - 1), tr r₀, true⟩
      (cmatLetters β (clocWord β v (r₀ * W) W)) ≠ 0) :
    CMatEntryOK (β := β) Nm ⟨tr (r₀ - 1), tr r₀, true⟩ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, r₀ = A₁ + i₀ + 1 := ⟨r₀ - A₁ - 1, by omega⟩
  obtain ⟨m', hm'⟩ : ∃ m', Jt = r₀ + m' := ⟨Jt - r₀, by omega⟩
  have hr1 : r₀ - 1 = A₁ + i₀ := by omega
  rw [hr1] at hc he ⊢
  have hI' : cfcmpStart Nm (toLetters β (digitsLF β v 0 (A₁ * W - 0))) s = tr A₁ := by
    rw [Nat.sub_zero]; exact hI
  have hG := cfcmS_G_eq (β := β) v W
  have hchain := cfcmS_chain_eq (Nm := Nm) tr A₁ (tr A₁) (fun i : Fin i₀ => tr (A₁ + 1 + i))
    (fun i => toLetters β (digitsLF β v (A₁ * W + i * W) W))
    (fun r => cmatLetters β (clocWord β v (r * W) W)) rfl (fun _ => rfl) (fun i => by
      show _ = cmatLetters β (clocWord β v ((A₁ + 1 + (i : ℕ)) * W) W)
      rw [show A₁ + 1 + (i : ℕ) = (A₁ + i) + 1 by omega, hG, add_mul])
  have hlast := cfcmS_last_eq tr A₁ (tr A₁) (fun i : Fin i₀ => tr (A₁ + 1 + i)) rfl
    (fun _ => rfl)
  have hw : cmatLetters β (clocWord β v (r₀ * W) W) =
      toLetters β (digitsLF β v (A₁ * W + i₀ * W) W) := by
    rw [hi₀, hG, add_mul]
  rw [hw] at he
  have htop' : A₁ * W + (i₀ + 1 + m') * W ≤ cfcmpTop β Q v 0 := by
    have : Jt * W = A₁ * W + (i₀ + 1 + m') * W := by rw [hm', hi₀]; ring
    omega
  have hleg0 := (cfcmp_word_legal_padded (Q := Q) hβ hv 0).1
  rw [cfcmp_word_split (Q := Q) v 0 (A₁ * W) W (i₀ + 1 + m') i₀ (Nat.zero_le _) (by omega)
    htop', cfcmS_range_map] at hleg0
  have h := cfcmp_entryOK_of_ne hβ Fr hfin _ (cfcmS_prefix_legal hβ hleg0) s
    (fun i : Fin i₀ => tr (A₁ + 1 + i)) hmem (by rw [hI', hchain]; exact hc)
    (by rw [hI', hlast]; exact_mod_cast he)
  rw [hI', hlast] at h
  exact h

end Generic

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

variable (S) in
/-- The bound for the number of two-sided paths at `ε`. -/
def cxfbxPm (hfin : (caps β).Finite) (sh : CSampLocalShape β) (ε : ℝ) : ℝ :=
  (Fintype.card (S → S) : ℝ) *
    (((cfcmpTriples (Q := S → S) hfin).card : ℝ) + 1) ^ (⌊sh.Lstar * (2 / ε) + 1⌋₊ + 2) *
    (((cfcmpTriples (Q := S → S) hfin).card : ℝ) + 1) ^
      (⌊sh.Lstar * (2 / (ε * csampNu β)) + 1⌋₊ + 2)

theorem cxfbx_pm_nonneg (hfin : (caps β).Finite) (sh : CSampLocalShape β) (ε : ℝ) :
    0 ≤ cxfbxPm S hfin sh ε := by
  unfold cxfbxPm; positivity

end GelfondSarnak.PisotNumeration
