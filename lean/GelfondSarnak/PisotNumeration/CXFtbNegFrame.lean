import GelfondSarnak.PisotNumeration.CXFtbNeg
import GelfondSarnak.PisotNumeration.CMatKCond

/-!
# The projected negative transition (`c:full-automata`, c:negative-quotient-value)

Paper, proof of Theorem `c:full-automata`, paragraph "Finite data for the projected output":
"Let `l < 0` end the successful negative terminal reset. [...] The intervening word has value
(c:negative-quotient-value). [...] For its exit type `a_−` append the fixed closing path
`u_− = c_{a_−}z_−`. This ends in the zero padding of `z_−`, and `g(U,u_−) = 1` for the known exit
image `U`, so its framed action is unchanged. The appended padded path starts at `a₀`, has length
`−l + |u_−|` and value `β^{−l}r_0 − r_l + β^{−l}val_β(u_−)`. Thus Lemma `c:frame-quotient`
evaluates the projected transition by `A_{0,−}^{−l+|u_−|} Ξ_−(β^{−l}r_0 − r_l +
β^{−l}val_β(u_−))`."

* `cxftb_rho_letters`: the reset letters are `0^{g₀}z` (`cmatReset`);
* `cxftb_negLF_split`: on a negative reset at the places `−(m+|ρ|), …, −(m+1)` the negative word
  is `p z w` with `p = (deep word) 0^{g₀}` and `w` the word from `−m` to the radix;
* `cxftbNegFrame_holds : CXFtbNegFrame`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The reset letters `0^{g₀}z`. -/
theorem cxftb_rho_letters (F : PisotFrame (lowFirst M) β) :
    toLetters β (cTermRho F) = cmatReset F := by
  unfold cTermRho cmatReset
  rw [toLetters_append, cread_toLetters_replicate, toLetters_map_val]

theorem cxftb_close_eq (F : PisotFrame (lowFirst M) β) :
    cxftbClose F (Nat.succ_pos _) = cmatReset F := rfl

/-- On a negative reset at the places `−(m+|ρ|), …, −(m+1)`, above the first entry, the
negative word splits as (deep word) `0^{g₀} z` (word above the reset). -/
theorem cxftb_negLF_split (F : PisotFrame (lowFirst M) β) {v m : ℕ}
    (hj : m + (cTermRho F).length ≤ ccharEntryIndex β (v : ℝ))
    (hres : cxftbNegLFAt β v m (cTermRho F).length = toLetters β (cTermRho F)) :
    cxftbNegLFAt β v m (ccharEntryIndex β (v : ℝ) - m) =
        cxftbNegLFAt β v (m + (cTermRho F).length)
          (ccharEntryIndex β (v : ℝ) - m - (cTermRho F).length) ++ cmatReset F ∧
      cxftbNegLF β v = cxftbNegLFAt β v m (ccharEntryIndex β (v : ℝ) - m) ++
        cxftbNegLFAt β v 0 m := by
  constructor
  · rw [← cxftb_rho_letters F, ← hres, ← cxftb_negLFAt_add]
    congr 1
    omega
  · unfold cxftbNegLF
    conv_lhs => rw [show ccharEntryIndex β (v : ℝ) = (ccharEntryIndex β (v : ℝ) - m) + m by omega]
    rw [cxftb_negLFAt_add, zero_add]

/-- Paper: c:full-automata, (c:negative-quotient-value) with Lemma `c:frame-quotient`: the
projected negative transition after a negative reset. -/
theorem cxftbNegFrame_holds : CXFtbNegFrame := by
  intro β _ hP S _ _ M Fr rad o v m hj hres
  have hβ : 1 < β := hP.2.1
  obtain ⟨htop, hneg⟩ := cxftb_negLF_split Fr hj hres
  set j := ccharEntryIndex β (v : ℝ) with hjdef
  set deep := cxftbNegLFAt β v (m + (cTermRho Fr).length) (j - m - (cTermRho Fr).length)
    with hdeep
  set wmid := cxftbNegLFAt β v 0 m with hwmid
  set top := cxftbNegLFAt β v m (j - m) with htopdef
  have hy : (lowFirst M).run top id ∈ Fr.V0 := by
    rw [htop, (lowFirst M).run_append]; exact cmat_run_reset_mem Fr _
  refine ⟨hy, fun T => ?_⟩
  set tab : (S → S) → ℂ := fun L => o (L (rad (T M.initial))) (ccharEntryState β (v : ℝ))
    with htab
  have hlegal : LegalLF β (cxftbNegLF β v) := cxftb_legalLF_negLFAt hβ v 0 j
  have hdeepL : LegalLF β deep := cxftb_legalLF_negLFAt hβ v _ _
  have hwmidL : LegalLF β wmid := cxftb_legalLF_negLFAt hβ v 0 m
  -- the full word with the closing path
  have hlegU : LegalLF β (cxftbNegLF β v ++ cmatReset Fr) :=
    (cmat_fullLegal_reset Fr hP hlegal).legalLF
  have hwU : LegalLF β (wmid ++ cmatReset Fr) := (cmat_fullLegal_reset Fr hP hwmidL).legalLF
  have hRp : Padded β (cmatReset Fr) := Padded.append_left (w := List.replicate (g0 β) 0) Fr.padded
  have hwUp : Padded β (wmid ++ cmatReset Fr) := Padded.append_left hRp
  have hsplitU : cxftbNegLF β v ++ cmatReset Fr =
      (deep ++ List.replicate (g0 β) 0) ++ Fr.z ++ (wmid ++ cmatReset Fr) := by
    rw [hneg, htop]
    simp only [cmatReset, List.append_assoc]
  -- the exit image
  have himg0 : (lowFirst M).image Finset.univ (deep ++ cmatReset Fr) = Fr.V0 := cmatK_image_reset Fr hP hdeepL
  have hU : (lowFirst M).image Finset.univ (cxftbNegLF β v) = (lowFirst M).image Fr.V0 wmid := by
    rw [hneg, htop, (lowFirst M).image_append, himg0]
  have hcardU : ((lowFirst M).image Fr.V0 wmid).card ≤ Fr.V0.card := (lowFirst M).image_card_le _ _
  have hcardUu : Fr.V0.card ≤ ((lowFirst M).image ((lowFirst M).image Fr.V0 wmid) (cmatReset Fr)).card := by
    rw [← hU, ← (lowFirst M).image_append]
    exact Fr.minimal.2 _ hlegU
  have hinj : Set.InjOn ((lowFirst M).run (cmatReset Fr)) ((lowFirst M).image Fr.V0 wmid : Set (S → S)) :=
    Finset.injOn_of_card_image_eq
      (le_antisymm ((lowFirst M).image_card_le _ _) (hcardU.trans hcardUu))
  have hV : (lowFirst M).image Fr.V0 (wmid ++ cmatReset Fr) = Fr.V0 := by
    refine Finset.eq_of_subset_of_card_le (cmat_image_sub_V0 Fr wmid Fr.V0) ?_
    rw [(lowFirst M).image_append]
    exact hcardUu
  -- evaluate
  unfold cxftbNegTab cxftbCloseAvg
  rw [cxftb_close_eq Fr, hU, if_pos hinj]
  rw [← hU, ← (lowFirst M).image_append, ← (lowFirst M).run_append, hsplitU,
    Fr.orbitAvg_reset hP (hsplitU ▸ hlegU) hwUp, hV,
    Fr.cls_eq_A0_xi hP (Nat.succ_pos _) Fr.V0_minImage hwU hwUp, valLF_append,
    cxftb_negValue hβ v 0 m, zero_add, List.length_append, cxftb_negLFAt_length]
  have hst : (lowFirst M).run ((deep ++ List.replicate (g0 β) 0) ++ Fr.z) id = (lowFirst M).run top id := by
    rw [htop]; simp only [cmatReset, List.append_assoc]
  congr 1
  exact Subtype.ext hst

end GelfondSarnak.PisotNumeration
