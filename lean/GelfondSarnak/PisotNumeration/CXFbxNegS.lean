import GelfondSarnak.PisotNumeration.CXFbxNegP
import GelfondSarnak.PisotNumeration.CXFbxPosE

/-!
# The pieces of the negative half

Paper, proof of Theorem `c:full-automata`, the second term `o T̄_+ (T_− − T̄_−) e_in` of
(c:full-centred) `D_−(v) = T̄_+[T ↦ tab_v(T) − T̄_−[tab_v](T)](T_+)`:

* `cxfbxPsi`, `cxfbx_neg_avg_sum`: `D_−(v) = ∑_T NDiff_v(T) · T̄_+[e_T](T_+)` with the positive
  row `Ψ_T(t) = T̄^{orb}_{t.U}[e_T](t.u)`;
* `cxfbxNOTerm`, `cxfbx_nDiff_ord_eq`: half the negative difference as a row at the triple of
  the negative word (ordinary form);
* `cxfbxNTm`, `cxfbx_nTm_agree`: the positive terminal factor of the negative half;
* `cxfbx_negLF_split3`, `cxfbx_nc_hi`, `cxfbx_nc_lastHi`: the splitting at the negative retained
  window and the upper part of a negative centred path;
* `cxfbx_nLV_ne`, `cxfbx_negSet_g₀`, `cxfbx_Ico_erase_split`: the lower values of the negative
  half.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The splitting of the negative word at the retained window `R`. -/
theorem cxfbx_negLF_split3 (v : ℕ) {A₁ R Jm W : ℕ} (hAR : A₁ ≤ R) (hRJ : R < Jm)
    (hJ : Jm * W ≤ ccharEntryIndex β (v : ℝ)) :
    cxfcmNegLF β v = (cxfcmNegLFAt β v (Jm * W) (ccharEntryIndex β (v : ℝ) - Jm * W) ++
      (List.ofFn fun i : Fin (Jm - (R + 1)) =>
        cxfcmNegLFAt β v ((Jm - 1 - i) * W) W).flatten) ++ cxfcmNegLFAt β v (R * W) W ++
      ((List.ofFn fun i : Fin (R - A₁) => cxfcmNegLFAt β v ((R - 1 - i) * W) W) ++
        [cxfcmNegLFAt β v 0 (A₁ * W)]).flatten := by
  rw [cxfcm_negLF_split β v (A := R + 1) (J := Jm) (W := W) (by omega) hJ, cfcmS_range_map]
  have h1 : cxfcmNegLFAt β v 0 ((R + 1) * W) =
      cxfcmNegLFAt β v (R * W) W ++ cxfcmNegLFAt β v 0 (R * W) := by
    rw [show (R + 1) * W = W + R * W by ring, cxfcm_negLFAt_add, zero_add]
  have h2 : cxfcmNegLFAt β v 0 (R * W) =
      (List.ofFn fun i : Fin (R - A₁) => cxfcmNegLFAt β v ((R - 1 - i) * W) W).flatten ++
        cxfcmNegLFAt β v 0 (A₁ * W) := by
    rw [show R * W = (R - A₁) * W + A₁ * W by rw [← Nat.add_mul, Nat.sub_add_cancel hAR],
      cxfcm_negLFAt_add, zero_add, cxfcm_negLFAt_windows β v A₁ W (R - A₁), cfcmS_range_map]
    congr 3
    funext i
    rw [show A₁ + (R - A₁) - 1 - (i : ℕ) = R - 1 - i by omega]
  rw [h1, h2]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

omit [Fact (IsIntegral ℤ β)] in
/-- The upper part of a negative centred path is a chain along its triple sequence. -/
theorem cxfbx_nc_hi {Nm : Automaton (⌊β⌋₊ + 1) Q} {hfin : (caps β).Finite} (A₁ R Jm : ℕ)
    (hRJ : R < Jm) (p : CXFbxNCPath Q hfin (Jm - (R + 1)) (R - A₁)) (G : ℕ → List (Dig β)) :
    cfcmpChain Nm (p.1 : CMatTriple Q) (fun i : Fin (Jm - (R + 1)) => G (Jm - 1 - i))
        (fun i => (p.2.1 i : CMatTriple Q)) =
      ∏ r ∈ Ico (R + 1) Jm, cxfbxNInd Nm (cxfbxNCTr Jm R p) r (G r) := by
  classical
  rw [cxfbx_nChain_eq (R + 1) Jm (by omega)]
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [Finset.mem_Ico] at hr
  have h1 : R < r + 1 := by omega
  have h2 : R < r := by omega
  simp only [cxfbxNInd, cxfbxNCTr, h1, h2, ite_true]

omit [Fact (IsIntegral ℤ β)] [Fintype Q] [DecidableEq Q] in
theorem cxfbx_nc_lastHi [Fintype Q] [DecidableEq Q] {hfin : (caps β).Finite} (A₁ R Jm : ℕ)
    (hRJ : R < Jm) (p : CXFbxNCPath Q hfin (Jm - (R + 1)) (R - A₁)) :
    cfcmpLast (p.1 : CMatTriple Q) (fun i => (p.2.1 i : CMatTriple Q)) =
      cxfbxNCTr Jm R p (R + 1) := by
  rw [cxfbx_nLast_eq (R + 1) Jm (by omega)]
  simp only [cxfbxNCTr, show R < R + 1 by omega, ite_true]

/-- The negative discarded windows of the distinguished group. -/
theorem cxfbx_negSet_g₀ {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) :
    cxfnwNegSet β g₀ ε N g₀ = (cnegNegSet β ε N).erase (cxfnwR β ε N) := by
  classical
  ext r
  simp only [cxfnwNegSet, Finset.mem_filter, Finset.mem_erase, true_and]
  tauto

omit [Fact (IsIntegral ℤ β)] in
theorem cxfbx_Ico_erase_split (f : ℕ → ℂ) {A₁ Hm R : ℕ} (hA : A₁ ≤ R) (hR : R < Hm) :
    ∏ r ∈ (Ico A₁ Hm).erase R, f r = (∏ r ∈ Ico A₁ R, f r) * ∏ r ∈ Ico (R + 1) Hm, f r := by
  rw [← Finset.prod_union]
  · congr 1
    ext r
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Ico]
    omega
  · rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    omega

/-- In a group other than the distinguished one the negative-window lower value is
`cxfbxPLVo`. -/
theorem cxfbx_nLV_ne {Nm : Automaton (⌊β⌋₊ + 1) Q} (Fr : PisotFrame Nm β) {ng : ℕ}
    (g₀ i : Fin ng) (hi : i ≠ g₀) (ε N : ℝ) (F : CXFnwFactors 1 Q) (v : ℝ) :
    cxfnwLowerValue Fr g₀ ε N (fun _ => 0) i F v = cxfbxPLVo β ε N F v := by
  classical
  unfold cxfnwLowerValue cxfbxPLVo
  have hset : cxfnwNegSet β g₀ ε N i = cnegNegSet β ε N := by
    unfold cxfnwNegSet
    exact Finset.filter_true_of_mem fun r _ h => hi h.1
  rw [hset, if_neg hi, mul_one]
  rfl

theorem cxfbx_nLV_norm {Nm : Automaton (⌊β⌋₊ + 1) Q} (Fr : PisotFrame Nm β) {ng nτ : ℕ}
    (g₀ i : Fin ng) (ε N : ℝ) (τ : Fin nτ → ℕ) {F : CXFnwFactors nτ Q} (hF : F.Bounded)
    (v : ℝ) : ‖cxfnwLowerValue Fr g₀ ε N τ i F v‖ ≤ 1 := by
  unfold cxfnwLowerValue
  refine cxfbx_mul_norm_le (cxfbx_mul_norm_le (cxfbx_mul_norm_le
    (cxfbx_prod_norm_le fun r => hF.1 _ _) (cxfbx_prod_norm_le fun r => hF.2.1 _ _))
    (hF.2.2 _)) ?_
  split_ifs
  · unfold cxfnwEntry
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact cmat_factor_abs_le Fr _ _
  · simp

theorem cxfbx_nLV_conj {Nm : Automaton (⌊β⌋₊ + 1) Q} (Fr : PisotFrame Nm β) {ng nτ : ℕ}
    (g₀ i : Fin ng) (ε N : ℝ) (τ : Fin nτ → ℕ) (F : CXFnwFactors nτ Q) (v : ℝ) :
    cxfnwLowerValue Fr g₀ ε N τ i (cxfbxConjF F) v = conj (cxfnwLowerValue Fr g₀ ε N τ i F v) := by
  simp only [cxfnwLowerValue, cxfbxConjF, map_mul, map_prod]
  split_ifs
  · unfold cxfnwEntry; rw [Complex.conj_ofReal]
  · simp

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The positive row `Ψ_T(t) = T̄^{orb}_{t.U}[e_T](t.u)`. -/
def cxfbxPsi (FrP : PisotFrame (lowFirst M) β) (T : S → S) (t : CMatTriple (S → S)) : ℂ :=
  FrP.orbitAvg t.U (cfcmpPt T) t.u

theorem cxfbx_psi_norm (FrP : PisotFrame (lowFirst M) β) (T : S → S) (t : CMatTriple (S → S)) :
    ‖cxfbxPsi FrP T t‖ ≤ 1 :=
  FrP.norm_orbitAvg_le _ _ (fun y => cfcmp_pt_norm_le T y) _

/-- `D_−(v) = ∑_T NDiff_v(T) Ψ_T(t_+(v))`. -/
theorem cxfbx_neg_avg_sum (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S)
    (o : S → ℝ → ℂ) (v : ℕ) :
    cxfcmNeg FrP FrN rad o v = ∑ T, cxfcmNDiff FrN rad o v T *
      cxfbxPsi FrP T (cfcmpStart (lowFirst M) (cfcmpWord β (S → S) (v : ℝ) 0) id) := by
  rw [cxfcm_neg_eq_avg, cfcmp_orbitAvg_sum]
  have hw : cfcmpWord β (S → S) (v : ℝ) 0 = cxfcmPosLF β v (cxfcmCut β S v) := by
    have := cxfbx_word_eq (β := β) (S := S) v
    rwa [cxfbx_one_coe, div_one] at this
  rw [hw]
  rfl

open Classical in
variable (M) in
/-- Half the negative difference as a row at the triple of the negative word (ordinary form). -/
def cxfbxNOTerm (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (T : S → S)
    (C : ℝ) (t : CMatTriple (S → S)) : ℂ :=
  (1 / 2 : ℂ) *
    (if Set.InjOn ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _))) (t.U : Set (S → S)) then
      o (t.u (rad (T M.initial))) C -
        FrN.orbitAvg ((lowFirst M).image t.U (cxfcmClose FrN (Nat.succ_pos _)))
          (cxfbxGU M FrN rad o T t.U C) ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)) t.u)
    else 0)

theorem cxfbx_nOTerm_norm (FrN : PisotFrame (lowFirst M) β) (rad : S → S) {o : S → ℝ → ℂ}
    (ho : ∀ s x, ‖o s x‖ ≤ 1) (T : S → S) (C : ℝ) (t : CMatTriple (S → S)) :
    ‖cxfbxNOTerm M FrN rad o T C t‖ ≤ 1 := by
  unfold cxfbxNOTerm
  rw [norm_mul]
  split_ifs
  · have h1 := ho (t.u (rad (T M.initial))) C
    have h2 := FrN.norm_orbitAvg_le ((lowFirst M).image t.U (cxfcmClose FrN (Nat.succ_pos _)))
      (cxfbxGU M FrN rad o T t.U C) (fun L => ho _ _)
      ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)) t.u)
    have h3 := norm_sub_le (o (t.u (rad (T M.initial))) C)
      (FrN.orbitAvg ((lowFirst M).image t.U (cxfcmClose FrN (Nat.succ_pos _)))
        (cxfbxGU M FrN rad o T t.U C) ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)) t.u))
    norm_num
    linarith
  · simp

/-- Half the negative difference is the ordinary row at the triple of the negative word. -/
theorem cxfbx_nDiff_ord_eq (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    (v : ℕ) (T : S → S) :
    (1 / 2 : ℂ) * cxfcmNDiff FrN rad o v T =
      cxfbxNOTerm M FrN rad o T (ccharEntryState β (v : ℝ))
        (cfcmpStart (lowFirst M) (cxfcmNegLF β v) id) := by
  unfold cxfbxNOTerm
  by_cases hinj : Set.InjOn ((lowFirst M).run (cxfcmClose FrN (Nat.succ_pos _)))
      (((lowFirst M).image Finset.univ (cxfcmNegLF β v) : Finset (S → S)) : Set (S → S))
  · have hU : (cfcmpStart (lowFirst M) (cxfcmNegLF β v) id).U =
        (lowFirst M).image Finset.univ (cxfcmNegLF β v) := rfl
    rw [hU, if_pos hinj]
    unfold cxfcmNDiff cxfcmNegTab cxfcmCloseAvg
    rw [if_pos hinj]
    rfl
  · have hU : (cfcmpStart (lowFirst M) (cxfcmNegLF β v) id).U =
        (lowFirst M).image Finset.univ (cxfcmNegLF β v) := rfl
    rw [hU, if_neg hinj, cxfcm_nDiff_of_not_inj FrN rad o v T hinj]

variable (M) in
/-- The positive terminal factor of the negative half: `Ψ_T` after the terminal word from
`J_t W`. -/
def cxfbxNTm (FrP : PisotFrame (lowFirst M) β) (T : S → S) (t : CMatTriple (S → S)) (h : ℕ)
    (x : ℝ) : ℂ :=
  cxfbxPsi FrP T (cfcmpStep (lowFirst M) t
    (toLetters β (digitsLF β x h (cfcmpTop β (S → S) x 0 - h))))

theorem cxfbx_nTm_agree (hβ : 1 < β) (FrP : PisotFrame (lowFirst M) β) (T : S → S)
    (t : CMatTriple (S → S)) (h : ℕ) {x y : ℝ} (hx : β ^ h ≤ x) (hy : 0 ≤ y)
    (hag : ∀ l, h ≤ l → digitAt β y l = digitAt β x l) :
    cxfbxNTm M FrP T t h y = cxfbxNTm M FrP T t h x := by
  unfold cxfbxNTm
  have := cfcmS_top_agree (Q := S → S) hβ (1 : Fld β) 0 h (x := x) (y := y)
    (by rw [cxfbx_one_coe, div_one]; exact (pow_pos (by linarith) h).le.trans hx)
    (by rw [cxfbx_one_coe, div_one]; exact hy)
    (by rw [cxfbx_one_coe, div_one]; exact lt_topPlace_of_pow_le hβ hx)
    (by simpa only [cxfbx_one_coe, div_one] using hag)
  simp only [cxfbx_one_coe, div_one] at this
  rw [this]

end GelfondSarnak.PisotNumeration
