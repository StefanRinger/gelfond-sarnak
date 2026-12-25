import GelfondSarnak.PisotNumeration.CXFbxNegT
import GelfondSarnak.PisotNumeration.CXFbxPosF

/-!
# The path bounds of the negative centred half and the centred comparison

Paper, proof of Theorem `c:full-automata`:

* `cxfbx_neg_cexp`, `cxfbx_neg_oexp`: the centred (negative retained entry of
  c:negative-window) and the ordinary slot expansions of `½ D_−` at every window parameter set,
  with at most `cxfbxPm` slots;
* `cxfbx_negPath`: the path bounds `CXFbxNegPathStatement`;
* `cxfcm_comparison_of_sampling`: (c:full-centred), the centred
  comparison `CXFcmStatement`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

section Card

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fact (IsIntegral ℤ β)] in
theorem cxfbx_card_P (hfin : (caps β).Finite) (n m : ℕ) (h : n + 1 ≤ m) :
    (Fintype.card (CXFbxPPath Q hfin n) : ℝ) ≤
      (((cfcmpTriples (Q := Q) hfin).card : ℝ) + 1) ^ m := by
  simp only [CXFbxPPath, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]
  push_cast
  set T : ℝ := ((cfcmpTriples (Q := Q) hfin).card : ℝ)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  rw [show T * T ^ n = T ^ (n + 1) by ring]
  calc T ^ (n + 1) ≤ (T + 1) ^ (n + 1) := pow_le_pow_left₀ hT (by linarith) _
    _ ≤ (T + 1) ^ m := pow_le_pow_right₀ (by linarith) h

omit [Fact (IsIntegral ℤ β)] in
theorem cxfbx_card_NC (hfin : (caps β).Finite) (n₁ n₂ m : ℕ) (h : n₁ + n₂ + 3 ≤ m) :
    (Fintype.card (CXFbxNCPath Q hfin n₁ n₂) : ℝ) ≤
      (((cfcmpTriples (Q := Q) hfin).card : ℝ) + 1) ^ m := by
  simp only [CXFbxNCPath, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]
  push_cast
  set T : ℝ := ((cfcmpTriples (Q := Q) hfin).card : ℝ)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  rw [show T * (T ^ n₁ * (T * (T ^ n₂ * T))) = T ^ (n₁ + n₂ + 3) by ring]
  calc T ^ (n₁ + n₂ + 3) ≤ (T + 1) ^ (n₁ + n₂ + 3) := pow_le_pow_left₀ hT (by linarith) _
    _ ≤ (T + 1) ^ m := pow_le_pow_right₀ (by linarith) h

end Card

theorem cxfbx_ind_norm (p : Prop) [Decidable p] : ‖(if p then (1 : ℂ) else 0)‖ ≤ 1 := by
  split_ifs <;> simp

theorem cxfbx_A1_pos (hP : IsPisot β) (hd : 2 ≤ dimP β) : 1 ≤ csampA1 β := by
  unfold csampA1
  have hν := csep_nu_pos hP hd
  exact Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)

theorem cxfbx_K_eq (sh : CSampLocalShape β) (hA1 : 1 ≤ csampA1 β) {ε N : ℝ} {Jt Jm : ℕ}
    (hwin : CXFcmWin sh ε N Jt Jm) :
    cxfnwK β ε N = (cxfnwR β ε N + 1) * csampW β ε N := by
  have hAR := hwin.2.1
  have hM : 1 ≤ cxfnwM β ε N := by unfold cxfnwR at hAR; omega
  unfold cxfnwK cxfnwR
  rw [Nat.sub_add_cancel hM, mul_comm]

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper: proof of c:full-automata, the centred slot expansion of `½ D_−` with the lower
values `cxfnwLowerValue` (negative retained entry) in the distinguished group. -/
theorem cxfbx_neg_cexp (hP : IsPisot β) (hd : 2 ≤ dimP β) (FrP FrN : PisotFrame (lowFirst M) β)
    (rad : S → S) {o : S → ℝ → ℂ} (ho : ∀ s x, ‖o s x‖ ≤ 1) (hfin : (caps β).Finite)
    (sh : CSampLocalShape β) (ε N : ℝ) (Jt Jm : ℕ) (hwin : CXFcmWin sh ε N Jt Jm) :
    CXFbxCExp β (lowFirst M)
      (fun F : CXFnwFactors 1 (S → S) => cxfnwLowerValue FrN sh.g₀ ε N (fun _ => 0) sh.g₀ F)
      ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
      (fun v => (1 / 2 : ℂ) * cxfcmNeg FrP FrN rad o v) (cxfbxPm S hfin sh ε) := by
  have hβ := hP.2.1
  have hK := cxfbx_K_eq sh (cxfbx_A1_pos hP hd) hwin
  have hAH := hwin.1.1
  have hHJ := hwin.1.2.2.2.2.1
  have hJU := hwin.1.2.2.2.2.2.1
  have hAR := hwin.2.1
  have hRH := hwin.2.2.1
  have hHmJ := hwin.2.2.2.1
  have hJmU := hwin.2.2.2.2.1
  obtain ⟨hJtB, hJmB⟩ := cxfbx_win_bound sh hwin
  have hRJ : cxfnwR β ε N < Jm := hRH.trans_le hHmJ
  let e := Fintype.equivFin (CXFbxNegCPath S hfin (Jt - csampA1 β) (Jm - (cxfnwR β ε N + 1))
    (cxfnwR β ε N - csampA1 β))
  refine ⟨Fintype.card (CXFbxNegCPath S hfin (Jt - csampA1 β) (Jm - (cxfnwR β ε N + 1))
      (cxfnwR β ε N - csampA1 β)), ?_,
    fun i => cxfbxNCSlot FrP FrN rad o sh.g₀ ε N Jt Jm (cxfnwR β ε N) (e.symm i),
    fun i => cxfbxNCFac (M := M) ε N Jm (cxfnwR β ε N) (e.symm i), fun i => ?_,
    fun i => cxfbx_fac_bounded _ _ _ _ _ _ _ _, fun _ _ => rfl, fun i x y hx hy hag => ?_,
    fun i => ?_, fun v hv => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    unfold cxfbxPm
    exact mul_le_mul (mul_le_mul_of_nonneg_left (cxfbx_card_P hfin _ _ (by omega))
      (Nat.cast_nonneg _)) (cxfbx_card_NC hfin _ _ _ (by omega)) (Nat.cast_nonneg _)
      (by positivity)
  · exact cxfbx_slotOf_bounded (lowFirst M) _ _ _ _
      (fun x => cxfbx_nLV_norm FrN _ _ ε N _ (cxfbx_fac_bounded _ _ _ _ _ _ _ _) x)
      (fun x => cxfbx_mul_norm_le (cxfbx_ind_norm _) (cxfbx_nTerm_norm FrN rad ho _ _ _ _))
      (fun x => cxfbx_psi_norm FrP _ _)
  · exact cxfbx_nTm_agree hβ FrP _ _ _ hx hy hag
  · refine ⟨_, rfl, rfl, ?_⟩
    set np := (e.symm i).2.2 with hnp
    set trn := cxfbxNCTr Jm (cxfnwR β ε N) np with htrn
    by_cases hok : CMatEntryOK (β := β) (lowFirst M)
        ⟨trn (cxfnwR β ε N + 1), trn (cxfnwR β ε N), true⟩
    · exact Or.inl hok
    · right
      intro v hv
      by_contra hne
      apply hok
      obtain ⟨-, -, hDe⟩ := cxfcm_deep_eq hP hd v hv.2
      unfold cxfbxNCSlot at hne
      rw [cxfbx_val_slotOf ε N _ _ Jt Jm hJU hJmU.le] at hne
      have h4 := left_ne_zero_of_mul hne
      have hdeep := right_ne_zero_of_mul h4
      have h3 := left_ne_zero_of_mul h4
      have hnup := right_ne_zero_of_mul h3
      have hFl := left_ne_zero_of_mul (left_ne_zero_of_mul h3)
      unfold cxfbxNCFac at hFl
      rw [cxfbx_nLV_eq hβ, if_pos rfl, cxfbx_negSet_g₀] at hFl
      unfold cnegNegSet at hFl
      rw [cxfbx_Ico_erase_split _ hAR hRH] at hFl
      have hent := right_ne_zero_of_mul hFl
      have hmid := right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul hFl)))
      simp only [cxfcm_cmatLetters_negWord hβ] at hnup
      have hhi : ∏ r ∈ Ico (cxfnwR β ε N + 1) Jm, cxfbxNInd (lowFirst M) trn r
          (cxfcmNegLFAt β v (r * csampW β ε N) (csampW β ε N)) ≠ 0 := by
        rw [← Finset.prod_Ico_consecutive _ (show cxfnwR β ε N + 1 ≤ cnegHm β ε N by omega)
          hHmJ]
        exact mul_ne_zero hmid hnup
      have hst : cfcmpStart (lowFirst M) (cxfcmNegLFAt β v (Jm * csampW β ε N)
          (ccharEntryIndex β (v : ℝ) - Jm * csampW β ε N)) id = (np.1 : CMatTriple (S → S)) := by
        unfold cxfbxNCDeep at hdeep
        rw [hDe]
        by_contra h
        exact left_ne_zero_of_mul hdeep (if_neg h)
      have he : cmatEntryVal FrN ⟨trn (cxfnwR β ε N + 1), trn (cxfnwR β ε N), true⟩
          (cxfcmNegLFAt β v (cxfnwR β ε N * csampW β ε N) (csampW β ε N)) ≠ 0 := by
        unfold cxfnwEntry cxfnwWord at hent
        simp only [cmatFactor] at hent
        rw [hK] at hent
        rw [← cxfcm_cmatLetters_negWord hβ v]
        exact_mod_cast hent
      have hR : trn (cxfnwR β ε N) = (np.2.2.1 : CMatTriple (S → S)) := by
        rw [htrn]
        simp only [cxfbxNCTr, lt_irrefl, ite_false]
        exact cxfbx_nSeq_top _ _ _
      have hleg : LegalLF β (cxfcmNegLFAt β v (Jm * csampW β ε N)
          (ccharEntryIndex β (v : ℝ) - Jm * csampW β ε N) ++
          (List.ofFn fun i : Fin (Jm - (cxfnwR β ε N + 1)) =>
            cxfcmNegLFAt β v ((Jm - 1 - i) * csampW β ε N) (csampW β ε N)).flatten ++
          cxfcmNegLFAt β v (cxfnwR β ε N * csampW β ε N) (csampW β ε N)) := by
        have h := cxfcm_legalLF_negLFAt hβ v 0 (ccharEntryIndex β (v : ℝ))
        rw [show cxfcmNegLFAt β v 0 (ccharEntryIndex β (v : ℝ)) = cxfcmNegLF β v from rfl,
          cxfbx_negLF_split3 v hAR hRJ hv.2] at h
        exact LegalLF.infix hβ (a := []) (by rw [List.nil_append]; exact h)
      have hch := cxfbx_nc_hi (Nm := lowFirst M) (csampA1 β) (cxfnwR β ε N) Jm hRJ np
        (fun r => cxfcmNegLFAt β v (r * csampW β ε N) (csampW β ε N))
      have hlast := cxfbx_nc_lastHi (csampA1 β) (cxfnwR β ε N) Jm hRJ np
      have h := cfcmp_entryOK_of_ne hβ FrN hfin _ hleg id
        (fun i => (np.2.1 i : CMatTriple (S → S))) (t' := (np.2.2.1 : CMatTriple (S → S)))
        np.2.2.1.2 (by rw [hst, hch]; exact hhi) (by rw [hst, hlast, ← hR]; exact_mod_cast he)
      rw [hst, hlast, ← hR] at h
      exact h
  · show (1 / 2 : ℂ) * cxfcmNeg FrP FrN rad o v = _
    rw [cxfbx_neg_centred_exp hP hd FrP FrN rad o hfin sh ε N Jt Jm hwin hK v hv,
      cxfbx_sum_fin]

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper: proof of c:full-automata, the ordinary slot expansion of `½ D_−` with the lower
values `cxfbxPLVo` of a group without the retained window. -/
theorem cxfbx_neg_oexp (hP : IsPisot β) (hd : 2 ≤ dimP β) (FrP FrN : PisotFrame (lowFirst M) β)
    (rad : S → S) {o : S → ℝ → ℂ} (ho : ∀ s x, ‖o s x‖ ≤ 1) (hfin : (caps β).Finite)
    (sh : CSampLocalShape β) (ε N : ℝ) (Jt Jm : ℕ) (hwin : CXFcmWin sh ε N Jt Jm) :
    CXFbxOExp β (fun F : CXFnwFactors 1 (S → S) => cxfbxPLVo β ε N F) ε N
      (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
      (fun v => (1 / 2 : ℂ) * cxfcmNeg FrP FrN rad o v) (cxfbxPm S hfin sh ε) := by
  have hβ := hP.2.1
  have hAH := hwin.1.1
  have hHJ := hwin.1.2.2.2.2.1
  have hAR := hwin.2.1
  have hRH := hwin.2.2.1
  have hHmJ := hwin.2.2.2.1
  obtain ⟨hJtB, hJmB⟩ := cxfbx_win_bound sh hwin
  let e := Fintype.equivFin (CXFbxNegOPath S hfin (Jt - csampA1 β) (Jm - csampA1 β))
  refine ⟨Fintype.card (CXFbxNegOPath S hfin (Jt - csampA1 β) (Jm - csampA1 β)), ?_,
    fun i => cxfbxNOSlot FrP FrN rad o ε N Jt Jm (e.symm i),
    fun i => cxfbxNOFac (M := M) ε N Jm (e.symm i), fun i => ?_,
    fun i => cxfbx_fac_bounded _ _ _ _ _ _ _ _, fun _ _ => rfl, fun i x y hx hy hag => ?_,
    fun v hv => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    unfold cxfbxPm
    exact mul_le_mul (mul_le_mul_of_nonneg_left (cxfbx_card_P hfin _ _ (by omega))
      (Nat.cast_nonneg _)) (cxfbx_card_N hfin _ _ (by omega)) (Nat.cast_nonneg _)
      (by positivity)
  · exact cxfbx_slotOf_bounded (lowFirst M) _ _ _ _
      (fun x => cxfbx_pLVo_norm ε N (cxfbx_fac_bounded _ _ _ _ _ _ _ _) x)
      (fun x => cxfbx_mul_norm_le (cxfbx_ind_norm _) (cxfbx_nOTerm_norm FrN rad ho _ _ _))
      (fun x => cxfbx_psi_norm FrP _ _)
  · exact cxfbx_nTm_agree hβ FrP _ _ _ hx hy hag
  · show (1 / 2 : ℂ) * cxfcmNeg FrP FrN rad o v = _
    rw [cxfbx_neg_ord_exp hP hd FrP FrN rad o hfin sh ε N Jt Jm hwin v hv, cxfbx_sum_fin]

/-- Paper: proof of c:full-automata, the path bounds of the negative centred half. -/
theorem cxfbx_negPath : CXFbxNegPathStatement := by
  intro β _ hP hβZ _ S _ _ M _ FrP FrN rad o ho P hPI _ _ hPpos k
  have hβ := hP.2.1
  have hd : 2 ≤ dimP β := two_le_dimP (fun n h => hβZ n h.symm)
  have hfin := caps_finite hP
  refine ⟨1, fun _ => 0, fun sh hng hnS => ⟨1, one_pos, fun ε _ _ =>
    ⟨cxfbxPm S hfin sh ε, cxfbx_pm_nonneg hfin sh ε, ?_⟩⟩, fun sh hng hnS => ⟨1, one_pos,
    fun ε _ _ => ⟨cxfbxPm S hfin sh ε * cxfbxPm S hfin sh ε,
      mul_nonneg (cxfbx_pm_nonneg hfin sh ε) (cxfbx_pm_nonneg hfin sh ε), ?_⟩⟩⟩
  · exact cxfbx_pathI_of hβ sh hng hnS (lowFirst M) (cxfcmRepN sh k)
      (fun ε N i F => cxfnwLowerValue FrN sh.g₀ ε N (fun _ => 0) i F) (cxfcmNeg FrP FrN rad o)
      P hPI hPpos (fun _ => 0) (fun _ => rfl) ε _
      (fun N Jt Jm hwin => cxfbx_neg_cexp hP hd FrP FrN rad ho hfin sh ε N Jt Jm hwin)
  · exact cxfbx_pathII_of hβ sh hng hnS (lowFirst M) (cxfcmRepN sh k)
      (fun ε N i F => cxfnwLowerValue FrN sh.g₀ ε N (fun _ => 0) i F)
      (fun ε N F => cxfbxPLVo β ε N F)
      (fun ε N i hi F x => cxfbx_nLV_ne FrN sh.g₀ i hi ε N F x)
      (fun ε N F x => cxfbx_nLV_conj FrN _ _ ε N _ F x) (cxfcmNeg FrP FrN rad o) P hPI hPpos
      (fun _ => 0) (fun _ => rfl) ε _ _
      (fun N Jt Jm hwin => cxfbx_neg_cexp hP hd FrP FrN rad ho hfin sh ε N Jt Jm hwin)
      (fun N Jt Jm hwin => cxfbx_neg_oexp hP hd FrP FrN rad ho hfin sh ε N Jt Jm hwin)

end GelfondSarnak.PisotNumeration
