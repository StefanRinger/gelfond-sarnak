import GelfondSarnak.PisotNumeration.CXFbxPosE
import GelfondSarnak.PisotNumeration.CXFbxFinal

/-!
# The path bounds of the positive centred half

Paper, proof of Theorem `c:full-automata`, the first term `o (T_+ − T̄_+) T_− e_in` of
(c:full-centred):

* `cxfbx_pos_cexp`, `cxfbx_pos_oexp`: the centred and the ordinary slot expansions of
  `½ D_+` at every window parameter set, with at most `cxfbxPm` slots;
* `cxfbx_posPath`: the path bounds `CXFbxPosPathStatement`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper: proof of c:full-automata, the centred slot expansion of `½ D_+` with lower values
`cxfcmPLowerValue` in the distinguished group. -/
theorem cxfbx_pos_cexp (hP : IsPisot β) (hd : 2 ≤ dimP β) (FrP : PisotFrame (lowFirst M) β)
    (rad : S → S) {o : S → ℝ → ℂ} (ho : ∀ s x, ‖o s x‖ ≤ 1) (hfin : (caps β).Finite)
    (sh : CSampLocalShape β) (ε N : ℝ) (Jt Jm : ℕ) (hwin : CXFcmWin sh ε N Jt Jm) :
    CXFbxCExp β (lowFirst M)
      (fun F : CXFnwFactors 1 (S → S) => cxfcmPLowerValue FrP sh.g₀ ε N (fun _ => 0) sh.g₀ F)
      ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
      (fun v => (1 / 2 : ℂ) * cxfcmPos FrP rad o v) (cxfbxPm S hfin sh ε) := by
  obtain ⟨r₀, hrA, hrH, hK⟩ := hwin.1.2.2.2.1
  have hβ := hP.2.1
  have hHJ := hwin.1.2.2.2.2.1
  have hJU := hwin.1.2.2.2.2.2.1
  have hJmU := hwin.2.2.2.2.1
  have hW1 := hwin.1.2.1
  obtain ⟨hJtB, hJmB⟩ := cxfbx_win_bound sh hwin
  let e := Fintype.equivFin (CXFbxPCPath S hfin (r₀ - csampA1 β - 1) (Jt - r₀) (Jm - csampA1 β))
  refine ⟨Fintype.card (CXFbxPCPath S hfin (r₀ - csampA1 β - 1) (Jt - r₀) (Jm - csampA1 β)),
    ?_, fun i => cxfbxPCSlot FrP rad o sh.g₀ ε N Jt Jm r₀ (e.symm i),
    fun i => cxfbxPCFac (M := M) ε N Jm r₀ (e.symm i), fun i => ?_,
    fun i => cxfbx_fac_bounded _ _ _ _ _ _ _ _, fun _ _ => rfl, fun i x y hx hy hag => ?_,
    fun i => ?_, fun v hv => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    unfold cxfbxPm
    exact mul_le_mul (cfcmS_card_C hfin _ _ _ (by omega)) (cxfbx_card_N hfin _ _ (by omega))
      (Nat.cast_nonneg _) (by positivity)
  · exact cxfbx_slotOf_bounded (lowFirst M) _ _ _ _
      (fun x => cxfbx_pLV_norm FrP _ _ ε N _ (cxfbx_fac_bounded _ _ _ _ _ _ _ _) x)
      (fun x => cxfbx_pDeep_norm rad ho _ _ _ x) (fun x => cfcmS_tm_norm FrP 1 0 _ _ _ _ x)
  · show cfcmSTm FrP 1 0 (Jt * csampW β ε N) _ _ _ y = cfcmSTm FrP 1 0 (Jt * csampW β ε N) _ _ _ x
    exact cfcmS_tm_agree hβ FrP 1 0 _ _ _ _ (by rw [cxfbx_one_coe, div_one]; exact hx)
      (by rw [cxfbx_one_coe, div_one]; exact hy) (by simpa only [cxfbx_one_coe, div_one] using hag)
  · refine ⟨_, rfl, rfl, ?_⟩
    set tr := cfcmSCTr (csampA1 β) r₀ (e.symm i).1 with htr
    by_cases hok : CMatEntryOK (β := β) (lowFirst M) ⟨tr (r₀ - 1), tr r₀, true⟩
    · exact Or.inl hok
    · right
      intro v hv
      by_contra hne
      apply hok
      unfold cxfbxPCSlot at hne
      rw [cxfbx_val_slotOf ε N _ _ Jt Jm hJU hJmU.le] at hne
      have hFl := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul hne)))
      unfold cxfbxPCFac at hFl
      rw [cxfbx_pLV_eq hβ, if_pos rfl, cfcmS_discSet_centred _ _ rfl ε N r₀ hW1 hK,
        cxfbx_cent_eq hβ _ _ _ ε N _ _ _ _ v rfl, cxfbx_erase_split _ hrA hrH] at hFl
      have h1 := left_ne_zero_of_mul hFl
      have hent := right_ne_zero_of_mul hFl
      have hst := left_ne_zero_of_mul (right_ne_zero_of_mul h1)
      have hc := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h1))
      have hI : cfcmpStart (lowFirst M) (toLetters β (digitsLF β (v : ℝ) 0
          (csampA1 β * csampW β ε N))) id = tr (csampA1 β) := by
        by_contra h
        exact hst (if_neg h)
      have he : cmatEntryVal FrP ⟨tr (r₀ - 1), tr r₀, true⟩
          (cmatLetters β (clocWord β (v : ℝ) (r₀ * csampW β ε N) (csampW β ε N))) ≠ 0 := by
        unfold cxfcmPEntry at hent
        simp only [cmatFactor] at hent
        rw [hK]
        exact_mod_cast hent
      have hmem : tr r₀ ∈ cfcmpTriples (Q := S → S) hfin := by
        rw [htr]; unfold cfcmSCTr; rw [cfcmS_trC_r]; exact (e.symm i).1.2.2.1.2
      exact cxfbx_entryOK hβ FrP hfin (Nat.cast_nonneg v) tr id hrA (hrH.trans hHJ)
        (cfcmS_top_ge 0 hβ hv.1) hmem hI hc he
  · show (1 / 2 : ℂ) * cxfcmPos FrP rad o v = _
    rw [cxfbx_pos_centred_exp hP hd FrP rad o hfin sh ε N Jt Jm hwin r₀ hrA hrH hK v hv,
      cxfbx_sum_fin]

set_option maxHeartbeats 1000000 in
/-- Paper: proof of c:full-automata, the ordinary slot expansion of `½ D_+` with the lower
values `cxfbxPLVo` of a group without the retained window. -/
theorem cxfbx_pos_oexp (hP : IsPisot β) (hd : 2 ≤ dimP β) (FrP : PisotFrame (lowFirst M) β)
    (rad : S → S) {o : S → ℝ → ℂ} (ho : ∀ s x, ‖o s x‖ ≤ 1) (hfin : (caps β).Finite)
    (sh : CSampLocalShape β) (ε N : ℝ) (Jt Jm : ℕ) (hwin : CXFcmWin sh ε N Jt Jm) :
    CXFbxOExp β (fun F : CXFnwFactors 1 (S → S) => cxfbxPLVo β ε N F) ε N (clocUpperCount sh ε N)
      (cnegUpperCount sh ε N) Jt Jm (fun v => (1 / 2 : ℂ) * cxfcmPos FrP rad o v)
      (cxfbxPm S hfin sh ε) := by
  have hβ := hP.2.1
  have hAH := hwin.1.1
  have hHJ := hwin.1.2.2.2.2.1
  obtain ⟨hJtB, hJmB⟩ := cxfbx_win_bound sh hwin
  let e := Fintype.equivFin (CXFbxPOPath S hfin (Jt - csampA1 β) (Jm - csampA1 β))
  refine ⟨Fintype.card (CXFbxPOPath S hfin (Jt - csampA1 β) (Jm - csampA1 β)),
    ?_, fun i => cxfbxPOSlot FrP rad o ε N Jt Jm (e.symm i),
    fun i => cxfbxPOFac (M := M) ε N Jm (e.symm i), fun i => ?_,
    fun i => cxfbx_fac_bounded _ _ _ _ _ _ _ _, fun _ _ => rfl, fun i x y hx hy hag => ?_,
    fun v hv => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    unfold cxfbxPm
    exact mul_le_mul (cfcmS_card_O hfin _ _ (by omega)) (cxfbx_card_N hfin _ _ (by omega))
      (Nat.cast_nonneg _) (by positivity)
  · exact cxfbx_slotOf_bounded (lowFirst M) _ _ _ _
      (fun x => cxfbx_pLVo_norm ε N (cxfbx_fac_bounded _ _ _ _ _ _ _ _) x)
      (fun x => cxfbx_pDeep_norm rad ho _ _ _ x) (fun x => cfcmS_tm_norm FrP 1 0 _ _ _ _ x)
  · show cfcmSTm FrP 1 0 (Jt * csampW β ε N) _ _ _ y = cfcmSTm FrP 1 0 (Jt * csampW β ε N) _ _ _ x
    exact cfcmS_tm_agree hβ FrP 1 0 _ _ _ _ (by rw [cxfbx_one_coe, div_one]; exact hx)
      (by rw [cxfbx_one_coe, div_one]; exact hy) (by simpa only [cxfbx_one_coe, div_one] using hag)
  · show (1 / 2 : ℂ) * cxfcmPos FrP rad o v = _
    rw [cxfbx_pos_ord_exp hP hd FrP rad o hfin sh ε N Jt Jm hwin v hv, cxfbx_sum_fin]

/-- Paper: proof of c:full-automata, the path bounds of the positive centred half. -/
theorem cxfbx_posPath : CXFbxPosPathStatement := by
  intro β _ hP hβZ _ S _ _ M _ FrP rad o ho P hPI _ _ hPpos k
  have hβ := hP.2.1
  have hd : 2 ≤ dimP β := two_le_dimP (fun n h => hβZ n h.symm)
  have hfin := caps_finite hP
  refine ⟨1, fun _ => 0, fun sh hng hnS => ⟨1, one_pos, fun ε _ _ =>
    ⟨cxfbxPm S hfin sh ε, cxfbx_pm_nonneg hfin sh ε, ?_⟩⟩, fun sh hng hnS => ⟨1, one_pos,
    fun ε _ _ => ⟨cxfbxPm S hfin sh ε * cxfbxPm S hfin sh ε,
      mul_nonneg (cxfbx_pm_nonneg hfin sh ε) (cxfbx_pm_nonneg hfin sh ε), ?_⟩⟩⟩
  · exact cxfbx_pathI_of hβ sh hng hnS (lowFirst M) (cxfcmRepP sh k)
      (fun ε N i F => cxfcmPLowerValue FrP sh.g₀ ε N (fun _ => 0) i F) (cxfcmPos FrP rad o) P
      hPI hPpos (fun _ => 0) (fun _ => rfl) ε _
      (fun N Jt Jm hwin => cxfbx_pos_cexp hP hd FrP rad ho hfin sh ε N Jt Jm hwin)
  · exact cxfbx_pathII_of hβ sh hng hnS (lowFirst M) (cxfcmRepP sh k)
      (fun ε N i F => cxfcmPLowerValue FrP sh.g₀ ε N (fun _ => 0) i F)
      (fun ε N F => cxfbxPLVo β ε N F)
      (fun ε N i hi F x => cxfbx_pLV_ne FrP sh.g₀ i hi ε N F x)
      (fun ε N F x => cxfbx_pLV_conj FrP _ _ ε N _ F x) (cxfcmPos FrP rad o) P hPI hPpos
      (fun _ => 0) (fun _ => rfl) ε _ _
      (fun N Jt Jm hwin => cxfbx_pos_cexp hP hd FrP rad ho hfin sh ε N Jt Jm hwin)
      (fun N Jt Jm hwin => cxfbx_pos_oexp hP hd FrP rad ho hfin sh ε N Jt Jm hwin)

end GelfondSarnak.PisotNumeration
