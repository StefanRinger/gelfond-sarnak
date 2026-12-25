import GelfondSarnak.PisotNumeration.CXFbxNegS

/-!
# The slot expansions of the negative half

Paper, proof of Theorem `c:full-automata`, the second term `o T̄_+ (T_− − T̄_−) e_in` of
(c:full-centred): at an argument `v` above `β^{J_t W}` with entry index at least `J_- W`, half the
negative centred half `D_−(v)` is the sum over the positive transformations `T`, the positive
ordinary paths and the negative centred paths through the retained window `R = m_- − 1`
(`cxfbx_neg_centred_exp`, lower values `cxfnwLowerValue` with the retained centred entry), resp.
the negative ordinary paths (`cxfbx_neg_ord_exp`, lower values `cxfbxPLVo`), of the slot values.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

variable (S) in
/-- The paths of the centred negative expansion. -/
abbrev CXFbxNegCPath (hfin : (caps β).Finite) (n n₁ n₂ : ℕ) : Type :=
  (S → S) × CXFbxPPath (S → S) hfin n × CXFbxNCPath (S → S) hfin n₁ n₂

/-- The factors of a centred negative path. -/
def cxfbxNCFac {hfin : (caps β).Finite} {n n₁ n₂ : ℕ} (ε N : ℝ) (Jm R : ℕ)
    (pp : CXFbxNegCPath S hfin n n₁ n₂) : CXFnwFactors 1 (S → S) :=
  cxfbxFac (β := β) (lowFirst M) id (csampA1 β) (csampA1 β * csampW β ε N)
    (cxfbxPTr (csampA1 β) pp.2.1) (cxfbxNCTr Jm R pp.2.2) (pp.2.2.2.2.2.2 : CMatTriple (S → S))
    (some ⟨cxfbxNCTr Jm R pp.2.2 (R + 1), cxfbxNCTr Jm R pp.2.2 R, true⟩)

open Classical in
variable (M) in
/-- The deep factor of a centred negative path. -/
def cxfbxNCDeep (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (T : S → S)
    (td tc : CMatTriple (S → S)) (p : Prop) (y : ℝ) : ℂ :=
  (if cfcmpStart (lowFirst M) (cxfcmDeepLF β y) id = td then 1 else 0) *
    cxfbxNTerm FrN rad o T (cxfcmDeepState β y) p tc

/-- The slot of a centred negative path. -/
def cxfbxNCSlot (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) {ng : ℕ}
    (g₀ : Fin ng) {hfin : (caps β).Finite} {n n₁ n₂ : ℕ} (ε N : ℝ) (Jt Jm R : ℕ)
    (pp : CXFbxNegCPath S hfin n n₁ n₂) : CXFbxSlot :=
  cxfbxSlotOf (β := β) (lowFirst M)
    (cxfnwLowerValue FrN g₀ ε N (fun _ => 0) g₀ (cxfbxNCFac (M := M) ε N Jm R pp))
    (csampH β ε N) (cnegHm β ε N) (cxfbxPTr (csampA1 β) pp.2.1) (cxfbxNCTr Jm R pp.2.2)
    (cxfbxNCDeep M FrN rad o pp.1 (pp.2.2.1 : CMatTriple (S → S))
      (pp.2.2.2.2.2.2 : CMatTriple (S → S)) (CMatMinImage FrN (cxfbxNCTr Jm R pp.2.2 R).U))
    (cxfbxNTm M FrP pp.1 (cxfbxPTr (csampA1 β) pp.2.1 Jt) (Jt * csampW β ε N))

set_option maxHeartbeats 2000000 in
/-- Paper: proof of c:full-automata ("expand paths over triples at the window cuts"), the
second term: half `D_−(v)` is the sum of the slot values of the centred negative paths. -/
theorem cxfbx_neg_centred_exp (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    (hfin : (caps β).Finite) (sh : CSampLocalShape β) (ε N : ℝ) (Jt Jm : ℕ)
    (hwin : CXFcmWin sh ε N Jt Jm)
    (hK : cxfnwK β ε N = (cxfnwR β ε N + 1) * csampW β ε N) (v : ℕ)
    (hv : CXFbxRange β ε N Jt Jm (v : ℝ)) :
    (1 / 2 : ℂ) * cxfcmNeg FrP FrN rad o v =
      ∑ pp : CXFbxNegCPath S hfin (Jt - csampA1 β) (Jm - (cxfnwR β ε N + 1))
          (cxfnwR β ε N - csampA1 β),
        cxfbxVal β ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
          (cxfbxNCSlot FrP FrN rad o sh.g₀ ε N Jt Jm (cxfnwR β ε N) pp) (v : ℝ) := by
  classical
  obtain ⟨⟨hAH, hW1, -, -, hHJ, hJU, -⟩, hAR, hRH, hHmJ, hJmU, -⟩ := hwin
  have hβ := hP.2.1
  set W := csampW β ε N with hWd
  set A₁ := csampA1 β with hA₁d
  set H := csampH β ε N with hHd
  set R := cxfnwR β ε N with hRd
  have htop : A₁ * W + (Jt - A₁) * W ≤ cfcmpTop β (S → S) (v : ℝ) 0 := by
    have := cfcmS_top_ge (Q := S → S) 0 hβ hv.1
    rw [← Nat.add_mul, Nat.add_sub_cancel' (hAH.trans hHJ)]
    exact this
  obtain ⟨-, hCe, hDe⟩ := cxfcm_deep_eq hP hd v hv.2
  rw [cxfbx_neg_avg_sum, Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Fintype.sum_prod_type, show ∀ a b : ℂ, (1 / 2 : ℂ) * (a * b) = b * ((1 / 2 : ℂ) * a)
    from fun a b => by ring, cxfbx_neg_centred_paths hP FrN hfin rad o v T A₁ R Jm W hAR
    (hRH.trans_le hHmJ) hv.2, cxfbx_pos_paths (Nm := lowFirst M) hfin (cxfbxPsi FrP T) id
    (v : ℝ) A₁ W (Jt - A₁) htop, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun pp _ => Finset.sum_congr rfl fun np _ => ?_
  unfold cxfbxNCSlot cxfbxNCFac
  rw [cxfbx_val_slotOf ε N _ _ Jt Jm hJU hJmU.le, cxfbx_nLV_eq hβ, if_pos rfl,
    cxfbx_cent_eq hβ _ _ A₁ ε N _ _ _ _ v rfl, cxfbx_negSet_g₀]
  unfold cxfbxNCDeep cxfbxNTm cxfnwEntry cxfnwWord cnegNegSet cxfnwPosSet
  rw [← hDe, ← hCe, hK]
  simp only [cmatFactor, cxfcm_cmatLetters_negWord hβ, ← hWd, ← hA₁d, ← hHd, ← hRd]
  have hnw : cmatLetters β (clocWord β ((v : ℝ) * β ^ ((R + 1) * W)) W W) =
      cxfcmNegLFAt β v (R * W) W := cxfcm_cmatLetters_negWord hβ v R W
  rw [hnw, Nat.add_sub_cancel' (hAH.trans hHJ), cxfbx_Ico_erase_split _ hAR hRH,
    ← Finset.prod_Ioc_consecutive _ hAH hHJ,
    ← Finset.prod_Ico_consecutive _ (show R + 1 ≤ cnegHm β ε N by omega) hHmJ]
  have h0 : cxfbxPTr (hfin := hfin) A₁ pp A₁ = (pp.1 : CMatTriple (S → S)) := cfcmS_seq_zero _ _ _
  rw [h0]
  ring

variable (S) in
/-- The paths of the ordinary negative expansion. -/
abbrev CXFbxNegOPath (hfin : (caps β).Finite) (n n' : ℕ) : Type :=
  (S → S) × CXFbxPPath (S → S) hfin n × CXFbxNPath (S → S) hfin n'

/-- The factors of an ordinary negative path. -/
def cxfbxNOFac {hfin : (caps β).Finite} {n n' : ℕ} (ε N : ℝ) (Jm : ℕ)
    (pp : CXFbxNegOPath S hfin n n') : CXFnwFactors 1 (S → S) :=
  cxfbxFac (β := β) (lowFirst M) id (csampA1 β) (csampA1 β * csampW β ε N)
    (cxfbxPTr (csampA1 β) pp.2.1) (cxfbxNTr Jm pp.2.2) (pp.2.2.2.2 : CMatTriple (S → S)) none

open Classical in
variable (M) in
/-- The deep factor of an ordinary negative path. -/
def cxfbxNODeep (FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (T : S → S)
    (td tc : CMatTriple (S → S)) (y : ℝ) : ℂ :=
  (if cfcmpStart (lowFirst M) (cxfcmDeepLF β y) id = td then 1 else 0) *
    cxfbxNOTerm M FrN rad o T (cxfcmDeepState β y) tc

/-- The slot of an ordinary negative path. -/
def cxfbxNOSlot (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    {hfin : (caps β).Finite} {n n' : ℕ} (ε N : ℝ) (Jt Jm : ℕ)
    (pp : CXFbxNegOPath S hfin n n') : CXFbxSlot :=
  cxfbxSlotOf (β := β) (lowFirst M) (cxfbxPLVo β ε N (cxfbxNOFac (M := M) ε N Jm pp))
    (csampH β ε N) (cnegHm β ε N) (cxfbxPTr (csampA1 β) pp.2.1) (cxfbxNTr Jm pp.2.2)
    (cxfbxNODeep M FrN rad o pp.1 (pp.2.2.1 : CMatTriple (S → S))
      (pp.2.2.2.2 : CMatTriple (S → S)))
    (cxfbxNTm M FrP pp.1 (cxfbxPTr (csampA1 β) pp.2.1 Jt) (Jt * csampW β ε N))

set_option maxHeartbeats 2000000 in
/-- Paper: proof of c:full-automata, the second term in a group without the retained window:
half `D_−(v)` is the sum of the slot values of the ordinary negative paths. -/
theorem cxfbx_neg_ord_exp (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    (hfin : (caps β).Finite) (sh : CSampLocalShape β) (ε N : ℝ) (Jt Jm : ℕ)
    (hwin : CXFcmWin sh ε N Jt Jm) (v : ℕ) (hv : CXFbxRange β ε N Jt Jm (v : ℝ)) :
    (1 / 2 : ℂ) * cxfcmNeg FrP FrN rad o v =
      ∑ pp : CXFbxNegOPath S hfin (Jt - csampA1 β) (Jm - csampA1 β),
        cxfbxVal β ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
          (cxfbxNOSlot FrP FrN rad o ε N Jt Jm pp) (v : ℝ) := by
  classical
  obtain ⟨⟨hAH, hW1, -, -, hHJ, hJU, -⟩, hAR, hRH, hHmJ, hJmU, -⟩ := hwin
  have hβ := hP.2.1
  set W := csampW β ε N with hWd
  set A₁ := csampA1 β with hA₁d
  set H := csampH β ε N with hHd
  have htop : A₁ * W + (Jt - A₁) * W ≤ cfcmpTop β (S → S) (v : ℝ) 0 := by
    have := cfcmS_top_ge (Q := S → S) 0 hβ hv.1
    rw [← Nat.add_mul, Nat.add_sub_cancel' (hAH.trans hHJ)]
    exact this
  obtain ⟨-, hCe, hDe⟩ := cxfcm_deep_eq hP hd v hv.2
  rw [cxfbx_neg_avg_sum, Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Fintype.sum_prod_type, show ∀ a b : ℂ, (1 / 2 : ℂ) * (a * b) = b * ((1 / 2 : ℂ) * a)
    from fun a b => by ring, cxfbx_nDiff_ord_eq,
    cxfbx_neg_paths (Nm := lowFirst M) hfin
      (cxfbxNOTerm M FrN rad o T (ccharEntryState β (v : ℝ))) id v A₁ Jm W
      (hAR.trans (hRH.trans_le hHmJ).le) hv.2,
    cxfbx_pos_paths (Nm := lowFirst M) hfin (cxfbxPsi FrP T) id (v : ℝ) A₁ W (Jt - A₁) htop,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun pp _ => Finset.sum_congr rfl fun np _ => ?_
  unfold cxfbxNOSlot cxfbxNOFac
  rw [cxfbx_val_slotOf ε N _ _ Jt Jm hJU hJmU.le]
  unfold cxfbxPLVo
  rw [cxfbx_cent_eq hβ _ _ A₁ ε N _ _ _ _ v rfl]
  unfold cxfbxNODeep cxfbxNTm cnegNegSet
  rw [← hDe, ← hCe]
  simp only [cxfbxFac, cxfcm_cmatLetters_negWord hβ, ← hWd, ← hA₁d, ← hHd]
  rw [Nat.add_sub_cancel' (hAH.trans hHJ), ← Finset.prod_Ioc_consecutive _ hAH hHJ,
    ← Finset.prod_Ico_consecutive _ (hAR.trans hRH.le) hHmJ]
  have h0 : cxfbxPTr (hfin := hfin) A₁ pp A₁ = (pp.1 : CMatTriple (S → S)) := cfcmS_seq_zero _ _ _
  rw [h0]
  ring

end GelfondSarnak.PisotNumeration
