import GelfondSarnak.PisotNumeration.CXFbxPosC

/-!
# The ordinary path expansion of the positive half

Paper, proof of Theorem `c:full-automata`, the first term of (c:full-centred), in the group
without the retained window (Type II): half `D_+(v)` is the sum over the two-sided ordinary paths
(an ordinary positive path with the terminal half-difference, and an ordinary negative path) of
the slot values of `cxfbxPOSlot`, whose lower value `cxfbxPLVo` is the lower value
`cxfcmPLowerValue` of a group other than the distinguished one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

variable (β) in
/-- The lower value with the positive retained window in a group other than the distinguished
one (all positive and negative discarded windows and the central factor). -/
def cxfbxPLVo {Q : Type} (ε N : ℝ) (F : CXFnwFactors 1 Q) (v : ℝ) : ℂ :=
  (∏ r ∈ Ioc (csampA1 β) (csampH β ε N),
      F.disc r (clocWord β v (r * csampW β ε N) (csampW β ε N))) *
    (∏ r ∈ cnegNegSet β ε N, F.ndisc r (cnegNegWord β v r (csampW β ε N))) *
    F.cent (fun _ => cnegCentWord β ε N (v + ((0 : ℕ) : ℝ)))

theorem cxfbx_pLV_ne {Q : Type} [Fintype Q] [DecidableEq Q] {Nm : Automaton (⌊β⌋₊ + 1) Q}
    (Fr : PisotFrame Nm β) {ng : ℕ} (g₀ i : Fin ng) (hi : i ≠ g₀) (ε N : ℝ)
    (F : CXFnwFactors 1 Q) (v : ℝ) :
    cxfcmPLowerValue Fr g₀ ε N (fun _ => 0) i F v = cxfbxPLVo β ε N F v := by
  classical
  unfold cxfcmPLowerValue cxfbxPLVo
  have hset : clocDiscSet β g₀ ε N i = Ioc (csampA1 β) (csampH β ε N) := by
    unfold clocDiscSet
    exact Finset.filter_true_of_mem fun r _ h => hi h.1
  rw [hset, if_neg hi, mul_one]

variable (S) in
/-- The two-sided ordinary paths of the positive half. -/
abbrev CXFbxPOPath (hfin : (caps β).Finite) (n n' : ℕ) : Type :=
  CFCmSOPath (S → S) hfin n × CXFbxNPath (S → S) hfin n'

/-- The factors of an ordinary positive path. -/
def cxfbxPOFac {hfin : (caps β).Finite} {n n' : ℕ} (ε N : ℝ) (Jm : ℕ)
    (pp : CXFbxPOPath S hfin n n') : CXFnwFactors 1 (S → S) :=
  cxfbxFac (β := β) (lowFirst M) id (csampA1 β) (csampA1 β * csampW β ε N)
    (cfcmSOTr (csampA1 β) pp.1) (cxfbxNTr Jm pp.2) (pp.2.2.2 : CMatTriple (S → S)) none

/-- The slot of an ordinary positive path. -/
def cxfbxPOSlot (FrP : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    {hfin : (caps β).Finite} {n n' : ℕ} (ε N : ℝ) (Jt Jm : ℕ)
    (pp : CXFbxPOPath S hfin n n') : CXFbxSlot :=
  cxfbxSlotOf (β := β) (lowFirst M) (cxfbxPLVo β ε N (cxfbxPOFac (M := M) ε N Jm pp))
    (csampH β ε N) (cnegHm β ε N) (cfcmSOTr (csampA1 β) pp.1) (cxfbxNTr Jm pp.2)
    (cxfbxPDeep M rad o pp.1.2.2 (pp.2.1 : CMatTriple (S → S)) (pp.2.2.2 : CMatTriple (S → S)))
    (cfcmSTm FrP 1 0 (Jt * csampW β ε N) pp.1.2.2 False (cfcmSOTr (csampA1 β) pp.1 Jt))

set_option maxHeartbeats 1000000 in
/-- Paper: proof of c:full-automata ("expand paths over triples at the window cuts"), the
first term in a group without the retained window: half `D_+(v)` is the sum of the slot values
of the two-sided ordinary paths. -/
theorem cxfbx_pos_ord_exp (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (FrP : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (hfin : (caps β).Finite)
    (sh : CSampLocalShape β) (ε N : ℝ) (Jt Jm : ℕ) (hwin : CXFcmWin sh ε N Jt Jm) (v : ℕ)
    (hv : CXFbxRange β ε N Jt Jm (v : ℝ)) :
    (1 / 2 : ℂ) * cxfcmPos FrP rad o v =
      ∑ pp : CXFbxPOPath S hfin (Jt - csampA1 β) (Jm - csampA1 β),
        cxfbxVal β ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
          (cxfbxPOSlot FrP rad o ε N Jt Jm pp) (v : ℝ) := by
  classical
  obtain ⟨⟨hAH, hW1, -, -, hHJ, hJU, -⟩, hAR, hRH, hHmJ, hJmU, -⟩ := hwin
  have hβ := hP.2.1
  set W := csampW β ε N with hWd
  set A₁ := csampA1 β with hA₁d
  set H := csampH β ε N with hHd
  have htop : Jt * W ≤ cfcmpTop β (S → S) ((v : ℝ) / ((1 : Fld β) : ℝ)) 0 :=
    cfcmS_top_ge 0 hβ (by rw [cxfbx_one_coe, div_one]; exact hv.1)
  rw [cxfbx_pos_eq_diff, cfcmS_half_ord_paths 1 FrP hfin (cxfbxRule M rad o v) Fin.elim0 1 0
    (v : ℝ) A₁ W Jt (hAH.trans hHJ) (Nat.zero_le _) htop]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  set q := p.2.2 with hq
  have htab : cxfcmTab M rad o v q = ∑ np : CXFbxNPath (S → S) hfin (Jm - A₁),
      (if cfcmpStart (lowFirst M) (cxfcmNegLFAt β v (Jm * W) (ccharEntryIndex β (v : ℝ) - Jm * W))
          id = (np.1 : CMatTriple (S → S)) then (1 : ℂ) else 0) *
        (∏ r ∈ Ico A₁ Jm, cxfbxNInd (lowFirst M) (cxfbxNTr Jm np) r (cxfcmNegLFAt β v (r * W) W)) *
        (if cfcmpStep (lowFirst M) (cxfbxNTr Jm np A₁) (cxfcmNegLFAt β v 0 (A₁ * W)) =
          (np.2.2 : CMatTriple (S → S)) then (1 : ℂ) else 0) *
        o ((np.2.2 : CMatTriple (S → S)).u (rad (q M.initial))) (ccharEntryState β (v : ℝ)) :=
    cxfbx_neg_paths (Nm := lowFirst M) hfin
      (fun t => o (t.u (rad (q M.initial))) (ccharEntryState β (v : ℝ))) id v A₁ Jm W
      (by omega) hv.2
  obtain ⟨-, hCe, hDe⟩ := cxfcm_deep_eq hP hd v hv.2
  unfold cfcmSOVal
  simp only [cxfbxRule]
  rw [htab]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun np _ => ?_
  unfold cxfbxPOSlot cxfbxPOFac
  rw [cxfbx_val_slotOf ε N _ _ Jt Jm hJU hJmU.le]
  unfold cxfbxPLVo
  rw [cxfbx_cent_eq hβ _ _ A₁ ε N _ _ _ _ v rfl]
  unfold cxfbxPDeep cfcmSTm
  rw [← hDe, ← hCe]
  simp only [cxfbxFac, cxfbx_one_coe, div_one, Nat.sub_zero, cxfcm_cmatLetters_negWord hβ,
    ← hWd, ← hA₁d, ← hHd, ← hq]
  rw [← Finset.prod_Ioc_consecutive _ hAH hHJ,
    ← Finset.prod_Ico_consecutive _ (hAR.trans hRH.le) hHmJ]
  unfold cnegNegSet
  ring

end GelfondSarnak.PisotNumeration
