import GelfondSarnak.PisotNumeration.CXFbxGen
import GelfondSarnak.PisotNumeration.CXFcmDecomp

/-!
# The centred path expansion of the positive half

Paper, proof of Theorem `c:full-automata`, the first term `o (T_+ − T̄_+) T_− e_in` of
(c:full-centred): at an argument `v` above `β^{J_t W}` with entry index at least `J_- W`, half
the positive centred half `D_+(v) = tab_v(T_+) − T̄_+[tab_v](T_+)` is the sum over the two-sided
paths (a centred positive path through the retained window `r₀`, and an ordinary negative path)
of the slot values `cxfbxVal` of the slots `cxfbxPCSlot`, whose lower values are
`cxfcmPLowerValue` with the retained centred entry.

* `cxfbxRule`, `cxfbx_pos_eq_diff`: `D_+` as the centred output of the positive word for the
  lower rule `(id, tab_v)`;
* `cxfbxPDeep`: the deep factor (deep indicator and the output at the entry state);
* `cxfbx_pos_centred_exp`: the expansion.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

variable (M) in
/-- The lower rule of the positive half at `v`: start at the identity, table `tab_v`. -/
def cxfbxRule (rad : S → S) (o : S → ℝ → ℂ) (v : ℕ) : CFCmpRule 0 (S → S) :=
  ⟨fun _ _ => id, fun _ _ => cxfcmTab M rad o v⟩

theorem cxfbx_word_eq (v : ℕ) :
    cfcmpWord β (S → S) ((v : ℝ) / ((1 : Fld β) : ℝ)) 0 = cxfcmPosLF β v (cxfcmCut β S v) := by
  rw [cxfbx_one_coe, div_one]
  unfold cfcmpWord cfcmpTop cxfcmPosLF cxfcmCut
  simp

/-- `D_+` is the centred output of the positive word for the rule `(id, tab_v)`. -/
theorem cxfbx_pos_eq_diff (FrP : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ)
    (v : ℕ) :
    cxfcmPos FrP rad o v = cfcmpDiff 1 FrP (cxfbxRule M rad o v) Fin.elim0 1 0 (v : ℝ) := by
  unfold cxfcmPos cfcmpDiff cfcmpF cfcmpOrb cxfcmTp cxfcmImP
  rw [cxfbx_word_eq]
  rfl

open Classical in
variable (M) in
/-- The deep factor of a positive-half path: the deep indicator of the triple `td` and the
output at the state of the triple `tc` after the central band, at the entry state. -/
def cxfbxPDeep (rad : S → S) (o : S → ℝ → ℂ) (q : S → S) (td tc : CMatTriple (S → S))
    (y : ℝ) : ℂ :=
  (if cfcmpStart (lowFirst M) (cxfcmDeepLF β y) id = td then 1 else 0) *
    o (tc.u (rad (q M.initial))) (cxfcmDeepState β y)

theorem cxfbx_pDeep_norm (rad : S → S) {o : S → ℝ → ℂ} (ho : ∀ s x, ‖o s x‖ ≤ 1) (q : S → S)
    (td tc : CMatTriple (S → S)) (y : ℝ) : ‖cxfbxPDeep (β := β) M rad o q td tc y‖ ≤ 1 := by
  unfold cxfbxPDeep
  rw [norm_mul]
  refine mul_le_one₀ ?_ (norm_nonneg _) (ho _ _)
  split_ifs <;> simp

variable (S) in
/-- The two-sided paths of the centred positive expansion. -/
abbrev CXFbxPCPath (hfin : (caps β).Finite) (i₀ m' n : ℕ) : Type :=
  CFCmSCPath (S → S) hfin i₀ m' × CXFbxNPath (S → S) hfin n

/-- The factors of a centred positive path. -/
def cxfbxPCFac {hfin : (caps β).Finite} {i₀ m' n : ℕ} (ε N : ℝ) (Jm r₀ : ℕ)
    (pp : CXFbxPCPath S hfin i₀ m' n) : CXFnwFactors 1 (S → S) :=
  cxfbxFac (β := β) (lowFirst M) id (csampA1 β) (csampA1 β * csampW β ε N)
    (cfcmSCTr (csampA1 β) r₀ pp.1) (cxfbxNTr Jm pp.2) (pp.2.2.2 : CMatTriple (S → S))
    (some ⟨cfcmSCTr (csampA1 β) r₀ pp.1 (r₀ - 1), cfcmSCTr (csampA1 β) r₀ pp.1 r₀, true⟩)

/-- The slot of a centred positive path. -/
def cxfbxPCSlot (FrP : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) {ng : ℕ}
    (g₀ : Fin ng) {hfin : (caps β).Finite} {i₀ m' n : ℕ} (ε N : ℝ) (Jt Jm r₀ : ℕ)
    (pp : CXFbxPCPath S hfin i₀ m' n) : CXFbxSlot :=
  cxfbxSlotOf (β := β) (lowFirst M)
    (cxfcmPLowerValue FrP g₀ ε N (fun _ => 0) g₀ (cxfbxPCFac (M := M) ε N Jm r₀ pp))
    (csampH β ε N) (cnegHm β ε N) (cfcmSCTr (csampA1 β) r₀ pp.1) (cxfbxNTr Jm pp.2)
    (cxfbxPDeep M rad o pp.1.2.2.2.2 (pp.2.1 : CMatTriple (S → S))
      (pp.2.2.2 : CMatTriple (S → S)))
    (cfcmSTm FrP 1 0 (Jt * csampW β ε N) pp.1.2.2.2.2
      (CMatMinImage FrP (cfcmSCTr (csampA1 β) r₀ pp.1 r₀).U)
      (cfcmSCTr (csampA1 β) r₀ pp.1 Jt))

omit [Fact (IsIntegral ℤ β)] in
theorem cxfbx_erase_split (f : ℕ → ℂ) {A₁ H r₀ : ℕ} (hA : A₁ < r₀) (hrH : r₀ ≤ H) :
    ∏ r ∈ (Ioc A₁ H).erase r₀, f r = (∏ r ∈ Ioc A₁ (r₀ - 1), f r) * ∏ r ∈ Ioc r₀ H, f r := by
  rw [← Finset.prod_union]
  · congr 1
    ext r
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Ioc]
    omega
  · rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    omega

set_option maxHeartbeats 1000000 in
/-- Paper: proof of c:full-automata ("expand paths over triples at the window cuts"), the
first term: half the positive centred half `D_+(v)` is the sum of the slot values of the
two-sided centred paths. -/
theorem cxfbx_pos_centred_exp (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (FrP : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (hfin : (caps β).Finite)
    (sh : CSampLocalShape β) (ε N : ℝ) (Jt Jm : ℕ) (hwin : CXFcmWin sh ε N Jt Jm) (r₀ : ℕ)
    (hrA : csampA1 β < r₀) (hrH : r₀ ≤ csampH β ε N)
    (hK : r₀ * csampW β ε N = csampK β ε N + csampW β ε N) (v : ℕ)
    (hv : CXFbxRange β ε N Jt Jm (v : ℝ)) :
    (1 / 2 : ℂ) * cxfcmPos FrP rad o v =
      ∑ pp : CXFbxPCPath S hfin (r₀ - csampA1 β - 1) (Jt - r₀) (Jm - csampA1 β),
        cxfbxVal β ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
          (cxfbxPCSlot FrP rad o sh.g₀ ε N Jt Jm r₀ pp) (v : ℝ) := by
  classical
  obtain ⟨⟨hAH, hW1, -, -, hHJ, hJU, -⟩, hAR, hRH, hHmJ, hJmU, -⟩ := hwin
  have hβ := hP.2.1
  set W := csampW β ε N with hWd
  set A₁ := csampA1 β with hA₁d
  set H := csampH β ε N with hHd
  have htop : Jt * W ≤ cfcmpTop β (S → S) ((v : ℝ) / ((1 : Fld β) : ℝ)) 0 :=
    cfcmS_top_ge 0 hβ (by rw [cxfbx_one_coe, div_one]; exact hv.1)
  rw [cxfbx_pos_eq_diff, cfcmS_half_centred_paths hP 1 FrP hfin (cxfbxRule M rad o v) Fin.elim0 1 0 (v : ℝ)
    (by rw [cxfbx_one_coe, div_one]; positivity) A₁ W r₀ Jt hrA (hrH.trans hHJ)
    (Nat.zero_le _) htop]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  set q := p.2.2.2.2 with hq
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
  unfold cfcmSCVal
  simp only [cxfbxRule]
  rw [htab]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun np _ => ?_
  unfold cxfbxPCSlot cxfbxPCFac
  rw [cxfbx_val_slotOf ε N _ _ Jt Jm hJU hJmU.le, cxfbx_pLV_eq hβ, if_pos rfl,
    cfcmS_discSet_centred _ _ rfl ε N r₀ hW1 hK, cxfbx_cent_eq hβ _ _ A₁ ε N _ _ _ _ v rfl]
  unfold cxfbxPDeep cfcmSTm cxfcmPEntry
  rw [← hDe, ← hCe]
  simp only [cmatFactor, cxfbx_one_coe, div_one, Nat.sub_zero, cxfcm_cmatLetters_negWord hβ,
    ← hWd, ← hA₁d, ← hHd, ← hq]
  rw [← hK, cxfbx_erase_split _ hrA hrH, ← Finset.prod_Ioc_consecutive _ hrH hHJ,
    ← Finset.prod_Ico_consecutive _ (hAR.trans hRH.le) hHmJ]
  unfold cnegNegSet
  ring

end GelfondSarnak.PisotNumeration
