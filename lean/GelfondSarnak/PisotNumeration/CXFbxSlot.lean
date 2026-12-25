import GelfondSarnak.PisotNumeration.CXFcmSys
import GelfondSarnak.PisotNumeration.CXFcmBox

/-!
# Slots of case-(B) window systems and path expansions of a half

Paper, proof of Theorem `c:full-automata` ("Expand at every ordinary cut of both lists in case
(B) and at the central band. [...] The numbers of cuts and summation indices are fixed."): the
halved centred halves `½ D_±(v)` are finite sums of products of window factors. A *slot*
(`CXFbxSlot`) is the list of the factors of one copy of a case-(B) window system (`CXFcmSys`):
the lower value `Fl`, the positive and negative upper word functions `up`, `nup`, the deep
factor `deep` (a function of the deep remainder `r_{−J_- W}`) and the terminal factor `Tm`.

* `cxfbxVal`: the value of a slot at an argument (upper windows `r ≤ J_t`, negative upper
  windows `r < J_-`, deep factor at `r_{−J_- W}`);
* `cxfbxSys`, `cxfbx_act_eq`: the window system of a family of slots, whose actual summand is the
  phase times the product of the slot values;
* `cxfbxConj`, `cxfbxConjF`: conjugated slots and factors (the conjugated group of Type II);
* `CXFbxCExp`, `CXFbxOExp`: a centred (retained entry at the distinguished copy, admissible or
  vanishing) resp. ordinary path expansion of a value function into slots with prescribed
  lower values, at fixed window parameters `(ε, N, J_t, J_-)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The factors of one copy of a case-(B) window system. -/
structure CXFbxSlot where
  Fl : ℝ → ℂ
  up : ℕ → List ℕ → ℂ
  nup : ℕ → List ℕ → ℂ
  deep : ℝ → ℂ
  Tm : ℝ → ℂ

/-- All factors of a slot are bounded by one. -/
def CXFbxSlot.Bounded (s : CXFbxSlot) : Prop :=
  (∀ x, ‖s.Fl x‖ ≤ 1) ∧ (∀ k w, ‖s.up k w‖ ≤ 1) ∧ (∀ k w, ‖s.nup k w‖ ≤ 1) ∧
    (∀ x, ‖s.deep x‖ ≤ 1) ∧ ∀ x, ‖s.Tm x‖ ≤ 1

variable (β) in
/-- The value of a slot at `x`: the lower value, the positive upper windows `H < r ≤ J_t`
(labels `k < U`), the negative upper windows `H_- ≤ r < J_-` (labels `k < U'`), the deep factor
at the deep remainder `r_{−J_- W}(x)` and the terminal factor. -/
def cxfbxVal (ε N : ℝ) (U U' Jt Jm : ℕ) (s : CXFbxSlot) (x : ℝ) : ℂ :=
  s.Fl x *
    (∏ k : Fin U, if csampH β ε N + 1 + (k : ℕ) ≤ Jt then
      s.up k (clocWord β x ((csampH β ε N + 1 + k) * csampW β ε N) (csampW β ε N)) else 1) *
    (∏ k : Fin U', if cnegHm β ε N + (k : ℕ) < Jm then
      s.nup k (cnegNegWord β x (cnegHm β ε N + k) (csampW β ε N)) else 1) *
    s.deep (ccharRemNeg β x (Jm * csampW β ε N)) * s.Tm x

/-- The window system of a family of slots. -/
def cxfbxSys (sh : CSampLocalShape β) (sl : Fin sh.ng → Fin sh.nS → CXFbxSlot) : CXFcmSys sh where
  Fl i j := (sl i j).Fl
  up i k j := (sl i j).up k
  nup i k j := (sl i j).nup k
  deep i j := (sl i j).deep
  Tm i j := (sl i j).Tm

theorem cxfbx_sys_bounded (sh : CSampLocalShape β) {sl : Fin sh.ng → Fin sh.nS → CXFbxSlot}
    (h : ∀ i j, (sl i j).Bounded) : (cxfbxSys sh sl).Bounded :=
  ⟨fun i j x => (h i j).1 x, fun i k j w => (h i j).2.1 k w, fun i k j w => (h i j).2.2.1 k w,
    fun i j x => (h i j).2.2.2.1 x, fun i j x => (h i j).2.2.2.2 x⟩

/-- The terminal factors of the system only see the digits from `h` on, for arguments
above `β^h`. -/
theorem cxfbx_sys_termOK (hβ : 1 < β) (sh : CSampLocalShape β)
    {sl : Fin sh.ng → Fin sh.nS → CXFbxSlot} {V : Fin sh.ng → Fin sh.nS → ℝ → ℝ} {z₀ : ℝ}
    {h : ℕ}
    (hT : ∀ i j (x y : ℝ), β ^ h ≤ x → 0 ≤ y →
      (∀ l, h ≤ l → digitAt β y l = digitAt β x l) → (sl i j).Tm y = (sl i j).Tm x)
    (hlow : ∀ i j (z : ℤ), z₀ ≤ (z : ℝ) → β ^ h ≤ V i j (z : ℝ)) :
    (cxfbxSys sh sl).TermOK V z₀ h := by
  intro i j z z' hz hzz hag
  have hz' : z₀ ≤ (z' : ℝ) := hz.trans (by exact_mod_cast hzz)
  exact hT i j _ _ (hlow i j z hz) ((pow_pos (by linarith) h).le.trans (hlow i j z' hz')) hag

/-- The actual summand of the system of a family of slots: the phase times the product of the
slot values. -/
theorem cxfbx_act_eq (sh : CSampLocalShape β) (ε N : ℝ) (sl : Fin sh.ng → Fin sh.nS → CXFbxSlot)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (Jt Jm : ℕ)
    (z : ℝ) :
    cxfcmSAct ε N (cxfbxSys sh sl) Q₀ mm V Jt Jm z =
      e (∑ i, ccharSign i * Q₀.eval (mm i * z)) *
        ∏ i, ∏ j, cxfbxVal β ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
          (sl i j) (V i j z) := by
  unfold cxfcmSAct cxfbxVal cxfcmSUpAct cxfcmSNupAct
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [cxfbxSys]
  have hc1 : ∀ i, ∏ k : Fin (clocUpperCount sh ε N), ∏ j : Fin sh.nS,
      (if csampH β ε N + 1 + (k : ℕ) ≤ Jt then
        (sl i j).up k (clocWord β (V i j z) ((csampH β ε N + 1 + k) * csampW β ε N)
          (csampW β ε N)) else 1) =
      ∏ j : Fin sh.nS, ∏ k : Fin (clocUpperCount sh ε N),
      (if csampH β ε N + 1 + (k : ℕ) ≤ Jt then
        (sl i j).up k (clocWord β (V i j z) ((csampH β ε N + 1 + k) * csampW β ε N)
          (csampW β ε N)) else 1) := fun i => Finset.prod_comm
  have hc2 : ∀ i, ∏ k : Fin (cnegUpperCount sh ε N), ∏ j : Fin sh.nS,
      (if cnegHm β ε N + (k : ℕ) < Jm then
        (sl i j).nup k (cnegNegWord β (V i j z) (cnegHm β ε N + k) (csampW β ε N)) else 1) =
      ∏ j : Fin sh.nS, ∏ k : Fin (cnegUpperCount sh ε N),
      (if cnegHm β ε N + (k : ℕ) < Jm then
        (sl i j).nup k (cnegNegWord β (V i j z) (cnegHm β ε N + k) (csampW β ε N)) else 1) :=
    fun i => Finset.prod_comm
  simp only [hc1, hc2, Finset.prod_mul_distrib]
  ring

/-! ### Conjugation -/

/-- The conjugated slot. -/
def cxfbxConj (s : CXFbxSlot) : CXFbxSlot where
  Fl x := conj (s.Fl x)
  up k w := conj (s.up k w)
  nup k w := conj (s.nup k w)
  deep x := conj (s.deep x)
  Tm x := conj (s.Tm x)

theorem cxfbx_conj_bounded {s : CXFbxSlot} (h : s.Bounded) : (cxfbxConj s).Bounded :=
  ⟨fun x => by simpa [cxfbxConj] using h.1 x, fun k w => by simpa [cxfbxConj] using h.2.1 k w,
    fun k w => by simpa [cxfbxConj] using h.2.2.1 k w,
    fun x => by simpa [cxfbxConj] using h.2.2.2.1 x,
    fun x => by simpa [cxfbxConj] using h.2.2.2.2 x⟩

theorem cxfbx_val_conj (ε N : ℝ) (U U' Jt Jm : ℕ) (s : CXFbxSlot) (x : ℝ) :
    cxfbxVal β ε N U U' Jt Jm (cxfbxConj s) x = conj (cxfbxVal β ε N U U' Jt Jm s x) := by
  unfold cxfbxVal
  simp only [cxfbxConj, map_mul, map_prod]
  congr 1
  congr 1
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp
  · refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp

/-- The conjugated lower factors. -/
def cxfbxConjF {nτ : ℕ} {Q : Type} (F : CXFnwFactors nτ Q) : CXFnwFactors nτ Q where
  disc r w := conj (F.disc r w)
  ndisc r w := conj (F.ndisc r w)
  cent ws := conj (F.cent ws)
  ent := F.ent

theorem cxfbx_conjF_bounded {nτ : ℕ} {Q : Type} {F : CXFnwFactors nτ Q} (hF : F.Bounded) :
    (cxfbxConjF F).Bounded :=
  ⟨fun r w => by simpa [cxfbxConjF] using hF.1 r w,
    fun r w => by simpa [cxfbxConjF] using hF.2.1 r w,
    fun ws => by simpa [cxfbxConjF] using hF.2.2 ws⟩

/-! ### Path expansions into slots -/

variable (β) in
/-- The arguments of a box: above `β^{J_t W}` and with first entry at depth `≥ J_- W`. -/
def CXFbxRange (ε N : ℝ) (Jt Jm : ℕ) (x : ℝ) : Prop :=
  β ^ (Jt * csampW β ε N) ≤ x ∧ Jm * csampW β ε N ≤ ccharEntryIndex β x

variable {Q : Type} [Fintype Q] [DecidableEq Q]

variable (β) in
/-- A centred path expansion of `g` at the window parameters `(ε, N, J_t, J_-)`: at most `Pm`
slots, bounded, with lower values `LVc (F p)` of bounded factors whose entry is centred and
either admissible or the slot vanishes on the box, terminal factors that only see the digits
above `J_t W`, and `g(v) = ∑_p val_p(v)` on the arguments of the box. -/
def CXFbxCExp (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ} (LVc : CXFnwFactors nτ Q → ℝ → ℂ)
    (ε N : ℝ) (U U' Jt Jm : ℕ) (g : ℕ → ℂ) (Pm : ℝ) : Prop :=
  ∃ n : ℕ, (n : ℝ) ≤ Pm ∧ ∃ (sl : Fin n → CXFbxSlot) (F : Fin n → CXFnwFactors nτ Q),
    (∀ p, (sl p).Bounded) ∧ (∀ p, (F p).Bounded) ∧ (∀ p x, (sl p).Fl x = LVc (F p) x) ∧
    (∀ p (x y : ℝ), β ^ (Jt * csampW β ε N) ≤ x → 0 ≤ y →
      (∀ l, Jt * csampW β ε N ≤ l → digitAt β y l = digitAt β x l) → (sl p).Tm y = (sl p).Tm x) ∧
    (∀ p, ∃ E : CMatEntry Q, (F p).ent = some E ∧ E.centred = true ∧
      (CMatEntryOK (β := β) Nm E ∨
        ∀ v : ℕ, CXFbxRange β ε N Jt Jm (v : ℝ) → cxfbxVal β ε N U U' Jt Jm (sl p) (v : ℝ) = 0)) ∧
    ∀ v : ℕ, CXFbxRange β ε N Jt Jm (v : ℝ) →
      g v = ∑ p, cxfbxVal β ε N U U' Jt Jm (sl p) (v : ℝ)

variable (β) in
/-- An ordinary path expansion of `g` (no retained entry): as `CXFbxCExp`, with lower values
`LVo (F p)`. -/
def CXFbxOExp {nτ : ℕ} (LVo : CXFnwFactors nτ Q → ℝ → ℂ) (ε N : ℝ) (U U' Jt Jm : ℕ)
    (g : ℕ → ℂ) (Pm : ℝ) : Prop :=
  ∃ n : ℕ, (n : ℝ) ≤ Pm ∧ ∃ (sl : Fin n → CXFbxSlot) (F : Fin n → CXFnwFactors nτ Q),
    (∀ p, (sl p).Bounded) ∧ (∀ p, (F p).Bounded) ∧ (∀ p x, (sl p).Fl x = LVo (F p) x) ∧
    (∀ p (x y : ℝ), β ^ (Jt * csampW β ε N) ≤ x → 0 ≤ y →
      (∀ l, Jt * csampW β ε N ≤ l → digitAt β y l = digitAt β x l) → (sl p).Tm y = (sl p).Tm x) ∧
    ∀ v : ℕ, CXFbxRange β ε N Jt Jm (v : ℝ) →
      g v = ∑ p, cxfbxVal β ε N U U' Jt Jm (sl p) (v : ℝ)

/-- Reindexing a finite path type by `Fin`. -/
theorem cxfbx_sum_fin {Pth : Type} [Fintype Pth] (f : Pth → ℂ) :
    ∑ p, f p = ∑ i : Fin (Fintype.card Pth), f ((Fintype.equivFin Pth).symm i) :=
  (Fintype.sum_equiv (Fintype.equivFin Pth) _ _ fun p => by simp).trans rfl

end GelfondSarnak.PisotNumeration
