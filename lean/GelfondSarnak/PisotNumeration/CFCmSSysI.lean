import GelfondSarnak.PisotNumeration.CFCmSLoc
import GelfondSarnak.PisotNumeration.CFCmSRepI
import GelfondSarnak.Pisot.OrbitApprox
import GelfondSarnak.PisotNumeration.CCharTypes

/-!
# Window systems of paths, Type I

Paper, proof of Proposition `c:finite-state-comparison` ("There are fixed many terms"): on a
Type I box `y ↦ m y`, the halved summand `½ e(Q₀(my)) (F_L − F̄_L^{orb})(P(my) + b)` is the sum,
over the finitely many centred paths, of the actual summands `cfcmSAct` of window systems
(`cfcmSSysC`) whose lower values are centred finite-state lower values (`cflocLowerValue`, with
the translates `0, τ`), whose upper factors are step indicators and whose terminal rows only see
the digits above `J_t W`. Each path box is bounded by the centred local theorem
(`c:pisot-lower-elimination` with `c:matrix-cube`, through `cfcmp_box_of_rep`) or vanishes (an
inadmissible retained entry), and the boxes are summed by `cfcmp_box_of_paths`
(`cfcmS_boxI_paths`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

omit [Fact (IsIntegral ℤ β)] in
/-- The upper windows `H < r ≤ J_t` as the labels `k` with `H + 1 + k ≤ J_t`. -/
theorem cfcmS_up_reindex (H Jt U : ℕ) (hJ : Jt ≤ H + U) (g : ℕ → ℂ) :
    ∏ k : Fin U, (if H + 1 + (k : ℕ) ≤ Jt then g (H + 1 + k) else 1) = ∏ r ∈ Ioc H Jt, g r := by
  classical
  rw [← Finset.prod_filter]
  have himg : Ioc H Jt = Finset.image (fun k : Fin U => H + 1 + (k : ℕ))
      (univ.filter fun k : Fin U => H + 1 + (k : ℕ) ≤ Jt) := by
    ext r
    simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨r - H - 1, by omega⟩, by simp only; omega, by simp only; omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [himg, Finset.prod_image]
  intro a _ b _ h
  exact Fin.ext (by simpa using h)

/-- The terminal row above `h` of the point table `e_q`. -/
def cfcmSTm (Fr : PisotFrame Nm β) (c : Fld β) (L h : ℕ) (q : Q) (p : Prop) (t : CMatTriple Q)
    (x : ℝ) : ℂ :=
  cfcmpTerm Fr (toLetters β (digitsLF β (x / (c : ℝ)) h (cfcmpTop β Q (x / (c : ℝ)) L - h)))
    (cfcmpPt q) p t

omit [Fact (IsIntegral ℤ β)] in
theorem cfcmS_tm_norm (Fr : PisotFrame Nm β) (c : Fld β) (L h : ℕ) (q : Q) (p : Prop)
    (t : CMatTriple Q) (x : ℝ) : ‖cfcmSTm Fr c L h q p t x‖ ≤ 1 :=
  cfcmp_term_pt_norm_le Fr _ q p t

theorem cfcmS_tm_agree (hβ : 1 < β) (Fr : PisotFrame Nm β) (c : Fld β) (L h : ℕ) (q : Q)
    (p : Prop) (t : CMatTriple Q) {x y : ℝ} (hx : β ^ h ≤ x / (c : ℝ)) (hy : 0 ≤ y / (c : ℝ))
    (hag : ∀ l, h ≤ l → digitAt β (y / (c : ℝ)) l = digitAt β (x / (c : ℝ)) l) :
    cfcmSTm Fr c L h q p t y = cfcmSTm Fr c L h q p t x := by
  unfold cfcmSTm
  rw [cfcmS_top_agree hβ c L h ((pow_pos (by linarith) h).le.trans hx) hy
    (lt_topPlace_of_pow_le hβ hx) hag]

/-- The window system with lower factors `F i`, upper indicators `U i` and terminal rows `T i`
in the group `i` (the same in every slot). -/
def cfcmSSysOf (c : Fld β) (Fr : PisotFrame Nm β) (sh : CSampLocalShape β) (ε N : ℝ) {nτ : ℕ}
    (τ : Fin nτ → ℕ) (D₁ L : ℕ) (F : Fin sh.ng → CFLocFactors (nτ + 1) Q)
    (U : Fin sh.ng → ℕ → List ℕ → ℂ) (T : Fin sh.ng → ℝ → ℂ) : CFCmSSys sh where
  Fl i _ := cflocLowerValue c Fr sh.g₀ ε N (cfcmSTau τ) D₁ L i (F i)
  up i k _ w := U i k w
  Tm i _ x := T i x

theorem cfcmS_sysOf_bounded (c : Fld β) (Fr : PisotFrame Nm β) (sh : CSampLocalShape β)
    (ε N : ℝ) {nτ : ℕ} (τ : Fin nτ → ℕ) (D₁ L : ℕ) {F : Fin sh.ng → CFLocFactors (nτ + 1) Q}
    {U : Fin sh.ng → ℕ → List ℕ → ℂ} {T : Fin sh.ng → ℝ → ℂ} (hF : ∀ i, (F i).Bounded)
    (hU : ∀ i k w, ‖U i k w‖ ≤ 1) (hT : ∀ i x, ‖T i x‖ ≤ 1) :
    (cfcmSSysOf c Fr sh ε N τ D₁ L F U T).Bounded :=
  ⟨fun i _ x => cfloc_lowerValue_norm_le c Fr sh.g₀ ε N _ D₁ L i (hF i) x,
    fun i k _ w => hU i k w, fun i _ x => hT i x⟩

theorem cfcmS_sysOf_termOK (hβ : 1 < β) (c : Fld β) (Fr : PisotFrame Nm β)
    (sh : CSampLocalShape β) (ε N : ℝ) {nτ : ℕ} (τ : Fin nτ → ℕ) (D₁ L : ℕ)
    (F : Fin sh.ng → CFLocFactors (nτ + 1) Q) (U : Fin sh.ng → ℕ → List ℕ → ℂ)
    {T : Fin sh.ng → ℝ → ℂ} {V : Fin sh.ng → Fin sh.nS → ℝ → ℝ} {z₀ : ℝ} {h : ℕ}
    (hT : ∀ i (x y : ℝ), β ^ h ≤ x / (c : ℝ) → 0 ≤ y / (c : ℝ) →
      (∀ l, h ≤ l → digitAt β (y / (c : ℝ)) l = digitAt β (x / (c : ℝ)) l) → T i y = T i x)
    (hlow : ∀ i j (z : ℤ), z₀ ≤ (z : ℝ) → β ^ h ≤ V i j (z : ℝ) / (c : ℝ)) :
    (cfcmSSysOf c Fr sh ε N τ D₁ L F U T).TermOK (c : ℝ) V z₀ h := by
  intro i j z z' hz hzz hag
  have hz' : z₀ ≤ (z' : ℝ) := hz.trans (by exact_mod_cast hzz)
  exact hT i _ _ (hlow i j z hz) ((pow_pos (by linarith) h).le.trans (hlow i j z' hz')) hag

omit [Fact (IsIntegral ℤ β)] in
/-- The actual summand as a phase times the product over the slots of the slot values. -/
theorem cfcmS_act_eq (c : Fld β) {sh : CSampLocalShape β} (ε N : ℝ) (S : CFCmSSys sh)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (Jt : ℕ)
    (z : ℝ) :
    cfcmSAct c ε N S Q₀ mm V Jt z = e (∑ i, ccharSign i * Q₀.eval (mm i * z)) *
      ∏ i, ∏ j, (S.Fl i j (V i j z) * (∏ k, cfcmSUpAct c ε N S Jt (i, k) j (V i j z)) *
        S.Tm i j (V i j z)) := by
  unfold cfcmSAct
  rw [Fintype.prod_prod_type]
  have hc : ∀ i, ∏ k, ∏ j, cfcmSUpAct c ε N S Jt (i, k) j (V i j z) =
      ∏ j, ∏ k, cfcmSUpAct c ε N S Jt (i, k) j (V i j z) := fun i => Finset.prod_comm
  simp only [hc, Finset.prod_mul_distrib]
  ring

/-- The lower factors of a centred path. -/
def cfcmSFacC (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ} (R : CFCmpRule nτ Q) (ε N : ℝ) (L r₀ : ℕ)
    (tr : ℕ → CMatTriple Q) (q : Q) : CFLocFactors (nτ + 1) Q :=
  cfcmSFac Nm R (csampA1 β * csampW β ε N - L) (csampA1 β) tr q
    (some ⟨tr (r₀ - 1), tr r₀, true⟩)

/-- The window system of a centred path (Type I). -/
def cfcmSSysC (c : Fld β) (Fr : PisotFrame Nm β) (sh : CSampLocalShape β) (ε N : ℝ) {nτ : ℕ}
    (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) {hfin : (caps β).Finite} {i₀ m' : ℕ}
    (r₀ Jt : ℕ) (p : CFCmSCPath Q hfin i₀ m') : CFCmSSys sh :=
  cfcmSSysOf c Fr sh ε N τ D₁ L
    (fun _ => cfcmSFacC Nm R ε N L r₀ (cfcmSCTr (csampA1 β) r₀ p) p.2.2.2.2)
    (fun _ k w => cfcmSInd Nm (cfcmSCTr (csampA1 β) r₀ p) (csampH β ε N + 1 + k) (cmatLetters β w))
    (fun _ x => cfcmSTm Fr c L (Jt * csampW β ε N) p.2.2.2.2
      (CMatMinImage Fr (cfcmSCTr (csampA1 β) r₀ p r₀).U) (cfcmSCTr (csampA1 β) r₀ p Jt) x)

/-- The slot value of a centred path is its path value. -/
theorem cfcmS_slot_centred (c : Fld β) (Fr : PisotFrame Nm β) {ng nτ : ℕ} (g₀ i : Fin ng)
    (hi : i = g₀) (ε N : ℝ) (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (x : ℝ)
    (tr : ℕ → CMatTriple Q) (q : Q) (r₀ Jt U : ℕ) (hW : 1 ≤ csampW β ε N)
    (hA : csampA1 β < r₀) (hrH : r₀ ≤ csampH β ε N)
    (hK : r₀ * csampW β ε N = csampK β ε N + csampW β ε N) (hHJ : csampH β ε N ≤ Jt)
    (hJU : Jt ≤ csampH β ε N + U) (hLA : L ≤ csampA1 β * csampW β ε N) :
    cflocLowerValue c Fr g₀ ε N (cfcmSTau τ) D₁ L i (cfcmSFacC Nm R ε N L r₀ tr q) x *
      (∏ k : Fin U, (if csampH β ε N + 1 + (k : ℕ) ≤ Jt then
        cfcmSInd Nm tr (csampH β ε N + 1 + k) (cmatLetters β (clocWord β (x / (c : ℝ))
          ((csampH β ε N + 1 + k) * csampW β ε N) (csampW β ε N))) else 1)) *
      cfcmSTm Fr c L (Jt * csampW β ε N) q (CMatMinImage Fr (tr r₀).U) (tr Jt) x =
    cfcmSCVal Nm Fr c R τ D₁ L x (csampW β ε N) (csampA1 β) r₀ Jt tr q := by
  rw [cfcmS_up_reindex _ _ _ hJU (fun r => cfcmSInd Nm tr r (cmatLetters β (clocWord β
    (x / (c : ℝ)) (r * csampW β ε N) (csampW β ε N))))]
  exact cfcmS_lower_centred c Fr g₀ i hi ε N R τ D₁ L x tr q r₀ Jt hW hA hrH hK hHJ hLA

omit [Fact (IsIntegral ℤ β)] [DecidableEq Q] in
theorem cfcmS_top_ge (L : ℕ) {h : ℕ} {x : ℝ} (hβ : 1 < β) (hx : β ^ h ≤ x) :
    h ≤ cfcmpTop β Q x L := by
  have := lt_topPlace_of_pow_le hβ hx
  unfold cfcmpTop
  omega

theorem cfcmS_V_one (P : Polynomial ℚ) (hPI : IntegerValued P) (b : ℕ) {ng nS : ℕ}
    (mm : Fin ng → ℝ) (en : Fin nS → ℕ) (hen : ∀ j, en j = 0) (m y : ℕ) (i : Fin ng)
    (j : Fin nS) (hm : mm i = m) :
    cfcmSV P (fun _ => b) mm en i j (y : ℝ) = ((intEval P (m * y) + b : ℤ) : ℝ) := by
  simp only [cfcmSV, hen, Nat.cast_zero, add_zero, hm]
  rw [Int.cast_add, csmp4_intEval_eq hPI]
  push_cast
  ring

/-- Paper: proof of c:finite-state-comparison, Type I: on the box `y ↦ m y`, the halved
summand is the sum over the centred paths of the actual summands of their window systems. -/
theorem cfcmS_I_point (hP : IsPisot β) (c : Fld β) (Fr : PisotFrame Nm β)
    (hfin : (caps β).Finite) (sh : CSampLocalShape β) (hng : sh.ng = 1) (hnS : sh.nS = 1)
    (ε N : ℝ) {nτ : ℕ} (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (b : ℕ) (Q₀ : Polynomial ℝ) (m y : ℕ) (en : Fin sh.nS → ℕ)
    (hen : ∀ j, en j = 0) (r₀ Jt : ℕ) (hW : 1 ≤ csampW β ε N) (hA : csampA1 β < r₀)
    (hrH : r₀ ≤ csampH β ε N) (hK : r₀ * csampW β ε N = csampK β ε N + csampW β ε N)
    (hHJ : csampH β ε N ≤ Jt) (hJU : Jt ≤ csampH β ε N + clocUpperCount sh ε N)
    (hLA : L ≤ csampA1 β * csampW β ε N)
    (hlow : β ^ (Jt * csampW β ε N) ≤ ((intEval P (m * y) + b : ℤ) : ℝ) / (c : ℝ)) :
    (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m * y) =
      ∑ p : CFCmSCPath Q hfin (r₀ - csampA1 β - 1) (Jt - r₀),
        cfcmSAct c ε N (cfcmSSysC c Fr sh ε N R τ D₁ L r₀ Jt p) Q₀ (fun _ => (m : ℝ))
          (cfcmSV P (fun _ => b) (fun _ => (m : ℝ)) en) Jt (y : ℝ) := by
  have hβ := hP.2.1
  set v : ℝ := ((intEval P (m * y) + b : ℤ) : ℝ) with hv_def
  have hV : ∀ i j, cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en i j (y : ℝ) = v :=
    fun i j => cfcmS_V_one P hPI b (fun _ : Fin sh.ng => (m : ℝ)) en hen m y i j rfl
  have hv0 : 0 ≤ v / (c : ℝ) := (pow_pos (by linarith) _).le.trans hlow
  have htop := cfcmS_top_ge (Q := Q) L hβ hlow
  have hall : ∀ i : Fin sh.ng, i = sh.g₀ := fun i =>
    Fin.ext (by have := i.2; have := sh.g₀.2; omega)
  have hallj : ∀ j : Fin sh.nS, j = sh.jstar := fun j =>
    Fin.ext (by have := j.2; have := sh.jstar.2; omega)
  have hsign : ccharSign sh.g₀ = 1 := by
    unfold ccharSign
    rw [ite_eq_left (by have := sh.g₀.2; omega)]
  unfold cfcmpSummand
  rw [mul_left_comm, cfcmS_half_centred_paths hP c Fr hfin R τ D₁ L v hv0 (csampA1 β)
    (csampW β ε N) r₀ Jt hA (hrH.trans hHJ) hLA htop, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun p => ?_
  rw [cfcmS_act_eq, Fintype.sum_eq_single sh.g₀ (fun i hi => absurd (hall i) hi),
    Fintype.prod_eq_single sh.g₀ (fun i hi => absurd (hall i) hi),
    Fintype.prod_eq_single sh.jstar (fun j hj => absurd (hallj j) hj), hsign, one_mul, hV,
    cchar_eR_eq_e]
  push_cast
  congr 1
  exact (cfcmS_slot_centred c Fr sh.g₀ sh.g₀ rfl ε N R τ D₁ L v _ _ r₀ Jt _ hW hA hrH hK hHJ hJU
    hLA).symm

/-- Paper: proof of c:finite-state-comparison, Type I ("There are fixed many terms"): given the
local representations of the window systems on `J` (from c:arithmetic-sampling) and the
centred local saving of each representation (from c:pisot-lower-elimination), the Type I box
sum of the halved summand is at most `Y (#paths · A + #paths · err)`. -/
theorem cfcmS_boxI_paths (hP : IsPisot β) (c : Fld β) (Fr : PisotFrame Nm β)
    (hfin : (caps β).Finite) (sh : CSampLocalShape β) (hng : sh.ng = 1) (hnS : sh.nS = 1)
    (ε N : ℝ) {nτ : ℕ} (R : CFCmpRule nτ Q) (hR : R.Bounded) (τ : Fin nτ → ℕ) (D₁ L : ℕ)
    (P : Polynomial ℚ) (hPI : IntegerValued P) (b : ℕ) (Q₀ : Polynomial ℝ) (m : ℕ)
    (en : Fin sh.nS → ℕ) (hen : ∀ j, en j = 0) (r₀ Jt : ℕ) (hW : 1 ≤ csampW β ε N)
    (hA : csampA1 β < r₀) (hrH : r₀ ≤ csampH β ε N)
    (hK : r₀ * csampW β ε N = csampK β ε N + csampW β ε N) (hHJ : csampH β ε N ≤ Jt)
    (hJU : Jt ≤ csampH β ε N + clocUpperCount sh ε N) (hLA : L ≤ csampA1 β * csampW β ε N)
    (k : ℕ) {Y A err : ℝ} (hY : 0 < Y) (hA0 : 0 ≤ A) (herr : 0 ≤ err) (J : Finset ℕ)
    (hJ : ∀ y ∈ J, Y ≤ (y : ℝ))
    (hlow : ∀ i j (z : ℤ), Y ≤ (z : ℝ) → β ^ (Jt * csampW β ε N) ≤
      cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en i j (z : ℝ) / (c : ℝ))
    (hrep : ∀ Sy : CFCmSSys sh, Sy.Bounded →
      Sy.TermOK (c : ℝ) (cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en) Y (Jt * csampW β ε N) →
      CFCmpLocalRep c sh ε N k Sy.Fl Y (fun y => cfcmSAct c ε N Sy Q₀ (fun _ : Fin sh.ng => (m : ℝ))
        (cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en) Jt (y : ℝ)) J err)
    (hbox : ∀ F : Fin sh.ng → Fin sh.nS → CFLocFactors (nτ + 1) Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) → ∀ E₀ : CMatEntry Q,
      (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true → ∀ G : ℕ → ℂ,
      CFCmpLocalRep c sh ε N k
        (fun i j => cflocLowerValue c Fr sh.g₀ ε N (cfcmSTau τ) D₁ L i (F i j)) Y G J err →
      ‖∑ y ∈ J, G y‖ ≤ Y * (A + err)) :
    ‖∑ y ∈ J, (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m * y)‖ ≤
      Y * (Fintype.card (CFCmSCPath Q hfin (r₀ - csampA1 β - 1) (Jt - r₀)) * A +
        Fintype.card (CFCmSCPath Q hfin (r₀ - csampA1 β - 1) (Jt - r₀)) * err) := by
  classical
  have hβ := hP.2.1
  have hlowy : ∀ y ∈ J, β ^ (Jt * csampW β ε N) ≤
      ((intEval P (m * y) + b : ℤ) : ℝ) / (c : ℝ) := by
    intro y hy
    have h := hlow sh.g₀ sh.jstar (y : ℤ) (by exact_mod_cast hJ y hy)
    rwa [Int.cast_natCast, cfcmS_V_one P hPI b (fun _ : Fin sh.ng => (m : ℝ)) en hen m y _ _
      rfl] at h
  rw [Finset.sum_congr rfl fun y hy => cfcmS_I_point hP c Fr hfin sh hng hnS ε N R τ D₁ L P hPI
    b Q₀ m y en hen r₀ Jt hW hA hrH hK hHJ hJU hLA (hlowy y hy)]
  refine (cfcmp_box_of_paths (Y := Y) (A := A) _ J (fun _ => err) fun p => ?_).trans
    (le_of_eq ?_)
  swap
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set tr := cfcmSCTr (csampA1 β) r₀ p with htr
  have hSb : (cfcmSSysC c Fr sh ε N R τ D₁ L r₀ Jt p).Bounded :=
    cfcmS_sysOf_bounded c Fr sh ε N τ D₁ L (fun _ => cfcmS_fac_bounded hR _ _ _ _ _)
      (fun _ _ _ => cfcmS_ind_norm _ _ _) (fun _ x => cfcmS_tm_norm Fr c L _ _ _ _ x)
  have hSt : (cfcmSSysC c Fr sh ε N R τ D₁ L r₀ Jt p).TermOK (c : ℝ)
      (cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en) Y (Jt * csampW β ε N) :=
    cfcmS_sysOf_termOK hβ c Fr sh ε N τ D₁ L _ _
      (fun _ x y hx hy hag => cfcmS_tm_agree hβ Fr c L _ _ _ _ hx hy hag) hlow
  by_cases hok : CMatEntryOK (β := β) Nm ⟨tr (r₀ - 1), tr r₀, true⟩
  · exact hbox (fun _ _ => cfcmSFacC Nm R ε N L r₀ tr p.2.2.2.2)
      (fun _ _ => cfcmS_fac_bounded hR _ _ _ _ _) (fun _ => hok) _ rfl rfl _
      (hrep _ hSb hSt)
  · have hmem : tr r₀ ∈ cfcmpTriples (Q := Q) hfin := by
      rw [htr]
      unfold cfcmSCTr
      rw [cfcmS_trC_r]
      exact p.2.2.1.2
    have h0 : ∀ y ∈ J, cfcmSAct c ε N (cfcmSSysC c Fr sh ε N R τ D₁ L r₀ Jt p) Q₀
        (fun _ : Fin sh.ng => (m : ℝ)) (cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en) Jt (y : ℝ) = 0 := by
      intro y hy
      have hl := hlowy y hy
      have hv0 : 0 ≤ ((intEval P (m * y) + b : ℤ) : ℝ) / (c : ℝ) :=
        (pow_pos (by linarith) _).le.trans hl
      have hz : cflocLowerValue c Fr sh.g₀ ε N (cfcmSTau τ) D₁ L sh.g₀
          (cfcmSFacC Nm R ε N L r₀ tr p.2.2.2.2) ((intEval P (m * y) + b : ℤ) : ℝ) = 0 := by
        by_contra hne
        exact hok (cfcmS_lower_centred_ok hβ c Fr hfin sh.g₀ sh.g₀ rfl ε N R τ D₁ L _ hv0 tr
          p.2.2.2.2 r₀ Jt hW hA hrH hK (hrH.trans hHJ) hLA (cfcmS_top_ge (Q := Q) L hβ hl) hmem
          hne)
      have hslot : (cfcmSSysC c Fr sh ε N R τ D₁ L r₀ Jt p).Fl sh.g₀ sh.jstar
          (cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en sh.g₀ sh.jstar (y : ℝ)) = 0 := by
        rw [cfcmS_V_one P hPI b (fun _ : Fin sh.ng => (m : ℝ)) en hen m y _ _ rfl]
        exact hz
      rw [cfcmS_act_eq, Finset.prod_eq_zero (Finset.mem_univ sh.g₀)
        (Finset.prod_eq_zero (Finset.mem_univ sh.jstar) (by rw [hslot, zero_mul, zero_mul])),
        mul_zero]
    rw [Finset.sum_eq_zero h0, norm_zero]
    positivity

end GelfondSarnak.PisotNumeration
