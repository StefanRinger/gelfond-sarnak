import GelfondSarnak.PisotNumeration.CXFsmRep

/-!
# The grid version of a case-(B) window system and its factorization

Paper, proof of Theorem `c:full-automata`: "Expand at every ordinary cut of both lists in case
(B) and at the central band. The top row and complete negative terminal word are exactly the
terminal factors of Proposition `c:arithmetic-sampling`; replace their grids and freeze the index
on the original sample, before translation."

For a window system of case (B) (`CXFcmSys`) the grid functions at the upper coordinates of case
(B) are:

* at the positive label `k` (`r = H + 1 + k`): the upper word function at the grid reading if
  `r ≤ J_t`, else `1` (`cxfsmFpos`);
* at the negative label `k` (`r = H_- + k`): the negative upper word function at the grid
  reading if `r < J_-`, the deep factor at `phys(dec(I, reading))` with the frozen index `I` of
  the copy if `r = J_-` (the deep remainder `r_{−J_- W}`, `cnegS_phys_decode`), else `1`
  (`cxfsmFneg`).

* `cxfsmGt`: the grid version of the summand `cxfcmSAct`;
* `cxfsm_Gt_factor`: on translates with unchanged terminal factors and frozen indices, the grid
  version is the terminal constant times the integrand of the original mean of case (B);
* `cxfsm_Gt_eq_act`: on good grid cells the grid version is the actual summand.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The positive upper grid function of a case-(B) window system (label `k`, `r = H + 1 + k`). -/
def cxfsmFpos {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt : ℕ) (i : Fin sh.ng) (k : ℕ)
    (j : Fin sh.nS) (p : Fin (dimP β) → ℝ) : ℂ :=
  if csampH β ε N + 1 + k ≤ Jt then S.up i k j (read (csmp4GridIdx R hR p)) else 1

/-- The negative upper grid function of a case-(B) window system (label `k`, `r = H_- + k`),
with the frozen index `I`: the negative word function for `r < J_-`, the deep factor at the
decoded deep remainder for `r = J_-`, and `1` for `r > J_-`. -/
def cxfsmFneg {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jm : ℕ) (I : Fin (dimP β) → ℤ) (i : Fin sh.ng)
    (k : ℕ) (j : Fin sh.nS) (p : Fin (dimP β) → ℝ) : ℂ :=
  if cnegHm β ε N + k < Jm then S.nup i k j (read (csmp4GridIdx R hR p))
  else if cnegHm β ε N + k = Jm then
    S.deep i j (phys β (fun m =>
      (cnegSDec β (cnegSB0 β) (csampW β ε N) I (read (csmp4GridIdx R hR p)) m : ℝ)))
  else 1

/-- The grid functions of case (B) at the base point `y`: copy `j` of group `i` uses the frozen
index of its argument `V i j y`. -/
def cxfsmF {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ) (y : ℝ) :
    CNegUpperLabel sh ε N → Fin sh.nS → (Fin (dimP β) → ℝ) → ℂ :=
  fun b j => Sum.elim (fun k : Fin (clocUpperCount sh ε N) => cxfsmFpos ε N S hR read Jt b.1 k j)
    (fun k : Fin (cnegUpperCount sh ε N) =>
      cxfsmFneg ε N S hR read Jm (cnegSIdx Jm (csampW β ε N) (V b.1 j y)) b.1 k j) b.2

/-- The grid version of the summand of a case-(B) window system. -/
def cxfsmGt {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh) (Q₀ : Polynomial ℝ)
    (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ) (z : ℝ) : ℂ :=
  e (∑ i, ccharSign i * Q₀.eval (mm i * z)) *
    (∏ i, ∏ j, S.Fl i j (V i j z)) *
    (∏ b : CNegUpperLabel sh ε N, ∏ j, cxfsmF ε N S V hR read Jt Jm z b j
      (fun m => V b.1 j z * cnegUpperV ε N b m)) *
    (∏ i, ∏ j, S.Tm i j (V i j z))

/-- The terminal constant of a case-(B) window system at `y`. -/
def cxfsmTermC {sh : CSampLocalShape β} (S : CXFcmSys sh) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ)
    (y : ℝ) : ℂ :=
  ∏ i, ∏ j, S.Tm i j (V i j y)

theorem cxfsm_prod_le {ι : Type} [Fintype ι] (F : ι → ℂ) (hF : ∀ a, ‖F a‖ ≤ 1) :
    ‖∏ a, F a‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hF a

theorem cxfsm_F_grid {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ) (y : ℝ) (b : CNegUpperLabel sh ε N)
    (j : Fin sh.nS) : CUpGridFunction (dimP β) R (cxfsmF ε N S V hR read Jt Jm y b j) := by
  rcases b with ⟨i, k | k⟩
  · exact csmp4_gridFun R hR (fun g => g)
      (fun g => if csampH β ε N + 1 + (k : ℕ) ≤ Jt then S.up i k j (read g) else 1)
  · exact csmp4_gridFun R hR (fun g => g)
      (fun g => if cnegHm β ε N + (k : ℕ) < Jm then S.nup i k j (read g)
        else if cnegHm β ε N + (k : ℕ) = Jm then
          S.deep i j (phys β (fun m => (cnegSDec β (cnegSB0 β) (csampW β ε N)
            (cnegSIdx Jm (csampW β ε N) (V i j y)) (read g) m : ℝ)))
        else 1)

theorem cxfsm_F_norm {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh) (hS : S.Bounded)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ) (y : ℝ) (b : CNegUpperLabel sh ε N)
    (j : Fin sh.nS) (p : Fin (dimP β) → ℝ) : ‖cxfsmF ε N S V hR read Jt Jm y b j p‖ ≤ 1 := by
  rcases b with ⟨i, k | k⟩
  · show ‖cxfsmFpos ε N S hR read Jt i k j p‖ ≤ 1
    unfold cxfsmFpos; split_ifs
    · exact hS.2.1 _ _ _ _
    · simp
  · show ‖cxfsmFneg ε N S hR read Jm _ i k j p‖ ≤ 1
    unfold cxfsmFneg; split_ifs
    · exact hS.2.2.1 _ _ _ _
    · exact hS.2.2.2.1 _ _ _
    · simp

theorem cxfsm_termC_norm {sh : CSampLocalShape β} (S : CXFcmSys sh) (hS : S.Bounded)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (y : ℝ) : ‖cxfsmTermC S V y‖ ≤ 1 :=
  cxfsm_prod_le _ fun i => cxfsm_prod_le _ fun j => hS.2.2.2.2 i j _

theorem cxfsm_Gt_norm {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh) (hS : S.Bounded)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ}
    (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ) (z : ℝ) :
    ‖cxfsmGt ε N S Q₀ mm V hR read Jt Jm z‖ ≤ 1 := by
  unfold cxfsmGt
  have a2 := cxfsm_prod_le _ fun i => cxfsm_prod_le _ fun j => hS.1 i j (V i j z)
  have a3 := cxfsm_prod_le (ι := CNegUpperLabel sh ε N) _ fun b =>
    cxfsm_prod_le _ fun j => cxfsm_F_norm ε N S hS V hR read Jt Jm z b j
      (fun m => V b.1 j z * cnegUpperV ε N b m)
  have a4 := cxfsm_prod_le _ fun i => cxfsm_prod_le _ fun j => hS.2.2.2.2 i j (V i j z)
  rw [norm_mul, norm_mul, norm_mul, norm_e, one_mul]
  have := mul_le_mul (mul_le_mul a2 a3 (norm_nonneg _) zero_le_one) a4 (norm_nonneg _)
    (by norm_num)
  linarith

theorem cxfsm_act_norm {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh) (hS : S.Bounded)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (Jt Jm : ℕ)
    (z : ℝ) : ‖cxfcmSAct ε N S Q₀ mm V Jt Jm z‖ ≤ 1 := by
  unfold cxfcmSAct
  have a2 := cxfsm_prod_le _ fun i => cxfsm_prod_le _ fun j => hS.1 i j (V i j z)
  have a3 := cxfsm_prod_le (ι := Fin sh.ng × Fin (clocUpperCount sh ε N)) _ fun b =>
    cxfsm_prod_le _ fun j => (show ‖cxfcmSUpAct ε N S Jt b j (V b.1 j z)‖ ≤ 1 by
      unfold cxfcmSUpAct; split_ifs
      · exact hS.2.1 _ _ _ _
      · simp)
  have a3' := cxfsm_prod_le (ι := Fin sh.ng × Fin (cnegUpperCount sh ε N)) _ fun b =>
    cxfsm_prod_le _ fun j => (show ‖cxfcmSNupAct ε N S Jm b j (V b.1 j z)‖ ≤ 1 by
      unfold cxfcmSNupAct; split_ifs
      · exact hS.2.2.1 _ _ _ _
      · simp)
  have a5 := cxfsm_prod_le _ fun i => cxfsm_prod_le _ fun j =>
    hS.2.2.2.1 i j (ccharRemNeg β (V i j z) (Jm * csampW β ε N))
  have a4 := cxfsm_prod_le _ fun i => cxfsm_prod_le _ fun j => hS.2.2.2.2 i j (V i j z)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_e, one_mul]
  have h1 := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul a2 a3 (norm_nonneg _) zero_le_one)
    a3' (norm_nonneg _) (by norm_num)) a5 (norm_nonneg _) (by norm_num)) a4 (norm_nonneg _)
    (by norm_num)
  linarith

/-- Paper: c:arithmetic-sampling, case (B), for a window system. On a translate `y + w`,
`w = x + d_st t`, with the terminal factors and the frozen indices of `y`, the grid version is
the terminal constant times the integrand of the original mean of case (B) with polynomials
`P i j` (`P_ij(w) = R_ij(y + w)`), twist `tw` and grid functions `cxfsmF … y`. -/
theorem cxfsm_Gt_factor {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ}
    (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt Jm : ℕ)
    (P : Fin sh.ng → Fin sh.nS → Polynomial ℝ) (y : ℝ) (dst : ℕ)
    (tw : MvPolynomial (Fin 2) ℝ) (x t : ℤ)
    (hV : ∀ i j, V i j (y + ((x : ℝ) + dst * t)) = (P i j).eval ((x : ℝ) + dst * t))
    (htw : MvPolynomial.eval ![(x : ℝ), (t : ℝ)] tw =
      ∑ i, ccharSign i * Q₀.eval (mm i * (y + ((x : ℝ) + dst * t))))
    (hterm : ∀ i j, S.Tm i j (V i j (y + ((x : ℝ) + dst * t))) = S.Tm i j (V i j y))
    (hidx : ∀ i j, cnegSIdx (β := β) Jm (csampW β ε N) (V i j (y + ((x : ℝ) + dst * t))) =
      cnegSIdx Jm (csampW β ε N) (V i j y)) :
    cxfsmGt ε N S Q₀ mm V hR read Jt Jm (y + ((x : ℝ) + dst * t)) =
      cxfsmTermC S V y *
        csmp4Integrand (ι := CNegUpperLabel sh ε N) dst tw P Prod.fst (cnegUpperV ε N)
          (cxfsmF ε N S V hR read Jt Jm y) S.Fl x t := by
  unfold cxfsmGt cxfsmTermC csmp4Integrand cxfsmF
  simp only [hterm, hidx]
  simp only [hV, ← htw]
  ring

/-- The positive grid factor on a good cell is the actual positive upper factor. -/
theorem cxfsm_pos_eq (hcode : CTorCodeStatement β) {sh : CSampLocalShape β} (ε N : ℝ)
    (S : CXFcmSys sh) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * csampW β ε N),
      κ.word.drop (csampW β ε N) = read g)
    (Jt Jm : ℕ) (y : ℝ) (i : Fin sh.ng) (k : Fin (clocUpperCount sh ε N)) (j : Fin sh.nS)
    {x : ℝ} (hx : 0 ≤ x)
    (hgood : csampH β ε N + 1 + (k : ℕ) ≤ Jt →
      csmp4GridIdx R hR (physPoint β (-(x / β ^ (clocUpperB (β := β) ε N k)))) ∉ bad) :
    cxfsmF ε N S V hR read Jt Jm y (i, Sum.inl k) j
        (fun m => x * cnegUpperV ε N ((i, Sum.inl k) : CNegUpperLabel sh ε N) m) =
      cxfcmSUpAct ε N S Jt (i, k) j x := by
  show cxfsmFpos ε N S hR read Jt i k j (fun m => x * clocUpperV (1 : Fld β) ε N (i, k) m) = _
  unfold cxfsmFpos cxfcmSUpAct
  split_ifs with hkJ
  · have hpt : (fun m => x * clocUpperV (1 : Fld β) ε N (i, k) m) =
        physPoint β (-(x / β ^ (clocUpperB (β := β) ε N k))) := by
      unfold clocUpperV
      rw [csmp4_upperV_mul ((1 : Fld β) : ℝ) _ _]
      congr 3
      simp
    rw [hpt, csmp4_read_eq hcode hR read bad hread hx
      (by unfold clocUpperB; nlinarith) (hgood hkJ)]
    congr 2
    unfold clocUpperB
    rw [show (csampH β ε N + 1 + (k : ℕ) + 1) * csampW β ε N - csampW β ε N =
      (csampH β ε N + 1 + k) * csampW β ε N by
      rw [add_mul _ 1 (csampW β ε N), one_mul, Nat.add_sub_cancel]]
  · rfl

/-- The negative grid factor on a good cell, with the frozen index of its own integer argument,
is the actual negative upper factor times the deep factor at the label `r = J_-`. -/
theorem cxfsm_neg_eq (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ)
    {R : ℕ} (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ)
    (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * csampW β ε N),
      κ.word.drop (csampW β ε N) = read g)
    (hW : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ csampW β ε N)
    (Jt Jm : ℕ) (y : ℝ) (i : Fin sh.ng) (k : Fin (cnegUpperCount sh ε N)) (j : Fin sh.nS)
    {v : ℤ} (hv : 0 ≤ v) (hVy : V i j y = v)
    (hgood : cnegHm β ε N + (k : ℕ) ≤ Jm →
      csmp4GridIdx R hR (cnegPt β ((cnegHm β ε N + k - 1) * csampW β ε N) (v : ℝ)) ∉ bad) :
    cxfsmF ε N S V hR read Jt Jm y (i, Sum.inr k) j
        (fun m => (v : ℝ) * cnegUpperV ε N ((i, Sum.inr k) : CNegUpperLabel sh ε N) m) =
      cxfcmSNupAct ε N S Jm (i, k) j (v : ℝ) *
        (if cnegHm β ε N + (k : ℕ) = Jm then
          S.deep i j (ccharRemNeg β (v : ℝ) (Jm * csampW β ε N)) else 1) := by
  have hHm1 : 1 ≤ cnegHm β ε N := by unfold cnegHm; omega
  show cxfsmFneg ε N S hR read Jm (cnegSIdx Jm (csampW β ε N) (V i j y)) i k j
    (fun m => (v : ℝ) * cnegUpV β ((cnegHm β ε N + k - 1) * csampW β ε N) m) = _
  rw [hVy]
  unfold cxfsmFneg cxfcmSNupAct
  have hrd : cnegHm β ε N + (k : ℕ) ≤ Jm →
      read (csmp4GridIdx R hR (fun m => (v : ℝ) * cnegUpV β ((cnegHm β ε N + k - 1) *
        csampW β ε N) m)) = cnegNegWord β (v : ℝ) (cnegHm β ε N + k) (csampW β ε N) :=
    fun h => cnegS_read_neg hP.2.1 hcode hR read bad hread hv (by omega) (hgood h)
  by_cases h1 : cnegHm β ε N + (k : ℕ) < Jm
  · have h2 : ¬ (cnegHm β ε N + (k : ℕ) = Jm) := by omega
    rw [if_pos h1, if_pos h1, if_neg h2, mul_one, hrd h1.le]
  · by_cases h2 : cnegHm β ε N + (k : ℕ) = Jm
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, one_mul, hrd h2.le]
      unfold cnegSIdx
      rw [h2, cnegS_phys_decode hP hd hv Jm (csampW β ε N) hW]
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, mul_one]

theorem cxfsm_prod_ite_one {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < a + n) (c : ℂ) :
    ∏ k : Fin n, (if a + (k : ℕ) = b then c else 1) = c := by
  have hk : ∀ k : Fin n, (a + (k : ℕ) = b) ↔ k = ⟨b - a, by omega⟩ := by
    intro k
    constructor
    · intro h; ext; simp only; omega
    · intro h; subst h; simp only; omega
  simp only [hk]
  simp

/-- Paper: c:arithmetic-sampling, case (B), for a window system. On good grid cells
(positive labels up to `J_t`, negative labels up to `J_-`), for integer arguments `≥ 0`, the
grid version of the summand is the actual summand. -/
theorem cxfsm_Gt_eq_act (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    {sh : CSampLocalShape β} (ε N : ℝ) (S : CXFcmSys sh) (Q₀ : Polynomial ℝ)
    (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * csampW β ε N),
      κ.word.drop (csampW β ε N) = read g)
    (hW : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ csampW β ε N)
    (Jt Jm : ℕ) (hHm : cnegHm β ε N ≤ Jm) (hJm : Jm < cnegHm β ε N + cnegUpperCount sh ε N)
    (z : ℝ) (vz : Fin sh.ng → Fin sh.nS → ℤ) (hvz : ∀ i j, V i j z = vz i j)
    (hpos : ∀ i j, 0 ≤ vz i j)
    (hgood : ∀ i j (k : Fin (clocUpperCount sh ε N)), csampH β ε N + 1 + (k : ℕ) ≤ Jt →
      csmp4GridIdx R hR (physPoint β (-((vz i j : ℝ) / β ^ (clocUpperB (β := β) ε N k)))) ∉ bad)
    (hgoodN : ∀ i j (k : Fin (cnegUpperCount sh ε N)), cnegHm β ε N + (k : ℕ) ≤ Jm →
      csmp4GridIdx R hR (cnegPt β ((cnegHm β ε N + k - 1) * csampW β ε N) (vz i j : ℝ)) ∉ bad) :
    cxfsmGt ε N S Q₀ mm V hR read Jt Jm z = cxfcmSAct ε N S Q₀ mm V Jt Jm z := by
  set F := cxfsmF ε N S V hR read Jt Jm z with hF
  set D : Fin sh.ng → Fin sh.nS → ℂ :=
    fun i j => S.deep i j (ccharRemNeg β (V i j z) (Jm * csampW β ε N)) with hD
  have hB : ∏ b : CNegUpperLabel sh ε N, ∏ j, F b j (fun m => V b.1 j z * cnegUpperV ε N b m) =
      ∏ i, ((∏ k : Fin (clocUpperCount sh ε N), ∏ j, cxfcmSUpAct ε N S Jt (i, k) j (V i j z)) *
        ((∏ k : Fin (cnegUpperCount sh ε N), ∏ j, cxfcmSNupAct ε N S Jm (i, k) j (V i j z)) *
          ∏ j, D i j)) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun j _ => ?_
      show F (i, Sum.inl k) j (fun m => V i j z *
        cnegUpperV ε N ((i, Sum.inl k) : CNegUpperLabel sh ε N) m) = _
      rw [hvz]
      exact cxfsm_pos_eq hcode ε N S V hR read bad hread Jt Jm z i k j
        (by exact_mod_cast hpos i j) (hgood i j k)
    · have h1 : ∀ (k : Fin (cnegUpperCount sh ε N)) (j : Fin sh.nS),
          F (i, Sum.inr k) j (fun m => V i j z *
            cnegUpperV ε N ((i, Sum.inr k) : CNegUpperLabel sh ε N) m) =
            cxfcmSNupAct ε N S Jm (i, k) j (V i j z) *
              (if cnegHm β ε N + (k : ℕ) = Jm then D i j else 1) := by
        intro k j
        simp only [hD]
        rw [hvz]
        exact cxfsm_neg_eq hP hd hcode ε N S V hR read bad hread hW Jt Jm z i k j (hpos i j)
          (hvz i j) (hgoodN i j k)
      simp only [h1, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact cxfsm_prod_ite_one _ _ hHm hJm _
  unfold cxfsmGt cxfcmSAct
  rw [← hF, hB]
  simp only [Finset.prod_mul_distrib]
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  ring

end GelfondSarnak.PisotNumeration
