import GelfondSarnak.PisotNumeration.CFCmSRep

/-!
# Arithmetic sampling for general summands: window systems

Paper, proof of Proposition `c:finite-state-comparison`: "Expand paths over triples at the
window cuts. The central factor selects the initial state and reads through `A₁W`; lower words
and upper grids give transition entries, and the frozen high word a terminal row."

The scalar sampling chain factorizes the digit characters `e(ϑ z_+(R(y)/c))` of its
copies into lower factors, upper words and terminal digits. Here every copy `(i, j)` (group `i`,
copy `j`, argument `R_ij(z)`) carries an arbitrary *window system* (`CFCmSSys`):

* `Fl i j`: the lower value (a function of the argument, as in `c:pisot-local`);
* `up i k j`: a function of the word of the upper window `r = H + 1 + k` (places
  `[(H+k)W, (H+1+k)W)`, high first), used for `r ≤ J_t`;
* `Tm i j`: the terminal factor (a function of the argument which only depends on the digits at
  the places `≥ J_t W`, `CFCmSSys.TermOK`).

* `cfcmSAct`: the actual summand `e(∑_i ±Q₀(m_i z)) ∏ Fl ∏ up(actual words) ∏ Tm`;
* `cfcmSGt`: its grid version (upper words replaced by the grid readings `read`);
* `cfcmS_Gt_factor`: on translates with unchanged terminal factors, `G̃` is the terminal constant
  times the integrand of the original mean (as `csmp4_Gt_factor`);
* `cfcmS_Gt_eq_act`: on good grid cells `G̃` is the actual summand (as `csmp4_Gt_eq_act`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- A window system: lower values, upper word functions and terminal factors of the copies. -/
structure CFCmSSys (sh : CSampLocalShape β) where
  Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ
  up : Fin sh.ng → ℕ → Fin sh.nS → List ℕ → ℂ
  Tm : Fin sh.ng → Fin sh.nS → ℝ → ℂ

/-- All factors of a window system are bounded by one. -/
def CFCmSSys.Bounded {sh : CSampLocalShape β} (S : CFCmSSys sh) : Prop :=
  (∀ i j x, ‖S.Fl i j x‖ ≤ 1) ∧ (∀ i k j w, ‖S.up i k j w‖ ≤ 1) ∧ ∀ i j x, ‖S.Tm i j x‖ ≤ 1

/-- The terminal factors of the arguments `V i j z`, `z ≥ z₀`, only depend on the digits at
the places `≥ h`. -/
def CFCmSSys.TermOK {sh : CSampLocalShape β} (S : CFCmSSys sh) (c : ℝ)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (z₀ : ℝ) (h : ℕ) : Prop :=
  ∀ i j (z z' : ℤ), z₀ ≤ (z : ℝ) → z ≤ z' →
    (∀ l, h ≤ l → digitAt β (V i j (z' : ℝ) / c) l = digitAt β (V i j (z : ℝ) / c) l) →
    S.Tm i j (V i j (z' : ℝ)) = S.Tm i j (V i j (z : ℝ))

/-- The upper factor of the label `b = (i, k)` at copy `j` with the actual window word. -/
def cfcmSUpAct (c : Fld β) {sh : CSampLocalShape β} (ε N : ℝ) (S : CFCmSSys sh) (Jt : ℕ)
    (b : Fin sh.ng × Fin (clocUpperCount sh ε N)) (j : Fin sh.nS) (x : ℝ) : ℂ :=
  if csampH β ε N + 1 + (b.2 : ℕ) ≤ Jt then
    S.up b.1 b.2 j (clocWord β (x / (c : ℝ)) ((csampH β ε N + 1 + b.2) * csampW β ε N)
      (csampW β ε N))
  else 1

/-- The upper grid function of the label `b` at copy `j`: the upper word function at the grid
reading. -/
def cfcmSUpF {sh : CSampLocalShape β} (ε N : ℝ) (S : CFCmSSys sh) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt : ℕ)
    (b : Fin sh.ng × Fin (clocUpperCount sh ε N)) (j : Fin sh.nS) (p : Fin (dimP β) → ℝ) : ℂ :=
  if csampH β ε N + 1 + (b.2 : ℕ) ≤ Jt then S.up b.1 b.2 j (read (csmp4GridIdx R hR p)) else 1

/-- The actual summand of a window system. -/
def cfcmSAct (c : Fld β) {sh : CSampLocalShape β} (ε N : ℝ) (S : CFCmSSys sh)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (Jt : ℕ)
    (z : ℝ) : ℂ :=
  e (∑ i, ccharSign i * Q₀.eval (mm i * z)) *
    (∏ i, ∏ j, S.Fl i j (V i j z)) *
    (∏ b : Fin sh.ng × Fin (clocUpperCount sh ε N), ∏ j,
      cfcmSUpAct c ε N S Jt b j (V b.1 j z)) *
    (∏ i, ∏ j, S.Tm i j (V i j z))

/-- The grid version of the summand of a window system. -/
def cfcmSGt (c : Fld β) {sh : CSampLocalShape β} (ε N : ℝ) (S : CFCmSSys sh)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ}
    (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt : ℕ) (z : ℝ) : ℂ :=
  e (∑ i, ccharSign i * Q₀.eval (mm i * z)) *
    (∏ i, ∏ j, S.Fl i j (V i j z)) *
    (∏ b : Fin sh.ng × Fin (clocUpperCount sh ε N), ∏ j,
      cfcmSUpF ε N S hR read Jt b j (fun m => V b.1 j z * clocUpperV c ε N b m)) *
    (∏ i, ∏ j, S.Tm i j (V i j z))

/-- The terminal constant of a window system at `y`. -/
def cfcmSTermC {sh : CSampLocalShape β} (S : CFCmSSys sh) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ)
    (y : ℝ) : ℂ :=
  ∏ i, ∏ j, S.Tm i j (V i j y)

theorem cfcmS_prod_le {ι : Type} [Fintype ι] (F : ι → ℂ) (hF : ∀ a, ‖F a‖ ≤ 1) :
    ‖∏ a, F a‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hF a

theorem cfcmS_upF_grid {sh : CSampLocalShape β} (ε N : ℝ) (S : CFCmSSys sh) {R : ℕ}
    (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt : ℕ)
    (b : Fin sh.ng × Fin (clocUpperCount sh ε N)) (j : Fin sh.nS) :
    CUpGridFunction (dimP β) R (cfcmSUpF ε N S hR read Jt b j) :=
  csmp4_gridFun R hR (fun g => g)
    (fun g => if csampH β ε N + 1 + (b.2 : ℕ) ≤ Jt then S.up b.1 b.2 j (read g) else 1)

theorem cfcmS_upF_norm {sh : CSampLocalShape β} (ε N : ℝ) (S : CFCmSSys sh) (hS : S.Bounded)
    {R : ℕ} (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt : ℕ)
    (b : Fin sh.ng × Fin (clocUpperCount sh ε N)) (j : Fin sh.nS) (p : Fin (dimP β) → ℝ) :
    ‖cfcmSUpF ε N S hR read Jt b j p‖ ≤ 1 := by
  unfold cfcmSUpF; split_ifs
  · exact hS.2.1 _ _ _ _
  · simp

theorem cfcmS_termC_norm {sh : CSampLocalShape β} (S : CFCmSSys sh) (hS : S.Bounded)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (y : ℝ) : ‖cfcmSTermC S V y‖ ≤ 1 :=
  cfcmS_prod_le _ fun i => cfcmS_prod_le _ fun j => hS.2.2 i j _

theorem cfcmS_act_norm (c : Fld β) {sh : CSampLocalShape β} (ε N : ℝ) (S : CFCmSSys sh)
    (hS : S.Bounded) (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (Jt : ℕ) (z : ℝ) :
    ‖cfcmSAct c ε N S Q₀ mm V Jt z‖ ≤ 1 := by
  unfold cfcmSAct
  have a2 := cfcmS_prod_le _ fun i => cfcmS_prod_le _ fun j => hS.1 i j (V i j z)
  have a3 := cfcmS_prod_le (ι := Fin sh.ng × Fin (clocUpperCount sh ε N)) _ fun b =>
    cfcmS_prod_le _ fun j => (show ‖cfcmSUpAct c ε N S Jt b j (V b.1 j z)‖ ≤ 1 by
      unfold cfcmSUpAct; split_ifs
      · exact hS.2.1 _ _ _ _
      · simp)
  have a4 := cfcmS_prod_le _ fun i => cfcmS_prod_le _ fun j => hS.2.2 i j (V i j z)
  rw [norm_mul, norm_mul, norm_mul, norm_e, one_mul]
  have := mul_le_mul (mul_le_mul a2 a3 (norm_nonneg _) zero_le_one) a4 (norm_nonneg _)
    (by norm_num)
  linarith

theorem cfcmS_Gt_norm (c : Fld β) {sh : CSampLocalShape β} (ε N : ℝ) (S : CFCmSSys sh)
    (hS : S.Bounded) (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt : ℕ) (z : ℝ) :
    ‖cfcmSGt c ε N S Q₀ mm V hR read Jt z‖ ≤ 1 := by
  unfold cfcmSGt
  have a2 := cfcmS_prod_le _ fun i => cfcmS_prod_le _ fun j => hS.1 i j (V i j z)
  have a3 := cfcmS_prod_le (ι := Fin sh.ng × Fin (clocUpperCount sh ε N)) _ fun b =>
    cfcmS_prod_le _ fun j => cfcmS_upF_norm ε N S hS hR read Jt b j
      (fun m => V b.1 j z * clocUpperV c ε N b m)
  have a4 := cfcmS_prod_le _ fun i => cfcmS_prod_le _ fun j => hS.2.2 i j (V i j z)
  rw [norm_mul, norm_mul, norm_mul, norm_e, one_mul]
  have := mul_le_mul (mul_le_mul a2 a3 (norm_nonneg _) zero_le_one) a4 (norm_nonneg _)
    (by norm_num)
  linarith

/-- Paper: c:arithmetic-sampling for a window system. On a translate `y + w`,
`w = x + d_st t`, with the terminal factors of `y`, the grid version is the terminal constant
times the integrand of the original mean of the datum with polynomials `P i j`
(`P_ij(w) = R_ij(y + w)`) and twist `tw`. -/
theorem cfcmS_Gt_factor (c : Fld β) {sh : CSampLocalShape β} (ε N : ℝ) (S : CFCmSSys sh)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ}
    (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt : ℕ)
    (P : Fin sh.ng → Fin sh.nS → Polynomial ℝ) (y : ℝ) (dst : ℕ)
    (tw : MvPolynomial (Fin 2) ℝ) (x t : ℤ)
    (hV : ∀ i j, V i j (y + ((x : ℝ) + dst * t)) = (P i j).eval ((x : ℝ) + dst * t))
    (htw : MvPolynomial.eval ![(x : ℝ), (t : ℝ)] tw =
      ∑ i, ccharSign i * Q₀.eval (mm i * (y + ((x : ℝ) + dst * t))))
    (hterm : ∀ i j, S.Tm i j (V i j (y + ((x : ℝ) + dst * t))) = S.Tm i j (V i j y)) :
    cfcmSGt c ε N S Q₀ mm V hR read Jt (y + ((x : ℝ) + dst * t)) =
      cfcmSTermC S V y *
        csmp4Integrand (ι := Fin sh.ng × Fin (clocUpperCount sh ε N)) dst tw P Prod.fst
          (clocUpperV c ε N) (cfcmSUpF ε N S hR read Jt) S.Fl x t := by
  unfold cfcmSGt cfcmSTermC csmp4Integrand
  simp only [hterm]
  simp only [hV, ← htw]
  ring

/-- Paper: c:arithmetic-sampling for a window system. On good grid cells the grid version of
the summand is the actual summand (the grid readings are the actual upper words,
`c:window-reading`). -/
theorem cfcmS_Gt_eq_act (hcode : CTorCodeStatement β) (c : Fld β) {sh : CSampLocalShape β}
    (ε N : ℝ) (S : CFCmSSys sh) (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * csampW β ε N),
      κ.word.drop (csampW β ε N) = read g)
    (Jt : ℕ) (z : ℝ) (hpos : ∀ i j, 0 ≤ V i j z / (c : ℝ))
    (hgood : ∀ i j (k : Fin (clocUpperCount sh ε N)), csampH β ε N + 1 + (k : ℕ) ≤ Jt →
      csmp4GridIdx R hR (physPoint β (-((V i j z / (c : ℝ)) / β ^ (clocUpperB (β := β) ε N k))))
        ∉ bad) :
    cfcmSGt c ε N S Q₀ mm V hR read Jt z = cfcmSAct c ε N S Q₀ mm V Jt z := by
  unfold cfcmSGt cfcmSAct
  congr 2
  refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun j _ => ?_
  unfold cfcmSUpF cfcmSUpAct
  split_ifs with hk
  · have hpt : (fun m => V b.1 j z * clocUpperV c ε N b m) =
        physPoint β (-((V b.1 j z / (c : ℝ)) / β ^ (clocUpperB (β := β) ε N b.2))) := by
      unfold clocUpperV
      exact csmp4_upperV_mul (c : ℝ) _ _
    rw [hpt, csmp4_read_eq hcode hR read bad hread (hpos b.1 j)
      (by unfold clocUpperB; nlinarith) (hgood b.1 j b.2 hk)]
    congr 2
    unfold clocUpperB
    rw [show (csampH β ε N + 1 + (b.2 : ℕ) + 1) * csampW β ε N - csampW β ε N =
      (csampH β ε N + 1 + b.2) * csampW β ε N by
      rw [add_mul _ 1 (csampW β ε N), one_mul, Nat.add_sub_cancel]]
  · rfl

end GelfondSarnak.PisotNumeration
