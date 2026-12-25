import GelfondSarnak.PisotNumeration.CSmp4Grid
import GelfondSarnak.PisotNumeration.CSmp4Term
import GelfondSarnak.PisotNumeration.CSmp4Twist

/-!
# The grid version of the summand and its factorization

Paper, proof of Proposition `c:arithmetic-sampling`: the summand
`∏_i e(±(Q_0(m_i y) + ∑_j θ_j z_+(R_ij(y)/c)))` is, outside the bad grid cells, the product
of the twist, the lower factors (central block and lower windows), the grid readings of the
upper words `H < r ≤ J_t` (read at `p_{(r+1)W}`) and the terminal digit characters (places
`≥ J_t W`).

* `csmp4Fup`: the grid function of one upper label (the reading if `H + 1 + k ≤ J_t`, else 1);
* `csmp4Gt`: the grid version `G̃` of the summand;
* `csmp4_Gt_factor`: on translates `y + w` with unchanged terminal words, `G̃(y + w)` is the
  terminal constant times the integrand of the original mean (`csmp4Integrand`);
* `csmp4_Gt_eq_act`: on good grid cells, `G̃` is the actual summand.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

/-- The grid function of the upper label `k`: the digit character of the grid reading if the
label `r = H + 1 + k` is used (`r ≤ J_t`), and `1` otherwise. -/
def csmp4Fup {d R : ℕ} (hR : 0 < R) (read : (Fin d → Fin R) → List ℕ) (H Jt : ℕ) (ϑ : ℝ)
    (k : ℕ) (p : Fin d → ℝ) : ℂ :=
  e (if H + 1 + k ≤ Jt then ϑ * ((read (csmp4GridIdx R hR p)).sum : ℝ) else 0)

theorem csmp4Fup_grid {d R : ℕ} (hR : 0 < R) (read : (Fin d → Fin R) → List ℕ) (H Jt : ℕ)
    (ϑ : ℝ) (k : ℕ) : CUpGridFunction d R (csmp4Fup hR read H Jt ϑ k) :=
  csmp4_gridFun R hR (fun g => g)
    (fun g => e (if H + 1 + k ≤ Jt then ϑ * ((read g).sum : ℝ) else 0))

theorem csmp4Fup_norm {d R : ℕ} (hR : 0 < R) (read : (Fin d → Fin R) → List ℕ) (H Jt : ℕ)
    (ϑ : ℝ) (k : ℕ) (p : Fin d → ℝ) : ‖csmp4Fup hR read H Jt ϑ k p‖ ≤ 1 := by
  unfold csmp4Fup; rw [norm_e]

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The grid version `G̃(z)` of the summand: twist, lower factors, grid readings of the upper
words, terminal digit characters. `V i j z` is the argument `R_ij(z)` of copy `j` of group `i`. -/
def csmp4Gt (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ}
    (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt : ℕ) (z : ℝ) : ℂ :=
  e (∑ i, ccharSign i * Q₀.eval (mm i * z)) *
    (∏ i, ∏ j, ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i (V i j z)) *
    (∏ b : Fin sh.ng × Fin (clocUpperCount sh ε N), ∏ j,
      csmp4Fup hR read (csampH β ε N) Jt (ccharSign b.1 * θ (en j)) b.2
        (fun m => V b.1 j z * clocUpperV c ε N b m)) *
    (∏ i, ∏ j, e (ccharSign i * θ (en j) *
      (csmp4Term β (V i j z / (c : ℝ)) (Jt * csampW β ε N) : ℝ)))

/-- The terminal constant of the datum at `y`. -/
def csmp4TermC (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (Jt : ℕ) (y : ℝ) : ℂ :=
  ∏ i, ∏ j, e (ccharSign i * θ (en j) *
    (csmp4Term β (V i j y / (c : ℝ)) (Jt * csampW β ε N) : ℝ))

theorem csmp4TermC_norm (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ)
    (en : Fin sh.nS → ℕ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (Jt : ℕ) (y : ℝ) :
    ‖csmp4TermC c sh ε N θ en V Jt y‖ ≤ 1 := by
  unfold csmp4TermC
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by rw [norm_e]

theorem csmp4Gt_norm (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ)
    (en : Fin sh.nS → ℕ) (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt : ℕ) (hA : csampA1 β ≤ csampH β ε N)
    (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N) (z : ℝ) :
    ‖csmp4Gt c sh ε N θ en Q₀ mm V hR read Jt z‖ ≤ 1 := by
  unfold csmp4Gt
  have h1 : ∀ i j, ‖ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i (V i j z)‖ ≤ 1 :=
    fun i j => by rw [csmp4_lower_eq c sh ε N _ i _ hA hW0 hr₀, norm_e]
  have hp : ∀ {ι : Type} [Fintype ι] (F : ι → ℂ), (∀ a, ‖F a‖ ≤ 1) → ‖∏ a, F a‖ ≤ 1 :=
    fun F hF => by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hF a
  rw [norm_mul, norm_mul, norm_mul, norm_e]
  have a2 := hp _ fun i => hp _ fun j => h1 i j
  have a3 := hp (ι := Fin sh.ng × Fin (clocUpperCount sh ε N)) _ fun b => hp _ fun j =>
    csmp4Fup_norm hR read (csampH β ε N) Jt
    (ccharSign b.1 * θ (en j)) b.2 (fun m => V b.1 j z * clocUpperV c ε N b m)
  have a4 := hp _ fun i => hp _ fun j => (show ‖e (ccharSign i * θ (en j) *
    (csmp4Term β (V i j z / (c : ℝ)) (Jt * csampW β ε N) : ℝ))‖ ≤ 1 by rw [norm_e])
  have n2 := norm_nonneg (∏ i, ∏ j, ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i (V i j z))
  have n3 := norm_nonneg (∏ b : Fin sh.ng × Fin (clocUpperCount sh ε N), ∏ j,
      csmp4Fup hR read (csampH β ε N) Jt (ccharSign b.1 * θ (en j)) b.2
        (fun m => V b.1 j z * clocUpperV c ε N b m))
  have := mul_le_mul (mul_le_mul a2 a3 n3 zero_le_one) a4 (norm_nonneg _) (by norm_num)
  linarith

/-- Paper: c:arithmetic-sampling. On a translate `y + w`, `w = x + d_st t`, with the terminal
words of `y`, the grid version is the terminal constant times the integrand of the original
mean of the datum with polynomials `P i j` (`P_ij(w) = R_ij(y + w)`) and twist `tw`. -/
theorem csmp4_Gt_factor (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ)
    (en : Fin sh.nS → ℕ) (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ)
    (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (Jt : ℕ)
    (P : Fin sh.ng → Fin sh.nS → Polynomial ℝ) (y : ℝ) (dst : ℕ)
    (tw : MvPolynomial (Fin 2) ℝ) (x t : ℤ)
    (hV : ∀ i j, V i j (y + ((x : ℝ) + dst * t)) = (P i j).eval ((x : ℝ) + dst * t))
    (htw : MvPolynomial.eval ![(x : ℝ), (t : ℝ)] tw =
      ∑ i, ccharSign i * Q₀.eval (mm i * (y + ((x : ℝ) + dst * t))))
    (hterm : ∀ i j, csmp4Term β (V i j (y + ((x : ℝ) + dst * t)) / (c : ℝ))
        (Jt * csampW β ε N) = csmp4Term β (V i j y / (c : ℝ)) (Jt * csampW β ε N)) :
    csmp4Gt c sh ε N θ en Q₀ mm V hR read Jt (y + ((x : ℝ) + dst * t)) =
      csmp4TermC c sh ε N θ en V Jt y *
        csmp4Integrand (ι := Fin sh.ng × Fin (clocUpperCount sh ε N)) dst tw P Prod.fst
          (clocUpperV c ε N)
          (fun b j => csmp4Fup hR read (csampH β ε N) Jt (ccharSign b.1 * θ (en j)) b.2)
          (fun i j => ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i) x t := by
  unfold csmp4Gt csmp4TermC csmp4Integrand
  simp only [hterm]
  simp only [hV, ← htw]
  ring

/-- The actual summand `∏_i e(±(Q_0(m_i z) + ∑_j θ_j z_+(R_ij(z)/c)))`. -/
def csmp4Act (c : Fld β) (sh : CSampLocalShape β) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (z : ℝ) : ℂ :=
  ∏ i, e (ccharSign i * (Q₀.eval (mm i * z) +
    ∑ j, θ (en j) * (posDigitSum β (V i j z / (c : ℝ)) : ℝ)))

theorem csmp4_e_prod_prod {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    ∏ i, ∏ j, e (f i j) = e (∑ i, ∑ j, f i j) := by
  rw [e_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [e_sum]

/-- Paper: c:arithmetic-sampling. On good grid cells the grid version of the summand is the
actual summand: the central block, the lower windows, the grid readings of the upper words and
the terminal digits recompose the positive digit sum. -/
theorem csmp4_Gt_eq_act (hβ : 1 < β) (hcode : CTorCodeStatement β) (c : Fld β)
    (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ) (Q₀ : Polynomial ℝ)
    (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * csampW β ε N),
      κ.word.drop (csampW β ε N) = read g)
    (Jt : ℕ) (hA : csampA1 β ≤ csampH β ε N) (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N)
    (hHJ : csampH β ε N ≤ Jt) (hJ : Jt ≤ csampH β ε N + clocUpperCount sh ε N) (z : ℝ)
    (hpos : ∀ i j, 0 ≤ V i j z / (c : ℝ))
    (hgood : ∀ i j (k : Fin (clocUpperCount sh ε N)), csampH β ε N + 1 + (k : ℕ) ≤ Jt →
      csmp4GridIdx R hR (physPoint β (-((V i j z / (c : ℝ)) / β ^ (clocUpperB (β := β) ε N k))))
        ∉ bad) :
    csmp4Gt c sh ε N θ en Q₀ mm V hR read Jt z = csmp4Act c sh θ en Q₀ mm V z := by
  set W := csampW β ε N with hWd
  set H := csampH β ε N with hHd
  set ϑ : Fin sh.ng → Fin sh.nS → ℝ := fun i j => ccharSign i * θ (en j) with hϑ
  set x : Fin sh.ng → Fin sh.nS → ℝ := fun i j => V i j z / (c : ℝ) with hx
  -- lower factors
  have hL : ∏ i, ∏ j, ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i (V i j z) =
      e (∑ i, ∑ j, ϑ i j * ((∑ l ∈ range (H * W), digitAt β (x i j) l : ℕ) : ℝ)) := by
    rw [← csmp4_e_prod_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    exact csmp4_lower_eq c sh ε N _ i _ hA hW0 hr₀
  -- upper factors
  have hU : ∏ b : Fin sh.ng × Fin (clocUpperCount sh ε N), ∏ j,
      csmp4Fup hR read H Jt (ccharSign b.1 * θ (en j)) b.2
        (fun m => V b.1 j z * clocUpperV c ε N b m) =
      e (∑ i, ∑ j, ϑ i j * ((∑ l ∈ Ico (H * W) (Jt * W), digitAt β (x i j) l : ℕ) : ℝ)) := by
    rw [Fintype.prod_prod_type, ← csmp4_e_prod_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold csmp4Fup
    rw [← e_sum]
    congr 1
    have hk : ∀ k : Fin (clocUpperCount sh ε N),
        (if H + 1 + (k : ℕ) ≤ Jt then ϑ i j * ((read (csmp4GridIdx R hR
          (fun m => V i j z * clocUpperV c ε N (i, k) m))).sum : ℝ) else 0) =
        (if H + 1 + (k : ℕ) ≤ Jt then
          (fun r => ϑ i j * ((clocWord β (x i j) (r * W) W).sum : ℝ)) (H + 1 + k) else 0) := by
      intro k
      split_ifs with hkJ
      · have hpt : (fun m => V i j z * clocUpperV c ε N (i, k) m) =
            physPoint β (-((x i j) / β ^ (clocUpperB (β := β) ε N k))) := by
          unfold clocUpperV
          exact csmp4_upperV_mul (c : ℝ) _ _
        rw [hpt, csmp4_read_eq hcode hR read bad hread (hpos i j)
          (by unfold clocUpperB; nlinarith) (hgood i j k hkJ)]
        congr 4
        unfold clocUpperB
        rw [← hHd, ← hWd]
        rw [show (H + 1 + (k : ℕ) + 1) * W - W = (H + 1 + k) * W by
          rw [add_mul _ 1 W, one_mul, Nat.add_sub_cancel]]
      · rfl
    rw [Finset.sum_congr rfl fun k _ => hk k,
      csmp4_upper_sum (fun r => ϑ i j * ((clocWord β (x i j) (r * W) W).sum : ℝ)) H Jt _ hJ,
      ← Finset.mul_sum, csmp4_upper_blocks (x i j) W hHJ]
  rw [show csmp4Gt c sh ε N θ en Q₀ mm V hR read Jt z =
      e (∑ i, ccharSign i * Q₀.eval (mm i * z)) *
        (∏ i, ∏ j, ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i (V i j z)) *
        (∏ b : Fin sh.ng × Fin (clocUpperCount sh ε N), ∏ j,
          csmp4Fup hR read H Jt (ccharSign b.1 * θ (en j)) b.2
            (fun m => V b.1 j z * clocUpperV c ε N b m)) *
        (∏ i, ∏ j, e (ϑ i j * (csmp4Term β (x i j) (Jt * W) : ℝ))) from rfl,
    hL, hU, csmp4_e_prod_prod, ← e_add, ← e_add, ← e_add]
  unfold csmp4Act
  rw [← e_sum]
  congr 1
  have hsplit : ∀ i j, (posDigitSum β (x i j) : ℝ) =
      ((∑ l ∈ range (H * W), digitAt β (x i j) l : ℕ) : ℝ) +
      ((∑ l ∈ Ico (H * W) (Jt * W), digitAt β (x i j) l : ℕ) : ℝ) +
      (csmp4Term β (x i j) (Jt * W) : ℝ) := by
    intro i j
    rw [csmp4_posDigitSum_split hβ (x i j) (Nat.mul_le_mul_right W hHJ)]
    push_cast
    ring
  have hrhs : ∀ i, ccharSign i * (Q₀.eval (mm i * z) +
      ∑ j, θ (en j) * (posDigitSum β (V i j z / (c : ℝ)) : ℝ)) =
      ccharSign i * Q₀.eval (mm i * z) +
        ∑ j, (ϑ i j * ((∑ l ∈ range (H * W), digitAt β (x i j) l : ℕ) : ℝ) +
          ϑ i j * ((∑ l ∈ Ico (H * W) (Jt * W), digitAt β (x i j) l : ℕ) : ℝ) +
          ϑ i j * (csmp4Term β (x i j) (Jt * W) : ℝ)) := by
    intro i
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hsplit i j
    simp only [hx] at this
    rw [this]
    simp only [hϑ]
    ring
  rw [Finset.sum_congr rfl fun i _ => hrhs i]
  simp only [Finset.sum_add_distrib]
  ring

end GelfondSarnak.PisotNumeration
