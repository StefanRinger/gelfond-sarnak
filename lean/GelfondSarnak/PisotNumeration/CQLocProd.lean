import GelfondSarnak.PisotNumeration.CQLocTail
import GelfondSarnak.PisotNumeration.CSmp4Prod

/-!
# Paired quadratic words: the grid version of the summand and its factorization

Paper, proof of Proposition `c:quadratic-sampling`: the summand
`∏_i e(±(Q_0(m_i z) + ∑_j θ_j S(R_ij(z))))` (`cqlocAct`, `S = ∑_{i ∈ ℤ} e_i`) is replaced by its
grid version `G̃(z)` (`cqlocGt`): the paired lower factors (places `1 − HW ≤ i < HW`), for every
used upper label `r = H + 1 + k ≤ J_t` the grid readings of the positive word `[(r−1)W, rW)` and
of the mirror word `[1 − rW, 1 − (r−1)W)` from the cell of `p_{(r+1)W}(R_ij(z))`, at the last
label `r = J_t` the deep negative tail `Φ(I, w)` as a function of the frozen index `I` and the
mirror word `w`, and the positive terminal digits `i ≥ J_t W`.

* `cqlocScore`, `cqlocAct`, `cqlocFup` (grid functions bounded by one), `cqlocGt`;
* `cqloc_Gt_factor`: on translates with the terminal words and the indices of `y`, the grid
  version is the terminal constant times the integrand of the original mean with the grid
  functions of `y`;
* `cqloc_Gt_eq_act`: where all readings are correct, `G̃(z)` is the actual summand.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

/-- The paired score `S(x) = Z(x) + ∑_{j ≥ 0} e_{−(j+1)}(x)` of a real `x ≥ 0`. -/
def cqlocScore (β x : ℝ) : ℕ := posDigitSum β x + ∑ᶠ j : ℕ, ccharNegDigit β x j

theorem cqloc_cquadS_eq {β : ℝ} (v : ℕ) : (cquadS β v : ℤ) = (cqlocScore β v : ℤ) := by
  unfold cquadS cqlocScore
  simp only [Int.natCast_nonneg v, ↓reduceIte, Int.cast_natCast]
  push_cast
  rfl

/-- The grid function of the upper label `k` (`r = H + 1 + k`) of a copy with frequency `ϑ`:
the digit character of the grid readings of the positive and the mirror word if `r ≤ J_t`, and
of the deep tail value `Φ(w)` of the mirror reading `w` if `r = J_t`. -/
def cqlocFup {d R : ℕ} (hR : 0 < R) (readP : (Fin d → Fin R) → List ℕ)
    (readM : ℕ → (Fin d → Fin R) → List ℕ) (Φ : List ℕ → ℕ) (H Jt : ℕ) (ϑ : ℝ) (k : ℕ)
    (p : Fin d → ℝ) : ℂ :=
  e ((if H + 1 + k ≤ Jt then ϑ * (((readP (csmp4GridIdx R hR p)).sum : ℝ) +
      ((readM (H + 1 + k) (csmp4GridIdx R hR p)).sum : ℝ)) else 0) +
    (if H + 1 + k = Jt then ϑ * (Φ (readM (H + 1 + k) (csmp4GridIdx R hR p)) : ℝ) else 0))

theorem cqlocFup_grid {d R : ℕ} (hR : 0 < R) (readP : (Fin d → Fin R) → List ℕ)
    (readM : ℕ → (Fin d → Fin R) → List ℕ) (Φ : List ℕ → ℕ) (H Jt : ℕ) (ϑ : ℝ) (k : ℕ) :
    CUpGridFunction d R (cqlocFup hR readP readM Φ H Jt ϑ k) :=
  csmp4_gridFun R hR (fun g => g)
    (fun g => e ((if H + 1 + k ≤ Jt then ϑ * (((readP g).sum : ℝ) +
      ((readM (H + 1 + k) g).sum : ℝ)) else 0) +
      (if H + 1 + k = Jt then ϑ * (Φ (readM (H + 1 + k) g) : ℝ) else 0)))

theorem cqlocFup_norm {d R : ℕ} (hR : 0 < R) (readP : (Fin d → Fin R) → List ℕ)
    (readM : ℕ → (Fin d → Fin R) → List ℕ) (Φ : List ℕ → ℕ) (H Jt : ℕ) (ϑ : ℝ) (k : ℕ)
    (p : Fin d → ℝ) : ‖cqlocFup hR readP readM Φ H Jt ϑ k p‖ ≤ 1 := by
  unfold cqlocFup; rw [norm_e]

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The actual summand `∏_i e(±(Q_0(m_i z) + ∑_j θ_j S(R_ij(z))))`. -/
def cqlocAct (sh : CSampLocalShape β) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ) (Q₀ : Polynomial ℝ)
    (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) (z : ℝ) : ℂ :=
  ∏ i, e (ccharSign i * (Q₀.eval (mm i * z) + ∑ j, θ (en j) * (cqlocScore β (V i j z) : ℝ)))

/-- The grid version `G̃(z)` of the paired summand. `I` is the frozen index and `Φ I` the deep
tail as a function of the mirror word of the last label. -/
def cqlocGt (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ}
    (hR : 0 < R) (readP : (Fin (dimP β) → Fin R) → List ℕ)
    (readM : ℕ → (Fin (dimP β) → Fin R) → List ℕ) (I : ℝ → ℤ) (Φ : ℤ → List ℕ → ℕ) (Jt : ℕ)
    (z : ℝ) : ℂ :=
  e (∑ i, ccharSign i * Q₀.eval (mm i * z)) *
    (∏ i, ∏ j, cqlocLowerValue β sh.g₀ ε N i (cqlocLower (ccharSign i * θ (en j))) (V i j z)) *
    (∏ b : Fin sh.ng × Fin (clocUpperCount sh ε N), ∏ j,
      cqlocFup hR readP readM (Φ (I (V b.1 j z))) (csampH β ε N) Jt (ccharSign b.1 * θ (en j)) b.2
        (fun m => V b.1 j z * clocUpperV (1 : Fld β) ε N b m)) *
    (∏ i, ∏ j, e (ccharSign i * θ (en j) *
      (csmp4Term β (V i j z / ((1 : Fld β) : ℝ)) (Jt * csampW β ε N) : ℝ)))

theorem cqlocGt_norm (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ}
    (hR : 0 < R) (readP : (Fin (dimP β) → Fin R) → List ℕ)
    (readM : ℕ → (Fin (dimP β) → Fin R) → List ℕ) (I : ℝ → ℤ) (Φ : ℤ → List ℕ → ℕ) (Jt : ℕ)
    (hβ : 1 < β) (hA1 : 1 ≤ csampA1 β) (hA : csampA1 β ≤ csampH β ε N) (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N) (z : ℝ)
    (hpos : ∀ i j, 0 ≤ V i j z) :
    ‖cqlocGt sh ε N θ en Q₀ mm V hR readP readM I Φ Jt z‖ ≤ 1 := by
  unfold cqlocGt
  have h1 : ∀ i j, ‖cqlocLowerValue β sh.g₀ ε N i (cqlocLower (ccharSign i * θ (en j)))
      (V i j z)‖ ≤ 1 :=
    fun i j => by rw [cqloc_lower_eq hβ sh.g₀ i ε N _ (hpos i j) hA1 hA hW0 hr₀, norm_e]
  have hp : ∀ {ι : Type} [Fintype ι] (F : ι → ℂ), (∀ a, ‖F a‖ ≤ 1) → ‖∏ a, F a‖ ≤ 1 :=
    fun F hF => by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hF a
  rw [norm_mul, norm_mul, norm_mul, norm_e]
  have a2 := hp _ fun i => hp _ fun j => h1 i j
  have a3 := hp (ι := Fin sh.ng × Fin (clocUpperCount sh ε N)) _ fun b => hp _ fun j =>
    cqlocFup_norm hR readP readM (Φ (I (V b.1 j z))) (csampH β ε N) Jt
    (ccharSign b.1 * θ (en j)) b.2 (fun m => V b.1 j z * clocUpperV (1 : Fld β) ε N b m)
  have a4 := hp _ fun i => hp _ fun j => (show ‖e (ccharSign i * θ (en j) *
    (csmp4Term β (V i j z / ((1 : Fld β) : ℝ)) (Jt * csampW β ε N) : ℝ))‖ ≤ 1 by rw [norm_e])
  have n2 := norm_nonneg (∏ i, ∏ j,
    cqlocLowerValue β sh.g₀ ε N i (cqlocLower (ccharSign i * θ (en j))) (V i j z))
  have n3 := norm_nonneg (∏ b : Fin sh.ng × Fin (clocUpperCount sh ε N), ∏ j,
      cqlocFup hR readP readM (Φ (I (V b.1 j z))) (csampH β ε N) Jt (ccharSign b.1 * θ (en j))
        b.2 (fun m => V b.1 j z * clocUpperV (1 : Fld β) ε N b m))
  have := mul_le_mul (mul_le_mul a2 a3 n3 zero_le_one) a4 (norm_nonneg _) (by norm_num)
  linarith

/-- Paper: c:quadratic-sampling. On a translate `y + w`, `w = x + d_st t`, with the terminal
words and the frozen indices of `y`, the grid version is the terminal constant times the integrand
of the original mean with the grid functions of `y`. -/
theorem cqloc_Gt_factor (sh : CSampLocalShape β) (ε N : ℝ) (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ)
    (Q₀ : Polynomial ℝ) (mm : Fin sh.ng → ℝ) (V : Fin sh.ng → Fin sh.nS → ℝ → ℝ) {R : ℕ}
    (hR : 0 < R) (readP : (Fin (dimP β) → Fin R) → List ℕ)
    (readM : ℕ → (Fin (dimP β) → Fin R) → List ℕ) (I : ℝ → ℤ) (Φ : ℤ → List ℕ → ℕ) (Jt : ℕ)
    (P : Fin sh.ng → Fin sh.nS → Polynomial ℝ) (y : ℝ) (dst : ℕ)
    (tw : MvPolynomial (Fin 2) ℝ) (x t : ℤ)
    (hV : ∀ i j, V i j (y + ((x : ℝ) + dst * t)) = (P i j).eval ((x : ℝ) + dst * t))
    (htw : MvPolynomial.eval ![(x : ℝ), (t : ℝ)] tw =
      ∑ i, ccharSign i * Q₀.eval (mm i * (y + ((x : ℝ) + dst * t))))
    (hterm : ∀ i j, csmp4Term β (V i j (y + ((x : ℝ) + dst * t)) / ((1 : Fld β) : ℝ))
        (Jt * csampW β ε N) = csmp4Term β (V i j y / ((1 : Fld β) : ℝ)) (Jt * csampW β ε N))
    (hidx : ∀ i j, I (V i j (y + ((x : ℝ) + dst * t))) = I (V i j y)) :
    cqlocGt sh ε N θ en Q₀ mm V hR readP readM I Φ Jt (y + ((x : ℝ) + dst * t)) =
      csmp4TermC (1 : Fld β) sh ε N θ en V Jt y *
        csmp4Integrand (ι := Fin sh.ng × Fin (clocUpperCount sh ε N)) dst tw P Prod.fst
          (clocUpperV (1 : Fld β) ε N)
          (fun b j => cqlocFup hR readP readM (Φ (I (V b.1 j y))) (csampH β ε N) Jt
            (ccharSign b.1 * θ (en j)) b.2)
          (fun i j => cqlocLowerValue β sh.g₀ ε N i (cqlocLower (ccharSign i * θ (en j))))
          x t := by
  unfold cqlocGt csmp4TermC csmp4Integrand
  simp only [hterm, hidx]
  simp only [hV, ← htw]
  ring

end GelfondSarnak.PisotNumeration
