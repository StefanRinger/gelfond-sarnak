import GelfondSarnak.PisotNumeration.COstSRep
import GelfondSarnak.PisotNumeration.COstSRead
import GelfondSarnak.PisotNumeration.CSmp4Twist

/-!
# Ostrowski sampling: the grid version of the summand

Paper, proof of Proposition `c:ostrowski-sampling`: "Upper windows below `J_0` are replaced by
their grid readings at `P_{h_r}(v)`, and the bad grid cells are excluded. A high word starting
at `L = h_{J_0}` … is constant under the translations."

For the copies `R_ij(z) = P(m_i z + j) + b_j` (`costsVR`, natural value `costsVN`):

* `costsFup`: the grid function of the upper label `k` (window `r = H + 1 + k`): the digit
  character of the grid reading `costsReadSum` if `r ≤ J_t`, and `1` otherwise;
* `costsHigh`: the high part `z(v) − ∑_{l < L} d_l(v)` of the digit sum;
* `costsGt`: the grid version `G̃(z)` (twist, lower factors, grid readings, high words);
* `costs_Gt_factor`: on a translate with unchanged high words, `G̃` is the terminal constant
  times the integrand of the original mean;
* `costs_Gt_eq_act`: off the near-boundary set, `G̃(z)` equals the actual summand.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- `R_ij(z) = P(m_i z + j) + b_j`. -/
def costsVR {sh : COstLShape} (pp : COstSPoly sh) (i : Fin sh.ng) (j : Fin sh.nS) (z : ℝ) : ℝ :=
  csmp2PolyR sh.s pp.cf pp.Bp ((pp.mm i : ℝ) * z + pp.jj j) + pp.bsh (pp.jj j)

/-- The natural value of `R_ij(z)` at an integer. -/
def costsVN {sh : COstLShape} (pp : COstSPoly sh) (i : Fin sh.ng) (j : Fin sh.nS) (z : ℤ) : ℕ :=
  ⌊costsVR pp i j (z : ℝ)⌋₊

/-- The high part `z(v) − ∑_{l < L} d_l(v)` of the Ostrowski digit sum. -/
def costsHigh (a : ℕ → ℕ) (L v : ℕ) : ℝ := (z a v : ℝ) - ∑ l ∈ range L, (digit a l v : ℝ)

/-- The high part depends only on the digits at places `≥ L`. -/
theorem costs_high_eq (hb : Bounded a A) {L v v' : ℕ}
    (h : ∀ l, L ≤ l → digit a l v = digit a l v') : costsHigh a L v = costsHigh a L v' := by
  have hsplit : ∀ w : ℕ, w < q a (L + v + v' + 1) →
      costsHigh a L w = ∑ l ∈ Ico L (L + v + v' + 1), (digit a l w : ℝ) := by
    intro w hw
    unfold costsHigh
    rw [cost_z_eq hb hw, Nat.cast_sum, ← sum_range_add_sum_Ico _ (by omega : L ≤ L + v + v' + 1)]
    ring
  have hq : ∀ w, w ≤ L + v + v' → w < q a (L + v + v' + 1) := fun w hw =>
    lt_of_lt_of_le (cost_lt_q_succ hb w) (cost_q_mono hb (by omega))
  rw [hsplit v (hq v (by omega)), hsplit v' (hq v' (by omega))]
  exact sum_congr rfl fun l hl => by rw [h l (mem_Ico.mp hl).1]

section gt

variable (a) {sh : COstLShape} (pp : COstSPoly sh) (ε N : ℝ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ)
  {R : ℕ} (hR : 0 < R) (Jt : ℕ)

/-- The grid function of the upper label `k` (window `r = H + 1 + k`). -/
def costsFup (ϑ : ℝ) (k : ℕ) (p : Fin 2 → ℝ) : ℂ :=
  GelfondSarnak.e (if costlH ε + 1 + k ≤ Jt then ϑ * (costsReadSum a (costlh a ε N (costlH ε + k))
    (costlh a ε N (costlH ε + 1 + k)) R hR p : ℝ) else 0)

theorem costsFup_grid (ϑ : ℝ) (k : ℕ) : CUpGridFunction 2 R (costsFup a ε N hR Jt ϑ k) :=
  costs_read_grid _ _ R hR (fun n => GelfondSarnak.e
    (if costlH ε + 1 + k ≤ Jt then ϑ * (n : ℝ) else 0))

theorem costsFup_norm (ϑ : ℝ) (k : ℕ) (p : Fin 2 → ℝ) : ‖costsFup a ε N hR Jt ϑ k p‖ ≤ 1 := by
  unfold costsFup; rw [GelfondSarnak.norm_e]

/-- The grid version `G̃(z)` of the summand. -/
def costsGt (z : ℤ) : ℂ :=
  GelfondSarnak.e (∑ i, ccharSign i * Q₀.eval ((pp.mm i : ℝ) * z)) *
    (∏ i, ∏ j, costlLowerValue a sh.g₀ ε N i (costsLower (ccharSign i * θ (pp.jj j)))
      (costsVR pp i j z)) *
    (∏ b : Fin sh.ng × Fin (costlUpperCount sh ε), ∏ j,
      costsFup a ε N hR Jt (ccharSign b.1 * θ (pp.jj j)) b.2
        (fun m => costsVR pp b.1 j z * costlUpperV a sh ε N b m)) *
    ∏ i, ∏ j, GelfondSarnak.e (ccharSign i * θ (pp.jj j) *
      costsHigh a (costlh a ε N Jt) (costsVN pp i j z))

/-- The terminal constant of the datum at `y`. -/
def costsTermC (y : ℤ) : ℂ :=
  ∏ i, ∏ j, GelfondSarnak.e (ccharSign i * θ (pp.jj j) *
    costsHigh a (costlh a ε N Jt) (costsVN pp i j y))

/-- The actual summand `∏_i e(±(Q_0(m_i z) + ∑_j θ_j z(R_ij(z))))`. -/
def costsAct (n : ℤ) : ℂ :=
  ∏ i, GelfondSarnak.e (ccharSign i * (Q₀.eval ((pp.mm i : ℝ) * n) +
    ∑ j, θ (pp.jj j) * (z a (costsVN pp i j n) : ℝ)))

theorem costs_prod_norm_le {ι : Type} [Fintype ι] (F : ι → ℂ) (hF : ∀ i, ‖F i‖ ≤ 1) :
    ‖∏ i, F i‖ ≤ 1 := by
  rw [norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hF i

theorem costsTermC_norm (y : ℤ) : ‖costsTermC a pp ε N θ Jt y‖ ≤ 1 :=
  costs_prod_norm_le _ fun _ => costs_prod_norm_le _ fun _ => by rw [GelfondSarnak.norm_e]

theorem costsGt_norm (hmono : Monotone (costlh a ε N)) (hH : 1 ≤ costlH ε) (z : ℤ) :
    ‖costsGt a pp ε N θ Q₀ hR Jt z‖ ≤ 1 := by
  unfold costsGt
  have a2 := costs_prod_norm_le _ fun i => costs_prod_norm_le _ fun j => (show
    ‖costlLowerValue a sh.g₀ ε N i (costsLower (ccharSign i * θ (pp.jj j))) (costsVR pp i j z)‖
      ≤ 1 by rw [costs_lower_value hmono hH, eR_eq_e, GelfondSarnak.norm_e])
  have a3 := costs_prod_norm_le (ι := Fin sh.ng × Fin (costlUpperCount sh ε)) _ fun b =>
    costs_prod_norm_le _ fun j => costsFup_norm a ε N hR Jt (ccharSign b.1 * θ (pp.jj j)) b.2
      (fun m => costsVR pp b.1 j z * costlUpperV a sh ε N b m)
  have a4 := costsTermC_norm a pp ε N θ Jt z
  unfold costsTermC at a4
  rw [norm_mul, norm_mul, norm_mul, GelfondSarnak.norm_e]
  have n2 := norm_nonneg (∏ i, ∏ j, costlLowerValue a sh.g₀ ε N i
    (costsLower (ccharSign i * θ (pp.jj j))) (costsVR pp i j z))
  have n3 := norm_nonneg (∏ b : Fin sh.ng × Fin (costlUpperCount sh ε), ∏ j,
      costsFup a ε N hR Jt (ccharSign b.1 * θ (pp.jj j)) b.2
        (fun m => costsVR pp b.1 j z * costlUpperV a sh ε N b m))
  have := mul_le_mul (mul_le_mul a2 a3 n3 zero_le_one) a4 (norm_nonneg _) (by norm_num)
  linarith

/-- Paper: c:ostrowski-sampling. On a translate `y + w`, `w = x + D t`, with the high words
of `y`, the grid version is the terminal constant times the integrand of the original mean of
the datum at `y` (`P_ij(w) = R_ij(y + w)`) with twist `tw`. -/
theorem costs_Gt_factor (y : ℤ) (D : ℕ) (tw : MvPolynomial (Fin 2) ℝ) (x t : ℤ)
    (htw : MvPolynomial.eval ![(x : ℝ), (t : ℝ)] tw =
      ∑ i, ccharSign i * Q₀.eval ((pp.mm i : ℝ) * (((y + x + D * t : ℤ)) : ℝ)))
    (hterm : ∀ i j, costsHigh a (costlh a ε N Jt) (costsVN pp i j (y + x + D * t)) =
      costsHigh a (costlh a ε N Jt) (costsVN pp i j y)) :
    costsGt a pp ε N θ Q₀ hR Jt (y + x + D * t) =
      costsTermC a pp ε N θ Jt y *
        csmp4Integrand (ι := Fin sh.ng × Fin (costlUpperCount sh ε)) D tw
          (fun i j => csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
          Prod.fst (costlUpperV a sh ε N)
          (fun b j => costsFup a ε N hR Jt (ccharSign b.1 * θ (pp.jj j)) b.2)
          (fun i j => costlLowerValue a sh.g₀ ε N i (costsLower (ccharSign i * θ (pp.jj j))))
          x t := by
  have hV : ∀ i j, costsVR pp i j (((y + x + D * t : ℤ)) : ℝ) =
      (csmp2PolyX sh.s pp.cf pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y).eval
        ((x : ℝ) + D * t) := by
    intro i j
    rw [csmp2PolyX_eval]
    unfold costsVR
    push_cast
    ring_nf
  unfold costsGt costsTermC csmp4Integrand
  simp only [hterm, hV, ← htw]
  ring

end gt

end GelfondSarnak.PisotNumeration.COst
