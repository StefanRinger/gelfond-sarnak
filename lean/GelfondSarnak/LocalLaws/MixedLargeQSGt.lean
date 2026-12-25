import GelfondSarnak.LocalLaws.MixedLargeQSZDefs
import GelfondSarnak.LocalLaws.MixedLargeQSData
import GelfondSarnak.LocalLaws.MixedLargeQSPhi
import GelfondSarnak.PisotNumeration.COstSGtAct
import GelfondSarnak.PisotNumeration.CSmp4Twist

/-!
# Mixed character bounds, case Q: the grid version of the summand

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q, paragraph
"Replacements before translation": "For the ordinary systems all inputs … lie between zero and
`X^{s+1}` … Thus the windows cover every nonzero digit … The exact readout at endpoint `Q_a^u`
is `e(α_{aj} s_{q_a}(⌊Q_a{v/Q_a^u}⌋))` … For Zeckendorf stop at `J_0` and set higher readouts
equal to one, retaining the high part starting at `J_0 W` as a separate factor. … On all upper
windows through `J_0`, replace the word by one on a square grid of denominator `⌈Q^5⌉` on
`p_h(v)` … In case Q only, combine all Zeckendorf lower windows of each group into one function
of the circle coordinate `φ v` … Replace this function by its convolution with the normalized
interval of radius `N^{-A_*}`."

For one sampling polynomial `pp` (`R_i(z) = P(m_i z)`), frequencies `θ` (Zeckendorf) and `α`
(ordinary), a twist polynomial `D`, the frame `mixedQFrame` and the Zeckendorf top `J_z`:

* `mixedQFup`: the upper grid factors (exact ordinary readout `mixedsORead` at denominator `Q`,
  Zeckendorf grid reading `costsReadSum` at denominator `⌈Q^5⌉` for the windows `r ≤ J_z`, one
  above);
* `mixedQGz` (smoothed) and `mixedQGz0` (exact) lower Zeckendorf functions of `φ v`;
* `mixedQTerm`: the terminal factor (Zeckendorf high parts above `h_{J_z}`);
* `mixedQGt`: the grid version `G̃(z)` of the summand; `mixedQAct`: the actual summand;
* `mixedQ_Gt_factor`: on a translate `y + x + dt` with the high parts of `y`, `G̃` is the
  terminal constant times the integrand of the original mean of the datum at `y`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Finset

/-- `⌈Q^5⌉ > 0`. -/
theorem mixedQ_R5_pos (q : ℕ) (hq : 1 ≤ q) (ε N : ℝ) : 0 < ⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊ := by
  apply Nat.ceil_pos.mpr
  have : (1 : ℝ) ≤ mixedQRadix q ε N := by
    unfold mixedQRadix; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  positivity

section gt

variable {sh : MixedQShape} (pp : MixedQSPoly sh) (θ α : ℝ) (D : Polynomial ℝ) (Lstar ε N : ℝ)
  (Jz : ℕ)

/-- `R_i(z) = P(m_i z)`. -/
def mixedQVR (i : Fin sh.ng) (z : ℝ) : ℝ := (mixedQPoly pp.P (pp.mm i) 0).eval z

/-- The natural value of `R_i(z)` at an integer. -/
def mixedQVN (i : Fin sh.ng) (z : ℤ) : ℕ := ⌊mixedQVR pp i z⌋₊

/-- The upper grid factor of a label of the frame of case Q. -/
def mixedQFup (b : MixedQLab sh.ng (mixedQnO sh.q sh.s Lstar ε N) (mixedQnZ sh.q sh.s Lstar ε N))
    (_j : Fin 1) (p : Fin 2 → ℝ) : ℂ :=
  Sum.elim
    (fun b : Fin sh.ng × (Σ _ : Fin 1, Fin (mixedQnO sh.q sh.s Lstar ε N)) =>
      GelfondSarnak.e (ccharSign b.1 * α * (mixedsORead sh.q (mixedQRadix sh.q ε N) p : ℝ)))
    (fun b : Fin sh.ng × Fin (mixedQnZ sh.q sh.s Lstar ε N) =>
      GelfondSarnak.e (if mixedQHz sh.q sh.s ε N + 1 + (b.2 : ℕ) ≤ Jz then
        ccharSign b.1 * θ * (costsReadSum mixedZeckA
          (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + b.2))
          (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N + 1 + b.2)) ⌈(mixedQRadix sh.q ε N : ℝ) ^ 5⌉₊
          (mixedQ_R5_pos sh.q (by have := sh.q_ge; omega) ε N) p : ℝ) else 0)) b

/-- The smoothed lower Zeckendorf function of group `i` (radius `ρ`). -/
def mixedQGz (ρ : ℝ) (i : Fin sh.ng) (v : ℝ) : ℂ :=
  mixedQZSmooth (ccharSign i * θ) (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N)) ρ (mixedPhi * v)

/-- The exact lower Zeckendorf function of group `i`. -/
def mixedQGz0 (i : Fin sh.ng) (v : ℝ) : ℂ :=
  mixedQZLow (ccharSign i * θ) (mixedQZh sh.q ε N (mixedQHz sh.q sh.s ε N)) (mixedPhi * v)

/-- The terminal factor: the Zeckendorf high parts above `h_{J_z}`. -/
def mixedQTerm (z : ℤ) : ℂ :=
  ∏ i, GelfondSarnak.e (ccharSign i * θ *
    costsHigh mixedZeckA (mixedQZh sh.q ε N Jz) (mixedQVN pp i z))

/-- The grid version `G̃(z)` of the summand with lower Zeckendorf functions `Gz`. -/
def mixedQGt (Gz : Fin sh.ng → ℝ → ℂ)
    (hne : Nonempty (MixedQLab sh.ng (mixedQnO sh.q sh.s Lstar ε N) (mixedQnZ sh.q sh.s Lstar ε N)))
    (z : ℤ) : ℂ :=
  GelfondSarnak.e (∑ i, ccharSign i * D.eval ((pp.mm i : ℝ) * z)) *
    (∏ i, ∏ j : Fin 1, mixedQLower sh ε N α Gz i j (mixedQVR pp i z)) *
    (∏ b : (mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).L, ∏ j : Fin 1,
      mixedQFup θ α Lstar ε N Jz b j (fun m => mixedQVR pp
        ((mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).grp b) z *
          (mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).v b m)) *
    mixedQTerm pp θ ε N Jz z

/-- The actual summand `∏_i e(±(D(m_i z) + θ z(R_i(z)) + α s_q(R_i(z))))`. -/
def mixedQAct (z : ℤ) : ℂ :=
  ∏ i, GelfondSarnak.e (ccharSign i * (D.eval ((pp.mm i : ℝ) * z) +
    θ * (zeckSum (mixedQVN pp i z) : ℝ) + α * (digitSum sh.q (mixedQVN pp i z) : ℝ)))

theorem mixedQ_prod_norm_le {ι : Type} [Fintype ι] (F : ι → ℂ) (hF : ∀ i, ‖F i‖ ≤ 1) :
    ‖∏ i, F i‖ ≤ 1 := by
  rw [norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hF i

theorem mixedQFup_norm (b : MixedQLab sh.ng (mixedQnO sh.q sh.s Lstar ε N)
    (mixedQnZ sh.q sh.s Lstar ε N)) (j : Fin 1) (p : Fin 2 → ℝ) :
    ‖mixedQFup (sh := sh) θ α Lstar ε N Jz b j p‖ ≤ 1 := by
  unfold mixedQFup
  rcases b with b | b <;> simp [GelfondSarnak.norm_e]

/-- The lower factor of case Q is bounded by one when the Zeckendorf functions are. -/
theorem mixedQLower_norm_le' {Gz : Fin sh.ng → ℝ → ℂ} (hGz : ∀ i v, ‖Gz i v‖ ≤ 1)
    (i : Fin sh.ng) (j : Fin 1) (v : ℝ) : ‖mixedQLower sh ε N α Gz i j v‖ ≤ 1 := by
  unfold mixedQLower
  rw [norm_mul]
  have h1 := hGz i v
  have h2 : ‖∏ u ∈ Finset.Icc 1 (mixedQH1 sh.q sh.s ε N),
      digitWindow sh.q (mixedQRadix sh.q ε N) (fun d => ccharSign i * α * (d : ℝ))
        (v / (mixedQRadix sh.q ε N : ℝ) ^ u)‖ ≤ 1 := by
    rw [norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun u _ => ?_
    unfold digitWindow
    rw [norm_digitCharacter]
  calc ‖Gz i v‖ * _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem mixedQTerm_norm (z : ℤ) : ‖mixedQTerm pp θ ε N Jz z‖ ≤ 1 :=
  mixedQ_prod_norm_le _ fun _ => by rw [GelfondSarnak.norm_e]

theorem mixedQGt_norm {Gz : Fin sh.ng → ℝ → ℂ} (hGz : ∀ i v, ‖Gz i v‖ ≤ 1)
    (hne : Nonempty (MixedQLab sh.ng (mixedQnO sh.q sh.s Lstar ε N) (mixedQnZ sh.q sh.s Lstar ε N)))
    (z : ℤ) : ‖mixedQGt pp θ α D Lstar ε N Jz Gz hne z‖ ≤ 1 := by
  unfold mixedQGt
  have a1 : ‖GelfondSarnak.e (∑ i, ccharSign i * D.eval ((pp.mm i : ℝ) * z))‖ ≤ 1 := by
    rw [GelfondSarnak.norm_e]
  have a2 := mixedQ_prod_norm_le _ fun i => mixedQ_prod_norm_le _ fun j =>
    mixedQLower_norm_le' (α := α) ε N hGz i j (mixedQVR pp i z)
  have a3 := mixedQ_prod_norm_le (ι := (mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).L)
    (fun b => ∏ j : Fin 1, mixedQFup θ α Lstar ε N Jz b j (fun m => mixedQVR pp
        ((mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).grp b) z *
          (mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).v b m)) fun b =>
    mixedQ_prod_norm_le _ fun j => mixedQFup_norm θ α Lstar ε N Jz b j _
  have a4 := mixedQTerm_norm pp θ ε N Jz z
  rw [norm_mul, norm_mul, norm_mul]
  have n1 := norm_nonneg (GelfondSarnak.e (∑ i, ccharSign i * D.eval ((pp.mm i : ℝ) * z)))
  have n2 := norm_nonneg (∏ i, ∏ j : Fin 1, mixedQLower sh ε N α Gz i j (mixedQVR pp i z))
  have n3 := norm_nonneg (∏ b : (mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).L, ∏ j : Fin 1,
      mixedQFup θ α Lstar ε N Jz b j (fun m => mixedQVR pp
        ((mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).grp b) z *
          (mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).v b m))
  have := mul_le_mul (mul_le_mul (mul_le_mul a1 a2 n2 zero_le_one) a3 n3 (by positivity)) a4
    (norm_nonneg _) (by norm_num)
  linarith

/-- The upper factors are grid functions of the frame's denominators, bounded by one. -/
theorem mixedQFup_ok
    (hne : Nonempty (MixedQLab sh.ng (mixedQnO sh.q sh.s Lstar ε N) (mixedQnZ sh.q sh.s Lstar ε N))) :
    MixedUpperOK (mixedQFrame sh.ng sh.q sh.s Lstar ε N hne)
      (mixedQFup (sh := sh) θ α Lstar ε N Jz) := by
  intro b j
  refine ⟨?_, fun p => mixedQFup_norm θ α Lstar ε N Jz b j p⟩
  rcases b with b | b
  · exact mixedsORead_grid sh.q (mixedQRadix sh.q ε N) (ccharSign b.1 * α)
  · exact costs_read_grid (a := mixedZeckA) _ _ _ _ (fun n => GelfondSarnak.e
      (if mixedQHz sh.q sh.s ε N + 1 + (b.2 : ℕ) ≤ Jz then ccharSign b.1 * θ * (n : ℝ) else 0))

/-- `R_i(y + w) = P_{i0}(w)` for the datum polynomial at `y`. -/
theorem mixedQVR_shift (i : Fin sh.ng) (y : ℤ) (w : ℝ) :
    mixedQVR pp i ((y : ℝ) + w) = (mixedQPoly pp.P (pp.mm i) y).eval w := by
  unfold mixedQVR
  rw [mixedQPoly_eval, mixedQPoly_eval]
  congr 1
  push_cast
  ring

/-- Paper: `cllt:mixed-translation`. On a translate `y + x + d t` with the high parts of `y`,
the grid version is the terminal constant times the integrand of the original mean of the datum
at `y` (`P_{i0}(w) = R_i(y + w)`) with the twist `∑_i ±D(m_i(y + x + d t))`. -/
theorem mixedQ_Gt_factor (Gz : Fin sh.ng → ℝ → ℂ)
    (hne : Nonempty (MixedQLab sh.ng (mixedQnO sh.q sh.s Lstar ε N) (mixedQnZ sh.q sh.s Lstar ε N)))
    (y x t : ℤ) (d : ℕ)
    (hterm : ∀ i, costsHigh mixedZeckA (mixedQZh sh.q ε N Jz) (mixedQVN pp i (y + x + d * t)) =
      costsHigh mixedZeckA (mixedQZh sh.q ε N Jz) (mixedQVN pp i y)) :
    mixedQGt pp θ α D Lstar ε N Jz Gz hne (y + x + d * t) =
      mixedQTerm pp θ ε N Jz y *
        csmp4Integrand d (csmp4Twist D ccharSign (fun i => (pp.mm i : ℝ)) y d)
          (fun i _ => mixedQPoly pp.P (pp.mm i) y)
          (mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).grp
          (mixedQFrame sh.ng sh.q sh.s Lstar ε N hne).v
          (mixedQFup θ α Lstar ε N Jz) (mixedQLower sh ε N α Gz) x t := by
  have hV : ∀ i, mixedQVR pp i (((y + x + d * t : ℤ)) : ℝ) =
      (mixedQPoly pp.P (pp.mm i) y).eval ((x : ℝ) + d * t) := by
    intro i
    rw [← mixedQVR_shift]
    push_cast
    ring_nf
  have htw : MvPolynomial.eval ![(x : ℝ), (t : ℝ)]
      (csmp4Twist D ccharSign (fun i => (pp.mm i : ℝ)) y d) =
      ∑ i, ccharSign i * D.eval ((pp.mm i : ℝ) * (((y + x + d * t : ℤ)) : ℝ)) := by
    rw [csmp4_twist_eval]
    push_cast
    rfl
  have hT : mixedQTerm pp θ ε N Jz (y + x + d * t) = mixedQTerm pp θ ε N Jz y := by
    unfold mixedQTerm
    simp only [hterm]
  unfold mixedQGt csmp4Integrand
  rw [hT, htw]
  simp only [hV]
  ring

end gt

end GelfondSarnak.LocalLaws
