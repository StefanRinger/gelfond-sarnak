import GelfondSarnak.PisotNumeration.CQuadLift
import GelfondSarnak.PisotNumeration.CTermPoly

/-!
# The common torus of the shifted inputs (positive norm)

Paper, Appendix `pisot.tex`, proof of Theorem `c:quadratic-character` for positive norm:
"Write `ω = (B' + αB_*)/L_0` with `α = √(a² − 4)`. On classes modulo `s!L_0`, all the finitely
many inputs have a common-torus reading of dimension `s`, with fixed slopes and a fixed number of
affine cuts, independent of the offsets."

Here `L = a² − 4`. In lattice coordinates the point `p_1(v)` of an integer `v` is
`c(v) = (−v((a² − 2)β − a)/L, v(aβ − 2)/L)`, i.e. it is the point
`(−(a² − 2)ζ + aρ/L, aζ − 2ρ/L)` modulo `ℤ²` for any `ζ ≡ vβ/L (mod 1)` and `ρ ≡ v (mod L)`
(`cquad_torus_point`). For `v = P(n + j) + b_j` on a class `n ≡ u (mod s!L)`,
`ρ = v_j(u) mod L` and `ζ = {V_jβ/L} + ∑_l a_{jl}t_l` with the common-torus parameters
`t_l = {βn^{l+1}/(s!L)}` of `cTermParam` (`cquad_zeta_cong`).

* `slotRead`: the reading of `e_0` at `(ρ, ζ)`; `slotRead_eq`: it is `e_0(v)` at actual inputs;
* `slotRead_box`: the box of candidates for `|ζ| ≤ Z`;
* `classRead`, `classRead_piecewise`: the factor `e(−θe_0)` on the parameter cube is constant
  off at most `|B|(A + 7)` hyperplanes, whatever `ρ`, `ζ₀` and the slopes.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset Polynomial

namespace CQuadData

variable (q : CQuadData)

/-- `L = a² − 4`. -/
def Lq : ℕ := (q.a ^ 2 - 4).toNat

theorem Lq_facts (h : q.σ = 1) : ((q.Lq : ℕ) : ℝ) = (q.a : ℝ) ^ 2 - 4 ∧ 5 ≤ q.Lq := by
  obtain ⟨ha3, -⟩ := q.pos_range h
  have h9 : 9 ≤ q.a ^ 2 := by nlinarith
  refine ⟨?_, by unfold Lq; omega⟩
  have hnn : (0 : ℤ) ≤ q.a ^ 2 - 4 := by omega
  have e1 : ((q.Lq : ℕ) : ℤ) = q.a ^ 2 - 4 := by unfold Lq; exact Int.toNat_of_nonneg hnn
  have e2 : ((q.Lq : ℕ) : ℝ) = ((q.a ^ 2 - 4 : ℤ) : ℝ) := by exact_mod_cast e1
  rw [e2]; push_cast; ring

/-- The point `(−(a² − 2)ζ + aρ/L, aζ − 2ρ/L)` is congruent to `p_1(v)`: with
`ζ = vβ/L + N₁` and `ρ = v + LN₂` it satisfies the hypotheses of `cqRead_eq` with
`z₀ = −(a² − 2)N₁ + aN₂`, `z₁ = aN₁ − 2N₂`. -/
theorem cquad_torus_point (h : q.σ = 1) (v : ℕ) (ζ ρ : ℝ) (N₁ N₂ : ℤ)
    (hζ : ζ = v * q.β / q.Lq + N₁) (hρ : ρ = v + q.Lq * N₂) :
    (-((q.a : ℝ) ^ 2 - 2) * ζ + q.a * (ρ / q.Lq)) + ((q.a : ℝ) * ζ + -2 * (ρ / q.Lq)) * q.β =
        ((-(q.a ^ 2 - 2) * N₁ + q.a * N₂ : ℤ) : ℝ) + ((q.a * N₁ - 2 * N₂ : ℤ) : ℝ) * q.β ∧
    (-((q.a : ℝ) ^ 2 - 2) * ζ + q.a * (ρ / q.Lq)) + ((q.a : ℝ) * ζ + -2 * (ρ / q.Lq)) * q.γ =
        ((-(q.a ^ 2 - 2) * N₁ + q.a * N₂ : ℤ) : ℝ) + ((q.a * N₁ - 2 * N₂ : ℤ) : ℝ) * q.γ -
          v * q.β := by
  obtain ⟨hL, hL5⟩ := q.Lq_facts h
  have hL0 : (q.Lq : ℝ) ≠ 0 := by
    have : (5 : ℝ) ≤ q.Lq := by exact_mod_cast hL5
    linarith
  have hsq := q.sq_eq
  rw [h] at hsq
  have hg : q.γ = q.a - q.β := rfl
  subst hζ hρ
  push_cast
  constructor
  · field_simp
    rw [hL]
    linear_combination (↑v * ↑q.a) * hsq
  · field_simp
    rw [hL, hg]
    linear_combination (-(↑v * ↑q.a)) * hsq

/-- The reading of `e_0` at `(ρ, ζ)`: `cqRead` at the point `(−(a² − 2)ζ + aρ/L, aζ − 2ρ/L)`. -/
def slotRead (B : Finset (ℤ × ℤ)) (ρ ζ : ℝ) : ℕ :=
  q.cqRead B (-((q.a : ℝ) ^ 2 - 2) * ζ + q.a * (ρ / q.Lq)) ((q.a : ℝ) * ζ + -2 * (ρ / q.Lq))

/-- Paper: c:quadratic-character (positive norm). At an actual input the reading is
`e_0(v)`. -/
theorem slotRead_eq (h : q.σ = 1) (B : Finset (ℤ × ℤ)) (v : ℕ) (ζ ρ : ℝ) (N₁ N₂ : ℤ)
    (hζ : ζ = v * q.β / q.Lq + N₁) (hρ : ρ = v + q.Lq * N₂)
    (hB : ∀ p : ℤ × ℤ, q.Valid
      (q.candR (-((q.a : ℝ) ^ 2 - 2) * ζ + q.a * (ρ / q.Lq)) ((q.a : ℝ) * ζ + -2 * (ρ / q.Lq)) p)
      (q.candY (-((q.a : ℝ) ^ 2 - 2) * ζ + q.a * (ρ / q.Lq)) ((q.a : ℝ) * ζ + -2 * (ρ / q.Lq)) p) →
        p ∈ B) :
    q.slotRead B ρ ζ = digitAt q.β v 0 := by
  obtain ⟨h1, h2⟩ := q.cquad_torus_point h v ζ ρ N₁ N₂ hζ hρ
  exact q.cqRead_eq h B v _ _ _ _ h1 h2 hB

/-- The box of candidates for `|ζ| ≤ Z`, `0 ≤ ρ ≤ L`. -/
def slotBox (Z : ℝ) : Finset (ℤ × ℤ) :=
  Icc (-⌈((q.a : ℝ) ^ 2 + q.a) * Z + q.a + 2 + 2 * q.β + 3⌉)
      ⌈((q.a : ℝ) ^ 2 + q.a) * Z + q.a + 2 + 2 * q.β + 3⌉ ×ˢ
    Icc (-⌈((q.a : ℝ) ^ 2 + q.a) * Z + q.a + 2 + 2 * q.β + 3⌉)
      ⌈((q.a : ℝ) ^ 2 + q.a) * Z + q.a + 2 + 2 * q.β + 3⌉

theorem slotRead_box (h : q.σ = 1) {Z ζ ρ : ℝ} (hZ : |ζ| ≤ Z) (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ q.Lq)
    (p : ℤ × ℤ)
    (hp : q.Valid
      (q.candR (-((q.a : ℝ) ^ 2 - 2) * ζ + q.a * (ρ / q.Lq)) ((q.a : ℝ) * ζ + -2 * (ρ / q.Lq)) p)
      (q.candY (-((q.a : ℝ) ^ 2 - 2) * ζ + q.a * (ρ / q.Lq)) ((q.a : ℝ) * ζ + -2 * (ρ / q.Lq)) p)) :
    p ∈ q.slotBox Z := by
  obtain ⟨ha3, -⟩ := q.pos_range h
  have ha3' : (3 : ℝ) ≤ q.a := by exact_mod_cast ha3
  obtain ⟨hL, hL5⟩ := q.Lq_facts h
  have hL0 : (0 : ℝ) < q.Lq := by
    have : (5 : ℝ) ≤ q.Lq := by exact_mod_cast hL5
    linarith
  have hr0 : 0 ≤ ρ / q.Lq := div_nonneg hρ0 hL0.le
  have hr1 : ρ / q.Lq ≤ 1 := (div_le_one hL0).2 hρL
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hZ
  rw [abs_le] at hZ
  have hb0 : |-((q.a : ℝ) ^ 2 - 2) * ζ + q.a * (ρ / q.Lq)| ≤ ((q.a : ℝ) ^ 2 + q.a) * Z + q.a + 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hb1 : |(q.a : ℝ) * ζ + -2 * (ρ / q.Lq)| ≤ ((q.a : ℝ) ^ 2 + q.a) * Z + q.a + 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have := q.cquad_valid_box h hb0 hb1 p hp
  unfold slotBox
  convert this using 3

/-- The factor `e(−θe_0)` of one input on the parameter cube. -/
def classRead {ι : Type} [Fintype ι] (B : Finset (ℤ × ℤ)) (θ ρ ζ₀ : ℝ) (Av : ι → ℝ)
    (t : ι → ℝ) : ℂ :=
  eR (-(θ * (q.slotRead B ρ (ζ₀ + ∑ k, Av k * t k) : ℝ)))

/-- Paper: c:quadratic-character (positive norm, "a fixed number of affine cuts, independent
of the offsets"). -/
theorem classRead_piecewise (h : q.σ = 1) {ι : Type} [Fintype ι] (B : Finset (ℤ × ℤ))
    (θ ρ ζ₀ : ℝ) (Av : ι → ℝ) :
    CTermPiecewise (q.classRead B θ ρ ζ₀ Av) (B.card * (q.A + 7)) := by
  have hp := cq_piecewise_pullback (fun ζ => eR (-(θ * (q.slotRead B ρ ζ : ℝ))))
    (q.lineFam B (-((q.a : ℝ) ^ 2 - 2)) (q.a * (ρ / q.Lq)) q.a (-2 * (ρ / q.Lq)))
    (fun ζ ζ' hs => by
      rw [slotRead, slotRead, q.cqRead_line_congr h B _ _ _ _ ζ ζ' hs]) ζ₀ Av
  obtain ⟨F, hF, hF0, hFf⟩ := hp
  refine ⟨F, hF.trans ?_, hF0, hFf⟩
  exact_mod_cast q.lineFam_card B _ _ _ _

theorem classRead_norm {ι : Type} [Fintype ι] (B : Finset (ℤ × ℤ)) (θ ρ ζ₀ : ℝ) (Av : ι → ℝ)
    (t : ι → ℝ) : ‖q.classRead B θ ρ ζ₀ Av t‖ = 1 := cchar_norm_eR _

end CQuadData

/-- Paper: c:quadratic-character (positive norm). On the common torus,
`v_j(n)β/L = {V_jβ/L} + ∑_l a_{jl}{βn^{l+1}/(s!L)} + N` with `N ∈ ℤ`, `v_j(n) = P(n + j) + b`,
`V_j = P(j) + b`, `s!(P(n + j) − P(j)) = ∑_l a_{jl}n^{l+1}`. -/
theorem cquad_zeta_cong (β : ℝ) (P : Polynomial ℚ) (hPint : IntegerValued P) (j : ℕ) (b : ℤ)
    (Qj : Polynomial ℤ)
    (hQid : ∀ n : ℕ, ((P.natDegree.factorial : ℕ) : ℚ) * (P.eval ((n + j : ℕ) : ℚ) - P.eval (j : ℚ)) =
      ∑ l : Fin P.natDegree, ((Qj.coeff ((l : ℕ) + 1) : ℤ) : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1))
    (L : ℕ) (hL : 0 < L) (n : ℕ) :
    ∃ N : ℤ, ((intEval P (n + j) + b : ℤ) : ℝ) * β / L =
      Int.fract (((intEval P j + b : ℤ) : ℝ) * β / L) +
        ∑ l : Fin P.natDegree, ((Qj.coeff ((l : ℕ) + 1) : ℤ) : ℝ) *
          Int.fract (β ^ (0 + 1) * (n : ℝ) ^ ((l : ℕ) + 1) /
            ((P.natDegree.factorial * L : ℕ) : ℝ)) + N := by
  set s := P.natDegree with hs
  have hq := hQid n
  have hc1 := cterm_intEval_cast hPint (n + j)
  have hc2 := cterm_intEval_cast hPint j
  rw [← hc1, ← hc2] at hq
  have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
  push_cast at hr
  refine ⟨⌊((intEval P j + b : ℤ) : ℝ) * β / L⌋ + ∑ l : Fin s, Qj.coeff ((l : ℕ) + 1) *
    ⌊β ^ (0 + 1) * (n : ℝ) ^ ((l : ℕ) + 1) / ((s.factorial * L : ℕ) : ℝ)⌋, ?_⟩
  have hfac : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hvV : ((intEval P (n + j) : ℝ) - intEval P j) =
      (∑ l : Fin s, ((Qj.coeff ((l : ℕ) + 1) : ℤ) : ℝ) * (n : ℝ) ^ ((l : ℕ) + 1)) / s.factorial := by
    rw [eq_div_iff hfac.ne', mul_comm]; exact hr
  have key : ((intEval P (n + j) + b : ℤ) : ℝ) * β / L =
      ((intEval P j + b : ℤ) : ℝ) * β / L + ∑ l : Fin s, ((Qj.coeff ((l : ℕ) + 1) : ℤ) : ℝ) *
        (β ^ (0 + 1) * (n : ℝ) ^ ((l : ℕ) + 1) / ((s.factorial * L : ℕ) : ℝ)) := by
    have e : ((intEval P (n + j) + b : ℤ) : ℝ) =
        ((intEval P j + b : ℤ) : ℝ) + ((intEval P (n + j) : ℝ) - intEval P j) := by
      push_cast; ring
    rw [e, hvV, add_mul, add_div]
    congr 1
    rw [Finset.sum_div, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    field_simp
  rw [key]
  have e1 : ∀ x : ℝ, Int.fract x = x - ⌊x⌋ := fun x => rfl
  push_cast
  simp only [e1, mul_sub, Finset.sum_sub_distrib]
  ring

end GelfondSarnak.PisotNumeration
