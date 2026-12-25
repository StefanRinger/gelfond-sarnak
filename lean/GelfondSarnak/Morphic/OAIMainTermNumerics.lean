import GelfondSarnak.Morphic.OAITokenBound
import GelfondSarnak.Morphic.OAISieveLists
import GelfondSarnak.Morphic.OAITraceNumerics
import GelfondSarnak.Morphic.OAIExceptionalClass

/-!
# The final numerics of OAI Lemma 16.6

OAI, Lemma 16.6: "For sufficiently large `B`, the total conditional main term supplied by
Proposition 15.3, including its `exp(O(M₀ log B))` prefactor, is at most `B^{−(1+2c_*)ℓ}`."

OAI, end of the proof of Lemma 16.6: "Together with (16.8), the lost skipped-edge savings and
the cylinder prefactor, their logarithm is `O(N_exc log B + M₀ log B) = o(ℓ)`. (16.11) ...
By (16.4), the remaining exponential is `exp(−(θ/2) v_Z |G| + θ v_Z |E(T) ∖ G|)` ... It remains
to check the numerical margin including the topology count. ... The coefficient of `r` is
positive, and `δ − 2c_* = 7η > 0`. The slack absorbs the fixed last term, the displayed `o(ℓ)`
terms, and the sum over at most `ℓ + 1` possible values of `r`. This proves the claimed bound."

## Lean form

The factor per good edge is `q = (3 c_w + e^{−c_h}) e^{−θ v_Z/2}` with `c_w = 6/B^{1−η}`
(`mtQ`), the factor per bad edge is `y = e^{θ v_Z}` (`mtY`), the factor per return step is
`x = e^{−c_h} q^{−1} (y/q)^{10}` (`mtX`), and `mtListBound` is the list bound of (16.8) and of
the list part of Lemma 16.6 with `|S| ≤ ℓ J`. `mainTerm_numerics` states that for large `B`,
whenever `(ε − η)/2 · log B ≤ v_Z ≤ m_B ≤ β(B)` (the Mertens bound `mertensBound`) and
`c_h ≥ 100 log B`,
`oaiSieveCoef(t₀(LJ + 1)) · 4 (B²)^{N_exc} · listBound · e^{2 m_B} · 2^ℓ q^ℓ (y/q)^{10}
(1 + (ℓ + 1) x)^ℓ ≤ B^{−(1+2c_*)ℓ}`.

The proof follows the margin count of the text, with explicit constants. Write
`λ = log B`, `Q = B^{4ε}`, `P = B^{1−ρ}`, `R = B^{1−ρ/2}`, `S = B^{0.985}` and
`U = C₀ Q P λ²`. Each factor is bounded by an exponential:

* `q ≤ e^{18 − (1 − η + (ε − η)/16) λ}` (`mtn_q_le`), since `e^{−c_h} ≤ B^{−(1−η)}` and
  `θ v_Z/2 ≥ (ε − η) λ/16`; also `q ≥ e^{−(2λ + 1)}` (`mtn_q_ge`), `(y/q)^{10} ≤ e^{40λ + 20}`
  (`mtn_ratio_pow_le`), `x ≤ e^{21 − 58λ}` (`mtn_x_le`) and `(1 + (ℓ + 1) x)^ℓ ≤ e`
  (`mtn_return_le`);
* `oaiSieveCoef(M) ≤ e^{M λ}` once `2M ≤ B` (`mtn_sieveCoef_le`), and `M λ ≤ 6U`;
* `(B²)^{N_exc} ≤ e^{2Rλ}`;
* `listBound ≤ e^{λ + t₀(6λ + L + L(2Jλ + m_B))}` (`mtn_list_expr_le`) and the exponent is
  at most `43U` (`mtn_list_exp_le`);
* `e^{2 m_B} ≤ e^{12λ + 8}`, `4 ≤ e³`, `2^ℓ ≤ e^ℓ`.

The total exponent is `49U + 2Rλ + 52λ + 32 + 19ℓ − (1 − η + (ε − η)/16) ℓ λ`, and with
`δ = (ε − η)/16 − η − 2c_* = 51/16000000 > 0` it is at most `−(1 + 2c_*) ℓ λ` as soon as
`λ ≥ 2·10⁷` (absorbing `19ℓ`) and `B^{0.015} ≥ 10^{10} C₀` (absorbing
`49U + 2Rλ + 52λ + 32 ≤ (4900 C₀ + 86) S λ`, using `λ ≤ 100 B^{0.01}` and `ℓ ≥ B`); this is
`mtn_margin`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-- The factor per good edge: `q = (3 c_w + e^{−ch}) e^{−θ v_Z / 2}`, `c_w = 6 / B^{1−η}`. -/
def mtQ (B vZ ch : ℝ) : ℝ :=
  (3 * (6 / B ^ (1 - oaiEta)) + Real.exp (-ch)) * Real.exp (-(oaiTheta * vZ / 2))

/-- The factor per bad edge: `y = e^{θ v_Z}`. -/
def mtY (vZ : ℝ) : ℝ := Real.exp (oaiTheta * vZ)

/-- The factor per return step: `e^{−ch} q^{−1} (y/q)^{10}`. -/
def mtX (B vZ ch : ℝ) : ℝ := Real.exp (-ch) * (mtQ B vZ ch)⁻¹ * (mtY vZ / mtQ B vZ ch) ^ 10

/-- The list bound (OAI (16.8) and the list part of Lemma 16.6) with `|S| ≤ ℓ J`. -/
def mtListBound (C₀ B mB : ℝ) : ℝ :=
  ((oaiT0 B : ℝ) + 1) *
    (((oaiEll B : ℝ) + 1) * ((oaiSpecLen B : ℝ) + 1) ^ 2 * 2 ^ oaiSpecLen B *
      ((oaiEll B : ℝ) * oaiJ C₀ B + oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) + mB + 1) *
      ((((oaiEll B : ℝ) * oaiJ C₀ B + oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) + 1) ^ oaiJ C₀ B *
        Real.exp mB) ^ oaiSpecLen B)) ^ oaiT0 B

/-! ### Elementary facts -/

/-- `0 ≤ η`. -/
theorem mtn_eta_nonneg : 0 ≤ oaiEta := by unfold oaiEta oaiEps; norm_num

/-- `η ≤ 1`. -/
theorem mtn_eta_le_one : oaiEta ≤ 1 := by unfold oaiEta oaiEps; norm_num

/-- `B^a = e^{a log B}` for `B > 0`. -/
theorem mtn_rpow_eq {B : ℝ} (hB : 0 < B) (a : ℝ) : B ^ a = Real.exp (a * Real.log B) := by
  rw [Real.rpow_def_of_pos hB, mul_comm]

/-- `B^k = e^{k log B}` for `B > 0`. -/
theorem mtn_pow_eq {B : ℝ} (hB : 0 < B) (k : ℕ) : B ^ k = Real.exp (k * Real.log B) := by
  rw [Real.exp_nat_mul, Real.exp_log hB]

/-- `c_w = 6/B^{1−η} = 6 e^{−(1−η) log B}`. -/
theorem mtn_cw_eq {B : ℝ} (hB : 0 < B) :
    6 / B ^ (1 - oaiEta) = 6 * Real.exp (-((1 - oaiEta) * Real.log B)) := by
  rw [mtn_rpow_eq hB, Real.exp_neg, div_eq_mul_inv]

/-- `3 c_w + e^{−ch} ≤ 19 e^{−(1−η) log B}` when `ch ≥ 100 log B`. -/
theorem mtn_bracket_le {B ch : ℝ} (hB : 1 ≤ B) (hch : 100 * Real.log B ≤ ch) :
    3 * (6 / B ^ (1 - oaiEta)) + Real.exp (-ch) ≤
      19 * Real.exp (-((1 - oaiEta) * Real.log B)) := by
  have hB0 : 0 < B := by linarith
  have hL := Real.log_nonneg hB
  have hη := mtn_eta_nonneg
  rw [mtn_cw_eq hB0]
  have h1 : (1 - oaiEta) * Real.log B ≤ 100 * Real.log B := by nlinarith
  have : Real.exp (-ch) ≤ Real.exp (-((1 - oaiEta) * Real.log B)) :=
    Real.exp_le_exp.2 (by linarith)
  linarith

/-! ### The edge factors -/

/-- `q > 0`. -/
theorem mtQ_pos {B : ℝ} (hB : 0 < B) (vZ ch : ℝ) : 0 < mtQ B vZ ch := by
  unfold mtQ; positivity

/-- `y ≥ 1` for `v_Z ≥ 0`. -/
theorem one_le_mtY {vZ : ℝ} (hvZ : 0 ≤ vZ) : 1 ≤ mtY vZ := by
  unfold mtY oaiTheta; exact Real.one_le_exp (by positivity)

/-- `q ≤ 1` for large `B`, when `v_Z ≥ 0` and `ch ≥ 100 log B`. -/
theorem mtQ_le_one : ∀ᶠ B : ℝ in Filter.atTop, ∀ vZ ch : ℝ, 0 ≤ vZ →
    100 * Real.log B ≤ ch → mtQ B vZ ch ≤ 1 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 20]
    with B hB hL vZ ch hvZ hch
  have h1 := mtn_bracket_le hB hch
  have hη := mtn_eta_le_one
  have h19 : (19 : ℝ) ≤ Real.exp 18 := by linarith [Real.add_one_le_exp (18 : ℝ)]
  have h2 : Real.exp (-(oaiTheta * vZ / 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by unfold oaiTheta; linarith)
  have h3 : 19 * Real.exp (-((1 - oaiEta) * Real.log B)) ≤ 1 := by
    calc 19 * Real.exp (-((1 - oaiEta) * Real.log B))
        ≤ Real.exp 18 * Real.exp (-((1 - oaiEta) * Real.log B)) :=
          mul_le_mul_of_nonneg_right h19 (Real.exp_pos _).le
      _ = Real.exp (18 - (1 - oaiEta) * Real.log B) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := Real.exp_le_one_iff.2 (by unfold oaiEta oaiEps at *; nlinarith)
  unfold mtQ
  calc (3 * (6 / B ^ (1 - oaiEta)) + Real.exp (-ch)) * Real.exp (-(oaiTheta * vZ / 2))
      ≤ 1 * 1 := mul_le_mul (h1.trans h3) h2 (Real.exp_pos _).le (by norm_num)
    _ = 1 := one_mul 1

/-- `q ≤ e^{18 − (1 − η + (ε − η)/16) log B}` (OAI: `q ≤ 4 c_w e^{−θ v_Z/2}`). -/
theorem mtn_q_le {B vZ ch : ℝ} (hB : 1 ≤ B) (hvZ : (oaiEps - oaiEta) / 2 * Real.log B ≤ vZ)
    (hch : 100 * Real.log B ≤ ch) :
    mtQ B vZ ch ≤ Real.exp (18 - (1 - oaiEta + (oaiEps - oaiEta) / 16) * Real.log B) := by
  have h1 := mtn_bracket_le hB hch
  have h19 : (19 : ℝ) ≤ Real.exp 18 := by linarith [Real.add_one_le_exp (18 : ℝ)]
  have h2 : Real.exp (-(oaiTheta * vZ / 2)) ≤
      Real.exp (-((oaiEps - oaiEta) / 16 * Real.log B)) :=
    Real.exp_le_exp.2 (by unfold oaiTheta; linarith)
  unfold mtQ
  calc (3 * (6 / B ^ (1 - oaiEta)) + Real.exp (-ch)) * Real.exp (-(oaiTheta * vZ / 2))
      ≤ (Real.exp 18 * Real.exp (-((1 - oaiEta) * Real.log B))) *
          Real.exp (-((oaiEps - oaiEta) / 16 * Real.log B)) :=
        mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right h19 (Real.exp_pos _).le)) h2
          (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- `q ≥ e^{−(2 log B + 1)}` when `v_Z ≤ β(B)` (OAI: `q ≥ 3 c_w e^{−θ v_Z/2}`). -/
theorem mtn_q_ge {B vZ ch : ℝ} (hB : 1 ≤ B) (hvZ : vZ ≤ mertensBound B) :
    Real.exp (-(2 * Real.log B + 1)) ≤ mtQ B vZ ch := by
  have hB0 : 0 < B := by linarith
  have hL := Real.log_nonneg hB
  have hm := mertensBound_le hB
  have hη := mtn_eta_nonneg
  unfold mtQ
  rw [mtn_cw_eq hB0]
  have e1 : Real.exp (-Real.log B) ≤
      3 * (6 * Real.exp (-((1 - oaiEta) * Real.log B))) + Real.exp (-ch) := by
    have : Real.exp (-Real.log B) ≤ Real.exp (-((1 - oaiEta) * Real.log B)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have := Real.exp_pos (-ch)
    have := Real.exp_pos (-((1 - oaiEta) * Real.log B))
    linarith
  have e2 : Real.exp (-(3 / 4 * Real.log B + 1 / 2)) ≤ Real.exp (-(oaiTheta * vZ / 2)) :=
    Real.exp_le_exp.2 (by unfold oaiTheta; linarith)
  calc Real.exp (-(2 * Real.log B + 1))
      ≤ Real.exp (-Real.log B) * Real.exp (-(3 / 4 * Real.log B + 1 / 2)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    _ ≤ _ := mul_le_mul e1 e2 (Real.exp_pos _).le (by positivity)

/-- `q^{−1} ≤ e^{2 log B + 1}`. -/
theorem mtn_q_inv_le {B vZ ch : ℝ} (hB : 1 ≤ B) (hvZ : vZ ≤ mertensBound B) :
    (mtQ B vZ ch)⁻¹ ≤ Real.exp (2 * Real.log B + 1) := by
  calc (mtQ B vZ ch)⁻¹ ≤ (Real.exp (-(2 * Real.log B + 1)))⁻¹ :=
        inv_anti₀ (Real.exp_pos _) (mtn_q_ge hB hvZ)
    _ = _ := by rw [Real.exp_neg, inv_inv]

/-- `y ≤ e^{(3/2) log B + 1}` when `v_Z ≤ β(B)`. -/
theorem mtn_y_le {B vZ : ℝ} (hB : 1 ≤ B) (hvZ : vZ ≤ mertensBound B) :
    mtY vZ ≤ Real.exp (3 / 2 * Real.log B + 1) := by
  have hm := mertensBound_le hB
  unfold mtY oaiTheta
  exact Real.exp_le_exp.2 (by linarith)

/-- `(y/q)^{10} ≤ e^{40 log B + 20}`. -/
theorem mtn_ratio_pow_le {B vZ ch : ℝ} (hB : 1 ≤ B) (hvZ : vZ ≤ mertensBound B) :
    (mtY vZ / mtQ B vZ ch) ^ 10 ≤ Real.exp (40 * Real.log B + 20) := by
  have hB0 : 0 < B := by linarith
  have hq := mtQ_pos hB0 vZ ch
  have hy : 0 < mtY vZ := by unfold mtY; positivity
  have h1 : mtY vZ / mtQ B vZ ch ≤ Real.exp (4 * Real.log B + 2) := by
    rw [div_eq_mul_inv]
    calc mtY vZ * (mtQ B vZ ch)⁻¹
        ≤ Real.exp (3 / 2 * Real.log B + 1) * Real.exp (2 * Real.log B + 1) :=
          mul_le_mul (mtn_y_le hB hvZ) (mtn_q_inv_le hB hvZ) (inv_nonneg.2 hq.le)
            (Real.exp_pos _).le
      _ = Real.exp (7 / 2 * Real.log B + 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by linarith [Real.log_nonneg hB])
  calc (mtY vZ / mtQ B vZ ch) ^ 10 ≤ Real.exp (4 * Real.log B + 2) ^ 10 :=
        pow_le_pow_left₀ (div_nonneg hy.le hq.le) h1 10
    _ = Real.exp (40 * Real.log B + 20) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- `x = e^{−ch} q^{−1} (y/q)^{10} ≤ e^{21 − 58 log B}`. -/
theorem mtn_x_le {B vZ ch : ℝ} (hB : 1 ≤ B) (hvZ : vZ ≤ mertensBound B)
    (hch : 100 * Real.log B ≤ ch) :
    mtX B vZ ch ≤ Real.exp (21 - 58 * Real.log B) := by
  have hB0 : 0 < B := by linarith
  have hq := mtQ_pos hB0 vZ ch
  unfold mtX
  calc Real.exp (-ch) * (mtQ B vZ ch)⁻¹ * (mtY vZ / mtQ B vZ ch) ^ 10
      ≤ Real.exp (-(100 * Real.log B)) * Real.exp (2 * Real.log B + 1) *
          Real.exp (40 * Real.log B + 20) := by
        refine mul_le_mul (mul_le_mul (Real.exp_le_exp.2 (by linarith)) (mtn_q_inv_le hB hvZ)
          (inv_nonneg.2 hq.le) (Real.exp_pos _).le) (mtn_ratio_pow_le hB hvZ) ?_ (by positivity)
        have : 0 < mtY vZ := by unfold mtY; positivity
        positivity
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- `x ≥ 0`. -/
theorem mtn_x_nonneg {B : ℝ} (hB : 0 < B) (vZ ch : ℝ) : 0 ≤ mtX B vZ ch := by
  have hq := mtQ_pos hB vZ ch
  have : 0 < mtY vZ := by unfold mtY; positivity
  unfold mtX; positivity

/-- The return steps: `(1 + (n + 1) x)^n ≤ e` when `n ≤ 2B` and `log B ≥ 1`. -/
theorem mtn_return_le {B vZ ch : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ Real.log B)
    (hvZ : vZ ≤ mertensBound B) (hch : 100 * Real.log B ≤ ch) {n : ℕ} (hn : (n : ℝ) ≤ 2 * B) :
    (1 + ((n : ℝ) + 1) * mtX B vZ ch) ^ n ≤ Real.exp 1 := by
  have hB0 : 0 < B := by linarith
  have hx0 := mtn_x_nonneg hB0 vZ ch
  have hx := mtn_x_le hB hvZ hch
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h6 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  have hB2 : B ^ 2 = Real.exp (2 * Real.log B) := by
    rw [mtn_pow_eq hB0]; norm_num
  have hnn : (n : ℝ) * ((n : ℝ) + 1) ≤ Real.exp (5 + 2 * Real.log B) := by
    rw [Real.exp_add, ← hB2]
    have : (n : ℝ) * ((n : ℝ) + 1) ≤ 6 * B ^ 2 := by nlinarith
    nlinarith
  have hprod : (n : ℝ) * (((n : ℝ) + 1) * mtX B vZ ch) ≤ 1 := by
    calc (n : ℝ) * (((n : ℝ) + 1) * mtX B vZ ch) = (n : ℝ) * ((n : ℝ) + 1) * mtX B vZ ch := by
          ring
      _ ≤ Real.exp (5 + 2 * Real.log B) * Real.exp (21 - 58 * Real.log B) :=
          mul_le_mul hnn hx hx0 (Real.exp_pos _).le
      _ = Real.exp (26 - 56 * Real.log B) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  calc (1 + ((n : ℝ) + 1) * mtX B vZ ch) ^ n ≤ Real.exp (((n : ℝ) + 1) * mtX B vZ ch) ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        linarith [Real.add_one_le_exp (((n : ℝ) + 1) * mtX B vZ ch)]
    _ = Real.exp ((n : ℝ) * (((n : ℝ) + 1) * mtX B vZ ch)) := (Real.exp_nat_mul _ n).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hprod

/-! ### The sieve constant and the list bound -/

/-- `oaiSieveCoef(M) = 2^M M! ≤ (2M)^M ≤ B^M = e^{M log B}` once `2M ≤ B`. -/
theorem mtn_sieveCoef_le {B : ℝ} {M : ℕ} (hB : 0 < B) (h2M : 2 * (M : ℝ) ≤ B) :
    oaiSieveCoef M ≤ Real.exp (M * Real.log B) := by
  have hfac : (M.factorial : ℝ) ≤ (M : ℝ) ^ M := by exact_mod_cast Nat.factorial_le_pow M
  unfold oaiSieveCoef
  calc (2 : ℝ) ^ M * (M.factorial : ℝ) ≤ 2 ^ M * (M : ℝ) ^ M := by gcongr
    _ = (2 * (M : ℝ)) ^ M := by rw [mul_pow]
    _ ≤ B ^ M := pow_le_pow_left₀ (by positivity) h2M M
    _ = Real.exp (M * Real.log B) := mtn_pow_eq hB M

/-- The list bound in exponential form: if `t + 1 ≤ B`, `n + 1 ≤ B²`, `L + 1 ≤ B` and
`S + m + 1 ≤ B²` with `S = nJ + t(LJ + 1)`, `m ≥ 0`, then
`(t + 1)((n + 1)(L + 1)² 2^L (S + m + 1)((S + 1)^J e^m)^L)^t ≤
e^{log B + t(6 log B + L + L(2J log B + m))}`. -/
theorem mtn_list_expr_le {B mB : ℝ} {t n L J : ℕ} (hB : 0 < B) (hmB : 0 ≤ mB)
    (ht : (t : ℝ) + 1 ≤ B) (hn : (n : ℝ) + 1 ≤ B ^ 2) (hL : (L : ℝ) + 1 ≤ B)
    (hS : (n : ℝ) * J + t * (L * J + 1) + mB + 1 ≤ B ^ 2) :
    ((t : ℝ) + 1) * (((n : ℝ) + 1) * ((L : ℝ) + 1) ^ 2 * 2 ^ L *
      ((n : ℝ) * J + t * (L * J + 1) + mB + 1) *
      ((((n : ℝ) * J + t * (L * J + 1) + 1) ^ J * Real.exp mB) ^ L)) ^ t ≤
    Real.exp (Real.log B + t * (6 * Real.log B + L + L * (2 * J * Real.log B + mB))) := by
  set lg := Real.log B with hlg
  set Sc : ℝ := (n : ℝ) * J + t * (L * J + 1) with hSc
  have hSc0 : 0 ≤ Sc := by positivity
  have hB1 : B = Real.exp lg := (Real.exp_log hB).symm
  have hB2 : B ^ 2 = Real.exp (2 * lg) := by rw [mtn_pow_eq hB, hlg]; norm_num
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have f2 : ((L : ℝ) + 1) ^ 2 ≤ Real.exp (2 * lg) := by
    rw [← hB2]; exact pow_le_pow_left₀ (by positivity) hL 2
  have f3 : (2 : ℝ) ^ L ≤ Real.exp L := by
    calc (2 : ℝ) ^ L ≤ Real.exp 1 ^ L := pow_le_pow_left₀ (by norm_num) h2 L
      _ = Real.exp L := by rw [← Real.exp_nat_mul, mul_one]
  have f5 : (Sc + 1) ^ J ≤ Real.exp (J * (2 * lg)) := by
    rw [Real.exp_nat_mul, ← hB2]
    exact pow_le_pow_left₀ (by positivity) (by linarith) J
  have f6 : ((Sc + 1) ^ J * Real.exp mB) ^ L ≤ Real.exp (L * (2 * J * lg + mB)) := by
    calc ((Sc + 1) ^ J * Real.exp mB) ^ L ≤ (Real.exp (J * (2 * lg)) * Real.exp mB) ^ L :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right f5 (Real.exp_pos _).le) L
      _ = Real.exp (L * (2 * J * lg + mB)) := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
  have hX : ((n : ℝ) + 1) * ((L : ℝ) + 1) ^ 2 * 2 ^ L * (Sc + mB + 1) *
      ((Sc + 1) ^ J * Real.exp mB) ^ L ≤
      Real.exp (6 * lg + L + L * (2 * J * lg + mB)) := by
    calc ((n : ℝ) + 1) * ((L : ℝ) + 1) ^ 2 * 2 ^ L * (Sc + mB + 1) *
          ((Sc + 1) ^ J * Real.exp mB) ^ L
        ≤ Real.exp (2 * lg) * Real.exp (2 * lg) * Real.exp L * Real.exp (2 * lg) *
            Real.exp (L * (2 * J * lg + mB)) := by
          rw [← hB2] at f2 ⊢
          gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  calc ((t : ℝ) + 1) * (((n : ℝ) + 1) * ((L : ℝ) + 1) ^ 2 * 2 ^ L * (Sc + mB + 1) *
        ((Sc + 1) ^ J * Real.exp mB) ^ L) ^ t
      ≤ Real.exp lg * Real.exp (6 * lg + L + L * (2 * J * lg + mB)) ^ t := by
        rw [← hB1]
        gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

/-- `mtListBound` in exponential form (`mtn_list_expr_le`). -/
theorem mtn_listBound_le {C₀ B mB : ℝ} (hB : 0 < B) (hmB : 0 ≤ mB)
    (ht : (oaiT0 B : ℝ) + 1 ≤ B) (hn : (oaiEll B : ℝ) + 1 ≤ B ^ 2)
    (hL : (oaiSpecLen B : ℝ) + 1 ≤ B)
    (hS : (oaiEll B : ℝ) * oaiJ C₀ B + oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) + mB + 1 ≤
      B ^ 2) :
    mtListBound C₀ B mB ≤ Real.exp (Real.log B + oaiT0 B * (6 * Real.log B + oaiSpecLen B +
      oaiSpecLen B * (2 * oaiJ C₀ B * Real.log B + mB))) := by
  unfold mtListBound
  exact mtn_list_expr_le hB hmB ht hn hL hS

/-- The list bound is nonnegative. -/
theorem mtn_listBound_nonneg (C₀ B : ℝ) {mB : ℝ} (hmB : 0 ≤ mB) : 0 ≤ mtListBound C₀ B mB := by
  unfold mtListBound; positivity

/-! ### The numerical margin -/

/-- The exponent of the list bound: `log B + t(6 log B + L + L(2J log B + m)) ≤ 43 C₀ Q P log² B`
when `t ≤ 2Q`, `L ≤ P`, `J ≤ C₀ log B + 1` and `m ≤ 6 log B + 4`. -/
theorem mtn_list_exp_le {t L J Q P C₀ lg mB : ℝ} (ht : t ≤ 2 * Q) (hL0 : 0 ≤ L) (hL : L ≤ P)
    (hJ0 : 0 ≤ J) (hJ : J ≤ C₀ * lg + 1) (hCl : 1 ≤ C₀ * lg) (hl : 1 ≤ lg)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hmB0 : 0 ≤ mB) (hmB : mB ≤ 6 * lg + 4) :
    lg + t * (6 * lg + L + L * (2 * J * lg + mB)) ≤ 43 * (C₀ * (Q * P) * lg ^ 2) := by
  have hl0 : 0 ≤ lg := by linarith
  have hWl : lg ≤ C₀ * lg ^ 2 := by
    have := mul_le_mul_of_nonneg_right hCl hl0
    nlinarith
  have hW1 : 1 ≤ C₀ * lg ^ 2 := by linarith
  have h2J : 2 * J * lg ≤ 4 * (C₀ * lg ^ 2) := by
    have h1 : J * lg ≤ (C₀ * lg + 1) * lg := mul_le_mul_of_nonneg_right hJ hl0
    have h2 : 1 * lg ≤ (C₀ * lg) * lg := mul_le_mul_of_nonneg_right hCl hl0
    nlinarith
  have hin2 : 2 * J * lg + mB ≤ 14 * (C₀ * lg ^ 2) := by linarith
  have hin2' : 0 ≤ 2 * J * lg + mB := by positivity
  have hLin : L * (2 * J * lg + mB) ≤ P * (14 * (C₀ * lg ^ 2)) :=
    mul_le_mul hL hin2 hin2' (by linarith)
  have hPW : C₀ * lg ^ 2 ≤ P * (C₀ * lg ^ 2) := le_mul_of_one_le_left (by linarith) hP
  have hPW' : P ≤ P * (C₀ * lg ^ 2) := le_mul_of_one_le_right (by linarith) hW1
  have hinner : 6 * lg + L + L * (2 * J * lg + mB) ≤ 21 * (P * (C₀ * lg ^ 2)) := by
    linarith
  have hinner0 : 0 ≤ 6 * lg + L + L * (2 * J * lg + mB) := by positivity
  have htin : t * (6 * lg + L + L * (2 * J * lg + mB)) ≤ 2 * Q * (21 * (P * (C₀ * lg ^ 2))) :=
    mul_le_mul ht hinner hinner0 (by linarith)
  have hQPW : C₀ * lg ^ 2 ≤ Q * P * (C₀ * lg ^ 2) :=
    le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hQ hP)
  have e : C₀ * (Q * P) * lg ^ 2 = Q * P * (C₀ * lg ^ 2) := by ring
  rw [e]
  nlinarith

/-- The margin count of OAI Lemma 16.6 in exponent form, with
`δ = (ε − η)/16 − η − 2c_* = 51/16000000`: the exponents of all factors sum to at most
`−(1 + 2c_*) ℓ log B`. -/
theorem mtn_margin {C₀ lg n U R S B F : ℝ} (hC₀ : 1 ≤ C₀) (hlg : 2 * 10 ^ 7 ≤ lg)
    (hBn : B ≤ n) (hS1 : 1 ≤ S) (hRS : R ≤ S) (hU : U ≤ 100 * C₀ * S * lg) (hSF : S * F = B)
    (hF : 10 ^ 10 * C₀ ≤ F) :
    6 * U + 3 + 2 * R * lg + 43 * U + (12 * lg + 8) + n +
        n * (18 - (1 - oaiEta + (oaiEps - oaiEta) / 16) * lg) + (40 * lg + 20) + 1 ≤
      lg * (-(1 + 2 * oaiCstar) * n) := by
  have hc : 1 - oaiEta + (oaiEps - oaiEta) / 16 = 16000083 / 16000000 := by
    unfold oaiEta oaiEps; norm_num
  have hcs : 1 + 2 * oaiCstar = 16000032 / 16000000 := by unfold oaiCstar oaiEps; norm_num
  rw [hc, hcs]
  have hl0 : 0 ≤ lg := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hF0 : 0 ≤ F := by linarith
  have hB0 : 0 ≤ B := by rw [← hSF]; positivity
  have hn0 : 0 ≤ n := by linarith
  have ha : 19 * n ≤ 51 / 32000000 * (n * lg) := by
    have h1 : 19 ≤ 51 / 32000000 * lg := by linarith
    have := mul_le_mul_of_nonneg_left h1 hn0
    linarith
  have hb1 : (4900 * C₀ + 86) * S ≤ 51 / 32000000 * B := by
    rw [← hSF]
    have h1 : 4900 * C₀ + 86 ≤ 51 / 32000000 * F := by linarith
    have := mul_le_mul_of_nonneg_right h1 hS0
    linarith
  have hb : (4900 * C₀ + 86) * S * lg ≤ 51 / 32000000 * (n * lg) := by
    have h1 := mul_le_mul_of_nonneg_right hb1 hl0
    have h2 : B * lg ≤ n * lg := mul_le_mul_of_nonneg_right hBn hl0
    linarith
  have hRl : R * lg ≤ S * lg := mul_le_mul_of_nonneg_right hRS hl0
  have hSl : lg ≤ S * lg := le_mul_of_one_le_left hl0 hS1
  linarith

/-! ### OAI Lemma 16.6: the final numerics -/

/-- The final numerics of OAI Lemma 16.6: for large `B`, whenever
`(ε − η)/2 · log B ≤ v_Z ≤ m_B ≤ β(B)` and `c_h ≥ 100 log B`, the sieve constant times
`4 (B²)^{N_exc} · listBound · e^{2 m_B} · 2^ℓ q^ℓ (y/q)^{10} (1 + (ℓ + 1) x)^ℓ` is at most
`B^{−(1+2c_*)ℓ}`. -/
theorem mainTerm_numerics (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ B : ℝ in Filter.atTop, ∀ vZ ch mB : ℝ,
      (oaiEps - oaiEta) / 2 * Real.log B ≤ vZ → vZ ≤ mB → mB ≤ mertensBound B →
      100 * Real.log B ≤ ch →
      oaiSieveCoef (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) *
        (4 * (B ^ 2) ^ oaiNexc B * mtListBound C₀ B mB * Real.exp (2 * mB) *
          (2 ^ oaiEll B * (mtQ B vZ ch ^ oaiEll B * (mtY vZ / mtQ B vZ ch) ^ 10 *
            (1 + ((oaiEll B : ℝ) + 1) * mtX B vZ ch) ^ oaiEll B))) ≤
      B ^ (-(1 + 2 * oaiCstar) * (oaiEll B : ℝ)) := by
  have hs : (0 : ℝ) < 3 / 200 := by norm_num
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * 10 ^ 7),
    (tendsto_rpow_atTop hs).eventually_ge_atTop (10 ^ 10 * C₀)] with B hB1 hLg hBs
  intro vZ ch mB hvZ hvm hmM hch
  have hB0 : 0 < B := by linarith
  have hl1 : 1 ≤ Real.log B := by linarith
  have hl0 : 0 ≤ Real.log B := by linarith
  have hC0 : 0 ≤ C₀ := by linarith
  -- powers of `B`
  have hlE : Real.log B ≤ 100 * B ^ (1 / 100 : ℝ) := by
    have := Real.log_le_rpow_div hB0.le (by norm_num : (0 : ℝ) < 1 / 100)
    have e : B ^ (1 / 100 : ℝ) / (1 / 100) = 100 * B ^ (1 / 100 : ℝ) := by ring
    linarith
  have hQ1 : 1 ≤ B ^ (4 * oaiEps) := Real.one_le_rpow hB1 (by unfold oaiEps; norm_num)
  have hP1 : 1 ≤ B ^ (1 - oaiRho) := Real.one_le_rpow hB1 (by unfold oaiRho; norm_num)
  have hS1 : 1 ≤ B ^ (197 / 200 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
  have hQP : B ^ (4 * oaiEps) * B ^ (1 - oaiRho) ≤ B ^ (1 - oaiRho / 2) := by
    rw [← Real.rpow_add hB0]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiEps oaiRho; norm_num)
  have hRE : B ^ (1 - oaiRho / 2) * B ^ (1 / 100 : ℝ) = B ^ (197 / 200 : ℝ) := by
    rw [← Real.rpow_add hB0]; congr 1; unfold oaiRho; norm_num
  have hSF : B ^ (197 / 200 : ℝ) * B ^ (3 / 200 : ℝ) = B := by
    rw [← Real.rpow_add hB0]; norm_num
  have hRS : B ^ (1 - oaiRho / 2) ≤ B ^ (197 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiRho; norm_num)
  have hQS : B ^ (4 * oaiEps) ≤ B ^ (197 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiEps; norm_num)
  have hPS : B ^ (1 - oaiRho) ≤ B ^ (197 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiRho; norm_num)
  have hES : B ^ (1 / 100 : ℝ) ≤ B ^ (197 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hR0 : 0 ≤ B ^ (1 - oaiRho / 2) := Real.rpow_nonneg hB0.le _
  have hE0 : 0 ≤ B ^ (1 / 100 : ℝ) := Real.rpow_nonneg hB0.le _
  -- the parameters
  have ht : (oaiT0 B : ℝ) < B ^ (4 * oaiEps) + 1 := by
    unfold oaiT0; exact Nat.ceil_lt_add_one (Real.rpow_nonneg hB0.le _)
  have hLs : (oaiSpecLen B : ℝ) ≤ B ^ (1 - oaiRho) := Nat.floor_le (Real.rpow_nonneg hB0.le _)
  have hN : (oaiNexc B : ℝ) ≤ B ^ (1 - oaiRho / 2) := Nat.floor_le (Real.rpow_nonneg hB0.le _)
  have hJ : (oaiJ C₀ B : ℝ) ≤ C₀ * Real.log B + 1 := oaiJ_le hC0 hB1
  have hnB : (oaiEll B : ℝ) = 2 * (⌊B⌋₊ : ℝ) := by simp [oaiEll]
  have hfl1 : B - 1 < (⌊B⌋₊ : ℝ) := by have := Nat.lt_floor_add_one B; linarith
  have hfl2 : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hB0.le
  have hm := mertensBound_le hB1
  have hvZm : vZ ≤ mertensBound B := hvm.trans hmM
  have hmB0 : 0 ≤ mB := by
    have : 0 ≤ (oaiEps - oaiEta) / 2 * Real.log B :=
      mul_nonneg (by unfold oaiEta oaiEps; norm_num) hl0
    linarith
  have hB2 : B ^ 2 = Real.exp (2 * Real.log B) := by rw [mtn_pow_eq hB0]; norm_num
  have hMcast : ((oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) : ℕ) : ℝ) =
      (oaiT0 B : ℝ) * ((oaiSpecLen B : ℝ) * (oaiJ C₀ B : ℝ) + 1) := by push_cast; ring
  -- the edge factors
  have hq0 := mtQ_pos hB0 vZ ch
  have hy0 : 0 < mtY vZ := by unfold mtY; positivity
  have hx0 := mtn_x_nonneg hB0 vZ ch
  have hqle := mtn_q_le hB1 hvZ hch
  have hratio := mtn_ratio_pow_le (ch := ch) hB1 hvZm
  set lg := Real.log B with hlg
  set Q := B ^ (4 * oaiEps) with hQ
  set P := B ^ (1 - oaiRho) with hP
  set R := B ^ (1 - oaiRho / 2) with hR
  set S := B ^ (197 / 200 : ℝ) with hS
  set E := B ^ (1 / 100 : ℝ) with hE
  set F := B ^ (3 / 200 : ℝ) with hF
  set t : ℝ := (oaiT0 B : ℝ) with htdef
  set L : ℝ := (oaiSpecLen B : ℝ) with hLdef
  set J : ℝ := (oaiJ C₀ B : ℝ) with hJdef
  set n : ℝ := (oaiEll B : ℝ) with hndef
  have hS0 : 0 ≤ S := by linarith
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  have hn2 : n ≤ 2 * B := by rw [hnB]; linarith
  have hn0 : 0 ≤ n := by linarith
  have hCl : 1 ≤ C₀ * lg := one_le_mul_of_one_le_of_one_le hC₀ hl1
  have hmb : mB ≤ 6 * lg + 4 := hmM.trans hm
  -- `C₀ log B ≤ 100 C₀ S` and `1200 C₀ S ≤ B`
  have hlS : C₀ * lg ≤ 100 * C₀ * S := by
    have h1 := mul_le_mul_of_nonneg_left hlE hC0
    have h2 := mul_le_mul_of_nonneg_left hES hC0
    linarith
  have hBig : 1200 * C₀ * S ≤ B := by
    have h1 : 1200 * C₀ ≤ F := by linarith
    have := mul_le_mul_of_nonneg_right h1 hS0
    linarith
  have hCS : S ≤ C₀ * S := le_mul_of_one_le_left hS0 hC₀
  have hB3 : 3 ≤ B := by linarith
  have hn1 : B ≤ n := by rw [hnB]; linarith
  have hBB : 3 * B ≤ B * B := mul_le_mul_of_nonneg_right hB3 hB0.le
  -- `C₀ Q P log B ≤ 100 C₀ S`
  have hV : C₀ * (Q * P) * lg ≤ 100 * C₀ * S := by
    have h1 := mul_le_mul_of_nonneg_left hQP (mul_nonneg hC0 hl0)
    have h2 := mul_le_mul_of_nonneg_left hlE (mul_nonneg hC0 hR0)
    have e : C₀ * R * (100 * E) = 100 * C₀ * S := by rw [← hRE]; ring
    linarith
  -- the length of the lists `M = t₀(LJ + 1) ≤ 6 C₀ Q P log B`
  have hM : t * (L * J + 1) ≤ 6 * (C₀ * (Q * P) * lg) := by
    have hLJ : L * J ≤ P * (C₀ * lg + 1) := mul_le_mul hLs hJ hJ0 (by linarith)
    have hPC : P ≤ P * (C₀ * lg) := le_mul_of_one_le_right (by linarith) hCl
    have h1 : L * J + 1 ≤ 3 * (P * (C₀ * lg)) := by linarith
    have h2 := mul_le_mul (show t ≤ 2 * Q by linarith) h1 (by positivity) (by linarith)
    linarith
  have h2M : 2 * (((oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) : ℕ) : ℝ)) ≤ B := by
    rw [hMcast]; linarith
  -- the factor bounds
  have hA1 : oaiSieveCoef (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) ≤
      Real.exp (6 * (C₀ * (Q * P) * lg ^ 2)) := by
    refine (mtn_sieveCoef_le hB0 h2M).trans (Real.exp_le_exp.2 ?_)
    rw [hMcast]
    have := mul_le_mul_of_nonneg_right hM hl0
    linarith
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hA2 : (B ^ 2) ^ oaiNexc B ≤ Real.exp (2 * R * lg) := by
    rw [hB2, ← Real.exp_nat_mul]
    have := mul_le_mul_of_nonneg_right hN hl0
    exact Real.exp_le_exp.2 (by linarith)
  have hA3 : mtListBound C₀ B mB ≤ Real.exp (43 * (C₀ * (Q * P) * lg ^ 2)) := by
    have hc1 : t + 1 ≤ B := by linarith
    have hc2 : n + 1 ≤ B ^ 2 := by linarith
    have hc3 : L + 1 ≤ B := by linarith
    have hc4 : n * J + t * (L * J + 1) + mB + 1 ≤ B ^ 2 := by
      have h1 : n * J ≤ 2 * B * (2 * (C₀ * lg)) :=
        mul_le_mul hn2 (by linarith) hJ0 (by linarith)
      have h2 : 2 * B * (2 * (C₀ * lg)) ≤ 2 * B * (2 * (B / 12)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 : lg ≤ C₀ * lg := le_mul_of_one_le_left hl0 hC₀
      linarith
    have h := mtn_listBound_le (C₀ := C₀) hB0 hmB0 hc1 hc2 hc3 hc4
    refine h.trans (Real.exp_le_exp.2 ?_)
    exact mtn_list_exp_le (by linarith) hL0 hLs hJ0 hJ hCl hl1 hP1 hQ1 hmB0 hmb
  have hA4 : Real.exp (2 * mB) ≤ Real.exp (12 * lg + 8) := Real.exp_le_exp.2 (by linarith)
  have hA5 : (2 : ℝ) ^ oaiEll B ≤ Real.exp n := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ oaiEll B ≤ Real.exp 1 ^ oaiEll B := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
  have hA6 : mtQ B vZ ch ^ oaiEll B ≤
      Real.exp (n * (18 - (1 - oaiEta + (oaiEps - oaiEta) / 16) * lg)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hq0.le hqle _
  have hA8 : (1 + (n + 1) * mtX B vZ ch) ^ oaiEll B ≤ Real.exp 1 :=
    mtn_return_le hB1 hl1 hvZm hch hn2
  have hU : C₀ * (Q * P) * lg ^ 2 ≤ 100 * C₀ * S * lg := by
    have := mul_le_mul_of_nonneg_right hV hl0
    linarith
  have hfin := mtn_margin hC₀ hLg hn1 hS1 hRS hU hSF hBs
  have hLB0 := mtn_listBound_nonneg C₀ B hmB0
  have hsc0 := svl_sieveCoef_nonneg (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1))
  calc oaiSieveCoef (oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1)) *
        (4 * (B ^ 2) ^ oaiNexc B * mtListBound C₀ B mB * Real.exp (2 * mB) *
          (2 ^ oaiEll B * (mtQ B vZ ch ^ oaiEll B * (mtY vZ / mtQ B vZ ch) ^ 10 *
            (1 + (n + 1) * mtX B vZ ch) ^ oaiEll B)))
      ≤ Real.exp (6 * (C₀ * (Q * P) * lg ^ 2)) *
        (Real.exp 3 * Real.exp (2 * R * lg) * Real.exp (43 * (C₀ * (Q * P) * lg ^ 2)) *
          Real.exp (12 * lg + 8) *
          (Real.exp n * (Real.exp (n * (18 - (1 - oaiEta + (oaiEps - oaiEta) / 16) * lg)) *
            Real.exp (40 * lg + 20) * Real.exp 1))) := by
        gcongr
    _ = Real.exp (6 * (C₀ * (Q * P) * lg ^ 2) + 3 + 2 * R * lg +
          43 * (C₀ * (Q * P) * lg ^ 2) + (12 * lg + 8) + n +
          n * (18 - (1 - oaiEta + (oaiEps - oaiEta) / 16) * lg) + (40 * lg + 20) + 1) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp (lg * (-(1 + 2 * oaiCstar) * n)) := Real.exp_le_exp.2 hfin
    _ = B ^ (-(1 + 2 * oaiCstar) * n) := (Real.rpow_def_of_pos hB0 _).symm

end

end GelfondSarnak.Morphic
