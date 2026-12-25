import GelfondSarnak.LocalLaws.MixedLargeQSDefs
import GelfondSarnak.LocalLaws.MixedLargeSOrd
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mixed character bounds, case Q: frame, Zeckendorf smoothing and arc counts

Definitions and statements for case Q (definitions only).

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, case Q:

* **The frame** (`mixedQFrame`): "In the ordinary bases use windows `[(u−1)W_a, uW_a)` for
  `u ≥ 1` … A window's endpoint scale is respectively `Q_z^u` or `Q_a^u`. Lower windows in each
  system run through index `H` defined separately for that system. All windows thereafter up to
  `⌈L_* log_{Q_z} N⌉` or `⌈L_* log_{Q_a} N⌉` are upper windows." Ordinary upper labels
  `u = H_1 + 1 + k` with `v_b = (Q^{-u}, 0)`, Zeckendorf upper labels `r = H_z + 1 + k` with
  `v_b = b_{h_r}` (`p_h(v) = v b_h` on `𝕋²`, `h_r` the first index with `q_{h_r} ≥ Q^r`, the
  deviation of case Z in `MixedLargeInterfaces`), `H_z = ⌈(s+3) log_Q N⌉`; heights
  `ht = u log_N Q` resp. `r log_N Q`; two families (ordinary, Zeckendorf); grid denominators
  `Q` (exact ordinary readout) and `⌈Q^5⌉` (Zeckendorf).
* **The smoothing** (`mixedQZLow`, `mixedQZSmooth`): "combine all Zeckendorf lower windows of each
  group into one function of the circle coordinate `φv` … Replace this function by its
  convolution with the normalized interval of radius `N^{-A_*}`. The result has modulus at most
  one and Lipschitz constant `≤ 2N^{A_*}`. It differs only near `O(φ^{H_z W})` endpoints."
  The lower function is `x ↦ e(c · z_h(x))`, `z_h(x) = ∑_{i<h} d_i(x)` the circle digit sum of
  `COst` (`costcZ`), a function of `x mod 1`; at `x = φv = αv + v` it reads the digits of `v`
  below `h`. Its endpoints are the right endpoints `αu + J^+_{h,c}` (`u < q_h`) of the level-`h`
  arcs.
* **The arc count** (`MixedQArcStatement`): "For the original `y` we claim arc discrepancy
  `O(N^{-2A_*})` for `φR_{i0}(y)` … the leading coefficient is a nonzero integer multiple of
  `φ/B_0` … The lower bounds … are at least `N^{-K^6}`, giving Fourier means `O(N^{-20A_*})` by
  the estimate (`a:weyl`), or a geometric sum, followed by the Fejér estimate (`a:fejer`). Hence
  this replacement costs `O(N^{-2})`." Stated for a real polynomial `V` of degree `≤ s` whose
  leading coefficient has the separation `‖f V_s‖ ≥ N^{-2K^4}` for `1 ≤ |f| ≤ N^{2K}`: on every
  interval of length `L ≥ N^{K^{11}}` the number of `n` with `V(A₀ + n)` within `N^{-A_*}` of one
  of the points of a finite set `B` is `≤ 3 |B| N^{-A_*} L`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

/-! ## The frame of case Q -/

/-- The end `h_r` of the `r`-th Zeckendorf window: the first index with `q_{h_r} ≥ Q^r`. -/
def mixedQZh (q : ℕ) (ε N : ℝ) (r : ℕ) : ℕ :=
  costcFirst mixedZeckA ((mixedQRadix q ε N : ℝ) ^ r)

/-- `H_z = ⌈(s+3) log_Q N⌉`, the number of lower Zeckendorf windows. -/
def mixedQHz (q s : ℕ) (ε N : ℝ) : ℕ := mixedQExp q ε N ((s : ℝ) + 3)

/-- The last upper window `⌈L_* log_Q N⌉` of both systems. -/
def mixedQJtop (q : ℕ) (Lstar ε N : ℝ) : ℕ := mixedQExp q ε N Lstar

/-- The number of ordinary upper labels per group. -/
def mixedQnO (q s : ℕ) (Lstar ε N : ℝ) : ℕ := mixedQJtop q Lstar ε N - mixedQH1 q s ε N

/-- The number of Zeckendorf upper labels per group. -/
def mixedQnZ (q s : ℕ) (Lstar ε N : ℝ) : ℕ := mixedQJtop q Lstar ε N - mixedQHz q s ε N

/-- The upper labels of case Q: ordinary labels `(i, ⟨0, k⟩)` (window `u = H_1 + 1 + k`) and
Zeckendorf labels `(i, k)` (window `r = H_z + 1 + k`). -/
abbrev MixedQLab (ng nO nZ : ℕ) : Type := (Fin ng × (Σ _ : Fin 1, Fin nO)) ⊕ (Fin ng × Fin nZ)

/-- Paper: `cllt:mixed-translation`, case Q, and Table `cllt:upper-parameter-table`: the upper
frame of case Q (see the module docstring). -/
def mixedQFrame (ng q s : ℕ) (Lstar ε N : ℝ)
    (hne : Nonempty (MixedQLab ng (mixedQnO q s Lstar ε N) (mixedQnZ q s Lstar ε N))) :
    MixedFrame ng 2 where
  L := MixedQLab ng (mixedQnO q s Lstar ε N) (mixedQnZ q s Lstar ε N)
  instNonempty := hne
  grp := Sum.elim (fun b => b.1) (fun b => b.1)
  fam := Sum.elim (fun _ => 0) (fun _ => 1)
  ht := Sum.elim
    (fun b => ((mixedQH1 q s ε N + 1 + b.2.2 : ℕ) : ℝ) * Real.logb N (mixedQRadix q ε N))
    (fun b => ((mixedQHz q s ε N + 1 + b.2 : ℕ) : ℝ) * Real.logb N (mixedQRadix q ε N))
  v := Sum.elim
    (fun b => mixedsOV (mixedQRadix q ε N) (mixedQH1 q s ε N + 1 + b.2.2))
    (fun b => bvec mixedZeckA (mixedQZh q ε N (mixedQHz q s ε N + 1 + b.2)))
  R := Sum.elim (fun _ => mixedQRadix q ε N) (fun _ => ⌈(mixedQRadix q ε N : ℝ) ^ 5⌉₊)

/-- Paper: Table `cllt:upper-parameter-table` (rows "Coordinates", "Bands and grids",
"Position and height sets") and `cllt:jointroot` (the sizes of the upper coordinates), case Q:
for `L_* ≥ s + 5` there is a band constant `C_A` such that for small `ε` and large `N` the frame
of case Q has labels, satisfies `MixedFrameOK` with `C₀ = 0`, `c_grid = 1/2`, `L_b = L_* + 1`,
and all its coordinates are small after the root congruence:
`R_0^s |k · v_b| ≤ N^{-6/10}` for `|k| ≤ N^υ`, `υ ≤ 1/10`. -/
def MixedQFrameStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ s : ℕ, 1 ≤ s → ∀ ng : ℕ, 1 ≤ ng → ng ≤ 2 → ∀ Lstar : ℝ,
    (s : ℝ) + 5 ≤ Lstar →
  ∃ CA : ℝ, 0 ≤ CA ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
  ∃ hne : Nonempty (MixedQLab ng (mixedQnO q s Lstar ε N) (mixedQnZ q s Lstar ε N)),
    MixedFrameOK (mixedQFrame ng q s Lstar ε N hne) N (mixedQRadix q ε N : ℝ) ε 0 CA (1 / 2)
      (Lstar + 1) ∧
    ∀ υ : ℝ, 0 ≤ υ → υ ≤ 1 / 10 → ∀ (b : (mixedQFrame ng q s Lstar ε N hne).L)
      (k : Fin 2 → ℤ), (∀ m, |(k m : ℝ)| ≤ N ^ υ) →
      (mixedQR0 q s ε N : ℝ) ^ s * |cupRow k ((mixedQFrame ng q s Lstar ε N hne).v b)| ≤
        N ^ (-(6 / 10 : ℝ))

/-! ## The smoothed Zeckendorf lower function -/

/-- The lower Zeckendorf function `x ↦ e(c · z_h(x))` of the circle coordinate. -/
def mixedQZLow (c : ℝ) (h : ℕ) (x : ℝ) : ℂ := eR (c * (costcZ mixedZeckA h x : ℝ))

/-- Its convolution with the normalized interval of radius `ρ`. -/
def mixedQZSmooth (c : ℝ) (h : ℕ) (ρ x : ℝ) : ℂ :=
  ((2 * ρ : ℝ) : ℂ)⁻¹ * ∫ t in (x - ρ)..(x + ρ), mixedQZLow c h t

/-- The right endpoints `αu + J^+_{h,c(u)}` (`u < q_h`) of the level-`h` arcs. -/
def mixedQZBreak (h : ℕ) (u : ℕ) : ℝ :=
  alpha mixedZeckA * u + Jright mixedZeckA h (cflag mixedZeckA h u)

/-- Paper: `cllt:mixed-translation`, case Q, "The result has modulus at most one and Lipschitz
constant `≤ 2N^{A_*}`. It differs only near … endpoints.": for `0 < ρ ≤ 1/4` the smoothed lower
function is `1`-periodic, bounded by one, Lipschitz with constant `ρ⁻¹`, and equals the lower
function at every `x` at distance `> ρ` (modulo `1`) from all endpoints. -/
def MixedQZSmoothStatement : Prop :=
  ∀ (c : ℝ) (h : ℕ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 / 4 →
    (∀ x, mixedQZSmooth c h ρ (x + 1) = mixedQZSmooth c h ρ x) ∧
    (∀ x, ‖mixedQZSmooth c h ρ x‖ ≤ 1) ∧
    (∀ x x', ‖mixedQZSmooth c h ρ x - mixedQZSmooth c h ρ x'‖ ≤ ρ⁻¹ * |x - x'|) ∧
    ∀ x, (∀ u < q mixedZeckA h, ρ < circleNorm (x - mixedQZBreak h u)) →
      mixedQZSmooth c h ρ x = mixedQZLow c h x

/-! ## The arc count -/

open Classical in
/-- Paper: `cllt:mixed-translation`, case Q, the arc discrepancy for the replacement of the
Zeckendorf lower functions (see the module docstring), in counting form. -/
def MixedQArcStatement : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ K : ℕ, 10 ^ 8 * (s + 1) ^ 6 * 4 ^ s ≤ K →
  ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ V : Polynomial ℝ, V.natDegree ≤ s →
    (∀ f : ℤ, 1 ≤ |(f : ℝ)| → |(f : ℝ)| ≤ N ^ (2 * (K : ℝ)) →
      N ^ (-(2 * (K : ℝ) ^ 4)) ≤ circleNorm ((f : ℝ) * V.coeff s)) →
  ∀ L : ℕ, N ^ ((K : ℝ) ^ 11) ≤ L → ∀ (A₀ : ℤ) (B : Finset ℝ),
    (((Finset.range L).filter (fun n : ℕ => ∃ b ∈ B,
      circleNorm (V.eval ((A₀ + n : ℤ) : ℝ) - b) ≤ N ^ (-mixedAstar s))).card : ℝ) ≤
      3 * B.card * N ^ (-mixedAstar s) * L

end GelfondSarnak.LocalLaws
