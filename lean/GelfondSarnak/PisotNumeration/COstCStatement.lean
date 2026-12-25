import GelfondSarnak.PisotNumeration.COstStatement
import GelfondSarnak.PisotNumeration.CCubeStatement

/-!
# The marked Ostrowski cube and the Ostrowski lower directions: statements

Paper, Appendix `pisot.tex`, Section `c:ostrowski-geometry`:
* `COstDirectionsStmt`: Lemma `c:ostrowski-directions` (Ostrowski lower directions);
* `COstCubeStmt`: Lemma `c:ostrowski-cube` (marked Ostrowski cube).

Conventions (as in `COstStatement.lean`): a point of `𝕋` is a real number read modulo `1`, a
point of `𝕋²` a point of `ℝ²` modulo `ℤ²`; Haar probability on `𝕋^s` is Lebesgue measure on
`[0,1)^s`; an arc of `𝕋` of length `ℓ ∈ [0,1]` is `{x : {x − b} < ℓ}`; a translated square of
side `u` in `𝕋²` is `{y : {y_k − y₀_k} < u, k = 0, 1}`; `‖·‖` on `𝕋` is the distance to `ℤ`,
on `𝕋²` the sup norm of the two coordinate distances; `|k|` on `ℤ²` is the sup norm.

**Directions.** The lemma is stated for arbitrary `Q ≥ 1` and `H ∈ ℕ` (the paper takes
`Q = N^ε`, `H = ⌈log_Q N⌉`); `h_r` is the first index with `q_{h_r} ≥ Q^r`, `T = ⌈Q^{10000}⌉`,
`[n] = {1, …, n}`. The velocities are a family `v : ι → ℝ` with a distinguished index `g`,
`v = v_g`. "A probability on `p ∈ [⌈Q^{7000}⌉]`" is realized as the uniform probability on a
nonempty finite set `E ⊆ [⌈Q^{7000}⌉]` (a particular probability), and the probability of
`(p − p')v ∈ I` for independent `p, p'` is `#{(p,p') ∈ E² : (p−p')v ∈ I}/#E²`. All implied
constants depend only on `A`.

**Cube.** The cube order `a ≥ 2` of the paper is `J + 1` with `J ≥ 1` (the cube variable is
`z ∈ 𝕋^{J}`). The exponent `c(a, r)` may depend on `α` (through `A` and the density data), `J`
and `r` only; the implied constant in addition on the mass bound `M` and the arc constant `C₁`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset MeasureTheory Matrix

/-! ### Common notation -/

open Classical in
/-- The first index `h` with `X ≤ q_h` (it exists for bounded partial quotients; `0` if not). -/
def costcFirst (a : ℕ → ℕ) (X : ℝ) : ℕ :=
  if hx : ∃ h, X ≤ (q a h : ℝ) then Nat.find hx else 0

/-! ### Lemma c:ostrowski-directions -/

/-- `⌈Q^{7000}⌉`, the range of the direction samples `p`. -/
def costcP (Q : ℝ) : ℕ := ⌈Q ^ (7000 : ℝ)⌉₊

/-- `T = ⌈Q^{10000}⌉`. -/
def costcT (Q : ℝ) : ℕ := ⌈Q ^ (10000 : ℝ)⌉₊

/-- The three tests of c:ostrowski-directions:
`‖k v_i‖ ≥ Q^{-3000}` (`0 < |k| ≤ Q^{600}`);
`‖k v_i + l v‖ ≥ Q^{-3000}` (`i ≠ g`, `0 < |k|, |l| ≤ Q^{600}`);
`‖(k·l_{h_r}) v_i + l v‖ ≥ Q^{-3000}` (`100 ≤ r ≤ H`, `0 < |k| ≤ Q^{30}`, `|l| ≤ Q^{30}`). -/
def DirTests (a : ℕ → ℕ) (Q : ℝ) (H : ℕ) {ι : Type} (v : ι → ℝ) (g : ι) : Prop :=
  (∀ (i : ι) (k : ℤ), k ≠ 0 → |(k : ℝ)| ≤ Q ^ (600 : ℝ) →
      Q ^ (-3000 : ℝ) ≤ distZ (k * v i)) ∧
  (∀ i : ι, i ≠ g → ∀ k l : ℤ, k ≠ 0 → |(k : ℝ)| ≤ Q ^ (600 : ℝ) → l ≠ 0 →
      |(l : ℝ)| ≤ Q ^ (600 : ℝ) → Q ^ (-3000 : ℝ) ≤ distZ (k * v i + l * v g)) ∧
  (∀ r : ℕ, 100 ≤ r → r ≤ H → ∀ (i : ι) (k : Fin 2 → ℤ) (l : ℤ), k ≠ 0 →
      (‖k‖ : ℝ) ≤ Q ^ (30 : ℝ) → |(l : ℝ)| ≤ Q ^ (30 : ℝ) →
      Q ^ (-3000 : ℝ) ≤
        distZ (((k ⬝ᵥ lInt a (costcFirst a (Q ^ r)) : ℤ) : ℝ) * v i + l * v g))

/-- For the uniform probability on `E`, the probability that `(p − p')v` lies in the arc
`[b, b + ℓ)` for independent `p, p'`. -/
def pairProb (E : Finset ℕ) (v b ℓ : ℝ) : ℝ :=
  (((E ×ˢ E).filter (fun pp : ℕ × ℕ => Int.fract (((pp.1 : ℝ) - pp.2) * v - b) < ℓ)).card : ℝ) /
    (E.card : ℝ) ^ 2

/-- A direction law for the slope `w ∈ 𝕋^κ` (coordinates `w k`): the uniform probability on a
nonempty `E ⊆ [P]` with `‖(p − p')w‖ ≤ Δ` for all `p, p' ∈ E` and
`Pr((p − p')v ∈ I) ≤ B` for every arc `|I| = Δ`. -/
def DirLaw {κ : Type} (P : ℕ) (w : κ → ℝ) (v Δ B : ℝ) : Prop :=
  ∃ E : Finset ℕ, E.Nonempty ∧ E ⊆ Finset.Icc 1 P ∧
    (∀ p ∈ E, ∀ p' ∈ E, ∀ k, distZ (((p : ℝ) - p') * w k) ≤ Δ) ∧
    ∀ b : ℝ, pairProb E v b Δ ≤ B

/-- `L_h x = (q_{h-1} x, q_h x)`, coordinates of a point of `𝕋²`. -/
def costcL (a : ℕ → ℕ) (h : ℕ) (x : ℝ) : Fin 2 → ℝ := fun k => x * lvec a h k

/-- Paper: c:ostrowski-directions (Ostrowski lower directions). Under the three tests, for
`Q^{-1/10} ≤ σ ≤ 1`, `Δ = σ/Q`, every discarded slope `w = v_i` (`i ≠ g`) or
`w = L_{h_r} v_i` (`2 ≤ r ≤ H`) has a direction law on `[⌈Q^{7000}⌉]` with
`Pr((p − p')v ∈ I) ≤ C σ^{-2} Δ`; uniform `t ∈ [T]` gives discrepancy `≤ C Q^{-300}` for `t v_i`
and mass `≤ C Δ²` on every translated square of side in `[Δ, 10Δ]` for `t L_{h_r} v_i`. -/
def COstDirectionsStmt : Prop :=
  ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℕ), Bounded a A → ∀ Q : ℝ, 1 ≤ Q → ∀ (H : ℕ)
    {ι : Type} (v : ι → ℝ) (g : ι), DirTests a Q H v g →
    (∀ σ : ℝ, Q ^ (-(1 / 10) : ℝ) ≤ σ → σ ≤ 1 →
      (∀ i : ι, i ≠ g →
        DirLaw (costcP Q) (fun _ : Fin 1 => v i) (v g) (σ / Q) (C * σ ^ (-2 : ℤ) * (σ / Q))) ∧
      ∀ r : ℕ, 2 ≤ r → r ≤ H → ∀ i : ι,
        DirLaw (costcP Q) (costcL a (costcFirst a (Q ^ r)) (v i)) (v g) (σ / Q)
          (C * σ ^ (-2 : ℤ) * (σ / Q))) ∧
    (∀ (i : ι) (b ℓ : ℝ), 0 ≤ ℓ → ℓ ≤ 1 →
      |((((Finset.Icc 1 (costcT Q)).filter
          (fun t : ℕ => Int.fract ((t : ℝ) * v i - b) < ℓ)).card : ℝ) / costcT Q) - ℓ| ≤
        C * Q ^ (-300 : ℝ)) ∧
    ∀ r : ℕ, 2 ≤ r → r ≤ H → ∀ (i : ι) (σ : ℝ), Q ^ (-(1 / 10) : ℝ) ≤ σ → σ ≤ 1 →
      ∀ u : ℝ, σ / Q ≤ u → u ≤ 10 * (σ / Q) → ∀ y : Fin 2 → ℝ,
        (((Finset.Icc 1 (costcT Q)).filter (fun t : ℕ => ∀ k : Fin 2,
            Int.fract ((t : ℝ) * costcL a (costcFirst a (Q ^ r)) (v i) k - y k) < u)).card : ℝ) /
          costcT Q ≤ C * (σ / Q) ^ 2

/-! ### Lemma c:ostrowski-cube -/

/-- `Z_h(x) = ∑_{i<h} d_i(x)` for the circle digits. -/
def costcZ (a : ℕ → ℕ) (h : ℕ) (x : ℝ) : ℕ := ∑ i ∈ range h, circDigit a i x

/-- `B_c(y) = ∏_{j<r} e(θ_j Z_h(y + c_j))`. -/
def costcB (a : ℕ → ℕ) (h : ℕ) {r : ℕ} (θ c : Fin r → ℝ) (y : ℝ) : ℂ :=
  ∏ j, eR (θ j * (costcZ a h (y + c j) : ℝ))

/-- The cube product `∏_{ξ ∈ {0,1}^J} 𝒞^{|ξ|} B_c(y + ξ·z)`. -/
def costcCubeProd (a : ℕ → ℕ) (h : ℕ) {r J : ℕ} (θ c : Fin r → ℝ) (z : Fin J → ℝ) (y : ℝ) : ℂ :=
  ∏ ξ : Fin J → Bool,
    ccubeConj (ccubeWeight ξ) (costcB a h θ c (y + ∑ l, if ξ l then z l else 0))

/-- `𝒜(c) = ∫_{𝕋^J} |∫_𝕋 ∏_ξ 𝒞^{|ξ|} B_c(y + ξ·z) dy| dz`. -/
def costcCubeA (a : ℕ → ℕ) (h : ℕ) {r : ℕ} (θ c : Fin r → ℝ) (J : ℕ) : ℝ :=
  ∫ z in Set.pi Set.univ (fun _ : Fin J => Set.Ico (0 : ℝ) 1),
    ‖∫ y in Set.Ico (0 : ℝ) 1, costcCubeProd a h θ c z y‖

/-- The offsets of c:ostrowski-cube: a finite measure of mass `≤ M` on `c ∈ 𝕋^r` with `c_0 = 0`
a.e., each `c_j`, `j > 0`, having arc bounds `μ(c_j ∈ I) ≤ C₁(|I| + Q^{-3})`. -/
def CubeOffsetLaw (r : ℕ) (Q M C₁ : ℝ) (μ : Measure (Fin r → ℝ)) : Prop :=
  IsFiniteMeasure μ ∧ μ Set.univ ≤ ENNReal.ofReal M ∧
    (∀ᵐ c ∂μ, ∀ j : Fin r, j.val = 0 → c j = 0) ∧
    ∀ j : Fin r, j.val ≠ 0 → ∀ b ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 →
      μ {c | Int.fract (c j - b) < ℓ} ≤ ENNReal.ofReal (C₁ * (ℓ + Q ^ (-3 : ℝ)))

/-- Paper: c:ostrowski-cube (marked Ostrowski cube). Under c:ostrowski-density, for `h` the
first index with `q_h ≥ Q`, cube order `a = J + 1 ≥ 2`, `r ≥ 1`: there is `c(a, r) > 0` such that
for offset laws of bounded mass with arc bounds `O(|I| + Q^{-3})`,
`𝔼 𝒜(c) ≪ Q^{-c(a,r) ‖d_α θ_0‖²}`, uniformly in `Q` and the frequencies `θ`. -/
def COstCubeStmt : Prop :=
  ∀ (a : ℕ → ℕ) (A : ℕ), Bounded a A → DensityCondition a A →
    ∀ (J r : ℕ) (hr : 1 ≤ r), 1 ≤ J → ∃ κ : ℝ, 0 < κ ∧ ∀ M C₁ : ℝ, ∃ C : ℝ,
      ∀ Q : ℝ, 1 ≤ Q → ∀ (θ : Fin r → ℝ) (μ : Measure (Fin r → ℝ)), CubeOffsetLaw r Q M C₁ μ →
        ∫ c, costcCubeA a (costcFirst a Q) θ c J ∂μ ≤
          C * Q ^ (-(κ * distZ ((dAlpha a A : ℝ) * θ ⟨0, hr⟩) ^ 2))

end GelfondSarnak.PisotNumeration.COst
