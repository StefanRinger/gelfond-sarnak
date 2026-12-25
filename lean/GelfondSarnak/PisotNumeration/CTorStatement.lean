import GelfondSarnak.PisotNumeration.CAlgMatrix
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Quantitative torus probability: statements

Paper, Appendix `pisot.tex`, Section `c:geometry`: Lemmas `c:solenoid-code` (with
`c:code-formula`), `c:marker`, `c:separated-trials`, `c:window-reading`.

**Design (finite torus levels instead of the solenoid).** The paper works on the solenoid
`𝒮 = {(p_h) : A p_{h+1} = p_h}` with its Haar probability. Every statement used later involves
finitely many levels, so we work on the torus `V = 𝕋^d = UnitAddTorus (Fin d)` (power-basis
coordinates, lattice `ℤ[β] = ℤ^d`) with its Haar probability `volume`, on which `A = calgA β`
acts as a continuous, surjective, Haar-preserving endomorphism (`CTorEndoStatement`); the level
`h − j` point of a level-`h` point `q` is `A^j q`.

A *coding of depth `n`* of a point `q ∈ V` (`CTorCoding`) is the finite-level trace of a legal
two-sided coding of a solenoid point whose level-`h` coordinate is `q`, read from the cut `h`
down to the cut `h − n` (`c:code-formula`):
* the lift `(−r_h, y_h) ∈ ℝ^d` of `q`, with `0 ≤ r_h ≤ 1` and the stable coordinates
  `y_h = ∑_{i ≥ h} e_i A_s^{i−h} 1'` bounded by `⌊β⌋/(1 − |σ(β)|)` at every nonreal embedding;
* the legal word `e_{h−1} ⋯ e_{h−n}` (high first) with remainder
  `r_{h−n} = β^n r_h − val(e_{h−1} ⋯ e_{h−n}) ∈ [0, cap]`.
Every legal two-sided string gives such codings at all cuts and depths, and so does every
actual input `x ≥ 0` (`CTorCodeStatement`). "For every coding" in the paper becomes "for every
`CTorCoding`". The lift at the cut `h − j` is `A^j(−r_h, y_h) + val(e_{h−1} ⋯ e_{h−j})`
(`CTorCoding.liftAt`).

The statements:
* `CTorEndoStatement`: the torus endomorphism of `A` (`c:geometry`);
* `CTorCodeStatement`: the finite-level part of `c:solenoid-code` (actual inputs code `p(t)`,
  compatibility `A p_{h+1} = p_h` of codings, the remainder identity);
* `CTorMarkerStatement`: `c:marker`, Haar version for every coding;
* `CTorTrialsExact`, `CTorTrialsApprox`, `CTorTrialsPositive`, `CTorTrialsBad`:
  `c:separated-trials` on `V^m`, exactly for Haar measure and quantitatively for probability
  measures with small Fourier coefficients (exponential Markov counts);
* `CTorWindowStatement`: `c:window-reading` with exceptional set `O(Q^{−c})`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus

/-! ### Torus, boxes, grids, trigonometric polynomials -/

/-- The quotient map `ℝ^ι → 𝕋^ι = UnitAddTorus ι`. -/
def ctorProj {ι : Type*} (y : ι → ℝ) : UnitAddTorus ι := fun i => (y i : UnitAddCircle)

/-- The torus endomorphism `x ↦ Mx` of an integer matrix. -/
def ctorEndo {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) (x : UnitAddTorus ι) :
    UnitAddTorus ι :=
  fun i => ∑ j, M i j • x j

/-- The open box `{y : |y_i − a_i| < r}` in `ℝ^ι`. -/
def ctorBox {ι : Type*} (a : ι → ℝ) (r : ℝ) : Set (ι → ℝ) := {y | ∀ i, |y i - a i| < r}

/-- The half-open grid cell `∏_i [g_i/N, (g_i+1)/N)` of denominator `N`, as a subset of the
torus. -/
def ctorCell {ι : Type*} (N : ℕ) (g : ι → Fin N) : Set (UnitAddTorus ι) :=
  ctorProj '' {y | ∀ i, ((g i : ℕ) : ℝ) / N ≤ y i ∧ y i < ((g i : ℕ) + 1 : ℝ) / N}

/-- A trigonometric polynomial on `𝕋^ι`: a finite linear combination of characters. -/
def IsCTorTrig {ι : Type*} [Fintype ι] (f : C(UnitAddTorus ι, ℂ)) : Prop :=
  f ∈ Submodule.span ℂ (Set.range (mFourier (d := ι)))

/-- The Fourier hypothesis of `c:separated-trials`: the probability measure `ν` has nonzero
Fourier coefficients of size at most `Q^{−5}` through frequency `Q^η` (sup norm). -/
def CTorFourierSmall {ι : Type*} [Fintype ι] (ν : Measure (UnitAddTorus ι)) (Q η : ℝ) : Prop :=
  ∀ k : ι → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ η → ‖∫ x, mFourier k x ∂ν‖ ≤ Q ^ (-5 : ℝ)

open Classical in
/-- The number of trials `j` whose translated point `T^{e_j} x + τ_j` lies in `S`. -/
def ctorHits {X : Type*} [Add X] (T : X → X) {L : ℕ} (e : Fin L → ℕ) (τ : Fin L → X)
    (S : Set X) (x : X) : ℕ :=
  (Finset.univ.filter fun j => T^[e j] x + τ j ∈ S).card

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-! ### The torus `V`, the endomorphism `A` and the joint torus `V^m` -/

/-- The torus `V = (ℝ × E)/𝓛 = 𝕋^d` in power-basis coordinates. -/
abbrev CTorV : Type := UnitAddTorus (Fin (dimP β))

/-- The endomorphism `A` of `V`. -/
def ctorA : CTorV β → CTorV β := ctorEndo (calgA β)

/-- The joint torus `V^m` (coordinates `(a, i)`: point `a`, power-basis coordinate `i`). -/
abbrev CTorVm (m : ℕ) : Type := UnitAddTorus (Fin m × Fin (dimP β))

/-- The diagonal action of `A` on `V^m`, as a block-diagonal integer matrix. -/
def ctorAm (m : ℕ) : Matrix (Fin m × Fin (dimP β)) (Fin m × Fin (dimP β)) ℤ :=
  fun p q => if p.1 = q.1 then calgA β p.2 q.2 else 0

/-- The real coordinate vector of an element of `ℚ(β)` in the power basis. -/
def ctorVec (x : Fld β) : Fin (dimP β) → ℝ := fun k => ((pbasis β).basis.repr x k : ℝ)

/-! ### Codings -/

/-- Paper: c:code-formula, finite-level form. A coding of depth `n` of a point `q ∈ V` at a
cut `h`: the lift `(−r_h, y_h)` of `q` with `0 ≤ r_h ≤ 1` and bounded stable coordinates, the
legal word `e_{h−1} ⋯ e_{h−n}` (high first), and the remainder
`r_{h−n} = β^n r_h − val(e_{h−1} ⋯ e_{h−n}) ∈ [0, cap]`. -/
structure CTorCoding (q : CTorV β) (n : ℕ) where
  /-- The lift `(−r_h, y_h)` -/
  lift : Fin (dimP β) → ℝ
  proj_lift : ctorProj lift = q
  phys_nonpos : phys β lift ≤ 0
  neg_phys_le_one : -phys β lift ≤ 1
  conj_le : ∀ σ : Emb β, σ ≠ realEmb β →
    ‖conjF β σ lift‖ ≤ (⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹
  /-- The digits `e_{h−1}, …, e_{h−n}` -/
  word : List ℕ
  length_word : word.length = n
  legal_word : Legal β word
  rem_nonneg : 0 ≤ β ^ n * -phys β lift - hornerR β word
  rem_le_cap : β ^ n * -phys β lift - hornerR β word ≤ capAfter β 1 word

variable {β} in
/-- The lift `(−r_{h−j}, y_{h−j}) = A^j(−r_h, y_h) + val(e_{h−1} ⋯ e_{h−j})` at the cut `h − j`. -/
def CTorCoding.liftAt {q : CTorV β} {n : ℕ} (κ : CTorCoding β q n) (j : ℕ) :
    Fin (dimP β) → ℝ :=
  Amul^[j] κ.lift + ctorVec β (hornerK β (κ.word.take j))

/-! ### Statements -/

/-- Paper: c:geometry. `A` induces a continuous, surjective, Haar-measure-preserving
endomorphism of `V = 𝕋^d`, lifted by `Amul` on `ℝ^d`, acting on characters by `k ↦ kA`. -/
def CTorEndoStatement : Prop :=
  Continuous (ctorA β) ∧ Function.Surjective (ctorA β) ∧
    MeasurePreserving (ctorA β) volume volume ∧
    (∀ y : Fin (dimP β) → ℝ, ctorA β (ctorProj y) = ctorProj (Amul y)) ∧
    ∀ (k : Fin (dimP β) → ℤ) (x : CTorV β),
      mFourier k (ctorA β x) = mFourier (Matrix.vecMul k (calgA β)) x

/-- Paper: c:solenoid-code (finite-level part) with c:code-formula.
(a) an actual input `x ≥ 0` codes `p_h(x) = (−β^{−h}x, 0) (mod 𝓛)`: there is a coding of depth
`n ≤ h` whose word is the greedy word of `x` on the places `h − 1, …, h − n`, whose lifts are
`(−r_{h−j}(x), y_{h−j}(x))`;
(b) codings are compatible with `A p_{h+1} = p_h`: a coding of depth `j + n` of `q` induces a
coding of depth `n` of `A^j q` with lift `(−r_{h−j}, y_{h−j})` and the remaining word;
(c) the remainder identity `r_{h−j} = β^j r_h − val(e_{h−1} ⋯ e_{h−j}) ∈ [0, cap]`. -/
def CTorCodeStatement : Prop :=
  (∀ x : ℝ, 0 ≤ x → ∀ h n : ℕ, n ≤ h →
    ∃ κ : CTorCoding β (ctorProj (physPoint β (-(x / β ^ h)))) n,
      κ.word = (List.range n).map (fun j => digitAt β x (h - 1 - j)) ∧
      ∀ j, j ≤ n → phys β (κ.liftAt j) = -rh β x (h - j)) ∧
  (∀ (q : CTorV β) (j n : ℕ) (κ : CTorCoding β q (j + n)),
    ∃ κ' : CTorCoding β ((ctorA β)^[j] q) n, κ'.lift = κ.liftAt j ∧ κ'.word = κ.word.drop j) ∧
  (∀ (q : CTorV β) (n : ℕ) (κ : CTorCoding β q n) (j : ℕ), j ≤ n →
    -phys β (κ.liftAt j) = β ^ j * -phys β κ.lift - hornerR β (κ.word.take j) ∧
    0 ≤ -phys β (κ.liftAt j) ∧ -phys β (κ.liftAt j) ≤ capAfter β 1 (κ.word.take j))

/-- Paper: c:marker, Haar version. There are `J₀ ≥ 1`, nonempty open boxes
`\overline{U₀} ⊂ U₁ ⊂ V` (`U₁ = π(box(a, ε))`, `U₀ = π(box(a, ε/2))`, `ε ≤ 1/4`) and the affine
lift `Λ(π y) = A^{J₀} y + c₀` of `A^{J₀}` on `U₁` such that for every `y` in the box and
*every* coding of `π y` of depth `n ≥ J₀`, the lift at the cut `J₀` below is `Λ(π y)`;
moreover `δ < r_l < c_min/2` for the forced remainder `r_l = −phys Λ(π y)`. -/
def CTorMarkerStatement : Prop :=
  ∃ (J₀ : ℕ) (a : Fin (dimP β) → ℝ) (ε δ : ℝ) (c₀ : Fin (dimP β) → ℤ),
    1 ≤ J₀ ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 < δ ∧
    IsOpen (ctorProj '' ctorBox a (ε / 2)) ∧ IsOpen (ctorProj '' ctorBox a ε) ∧
    closure (ctorProj '' ctorBox a (ε / 2)) ⊆ ctorProj '' ctorBox a ε ∧
    0 < volume (ctorProj '' ctorBox a (ε / 2)) ∧
    ∀ y ∈ ctorBox a ε,
      (δ < -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) ∧
        ∀ c ∈ caps β, 2 * -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) < c) ∧
      ∀ n : ℕ, J₀ ≤ n → ∀ κ : CTorCoding β (ctorProj y) n,
        κ.liftAt J₀ = Amul^[J₀] y + fun k => (c₀ k : ℝ)

/-- Paper: c:separated-trials, exact Haar factorization. For finitely many trigonometric
polynomials `P_1, …, P_s` on `V^m` there is a gap `G` such that products of translated
evaluations at levels separated by `G` (depths `e_j = R − h_j`) have Haar integral equal to the
product of the constant terms. -/
def CTorTrialsExact : Prop :=
  ∀ (m s : ℕ) (P : Fin s → C(CTorVm β m, ℂ)), (∀ i, IsCTorTrig (P i)) →
    ∃ G : ℕ, ∀ (L : ℕ) (σ : Fin L → Fin s) (e : Fin L → ℕ),
      (∀ i j : Fin L, i < j → e i + G ≤ e j) → ∀ τ : Fin L → CTorVm β m,
        ∫ x, ∏ j, P (σ j) ((ctorEndo (ctorAm β m))^[e j] x + τ j) =
          ∏ j, ∫ x, P (σ j) x

/-- Paper: c:separated-trials, approximate laws. If a probability measure `ν` on `V^m` (the
law at level `R`) has nonzero Fourier coefficients `O(Q^{−5})` through `Q^η`, `Q = β^W`, the
identity holds with error `Q^{−4}` for trials at depths `0 ≤ R − h ≤ κW` (`κ < η`; the paper
uses `κ = η/2`, and `κ = 2` when `η ≥ 3`), after increasing the gap; `W ≥ W₀`. -/
def CTorTrialsApprox : Prop :=
  ∀ (m s : ℕ) (P : Fin s → C(CTorVm β m, ℂ)), (∀ i, IsCTorTrig (P i)) →
    ∀ η κ : ℝ, 0 < κ → κ < η →
      ∃ G W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ ν : Measure (CTorVm β m), IsProbabilityMeasure ν →
        CTorFourierSmall ν (β ^ W) η →
        ∀ (L : ℕ) (σ : Fin L → Fin s) (e : Fin L → ℕ),
          (∀ i j : Fin L, i < j → e i + G ≤ e j) → (∀ j, (e j : ℝ) ≤ κ * W) →
          ∀ τ : Fin L → CTorVm β m,
            ‖∫ x, ∏ j, P (σ j) ((ctorEndo (ctorAm β m))^[e j] x + τ j) ∂ν -
              ∏ j, ∫ x, P (σ j) x‖ ≤ ((β : ℝ) ^ W) ^ (-4 : ℝ)

/-- Paper: c:separated-trials, positive open events. A fixed open event `U` of positive Haar
measure occurs at a positive proportion `δ` of `L ≥ λW` separated trials, except on a set of
`ν`-mass `O(Q^{−c})`. -/
def CTorTrialsPositive : Prop :=
  ∀ (m : ℕ) (U : Set (CTorVm β m)), IsOpen U → 0 < volume U →
    ∀ η κ : ℝ, 0 < κ → κ < η →
      ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℕ, ∀ lam : ℝ, 0 < lam →
        ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
          ∀ ν : Measure (CTorVm β m), IsProbabilityMeasure ν → CTorFourierSmall ν (β ^ W) η →
          ∀ (L : ℕ) (e : Fin L → ℕ), (∀ i j : Fin L, i < j → e i + G ≤ e j) →
            (∀ j, (e j : ℝ) ≤ κ * W) → lam * W ≤ L → ∀ τ : Fin L → CTorVm β m,
              ν.real {x | (ctorHits (ctorEndo (ctorAm β m)) e τ U x : ℝ) < δ * L} ≤
                C * ((β : ℝ) ^ W) ^ (-c)

/-- Paper: c:separated-trials, small closed bad events. For every proportion `δ > 0` there
is `a > 0` such that a fixed closed event `K` of Haar measure `≤ a` occupies fewer than `δL` of
`L ≥ λW` separated trials, except on a set of `ν`-mass `O(Q^{−c})`. -/
def CTorTrialsBad : Prop :=
  ∀ (m : ℕ) (η κ : ℝ), 0 < κ → κ < η → ∀ δ : ℝ, 0 < δ →
    ∃ a : ℝ, 0 < a ∧ ∀ K : Set (CTorVm β m), IsClosed K → volume K ≤ ENNReal.ofReal a →
      ∃ G : ℕ, ∀ lam : ℝ, 0 < lam →
        ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
          ∀ ν : Measure (CTorVm β m), IsProbabilityMeasure ν → CTorFourierSmall ν (β ^ W) η →
          ∀ (L : ℕ) (e : Fin L → ℕ), (∀ i j : Fin L, i < j → e i + G ≤ e j) →
            (∀ j, (e j : ℝ) ≤ κ * W) → lam * W ≤ L → ∀ τ : Fin L → CTorVm β m,
              ν.real {x | δ * L ≤ (ctorHits (ctorEndo (ctorAm β m)) e τ K x : ℝ)} ≤
                C * ((β : ℝ) ^ W) ^ (-c)

/-- Paper: c:window-reading. With `Q = β^W`:
(a) the word on `[h − W, h)` of every coding of depth `2W` of `q = p_{h+W}` is determined,
uniformly for all points within `C'Q^{−10}` of `q`, except for `q` in a set of Haar measure
`O(Q^{−c})`;
(b) it can be read from the half-open grid of denominator `⌈Q^{10}⌉`: outside a union of grid
cells of Haar measure `O(Q^{−c})` the reading is valid for every compatible coding;
(c) two points within `C'β^{−10u}` at level `j + 2u` have the same digit at `j`, apart from a
set of first points of Haar measure `O(β^{−cu})`. -/
def CTorWindowStatement : Prop :=
  (∀ C' : ℝ, 0 ≤ C' → ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
    ∃ E : Set (CTorV β), volume E ≤ ENNReal.ofReal (C * ((β : ℝ) ^ W) ^ (-c)) ∧
      ∀ q ∉ E, ∃ w : List ℕ, ∀ q' : CTorV β,
        (∀ i, dist (q' i) (q i) ≤ C' * ((β : ℝ) ^ W) ^ (-10 : ℝ)) →
        ∀ κ : CTorCoding β q' (2 * W), κ.word.drop W = w) ∧
  (∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
    ∃ (read : (Fin (dimP β) → Fin ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊) → List ℕ)
      (bad : Set (Fin (dimP β) → Fin ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊)),
      volume (⋃ g ∈ bad, ctorCell ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ g) ≤
          ENNReal.ofReal (C * ((β : ℝ) ^ W) ^ (-c)) ∧
        ∀ g ∉ bad, ∀ q ∈ ctorCell ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ g,
          ∀ κ : CTorCoding β q (2 * W), κ.word.drop W = read g) ∧
  (∀ C' : ℝ, 0 ≤ C' → ∃ c C : ℝ, 0 < c ∧ ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u →
    ∃ E : Set (CTorV β), volume E ≤ ENNReal.ofReal (C * ((β : ℝ) ^ u) ^ (-c)) ∧
      ∀ q ∉ E, ∀ q' : CTorV β,
        (∀ i, dist (q' i) (q i) ≤ C' * ((β : ℝ) ^ u) ^ (-10 : ℝ)) →
        ∀ (κ : CTorCoding β q (2 * u)) (κ' : CTorCoding β q' (2 * u)),
          κ.word.getLast? = κ'.word.getLast?)

/-- Theorem C, case (P): all statements of this file, for a Pisot number `β` under weak
finiteness (which enters through the marker). -/
def CTorCodingStatements : Prop :=
  CTorEndoStatement β ∧ CTorCodeStatement β ∧ CTorMarkerStatement β ∧ CTorTrialsExact β ∧
    CTorTrialsApprox β ∧ CTorTrialsPositive β ∧ CTorTrialsBad β ∧ CTorWindowStatement β

end GelfondSarnak.PisotNumeration
