import GelfondSarnak.LocalLaws.Statements
import GelfondSarnak.PisotNumeration.CTorStatement
import GelfondSarnak.PisotNumeration.CRankStatement

/-!
# Statements for the inner comparison of Theorem `cllt:pllt`

Paper, `appendices/pisot-laws.tex`, Section `cllt:pisot-inner` ("Comparison on a growing number
of inner digits"). This file only contains definitions and two statements; they are
proved in the files `LocalLaws/RankGrid*.lean`.

* `PlltInnerPhaseStatement`: (cllt:pinner) and (cllt:pinnerphase) (paragraph
  "Nonzero modes"): the norm bounds for the ordinary frequency `λ` of a product of torus modes,
  and the exponential sum bound on both samples for a polynomial phase whose leading
  coefficient is `λ' + (k·α + q)/T₁`.
* `PlltDigitReadoutStatement`: the paragraph "The rank displacement" and the first paragraph
  of "Grids and products": every inner digit `a_i(v)`, `w ≤ i < h − w`, is approximated in
  mean, on both samples and for the model `U`, by one trigonometric polynomial evaluated at
  the torus point `p_{i+2u}(v/c)` (resp. `p_{i+2u}(U)`), with mean absolute error `O(H^{−c})`,
  `H = β^u`.

Parameters as in the paper: `L = s log_β X`, `t = log L`, `u = ⌈t⁵⌉`, `w = ⌈t⁹⌉`, `h = ⌈L⌉`,
`H = β^u`; the height of the digit `i` is `ℓ_i = i + 2u`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets MeasureTheory

/-! ### Samples, model and parameters -/

/-- The normalized sample mean `E_X F = (∑_{1 ≤ n ≤ X} h(n)F(n))/B(X)` of a real function, `h = 1`
or `h = 1_prime`, `B(X) = ⌊X⌋` or `π(X)` (the normalization of `plawProb`). -/
def plawMean (primeStarts : Bool) (X : ℝ) (F : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (mainSamplingWeight primeStarts).value n * F n) /
    (mainBaseline ⌊X⌋₊ primeStarts : ℝ)

/-- The normalized sample mean of a complex function. -/
def plawExpect (primeStarts : Bool) (X : ℝ) (F : ℕ → ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((mainSamplingWeight primeStarts).value n : ℂ) * F n) /
    (mainBaseline ⌊X⌋₊ primeStarts : ℂ)

/-- The model mean `E F(U)` for `U` uniform on the real interval `[0, β^h)`. -/
def modelMean (β : ℝ) (h : ℕ) (F : ℝ → ℝ) : ℝ :=
  (β ^ h)⁻¹ * ∫ x in Set.Ico 0 (β ^ h), F x

/-- `t = log L`, `L = s log_β X`. -/
def innerT (β : ℝ) (s : ℕ) (X : ℝ) : ℝ := Real.log (plawL β s X)

/-- The auxiliary parameter `u = ⌈t⁵⌉`. -/
def innerU (β : ℝ) (s : ℕ) (X : ℝ) : ℕ := ⌈innerT β s X ^ 5⌉₊

/-- The boundary width `w = ⌈t⁹⌉`. -/
def innerW (β : ℝ) (s : ℕ) (X : ℝ) : ℕ := ⌈innerT β s X ^ 9⌉₊

/-- The number of model digits `h = ⌈L⌉`. -/
def innerLen (β : ℝ) (s : ℕ) (X : ℝ) : ℕ := ⌈plawL β s X⌉₊

/-- `H = β^u`. -/
def innerH (β : ℝ) (s : ℕ) (X : ℝ) : ℝ := β ^ innerU β s X

/-- The rank digit `d_i(v)` of `v ≥ 0` at the place `i`: the digit of the rank object word of
`v` (`crankObjOf`, high digit first) at the place `i`, zero above its length. -/
def rankDigitAt (β : ℝ) (m : ℝ → ℕ) (v : ℕ) (i : ℕ) : ℕ :=
  (crankObjOf β m v).1.reverse.getD i 0

variable (β : ℝ) [Fact (IsIntegral ℤ β)]

/-- The torus point `p_ℓ(x) = (−β^{−ℓ}x, 0) (mod 𝓛)` at the level `ℓ`, in power-basis
coordinates (as in `CTorCodeStatement`). -/
def torPt (ℓ : ℕ) (x : ℝ) : CTorV β := ctorProj (physPoint β (-(x / β ^ ℓ)))

/-- The ordinary frequency `ξ(k) = ∑_p k_p η_p` of the torus mode `k`: `e(k·p_ℓ(x)) =
e(−xξ(k)β^{−ℓ})`; `η_p` is the trace dual basis (Paper, (c:trace-dual)). -/
def modeFreq (k : Fin (dimP β) → ℤ) : ℝ := ∑ p, (k p : ℝ) * eta β p

/-- The trigonometric polynomial `∑_{‖k‖_∞ ≤ K} a_k e(k·q)` on `V = 𝕋^d`. -/
def trigEval (K : ℕ) (coef : (Fin (dimP β) → ℤ) → ℂ) (q : CTorV β) : ℂ :=
  ∑ k ∈ torusBox K, coef k * UnitAddTorus.mFourier k q

/-- The two digit systems of `cllt:pllt`, with their scale `c`: the genuine greedy digits
`e_i(v)` with `c = 1`, or the rank digits `d_i(v)` of a rank system with positive multiplicities
at the reachable caps and the exact eventual trace hypothesis (c:rank-trace) with
`c ∈ ℚ(β)`, `c > 0` (as in `PlltScore`; the terminal table does not enter the digits). -/
def PlltDigitSystem (a : ℕ → ℕ → ℕ) (c : ℝ) : Prop :=
  (a = (fun (v : ℕ) (i : ℕ) => digitAt β (v : ℝ) i) ∧ c = 1) ∨
    ∃ (m : ℝ → ℕ) (c' : Fld β), (∀ y ∈ caps β, 0 < m y) ∧ 0 < (c' : ℝ) ∧ CRankTrace β m c' ∧
      a = rankDigitAt β m ∧ c = (c' : ℝ)

/-! ### Statement 1: (cllt:pinner) and (cllt:pinnerphase) -/

/-- Paper: Section `cllt:pisot-inner`, paragraph "Nonzero modes", (cllt:pinner) and
(cllt:pinnerphase).

(i) (cllt:pinner), in the general form of its proof. For modes `k_ν ∈ ℤ^d`, `‖k_ν‖_∞ ≤ K`, at
heights `ℓ_lo ≤ ℓ_ν ≤ ℓ_hi` (`ν < j`, `j ≥ 1`), the ordinary frequency
`λ = ∑_ν ξ(k_ν)β^{−ℓ_ν}` satisfies `|λ| ≤ CjKβ^{−ℓ_lo}`, and if `λ ≠ 0` then
`β^{−ℓ_hi} ≤ C(jK)^{d−1}|λ|` ("multiply `λ` by `β^{ℓ_max}` … the nonzero norm … gives the bound,
including when `β` is a non-unit"). The paper's sign `λ = −∑…` is immaterial.

(ii) (cllt:pinnerphase), in the form used: the class indicator and the additional mode
`k·t(n)` of (cllt:inner-tori) enter only through the leading coefficient
`A₀λ/c + k_s·α/T₁ + 1_{s=1}q/T₁` of the phase. For every `s ≥ 1` and every exponent `A ≥ 0`
there are `c₁ > 0`, `C`, `X₀` such that for `X ≥ X₀`, every modulus `1 ≤ T₁ ≤ H^A`, all
integers `q`, `k_p` with `|k_p| ≤ H^A` (`α = (β, …, β^{d−1})`), every real `λ'` with
`β^{−h+w}H^{−A} ≤ |λ'| ≤ β^{−w}H^A` and every real polynomial `Q` of degree `≤ s` with
`Q_s = λ' + (∑_p k_pβ^{p+1} + q)/T₁`, on both samples, `|E_X e(Q(n))| ≤ C exp(−c₁w)`.
No condition is put on the lower coefficients of `Q` (the paper: "No bound on the lower
coefficients, including the constant from `b`, has been used"). The range of `λ'` is the one
that (i) gives for `A₀λ/c` with heights in `[w + 2u, h − w + 2u)`, `j ≤ J` and `K ≤ H^{O(1)}`;
a common denominator writes the class phase `q/T` and the mode `k·α/T'` over one `T₁`. -/
def PlltInnerPhaseStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
    (∃ C : ℝ, 1 ≤ C ∧ ∀ (j K : ℕ) (ℓ : Fin j → ℕ) (k : Fin j → Fin (dimP β) → ℤ)
        (ℓlo ℓhi : ℕ), 1 ≤ j → 1 ≤ K → (∀ ν p, |k ν p| ≤ (K : ℤ)) →
        (∀ ν, ℓlo ≤ ℓ ν ∧ ℓ ν ≤ ℓhi) →
        |∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹| ≤ C * j * K * (β ^ ℓlo)⁻¹ ∧
        (∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹ ≠ 0 →
          (β ^ ℓhi)⁻¹ ≤ C * ((j : ℝ) * K) ^ (dimP β - 1) *
            |∑ ν, modeFreq β (k ν) * (β ^ ℓ ν)⁻¹|)) ∧
    ∀ s : ℕ, 1 ≤ s → ∀ A : ℝ, 0 ≤ A →
    ∃ c₁ C X₀ : ℝ, 0 < c₁ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (T₁ : ℕ) (q : ℤ) (k : Fin (dimP β - 1) → ℤ) (lam : ℝ) (Q : Polynomial ℝ),
        1 ≤ T₁ → (T₁ : ℝ) ≤ innerH β s X ^ A →
        (∀ p, (|k p| : ℝ) ≤ innerH β s X ^ A) →
        (β ^ innerLen β s X)⁻¹ * β ^ innerW β s X * (innerH β s X ^ A)⁻¹ ≤ |lam| →
        |lam| ≤ (β ^ innerW β s X)⁻¹ * innerH β s X ^ A →
        Q.natDegree ≤ s →
        Q.coeff s = lam + ((∑ p, (k p : ℝ) * β ^ ((p : ℕ) + 1)) + q) / T₁ →
        ∀ primeStarts : Bool,
          ‖plawExpect primeStarts X (fun n => e (Q.eval (n : ℝ)))‖ ≤
            C * Real.exp (-c₁ * innerW β s X)

/-! ### Statement 2: the smoothed digit readouts -/

/-- Paper: Section `cllt:pisot-inner`, paragraph "The rank displacement" and the first
paragraph of "Grids and products" ("the mean absolute digit replacement error is
`O(H^{−c₁₆})` in all three measures, including the rank displacement above").

For a nonintegral Pisot number `β`, a digit system `(a, c)` (`PlltDigitSystem`: genuine digits
with `c = 1`, or rank digits with the trace coefficient `c`), an integer-valued `P` of degree
`s ≥ 1` with positive leading coefficient and `C₀`, there are constants `A`, `c₁ > 0`, `C` and
`X₀` such that for `X ≥ X₀` and every inner place `w ≤ i < h − w` there is one trigonometric
polynomial `f = ∑_{‖k‖_∞ ≤ ⌈H^A⌉} a_k e(k·q)` on `V = 𝕋^d` with `∑|a_k| ≤ H^A` and
`|f| ≤ ⌊β⌋` such that:
* on both samples and for every integer `0 ≤ b ≤ C₀X^s`, with `v = P(n) + b`,
  `E_X|a_i(v) − f(p_{i+2u}(v/c))| ≤ CH^{−c₁}` (negative `v` read as `0`, the zero completion);
* for `U` uniform on `[0, β^h)` with its genuine digits `e_i(U)`,
  `E|e_i(U) − f(p_{i+2u}(U))| ≤ CH^{−c₁}`, the integrand being integrable on `[0, β^h)`.
The same `f` serves both samples, all shifts `b` and the model (in the paper `f` is the Fejér
smoothing at `K₀' = ⌈H^{100(d+1)}⌉` of the grid reading of Lemma `c:window-reading` at the
parameter `u`; here only its properties are stated). -/
def PlltDigitReadoutStatement : Prop :=
  ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β → (∀ n : ℤ, (n : ℝ) ≠ β) →
  ∀ (a : ℕ → ℕ → ℕ) (c : ℝ), PlltDigitSystem β a c →
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
  ∀ C₀ : ℝ,
  ∃ A c₁ C X₀ : ℝ, 0 < c₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ i : ℕ, innerW β P.natDegree X ≤ i → i + innerW β P.natDegree X < innerLen β P.natDegree X →
      ∃ coef : (Fin (dimP β) → ℤ) → ℂ,
        ∑ k ∈ torusBox ⌈innerH β P.natDegree X ^ A⌉₊, ‖coef k‖ ≤ innerH β P.natDegree X ^ A ∧
        (∀ q, ‖trigEval β ⌈innerH β P.natDegree X ^ A⌉₊ coef q‖ ≤ ⌊β⌋₊) ∧
        (∀ (primeStarts : Bool) (b : ℕ), (b : ℝ) ≤ C₀ * X ^ P.natDegree →
          plawMean primeStarts X (fun n =>
            ‖((a (intEval P n + b).toNat i : ℕ) : ℂ) -
              trigEval β ⌈innerH β P.natDegree X ^ A⌉₊ coef
                (torPt β (i + 2 * innerU β P.natDegree X)
                  (((intEval P n + b : ℤ) : ℝ) / c))‖) ≤
            C * (innerH β P.natDegree X) ^ (-c₁)) ∧
        IntegrableOn (fun x : ℝ =>
            ‖((digitAt β x i : ℕ) : ℂ) -
              trigEval β ⌈innerH β P.natDegree X ^ A⌉₊ coef
                (torPt β (i + 2 * innerU β P.natDegree X) x)‖)
          (Set.Ico 0 (β ^ innerLen β P.natDegree X)) ∧
        modelMean β (innerLen β P.natDegree X) (fun x =>
            ‖((digitAt β x i : ℕ) : ℂ) -
              trigEval β ⌈innerH β P.natDegree X ^ A⌉₊ coef
                (torPt β (i + 2 * innerU β P.natDegree X) x)‖) ≤
          C * (innerH β P.natDegree X) ^ (-c₁)

end GelfondSarnak.LocalLaws
