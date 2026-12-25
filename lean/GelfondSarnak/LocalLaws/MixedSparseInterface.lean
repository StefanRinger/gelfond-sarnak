import GelfondSarnak.LocalLaws.MixedStatements

/-!
# Mixed laws: the interface inside the proof of Lemma `cllt:sparse`

Paper, proof of Lemma `cllt:sparse` (`appendices/pisot-laws.tex`) splits into

* eq. `cllt:jointheight` and the bound for a nonzero partial sum, eq.
  `cllt:jointbaker` (Baker's theorem via
  `GelfondSarnak.Baker.bakerGoldenWeak_holds`): `MixedSparseBakerStatement` below;
* the compulsory cluster, the cost of the remaining heights, eq. `cllt:jointcount`, and the
  final count: the implication `MixedSparseBakerStatement → MixedSparseStatement`.

Deviation from the paper: eq. `cllt:jointbaker` is stated with `(log L)^κ` for some fixed
`κ > 0` in place of `log L`. The proved Baker input `Baker.BakerGoldenWeakStatement` carries
the additional factors `(log(log(M+2)+2))^a (log(|h|+|j|+2))^b`, which are `O((log L)^{a+b})`
here. The cluster argument needs only a fixed exponent: with
`t₀ = ⌊δ₀ log L / (100 κ log log L)⌋` the cluster still has width `≤ L^{δ₀/4}`, and the constant
`c` of Lemma `cllt:sparse` then depends on `κ` (that is, on the fixed data). The statement of
Lemma `cllt:sparse` itself is unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

/-- Paper: proof of Lemma `cllt:sparse`, eqs. `cllt:jointheight` and `cllt:jointbaker`.
With `D = D₁ = ⌊exp((log L)³)⌋`, for every real `L ≥ L₀`:

1. (`cllt:jointheight`) every admissible mode satisfies `D^{-2} e^{-H} ≤ |λ| ≤ D² e^{-H}`;
2. (`cllt:jointbaker`, with `(log L)^κ` for `log L`, see the module docstring) every nonzero sum
   `V` of `n` admissible modes, `1 ≤ n ≤ C₀ log L`, repetitions allowed, whose heights lie in
   `[H_min, H_max]`, satisfies `|V| ≥ e^{-H_min} exp(-C ((H_max − H_min) + log D) (log L)^κ)`.

The constants `C, κ` depend only on `q` and `η`; `L₀` depends also on `C₀`. -/
def MixedSparseBakerStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ η : ℝ, 0 < η → η < 1 / 4 →
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ C₀ : ℝ, 0 < C₀ → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      (∀ μ : MixedMode, μ.Admissible q η L →
        ((mixedD1 L : ℝ) ^ 2)⁻¹ * Real.exp (-(μ.height q)) ≤ |μ.freq q| ∧
          |μ.freq q| ≤ (mixedD1 L : ℝ) ^ 2 * Real.exp (-(μ.height q))) ∧
      (∀ (n : ℕ) (μ : Fin n → MixedMode), 1 ≤ n → (n : ℝ) ≤ C₀ * Real.log L →
        (∀ i, (μ i).Admissible q η L) →
        ∀ Hmin Hmax : ℝ, (∀ i, Hmin ≤ (μ i).height q ∧ (μ i).height q ≤ Hmax) →
        ∑ i, (μ i).freq q ≠ 0 →
          Real.exp (-Hmin) *
              Real.exp (-(C * ((Hmax - Hmin) + Real.log (mixedD1 L)) * Real.log L ^ κ)) ≤
            |∑ i, (μ i).freq q|)

end GelfondSarnak.LocalLaws
