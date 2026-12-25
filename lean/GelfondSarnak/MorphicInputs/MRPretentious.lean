import GelfondSarnak.MorphicInputs.ShortIntervals

/-!
# The pretentious case of Matomäki–Radziwiłł Theorem 1.7, in mean square

Paper, proof of Lemma d:short-projected ("First treat frequency zero"): "On every band `[X,2X)`
with `X = c'N_j`, apply [MR, Theorem 1.7] to `f_j = a_jb`, `ρ = 1/20`, `h = H`, and
`δ = (log H)^{−1/2}`. … Outside proportion `O(H^{−δ/15} + X^{−δ⁴/10¹⁶})` the error is at most
`δ + C' log log H/log H + (log X)^{−ρ/36}`." The proof uses the theorem only through the mean
square of the error on the band, for fixed `H` and `X → ∞`, and the final estimate of the lemma
only needs a power of `log H` (the major arcs lose `W⁴ = (log H)^{2/5}` and the lemma claims
`(log H)^{−1/100}`; `W = (log H)^{1/10}`).

The form used in the proof of Theorem D is `MRPretentiousNear`, proved as
`Morphic.mrPretentiousNear_holds`: the mean square of the error in (11) of [MR, Theorem 1.7]
(arXiv:2007.04290v1) over the integers `x ∈ [X, 2X]` is at most `(C₁(log H)^{−1/2} + η)X`, for the
functions that are close to some `n^{is}` with `|s| < 1`. The complementary case is the theorem of
Matomäki, Radziwiłł and Tao [MRT 2015, Theorem A.1] together with Halász's theorem, both proved in
`LambertDigits` (`halasz_first_original_short_mean`, `halasz_general_mean_value`).

The short mean `h⁻¹∑_{x<n≤x+h} f(n)` is written out (it is `Morphic.shortMean f H x`).
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicInputs

noncomputable section

/-- The pretentious case of Matomäki–Radziwiłł,
arXiv:2007.04290v1, Theorem 1.7 with Definition 1.6, in mean square, only for the functions that
occur in the proof of Lemma d:short-projected: the functions `f`
that are close to some `n^{is}` with `|s| < 1` and far from every `n^{is}` with
`1 ≤ |s| ≤ 2X` (distance at least `B`, where `B` may depend on `H` and `η`). For these `f` the
minimizer `t_{f,X}` lies in `(−1, 1)`, and only `|t| < 1` is asserted. In the proof of the lemma `f = a_j b` and the distance bound for
`1 ≤ |s| ≤ 2X` is (d:unique-twist). Proved from `LambertDigits` as
`GelfondSarnak.Morphic.mrPretentiousNear_holds` in `Morphic/MRPretAssembly.lean`. -/
def MRPretentiousNear : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ H₁ : ℕ, 3 ≤ H₁ ∧ ∀ H : ℕ, H₁ ≤ H → ∀ η : ℝ, 0 < η →
    ∃ B : ℝ, ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      Morphic.CoprimeMultiplicative f → f 1 = 1 →
      (∀ s : ℝ, 1 ≤ |s| → |s| ≤ 2 * X → B ≤ mrDistSq X f s) →
      (∃ s : ℝ, |s| < 1 ∧ mrDistSq X f s ≤ Real.log (Real.log H)) →
      ∃ t : ℝ, |t| < 1 ∧
        ∑ x ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
            ‖(H : ℂ)⁻¹ * ∑ n ∈ Finset.Ioc x (x + H), f n -
              mrIntegralFactor x H t * mrMean f X t‖ ^ 2 ≤
          (C₁ / Real.sqrt (Real.log H) + η) * X

end

end GelfondSarnak.MorphicInputs
