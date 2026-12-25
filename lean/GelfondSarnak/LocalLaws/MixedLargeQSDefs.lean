import GelfondSarnak.LocalLaws.MixedLargeQLocB

/-!
# Mixed character bounds, case Q: shared definitions of the sampling side

Paper, Appendix `pisot-laws.tex`, Sections `cllt:mixed-translation` and `cllt:mixed-tests`,
case Q. Definitions used by the sampling side (`MixedSamplingStatementQ`) and the target
statements of its blocks:

* `mixedQD0`: `D₀ = T_*/R = Q^{h_* − ⌈(1/4) log_Q N⌉}` (`1` for `s = 1`, `R_0^s [1/5]^+/R` for
  `s ≥ 2`);
* `mixedQOmega`: the integral slope `Ω_i(x) = d P_{i0}'(x)` of `cllt:jointlow`, with
  `d = B₀ D₀ u` and `P_{i0}(z) = P(m_i(y + z))`, i.e. `B₀ D₀ u m_i P'(m_i(y + x))`;
* `MixedQSlopeMassStatementI`, `MixedQSlopeMassStatementII`: the paragraph "Slope and
  original-offset tests in case Q" (failure mass `O(Q^{-10})` of the slope tests, uniformly per
  Type I multiplier and on average over the varied Type II multiplier, per outer variable `x`),
  for an abstract weight with the mean property `cllt:jointweight` (rational `β` with
  denominator dividing `M_b`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration

/-- Paper: `cllt:mixed-translation`, case Q: `D₀ = T_*/R = Q^{h_* − ⌈(1/4) log_Q N⌉}`, that is
`D₀ = 1` for `s = 1` and `D₀ = R_0^s [1/5]^+ / R` for `s ≥ 2`. -/
def mixedQD0 (q s : ℕ) (ε N : ℝ) : ℕ :=
  mixedQRadix q ε N ^ (mixedQHstar q s ε N - mixedQExp q ε N (1 / 4))

/-- Paper: `cllt:mixed-tests`, eq. `cllt:jointlow`: the slope `Ω_i(x) = d P_{i0}'(x)` with
`d = B₀ D₀ u` and `P_{i0}(z) = P(m_i(y + z))`, i.e. `B₀ D₀ u m_i P'(m_i(y + x))`, as an integer
(the floor of the rational value; the value is integral when `B₀ P ∈ ℤ[X]`). -/
def mixedQOmega (P : Polynomial ℚ) (B₀ D₀ : ℕ) (u m y x : ℤ) : ℤ :=
  ⌊(B₀ : ℚ) * D₀ * u * m * P.derivative.eval ((m : ℚ) * ((y : ℚ) + x))⌋

open Classical in
/-- Paper: `cllt:mixed-tests`, "Slope and original-offset tests in case Q", Type I (`g = 1`):
"We prove the exclusions … uniformly per Type I multiplier. … in Type I fix `m₁, x` and vary
`y'`. … Summing over `O(Q^{30})` tests and using (`cllt:jointweight`) also on the exceptions
gives total failure mass `O(Q^{-10})`."

For every multiplier `m₁` with `m₁^s ≤ N^{1/1000}`, every set `Gd ⊂ [Y, 2Y)` of retained `y`
(`Y ≥ N²`), every nonnegative weight `W(y, u)` with the mean property `cllt:jointweight` at the
retained `y` (`𝔼_{u ∈ [U]} W(y,u) e(uβ) = 1_{β ∈ ℤ} + O(N^{-20})` for rational `β` with
denominator dividing `M_b`) and every `x ∈ [⌊N²⌋]`, the normalized weight of the `(y, u)` at
which a slope test `MixedQSlopeTests` fails at `Ω(x) = B₀ D₀ u m₁ P'(m₁(y + x))` is
`≤ C Q^{-10}`. -/
def MixedQSlopeMassStatementI : Prop :=
  ∀ (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree), 0 < P.leadingCoeff →
  ∀ B₀ : ℕ, 1 ≤ B₀ → (∀ i, ((B₀ : ℚ) * P.coeff i).den = 1) →
  ∀ (q : ℕ) (hq : 2 ≤ q) (cs : MixedShapeConsts),
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
  ∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ^ P.natDegree ≤ N ^ (1 / 1000 : ℝ) →
  ∀ Y U : ℕ, N ^ 2 ≤ (Y : ℝ) → 1 ≤ U →
  ∀ Gd : Finset ℤ, Gd ⊆ Finset.Ico (Y : ℤ) (2 * Y) →
  ∀ W : ℤ → ℤ → ℝ, (∀ y u, 0 ≤ W y u) →
    (∀ y ∈ Gd, ∀ β : ℚ, (β * mixedQMb q P.natDegree ε N).den = 1 →
      ‖intervalMean 1 U (fun u => (W y u : ℂ) * eR ((u : ℝ) * β)) -
        (if β.den = 1 then 1 else 0)‖ ≤ N ^ (-20 : ℝ)) →
  ∀ x : ℤ, 1 ≤ x → x ≤ (⌊N ^ 2⌋₊ : ℤ) →
    ((Y : ℝ) * U)⁻¹ * ∑ y ∈ Gd, ∑ u ∈ Finset.Icc (1 : ℤ) U,
      (if MixedQSlopeTests (mixedQShapeOf P.natDegree hP1 q hq 1 (Or.inl rfl) cs) ε N
          (fun _ => mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u m₁ y x)
        then 0 else W y u) ≤
      C * (mixedQRadix q ε N : ℝ) ^ (-10 : ℝ)

open Classical in
open Classical in
/-- Paper: `cllt:mixed-tests`, "Slope and original-offset tests in case Q", Type II (`g = 2`,
reference group the second one): "We prove the exclusions on average over the Type II
multiplier box … In Type II fix `m₁, x` and vary `(m_g, y')`. … total failure mass `O(Q^{-10})`
on average."

For every fixed `m₁ ≥ 1`, the varied multiplier `m₂ ∈ [M, 2M)` (`M ≥ N²`), retained sets
`Gd(m₂) ⊂ [Y, 2Y)` (`Y ≥ N²`), nonnegative weights `W(m₂, y, u)` with the mean property
`cllt:jointweight` at the retained `y` and every `x ∈ [⌊N²⌋]`, the average over `m₂` of the
normalized weight of the `(y, u)` at which a slope test fails at
`Ω_i(x) = B₀ D₀ u m_i P'(m_i(y + x))` (`i = 1, 2`) is `≤ C Q^{-10}`. -/
def MixedQSlopeMassStatementII : Prop :=
  ∀ (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree), 0 < P.leadingCoeff →
  ∀ B₀ : ℕ, 1 ≤ B₀ → (∀ i, ((B₀ : ℚ) * P.coeff i).den = 1) →
  ∀ (q : ℕ) (hq : 2 ≤ q) (cs : MixedShapeConsts),
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
  ∀ m₁ M : ℕ, 1 ≤ m₁ → N ^ 2 ≤ (M : ℝ) →
  ∀ Y U : ℕ, N ^ 2 ≤ (Y : ℝ) → 1 ≤ U →
  ∀ Gd : ℕ → Finset ℤ, (∀ m₂, Gd m₂ ⊆ Finset.Ico (Y : ℤ) (2 * Y)) →
  ∀ W : ℕ → ℤ → ℤ → ℝ, (∀ m₂ y u, 0 ≤ W m₂ y u) →
    (∀ m₂ ∈ Finset.Ico M (2 * M), ∀ y ∈ Gd m₂, ∀ β : ℚ,
      (β * mixedQMb q P.natDegree ε N).den = 1 →
      ‖intervalMean 1 U (fun u => (W m₂ y u : ℂ) * eR ((u : ℝ) * β)) -
        (if β.den = 1 then 1 else 0)‖ ≤ N ^ (-20 : ℝ)) →
  ∀ x : ℤ, 1 ≤ x → x ≤ (⌊N ^ 2⌋₊ : ℤ) →
    (M : ℝ)⁻¹ * ∑ m₂ ∈ Finset.Ico M (2 * M), ((Y : ℝ) * U)⁻¹ *
      ∑ y ∈ Gd m₂, ∑ u ∈ Finset.Icc (1 : ℤ) U,
        (if MixedQSlopeTests (mixedQShapeOf P.natDegree hP1 q hq 2 (Or.inr rfl) cs) ε N
            ![mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u m₁ y x,
              mixedQOmega P B₀ (mixedQD0 q P.natDegree ε N) u m₂ y x]
          then 0 else W m₂ y u) ≤
      C * (mixedQRadix q ε N : ℝ) ^ (-10 : ℝ)

end GelfondSarnak.LocalLaws
