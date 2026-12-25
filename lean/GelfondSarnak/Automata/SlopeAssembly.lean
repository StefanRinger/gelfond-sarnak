import GelfondSarnak.Automata.SlopeIteration

/-!
# Assembly of `b:two-slopes` from the strict block gap

Paper, Appendix B, proof of Lemma `b:two-slopes`, paragraph "Iteration": "By iteration,
including the entry error and the leftover digits, `𝒜(B) ≪ Q^{-δ₀/2} + exp(-½g(m-∑_jV_j))`
[…] and hence the stated power bound." In the special case of `TwoSlopesCubeGrid` (grid
`ZMod (q^ℓ)`, `a = 2`, one automaton, the reference label at slope `c` and one other label at
slope `d`) every block is good, so the bound is `Q^{-δ₀} + exp(-gm)`, `m = ⌊(ℓ-⌊ℓ/2⌋)/b⌋`.

* `slopeErrorDecay_le_power`: the low reset error plus `exp(-gm)` is at most `C Q^{-ζ}`;
* `exists_twoSlopesCubeBound_of_gap`: the cube bound for fixed slopes from the strict
  gap of one block length;
* `twoSlopesCubeGrid_of_blockGap`: `TwoSlopesBlockGap → TwoSlopesCubeGrid`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical
open scoped BigOperators

/-- Paper, proof of Lemma `b:two-slopes`, paragraph "Iteration": "and hence the stated power
bound". The reset error `2^a(ρ_r(⌊ℓ/2⌋) + ρ_r(⌊ℓ/2⌋))` of two labels with reset words of length
`r` plus the block decay `exp(-g⌊(ℓ-⌊ℓ/2⌋)/b⌋)` is at most `C (q^ℓ)^{-ζ}`, with `ζ > 0` and `C`
independent of `ℓ`. -/
theorem slopeErrorDecay_le_power {q r b : ℕ} (hq : 2 ≤ q) (hr : 0 < r) (hb : 0 < b) (a : ℕ)
    {g : ℝ} (hg : 0 < g) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 0 ≤ C ∧ ∀ ℓ : ℕ,
      (2 : ℝ) ^ a * (resetProbability q r (ℓ / 2) + resetProbability q r (ℓ / 2)) +
          Real.exp (-g * (((ℓ - ℓ / 2) / b : ℕ) : ℝ)) ≤
        C * ((q : ℝ) ^ ℓ) ^ (-ζ) := by
  let κ := resetSavingExponent q r
  have hκ : 0 < κ := resetSavingExponent_pos hq hr
  let A := Real.exp (((q : ℝ) ^ r)⁻¹) * (q : ℝ) ^ κ
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hA : 0 ≤ A := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hqpos.le _)
  let g' := 8 * g / 3
  have hg' : 0 < g' := by positivity
  let σ := 3 * g' / (16 * (b : ℝ) * Real.log q)
  have hσ : 0 < σ := halfWindow_saving_pos hq hb hg'
  let ζ := min (κ / 2) σ
  refine ⟨ζ, 2 ^ a * (2 * A) + Real.exp g, lt_min (half_pos hκ) hσ, by positivity, ?_⟩
  intro ℓ
  have hbase : 1 ≤ (q : ℝ) ^ ℓ := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
  have hrp : resetProbability q r (ℓ / 2) ≤ A * ((q : ℝ) ^ ℓ) ^ (-ζ) := by
    refine (resetProbability_halfWindow_power_bound hq hr ℓ).trans ?_
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.rpow_le_rpow_of_exponent_le hbase
    have := min_le_left (κ / 2) σ
    change -κ / 2 ≤ -min (κ / 2) σ
    linarith
  have hexp : Real.exp (-g * (((ℓ - ℓ / 2) / b : ℕ) : ℝ)) ≤
      Real.exp g * ((q : ℝ) ^ ℓ) ^ (-ζ) := by
    have h := exp_halfWindowBlockCount_le_rpow hq hb ℓ g' hg'.le
    have e1 : -3 * g' * (halfWindowBlockCount ℓ b : ℝ) / 8 =
        -g * (((ℓ - ℓ / 2) / b : ℕ) : ℝ) := by
      simp only [g', halfWindowBlockCount]
      ring
    have e2 : 3 * g' / 8 = g := by
      simp only [g']
      ring
    have e3 : -3 * g' / (16 * (b : ℝ) * Real.log q) = -σ := by
      simp only [σ]
      ring
    rw [e1, e2, e3] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos g).le)
    apply Real.rpow_le_rpow_of_exponent_le hbase
    exact neg_le_neg (min_le_right _ _)
  calc
    _ ≤ (2 : ℝ) ^ a * (A * ((q : ℝ) ^ ℓ) ^ (-ζ) + A * ((q : ℝ) ^ ℓ) ^ (-ζ)) +
        Real.exp g * ((q : ℝ) ^ ℓ) ^ (-ζ) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hrp hrp) (by positivity)) hexp
    _ = (2 ^ a * (2 * A) + Real.exp g) * ((q : ℝ) ^ ℓ) ^ (-ζ) := by ring

/-- Paper, proof of Lemma `b:two-slopes` (grid, `a = 2`, one automaton, two slopes), all
paragraphs except the strict-gap construction: for slopes prime to `q`, the strict gap of one
block length gives the cube bound `TwoSlopesCubeBound` with some `ζ > 0`. -/
theorem exists_twoSlopesCubeBound_of_gap {q : ℕ} (hq : 2 ≤ q) {S : Type} [Fintype S]
    [DecidableEq S] (M : Automaton q S) {c d b : ℕ} (hc : Nat.Coprime c q)
    (hd : Nat.Coprime d q) (hb : 0 < b)
    (hgap : (M.resetFrame (by omega)).SlopeBlockGapAt (M.resetFrame (by omega)) hq 2 c d b) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 0 ≤ C ∧ TwoSlopesCubeBound hq M c d ζ C := by
  obtain ⟨g, hg, -, hdecay⟩ :=
    (M.resetFrame (by omega)).exists_slope_uniform_decay (M.resetFrame (by omega)) hq hgap
  obtain ⟨ζ, C, hζ, hC, hpower⟩ := slopeErrorDecay_le_power hq
    (List.length_pos_iff.mpr (M.resetFrame (by omega : 0 < q)).word_nonempty) hb 2 hg
  refine ⟨ζ, C, hζ, hC, ?_⟩
  intro length _ centered parity incoming outgoing incoming' outgoing' h₁ h₂ β
  rw [gridCubeAverage_twoSlopeTable hq M c d length centered parity incoming outgoing incoming'
    outgoing' β]
  refine (Complex.re_le_norm _).trans ?_
  refine ((M.resetFrame (by omega)).norm_slopeEntryAverage_le_reset_decay
    (M.resetFrame (by omega)) hq hc hd hdecay centered length
    ((M.resetFrame (by omega)).slopeInitial (M.resetFrame (by omega)) 2 c d incoming incoming')
    ⟨fun _ => h₁, fun _ => h₂⟩ _ outgoing outgoing').trans ?_
  exact hpower length

/-- Paper, proof of Lemma `b:two-slopes` (grid, cube dimension two, one automaton, two
slopes), paragraphs "Entry and continuation" and "Iteration": the strict loss of one block
(`TwoSlopesBlockGap`, the paragraphs "Control words with assigned residue" to "Isolating the
reference vertex") implies the full cube bound `TwoSlopesCubeGrid`, with the same threshold
`p₀`. -/
theorem twoSlopesCubeGrid_of_blockGap (h : TwoSlopesBlockGap) : TwoSlopesCubeGrid := by
  intro q hq S _ _ M
  obtain ⟨p₀, hp₀⟩ := h q hq S M
  refine ⟨p₀, fun c d hdc hd hcq hdq hcd hfac => ?_⟩
  obtain ⟨b, hb, hgap⟩ := hp₀ c d hdc hd hcq hdq hcd hfac
  exact exists_twoSlopesCubeBound_of_gap hq M hcq hdq hb hgap

end
end GelfondSarnak.Automata
