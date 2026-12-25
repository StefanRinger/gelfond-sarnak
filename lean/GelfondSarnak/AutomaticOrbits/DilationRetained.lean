import GelfondSarnak.AutomaticOrbits.DilationTwoStatements
import GelfondSarnak.Local.UpperCopies
import GelfondSarnak.Local.SignedWeights
import GelfondSarnak.Transfer.InactiveChannels

/-!
# The retained two-readout test from `b:two-slopes`

Paper, `appendices/integer-fixed.tex`, "Changes to local elimination for two readouts": "In Lemma
`b:z1-cells`, the condition (two-slopes) is satisfied by Lemma `b:two-slopes`, since `c = p^s`
and `d = p'^s` (or `c = p`, `d = p'`) are coprime, prime to every base, and all prime factors of
`c` exceed `p₀`."

The retained test `DilTwoRetainedTest` asks for one exponent and one constant for all cube
dimensions `n ≤ cubeCap`, all numbers of copies `J, J' ≤ copyCap`, every choice of the copy
with offset zero and all parities. The statements give an exponent for each of these
finitely many choices; here they are made uniform (minimum of the exponents, sum of the
constants, sum of the thresholds).

* `dilTwoRetained_automaton`: automaton cells (centred `c`-cell, arbitrary `d`-cell).
* `dilTwoRetained_scalar`: scalar digit characters (active `c`-weight).
-/

set_option autoImplicit false

noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.AutomaticOrbits
open Automata Targets Parameters Local Transfer

/-- A two-slope table bound persists for a smaller exponent and a larger constant. -/
theorem dil_twoSlopesTableBound_mono {n q ℓ c d : ℕ} {hq : 2 ≤ q} {J J' : ℕ}
    {selected : Fin J} {table : Fin J → ℕ → ℂ} {table' : Fin J' → ℕ → ℂ} {ζ K ζ' K' : ℝ}
    (h : ArithmeticTools.TwoSlopesTableBound.{0, 0} n q ℓ c d hq selected table table' ζ K)
    (hζ : ζ' ≤ ζ) (hK0 : 0 ≤ K) (hK : K ≤ K') :
    ArithmeticTools.TwoSlopesTableBound.{0, 0} n q ℓ c d hq selected table table' ζ' K' := by
  intro Group _ _ _ _ measure _ _ embedding hemb shift hshift Ω _ P _ E β β' hβ hβm C hC
  refine (h Group measure embedding hemb shift hshift Ω P E β β' hβ hβm C hC).trans ?_
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ ℓ := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hpow : ((q : ℝ) ^ ℓ) ^ (-ζ) ≤ ((q : ℝ) ^ ℓ) ^ (-ζ') :=
    Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg hζ)
  have hmax : 0 ≤ max 1 C := le_max_of_le_left zero_le_one
  have hpos : 0 ≤ ((q : ℝ) ^ ℓ) ^ (-ζ) := Real.rpow_nonneg (by positivity) _
  calc max 1 C * K * ((q : ℝ) ^ ℓ) ^ (-ζ) ≤ max 1 C * K' * ((q : ℝ) ^ ℓ) ^ (-ζ) := by
        gcongr
    _ ≤ max 1 C * K' * ((q : ℝ) ^ ℓ) ^ (-ζ') := by
        gcongr
        exact mul_nonneg hmax (hK0.trans hK)

/-- The finitely many choices (cube dimension, numbers of copies, copy with offset zero) of the
retained two-readout test. -/
abbrev DilRetainedChoice (cubeCap copyCap : ℕ) : Type :=
  Σ k : Fin (cubeCap + 1) × Fin (copyCap + 1) × Fin (copyCap + 1), Fin k.2.1.val

/-- A finite family of natural thresholds has a common upper bound. -/
theorem dil_nat_upper {ι : Type} [Fintype ι] (f : ι → ℕ) : ∃ m : ℕ, ∀ i, f i ≤ m :=
  ⟨∑ i, f i, fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩

/-- A larger threshold keeps the two-slope admissibility. -/
theorem dil_twoSlopesAdmissible_mono {q p₀ p₁ c d : ℕ} (h : p₀ ≤ p₁)
    (hadm : ArithmeticTools.TwoSlopesAdmissible q p₁ c d) : ArithmeticTools.TwoSlopesAdmissible q p₀ c d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hadm
  exact ⟨h1, h2, h3, h4, h5, fun l hl hlc => lt_of_le_of_lt h (h6 l hl hlc)⟩

/-- Uniform exponent and constant for finitely many table bounds. -/
theorem dil_uniform_exponent {ι : Type} [Fintype ι] (ζAt KAt : ι → ℝ) (hζ : ∀ i, 0 < ζAt i)
    (hK : ∀ i, 0 < KAt i) :
    ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧ ∀ i, ζ ≤ ζAt i ∧ KAt i ≤ K := by
  refine ⟨finiteStageGain ζAt, 1 + ∑ i, KAt i, finiteStageGain_pos ζAt hζ, ?_, fun i => ?_⟩
  · have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hK i).le); linarith
  · refine ⟨finiteStageGain_le ζAt i, ?_⟩
    have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => (hK i).le) (Finset.mem_univ i)
    linarith

/-- Paper: "the condition (two-slopes) is satisfied by Lemma `b:two-slopes`", automaton cells.
For a centred `c`-cell of `F` and any `d`-cell of `F'` (both of window length `ℓ`), the statement
gives the retained two-readout test, uniformly in `ℓ`, the parities and the tracked pairs, for all
`c, d` admissible above a threshold depending only on `q`, the automata and the caps. -/
theorem dilTwoRetained_automaton (hA : ArithmeticTools.TwoSlopesAutomatonStatement.{0, 0})
    {q : ℕ} (hq : 2 ≤ q) {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
    {M : Automaton q S} (F : ResetFrame M) {M' : Automaton q S'} (F' : ResetFrame M')
    (cubeCap copyCap : ℕ) :
    ∃ p₀ : ℕ, ∀ c d : ℕ, ArithmeticTools.TwoSlopesAdmissible q p₀ c d →
      ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧
        ∀ (ℓ parityC : ℕ) (incC outC : Automaton.ImageState (S := S)),
          (∃ word, M.image Finset.univ word = incC.val.1) →
        ∀ (centeredD : Bool) (parityD : ℕ) (incD outD : Automaton.ImageState (S := S')),
          (∃ word, M'.image Finset.univ word = incD.val.1) →
          DilTwoRetainedTest q ℓ c d hq (F.windowEntryTable hq true parityC incC outC ℓ)
            (F'.windowEntryTable hq centeredD parityD incD outD ℓ) cubeCap copyCap ζ K := by
  have hT (i : DilRetainedChoice cubeCap copyCap) :=
    (hA i.1.1.val q hq i.1.2.1.val i.1.2.2.val (fun _ => S) (fun _ => M) (fun _ => F)
      (fun _ => S') (fun _ => M') (fun _ => F') i.2).2
  choose p₀At hp₀At using hT
  obtain ⟨p₀, hp₀⟩ := dil_nat_upper p₀At
  refine ⟨p₀, fun c d hcd => ?_⟩
  have hb (i : DilRetainedChoice cubeCap copyCap) :=
    hp₀At i c d (dil_twoSlopesAdmissible_mono (hp₀ i) hcd)
  choose ζAt KAt hζAt hKAt hbAt using hb
  obtain ⟨ζ, K, hζ, hK, hunif⟩ := dil_uniform_exponent ζAt KAt hζAt hKAt
  refine ⟨ζ, K, hζ, hK, ?_⟩
  intro ℓ parityC incC outC hincC centeredD parityD incD outD hincD n hn J J' hJ hJ'
    selected parity parity'
  let i : DilRetainedChoice cubeCap copyCap :=
    ⟨(⟨n, by omega⟩, ⟨J, by omega⟩, ⟨J', by omega⟩), selected⟩
  have hbound := hbAt i ℓ (fun _ => true) rfl (fun j => parity j + parityC)
    (fun _ => incC) (fun _ => outC) (fun _ => hincC) (fun _ => centeredD)
    (fun j => parity' j + parityD) (fun _ => incD) (fun _ => outD) (fun _ => hincD)
  have hmono := dil_twoSlopesTableBound_mono hbound (hunif i).1 (hKAt i).le (hunif i).2
  convert hmono using 3 with j v j v
  · simp only [ResetFrame.windowEntryTable, Local.conjugatePow_add]
  · simp only [ResetFrame.windowEntryTable, Local.conjugatePow_add]

/-- The finitely many choices of the scalar retained test: as `DilRetainedChoice`, with the
signs of the copied weights (a conjugation parity acts through its residue mod `2`). -/
abbrev DilScalarRetainedChoice (cubeCap copyCap : ℕ) : Type :=
  Σ k : Fin (cubeCap + 1) × Fin (copyCap + 1) × Fin (copyCap + 1),
    Fin k.2.1.val × (Fin k.2.1.val → Fin 2) × (Fin k.2.2.val → Fin 2)

/-- A conjugation parity acts on a digit weight through its residue mod `2`. -/
theorem dil_signedDigitWeight_mod_two (parity : ℕ) (w : ℕ → ℝ) :
    signedDigitWeight parity w = signedDigitWeight (parity % 2) w := by
  funext digit
  simp only [signedDigitWeight]
  rw [neg_one_pow_eq_pow_mod_two (R := ℝ)]

/-- Paper: "the condition (two-slopes) is satisfied by Lemma `b:two-slopes`", scalar digit
characters ("The same result holds if all entries are scalar digit characters and `F_0` is
active"). For an active normalized `c`-weight and a normalized `d`-weight, the scalar
statement gives the retained two-readout test, uniformly in `ℓ`, for all `c, d` admissible above
a threshold depending only on `q` and the caps. -/
theorem dilTwoRetained_scalar (hS : ArithmeticTools.TwoSlopesScalarStatement.{0, 0})
    {q : ℕ} (hq : 2 ≤ q) (cubeCap copyCap : ℕ) :
    ∃ p₀ : ℕ, ∀ c d : ℕ, ArithmeticTools.TwoSlopesAdmissible q p₀ c d →
      ∀ wC wD : ℕ → ℝ, wC 0 = 0 → wD 0 = 0 → 0 < carryDefect q wC →
      ∃ ζ K : ℝ, 0 < ζ ∧ 0 < K ∧ ∀ ℓ : ℕ,
        DilTwoRetainedTest q ℓ c d hq (digitCharacter q wC) (digitCharacter q wD)
          cubeCap copyCap ζ K := by
  have hT (i : DilRetainedChoice cubeCap copyCap) :=
    (hS i.1.1.val q hq i.1.2.1.val i.1.2.2.val i.2).2
  choose p₀At hp₀At using hT
  obtain ⟨p₀, hp₀⟩ := dil_nat_upper p₀At
  refine ⟨p₀, fun c d hcd wC wD hwC hwD hact => ?_⟩
  have hb (i : DilScalarRetainedChoice cubeCap copyCap) :=
    hp₀At ⟨i.1, i.2.1⟩ c d (dil_twoSlopesAdmissible_mono (hp₀ _) hcd)
      (fun j => signedDigitWeight (i.2.2.1 j).val wC)
      (fun j => signedDigitWeight (i.2.2.2 j).val wD)
      (fun j => signedDigitWeight_at_zero _ _ hwC) (fun j => signedDigitWeight_at_zero _ _ hwD)
      (by rw [carryDefect_signedDigitWeight]; exact hact)
  choose ζAt KAt hζAt hKAt hbAt using hb
  obtain ⟨ζ, K, hζ, hK, hunif⟩ := dil_uniform_exponent ζAt KAt hζAt hKAt
  refine ⟨ζ, K, hζ, hK, ?_⟩
  intro ℓ n hn J J' hJ hJ' selected parity parity'
  let i : DilScalarRetainedChoice cubeCap copyCap :=
    ⟨(⟨n, by omega⟩, ⟨J, by omega⟩, ⟨J', by omega⟩), selected,
      fun j => ⟨parity j % 2, Nat.mod_lt _ (by norm_num)⟩,
      fun j => ⟨parity' j % 2, Nat.mod_lt _ (by norm_num)⟩⟩
  have hbound := hbAt i ℓ
  have hmono := dil_twoSlopesTableBound_mono hbound (hunif i).1 (hKAt i).le (hunif i).2
  convert hmono using 3 with j v j v
  · rw [conjugatePow_digitCharacter, dil_signedDigitWeight_mod_two]
  · rw [conjugatePow_digitCharacter, dil_signedDigitWeight_mod_two]

end GelfondSarnak.AutomaticOrbits
