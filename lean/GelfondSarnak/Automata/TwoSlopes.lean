import GelfondSarnak.Automata.CenteredGridFourier

/-!
# One or two slopes (`b:two-slopes`), grid form in cube dimension two

Paper, Appendix B (`paper/appendices/integer-window.tex`), Lemma `b:two-slopes`
("One or two slopes"). The one-slope case is `finite_state_window_contraction`.

Here the lemma is stated in the special case used by Appendix E (`d:integral-centering` in
the proof of `d:integral-pair`): the finite grid `Z/QZ`, `Q = q^ℓ`, with normalized
counting measure, cube dimension `a = 2` (`functionWindowCorrelation … 1`), one automaton
with its constructed reset frame, `J = 1` centred factor of slope `c` at offset `0` and
`J' = 1` factor of slope `d` (ordinary or centred, possibly conjugated) at an arbitrary
offset, deterministic offsets and the full event (the marginal hypothesis of the lemma is
void for `J = 1`). The two-slope case requires `c > d ≥ 1`, both prime to `q`,
`(c, d) = 1`, and every prime factor of `c` above a threshold `p₀` depending only on the
automaton; the exponent and the constant may depend on `c, d`. Uniformity in the length
and in the tracked entry and exit pairs is part of the lemma ("`≪ Q^{-ζ}` … depending on
the fixed data").

The statement is a special case of the paper's lemma (one automaton instead of a finite
list, `a = 2`, grid only). It is proved as `twoSlopesGrid_holds` in
`Automata/SlopeBlockGapProof.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open MeasureTheory

/-- The bound of Lemma `b:two-slopes` (grid version, cube dimension two) for the slopes `c, d`
with exponent `ζ` and constant `C`: the product of a centred entry at slope `c` (offset zero)
and an arbitrary (ordinary or centred, possibly conjugated) entry at slope `d` and arbitrary
offset `β` has two-point grid correlation at most `C Q^{-ζ}`, `Q = q^ℓ`, uniformly in the length
and in the tracked entry and exit pairs (entries with image history). -/
def TwoSlopesBound {q : ℕ} (hq : 2 ≤ q) {S : Type} [Fintype S] [DecidableEq S]
    (M : Automaton q S) (c d : ℕ) (ζ C : ℝ) : Prop :=
  ∀ (length : ℕ) [NeZero (q ^ length)] (centered : Bool) (parity : ℕ)
    (incoming outgoing incoming' outgoing' : Automaton.ImageState (S := S)),
    M.HasImageHistory incoming → M.HasImageHistory incoming' →
    ∀ β : ZMod (q ^ length),
      functionWindowCorrelation (gridHaarMeasure (q ^ length))
        (fun x : ZMod (q ^ length) =>
          (M.resetFrame (by omega)).windowEntryTable hq true 0 incoming outgoing
              length ((c : ZMod (q ^ length)) * x).val *
            (M.resetFrame (by omega)).windowEntryTable hq centered parity
              incoming' outgoing' length ((d : ZMod (q ^ length)) * x + β).val) 1 ≤
        C * ((q : ℝ) ^ length) ^ (-ζ)

/-- Paper, Lemma `b:two-slopes` (grid version, cube dimension two, two slopes `c > d`).
Proved as `twoSlopesGrid_holds` (`Automata/SlopeBlockGapProof.lean`): for every automaton there is
a threshold `p₀` such that for coprime slopes `c > d ≥ 1` prime to the base, all prime factors
of `c` above `p₀`, the bound `TwoSlopesBound` holds with some `ζ > 0` and constant `C`
(both may depend on `c, d`). -/
def TwoSlopesGrid : Prop :=
  ∀ (q : ℕ) (hq : 2 ≤ q) (S : Type) [Fintype S] [DecidableEq S] (M : Automaton q S),
    ∃ p₀ : ℕ, ∀ c d : ℕ, d < c → 1 ≤ d → Nat.Coprime c q → Nat.Coprime d q →
      Nat.Coprime c d → (∀ l : ℕ, l.Prime → l ∣ c → p₀ < l) →
      ∃ ζ C : ℝ, 0 < ζ ∧ 0 ≤ C ∧ TwoSlopesBound hq M c d ζ C

end
end GelfondSarnak.Automata
