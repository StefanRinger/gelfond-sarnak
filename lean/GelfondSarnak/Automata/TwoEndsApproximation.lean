import GelfondSarnak.Automata.FixedTwoEnds
import GelfondSarnak.Automata.TwoEndsLaw
import GelfondSarnak.Automata.FixedNaturalOutputs

/-!
# Exact dependence of the actual structured law on two numerical ends

Equal original residues modulo the low modulus and equal original high
quotients determine the complete padded output law whenever the two
actual end words contain the reset. This is a finite identity before any
arithmetic estimate is applied.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

namespace ResetFrame

variable {q : ℕ} {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: thm:automatic-orbit. Equal actual low residue
and high quotient determine the full original padded word law whenever
the two actual end words contain the reset. The total length is fixed;
its coefficients may therefore vary with the ambient scale. -/
theorem paddedWordLaw_fixed_eq_of_two_end_data (hq : 2 ≤ q) (zero : Fin q)
    (output : S → A) (W L T n m : ℕ) (hLT : L + T ≤ W)
    (hn : n < q ^ W) (hm : m < q ^ W)
    (hresidue : (n : ZMod (F.incrementOrder hq * q ^ L)) =
      (m : ZMod (F.incrementOrder hq * q ^ L)))
    (hhighValue : n / q ^ (W - T) = m / q ^ (W - T))
    (hlow : ¬ lowResetResidue (by omega : 0 < q) F.resetDigits L
      (n : ZMod (q ^ L)))
    (hhigh : ¬ AvoidsReset F.resetDigits (highDigitWord (by omega : 0 < q) W T n)) :
    F.paddedWordLaw hq zero output (fixedLSDWord (by omega) W n) =
      F.paddedWordLaw hq zero output (fixedLSDWord (by omega) W m) := by
  have hlowWord := fixed_lowWord_eq_of_residue (by omega : 0 < q)
    (F.incrementOrder hq) L n m hresidue
  have hhighWord : fixedLSDWord (q := q) (by omega) T (n / q ^ (W - T)) =
      fixedLSDWord (q := q) (by omega) T (m / q ^ (W - T)) := by rw [hhighValue]
  have hupper (x : ℕ) :
      fixedLSDWord (q := q) (by omega) (W - L - T) (x / q ^ L) ++
        fixedLSDWord (q := q) (by omega) T (x / q ^ (W - T)) =
      fixedLSDWord (q := q) (by omega) (W - L) (x / q ^ L) := by
    have h := fixedLSDWord_split hq (W - L - T) T (x / q ^ L)
    rw [show W - L - T + T = W - L by omega,
      Nat.div_div_eq_div_mul, ← pow_add,
      show L + (W - L - T) = W - T by omega] at h
    exact h.symm
  have hquotient : Nat.ModEq (F.incrementOrder hq)
      (lsdWordValue (fixedLSDWord (q := q) (by omega) (W - L - T) (n / q ^ L) ++
        fixedLSDWord (by omega) T (n / q ^ (W - T))))
      (lsdWordValue (fixedLSDWord (q := q) (by omega) (W - L - T) (m / q ^ L) ++
        fixedLSDWord (by omega) T (n / q ^ (W - T)))) := by
    rw [hupper n, hhighWord, hupper m,
      fixedLSDWord_value_of_lt _ _ _ (fixed_upper_quotient_lt (by omega) W L n (by omega) hn),
      fixedLSDWord_value_of_lt _ _ _ (fixed_upper_quotient_lt (by omega) W L m (by omega) hm)]
    exact upper_quotient_modEq_of_residue (F.incrementOrder hq) (q ^ L) n m hresidue
  rw [fixedLSDWord_split_ends hq W L T n hLT,
    fixedLSDWord_split_ends hq W L T m hLT, ← hlowWord, ← hhighWord]
  apply F.paddedWordLaw_eq_of_two_ends hq zero output
  · exact F.fixed_lowWord_minimal_of_good hq L n hlow
  · exact F.fixed_highWord_minimal_of_good hq W T n hhigh
  · simp only [fixedLSDWord_length]
  · exact hquotient

/-- Paper: thm:automatic-orbit. On the same actual good
end data the original natural-number structured laws agree exactly.
The only output condition is the prescribed high-zero invariance. -/
theorem paddedWordLaw_natural_eq_of_two_end_data (hq : 2 ≤ q)
    (output : S → A)
    (hzero : ∀ s, output (M.step ⟨0, by omega⟩ s) = output s)
    (W L T n m : ℕ) (hLT : L + T ≤ W) (hn : n < q ^ W) (hm : m < q ^ W)
    (hresidue : (n : ZMod (F.incrementOrder hq * q ^ L)) =
      (m : ZMod (F.incrementOrder hq * q ^ L)))
    (hhighValue : n / q ^ (W - T) = m / q ^ (W - T))
    (hlow : ¬ lowResetResidue (by omega : 0 < q) F.resetDigits L
      (n : ZMod (q ^ L)))
    (hhigh : ¬ AvoidsReset F.resetDigits (highDigitWord (by omega : 0 < q) W T n)) :
    F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq n) =
      F.paddedWordLaw hq ⟨0, by omega⟩ output (lsdDigits hq m) := by
  rw [← F.paddedWordLaw_fixedLSDWord hq output hzero W n hn,
    ← F.paddedWordLaw_fixedLSDWord hq output hzero W m hm]
  exact F.paddedWordLaw_fixed_eq_of_two_end_data hq _ output W L T n m hLT hn hm
    hresidue hhighValue hlow hhigh

end ResetFrame
end
end GelfondSarnak.Automata
