import GelfondSarnak.Automata.FramedWordComposition
import GelfondSarnak.Automata.HighPrefixDigits

/-!
# The original numerical data of two fixed word ends

The low and high reset predicates are connected to the actual fixed LSD
words. Original residue congruence is split into the exact lower word and
the actual upper quotient congruence, without a coprimality assumption.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

/-- Paper: thm:automatic-orbit. The actual fixed low word
is the exact residue-ring word used in the original low-reset predicate. -/
theorem fixedLSDWord_eq_residueWord {q : ℕ} (hq : 2 ≤ q) (length n : ℕ) :
    fixedLSDWord (q := q) (by omega) length n =
      List.ofFn (residueWordEquiv (by omega : 0 < q) length
        ((n : ℕ) : ZMod (q ^ length))) := by
  letI : NeZero (q ^ length) := ⟨pow_ne_zero _ (by omega)⟩
  apply lsdWord_eq_of_length_value hq
  · simp only [fixedLSDWord_length, List.length_ofFn]
  · rw [fixedLSDWord_value, residueWordEquiv_list_value, ZMod.val_natCast]

/-- Paper: thm:automatic-orbit. The original complete word
splits exactly into its low, middle and high numerical windows. -/
theorem fixedLSDWord_split_ends {q : ℕ} (hq : 2 ≤ q) (W L T n : ℕ)
    (hLT : L + T ≤ W) :
    fixedLSDWord (q := q) (by omega) W n =
      fixedLSDWord (q := q) (by omega) L n ++
        (fixedLSDWord (q := q) (by omega) (W - L - T) (n / q ^ L) ++
          fixedLSDWord (q := q) (by omega) T (n / q ^ (W - T))) := by
  have hsplit := fixedLSDWord_split hq L (W - L) n
  rw [Nat.add_sub_of_le (show L ≤ W by omega)] at hsplit
  have hupper := fixedLSDWord_split hq (W - L - T) T (n / q ^ L)
  rw [show W - L - T + T = W - L by omega] at hupper
  rw [hsplit, hupper]
  congr 2
  congr 1
  rw [Nat.div_div_eq_div_mul, ← pow_add, show L + (W - L - T) = W - T by omega]

/-- Paper: thm:automatic-orbit. At a genuine containing
ambient window the actual upper quotient fits its remaining word length. -/
theorem fixed_upper_quotient_lt {q : ℕ} (hq : 0 < q) (W L n : ℕ)
    (hL : L ≤ W) (hn : n < q ^ W) : n / q ^ L < q ^ (W - L) := by
  apply (Nat.div_lt_iff_lt_mul (pow_pos hq L)).mpr
  simpa only [← pow_add, Nat.sub_add_cancel hL] using hn

/-- Paper: thm:automatic-orbit. Equal original residues
modulo the full low modulus give the same actual low word. -/
theorem fixed_lowWord_eq_of_residue {q : ℕ} (hq : 0 < q) (D L n m : ℕ)
    (hresidue : (n : ZMod (D * q ^ L)) = (m : ZMod (D * q ^ L))) :
    fixedLSDWord hq L n = fixedLSDWord hq L m := by
  apply fixedLSDWord_congr
  exact ((ZMod.natCast_eq_natCast_iff n m (D * q ^ L)).mp hresidue).of_mul_left D

/-- Paper: thm:automatic-orbit. The same original full
residue condition gives the exact reduced upper-quotient congruence. -/
theorem upper_quotient_modEq_of_residue (D radix n m : ℕ)
    (hresidue : (n : ZMod (D * radix)) = (m : ZMod (D * radix))) :
    Nat.ModEq D (n / radix) (m / radix) := by
  have h := congrArg (fun x : ℕ => x / radix)
    ((ZMod.natCast_eq_natCast_iff' n m (D * radix)).mp hresidue)
  change n / radix % D = m / radix % D
  simpa only [Nat.mod_mul_left_div_self] using h

namespace ResetFrame

variable {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {M : Automaton q S} (F : ResetFrame M)

/-- Paper: thm:automatic-orbit. A genuinely good low
residue forces the original low word to have minimum image rank. -/
theorem fixed_lowWord_minimal_of_good (hq : 2 ≤ q) (L n : ℕ)
    (hgood : ¬ lowResetResidue (by omega : 0 < q) F.resetDigits L
      (n : ZMod (q ^ L))) :
    M.MinimalImage (M.image Finset.univ (fixedLSDWord (by omega) L n)) := by
  have h := F.minimal_image_of_not_avoidsReset
    (residueWordEquiv (by omega : 0 < q) L (n : ZMod (q ^ L))) [] hgood
  simpa only [M.image_nil, ← fixedLSDWord_eq_residueWord hq] using h

/-- Paper: thm:automatic-orbit. A genuinely good high word
forces the original high suffix to have minimum image rank. -/
theorem fixed_highWord_minimal_of_good (hq : 2 ≤ q) (W T n : ℕ)
    (hgood : ¬ AvoidsReset F.resetDigits (highDigitWord (by omega : 0 < q) W T n)) :
    M.MinimalImage (M.image Finset.univ
      (fixedLSDWord (by omega) T (n / q ^ (W - T)))) := by
  have h := F.minimal_image_of_not_avoidsReset
    (highDigitWord (by omega : 0 < q) W T n) [] hgood
  simpa only [M.image_nil, highDigitWord, ← fixedLSDWord_eq_residueWord hq] using h

end ResetFrame
end
end GelfondSarnak.Automata
