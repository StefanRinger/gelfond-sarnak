import GelfondSarnak.Automata.CarryIsolation

/-!
# Actual two-digit words in carry comparisons

The piecewise control value agrees with the actual framed word transition
modulo every normal subgroup containing the image-dependence kernel K₁.
Thus the finite carry calculation is tied to actual words of value from
zero through the first carry at the base.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical

variable {q : ℕ}

/-- The least-significant-first two-digit word from zero through the first carry. -/
def twoDigitControlWord (hq : 2 ≤ q) (d : ℕ) : List (Fin q) :=
  if hd : d < q then [⟨d, hd⟩, ⟨0, by omega⟩]
  else [⟨0, by omega⟩, ⟨1, by omega⟩]

@[simp] theorem twoDigitControlWord_length (hq : 2 ≤ q) (d : ℕ) :
    (twoDigitControlWord hq d).length = 2 := by
  by_cases hd : d < q <;> simp [twoDigitControlWord, hd]

/-- Paper: b:finite-window. Every control word in the carry comparison
has exactly the prescribed natural value, including the endpoint `q`. -/
theorem twoDigitControlWord_value (hq : 2 ≤ q) (d : ℕ) (hd : d ≤ q) :
    Nat.ofDigits q ((twoDigitControlWord hq d).map Fin.val) = d := by
  by_cases hlt : d < q
  · simp [twoDigitControlWord, hlt, Nat.ofDigits_cons]
  · have heq : d = q := by omega
    subst d
    simp [twoDigitControlWord, Nat.ofDigits_cons]

namespace ResetFrame

variable {S : Type*} [Fintype S] [DecidableEq S] {M : Automaton q S}
  (F : ResetFrame M)

/-- Paper: b:aut-K1. Any normal quotient killing K₁ removes image
dependence from each actual framed one-digit transition. -/
theorem quotient_digit_of_imageKernel_le (N : Subgroup F.transitionGroup) [N.Normal]
    (hK₁ : F.imageKernel ≤ N) (U : Image (M := M)) (d : Fin q) :
    QuotientGroup.mk' N (F.groupTransition U [d]) = QuotientGroup.mk' N (F.baseDigit d) := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  exact hK₁ (F.image_relation_mem U d)

/-- Paper: b:finite-window. The canonical two-digit product is the
actual word transition modulo K₁, at every entering minimal image. -/
theorem quotient_twoDigitControlWord (hq : 2 ≤ q)
    (N : Subgroup F.transitionGroup) [N.Normal] (hK₁ : F.imageKernel ≤ N)
    (U : Image (M := M)) (d : ℕ) :
    QuotientGroup.mk' N (F.groupTransition U (twoDigitControlWord hq d)) =
      QuotientGroup.mk' N (twoDigitControl hq F.baseDigit d) := by
  have htwo (b c : Fin q) :
      QuotientGroup.mk' N (F.groupTransition U [b, c]) =
        QuotientGroup.mk' N (F.baseDigit c) * QuotientGroup.mk' N (F.baseDigit b) := by
    change QuotientGroup.mk' N (F.groupTransition U ([b] ++ [c])) = _
    rw [F.groupTransition_append, map_mul,
      F.quotient_digit_of_imageKernel_le N hK₁, F.quotient_digit_of_imageKernel_le N hK₁]
  by_cases hd : d < q
  · simp only [twoDigitControlWord, twoDigitControl, dif_pos hd, map_mul]
    exact htwo _ _
  · simp only [twoDigitControlWord, twoDigitControl, dif_neg hd, map_mul]
    exact htwo _ _

end ResetFrame
end
end GelfondSarnak.Automata
