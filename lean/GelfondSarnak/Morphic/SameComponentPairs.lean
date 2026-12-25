import GelfondSarnak.Morphic.PairIntegral
import GelfondSarnak.Morphic.PairEmbedding
import GelfondSarnak.Morphic.SameComponentTagged

/-!
# `d:same-component` from the return-length alternative and the pair theorems

Paper, proof of d:same-component (subsection d:returns): after the return-length analysis
either the absolutely continuous pairings in the slower coordinate vanish directly
(`ρ ≥ 1` and the periodic case), or the component is recoded as the output system of a
primitive substitution whose length column satisfies an integral or a Pisot length relation
(`ρ < 1`, d:return-recoding). In the integral case d:integral-pair gives the averaged bound,
which kills `F_ac` (`acPairsVanish_of_avg_bound`); in the Pisot case d:pisot-pair reduces
every pairing to the pure point parts. The recoded system embeds into `X_w`
(`acPairsVanish_of_embedding`), and the cross-type orthogonality handles the faster coordinate
(`acPairsVanish_swap`).
-/

set_option autoImplicit false

open MeasureTheory Filter ComplexConjugate
open scoped ENNReal

namespace GelfondSarnak.Morphic

noncomputable section

/-- Paper: d:same-component (Theorem "Two speeds on the same component") on `X_w`, from
the return-length alternative, d:integral-pair, d:pisot-pair and the cross-type orthogonality
(`CrossType.lean`). -/
theorem sameComponentX_of (hS2 : MorphicInputs.LebesgueSpectralDecomposition)
    (hX : CrossTypeOrthogonality) (hR : ReturnLengthAlternative) (hI : IntegralPair)
    (hPi : PisotPair) : SameComponentX := by
  intro P D hD μ _ hμ
  have hmp := hμ.toMeasurePreserving
  have hDp : ∀ p : ℕ, p.Prime → 1 ≤ D * p := fun p hp => Nat.mul_pos hD hp.pos
  suffices H : ∃ p₀ : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p₀ < p → p₀ < q →
      ACPairsVanish P μ hmp (D * p) (D * q) by
    obtain ⟨p₀, hp₀⟩ := H
    exact ⟨p₀, fun p q hp hq hpq hp0 hq0 => hp₀ p q hp hq hpq hp0 hq0⟩
  rcases hR P μ hμ with hA | ⟨P', e, ν, hne, hprim, he, hinj, heq, hνprob, hν, hνμ, hcase⟩
  · -- the absolutely continuous pairings vanish directly
    refine ⟨0, fun p q hp hq hpq _ _ => ?_⟩
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact hA D hD p q hp.one_lt.le hlt
    · exact acPairsVanish_swap hS2 hX hmp (hDp p hp) (hDp q hq)
        (hA D hD q p hq.one_lt.le hgt)
  · haveI := hνprob
    rcases hcase with ⟨k, hk, i0, hrel⟩ | ⟨β, hβ, hβn, hPR, i0, hrel⟩
    · -- integral length relation: d:integral-pair
      obtain ⟨p₀, hp₀⟩ := hI P' hne hprim k hk i0 hrel ν hν
      have key : ∀ p q : ℕ, p.Prime → q.Prime → p₀ < p → p < q →
          ACPairsVanish P μ hmp (D * p) (D * q) := by
        intro p q hp hq hp0 hlt
        refine acPairsVanish_of_embedding hmp hν he hinj heq hνμ ?_
        exact acPairsVanish_of_avg_bound hν (c := D * Real.sqrt (p * q))
          (fun F G ε hε => hp₀ D hD p q hp hq hp0 hlt F G ε hε)
      refine ⟨p₀, fun p q hp hq hpq hp0 hq0 => ?_⟩
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · exact key p q hp hq hp0 hlt
      · exact acPairsVanish_swap hS2 hX hmp (hDp p hp) (hDp q hq) (key q p hq hp hq0 hgt)
    · -- Pisot length relation: d:pisot-pair
      obtain ⟨p₀, hp₀⟩ := hPi P' hne hprim β hβ hβn hPR i0 hrel ν hν
      refine ⟨p₀, fun p q hp hq hpq hp0 hq0 => ?_⟩
      exact acPairsVanish_of_embedding hmp hν he hinj heq hνμ
        (acPairsVanish_of_pp_eq hν (hp₀ D hD p q hp hq hpq hp0 hq0))

end

end GelfondSarnak.Morphic
