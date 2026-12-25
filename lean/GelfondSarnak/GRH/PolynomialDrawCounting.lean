import GelfondSarnak.Probability.DrawProducts
import GelfondSarnak.Differencing.UniformDraws
import GelfondSarnak.Arithmetic.DivisorRefinement

/-!
# Actual product multiplicities of independent polynomial differences

A complete original draw is recovered from the absolute increments, one
original index per coordinate, and one sign bit per coordinate. A positive
product fiber therefore injects into an ordered factorization and this
finite auxiliary record. No conditioning or replacement probability law
is used.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GelfondSarnak.GRH

noncomputable section
open Classical

/-- The auxiliary original index and sign of a sampled difference. -/
def differenceRecord {bound : ℕ} (pair : Fin bound × Fin bound) : Fin bound × Bool :=
  (pair.1, decide (pair.1.val ≤ pair.2.val))

/-- Paper: a:classical-weyl-log. An original pair is recovered from
its absolute difference, first index and sign bit. -/
theorem differenceRecord_recover {bound : ℕ} (first second : Fin bound × Fin bound)
    (habsolute : (drawDifference first).natAbs = (drawDifference second).natAbs)
    (hrecord : differenceRecord first = differenceRecord second) : first = second := by
  have hfirst : first.1 = second.1 := by
    simpa only [differenceRecord] using congrArg (fun x : Fin bound × Bool => x.1) hrecord
  have hsign : (first.1.val ≤ first.2.val) ↔ (second.1.val ≤ second.2.val) := by
    have h := congrArg Prod.snd hrecord
    exact decide_eq_decide.mp h
  apply Prod.ext hfirst
  apply Fin.ext
  have hfirstVal := congrArg Fin.val hfirst
  dsimp only [drawDifference, drawStep] at habsolute
  by_cases h : first.1.val ≤ first.2.val
  · have hs := hsign.mp h
    omega
  · have hs : ¬ second.1.val ≤ second.2.val := fun h' => h (hsign.mpr h')
    omega

/-- The complete finite recovery record in the actual cube-coordinate order. -/
def drawRecords {bound order : ℕ} (draw : DrawSamples bound order) :
    Fin order → Fin bound × Bool :=
  fun i => differenceRecord (drawPairVector draw i)

/-- Paper: a:classical-weyl-log. The full independent draw is uniquely
recovered from its coordinatewise absolute increments and finite record. -/
theorem drawRecords_recover {bound order : ℕ} (first second : DrawSamples bound order)
    (habsolute : ∀ i, (drawVector first i).natAbs = (drawVector second i).natAbs)
    (hrecords : drawRecords first = drawRecords second) : first = second := by
  induction order with
  | zero => exact Subsingleton.elim (α := PUnit) first second
  | succ order ih =>
    have hpairs : first.2 = second.2 := by
      apply differenceRecord_recover
      · exact habsolute 0
      · exact congrFun hrecords 0
    have hprevious : first.1 = second.1 := by
      apply ih
      · intro i
        exact habsolute i.succ
      · funext i
        exact congrFun hrecords i.succ
    exact Prod.ext hprevious hpairs

/-- The actual natural product of the absolute independently sampled increments. -/
def drawAbsoluteProduct {bound order : ℕ} (draw : DrawSamples bound order) : ℕ :=
  ∏ i : Fin order, (drawVector draw i).natAbs

/-- Paper: a:classical-weyl-log. Positive product fibers have no zero
increment, so their increment vectors are actual ordered factorizations. -/
theorem drawAbsoluteProduct_positive_factors {bound order product : ℕ}
    (hproduct : 0 < product) (draw : DrawSamples bound order)
    (heq : drawAbsoluteProduct draw = product) (i : Fin order) :
    0 < (drawVector draw i).natAbs := by
  apply Nat.pos_of_ne_zero
  intro hzero
  have hvanish : drawAbsoluteProduct draw = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  omega

/-- The explicit injection of a product fiber into a factorization and
its original-index/sign record. -/
def drawProductFiberEmbedding (bound order product : ℕ) (hproduct : 0 < product) :
    {draw : DrawSamples bound order // drawAbsoluteProduct draw = product} ↪
      Arithmetic.OrderedFactorization order product × (Fin order → Fin bound × Bool) where
  toFun draw :=
    (⟨fun i => (drawVector draw.val i).natAbs,
      fun i => drawAbsoluteProduct_positive_factors hproduct draw.val draw.property i,
      draw.property⟩, drawRecords draw.val)
  inj' := by
    intro first second heq
    apply Subtype.ext
    apply drawRecords_recover
    · intro i
      have h := congrArg (fun x => (x.1 : Arithmetic.OrderedFactorization order product).val i) heq
      exact h
    · exact congrArg Prod.snd heq

/-- Paper: a:classical-weyl-log. The actual independent product fiber
has at most `d_order(product) * (2*bound)^order` elements. The divisor
function literally counts positive ordered factorizations. -/
theorem drawAbsoluteProduct_fiber_card_le (bound order product : ℕ) (hproduct : 0 < product) :
    Fintype.card {draw : DrawSamples bound order // drawAbsoluteProduct draw = product} ≤
      Arithmetic.divisorCount order product * (2 * bound) ^ order := by
  have h := Fintype.card_le_of_injective
    (drawProductFiberEmbedding bound order product hproduct)
    (drawProductFiberEmbedding bound order product hproduct).injective
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Arithmetic.divisorCount, Nat.mul_comm bound 2] using h

/-- Paper: a:classical-weyl-log. Every actual increment product lies
inside the original finite product box. -/
theorem drawAbsoluteProduct_le {bound order : ℕ} (draw : DrawSamples bound order) :
    drawAbsoluteProduct draw ≤ bound ^ order := by
  calc
    _ ≤ ∏ _i : Fin order, bound := Finset.prod_le_prod'
      (fun i _ => drawVector_natAbs_le draw i)
    _ = _ := by simp

end
end GelfondSarnak.GRH
