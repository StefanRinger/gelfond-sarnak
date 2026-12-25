module

public import GelfondSarnak.Drawing.Upper.LeafAsymptotic

@[expose] public section

/-! # The polynomial image distribution of every actual upper leaf law -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Polynomial Filter Classical

/-- Paper: b:sp-inherit. At every prescribed leaf, each genuine upper law has fourth-power arc
discrepancy for all polynomial phases with the inherited leading coefficient. The threshold precedes
every law, every lower coefficient, and every arc. -/
theorem eventual_upper_leaf_discrepancy {s m : ℕ} (hs : 2 ≤ s) (K e : ℕ)
    (hm : m ≤ (K + s + 5) ^ s) :
    ∀ᶠ Q : ℕ in atTop,
      ∀ law : FiniteLaw (Fin (Q ^ (2 * Parameters.leafDifferenceExponent s K e))),
        (∀ f, ‖law.complex f‖ ≤
          (upperRadius Q ((Q : ℝ) ^ Parameters.leafExponent s K (e + 1)) (s - 1) ^ m)⁻¹ * linearPeak f) →
        ∀ P : ℝ[X], P.natDegree ≤ s →
          (∀ k : ℤ, 1 ≤ |(k : ℝ)| →
            |(k : ℝ)| ≤ (Q : ℝ) ^ ((Parameters.leafDifferenceExponent s K e : ℝ) / 10) →
            (Q : ℝ) ^ (-(Parameters.leafDifferenceExponent s K e : ℝ)) ≤ circleNorm ((k : ℝ) * P.coeff s)) →
          ∀ arc : ArcSet,
          |law.real (fun p => if ((P.eval (p.val : ℝ) : ℝ) : UnitAddCircle) ∈ arc.carrier then 1 else 0) - arc.length| ≤
            3 * (Q : ℝ) ^ (-(4 : ℝ)) := by
  let F := Parameters.leafDifferenceExponent s K e
  let E := Parameters.leafExponent s K (e + 1)
  let A := upperLossPower m s E
  have hF : (0 : ℝ) < F := by
    dsimp only [F]
    exact_mod_cast Parameters.leafDifferenceExponent_pos (s := s) (by omega) K e
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hcast : Tendsto (fun Q : ℕ => (Q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    hcast.eventually (eventual_leaf_weyl_error hs K e hm),
    hcast.eventually (eventual_leaf_multiplier_budget hs K e),
    hcast.eventually (Parameters.eventually_floor_rpow_bounds (show 0 < (F : ℝ) / (100 * s) by positivity))]
      with Q hQ herror hmult hH
  intro law hdom P hP hsep arc
  have hQpos : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hB : 0 < Q ^ (2 * F) := pow_pos hQpos _
  have hJ : 0 < Q ^ 8 := pow_pos hQpos _
  have hlength : (Q : ℝ) ^ (2 * (F : ℝ)) ≤ ((Q ^ (2 * F) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    push_cast
    exact le_rfl
  have herror' := herror (Q ^ (2 * F)) hlength
  have hdom' : ∀ f, ‖law.complex f‖ ≤ (Q : ℝ) ^ A * linearPeak f := by
    intro f
    simpa only [upperRadius_loss_power hQpos, E, A] using hdom f
  have hmode := upper_law_polynomial_discrepancy hs hB hH.1 hJ law
    (pow_nonneg hQr.le A) hdom' P hP arc (Real.rpow_pos_of_pos hQr (-(F : ℝ)))
    (Real.rpow_nonneg hQr.le (-((A : ℝ) + 20)))
    (by simpa only [Nat.cast_pow, F] using hmult) hsep herror'
  have hloss : (Q : ℝ) ^ A * (Q : ℝ) ^ (-((A : ℝ) + 20)) = (Q : ℝ) ^ (-(20 : ℝ)) := by
    rw [← Real.rpow_natCast (Q : ℝ) A, ← Real.rpow_add hQr]
    congr 1
    ring
  rw [hloss] at hmode
  exact hmode.trans (leaf_arc_error (by omega))

end GelfondSarnak.Drawing
