import GelfondSarnak.Automata.OffsetMoments
import GelfondSarnak.Carry.Tree

/-!
# Original upper-offset marginals after the low digit cut

The upper offset is exactly the quotient component of `finLowHighEquiv`.
Every upper fiber has the full number of low residues. Consequently the
original event-marginal constant is preserved, with no conditioning on
successful low entry. The canonical carry blocks are the same literal
quotient-and-remainder digits used by the moment theorem.
-/

set_option autoImplicit false

namespace GelfondSarnak.Automata

noncomputable section
open Classical MeasureTheory
open scoped BigOperators

/-- Paper: b:finite-window. The exact upper projection has one
copy of every upper residue for every low residue. -/
theorem sum_finLowHigh_upper {Qlo Qhi : ℕ} (hQlo : 0 < Qlo)
    (test : Fin Qhi → ℝ) :
    (∑ d : Fin (Qlo * Qhi), test ((finLowHighEquiv Qlo Qhi hQlo d).2)) =
      (Qlo : ℝ) * ∑ v : Fin Qhi, test v := by
  calc
    _ = ∑ p : Fin Qlo × Fin Qhi, test p.2 :=
      (finLowHighEquiv Qlo Qhi hQlo).sum_comp (fun p => test p.2)
    _ = _ := by rw [Fintype.sum_prod_type]; simp

/-- Paper: b:finite-window. The actual upper quotient is measurable
whenever the original full residue is measurable. -/
theorem measurable_finLowHigh_upper {Ω : Type*} [MeasurableSpace Ω]
    {Qlo Qhi : ℕ} (hQlo : 0 < Qlo) (D : Ω → Fin (Qlo * Qhi))
    (hD : Measurable D) :
    Measurable (fun x => (finLowHighEquiv Qlo Qhi hQlo (D x)).2) :=
  (measurable_of_finite (fun d : Fin (Qlo * Qhi) =>
    (finLowHighEquiv Qlo Qhi hQlo d).2)).comp hD

/-- Paper: b:finite-window. Summing over all low digits preserves
the original one-offset event marginal with exactly the same constant.
The event remains inside the original full-residue fibers throughout. -/
theorem originalMarginalBound_finLowHigh_upper {Ω : Type*} [MeasurableSpace Ω]
    {Qlo Qhi : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω)
    (hQlo : 0 < Qlo) (hQhi : 0 < Qhi) (D : Ω → Fin (Qlo * Qhi))
    (hD : Measurable D) (C : ℝ) (hbound : OriginalMarginalBound μ E D C) :
    OriginalMarginalBound μ E
      (fun x => (finLowHighEquiv Qlo Qhi hQlo (D x)).2) C := by
  intro v
  let upper : Ω → Fin Qhi := fun x => (finLowHighEquiv Qlo Qhi hQlo (D x)).2
  have hupper : Measurable upper := measurable_finLowHigh_upper hQlo D hD
  have hexact : (∫ x in E, (if upper x = v then (1 : ℝ) else 0) ∂μ) =
      μ.real (E ∩ upper ⁻¹' {v}) := by
    rw [setIntegral_finite_marginal μ E upper hupper (fun u => if u = v then 1 else 0)]
    simp
  have hsum :
      (∑ d : Fin (Qlo * Qhi),
        if (finLowHighEquiv Qlo Qhi hQlo d).2 = v then (1 : ℝ) else 0) = Qlo := by
    rw [sum_finLowHigh_upper hQlo (fun u => if u = v then 1 else 0)]
    simp
  have htransfer := integral_original_marginal_le μ E D hD C hbound
    (fun d => if (finLowHighEquiv Qlo Qhi hQlo d).2 = v then (1 : ℝ) else 0)
    (fun d => by split_ifs <;> norm_num)
  have hQloR : (Qlo : ℝ) ≠ 0 := by exact_mod_cast hQlo.ne'
  have hQhiR : (Qhi : ℝ) ≠ 0 := by exact_mod_cast hQhi.ne'
  have hnormalize : C * ((Qlo : ℝ) / ((Qlo * Qhi : ℕ) : ℝ)) = C / (Qhi : ℝ) := by
    rw [Nat.cast_mul]
    field_simp
  change μ.real (E ∩ upper ⁻¹' {v}) ≤ _
  rw [← hexact]
  simpa only [hsum, hnormalize] using htransfer

/-- Paper: b:finite-window. The original high-coordinate marginal
bound holds simultaneously for every foreign offset, without any joint
independence or conditioning on low-entry success. -/
theorem originalMarginalBounds_finLowHigh_upper {Ω : Type*} [MeasurableSpace Ω]
    {s Qlo Qhi : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω)
    (hQlo : 0 < Qlo) (hQhi : 0 < Qhi) (j₀ : Fin s)
    (D : Ω → Fin s → Fin (Qlo * Qhi))
    (hD : ∀ j, j ≠ j₀ → Measurable (fun x => D x j)) (C : ℝ)
    (hbound : ∀ j, j ≠ j₀ → OriginalMarginalBound μ E (fun x => D x j) C) :
    ∀ j, j ≠ j₀ → OriginalMarginalBound μ E
      (fun x => (finLowHighEquiv Qlo Qhi hQlo (D x j)).2) C := by
  intro j hj
  exact originalMarginalBound_finLowHigh_upper μ E hQlo hQhi
    (fun x => D x j) (hD j hj) C (hbound j hj)

/-- Paper: b:finite-window. The canonical list of numerical upper
blocks is exactly the radix-prefix list used by the original moments. -/
theorem canonicalCarryBlocks_eq_radixPrefix {s R Q : ℕ}
    (hR : 0 < R) (m : ℕ) (D : Fin s → Fin Q) :
    canonicalCarryBlocks hR m (fun j => (D j).val) =
      List.ofFn (fun h j => radixPrefix hR m (D j) h) := by
  unfold canonicalCarryBlocks
  congr 1
  funext h j
  apply Fin.ext
  exact (radixPrefix_apply_val hR m (D j) h).symm

/-- Paper: b:finite-window. After the actual low digit cut, each
canonical upper block is the original quotient followed by the literal
radix block quotient and remainder. -/
theorem upper_radixPrefix_val {Qlo Qhi R : ℕ} (hQlo : 0 < Qlo)
    (hR : 0 < R) (m : ℕ) (D : Fin (Qlo * Qhi)) (h : Fin m) :
    (radixPrefix hR m ((finLowHighEquiv Qlo Qhi hQlo D).2) h).val =
      D.val / Qlo / R ^ h.val % R := by
  rw [radixPrefix_apply_val]
  rfl

end
end GelfondSarnak.Automata
