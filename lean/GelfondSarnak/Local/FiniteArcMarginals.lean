module

public import GelfondSarnak.Carry.ArcMarginals

@[expose] public section

/-! # Original arc marginals for arbitrary finite data measures -/

set_option autoImplicit false
noncomputable section
namespace GelfondSarnak
open Classical MeasureTheory

/-- Paper: `b:lem-randomoffsets`, half-open arc bounds imply the original residue marginal bounds.
-/
theorem originalMarginalBound_of_finite_arcBound {Ω : Type*} [MeasurableSpace Ω]
    {s Q Q₀ : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (E : Set Ω)
    (hQ₀ : 0 < Q₀) (hdiv : Q₀ ∣ Q) (c : Ω → Fin s → ℝ) (j : Fin s)
    (C : ℝ) (hC : 0 ≤ C)
    (hArc : ∀ I : CircleArc,
      μ.real (E ∩ {x | I.contains (((Q / Q₀ : ℕ) : ℝ) * c x j)}) ≤
        C * (I.length + 1 / (Q₀ : ℝ) ^ 3)) :
    OriginalMarginalBound μ E (fun x => windowResiduesModulo hQ₀ Q (c x) j) (2 * C) := by
  intro d
  let I := windowCellArc hQ₀ d
  have hsub : E ∩ (fun x => windowResiduesModulo hQ₀ Q (c x) j) ⁻¹' {d} ⊆
      E ∩ {x | I.contains (((Q / Q₀ : ℕ) : ℝ) * c x j)} := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have heq : windowResiduesModulo hQ₀ Q (c x) j = d := hx.2
    have hval := congrArg Fin.val heq
    change windowReadout Q (c x j) % Q₀ = d.val at hval
    rw [windowReadout_mod_dvd hQ₀ hdiv] at hval
    exact windowCellArc_contains_of_readout hQ₀ d _ hval
  have hQr : (0 : ℝ) < Q₀ := by exact_mod_cast hQ₀
  have hpow : (Q₀ : ℝ) ≤ (Q₀ : ℝ) ^ 3 := by
    exact_mod_cast (Nat.le_pow (a := Q₀) (show 0 < (3 : ℕ) by decide))
  have hsmall : 1 / (Q₀ : ℝ) ^ 3 ≤ 1 / (Q₀ : ℝ) :=
    one_div_le_one_div_of_le hQr hpow
  calc
    _ ≤ μ.real (E ∩ {x | I.contains (((Q / Q₀ : ℕ) : ℝ) * c x j)}) := measureReal_mono hsub
    _ ≤ C * (I.length + 1 / (Q₀ : ℝ) ^ 3) := hArc I
    _ ≤ (2 * C) / (Q₀ : ℝ) := by
      change C * (1 / (Q₀ : ℝ) + 1 / (Q₀ : ℝ) ^ 3) ≤ (2 * C) / (Q₀ : ℝ)
      calc
        _ ≤ C * (1 / (Q₀ : ℝ) + 1 / (Q₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hC
        _ = (2 * C) / (Q₀ : ℝ) := by ring


end GelfondSarnak
