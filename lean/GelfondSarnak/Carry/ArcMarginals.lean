module

public import GelfondSarnak.Carry.RandomOffsets
public import GelfondSarnak.Carry.ResidueReadout

@[expose] public section

/-! # The sufficient half-open arc marginal condition -/

noncomputable section

namespace GelfondSarnak

open Classical MeasureTheory

/-- Paper: `b:lem-randomoffsets`, a digit cell is a half-open circle arc of length `1/Q`. -/
def windowCellArc {Q : ℕ} (hQ : 0 < Q) (d : Fin Q) : CircleArc where
  start := (d.val : ℝ) / Q
  length := 1 / (Q : ℝ)
  length_nonneg := by positivity
  length_le_one := by
    have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    exact (one_div_le_one_div_of_le zero_lt_one hQr).trans_eq (one_div_one)

/-- Paper: `b:lem-randomoffsets`, every exact digit residue belongs to its half-open cell arc. -/
theorem windowCellArc_contains_of_readout {Q : ℕ} (hQ : 0 < Q) (d : Fin Q)
    (x : ℝ) (hx : windowReadout Q x = d.val) : (windowCellArc hQ d).contains x := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hfloor_nonneg : 0 ≤ ⌊(Q : ℝ) * Int.fract x⌋ :=
    Int.floor_nonneg.2 (mul_nonneg hQr.le (Int.fract_nonneg x))
  have hfloor : ⌊(Q : ℝ) * Int.fract x⌋ = (d.val : ℤ) := by
    rw [← Int.toNat_of_nonneg hfloor_nonneg]
    exact_mod_cast hx
  have hlo : (d.val : ℝ) ≤ (Q : ℝ) * Int.fract x := by
    simpa only [hfloor, Int.cast_natCast] using Int.floor_le ((Q : ℝ) * Int.fract x)
  have hhi : (Q : ℝ) * Int.fract x < (d.val : ℝ) + 1 := by
    simpa only [hfloor, Int.cast_natCast] using Int.lt_floor_add_one ((Q : ℝ) * Int.fract x)
  have hlo' : (d.val : ℝ) / Q ≤ Int.fract x := (div_le_iff₀ hQr).2 (by simpa [mul_comm] using hlo)
  have hhi' : Int.fract x - (d.val : ℝ) / Q < 1 / (Q : ℝ) := by
    apply (lt_div_iff₀ hQr).2
    rw [sub_mul, div_mul_cancel₀ _ hQr.ne']
    nlinarith
  have hlt : Int.fract x - (d.val : ℝ) / Q < 1 := by
    exact lt_of_le_of_lt (sub_le_self _ (by positivity)) (Int.fract_lt_one x)
  change Int.fract (x - (d.val : ℝ) / Q) < 1 / (Q : ℝ)
  rw [← Int.fract_fract_sub, Int.fract_eq_self.2 ⟨sub_nonneg.2 hlo', hlt⟩]
  exact hhi'

/-- Paper: `b:lem-randomoffsets`, half-open arc bounds imply the original residue marginal bounds.
-/
theorem originalMarginalBound_of_arcBound {Ω : Type*} [MeasurableSpace Ω]
    {s Q Q₀ : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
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
