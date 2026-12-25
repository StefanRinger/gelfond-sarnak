import GelfondSarnak.Effective.Algorithm
import GelfondSarnak.Effective.ExistMain
import GelfondSarnak.Effective.GapMain
import GelfondSarnak.Effective.SoundMain

/-!
# Termination and the moment half of the effective theorem

Paper: e:effective. Both searches terminate for the two classes of substitutions, and the
certificates found on the full torus and on positive integral lines give the first moments with
rational constants.
-/

set_option autoImplicit false

namespace GelfondSarnak.Spectral

variable {d : ℕ}

/-- Both classes consist of substitutions on a nonempty alphabet. -/
theorem effClass_pos {σ : Substitution (Fin d)} {θ : ℝ} (hclass : EffClass σ θ) : 0 < d := by
  rcases hclass with ⟨hirr, -⟩ | rfl
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact absurd (by simpa only [IrreducibleIncidence, Matrix.charpoly_isEmpty] using hirr)
        (not_irreducible_one (M := Polynomial ℚ))
    · exact hd
  · norm_num

/-- Paper: e:effective. The search terminates on every admissible base. -/
theorem effTerminates (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (hclass : EffClass σ θ) (base : EffBase d)
    (hbase : base.Positive) : EffTerminates σ base := by
  obtain ⟨B, hB⟩ := effAux_exists σ θ hprim hθ (effClass_pos hclass)
  obtain ⟨c, -, hc⟩ := effCert_exists_of_gap σ θ hprim hθ base B hB
    (effGapData_holds σ θ hprim hθ hclass base hbase)
  exact ⟨_, effSearch_encode hc⟩

/-- At a level with positive incidence matrix all output words are nonempty. -/
theorem effWordBase_positive {b : ℕ} {σ : Substitution (Fin d)} {B : ℕ} (hB : effAux σ B = true)
    {π : WordOutput d b} (hπ : NontrivialOutput π) : (effWordBase σ π B).Positive := by
  obtain ⟨i, hi⟩ := hπ
  intro k
  have hmem := (effS_aux hB).2.2.1 k i
  refine List.length_pos_iff.mpr fun h0 => hi ?_
  rw [outputWord, List.flatMap_eq_nil_iff] at h0
  exact h0 i hmem

/-- Paper: e:effective. The search for a nontrivial word output terminates. -/
theorem effWordTerminates {b : ℕ} (σ : Substitution (Fin d)) (θ : ℝ)
    (hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ) (hclass : EffClass σ θ)
    (π : WordOutput d b) (hπ : NontrivialOutput π) : EffWordTerminates σ π := by
  obtain ⟨B, hB⟩ := effAux_exists σ θ hprim hθ (effClass_pos hclass)
  have hpos := effWordBase_positive hB hπ
  obtain ⟨c, rfl, hc⟩ := effCert_exists_of_gap σ θ hprim hθ (effWordBase σ π B) B hB
    (effGapData_holds σ θ hprim hθ hclass _ hpos)
  exact ⟨_, effWordSearch_encode hc⟩

/-- Paper: e:effective. Every certificate which passes on a base gives the first moments, with
the rational constant and saving computed from it. -/
theorem effCheck_moment (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (base : EffBase d) (hbase : base.Positive) (c : EffCert d)
    (hc : effCheck σ base c = true) :
    base.MomentBound σ θ (c.momentConst σ) c.momentSaving :=
  effMoment_sound σ θ hprim hθ base hbase c (effS_checked hc).aux
    (effCheck_sound σ θ hθ base hbase c hc)

end GelfondSarnak.Spectral
