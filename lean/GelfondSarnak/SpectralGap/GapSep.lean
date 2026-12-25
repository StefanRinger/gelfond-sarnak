import GelfondSarnak.SpectralGap.GapMulti
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Basic.NNReal.Basic

/-!
# Modulus separation for the cone constant

Paper: e:period-test (separation constant κ). For finitely many contracting eigenvalues `sv`, `uv`
(modulus `< 1`) and finitely many extra values `ν`, if no product `sv ^ a * uv ^ b * ν i` has
modulus exactly `1`, then there is a constant `0 < κ < 1/6` such that all these moduli stay outside
the annulus `(1 - 4κ, 1 + 4κ)`, and only finitely many of them are `≥ 1 + 4κ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators

/-- A common bound `ρ < 1` for finitely many complex numbers of modulus `< 1`. -/
theorem gapSep_exists_rho {ι : Type} [Fintype ι] (x : ι → ℂ) (hx : ∀ α, ‖x α‖ < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ α, ‖x α‖ ≤ ρ := by
  refine ⟨((Finset.univ.sup fun α => ‖x α‖₊ : NNReal) : ℝ), NNReal.coe_nonneg _, ?_, ?_⟩
  · have : (Finset.univ.sup fun α => ‖x α‖₊ : NNReal) < 1 := by
      rw [Finset.sup_lt_iff (by simp)]
      intro α _
      exact_mod_cast hx α
    exact_mod_cast this
  · intro α
    have : ‖x α‖₊ ≤ Finset.univ.sup fun α => ‖x α‖₊ :=
      Finset.le_sup (f := fun α => ‖x α‖₊) (Finset.mem_univ α)
    exact_mod_cast this

/-- The monomial bound `‖x ^ a‖ ≤ ρ ^ |a|`. -/
theorem gapSep_norm_mono_le {ι : Type} [Fintype ι] (x : ι → ℂ) (ρ : ℝ)
    (hρ : ∀ α, ‖x α‖ ≤ ρ) (a : ι → ℕ) : ‖gapMono x a‖ ≤ ρ ^ gapDeg a := by
  rw [norm_gapMono, ← gapMono_const]
  exact gapMono_le _ _ (fun _ => norm_nonneg _) hρ a

/-- Multi-indices of bounded total degree form a finite set. -/
theorem gapSep_finite_deg_lt {ι : Type} [Fintype ι] (N : ℕ) :
    {a : ι → ℕ | gapDeg a < N}.Finite := by
  refine (Set.Finite.pi (t := fun _ : ι => Set.Iio N) fun _ => Set.finite_Iio N).subset ?_
  intro a ha i _
  simp only [Set.mem_ofPred_eq] at ha
  have : a i ≤ gapDeg a :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact lt_of_le_of_lt this ha

/-- A positive function on a finite set has a positive lower bound there. -/
theorem gapSep_finite_pos_lb {α : Type} (F : Set α) (hF : F.Finite) (g : α → ℝ)
    (hg : ∀ p ∈ F, 0 < g p) : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ F, δ ≤ g p := by
  rcases hF.toFinset.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun p hp => ?_⟩
    have : p ∈ hF.toFinset := hF.mem_toFinset.2 hp
    simp [h] at this
  · obtain ⟨p0, hp0, hmin⟩ := hF.toFinset.exists_min_image g h
    refine ⟨g p0, hg p0 (hF.mem_toFinset.1 hp0), fun p hp => hmin p (hF.mem_toFinset.2 hp)⟩

/-- Paper: e:period-test (separation constant κ). Modulus separation for the cone constant `κ`. -/
theorem gap_separation {S U : Type} [Fintype S] [Fintype U] {d : ℕ}
    (sv : S → ℂ) (hs : ∀ α, ‖sv α‖ < 1) (uv : U → ℂ) (hu : ∀ α, ‖uv α‖ < 1)
    (ν : Fin d → ℂ)
    (hν : ∀ (a : S → ℕ) (b : U → ℕ) (i : Fin d), ‖gapMono sv a * gapMono uv b * ν i‖ ≠ 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 6 ∧
      (∀ a b i, ‖gapMono sv a * gapMono uv b * ν i‖ ≤ 1 - 4 * κ ∨
        1 + 4 * κ ≤ ‖gapMono sv a * gapMono uv b * ν i‖) ∧
      {p : (S → ℕ) × ((U → ℕ) × Fin d) |
        1 + 4 * κ ≤ ‖gapMono sv p.1 * gapMono uv p.2.1 * ν p.2.2‖}.Finite := by
  set f : (S → ℕ) × ((U → ℕ) × Fin d) → ℝ :=
    fun p => ‖gapMono sv p.1 * gapMono uv p.2.1 * ν p.2.2‖ with hf
  obtain ⟨ρ1, hρ10, hρ11, hρ1⟩ := gapSep_exists_rho sv hs
  obtain ⟨ρ2, hρ20, hρ21, hρ2⟩ := gapSep_exists_rho uv hu
  set ρ := max ρ1 ρ2
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hρ10
  have hρ1' : ρ < 1 := max_lt hρ11 hρ21
  set V : ℝ := 1 + ∑ i, ‖ν i‖
  have hV : 0 < V := by positivity
  have hνV : ∀ i, ‖ν i‖ ≤ V := fun i => by
    have := Finset.single_le_sum (f := fun i => ‖ν i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2 * V) by positivity) hρ1'
  -- the bound on large degrees
  have hbig : ∀ p : (S → ℕ) × ((U → ℕ) × Fin d),
      N ≤ gapDeg p.1 + gapDeg p.2.1 → f p ≤ 1 / 2 := by
    intro p hp
    have h1 : ‖gapMono sv p.1‖ ≤ ρ ^ gapDeg p.1 :=
      gapSep_norm_mono_le sv ρ (fun α => (hρ1 α).trans (le_max_left _ _)) p.1
    have h2 : ‖gapMono uv p.2.1‖ ≤ ρ ^ gapDeg p.2.1 :=
      gapSep_norm_mono_le uv ρ (fun α => (hρ2 α).trans (le_max_right _ _)) p.2.1
    have h3 : ρ ^ (gapDeg p.1 + gapDeg p.2.1) ≤ ρ ^ N :=
      pow_le_pow_of_le_one hρ0 hρ1'.le hp
    have hfp : f p = ‖gapMono sv p.1‖ * ‖gapMono uv p.2.1‖ * ‖ν p.2.2‖ := by
      simp [hf]
    rw [hfp]
    calc ‖gapMono sv p.1‖ * ‖gapMono uv p.2.1‖ * ‖ν p.2.2‖
        ≤ ρ ^ gapDeg p.1 * ρ ^ gapDeg p.2.1 * V := by
          gcongr
          exact hνV _
      _ = ρ ^ (gapDeg p.1 + gapDeg p.2.1) * V := by rw [pow_add]
      _ ≤ ρ ^ N * V := by gcongr
      _ ≤ 1 / (2 * V) * V := by gcongr
      _ = 1 / 2 := by field_simp
  -- the finite set of small degrees
  set F : Set ((S → ℕ) × ((U → ℕ) × Fin d)) := {p | gapDeg p.1 + gapDeg p.2.1 < N}
  have hFfin : F.Finite := by
    refine ((gapSep_finite_deg_lt (ι := S) N).prod
      ((gapSep_finite_deg_lt (ι := U) N).prod (Set.finite_univ (α := Fin d)))).subset ?_
    intro p hp
    simp only [F, Set.mem_ofPred_eq] at hp
    refine ⟨?_, ?_, Set.mem_univ _⟩
    · show gapDeg p.1 < N
      omega
    · show gapDeg p.2.1 < N
      omega
  obtain ⟨δ, hδ0, hδ⟩ := gapSep_finite_pos_lb F hFfin (fun p => |f p - 1|)
    (fun p _ => abs_pos.2 (sub_ne_zero.2 (hν p.1 p.2.1 p.2.2)))
  have hall : ∀ p, min δ (1 / 2) ≤ |f p - 1| := by
    intro p
    by_cases hp : p ∈ F
    · exact (min_le_left _ _).trans (hδ p hp)
    · have hle : f p ≤ 1 / 2 := hbig p (by simp only [F, Set.mem_ofPred_eq] at hp; omega)
      refine (min_le_right _ _).trans ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
  have hm0 : 0 < min δ (1 / 2) := lt_min hδ0 (by norm_num)
  refine ⟨min δ (1 / 2) / 8, by positivity, ?_, ?_, ?_⟩
  · have := min_le_right δ (1 / 2)
    linarith
  · intro a b i
    have h := hall (a, b, i)
    rcases le_abs'.1 h with h' | h'
    · left
      show f (a, b, i) ≤ _
      linarith
    · right
      show _ ≤ f (a, b, i)
      linarith
  · refine hFfin.subset ?_
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    by_contra hpF
    have hle : f p ≤ 1 / 2 := hbig p (by simp only [F, Set.mem_ofPred_eq] at hpF; omega)
    have : 0 < min δ (1 / 2) / 8 := by positivity
    have : f p = ‖gapMono sv p.1 * gapMono uv p.2.1 * ν p.2.2‖ := rfl
    linarith

end GelfondSarnak.Spectral
