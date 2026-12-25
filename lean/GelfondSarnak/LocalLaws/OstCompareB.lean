import GelfondSarnak.LocalLaws.OstCompareA

/-!
# (cllt:o-compare), the exact main terms

Paper, `cllt:o-llt`, proof, Paragraph "Selected positions": "For these exact zeros the
indicator contributes its actual probability and the arc coefficient its Haar integral. The sum
over `c` therefore contributes `ρ̂_X(j)`."

* `ost_arc_integral`: `∫_𝕋 e(jG_c(x)/d) dx = ∑_{k ∈ [d]} Pr_x(G_c(x) ≡ k) e(jk/d)`;
* `ost_rhoHat_eq`: `ρ̂_X(j) = ∑_{c ∈ [Bd]} Pr(n ≡ c) ∫ e(jG_{P(c)+b}/d)`;
* `ost_split_main`: the splitting of an expanded double sum into exact zeros and the rest.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory Matrix UnitAddTorus
open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

variable {a : ℕ → ℕ} {A : ℕ}

/-! ## The Haar integral of the arc readout -/

theorem ost_eR_residue_sum {d : ℕ} (hd : 0 < d) (j : ℕ) (G : ℤ) :
    eR ((j : ℝ) * G / d) =
      ∑ k ∈ range d, (if G ≡ (k : ℤ) [ZMOD (d : ℤ)] then eR ((j : ℝ) * k / d) else 0) := by
  set k₀ : ℕ := (G % d).toNat
  have hk₀ : ((k₀ : ℕ) : ℤ) = G % d := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hk₀lt : k₀ < d := by
    have := Int.emod_lt_of_pos G (by omega : (0 : ℤ) < d)
    omega
  have hGk : G ≡ (k₀ : ℤ) [ZMOD (d : ℤ)] := by
    rw [hk₀]; exact (Int.mod_modEq G d).symm
  rw [Finset.sum_eq_single k₀]
  · rw [ite_cond_eq_true _ _ (eq_true hGk)]; exact ost_eR_modEq hd j hGk
  · intro k hk hne
    refine ite_cond_eq_false _ _ (eq_false ?_)
    intro hGk'
    apply hne
    have h1 : ((k : ℕ) : ℤ) ≡ (k₀ : ℤ) [ZMOD (d : ℤ)] := hGk'.symm.trans hGk
    have h2 := Int.natCast_modEq_iff.mp h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hk), Nat.mod_eq_of_lt hk₀lt] at h2
    exact h2
  · intro h; exact absurd (Finset.mem_range.mpr hk₀lt) h

theorem ost_volume_fin1 (T : Set ℝ) (hT : MeasurableSet T) :
    volume {y : Fin 1 → ℝ | y 0 ∈ T} = volume T := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage hT.nullMeasurableSet
  rw [← h]
  rfl

theorem ost_arc_level_measurable (hb : Bounded a A) (d j₀ : ℕ) (rS sS c k : ℤ) :
    MeasurableSet {x : UnitAddTorus (Fin 1) |
      Gres a d j₀ rS sS c (ostLiftT x 0) ≡ k [ZMOD (d : ℤ)]} := by
  have hm : Measurable fun x : UnitAddTorus (Fin 1) => Gres a d j₀ rS sS c (ostLiftT x 0) :=
    (costu_Gres_measurable hb d j₀ rS sS c).comp ((measurable_pi_apply 0).comp ostLiftT_measurable)
  exact hm ((MeasurableSet.of_discrete : MeasurableSet {g : ℤ | g ≡ k [ZMOD (d : ℤ)]}))

theorem ost_arc_level_volume (hb : Bounded a A) (d j₀ : ℕ) (rS sS c k : ℤ) :
    volume {x : UnitAddTorus (Fin 1) | Gres a d j₀ rS sS c (ostLiftT x 0) ≡ k [ZMOD (d : ℤ)]} =
      volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ Gres a d j₀ rS sS c x ≡ k [ZMOD (d : ℤ)]} := by
  rw [ost_volume_torus (ost_arc_level_measurable hb d j₀ rS sS c k)]
  have hset : ostProj ⁻¹' {x : UnitAddTorus (Fin 1) |
        Gres a d j₀ rS sS c (ostLiftT x 0) ≡ k [ZMOD (d : ℤ)]} ∩
        (Set.univ.pi fun _ : Fin 1 => Set.Ico (0 : ℝ) 1) =
      {y : Fin 1 → ℝ | y 0 ∈ {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
        Gres a d j₀ rS sS c x ≡ k [ZMOD (d : ℤ)]}} := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
    rw [ostLiftT_proj]
    constructor
    · rintro ⟨h1, h2⟩
      have h0 := h2 0
      have h1' : Gres a d j₀ rS sS c (Int.fract (y 0)) ≡ k [ZMOD (d : ℤ)] := h1
      rw [Int.fract_eq_self.mpr h0] at h1'
      exact ⟨h0, h1'⟩
    · rintro ⟨h0, h1⟩
      refine ⟨?_, fun m => ?_⟩
      · show Gres a d j₀ rS sS c (Int.fract (y 0)) ≡ k [ZMOD (d : ℤ)]
        rw [Int.fract_eq_self.mpr h0]; exact h1
      · rw [Subsingleton.elim m 0]; exact h0
  rw [hset, ost_volume_fin1]
  have hm := costu_Gres_measurable hb d j₀ rS sS c
  exact measurableSet_Ico.inter (hm ((MeasurableSet.of_discrete : MeasurableSet {g : ℤ | g ≡ k [ZMOD (d : ℤ)]})))

/-- `∫_𝕋 e(jG_c(x)/d) dx = ∑_{k ∈ [d]} Pr_x(G_c(x) ≡ k) e(jk/d)`. -/
theorem ost_arc_integral (hb : Bounded a A) (j₀ : ℕ) (rS sS c : ℤ) (j : ℕ) :
    ∫ x, ostArcRd a (dAlpha a A) j₀ rS sS c j x =
      ∑ k ∈ range (dAlpha a A),
        (ostGLaw a (dAlpha a A) j₀ rS sS c k : ℂ) * eR ((j : ℝ) * k / dAlpha a A) := by
  classical
  have hd := cost_dAlpha_pos hb
  set d := dAlpha a A
  have hpt : ∀ x : UnitAddTorus (Fin 1), ostArcRd a d j₀ rS sS c j x =
      ∑ k ∈ range d, ({x : UnitAddTorus (Fin 1) |
        Gres a d j₀ rS sS c (ostLiftT x 0) ≡ (k : ℤ) [ZMOD (d : ℤ)]}).indicator
          (fun _ => eR ((j : ℝ) * k / d)) x := by
    intro x
    unfold ostArcRd ostArcF
    rw [ost_eR_residue_sum hd j]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Set.indicator, Set.mem_ofPred_eq]
  simp_rw [hpt]
  rw [integral_finsetSum (range d) (f := fun k x => ({x : UnitAddTorus (Fin 1) |
        Gres a d j₀ rS sS c (ostLiftT x 0) ≡ (k : ℤ) [ZMOD (d : ℤ)]}).indicator
          (fun _ => eR ((j : ℝ) * k / d)) x) fun k _ => (integrable_const _).indicator
    (ost_arc_level_measurable hb d j₀ rS sS c k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator (ost_arc_level_measurable hb d j₀ rS sS c k), setIntegral_const,
    Measure.real, ost_arc_level_volume hb, Complex.real_smul]
  rfl

/-- `ρ̂_X(j) = ∑_{c ∈ [Bd]} Pr(n ≡ c (mod Bd)) ∫ e(jG_{P(c)+b}(x)/d) dx`. -/
theorem ost_rhoHat_eq (hb : Bounded a A) (P : Polynomial ℚ) (b j₀ : ℕ) (rS sS : ℤ)
    (prime : Bool) (X : ℝ) (j : ℕ) :
    ostRhoHat a A P b j₀ rS sS prime X j =
      ∑ c ∈ range (ostB P * dAlpha a A),
        (ostProb prime X (fun n => n % (ostB P * dAlpha a A) = c) : ℂ) *
          ∫ x, ostArcRd a (dAlpha a A) j₀ rS sS (intEval P c + b) j x := by
  unfold ostRhoHat ostRho
  simp_rw [ost_arc_integral hb]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ## Exact zeros in an expanded double sum -/

/-- Splitting `∑_k ∑_p α(k)β(p)M(k,p)` into the exact zeros `k = k₀, λ(p) = 0` and the rest. -/
theorem ost_split_main {κ π : Type} [DecidableEq κ] (K1 : Finset κ) (Pset : Finset π) (k₀ : κ)
    (hk₀ : k₀ ∈ K1) (α : κ → ℂ) (β : π → ℂ) (M : κ → π → ℂ) (Z : π → Prop) [DecidablePred Z]
    (M₀ : ℂ) (hM₀ : ∀ p ∈ Pset, Z p → M k₀ p = M₀) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ k ∈ K1, ∀ p ∈ Pset, ¬ (k = k₀ ∧ Z p) → ‖M k p‖ ≤ η) :
    ‖(∑ k ∈ K1, ∑ p ∈ Pset, α k * β p * M k p) -
        α k₀ * M₀ * ∑ p ∈ Pset.filter Z, β p‖ ≤
      η * ((∑ k ∈ K1, ‖α k‖) * ∑ p ∈ Pset, ‖β p‖) := by
  classical
  have hsplit : ∑ k ∈ K1, ∑ p ∈ Pset, α k * β p * M k p =
      (∑ k ∈ K1, ∑ p ∈ Pset, if k = k₀ ∧ Z p then α k * β p * M k p else 0) +
        ∑ k ∈ K1, ∑ p ∈ Pset, if k = k₀ ∧ Z p then 0 else α k * β p * M k p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  have hmain : ∑ k ∈ K1, ∑ p ∈ Pset, (if k = k₀ ∧ Z p then α k * β p * M k p else 0) =
      α k₀ * M₀ * ∑ p ∈ Pset.filter Z, β p := by
    rw [Finset.sum_eq_single k₀]
    · rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hZ : Z p
      · simp only [true_and, hZ, ite_true]; rw [hM₀ p hp hZ]; ring
      · simp [hZ]
    · intro k _ hne
      refine Finset.sum_eq_zero fun p _ => ?_
      simp [hne]
    · intro h; exact absurd hk₀ h
  rw [hsplit, hmain, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  split_ifs with h
  · rw [norm_zero]; positivity
  · rw [norm_mul, norm_mul]
    have := hη k hk p hp h
    have h0 : 0 ≤ ‖α k‖ * ‖β p‖ := by positivity
    calc ‖α k‖ * ‖β p‖ * ‖M k p‖ ≤ ‖α k‖ * ‖β p‖ * η := mul_le_mul_of_nonneg_left this h0
      _ = η * (‖α k‖ * ‖β p‖) := by ring

end GelfondSarnak.LocalLaws
