import GelfondSarnak.LocalLaws.ToolsGauss

/-!
# Orthogonality on the fixed lattice and the full-torus remark

Paper, Section `a:local-tools`:

* the exact identity of the proof of Lemma `a:lattice-inversion`: "On the support of
  `ν_{[k]}`, each `S_i − k_i` is a multiple of `D_i`. Orthogonality on the indicated interval
  therefore gives the exact identity `ν(S = k) = (∏_iD_i)∫_𝓕 ν̂_{[k]}(t)e(−t·k) dt`"
  (`latFourier_inversion`);
* the final observation of the section ("To check the off-centre hypothesis one may instead
  use, on the full torus, [...] Indeed `1_{S≡r} = (∏_iD_i)^{−1}∑_{a mod D} e(a·(S−r)/D)`")
  (`latticeTorusOffCentre_holds`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open MeasureTheory
open scoped BigOperators

/-! ### Measurability -/

theorem measurable_comp_intVec {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {S : Ω → Fin d → ℤ}
    (hS : Measurable S) {X : Type} [MeasurableSpace X] (g : (Fin d → ℤ) → X) :
    Measurable fun ω => g (S ω) :=
  (measurable_of_countable g).comp hS

theorem measurableSet_latResidueSet {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {S : Ω → Fin d → ℤ} (hS : Measurable S) (Dm : Fin d → ℕ) (r : Fin d → ℤ) :
    MeasurableSet (latResidueSet S Dm r) := by
  show MeasurableSet (S ⁻¹' {n : Fin d → ℤ | ∀ i, n i ≡ r i [ZMOD (Dm i : ℤ)]})
  exact hS (Set.to_countable _).measurableSet

theorem norm_e_le_one (x : ℝ) : ‖e x‖ ≤ 1 := le_of_eq (norm_e x)

/-- `‖x‖_𝕋 = |x|` for `|x| ≤ 1/2` (same proof as
`GelfondSarnak.TestGeometry.circleNorm_eq_abs_of_abs_le_half` in `Geometry/UpperWeyl.lean`). -/
theorem circleNorm_eq_abs_of_le_half' {x : ℝ} (hx : |x| ≤ 1 / 2) : circleNorm x = |x| := by
  apply (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2
  simpa only [abs_one] using hx

/-! ### Discrete orthogonality -/

/-- `∑_{0 ≤ a < D} e(an/D) = D·1_{D ∣ n}`. -/
theorem sum_range_e_div {D : ℕ} (hD : 1 ≤ D) (n : ℤ) :
    ∑ a ∈ Finset.range D, e ((a : ℝ) * n / D) = if (D : ℤ) ∣ n then (D : ℂ) else 0 := by
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have : ∀ a ∈ Finset.range D, e ((a : ℝ) * ((D * m : ℤ) : ℝ) / D) = 1 := by
      intro a _
      rw [show (a : ℝ) * ((D * m : ℤ) : ℝ) / D = ((a * m : ℤ) : ℝ) by
        push_cast; field_simp]
      exact e_intCast _
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · set ω := e ((n : ℝ) / D) with hω
    have hpow : ∀ a : ℕ, e ((a : ℝ) * n / D) = ω ^ a := by
      intro a; rw [hω, ← e_nat_mul]; congr 1; ring
    simp_rw [hpow]
    have hne : ω ≠ 1 := by
      intro h1
      obtain ⟨z, hz⟩ := (e_eq_one_iff _).1 h1
      apply h
      refine ⟨z, ?_⟩
      have : (n : ℝ) = D * z := by field_simp at hz; linarith
      exact_mod_cast this
    have hωD : ω ^ D = 1 := by
      rw [hω, ← e_nat_mul, show (D : ℝ) * ((n : ℝ) / D) = (n : ℝ) by field_simp]
      exact e_intCast n
    rw [geom_sum_eq hne, hωD, sub_self, zero_div]

/-- `1_{n ≡ r} = (∏_iD_i)^{−1}∑_{a mod D} e(∑_i a_i(n_i − r_i)/D_i)`. -/
theorem residue_indicator_expansion {d : ℕ} (Dm : Fin d → ℕ) (hD : ∀ i, 1 ≤ Dm i)
    (n r : Fin d → ℤ) :
    (if ∀ i, n i ≡ r i [ZMOD (Dm i : ℤ)] then (1 : ℂ) else 0) =
      (∏ i, (Dm i : ℂ))⁻¹ * ∑ p ∈ Fintype.piFinset (fun i => Finset.range (Dm i)),
        e (∑ i, (p i : ℝ) * ((n i - r i : ℤ) : ℝ) / Dm i) := by
  have hfac : ∀ i, (Dm i : ℂ)⁻¹ * ∑ a ∈ Finset.range (Dm i),
      e ((a : ℝ) * ((n i - r i : ℤ) : ℝ) / Dm i) =
        if n i ≡ r i [ZMOD (Dm i : ℤ)] then 1 else 0 := by
    intro i
    rw [sum_range_e_div (hD i)]
    have hiff : n i ≡ r i [ZMOD (Dm i : ℤ)] ↔ (Dm i : ℤ) ∣ n i - r i := by
      rw [Int.modEq_comm, Int.modEq_iff_dvd]
    by_cases h : (Dm i : ℤ) ∣ n i - r i
    · have h' := hiff.2 h
      have : (Dm i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hD i; omega)
      simp only [h, h', ↓reduceIte]
      field_simp
    · have h' : ¬ n i ≡ r i [ZMOD (Dm i : ℤ)] := fun h' => h (hiff.1 h')
      simp only [h, h', ↓reduceIte, mul_zero]
  have hprod : (∏ i, (if n i ≡ r i [ZMOD (Dm i : ℤ)] then (1 : ℂ) else 0)) =
      if ∀ i, n i ≡ r i [ZMOD (Dm i : ℤ)] then (1 : ℂ) else 0 := by
    rw [Finset.prod_boole]; simp
  rw [← hprod]
  simp_rw [← hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_univ_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [e_sum]

/-! ### The full-torus remark -/

/-- Paper: Section `a:local-tools`, final observation (the full-torus check of the
off-centre hypothesis). -/
theorem latticeTorusOffCentre_holds : LatticeTorusOffCentreStatement := by
  intro d hd Dm hD Ω _ ν _ S hS A B c L hc hL hbound r t ht
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set C : ℂ := ∏ i, (Dm i : ℂ) with hC
  have hDpos : ∀ i, (0 : ℝ) < Dm i := fun i => by have := hD i; positivity
  have hC0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    have := hDpos i; exact_mod_cast this.ne'
  set P := Fintype.piFinset (fun i => Finset.range (Dm i)) with hP
  -- the shifted characters
  let F : (Fin d → ℕ) → Ω → ℂ := fun p ω =>
    e (∑ i, (t i + (p i : ℝ) / Dm i) * (S ω i : ℝ)) * e (-∑ i, (p i : ℝ) * r i / Dm i)
  have hFint : ∀ p, Integrable (F p) ν := by
    intro p
    refine Integrable.of_bound (measurable_comp_intVec hS (fun n =>
      e (∑ i, (t i + (p i : ℝ) / Dm i) * (n i : ℝ)) *
        e (-∑ i, (p i : ℝ) * r i / Dm i))).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    simp only [F, norm_mul, norm_e, mul_one, le_refl]
  have hpt : ∀ ω, (latResidueSet S Dm r).indicator (fun ω => e (∑ i, t i * (S ω i : ℝ))) ω =
      C⁻¹ * ∑ p ∈ P, F p ω := by
    intro ω
    have h1 : (latResidueSet S Dm r).indicator (fun ω => e (∑ i, t i * (S ω i : ℝ))) ω =
        (if ∀ i, S ω i ≡ r i [ZMOD (Dm i : ℤ)] then (1 : ℂ) else 0) *
          e (∑ i, t i * (S ω i : ℝ)) := by
      by_cases hω : ω ∈ latResidueSet S Dm r
      · have hω' : ∀ i, S ω i ≡ r i [ZMOD (Dm i : ℤ)] := hω
        rw [Set.indicator_of_mem hω]
        simp only [hω', implies_true, ↓reduceIte, one_mul]
      · have hω' : ¬ ∀ i, S ω i ≡ r i [ZMOD (Dm i : ℤ)] := hω
        rw [Set.indicator_of_notMem hω]
        simp only [hω', ↓reduceIte, zero_mul]
    rw [h1, residue_indicator_expansion Dm hD, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [F]
    rw [← e_add, ← e_add]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hDpos i).ne'
    push_cast
    field_simp
    ring
  have hrep : latFourier ν S Dm r t = C⁻¹ * ∑ p ∈ P, ∫ ω, F p ω ∂ν := by
    unfold latFourier
    rw [← integral_indicator (measurableSet_latResidueSet hS Dm r)]
    simp_rw [hpt]
    rw [integral_const_mul, integral_finsetSum _ (fun p _ => hFint p)]
  -- the bound for each shifted character
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i => |t i|)
  have hnorm_t : ‖t‖ ≤ |t i₀| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => by
      rw [Real.norm_eq_abs]; exact hi₀ i
  have hti₀ : |t i₀| ≤ 1 / (2 * (Dm i₀ : ℝ)) := ht i₀
  have hcirc : ‖t‖ ≤ circleNorm ((Dm i₀ : ℝ) * t i₀) := by
    have hle : |(Dm i₀ : ℝ) * t i₀| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (hDpos i₀)]
      calc (Dm i₀ : ℝ) * |t i₀| ≤ (Dm i₀ : ℝ) * (1 / (2 * (Dm i₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left hti₀ (hDpos i₀).le
        _ = 1 / 2 := by have := (hDpos i₀).ne'; field_simp
    rw [circleNorm_eq_abs_of_le_half' hle, abs_mul,
      abs_of_pos (hDpos i₀)]
    have h1 : (1 : ℝ) ≤ Dm i₀ := by exact_mod_cast hD i₀
    nlinarith [abs_nonneg (t i₀)]
  have hAB : 0 ≤ A * L ^ B := by
    have h := hbound 0 i₀
    have hpos := Real.exp_pos (-c * L * circleNorm ((Dm i₀ : ℝ) * (0 : Fin d → ℝ) i₀) ^ 2)
    by_contra hneg'
    have hneg := not_le.1 hneg'
    have : A * L ^ B * Real.exp (-c * L * circleNorm ((Dm i₀ : ℝ) * (0 : Fin d → ℝ) i₀) ^ 2)
        < 0 := mul_neg_of_neg_of_pos hneg hpos
    linarith [norm_nonneg (∫ ω, e (∑ i, (0 : Fin d → ℝ) i * (S ω i : ℝ)) ∂ν)]
  have hFb : ∀ p ∈ P, ‖∫ ω, F p ω ∂ν‖ ≤ A * L ^ B * Real.exp (-c * L * ‖t‖ ^ 2) := by
    intro p hp
    have hpi : (p i₀ : ℝ) < Dm i₀ := by
      have := (Fintype.mem_piFinset.1 hp) i₀
      exact_mod_cast Finset.mem_range.1 this
    simp only [F]
    rw [integral_mul_const, norm_mul, norm_e, mul_one]
    have h := hbound (fun i => t i + (p i : ℝ) / Dm i) i₀
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ hAB
    apply Real.exp_le_exp.2
    have hshift : circleNorm ((Dm i₀ : ℝ) * (t i₀ + (p i₀ : ℝ) / Dm i₀)) =
        circleNorm ((Dm i₀ : ℝ) * t i₀) := by
      rw [show (Dm i₀ : ℝ) * (t i₀ + (p i₀ : ℝ) / Dm i₀) =
          (Dm i₀ : ℝ) * t i₀ + ((p i₀ : ℤ) : ℝ) by
        have := (hDpos i₀).ne'; push_cast; field_simp]
      exact circleNorm_add_int _ _
    rw [hshift]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    have hsq : ‖t‖ ^ 2 ≤ circleNorm ((Dm i₀ : ℝ) * t i₀) ^ 2 := pow_le_pow_left₀ h0 hcirc 2
    have hcL : 0 ≤ c * L := mul_nonneg hc hL.le
    nlinarith
  rw [hrep, norm_mul, norm_inv]
  have hcard : (P.card : ℝ) = ‖C‖ := by
    rw [hP, Fintype.card_piFinset, hC, norm_prod]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.card_range, Complex.norm_natCast]
  have hCpos : 0 < ‖C‖ := norm_pos_iff.2 hC0
  calc ‖C‖⁻¹ * ‖∑ p ∈ P, ∫ ω, F p ω ∂ν‖
      ≤ ‖C‖⁻¹ * ∑ p ∈ P, A * L ^ B * Real.exp (-c * L * ‖t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hFb))
          (inv_nonneg.2 hCpos.le)
    _ = A * L ^ B * Real.exp (-c * L * ‖t‖ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        field_simp

end GelfondSarnak.LocalLaws
