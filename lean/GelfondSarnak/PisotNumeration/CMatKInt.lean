import GelfondSarnak.PisotNumeration.CMatKSetup
import GelfondSarnak.PisotNumeration.CMatReduce
import GelfondSarnak.PisotNumeration.CCubeLInt

/-!
# The factors of the cube product and the averaging over the data (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`: the cube product
`∏_ω 𝒞^{|ω|} F(x + ω·y)` is the product of the real entries at the points
`x + ω·y + c_j`; the reference factor is `(ω, j) = (0, 0)` and the other factors are those with
an entry (`CMatKIdx`). The final averaging over the offsets and directions is as for `c:cube`.

* `cmatK_prod_eq`: the reindexing of `cmatProd`.
* `cmatK_integrate`, `cmatK_trivial`: averaging and the trivial bound.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata MeasureTheory ProbabilityTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The offsets with an entry. -/
def cmatKSupp {r : ℕ} (E : Fin r → Option (CMatEntry Q)) : Finset (Fin r) :=
  Finset.univ.filter fun j => (E j).isSome = true

omit [Fintype Q] [DecidableEq Q] in
theorem cmatK_mem_supp {r : ℕ} {E : Fin r → Option (CMatEntry Q)} {j : Fin r} :
    j ∈ cmatKSupp E ↔ (E j).isSome = true := by
  simp [cmatKSupp]

/-- The nonreference factors: the pairs (vertex, offset) other than `(0, 0)` with the offset in
`S` (the offsets with an entry). -/
abbrev CMatKIdx {r : ℕ} (J : ℕ) (hr : 1 ≤ r) (S : Finset (Fin r)) : Type :=
  {p : (Fin J → Bool) × Fin r // p ≠ (fun _ => false, ⟨0, hr⟩) ∧ p.2 ∈ S}

/-- The entries of the factors. -/
def cmatKE {r J : ℕ} {hr : 1 ≤ r} (E : Fin r → Option (CMatEntry Q)) (E₀ : CMatEntry Q) :
    Unit ⊕ CMatKIdx J hr (cmatKSupp E) → CMatEntry Q
  | Sum.inl _ => E₀
  | Sum.inr p => (E p.1.2).get (cmatK_mem_supp.1 p.2.2)

/-- The points of the factors. -/
def cmatKPt {r J : ℕ} {hr : 1 ≤ r} {S : Finset (Fin r)} (c : Fin r → CTorV β)
    (y : Fin J → CTorV β) (x : CTorV β) : Unit ⊕ CMatKIdx J hr S → CTorV β
  | Sum.inl _ => ccubeKVtx c y x (fun _ => false) ⟨0, hr⟩
  | Sum.inr p => ccubeKVtx c y x p.1.1 p.1.2

omit [Fintype Q] [DecidableEq Q] in
theorem cmatK_pt_add {r J : ℕ} {hr : 1 ≤ r} {S : Finset (Fin r)}
    (c : Fin r → CTorV β) (y : Fin J → CTorV β) (x t : CTorV β) (i : Unit ⊕ CMatKIdx J hr S) :
    cmatKPt c y (x + t) i = cmatKPt c y x i + t := by
  rcases i with _ | p <;> exact ccubeK_vtx_add c y x t _ _

omit [Fintype Q] [DecidableEq Q] in
theorem cmatK_pt_inl {r J : ℕ} {hr : 1 ≤ r} {S : Finset (Fin r)}
    {c : Fin r → CTorV β} (hc0 : c ⟨0, hr⟩ = 0) (y : Fin J → CTorV β) (x : CTorV β) :
    cmatKPt (hr := hr) (S := S) c y x (Sum.inl ()) = x := by
  simp [cmatKPt, ccubeKVtx, ccubeVertex, hc0]

omit [Fact (IsIntegral ℤ β)] in
theorem cmatK_entry_ok {r J : ℕ} {hr : 1 ≤ r} {E : Fin r → Option (CMatEntry Q)}
    {E₀ : CMatEntry Q} (hE₀ : E ⟨0, hr⟩ = some E₀) (hE : ∀ j, CMatOptOK (β := β) Nm (E j)) :
    ∀ i : Unit ⊕ CMatKIdx J hr (cmatKSupp E), CMatEntryOK (β := β) Nm (cmatKE E E₀ i) := by
  rintro (_ | ⟨⟨ω, j⟩, hp, hs⟩)
  · have := hE ⟨0, hr⟩
    rw [hE₀] at this
    exact this
  · have := hE j
    simp only [cmatKE]
    obtain ⟨E', hE'⟩ := Option.isSome_iff_exists.1 (cmatK_mem_supp.1 hs)
    simp only [hE'] at this ⊢
    exact this

theorem cmatK_conj_real (n : ℕ) (a : ℝ) : ccubeConj n (a : ℂ) = a := by
  unfold ccubeConj; split_ifs <;> simp

/-- Paper: c:matrix-cube (the factors of the cube product). -/
theorem cmatK_prod_eq (F : PisotFrame Nm β) {r J : ℕ} {hr : 1 ≤ r}
    {E : Fin r → Option (CMatEntry Q)} {E₀ : CMatEntry Q} (hE₀ : E ⟨0, hr⟩ = some E₀)
    (sel : CTorV β → List ℕ) (c : Fin r → CTorV β) (y : Fin J → CTorV β) (x : CTorV β) :
    cmatProd F E sel c y x = ∏ i : Unit ⊕ CMatKIdx J hr (cmatKSupp E),
      ((cmatEntryVal F (cmatKE E E₀ i) (cmatLetters β (sel (cmatKPt c y x i))) : ℝ) : ℂ) := by
  classical
  set f : (Fin J → Bool) × Fin r → ℂ := fun p =>
    ((cmatFactor F (E p.2) (cmatLetters β (sel (ccubeKVtx c y x p.1 p.2))) : ℝ) : ℂ) with hf
  have h1 : cmatProd F E sel c y x = ∏ p, f p := by
    unfold cmatProd cmatF
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [← Complex.ofReal_prod, cmatK_conj_real, Complex.ofReal_prod]
    rfl
  set p₀ : (Fin J → Bool) × Fin r := (fun _ => false, ⟨0, hr⟩) with hp₀
  set P : (Fin J → Bool) × Fin r → Prop := fun p => p ≠ p₀ ∧ p.2 ∈ cmatKSupp E with hP
  rw [h1, ← Finset.prod_filter_mul_prod_filter_not Finset.univ P, Fintype.prod_sum_type,
    mul_comm]
  congr 1
  · rw [Fintype.prod_unique]
    rw [Finset.prod_eq_single_of_mem p₀ (by simp [hP])]
    · show ((cmatFactor F (E p₀.2) _ : ℝ) : ℂ) = _
      rw [show E p₀.2 = some E₀ from hE₀]
      rfl
    · intro p hp hpne
      have hp' : ¬ P p := (Finset.mem_filter.1 hp).2
      have hn : E p.2 = none := by
        by_contra hne
        exact hp' ⟨hpne, cmatK_mem_supp.2 (Option.isSome_iff_ne_none.2 hne)⟩
      simp only [hf, hn, cmatFactor, Complex.ofReal_one]
  · rw [Finset.prod_subtype (Finset.univ.filter P) (p := P) (by simp)]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [hf, cmatKE, cmatKPt]
    obtain ⟨E', hE'⟩ := Option.isSome_iff_exists.1 (cmatK_mem_supp.1 p.2.2)
    congr 2
    simp only [hE', cmatFactor, Option.get_some]

/-- Paper: c:matrix-cube (averaging over the data). -/
theorem cmatK_integrate (F : PisotFrame Nm β) {r J W : ℕ} (E : Fin r → Option (CMatEntry Q))
    (μ : Measure (Fin r → CTorV β)) [IsFiniteMeasure μ]
    (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β)) [∀ i, IsMarkovKernel (ν i)] {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (Bad : Set (Fin r → CTorV β))
    (P : (Fin r → CTorV β) → Set ((Fin J → CTorV β) × CTorV β))
    (hPm : ∀ c, MeasurableSet (P c))
    (hinner : ∀ᵐ c ∂μ, c ∉ Bad → ∀ y,
      ‖∫ x, cmatProd F E (cmatCan W) c y x‖ ≤ A + (volume (Prod.mk y ⁻¹' P c)).toReal)
    (hgood : ∀ c ∉ Bad, (((Measure.pi fun i => ν i c).prod volume) (P c)).toReal ≤ B) :
    ∫ c, ∫ y, ‖∫ x, cmatProd F E (cmatCan W) c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
      (A + B) * (μ Set.univ).toReal + (μ Bad).toReal := by
  classical
  set Bad' := toMeasurable μ Bad with hBad'
  have hBm : MeasurableSet Bad' := measurableSet_toMeasurable μ Bad
  set h : (Fin r → CTorV β) → ℝ := fun c =>
    ∫ y, ‖∫ x, cmatProd F E (cmatCan W) c y x‖ ∂(Measure.pi fun i => ν i c) with hh
  have hpt : ∀ᵐ c ∂μ, h c ≤ A + B + Bad'.indicator (fun _ => (1 : ℝ)) c := by
    filter_upwards [hinner] with c hc
    by_cases hcb : c ∈ Bad'
    · rw [Set.indicator_of_mem hcb]
      have := (cmat_outer_bounds F E (cmatCan W) ν c).2
      linarith
    · rw [Set.indicator_of_notMem hcb, add_zero]
      have hcb' : c ∉ Bad := fun h' => hcb (subset_toMeasurable μ Bad h')
      calc h c ≤ ∫ y, (A + (volume (Prod.mk y ⁻¹' P c)).toReal) ∂(Measure.pi fun i => ν i c) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (ccubeL_slice_integrable _ (hPm c) A)
              (Filter.Eventually.of_forall fun y => hc hcb' y)
        _ = A + (((Measure.pi fun i => ν i c).prod volume) (P c)).toReal := by
            rw [integral_add (integrable_const A)
              ((ccubeL_slice_integrable _ (hPm c) 0).congr
                (Filter.Eventually.of_forall fun y => by simp)), integral_const,
              ccubeL_slice_integral _ (hPm c)]
            simp
        _ ≤ A + B := by linarith [hgood c hcb']
  have hint : Integrable (fun c => A + B + Bad'.indicator (fun _ => (1 : ℝ)) c) μ :=
    (integrable_const _).add ((integrable_const (1 : ℝ)).indicator hBm)
  calc ∫ c, h c ∂μ ≤ ∫ c, (A + B + Bad'.indicator (fun _ => (1 : ℝ)) c) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun c =>
          (cmat_outer_bounds F E (cmatCan W) ν c).1) hint hpt
    _ = (A + B) * (μ Set.univ).toReal + (μ Bad).toReal := by
        rw [integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator hBm),
          integral_const, integral_indicator hBm, integral_const]
        simp only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_one]
        rw [hBad', measure_toMeasurable]
        ring

/-- The trivial bound `𝔼|∫G| ≤ M`. -/
theorem cmatK_trivial (F : PisotFrame Nm β) {r J W : ℕ} (E : Fin r → Option (CMatEntry Q))
    (μ : Measure (Fin r → CTorV β)) [IsFiniteMeasure μ]
    (ν : Fin J → Kernel (Fin r → CTorV β) (CTorV β)) [∀ i, IsMarkovKernel (ν i)] {M : ℝ}
    (hμM : μ Set.univ ≤ ENNReal.ofReal M) :
    ∫ c, ∫ y, ‖∫ x, cmatProd F E (cmatCan W) c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
      max M 0 := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun c => ?_)).trans
    ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (cmat_outer_bounds F E (cmatCan W) ν c).1]
    exact (cmat_outer_bounds F E (cmatCan W) ν c).2
  · rw [one_mul]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (hμM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

end GelfondSarnak.PisotNumeration
