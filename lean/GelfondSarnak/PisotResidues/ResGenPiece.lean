import GelfondSarnak.PisotResidues.TorusShift

/-!
# Piecewise-constant functions on the parameter cube

Auxiliary lemmas for the formula (c:pisot-resonance-formula): functions constant off finitely many
affine hyperplanes (`CTermPiecewise`, Lemma `c:ray-tori`) are closed under composition and finite
products, and the Haar average of the indicator of such a set is its volume ("All coefficients
are volumes of finite unions and intersections of polyhedra").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration MeasureTheory Finset

variable {ι : Type} [Fintype ι]

/-- A function determined by a piecewise-constant function is piecewise constant. -/
theorem rg_pw_of_det {f g : (ι → ℝ) → ℂ} {N : ℝ} (hf : CTermPiecewise f N)
    (h : ∀ t t', f t = f t' → g t = g t') : CTermPiecewise g N := by
  obtain ⟨F, hF, hF0, hc⟩ := hf
  exact ⟨F, hF, hF0, fun t ht t' ht' hs => h t t' (hc t ht t' ht' hs)⟩

theorem rg_pw_mono {f : (ι → ℝ) → ℂ} {N N' : ℝ} (hf : CTermPiecewise f N) (h : N ≤ N') :
    CTermPiecewise f N' := by
  obtain ⟨F, hF, hF0, hc⟩ := hf
  exact ⟨F, hF.trans h, hF0, hc⟩

theorem rg_pw_const (c : ℂ) : CTermPiecewise (fun _ : ι → ℝ => c) 0 :=
  ⟨∅, by simp, by simp, fun _ _ _ _ _ => rfl⟩

/-- The product of two piecewise-constant functions. -/
theorem rg_pw_mul {f g : (ι → ℝ) → ℂ} {N₁ N₂ : ℝ} (hf : CTermPiecewise f N₁)
    (hg : CTermPiecewise g N₂) : CTermPiecewise (fun t => f t * g t) (N₁ + N₂) := by
  classical
  obtain ⟨F₁, hF₁, hF₁0, hc₁⟩ := hf
  obtain ⟨F₂, hF₂, hF₂0, hc₂⟩ := hg
  refine ⟨F₁ ∪ F₂, ?_, fun p hp => ?_, fun t ht t' ht' hs => ?_⟩
  · calc ((F₁ ∪ F₂).card : ℝ) ≤ (F₁.card + F₂.card : ℕ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ N₁ + N₂ := by push_cast; linarith
  · rcases Finset.mem_union.1 hp with h | h
    · exact hF₁0 p h
    · exact hF₂0 p h
  · show f t * g t = f t' * g t'
    rw [hc₁ t ht t' ht' fun p hp => hs p (Finset.mem_union_left _ hp),
      hc₂ t ht t' ht' fun p hp => hs p (Finset.mem_union_right _ hp)]

/-- A finite product of piecewise-constant functions. -/
theorem rg_pw_prod (S : Finset ℕ) (f : ℕ → (ι → ℝ) → ℂ) {N : ℝ}
    (hf : ∀ j ∈ S, CTermPiecewise (f j) N) :
    CTermPiecewise (fun t => ∏ j ∈ S, f j t) (S.card * N) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact rg_pw_const 1
  | insert j S hj ih =>
    have h1 := hf j (Finset.mem_insert_self j S)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h3 := rg_pw_mul h1 h2
    simp only [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    refine rg_pw_mono h3 ?_
    push_cast
    linarith

/-- The Haar average of the indicator of a set on which the indicator is piecewise constant is
the volume of its part in the cube. -/
theorem rg_haar_indicator (E : Set (ι → ℝ)) [DecidablePred (· ∈ E)] {N : ℝ}
    (hf : CTermPiecewise (fun t => if t ∈ E then (1 : ℂ) else 0) N) :
    cTermHaar (fun t => if t ∈ E then (1 : ℂ) else 0) =
      (((volume {t | t ∈ cTermCube ι ∧ t ∈ E}).toReal : ℝ) : ℂ) := by
  have hmeas := ts_piecewise_aesm hf
  have hnull : NullMeasurableSet E (volume.restrict (cTermCube ι)) := by
    have := hmeas.nullMeasurableSet_eq_fun
      (aestronglyMeasurable_const (b := (1 : ℂ)))
    convert this using 1
    ext t
    simp only [Set.mem_ofPred_eq]
    by_cases ht : t ∈ E <;> simp [ht]
  have hind : (fun t => if t ∈ E then (1 : ℂ) else 0) = E.indicator (fun _ => (1 : ℂ)) := by
    funext t
    by_cases ht : t ∈ E <;> simp [ht]
  unfold cTermHaar
  rw [hind, integral_indicator₀ hnull, setIntegral_const, Measure.real,
    Measure.restrict_apply₀ hnull]
  have hset : E ∩ cTermCube ι = {t | t ∈ cTermCube ι ∧ t ∈ E} := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact And.comm
  rw [hset]
  simp

end GelfondSarnak.PisotResidues
