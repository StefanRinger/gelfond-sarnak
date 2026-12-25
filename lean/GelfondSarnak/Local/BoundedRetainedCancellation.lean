import GelfondSarnak.Local.PiRemoval
import GelfondSarnak.Local.UpperCubeAverage
import GelfondSarnak.Automata.FunctionCubes

/-! # Removing unit factors while retaining arbitrary bounded factors

These are bounded-retained variants of the original cube, independent-law,
and future-law cancellation estimates. Every factor being removed still has
modulus exactly one. The retained product may vanish and is never normalized.
-/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: b:thm-window-transfer.
Unit discarded factors cancel with the original pair error even when the
retained factor is merely bounded by one. -/
theorem cube_factor_cancellation_of_retained_bound {a : ℕ} {ι : Type*}
    (s : Finset ι) (R : ℤ → ℂ) (hR : ∀ y, ‖R y‖ ≤ 1) (V : ι → ℤ → ℂ)
    (hV : ∀ i ∈ s, ∀ y, ‖V i y‖ = 1) (b : Fin a → ℤ) (y : ℤ)
    (direction : ι → Fin a) :
    ‖complexCube (fun x => R x * ∏ i ∈ s, V i x) b y - complexCube R b y‖ ≤
      ∑ i ∈ s, ∑ ω ∈ cubeFace (direction i),
        ‖V i (y + ∑ j ∈ ω, b j) - V i (y + ∑ j ∈ ω, b j + b (direction i))‖ := by
  have hRcube : ‖complexCube R b y‖ ≤ 1 :=
    Automata.norm_functionCube_le_one R hR b y
  rw [complexCube_mul, complexCube_prod,
    show complexCube R b y * (∏ i ∈ s, complexCube (V i) b y) - complexCube R b y =
      complexCube R b y * ((∏ i ∈ s, complexCube (V i) b y) - 1) by ring,
    norm_mul]
  apply (mul_le_mul_of_nonneg_right hRcube
    (norm_nonneg ((∏ i ∈ s, complexCube (V i) b y) - 1))).trans
  rw [one_mul]
  have h := norm_prod_sub_prod_le_sum s (fun i => complexCube (V i) b y) (fun _ => 1)
    (fun i hi => (norm_complexCube_eq_one (V i) (hV i hi) b y).le) (fun _ _ => by simp)
  simp only [Finset.prod_const_one] at h
  exact h.trans (Finset.sum_le_sum (fun i hi =>
    norm_cube_sub_one_le_pairs (V i) (hV i hi) b y (direction i)))

/-- Paper: b:thm-window-transfer.
The bounded-retained pair error averages under any unchanged original law. -/
private theorem expected_cube_factor_cancellation_of_retained_bound
    {Ω ι : Type*} [Fintype Ω] {a : ℕ}
    (p : FiniteLaw Ω) (s : Finset ι) (R : Ω → ℤ → ℂ)
    (hR : ∀ x y, ‖R x y‖ ≤ 1) (V : ι → Ω → ℤ → ℂ)
    (hV : ∀ i ∈ s, ∀ x y, ‖V i x y‖ = 1)
    (b : Ω → Fin a → ℤ) (y : Ω → ℤ) (direction : ι → Fin a)
    (ε : ι → ℝ)
    (hpair : ∀ i ∈ s, ∀ ω ∈ cubeFace (direction i),
      p.real (fun x => ‖V i x (y x + ∑ j ∈ ω, b x j) -
        V i x (y x + ∑ j ∈ ω, b x j + b x (direction i))‖) ≤ ε i) :
    p.real (fun x => ‖complexCube (fun z => R x z * ∏ i ∈ s, V i x z) (b x) (y x) -
      complexCube (R x) (b x) (y x)‖) ≤
        ∑ i ∈ s, (2 : ℝ) ^ (a - 1) * ε i := by
  apply (p.real_mono (fun x => cube_factor_cancellation_of_retained_bound s
    (R x) (hR x) (fun i => V i x) (fun i hi => hV i hi x) (b x) (y x) direction)).trans
  rw [finiteLaw_real_finset_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [finiteLaw_real_finset_sum]
  calc
    _ ≤ ∑ _ω ∈ cubeFace (direction i), ε i :=
      Finset.sum_le_sum (fun ω hω => hpair i hi ω hω)
    _ = _ := by simp [cubeFace_card]

/-- Paper: b:thm-window-transfer.
The actual interval mean preserves the bounded-retained cube-removal error. -/
private theorem interval_cube_removal_error_of_retained_bound {a L : ℕ}
    (hL : 0 < L) (A : ℤ) {ι : Type*} (s : Finset ι)
    (R : ℤ → ℂ) (hR : ∀ y, ‖R y‖ ≤ 1)
    (V : ι → ℤ → ℂ) (hV : ∀ i ∈ s, ∀ y, ‖V i y‖ = 1)
    (b : Fin a → ℤ) (direction : ι → Fin a) (ε : ι → ℝ)
    (hpair : ∀ i ∈ s, ∀ ω ∈ cubeFace (direction i),
      (L : ℝ)⁻¹ * ∑ n : Fin L,
        ‖V i (A + n.val + ∑ j ∈ ω, b j) -
          V i (A + n.val + ∑ j ∈ ω, b j + b (direction i))‖ ≤ ε i) :
    ‖intervalMean A L (complexCube (fun x => R x * ∏ i ∈ s, V i x) b) -
      intervalMean A L (complexCube R b)‖ ≤
        ∑ i ∈ s, (2 : ℝ) ^ (a - 1) * ε i := by
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hcancel := expected_cube_factor_cancellation_of_retained_bound
    (FiniteLaw.uniform (Fin L)) s (fun _ => R) (fun _ => hR)
    (fun i _ => V i) (fun i hi _ => hV i hi)
    (fun _ => b) (fun n => A + n.val) direction ε
    (by intro i hi ω hω
        simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using hpair i hi ω hω)
  exact (norm_intervalMean_sub_le hL A _ _).trans (by
    simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using hcancel)

/-- Paper: b:thm-window-transfer.
The original independent family removes unit discarded factors while the
retained factor is only bounded by one. The pair law and endpoint errors
are unchanged, including zero-weight samples. -/
theorem independent_vanDerCorput_remove_factors_of_retained_bound
    {a B L : ℕ} (ha : 0 < a) (hL : 0 < L)
    (p : Fin a → FiniteLaw (Fin B)) (A : ℤ)
    {ι : Type*} (s : Finset ι) (R : ℤ → ℂ) (hR : ∀ y, ‖R y‖ ≤ 1)
    (V : ι → ℤ → ℂ) (hV : ∀ i ∈ s, ∀ y, ‖V i y‖ = 1)
    (direction : ι → Fin a) (ε : ι → ℝ)
    (hpair : ∀ v : Fin a → Fin B × Fin B,
      (FiniteLaw.independent (fun j => (p j).prod (p j))).weight v ≠ 0 →
      ∀ i ∈ s, ∀ ω ∈ cubeFace (direction i),
        (L : ℝ)⁻¹ * ∑ n : Fin L,
          ‖V i (A + n.val + ∑ j ∈ ω, drawDifference (v j)) -
            V i (A + n.val + ∑ j ∈ ω, drawDifference (v j) +
              drawDifference (v (direction i)))‖ ≤ ε i) :
    ‖intervalMean A L (fun x => R x * ∏ i ∈ s, V i x)‖ ^ (2 ^ a) ≤
      (FiniteLaw.independent (fun j => (p j).prod (p j))).real
        (fun v => ‖intervalMean A L (complexCube R (fun j => drawDifference (v j)))‖) +
          (∑ i ∈ s, (2 : ℝ) ^ (a - 1) * ε i) + vdError a B L := by
  let F (x : ℤ) := R x * ∏ i ∈ s, V i x
  let C := ∑ i ∈ s, (2 : ℝ) ^ (a - 1) * ε i
  have hF (y : ℤ) : ‖F y‖ ≤ 1 := by
    dsimp only [F]
    rw [norm_mul, norm_prod, Finset.prod_eq_one (fun i hi => hV i hi y), mul_one]
    exact hR y
  have hstep := interval_vanDerCorput_independent ha hL p A F hF
  have hpoint (v : Fin a → Fin B × Fin B)
      (hv : (FiniteLaw.independent (fun j => (p j).prod (p j))).weight v ≠ 0) :
      ‖intervalMean A L (complexCube F (fun j => drawDifference (v j)))‖ ≤
        ‖intervalMean A L (complexCube R (fun j => drawDifference (v j)))‖ + C := by
    have herr := interval_cube_removal_error_of_retained_bound hL A s R hR V hV
      _ direction ε (hpair v hv)
    have hn := norm_le_norm_add_norm_sub
      (intervalMean A L (complexCube R (fun j => drawDifference (v j))))
      (intervalMean A L (complexCube F (fun j => drawDifference (v j))))
    rw [norm_sub_rev] at hn
    dsimp only [F, C] at *
    linarith
  have hav := (FiniteLaw.independent (fun j => (p j).prod (p j))).real_mono_on_support hpoint
  rw [FiniteLaw.real_add, FiniteLaw.real_const] at hav
  dsimp only [C] at hav
  linarith

/-- Paper: b:thm-window-transfer.
The untouched future law stays inside the final complex modulus while unit
discarded factors are removed. Only the retained factor's unit bound is
used; the original laws, pair errors, and endpoint error are preserved. -/
theorem future_vanDerCorput_remove_factors_of_retained_bound
    {Ω : Type*} [Fintype Ω] {B L : ℕ} (hL : 0 < L)
    (future : FiniteLaw Ω) (p : FiniteLaw (Fin B)) (ps : List (FiniteLaw (Fin B)))
    (A : ℤ) {ι : Type*} (s : Finset ι)
    (R : Ω → ℤ → ℂ) (hR : ∀ ω y, ‖R ω y‖ ≤ 1)
    (V : ι → Ω → ℤ → ℂ) (hV : ∀ i ∈ s, ∀ ω y, ‖V i ω y‖ = 1)
    (direction : ι → Fin (p :: ps).length) (ε : ι → ℝ)
    (hpair : ∀ t : DrawSamples B (p :: ps).length,
      (drawProductLaw (p :: ps)).weight t ≠ 0 →
      ∀ ω i, i ∈ s → ∀ face ∈ cubeFace (direction i),
        (L : ℝ)⁻¹ * ∑ n : Fin L,
          ‖V i ω (A + n.val + ∑ j ∈ face, drawVector t j) -
            V i ω (A + n.val + ∑ j ∈ face, drawVector t j +
              drawVector t (direction i))‖ ≤ ε i) :
    letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    ‖future.complex (fun ω => intervalMean A L (fun x => R ω x * ∏ i ∈ s, V i ω x))‖ ^
      (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun t => (FiniteLaw.uniform (Fin L)).real (fun n =>
        ‖future.complex (fun ω => complexCube (R ω) (drawVector t) (A + n.val))‖)) +
        (∑ i ∈ s, (2 : ℝ) ^ ((p :: ps).length - 1) * ε i) +
          vdError (p :: ps).length B L := by
  letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let F (ω : Ω) (x : ℤ) := R ω x * ∏ i ∈ s, V i ω x
  let C := ∑ i ∈ s, (2 : ℝ) ^ ((p :: ps).length - 1) * ε i
  have hF (ω : Ω) (y : ℤ) : ‖F ω y‖ ≤ 1 := by
    dsimp only [F]
    rw [norm_mul, norm_prod, Finset.prod_eq_one (fun i hi => hV i hi ω y), mul_one]
    exact hR ω y
  have hv := future_interval_vanDerCorput hL future p ps A F hF
  have hcancel (t : DrawSamples B (p :: ps).length)
      (ht : (drawProductLaw (p :: ps)).weight t ≠ 0) :
      (FiniteLaw.uniform (Fin L)).real (fun n => future.real (fun ω =>
        ‖complexCube (F ω) (drawVector t) (A + n.val) -
          complexCube (R ω) (drawVector t) (A + n.val)‖)) ≤ C := by
    rw [FiniteLaw.real_commute]
    apply future.real_le_const C
    intro ω
    exact expected_cube_factor_cancellation_of_retained_bound
      (FiniteLaw.uniform (Fin L)) s
      (fun _ => R ω) (fun _ => hR ω) (fun i _ => V i ω) (fun i hi _ => hV i hi ω)
      (fun _ => drawVector t) (fun n => A + n.val) direction ε
      (by intro i hi face hface
          simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using
            hpair t ht ω i hi face hface)
  have hpoint (t : DrawSamples B (p :: ps).length)
      (ht : (drawProductLaw (p :: ps)).weight t ≠ 0) :
      (FiniteLaw.uniform (Fin L)).real (fun n =>
        ‖future.complex (fun ω => complexCube (F ω) (drawVector t) (A + n.val))‖) ≤
      (FiniteLaw.uniform (Fin L)).real (fun n =>
        ‖future.complex (fun ω => complexCube (R ω) (drawVector t) (A + n.val))‖) + C := by
    have hnorm (n : Fin L) :
        ‖future.complex (fun ω => complexCube (F ω) (drawVector t) (A + n.val))‖ ≤
        ‖future.complex (fun ω => complexCube (R ω) (drawVector t) (A + n.val))‖ +
          future.real (fun ω => ‖complexCube (F ω) (drawVector t) (A + n.val) -
            complexCube (R ω) (drawVector t) (A + n.val)‖) := by
      have hn := norm_le_norm_add_norm_sub
        (future.complex (fun ω => complexCube (R ω) (drawVector t) (A + n.val)))
        (future.complex (fun ω => complexCube (F ω) (drawVector t) (A + n.val)))
      rw [norm_sub_rev, ← FiniteLaw.complex_sub] at hn
      exact hn.trans (add_le_add (le_refl _) (future.norm_complex_le _))
    have hh := (FiniteLaw.uniform (Fin L)).real_mono hnorm
    rw [FiniteLaw.real_add] at hh
    exact hh.trans (add_le_add (le_refl _) (hcancel t ht))
  have hav := (drawProductLaw (p :: ps)).real_mono_on_support hpoint
  rw [FiniteLaw.real_add, FiniteLaw.real_const] at hav
  exact hv.trans (add_le_add hav (le_refl _))

end GelfondSarnak.Local
