module

public import GelfondSarnak.Local.CubeAverages
public import GelfondSarnak.Probability.Moments
public import GelfondSarnak.Probability.CoordinateFubini

@[expose] public section

/-! # Upper differencing with all future variables kept inside the final modulus -/

set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.Local

/-- Paper: `b:sp-iteration`.
The untouched future law remains inside the final complex modulus; only the current uniform variable
moves outside after differencing. -/
theorem future_interval_vanDerCorput {Ω : Type*} [Fintype Ω] {B L : ℕ} (hL : 0 < L)
    (future : FiniteLaw Ω) (p : FiniteLaw (Fin B)) (ps : List (FiniteLaw (Fin B)))
    (A : ℤ) (F : Ω → ℤ → ℂ) (hF : ∀ ω y, ‖F ω y‖ ≤ 1) :
    letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
    ‖future.complex (fun ω => intervalMean A L (F ω))‖ ^ (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun t => (FiniteLaw.uniform (Fin L)).real (fun n =>
        ‖future.complex (fun ω => complexCube (F ω) (drawVector t) (A + n.val))‖)) +
          vdError (p :: ps).length B L := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  have hj := future.norm_complex_twoPow_le (fun ω => intervalMean A L (F ω)) (p :: ps).length
  have hv := future.real_mono (fun ω => interval_vanDerCorput p ps A hL (F ω) (hF ω))
  rw [FiniteLaw.real_add, FiniteLaw.real_const] at hv
  have hswap : future.real (fun ω => (drawnCubeMean A L (p :: ps) (F ω)).re) =
      (drawProductLaw (p :: ps)).real (fun t => (FiniteLaw.uniform (Fin L)).real (fun n =>
        (future.complex (fun ω => complexCube (F ω) (drawVector t) (A + n.val))).re)) := by
    simp only [drawnCubeMean, FiniteLaw.complex_re]
    rw [FiniteLaw.real_commute]
    congr 1
    funext t
    have heq (ω : Ω) : drawCube t (F ω) = complexCube (F ω) (drawVector t) :=
      funext (drawCube_eq_complexCube t (F ω))
    simp only [heq, intervalMean_eq_uniform A hL, FiniteLaw.complex_re]
    exact FiniteLaw.real_commute future (FiniteLaw.uniform (Fin L)) _
  rw [hswap] at hv
  apply (hj.trans hv).trans
  apply add_le_add _ (le_refl _)
  apply FiniteLaw.real_mono
  intro t
  apply FiniteLaw.real_mono
  intro n
  exact Complex.re_le_norm _

/-- Paper: `b:sp-iteration`.
Actual original-interval pair bounds remove the assigned factors while every future variable stays
inside the remaining complex average. -/
theorem future_vanDerCorput_remove_factors {Ω : Type*} [Fintype Ω]
    {B L : ℕ} (hL : 0 < L) (future : FiniteLaw Ω)
    (p : FiniteLaw (Fin B)) (ps : List (FiniteLaw (Fin B))) (A : ℤ)
    {ι : Type*} (s : Finset ι) (R : Ω → ℤ → ℂ) (hR : ∀ ω y, ‖R ω y‖ = 1)
    (V : ι → Ω → ℤ → ℂ) (hV : ∀ i ∈ s, ∀ ω y, ‖V i ω y‖ = 1)
    (direction : ι → Fin (p :: ps).length) (ε : ι → ℝ)
    (hpair : ∀ t : DrawSamples B (p :: ps).length, (drawProductLaw (p :: ps)).weight t ≠ 0 →
      ∀ ω i, i ∈ s → ∀ face ∈ cubeFace (direction i),
        (L : ℝ)⁻¹ * ∑ n : Fin L,
          ‖V i ω (A + n.val + ∑ j ∈ face, drawVector t j) -
            V i ω (A + n.val + ∑ j ∈ face, drawVector t j + drawVector t (direction i))‖ ≤ ε i) :
    letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
    ‖future.complex (fun ω => intervalMean A L (fun x => R ω x * ∏ i ∈ s, V i ω x))‖ ^
      (2 ^ (p :: ps).length) ≤
      (drawProductLaw (p :: ps)).real (fun t => (FiniteLaw.uniform (Fin L)).real (fun n =>
        ‖future.complex (fun ω => complexCube (R ω) (drawVector t) (A + n.val))‖)) +
        (∑ i ∈ s, (2 : ℝ) ^ ((p :: ps).length - 1) * ε i) + vdError (p :: ps).length B L := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let F (ω : Ω) (x : ℤ) := R ω x * ∏ i ∈ s, V i ω x
  let C := ∑ i ∈ s, (2 : ℝ) ^ ((p :: ps).length - 1) * ε i
  have hF (ω : Ω) (y : ℤ) : ‖F ω y‖ ≤ 1 := by
    dsimp only [F]
    rw [norm_mul, hR ω y, one_mul, norm_prod]
    exact (Finset.prod_eq_one (fun i hi => hV i hi ω y)).le
  have hv := future_interval_vanDerCorput hL future p ps A F hF
  have hcancel (t : DrawSamples B (p :: ps).length)
      (ht : (drawProductLaw (p :: ps)).weight t ≠ 0) :
      (FiniteLaw.uniform (Fin L)).real (fun n => future.real (fun ω =>
        ‖complexCube (F ω) (drawVector t) (A + n.val) -
          complexCube (R ω) (drawVector t) (A + n.val)‖)) ≤ C := by
    rw [FiniteLaw.real_commute]
    apply future.real_le_const C
    intro ω
    exact expected_cube_factor_cancellation (FiniteLaw.uniform (Fin L)) s
      (fun _ => R ω) (fun _ => hR ω) (fun i _ => V i ω) (fun i hi _ => hV i hi ω)
      (fun _ => drawVector t) (fun n => A + n.val) direction ε
      (by intro i hi face hface; simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using hpair t ht ω i hi face hface)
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
