module

public import GelfondSarnak.Local.CubeAverages
public import GelfondSarnak.Local.CubeNorm

@[expose] public section

/-! # The retained linear windows give exactly the carry cube under Haar measure -/

set_option autoImplicit false
noncomputable section
open Classical MeasureTheory
open scoped BigOperators ComplexConjugate

namespace GelfondSarnak.Local

theorem conjugatePow_eq_iterate (n : ℕ) (z : ℂ) :
    conjugatePow n z = ((conj : ℂ → ℂ)^[n]) z := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [conjugatePow, ih, Function.iterate_succ_apply']

/-- Paper: lower elimination in b:local-window.
The actual retained linear window product yields the original carry cube,
with increments given by the sampled differences times the retained slope. -/
theorem complexCube_linear_windows {a s : ℕ} (q Q : ℕ)
    (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (x v : ℝ) (b : Fin a → ℤ) (y : ℤ) :
    complexCube (fun t => ∏ j, digitWindow q Q (w j) (x + v * (t : ℝ) + c j)) b y =
      e (haarCubePhase (AddMonoidHom.id UnitAddCircle) q Q w c
        ((x + v * (y : ℝ) : ℝ) : UnitAddCircle)
        (fun i => ((v * (b i : ℝ) : ℝ) : UnitAddCircle))) := by
  rw [haarCubePhase_eq_real (AddMonoidHom.id UnitAddCircle) q Q w c
    ((x + v * (y : ℝ) : ℝ) : UnitAddCircle)
    (fun i => ((v * (b i : ℝ) : ℝ) : UnitAddCircle))
    (x + v * (y : ℝ)) (fun i => v * (b i : ℝ)) rfl (fun _ => rfl),
    e_realCubePhase_eq_windowCubeProduct]
  unfold complexCube windowCubeProduct
  apply Finset.prod_congr rfl
  intro ω _
  rw [conjugatePow_eq_iterate]
  congr 1
  unfold GelfondSarnak.shiftedWindowProduct
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  push_cast
  rw [← Finset.mul_sum]
  ring

/-- Paper: lower elimination in b:local-window.
The Haar replacement error for the complete retained cube is linear in
its original number of jumps, including every conjugated vertex. -/
theorem retained_cube_haar_error {ι : Type*} [Fintype ι] {a s Q : ℕ}
    (hQ : 0 < Q) (q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ)
    (z : Fin a → ℝ) (p : FiniteLaw ι) (u : ι → UnitAddCircle)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdisc : ∀ A : ArcSet,
      |p.real (fun i => if u i ∈ A.carrier then 1 else 0) - A.length| ≤ ε) :
    ‖p.complex (fun i => e (haarCubePhase (AddMonoidHom.id UnitAddCircle) q Q w c
        (u i) (fun j => (z j : UnitAddCircle)))) -
      ∫ x : UnitAddCircle, e (haarCubePhase (AddMonoidHom.id UnitAddCircle) q Q w c
        x (fun j => (z j : UnitAddCircle)))‖ ≤
          (2 + (s : ℝ) * 2 ^ a * Q) * ε := by
  have h := shiftedWindowProduct_haar_error p u
    (Finset.univ : Finset (Fin s × CubeVertex a)) (fun _ => q) (fun _ => Q)
    (fun _ _ => hQ) (cubeFactorWeight w) (cubeFactorOffset c z) hε hdisc
  simp_rw [haarCubePhase_eq_real_lifts, realCubePhase_eq_signed_windows]
  convert h using 1
  simp [CubeVertex, Fintype.card_finset]

/-- Paper: lower elimination in b:local-window.
At fixed offsets and draws the original interval is replaced by the exact
Haar cube, before any averaging of those offsets. -/
theorem interval_retained_cube_le_haar {a s Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L)
    (q : ℕ) (w : Fin s → ℕ → ℝ) (c : Fin s → ℝ) (x v : ℝ) (A : ℤ)
    (b : Fin a → ℤ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdisc : ∀ I : ArcSet,
      |(L : ℝ)⁻¹ * ∑ n : Fin L,
        (if ((x + v * ((A + n.val : ℤ) : ℝ) : ℝ) : UnitAddCircle) ∈ I.carrier then 1 else 0) - I.length| ≤ ε) :
    ‖intervalMean A L (complexCube
      (fun t => ∏ j, digitWindow q Q (w j) (x + v * (t : ℝ) + c j)) b)‖ ≤
        circleCubeNorm q Q w c (fun j => ((v * (b j : ℝ) : ℝ) : UnitAddCircle)) +
          (2 + (s : ℝ) * 2 ^ a * Q) * ε := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  rw [intervalMean_eq_uniform A hL]
  simp_rw [complexCube_linear_windows]
  have h := retained_cube_haar_error hQ q w c (fun j => v * (b j : ℝ))
    (FiniteLaw.uniform (Fin L)) (fun n => ((x + v * ((A + n.val : ℤ) : ℝ) : ℝ) : UnitAddCircle))
    hε (by intro I; simpa only [FiniteLaw.uniform_real, Fintype.card_fin] using hdisc I)
  have hn := norm_le_norm_add_norm_sub
    (∫ x : UnitAddCircle, e (haarCubePhase (AddMonoidHom.id UnitAddCircle) q Q w c
      x (fun j => ((v * (b j : ℝ) : ℝ) : UnitAddCircle))))
    ((FiniteLaw.uniform (Fin L)).complex (fun n =>
      e (haarCubePhase (AddMonoidHom.id UnitAddCircle) q Q w c
        ((x + v * ((A + n.val : ℤ) : ℝ) : ℝ) : UnitAddCircle)
        (fun j => ((v * (b j : ℝ) : ℝ) : UnitAddCircle)))))
  rw [norm_sub_rev] at hn
  unfold circleCubeNorm
  linarith

end GelfondSarnak.Local
