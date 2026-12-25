import GelfondSarnak.PisotNumeration.CUpUChain
import GelfondSarnak.PisotNumeration.CUpInsertion

/-!
# The insertion estimate of c:upper-tree

Paper: c:upper-tree, "Insertion". Each step of the chain moves the mean of a function of
modulus at most one by at most `2|h'_c|/X_c` (c:upper-tree, via the shift estimate for the
uniform mean); summing, the mean over the internal variables of `J(X)` is within
`∑_c 2 H_c / X_c` of `𝔼_{x ∈ [⌊N^2⌋]} J(x)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ)

/-- The law of the internal variables. -/
def intLaw : FiniteLaw D.IntV := FiniteLaw.independentPi (fun c => FiniteLaw.uniform (Fin (D.Xr c)))

/-- The shift of step `c`. -/
def shiftAt (y : Fin p.K → ℤ) (ι0 : D.IntV) (c : ℕ) : ℤ :=
  if c = 0 then D.hc τL y ι0 0 else D.hr τL y ι0 c

theorem uniform_shift (M : ℕ) (hM : 0 < M) (F : ℤ → ℂ) (hF : ∀ z, ‖F z‖ ≤ 1) (h : ℤ) :
    letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    ‖(FiniteLaw.uniform (Fin M)).complex (fun x => F ((x.val : ℤ) + 1 + h)) -
      (FiniteLaw.uniform (Fin M)).complex (fun x => F ((x.val : ℤ) + 1))‖ ≤ 2 * |(h : ℝ)| / M := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [← cupT_cupMean_eq M hM F, ← cupT_cupMean_eq M hM (fun z => F (z + h))]
  exact cup_shift_mean_le M F hF h

/-- Paper: c:upper-tree. One step of the insertion chain. -/
theorem chain_step (y : Fin p.K → ℤ) (J : ℤ → ℂ) (hJ : ∀ z, ‖J z‖ ≤ 1) (c : Fin (p.P + 1))
    (H : ℝ) (hH : ∀ ι0, |(D.shiftAt τL y ι0 c.val : ℝ)| ≤ H) :
    ‖D.intLaw.complex (fun ι0 => J (D.Gc τL y ι0 (c.val + 1))) -
      D.intLaw.complex (fun ι0 => J (D.Gc τL y ι0 c.val))‖ ≤ 2 * H / D.Xr c := by
  unfold intLaw
  apply FiniteLaw.independentPi_coordinate_difference _ c
  intro v
  have hX : (0 : ℝ) < D.Xr c := by exact_mod_cast D.Xr_pos c
  by_cases hc0 : c.val = 0
  · have e1 : ∀ x : Fin (D.Xr c), D.Gc τL y (Function.update v c x) c.val = (x.val : ℤ) + 1 := by
      intro x; rw [hc0, Gc_zero, ← hc0, D.xv_update_self]
    have e2 : ∀ x : Fin (D.Xr c), D.Gc τL y (Function.update v c x) (c.val + 1) =
        (x.val : ℤ) + 1 + D.hc τL y v 0 := by
      intro x; rw [Gc_succ, e1, ← hc0, D.hc_update]
    simp_rw [e1, e2]
    refine (uniform_shift (D.Xr c) (D.Xr_pos c) J hJ _).trans ?_
    have := hH v
    unfold shiftAt at this
    rw [if_pos hc0] at this
    exact div_le_div_of_nonneg_right (by linarith) hX.le
  · obtain ⟨u, hu⟩ : ∃ u : Fin p.P, c.val = u.val + 1 := ⟨⟨c.val - 1, by omega⟩, by simp; omega⟩
    set A := D.Gc τL y v (u.val + 1) - D.Dn τL v (p.recNode u) * D.xv v (u.val + 1)
    set B := D.Dn τL v (p.recNode u)
    have e1 : ∀ x : Fin (D.Xr c), D.Gc τL y (Function.update v c x) c.val =
        A + B * ((x.val : ℤ) + 1) := by
      intro x; rw [hu]; exact D.Gc_affine τL y v u c hu x
    have e2 : ∀ x : Fin (D.Xr c), D.Gc τL y (Function.update v c x) (c.val + 1) =
        A + B * ((x.val : ℤ) + 1 + D.hr τL y v c.val) := by
      intro x
      rw [Gc_succ, e1, D.hc_update, hu, D.hc_eq]
      ring
    simp_rw [e1, e2]
    refine (uniform_shift (D.Xr c) (D.Xr_pos c) (fun z => J (A + B * z)) (fun z => hJ _) _).trans ?_
    have := hH v
    unfold shiftAt at this
    rw [if_neg hc0] at this
    exact div_le_div_of_nonneg_right (by linarith) hX.le

/-- The sizes `X_c` indexed by naturals. -/
def Xn (c : ℕ) : ℝ := if h : c < p.P + 1 then (D.Xr ⟨c, h⟩ : ℝ) else 1

/-- Paper: c:upper-tree. The whole insertion chain. -/
theorem chain (y : Fin p.K → ℤ) (J : ℤ → ℂ) (hJ : ∀ z, ‖J z‖ ≤ 1) (H : ℕ → ℝ)
    (hH : ∀ (c : Fin (p.P + 1)) ι0, |(D.shiftAt τL y ι0 c.val : ℝ)| ≤ H c.val) :
    ∀ k : ℕ, k ≤ p.P + 1 →
      ‖D.intLaw.complex (fun ι0 => J (D.Gc τL y ι0 k)) -
        D.intLaw.complex (fun ι0 => J (D.Gc τL y ι0 0))‖ ≤
        ∑ c ∈ Finset.range k, 2 * H c / D.Xn c := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hstep := D.chain_step τL y J hJ ⟨k, by omega⟩ (H k) (fun ι0 => hH ⟨k, by omega⟩ ι0)
    have hXn : D.Xn k = (D.Xr ⟨k, by omega⟩ : ℝ) := by unfold Xn; rw [dif_pos (by omega)]
    rw [Finset.sum_range_succ, hXn]
    calc _ ≤ ‖D.intLaw.complex (fun ι0 => J (D.Gc τL y ι0 (k + 1))) -
            D.intLaw.complex (fun ι0 => J (D.Gc τL y ι0 k))‖ +
          ‖D.intLaw.complex (fun ι0 => J (D.Gc τL y ι0 k)) -
            D.intLaw.complex (fun ι0 => J (D.Gc τL y ι0 0))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by have := ih (by omega); simp only at hstep; linarith

/-- The mean of `J(x_o)` is the uniform mean over `[X_o]`. -/
theorem chain_base (y : Fin p.K → ℤ) (J : ℤ → ℂ) :
    D.intLaw.complex (fun ι0 => J (D.Gc τL y ι0 0)) = cupMean (D.Xr 0) J := by
  have h0 : ∀ ι0, D.Gc τL y ι0 0 = ((ι0 0).val : ℤ) + 1 := by
    intro ι0; rw [Gc_zero]; unfold xv; rw [dif_pos (by omega)]; rfl
  simp_rw [h0]
  unfold intLaw
  rw [FiniteLaw.independentPi_resample_complex _ 0]
  have h1 : ∀ v : D.IntV, (FiniteLaw.uniform (Fin (D.Xr 0))).complex
      (fun x => J (((Function.update v 0 x) 0).val + 1)) = cupMean (D.Xr 0) J := by
    intro v
    simp only [Function.update_self]
    exact (cupT_cupMean_eq _ (D.Xr_pos 0) J).symm
  simp_rw [h1]
  exact FiniteLaw.complex_const _ _

end CUpUDat

end GelfondSarnak.PisotNumeration
