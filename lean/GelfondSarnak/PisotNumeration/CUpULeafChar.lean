import GelfondSarnak.PisotNumeration.CUpULeafHyp

/-!
# The draw character at the leaves of c:upper-tree

Paper: c:upper-draw-character and c:inherited-leading. At a leaf the step satisfies the
inherited leading condition at the scale `τ_e`; when `Q^{F_e} ≤ N^{τ_e} ≤ Q^{3F_e}` this gives
the radix form of `cupU_leaf_draw_character`, hence item 6 for the tent laws and the uniform
extra laws.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets GelfondSarnak.Drawing Filter Polynomial
open scoped BigOperators
open Classical

/-- Paper: c:inherited-leading. The logarithmic form at a scale `τ` with
`Q^F ≤ N^τ ≤ Q^{3F}` implies the radix form. -/
theorem cupU_radix {dstar d s : ℕ} {N Q τ F : ℝ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hd : 1 ≤ d)
    (h1 : Q ^ F ≤ N ^ τ) (h2 : N ^ τ ≤ Q ^ (3 * F))
    {αC : Fin dstar → ℝ} {D : ℤ} (h : CUpInheritedLeading d s N τ αC D) :
    ∀ a : Fin dstar → ℤ, a ≠ 0 → (∀ m, |(a m : ℝ)| ≤ Q ^ (F / (100 * d))) →
      Q ^ (-(3 * F / 2)) ≤ circleNorm (cupRow a αC * (D : ℝ) ^ s) := by
  intro a ha hb
  have hd' : (0 : ℝ) < 100 * d := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                                     linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have hrow : Q ^ (F / (100 * d)) ≤ N ^ (τ / (100 * d)) := by
    rw [div_eq_mul_inv F, div_eq_mul_inv τ, Real.rpow_mul hQ0, Real.rpow_mul hN0]
    exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hgap : Q ^ (-(3 * F / 2)) ≤ N ^ (-(τ / 2)) := by
    rw [show -(3 * F / 2) = (3 * F) * (-(1 / 2)) by ring,
      show -(τ / 2) = τ * (-(1 / 2)) by ring, Real.rpow_mul hQ0, Real.rpow_mul hN0]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
  exact hgap.trans (h a ha (fun m => (hb m).trans hrow))

namespace CUpUPar

variable (p : CUpUPar) (F₀ : ℝ)

/-- The eventual (in `Q`) draw character at every leaf. -/
def CharEv (Q : ℝ) : Prop :=
  ∀ ℓ : Fin p.K, ∀ (b' B dstar : ℕ), b' ≤ p.d * (p.K + p.s + 5) ^ p.s →
      Q ^ (2 * (p.Fl F₀ ℓ : ℝ) - 1) ≤ B →
      ∀ U : ℝ, 1 ≤ U → U ≤ Q ^ p.Enext F₀ ℓ →
      ∀ law : FiniteLaw (Fin B),
        (∀ f : Fin B → ℂ, ‖law.complex f‖ ≤ (cupLeafRadius Q U p.s ^ b')⁻¹ * linearPeak f) →
      ∀ (αC : Fin dstar → ℝ) (D : ℤ),
        (∀ a : Fin dstar → ℤ, a ≠ 0 →
          (∀ m, |(a m : ℝ)| ≤ Q ^ ((p.Fl F₀ ℓ : ℝ) / (100 * p.d))) →
          Q ^ (-(3 * (p.Fl F₀ ℓ : ℝ) / 2)) ≤ circleNorm (cupRow a αC * (D : ℝ) ^ p.s)) →
      ∀ a' : Fin dstar → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ Q ^ 6) →
      ∀ H : ℝ[X], H.natDegree ≤ p.s → H.coeff p.s = cupRow a' αC * (D : ℝ) ^ p.s →
        ‖law.complex (fun q => e (H.eval (q.val : ℝ)))‖ ≤ Q ^ (-(20 : ℝ))

theorem charEv_eventually : ∀ᶠ Q : ℝ in atTop, p.CharEv F₀ Q := by
  unfold CharEv
  rw [Filter.eventually_all]
  intro ℓ
  exact cupU_leaf_draw_character (K' := p.K) (E' := p.Enext F₀ ℓ) p.hs p.hd

theorem tau_leaf (τL : Fin p.K → ℝ) (e : Fin p.K) : p.tau τL (p.leafNode e) = τL e := by
  unfold CUpUPar.tau
  rw [dif_neg (by simp [CUpUPar.leafNode])]
  congr 1
  exact Fin.ext (by simp [CUpUPar.leafNode])

end CUpUPar

theorem cupU_choose_le (K s : ℕ) (hs : 1 ≤ s) :
    (1 + K + (s - 1)).choose (s - 1) ≤ (K + s + 5) ^ s := by
  calc (1 + K + (s - 1)).choose (s - 1) ≤ (1 + K + (s - 1)) ^ (s - 1) := Nat.choose_le_pow _ _
    _ ≤ (K + s + 5) ^ (s - 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (K + s + 5) ^ s := Nat.pow_le_pow_right (by omega) (by omega)

theorem cupU_floor_ge {Q x : ℝ} (hQ : 2 ≤ Q) (hx : Q ≤ x) :
    Q ^ (-(1 : ℝ)) * x ≤ (max 1 ⌊x⌋₊ : ℕ) := by
  have h1 : x - 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have h2 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ (max 1 ⌊x⌋₊ : ℕ) := by exact_mod_cast le_max_right _ _
  have hQ0 : 0 < Q := by linarith
  rw [Real.rpow_neg_one]
  have : Q⁻¹ * x ≤ x - 1 := by
    rw [inv_mul_le_iff₀ hQ0]
    nlinarith
  linarith

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar) (τL : Fin p.K → ℝ) (F₀ : ℝ)

theorem Bl_ge (hQ : 2 ≤ D.Q) (e : Fin p.K) :
    D.Q ^ (2 * (p.Fl F₀ e : ℝ) - 1) ≤ D.Bl F₀ e := by
  have hQ0 : 0 < D.Q := by linarith
  have hF : 1 ≤ (p.Fl F₀ e : ℝ) := by
    have : 1 ≤ p.Fl F₀ e := Nat.one_le_iff_ne_zero.mpr (by unfold CUpUPar.Fl cupLeafF; have := p.hs; simp; omega)
    exact_mod_cast this
  have hx : D.Q ≤ D.Q ^ (2 * p.Fl F₀ e) := by
    calc D.Q = D.Q ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by
        have : 1 ≤ p.Fl F₀ e := Nat.one_le_iff_ne_zero.mpr (by unfold CUpUPar.Fl cupLeafF; have := p.hs; simp; omega)
        omega)
  have h := cupU_floor_ge hQ hx
  unfold Bl
  calc D.Q ^ (2 * (p.Fl F₀ e : ℝ) - 1) = D.Q ^ (-(1 : ℝ)) * D.Q ^ (2 * p.Fl F₀ e) := by
        rw [Real.rpow_sub hQ0, Real.rpow_one, Real.rpow_neg_one, div_eq_inv_mul]
        congr 1
        rw [← Real.rpow_natCast]; push_cast; ring_nf
    _ ≤ _ := h

/-- Paper: c:upper-draw-character. Item 6 at every leaf. -/
theorem leaf_charProp (hev : p.CharEv F₀ D.Q) (hQ : 2 ≤ D.Q) {C : ℝ} (hC : 1 ≤ C)
    (e : Fin p.K) (ι0 : D.IntV)
    (hinh : ∀ a : Fin dstar → ℤ, a ≠ 0 →
      (∀ m, |(a m : ℝ)| ≤ D.Q ^ ((p.Fl F₀ e : ℝ) / (100 * p.d))) →
      D.Q ^ (-(3 * (p.Fl F₀ e : ℝ) / 2)) ≤
        circleNorm (cupRow a D.αC * ((D.Dn τL ι0 (p.leafNode e) : ℤ) : ℝ) ^ p.s)) :
    (∀ b j z, CUpTLeaf.CharProp p.s D.Q (C * D.Q ^ (-(20 : ℝ))) D.αC (D.lawOf τL F₀ e b j ι0 z)
      (D.Dn τL ι0 (p.leafNode e) * 1)) ∧
    CUpTLeaf.CharProp p.s D.Q (C * D.Q ^ (-(20 : ℝ))) D.αC
      (haveI : Nonempty (Fin (D.Bl F₀ e)) := ⟨⟨0, D.Bl_pos F₀ e⟩⟩
       FiniteLaw.uniform (Fin (D.Bl F₀ e))) (D.Dn τL ι0 (p.leafNode e) * 1) := by
  have hQ20 : 0 ≤ D.Q ^ (-(20 : ℝ)) := by positivity
  have hCc : D.Q ^ (-(20 : ℝ)) ≤ C * D.Q ^ (-(20 : ℝ)) := by nlinarith
  have hU : 1 ≤ D.Ul F₀ e := by unfold Ul; exact one_le_pow₀ (by linarith)
  rw [mul_one]
  refine ⟨fun b j z => ?_, ?_⟩
  · intro a' ha' hab H hH hHc
    have hspec := cupUTent_spec (D.Bl_pos F₀ e) p.s (D.slopeList τL ι0 e b j z) hQ hU
    refine le_trans ?_ hCc
    refine hev e _ _ dstar ?_ (D.Bl_ge F₀ hQ e) (D.Ul F₀ e) hU le_rfl _ hspec.2 D.αC _ hinh
      a' ha' hab H hH hHc
    unfold coefficientCount
    have h1 : 1 + p.K + p.s - 1 = 1 + p.K + (p.s - 1) := by have := p.hs; omega
    rw [h1]
    exact Nat.mul_le_mul_left _ (cupU_choose_le _ _ (one_le_s (p := p)))
  · intro a' ha' hab H hH hHc
    refine le_trans ?_ hCc
    refine hev e 0 _ dstar (Nat.zero_le _) (D.Bl_ge F₀ hQ e) 1 le_rfl
      (one_le_pow₀ (by linarith)) _ ?_ D.αC _ hinh a' ha' hab H hH hHc
    intro f
    rw [pow_zero, inv_one, one_mul]
    exact cupU_uniform_dom (D.Bl_pos F₀ e) f

end CUpUDat

end GelfondSarnak.PisotNumeration
