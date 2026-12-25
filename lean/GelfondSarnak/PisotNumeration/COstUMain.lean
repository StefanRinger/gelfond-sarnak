import GelfondSarnak.PisotNumeration.COstURank
import GelfondSarnak.PisotNumeration.COstUSingle

/-!
# The exact Ostrowski resonance: uniformity when `(s_*, d_α) = 1`

Paper, c:ostrowski-resonance: "If `|S| ≤ s` and `(s_*, d_α) = 1`, the word law is uniform
for every `m`."

* joint uniformity: the rows `(a_{j,l})_{1 ≤ l ≤ s}`, `j ∈ S`, are independent
  (`costu_rows_indep`), so `x ↦ (αV_j(0)/d_α + ∑_l a_{jl} x_l)_j` pushes Haar measure on
  `𝕋^s` to Haar measure on `𝕋^S` and the box volume factorizes (`costu_volume_box`);
* single coordinate: `G_c (mod g₀)` is uniform under Haar measure (`costu_single`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open MeasureTheory Finset Matrix

/-- Paper: c:ostrowski-resonance. If `|S| ≤ s` and `(s_*, d_α) = 1`, the word law is
uniform for every `m`. -/
theorem cost_resonance_uniform_coprime : COstResonanceUniformCoprime := by
  intro a A hb P hP hs1 _ S hS b m j₀ r s hm _ hcop c w
  unfold Wlaw
  set d := dAlpha a A with hd_def
  set g := Nat.gcd m d with hg_def
  have hd : 1 ≤ d := cost_dAlpha_pos hb
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hm
  have hgd : g ∣ d := Nat.gcd_dvd_right m d
  set M : Matrix S (Fin P.natDegree) ℤ := Matrix.of fun j l => rowCoeff P j ((l : ℕ) + 1)
    with hM_def
  have hM : ∀ v : S → ℝ, v ᵥ* M.map (Int.cast : ℤ → ℝ) = 0 → v = 0 := by
    intro v hv
    refine costu_rows_indep P hP hs1 S hS v fun l => ?_
    have := congrFun hv l
    simpa [Matrix.vecMul, dotProduct, hM_def] using this
  set β : S → ℝ := fun j => alpha a * Vval P b j 0 / d with hβ
  set E : S → Set ℝ := fun j => costuB a d j₀ r s (Vval P b j c) g (w j) with hE
  have hbox := costu_volume_box M hM β E
    (fun j => costu_B_measurable hb d j₀ r s _ g _)
    (fun j θ => costu_B_periodic hb d j₀ r s _ g _ θ)
  have hset : {x : Fin P.natDegree → ℝ | (∀ l, x l ∈ Set.Ico (0 : ℝ) 1) ∧ ∀ j ∈ S,
      Gres a d j₀ r s (Vval P b j c)
          (alpha a * Vval P b j 0 / d +
            ∑ l : Fin P.natDegree, (rowCoeff P j (l + 1) : ℝ) * x l) ≡ w j [ZMOD g]} =
      {x : Fin P.natDegree → ℝ | (∀ l, x l ∈ Set.Ico (0 : ℝ) 1) ∧
        ∀ j, β j + ∑ l, (M j l : ℝ) * x l ∈ E j} := by
    ext x
    simp only [Set.mem_ofPred_eq, hβ, hE, hM_def, costuB, Matrix.of_apply, Subtype.forall]
  rw [hset, hbox]
  have hsingle : ∀ j : S, volume (E j ∩ Set.Ico (0 : ℝ) 1) = (g : ENNReal)⁻¹ :=
    fun j => costu_single hb hd j₀ r s _ hcop hg1 hgd _
  simp_rw [hsingle]
  rw [prod_const, card_univ, Fintype.card_coe, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← mul_pow]
  congr 1
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  field_simp

end GelfondSarnak.PisotNumeration.COst
