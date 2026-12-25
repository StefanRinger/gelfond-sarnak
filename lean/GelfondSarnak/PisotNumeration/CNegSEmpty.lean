import GelfondSarnak.PisotNumeration.CNegSBoxRep

/-!
# Case (B) sampling: empty data and enlarged intervals

Paper, proof of Proposition `c:arithmetic-sampling`, case (B): short intervals use the empty
data measure (`cnegS_hyp_empty`, `cnegS_rep_empty`), and a representation on `J ⊆ J'` gives one
on `J'` with the extra error `#(J' \ J)/Y` (`cnegS_rep_insert`); analogues of
`csmp4_plh_empty`, `csmp4_rep_empty`, `csmp4_rep_insert`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The empty data measure satisfies the tests of case (B). -/
theorem cnegS_hyp_empty (sh : CSampLocalShape β) (ε N : ℝ)
    (hmass : 0 ≤ sh.massBound) (hsl : 0 ≤ sh.slopeBound) (hCdom : 0 ≤ sh.Cdom)
    (hC₁ : 0 ≤ sh.C₁) (hCF : 0 ≤ sh.CF) (hQ : 0 < csampQ β ε N) :
    CNegLocalHyp sh ε N (csmp4Empty sh) where
  pos := csmp4_plh_empty (1 : Fld β) sh ε N hmass hsl hCdom hC₁ hCF hQ
  root ι := ι.elim0
  affine ι := ι.elim0
  slope := ⟨∅, by
    simp only [Finset.sum_empty]
    exact mul_nonneg hsl (Real.rpow_nonneg hQ.le _), fun ι => ι.elim0⟩

theorem cnegS_rep_empty {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J : Finset ℕ}
    (hplh : CNegLocalHyp sh ε N (csmp4Empty sh)) (hY : 0 < Y)
    (hG : ∀ n, ‖G n‖ ≤ 1) : CNegLocalRep sh ε N k θ en Y G J (J.card / Y) := by
  refine ⟨csmp4Empty sh, hplh, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι,
    fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, fun ι => Fin.elim0 ι, ?_⟩
  have h0 : ∀ (F : Fin (csmp4Empty sh).count → ℂ), ∑ ι, F ι = 0 := fun F =>
    Finset.sum_eq_zero fun ι _ => Fin.elim0 ι
  rw [h0, sub_zero, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
  calc Y⁻¹ * ‖∑ y ∈ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hG y))
          (by positivity)
    _ = J.card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp

/-- Enlarging the interval. -/
theorem cnegS_rep_insert {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} {G : ℕ → ℂ} {J J' : Finset ℕ} {err : ℝ}
    (h : CNegLocalRep sh ε N k θ en Y G J err) (hJ : J ⊆ J') (hY : 0 < Y)
    (hG : ∀ n, ‖G n‖ ≤ 1) :
    CNegLocalRep sh ε N k θ en Y G J' (err + (J' \ J).card / Y) := by
  obtain ⟨data, hd, tw, htw, f, hf, term, hterm, hb⟩ := h
  refine ⟨data, hd, tw, htw, f, hf, term, hterm, ?_⟩
  rw [← Finset.sum_sdiff hJ, mul_add]
  set D := ∑ ι, (data.mass ι : ℂ) * term ι *
    cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι) (data.datum ι).P
      Prod.fst (cnegUpperV ε N) (f ι)
      (fun i j => cnegLowerValue β sh.g₀ ε N i (cnegLower (ccharSign i * θ (en j))))
  have h2 : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y‖ ≤ (J' \ J).card / Y := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
    calc Y⁻¹ * ‖∑ y ∈ J' \ J, G y‖ ≤ Y⁻¹ * ∑ _y ∈ J' \ J, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun y _ => hG y)) (by positivity)
      _ = (J' \ J).card / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp
  calc ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y + (Y : ℂ)⁻¹ * ∑ y ∈ J, G y - D‖
      ≤ ‖(Y : ℂ)⁻¹ * ∑ y ∈ J' \ J, G y‖ + ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y - D‖ := by
        rw [add_sub_assoc]; exact norm_add_le _ _
    _ ≤ (J' \ J).card / Y + err := add_le_add h2 hb
    _ = err + (J' \ J).card / Y := add_comm _ _

end GelfondSarnak.PisotNumeration
