import GelfondSarnak.SpectralGap.GapFamH
import GelfondSarnak.SpectralGap.GapMat

/-!
# Fibre invariance of the overlap density

Paper: e:overlap-lemma. For the overlap density `g = re tr(H K)` of an invariant pair of
positive matrix fields:

* cycling traces in the invariance identities gives `P g = g` almost everywhere, where `P` is
  the inverse-fibre average;
* equality in Jensen's inequality for the square root, together with `∫ P √g = ∫ √g`, forces
  `g ∘ M = g` almost everywhere.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory Matrix
open scoped BigOperators

variable {d : ℕ}

/-- Equality in Jensen's inequality for the square root on a finite average forces all values
to agree with their average. -/
theorem gapOvl_sqrt_avg_eq {T : Type*} (s : Finset T) (hs : s.Nonempty) (a : T → ℝ)
    (ha : ∀ t ∈ s, 0 ≤ a t)
    (heq : (s.card : ℝ)⁻¹ * ∑ t ∈ s, Real.sqrt (a t) =
      Real.sqrt ((s.card : ℝ)⁻¹ * ∑ t ∈ s, a t)) :
    ∀ t ∈ s, a t = (s.card : ℝ)⁻¹ * ∑ t ∈ s, a t := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  set n : ℝ := (s.card : ℝ) with hndef
  set S : ℝ := ∑ t ∈ s, Real.sqrt (a t) with hSdef
  set Q : ℝ := ∑ t ∈ s, a t with hQdef
  set m : ℝ := n⁻¹ * S with hmdef
  have hQ0 : 0 ≤ n⁻¹ * Q := mul_nonneg (inv_nonneg.2 hn.le) (Finset.sum_nonneg ha)
  have hm2 : m ^ 2 = n⁻¹ * Q := by rw [heq, Real.sq_sqrt hQ0]
  have hS : S = n * m := by rw [hmdef]; field_simp
  have hexp : ∀ t ∈ s, (Real.sqrt (a t) - m) ^ 2 = a t - 2 * m * Real.sqrt (a t) + m ^ 2 := by
    intro t ht; rw [sub_sq, Real.sq_sqrt (ha t ht)]; ring
  have hsum : ∑ t ∈ s, (Real.sqrt (a t) - m) ^ 2 = 0 := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← hndef, ← hSdef, ← hQdef, hS]
    have h2 : n * m ^ 2 = Q := by rw [hm2]; field_simp
    linear_combination (-1 : ℝ) * h2
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).1 hsum
  intro t ht
  have h1 : Real.sqrt (a t) = m := by
    have := hzero t ht
    nlinarith [sq_nonneg (Real.sqrt (a t) - m)]
  rw [← hm2, ← h1, Real.sq_sqrt (ha t ht)]

/-- Paper: e:overlap-lemma. Cycling traces in the two invariance identities shows that the
overlap density is invariant under the inverse-fibre average. -/
theorem gapOvl_fib_trace (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) (θ : ℝ)
    (B H K : GapT d → Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ᵐ w ∂letterTorusHaar d, H w = θ⁻¹ • gapFib A hA (fun u => B u * H u * (B u)ᴴ) w)
    (hK : ∀ᵐ z ∂letterTorusHaar d, K z = θ⁻¹ • ((B z)ᴴ * K (integerTorusHom A z) * B z)) :
    ∀ᵐ w ∂letterTorusHaar d,
      gapFib A hA (fun u => (Matrix.trace (H u * K u)).re) w = (Matrix.trace (H w * K w)).re := by
  have hN := ae_iff.1 hK
  filter_upwards [hH, gap_ae_fib A hA hN] with w hw hfib
  have hKk : ∀ k ∈ gapKer A hA, K (gapSec A w + k) =
      θ⁻¹ • ((B (gapSec A w + k))ᴴ * K w * B (gapSec A w + k)) := by
    intro k hk
    have h := hfib k hk
    simp only [not_not] at h
    rw [h, map_add, integerTorusHom_gapSec A hA, mem_gapKer.1 hk, add_zero]
  rw [hw]
  unfold gapFib
  simp only [smul_mul_assoc, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
    Complex.smul_re, Complex.re_sum, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hKk k hk, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  set u := gapSec A w + k
  have : Matrix.trace (H u * ((B u)ᴴ * K w * B u)) = Matrix.trace (B u * H u * (B u)ᴴ * K w) := by
    rw [show B u * H u * (B u)ᴴ * K w = B u * (H u * (B u)ᴴ * K w) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm (B u)]
    simp only [Matrix.mul_assoc]
  rw [this]
  ring

/-- Paper: e:overlap-lemma. A nonnegative fibre-invariant density whose square root is
integrable is almost everywhere invariant under the torus endomorphism: equality in Jensen's
inequality holds on almost every fibre because `P √g ≤ √g` and both have the same integral. -/
theorem gapOvl_fib_invariant (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) (g : GapT d → ℝ)
    (hg0 : ∀ u, 0 ≤ g u) (hPg : ∀ᵐ w ∂letterTorusHaar d, gapFib A hA g w = g w)
    (hfm : AEStronglyMeasurable (fun w => Real.sqrt (g w)) (letterTorusHaar d))
    (hfi : Integrable (fun w => Real.sqrt (g w)) (letterTorusHaar d)) :
    ∀ᵐ u ∂letterTorusHaar d, g (integerTorusHom A u) = g u := by
  set f : GapT d → ℝ := fun w => Real.sqrt (g w) with hfdef
  set f' := hfm.mk f
  have hf'sm : StronglyMeasurable f' := hfm.stronglyMeasurable_mk
  have hff' : f =ᵐ[letterTorusHaar d] f' := hfm.ae_eq_mk
  have hne : (gapKer A hA).Nonempty := Finset.card_pos.1 (gapKer_card_pos A hA)
  -- the fibre averages of `f` and `f'` agree almost everywhere
  have hPff' : ∀ᵐ w ∂letterTorusHaar d, gapFib A hA f' w = gapFib A hA f w := by
    filter_upwards [gap_ae_fib A hA (ae_iff.1 hff')] with w hw
    unfold gapFib
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have := hw k hk
    simp only [not_not] at this
    exact this.symm
  -- Jensen: `P f ≤ f`
  have hPf_le : ∀ᵐ w ∂letterTorusHaar d, gapFib A hA f w ≤ f w := by
    filter_upwards [hPg] with w hw
    have := gap_sqrt_avg (gapKer A hA) hne (fun k => g (gapSec A w + k)) (fun k _ => hg0 _)
    simp only [gapFib, smul_eq_mul] at hw ⊢
    rw [hw] at this
    exact this
  have hPf_nonneg : ∀ w, 0 ≤ gapFib A hA f w :=
    gapFib_nonneg A hA (fun u => Real.sqrt_nonneg _)
  have hP'sm : StronglyMeasurable (gapFib A hA f') := stronglyMeasurable_gapFib A hA hf'sm
  have hP'i : Integrable (gapFib A hA f') (letterTorusHaar d) := by
    refine Integrable.mono' hfi hP'sm.aestronglyMeasurable ?_
    filter_upwards [hPff', hPf_le] with w h1 h2
    rw [h1, Real.norm_of_nonneg (hPf_nonneg w)]
    exact h2
  have hint : ∫ w, gapFib A hA f' w ∂letterTorusHaar d = ∫ w, f w ∂letterTorusHaar d := by
    rw [integral_gapFib A hA hf'sm (hfi.congr hff')]
    exact integral_congr_ae hff'.symm
  have hdiff : ∫ w, (f w - gapFib A hA f' w) ∂letterTorusHaar d = 0 := by
    rw [integral_sub hfi hP'i, hint, sub_self]
  have hnn : 0 ≤ᵐ[letterTorusHaar d] fun w => f w - gapFib A hA f' w := by
    filter_upwards [hPff', hPf_le] with w h1 h2
    rw [h1]; simp only [Pi.zero_apply]; linarith
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (hfi.sub hP'i)).1 hdiff
  -- equality in Jensen on almost every fibre
  have hconst : ∀ᵐ w ∂letterTorusHaar d, ∀ k ∈ gapKer A hA, g (gapSec A w + k) = g w := by
    filter_upwards [hz, hPff', hPg] with w h1 h2 h3
    simp only [Pi.zero_apply, h2, sub_eq_zero] at h1
    have heq := gapOvl_sqrt_avg_eq (gapKer A hA) hne (fun k => g (gapSec A w + k))
      (fun k _ => hg0 _) (by
        simp only [gapFib, smul_eq_mul, hfdef] at h1 h3 ⊢
        rw [h3, ← h1])
    intro k hk
    rw [heq k hk]
    simpa only [gapFib, smul_eq_mul] using h3
  filter_upwards [gap_ae_comp A hA hconst] with u hu
  have hk : u - gapSec A (integerTorusHom A u) ∈ gapKer A hA := by
    rw [mem_gapKer, map_sub, integerTorusHom_gapSec A hA, sub_self]
  have := hu _ hk
  rw [add_sub_cancel] at this
  exact this.symm

end GelfondSarnak.Spectral
