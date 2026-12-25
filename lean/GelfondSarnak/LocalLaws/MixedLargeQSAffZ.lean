import GelfondSarnak.LocalLaws.MixedLargeQSAff
import GelfondSarnak.PisotNumeration.CSmp2AffBound

/-!
# Mixed character bounds, case Q: the Zeckendorf affine relation

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-tests`, paragraph "Affine relations and
inactive lower windows": "Expand `B_0 P(t+j)` into powers of `t` and then expand
`φ(P_{ij}(z+dt) − P_{ij}(z))`. Apart from fixed integer factors the terms are
`(φ/B_0) m_i^l y^v z^{l−v−k} d^k t^k`, `1 ≤ k ≤ l−v`, `0 ≤ v < l ≤ s`. A constrained row makes
this term of norm `≪ N^{1/1000+2(l−v)−100(s+5)(l−v)}` … In case Q there are no reserved terms,
hence `‖φ(P_{i0}(z+dt) − P_{i0}(z))‖ ≤ N^{-2A_*}`."

The expansion and the term bounds are those of `PisotNumeration.csmp2_affine_core` and
`PisotNumeration.csmp2_affine_bound` (Pisot sampling). There the reserved index `(s, 0, s−1, s−1)` (the
term `v_i t`) is split off. In case Q every row is constrained, so the copies below keep the
whole index box (`mixedQ_affine_core_full`, `mixedQ_affine_bound_full`; copies of the cited
lemmas without the reserved term, provenance `PisotNumeration/CSmp2AffCore.lean`,
`PisotNumeration/CSmp2AffBound.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration Finset

/-- Copy of `PisotNumeration.csmp2_affine_core` with the whole index box (no reserved term): the affine
difference at the point `π` with `E π = V + W α` is bounded by the brackets of all indices. -/
theorem mixedQ_affine_core_full {d r : ℕ} (s : ℕ) (a : ℕ → ℤ) {Bp : ℕ} (hBp : Bp ≠ 0)
    (E : ℕ) (α : Fin r → ℝ) (W : Fin d → Fin r → ℤ) (V : Fin d → ℤ) (π : Fin d → ℝ)
    (hπ : ∀ i, (E : ℝ) * π i = V i + ∑ c, (W i c : ℝ) * α c) (m j y z u t : ℤ) (i : Fin d) :
    circleNorm ((csmp2PolyR s a Bp ((m : ℝ) * ((y : ℝ) + z + ((Bp * E : ℕ) : ℝ) * u * t) + j) -
        csmp2PolyR s a Bp ((m : ℝ) * ((y : ℝ) + z) + j)) * π i) ≤
      ∑ p ∈ csmp2Ix s,
        |(csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)| *
          ∑ c, |(W i c : ℝ)| * circleNorm (csmp2Br α m y u p c) := by
  rw [csmp2_expand s a hBp E m j y z u t, csmp2_sum_Ix]
  set f : ℕ × ℕ × ℕ × ℕ → ℝ := fun p =>
    (csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ) *
      ((m : ℝ) ^ (p.2.2.1 + p.2.1 + 1) * (y : ℝ) ^ p.2.2.2 * (u : ℝ) ^ (p.2.1 + 1)) with hf
  set Z : ℤ := ∑ p ∈ csmp2Ix s, csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 *
      (m ^ (p.2.2.1 + p.2.1 + 1) * y ^ p.2.2.2 * u ^ (p.2.1 + 1)) * V i with hZ
  have hsplit : (E : ℝ) * (∑ p ∈ csmp2Ix s, f p) * π i =
      (∑ p ∈ csmp2Ix s, (csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ) *
        ∑ c, (W i c : ℝ) * csmp2Br α m y u p c) + Z := by
    rw [mul_comm (E : ℝ), mul_assoc, hπ i, Finset.sum_mul, hZ]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hf, csmp2Br, Finset.mul_sum]
    rw [mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hsplit, circleNorm_add_int]
  refine (csamp_circleNorm_sum _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  exact csmp2_circleNorm_int_mul_sum _ (W i) _

/-- Copy of `PisotNumeration.csmp2_affine_bound` with the whole index box: the bracket bounds for all
indices give the total `≤ (s+1)^4 C_a 48^s J^s W_b M_f N^{1−A}`. -/
theorem mixedQ_affine_bound_full {d r : ℕ} (s : ℕ) (a : ℕ → ℤ) (Bp E : ℕ) (α : Fin r → ℝ)
    (W : Fin d → Fin r → ℤ) (m j y z u t : ℤ) (i : Fin d) {N T J Ca Wb Mf : ℝ} {A : ℕ}
    (hA : 3 ≤ A) (hN : 1 ≤ N)
    (hz : |(z : ℝ)| ≤ 2 * N ^ 2) (ht : |(t : ℝ)| ≤ 3 * T) (hT : T ≤ N)
    (hD : ((Bp * E : ℕ) : ℝ) ≤ N ^ 2) (hJ : 1 ≤ J) (hj : |(j : ℝ)| ≤ J)
    (ha : ∀ l ≤ s, |(a l : ℝ)| ≤ Ca) (hW : ∑ c, |(W i c : ℝ)| ≤ Wb) (hMf : 0 ≤ Mf)
    (hnear : ∀ p ∈ csmp2Ix s, p.2.1 + 1 ≤ p.1 →
      p.2.2.1 ≤ p.1 - (p.2.1 + 1) → p.2.2.2 ≤ p.2.2.1 → ∀ c,
        circleNorm (csmp2Br α m y u p c) ≤
          Mf * N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ)))) :
    ∑ p ∈ csmp2Ix s,
        |(csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)| *
          ∑ c, |(W i c : ℝ)| * circleNorm (csmp2Br α m y u p c) ≤
      (s + 1 : ℝ) ^ 4 * (Ca * 48 ^ s * J ^ s * Wb * Mf * N ^ (1 - (A : ℝ))) := by
  have hN0 : 0 < N := by linarith
  have hCa : 0 ≤ Ca := le_trans (abs_nonneg _) (ha 0 (Nat.zero_le _))
  have hWb : 0 ≤ Wb := le_trans (Finset.sum_nonneg fun c _ => abs_nonneg _) hW
  have hterm : ∀ p ∈ csmp2Ix s,
      |(csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)| *
          ∑ c, |(W i c : ℝ)| * circleNorm (csmp2Br α m y u p c) ≤
        Ca * 48 ^ s * J ^ s * Wb * Mf * N ^ (1 - (A : ℝ)) := by
    intro p hp
    by_cases h0 : csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 = 0
    · rw [h0, Int.cast_zero, abs_zero, zero_mul]; positivity
    obtain ⟨h1, h2, h3⟩ := csmp2_coef_ne_zero h0
    have hpl : p.1 ≤ s := by
      simp only [csmp2Ix, mem_product, mem_range] at hp; omega
    set o : ℕ := p.2.2.1 + p.2.1 + 1 - p.2.2.2 with ho
    have ho1 : 1 ≤ o := by omega
    have hc := csmp2_coef_abs_le (s := s) hpl ⟨h1, h2, h3⟩ hN hz ht hT hD hJ hj (ha _ hpl)
    have hsum : ∑ c, |(W i c : ℝ)| * circleNorm (csmp2Br α m y u p c) ≤
        Wb * (Mf * N ^ (-((A : ℝ) * (o : ℝ)))) := by
      calc ∑ c, |(W i c : ℝ)| * circleNorm (csmp2Br α m y u p c)
          ≤ ∑ c, |(W i c : ℝ)| * (Mf * N ^ (-((A : ℝ) * (o : ℝ)))) :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
              (hnear p hp h1 h2 h3 c) (abs_nonneg _)
        _ = (∑ c, |(W i c : ℝ)|) * (Mf * N ^ (-((A : ℝ) * (o : ℝ)))) := by
            rw [Finset.sum_mul]
        _ ≤ Wb * (Mf * N ^ (-((A : ℝ) * (o : ℝ)))) := by gcongr
    have hpow : N ^ (3 * o - 2) * N ^ (-((A : ℝ) * (o : ℝ))) ≤ N ^ (1 - (A : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hN0]
      refine Real.rpow_le_rpow_of_exponent_le hN ?_
      have hA' : (3 : ℝ) ≤ A := by exact_mod_cast hA
      have ho' : (1 : ℝ) ≤ o := by exact_mod_cast ho1
      have hc3 : ((3 * o - 2 : ℕ) : ℝ) = 3 * (o : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc3]
      nlinarith
    calc |(csmp2Coef a Bp E j z t p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ)| *
          ∑ c, |(W i c : ℝ)| * circleNorm (csmp2Br α m y u p c)
        ≤ (Ca * 48 ^ s * J ^ s * N ^ (3 * o - 2)) *
            (Wb * (Mf * N ^ (-((A : ℝ) * (o : ℝ))))) :=
          mul_le_mul hc hsum (Finset.sum_nonneg fun c _ =>
            mul_nonneg (abs_nonneg _) (circleNorm_nonneg _)) (by positivity)
      _ = Ca * 48 ^ s * J ^ s * Wb * Mf * (N ^ (3 * o - 2) * N ^ (-((A : ℝ) * (o : ℝ)))) := by
          ring
      _ ≤ Ca * 48 ^ s * J ^ s * Wb * Mf * N ^ (1 - (A : ℝ)) := by gcongr
  have hcard : ((csmp2Ix s).card : ℝ) ≤ (s + 1 : ℝ) ^ 4 := by
    have h2 : (csmp2Ix s).card ≤ (s + 1) ^ 4 := by
      simp only [csmp2Ix, card_product, card_range]
      have : s ≤ s + 1 := by omega
      calc (s + 1) * (s * ((s + 1) * (s + 1))) ≤ (s + 1) * ((s + 1) * ((s + 1) * (s + 1))) := by
            gcongr
        _ = (s + 1) ^ 4 := by ring
    exact_mod_cast h2
  calc _ ≤ ∑ _p ∈ csmp2Ix s,
        Ca * 48 ^ s * J ^ s * Wb * Mf * N ^ (1 - (A : ℝ)) := Finset.sum_le_sum hterm
    _ = ((csmp2Ix s).card : ℝ) *
        (Ca * 48 ^ s * J ^ s * Wb * Mf * N ^ (1 - (A : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

end GelfondSarnak.LocalLaws
