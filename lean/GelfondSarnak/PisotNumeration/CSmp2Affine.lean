import GelfondSarnak.PisotNumeration.CSmp2Datum

/-!
# Test 2 (integrality and `c:pisot-affine`) for the sampled data

Paper, proof of Proposition `c:arithmetic-sampling`, "The affine and slope tests for this
same measure": "This proves `c:pisot-affine`, including all negative heights. All integer
inputs there are nonnegative for large `Y`, since the translation of `y` is `o(Y)`."

`csmp2_affine_test`: for the datum of `(y, u)` (`csmp2Datum`) with `D_* = B_p L_0 N_β^{M_0}`,
if the integrality holds on the rectangle, every non-reserved bracket
`α_c m_i^{e+k+1} y^ρ u^{k+1}` of order `o` is within `M_f N^{−Ao}` of an integer (this is the
support of the weight, see `CSmp2Near.lean`), and the numerical budget
`(s+1)^4 C_a 48^s J^s W_b M_f N^{1−A} ≤ N^{−5}` holds, then `CSampAffineTest` holds.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The value of `csampWv` as a sum. -/
theorem csmp2_csampWv_apply (c : Fld β) (M₀ b : ℕ) (v : Fin (dimP β - 1) → ℝ)
    (m : Fin (dimP β)) : csampWv β c M₀ b v m = ∑ k, (calgW c M₀ b m k : ℝ) * v k := by
  simp [csampWv, Matrix.mulVec, dotProduct]

/-- Paper: c:arithmetic-sampling, test 2 (`c:pisot-affine`) for the sampled datum. -/
theorem csmp2_affine_test (c : Fld β) (hβ0 : β ≠ 0) {sh : CSampLocalShape β}
    (pp : CSmp2Poly sh) (ε N : ℝ) (y : ℤ) (u : ℕ) (hu : 1 ≤ u)
    (hD : pp.Dst = pp.Bp * (calgL0 c * calgNβ β ^ csampM0 β ε N))
    {A : ℕ} (hA : 3 ≤ A) (hN : 1 ≤ N) (hT : (csampT β ε N : ℝ) ≤ N)
    (hDN : (pp.Dst : ℝ) ≤ N ^ 2) {J Ca Wb Mf : ℝ} (hJ : 1 ≤ J) (hj : ∀ j, (pp.jj j : ℝ) ≤ J)
    (ha : ∀ l ≤ sh.s, |(pp.a l : ℝ)| ≤ Ca)
    (hW : ∀ b ≤ csampM0 β ε N, ∀ m, ∑ k, |(calgW c (csampM0 β ε N) b m k : ℝ)| ≤ Wb)
    (hMf : 0 ≤ Mf)
    (hnum : (sh.s + 1 : ℝ) ^ 4 * (Ca * 48 ^ sh.s * J ^ sh.s * Wb * Mf * N ^ (1 - (A : ℝ))) ≤
      N ^ (-5 : ℝ))
    (hval : ∀ (i : Fin sh.ng) (j : Fin sh.nS) (z t : ℤ), |(z : ℝ)| ≤ 2 * N ^ 2 →
      |(t : ℝ)| ≤ 3 * (csampT β ε N : ℝ) →
        ∃ n : ℕ, ((csmp2Datum pp y u hu).P i j).eval ((z : ℝ) + ((pp.Dst * u : ℕ) : ℝ) * t) = n)
    (hnear : ∀ i, ∀ p ∈ (csmp2Ix sh.s).erase (csmp2I0 sh.s), p.2.1 + 1 ≤ p.1 →
      p.2.2.1 ≤ p.1 - (p.2.1 + 1) → p.2.2.2 ≤ p.2.2.1 → ∀ k,
        circleNorm (csmp2Br (csampAlpha β) (pp.mm i) y u p k) ≤
          Mf * N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ)))) :
    CSampAffineTest c sh ε N (csmp2Datum pp y u hu) := by
  intro i j z t hz ht
  refine ⟨hval i j z t hz ht, fun b hb m => ?_⟩
  set E : ℕ := calgL0 c * calgNβ β ^ csampM0 β ε N with hE
  have hπ : ∀ i', (E : ℝ) * physPoint β (-1 / ((c : ℝ) * β ^ b)) i' =
      (csmp2Vb c (csampM0 β ε N) b i' : ℝ) +
        ∑ k, (calgW c (csampM0 β ε N) b i' k : ℝ) * csampAlpha β k := fun i' => by
    rw [hE, csmp2_qb_decomp c hβ0 hb i']
    rfl
  have hcore := csmp2_affine_core sh.s sh.s_pos pp.a pp.Bp_pos E (csampAlpha β)
    (calgW c (csampM0 β ε N) b) (csmp2Vb c (csampM0 β ε N) b) _ hπ (pp.mm i) (pp.jj j) y z u t m
  have hbound := csmp2_affine_bound sh.s pp.a pp.Bp E (csampAlpha β)
    (calgW c (csampM0 β ε N) b) (pp.mm i) (pp.jj j) y z u t m hA hN hz ht hT
    (by rw [← hD]; exact hDN) hJ
    (by rw [abs_of_nonneg (by positivity)]; exact hj j) ha (hW b hb m) hMf (hnear i)
  rw [distZ, ← circleNorm_eq_abs_sub_round]
  refine le_trans (le_of_eq ?_) ((hcore.trans hbound).trans hnum)
  congr 1
  simp only [csmp2Datum, csmp2_csampPt_eq, csmp2PolyX_eval, csmp2_csampWv_apply]
  have hsum : ∀ q : ℝ, ∑ x, (calgW c (csampM0 β ε N) b m x : ℝ) * (q * csampAlpha β x) =
      q * ∑ x, (calgW c (csampM0 β ε N) b m x : ℝ) * csampAlpha β x := fun q => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  simp only [hD, hE, hsum]
  push_cast
  ring_nf

end GelfondSarnak.PisotNumeration
