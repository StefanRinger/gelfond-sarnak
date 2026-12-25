import GelfondSarnak.PisotNumeration.CLocTreeData
import GelfondSarnak.PisotNumeration.CLocEmp
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# The offsets of the upper-tree vertices at `R_*`

Paper, c:pisot-local (proof): "Its nonzero-copy marginals supply test 4 for those copies;
the original copies retain test 4 by undoing its insertion."

* At a vertex `σ ≠ 0` the offset `α_*(P_gj(z_σ) − P_gj_*(z_0))`, as a function of the first
  draw of the last direction `K` of `σ`, is `e(H(p))` with `[p^s]H = a'α_* C_g D_K^s`; the
  conditional draw characters `c:upper-draw-character` bound its character means
  (`cloc_vertex_char`).
* At `σ = 0` the offset is a function of `X'`, whose law is that of `x` up to `C Q^{-5}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory UnitAddTorus Polynomial

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- `P(Dp + z)` has degree at most `s` and `p^s`-coefficient `lead(P) D^s`. -/
theorem cloc_comp_linear (P : ℝ[X]) {s : ℕ} (hs : 1 ≤ s) (hdeg : P.natDegree = s) (D z : ℝ) :
    (P.comp (C D * X + C z)).natDegree ≤ s ∧
      (P.comp (C D * X + C z)).coeff s = P.leadingCoeff * D ^ s := by
  by_cases hD : D = 0
  · subst hD
    simp only [map_zero, zero_mul, zero_add, comp_C, natDegree_C, zero_le, true_and]
    rw [coeff_C, if_neg (by omega), zero_pow (by omega), mul_zero]
  · have h1 := natDegree_linear (R := ℝ) (b := z) hD
    refine ⟨?_, ?_⟩
    · calc _ ≤ P.natDegree * (C D * X + C z).natDegree := natDegree_comp_le
        _ = s := by rw [h1, hdeg, mul_one]
    · have := coeff_comp_degree_mul_degree (p := P) (q := C D * X + C z) (by rw [h1]; norm_num)
      rw [h1, mul_one, leadingCoeff_linear hD, hdeg] at this
      exact this

/-- `q_b(z) = z q_b(1)` coordinatewise. -/
theorem cloc_csampPt_eq (c : ℝ) (b : ℕ) (z : ℝ) (m : Fin (dimP β)) :
    csampPt β c b z m = z * csampPt β c b 1 m := by
  unfold csampPt physPoint; ring

/-- Characters of a scaled point: `e(k · q_b(z)) = e(z (k · q_b(1)))`. -/
theorem cloc_mFourier_csampPt (c : ℝ) (b : ℕ) (k : Fin (dimP β) → ℤ) (z : ℝ) :
    mFourier k (ctorProj (csampPt β c b z)) = e (z * cupRow k (csampPt β c b 1)) := by
  have hs : (∑ i, (k i : ℝ) * csampPt β c b z i) = z * cupRow k (csampPt β c b 1) := by
    simp_rw [cloc_csampPt_eq c b z]
    unfold cupRow
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [ctorTor_mFourier_proj, e_eq_exp, hs]
  push_cast
  ring_nf

namespace CUpHistory

variable {A B : ℕ} (h : CUpHistory A B)

/-- A vertex depends only on the pairs up to its last direction. -/
theorem cloc_point_take (b : h.Base) (l : List (Fin B × Fin B)) (σ : Fin A → Bool) (K : ℕ)
    (hK : ∀ k, σ k = true → k.val ≤ K) : h.point b l σ = h.point b (l.take (K + 1)) σ := by
  unfold point
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : σ k = true
  · rw [if_pos hk, if_pos hk]
    unfold pairDiff
    rw [List.getElem?_take, if_pos (by have := hK k hk; omega)]
  · simp [hk]

/-- Appending the pair of the last direction `K` of `σ` moves the vertex by `D_K (p − p')`. -/
theorem cloc_point_append (b : h.Base) (pre : List (Fin B × Fin B)) (K : ℕ) (hKA : K < A)
    (hpre : pre.length = K) (σ : Fin A → Bool) (hK : ∀ k, σ k = true → k.val ≤ K)
    (hσK : σ ⟨K, hKA⟩ = true) (p p' : Fin B) :
    h.point b (pre ++ [(p, p')]) σ = h.point b pre σ + h.D b ⟨K, hKA⟩ * ((p : ℤ) - p') := by
  unfold point
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨K, hKA⟩ : Fin A)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨K, hKA⟩ : Fin A)), if_pos hσK, if_pos hσK]
  have e1 : pairDiff (pre ++ [(p, p')]) ⟨K, hKA⟩ = (p : ℤ) - p' := by
    unfold pairDiff
    rw [List.getElem?_append_right (by simp [hpre])]
    simp [hpre]
  have e2 : pairDiff pre ⟨K, hKA⟩ = 0 := by
    unfold pairDiff
    rw [List.getElem?_eq_none (by simp [hpre])]
    rfl
  rw [e1, e2, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkK : k ≠ ⟨K, hKA⟩ := Finset.ne_of_mem_erase hk
  by_cases hs : σ k = true
  · have hlt : k.val < K := by
      have := hK k hs
      have : k.val ≠ K := fun e => hkK (Fin.ext e)
      omega
    rw [if_pos hs, if_pos hs]
    unfold pairDiff
    rw [List.getElem?_append_left (by simp [hpre, hlt])]
  · simp [hs]

/-- The vertex `σ = 0` is `X'`. -/
theorem cloc_point_zero (b : h.Base) (l : List (Fin B × Fin B)) :
    h.point b l (fun _ => false) = h.X b := by
  simp [point]

end CUpHistory

/-- Paper, c:pisot-local (proof): the conditional draw characters bound the character means of
the offset `α_*(P_gj(z_σ) − P_{gj_*}(X'))` at a vertex `σ ≠ 0`, at a base of positive weight. -/
theorem cloc_vertex_char {A B s : ℕ} (hs : 1 ≤ s) (hist : CUpHistory A B) (Q CU : ℝ)
    (αC : Fin (dimP β) → ℝ)
    (h6 : ∀ b, hist.base.weight b ≠ 0 → ∀ k : Fin A, ∀ pre : List (Fin B × Fin B),
      pre.length = k.val → ∀ a' : Fin (dimP β) → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ Q ^ 6) →
      ∀ H : Polynomial ℝ, H.natDegree ≤ s →
        H.coeff s = cupRow a' αC * (hist.D b k : ℝ) ^ s →
        ‖(hist.law b pre).complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤ CU * Q ^ (-20 : ℝ))
    (c : ℝ) (Rs : ℕ) (P P' : Polynomial ℝ) (hdeg : P.natDegree = s)
    (hα : αC = fun m => P.leadingCoeff * csampPt β c Rs 1 m)
    (b : hist.Base) (hb : hist.base.weight b ≠ 0) (σ : Fin A → Bool) (hσ : ∃ k, σ k = true)
    (k : Fin (dimP β) → ℤ) (hk : k ≠ 0) (hkQ : ∀ m, |(k m : ℝ)| ≤ Q ^ 6) :
    ‖∑ sq, (clocSeqW A (hist.law b) sq : ℂ) * mFourier k (ctorProj (csampPt β c Rs
        (P.eval (hist.point b (List.ofFn sq) σ : ℝ) - P'.eval (hist.X b : ℝ))))‖ ≤
      CU * Q ^ (-20 : ℝ) := by
  classical
  set S := (Finset.univ : Finset (Fin A)).filter fun k => σ k = true with hS
  have hSne : S.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := hσ; exact ⟨k₀, by simp [hS, hk₀]⟩
  set Kf := S.max' hSne with hKf
  have hKmem := Finset.mem_filter.1 (S.max'_mem hSne)
  have hσK : σ ⟨Kf.val, Kf.2⟩ = true := hKmem.2
  have hle : ∀ k', σ k' = true → k'.val ≤ Kf.val := fun k' hk' =>
    S.le_max' k' (by simp [hS, hk'])
  refine clocSeq_norm_sum_le Kf.val A Kf.2 (hist.law b) (fun l => mFourier k (ctorProj
    (csampPt β c Rs (P.eval (hist.point b l σ : ℝ) - P'.eval (hist.X b : ℝ))))) _ ?_ ?_
  · intro l
    rw [← hist.cloc_point_take b l σ Kf.val hle]
  · intro pre hpre p'
    set D := hist.D b ⟨Kf.val, Kf.2⟩
    set Z := hist.point b pre σ
    set a := cupRow k (csampPt β c Rs 1)
    let H : Polynomial ℝ := C a * (P.comp (C (D : ℝ) * X + C ((Z : ℝ) - D * p'.val)) -
      C (P'.eval (hist.X b : ℝ)))
    obtain ⟨hH1, hH2⟩ := cloc_comp_linear P hs hdeg (D : ℝ) ((Z : ℝ) - D * p'.val)
    have hHdeg : H.natDegree ≤ s := by
      refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
      rw [natDegree_C]; exact max_le hH1 (Nat.zero_le _)
    have hHc : H.coeff s = cupRow k αC * (D : ℝ) ^ s := by
      simp only [H, coeff_C_mul, coeff_sub, coeff_C, if_neg (by omega : s ≠ 0), sub_zero, hH2]
      rw [hα]
      simp only [a, cupRow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have key := h6 b hb ⟨Kf.val, Kf.2⟩ pre hpre k hk hkQ H hHdeg hHc
    refine le_trans (le_of_eq ?_) key
    unfold FiniteLaw.complex
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [hist.cloc_point_append b pre Kf.val Kf.2 hpre σ hle hσK p p', cloc_mFourier_csampPt]
    congr 1
    simp only [H, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X]
    push_cast
    simp only [a, D, Z]
    ring_nf

end GelfondSarnak.PisotNumeration
