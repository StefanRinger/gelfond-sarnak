import GelfondSarnak.PisotNumeration.COstMData

/-!
# Ostrowski local estimate (assembly): characters of the offsets at the nonzero vertices

Paper, c:ostrowski-local (proof): "The original offsets are test 4, and its nonzero-copy
Fourier estimates through `Q^6` give arc errors `O(Q^{-3})` by Fejér approximation."

At a vertex `σ ≠ 0` the offset `α(R_gj(z_σ) − R_gj_*(X'))`, as a function of the first draw `p`
of the last direction `K` of `σ`, has the character `e(H(p))` with
`[p^s] H = k α C_g D_K^s`; the conditional draw characters `c:upper-draw-character` (item 6 of
`UpperTreeConclusion`, with `d_* = 1`, `α_* = α`) bound its character means
(`costm_vertex_char`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset Polynomial

/-- Paper, c:ostrowski-local (proof): the conditional draw characters bound the character
means of the offset `α(P(z_σ) − P'(X'))` at a vertex `σ ≠ 0`, at a base of positive weight. -/
theorem costm_vertex_char {A B s : ℕ} (hs : 1 ≤ s) (hist : CUpHistory A B) (Q CU : ℝ)
    (αC : Fin 1 → ℝ)
    (h6 : ∀ b, hist.base.weight b ≠ 0 → ∀ k : Fin A, ∀ pre : List (Fin B × Fin B),
      pre.length = k.val → ∀ a' : Fin 1 → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ Q ^ 6) →
      ∀ H : Polynomial ℝ, H.natDegree ≤ s →
        H.coeff s = cupRow a' αC * (hist.D b k : ℝ) ^ s →
        ‖(hist.law b pre).complex (fun p => GelfondSarnak.e (H.eval (p.val : ℝ)))‖ ≤
          CU * Q ^ (-20 : ℝ))
    (α : ℝ) (P P' : Polynomial ℝ) (hdeg : P.natDegree = s) (hα : αC 0 = P.leadingCoeff * α)
    (b : hist.Base) (hb : hist.base.weight b ≠ 0) (σ : Fin A → Bool) (hσ : ∃ k, σ k = true)
    (k : ℤ) (hk : k ≠ 0) (hkQ : |(k : ℝ)| ≤ Q ^ 6) :
    ‖∑ sq, (clocSeqW A (hist.law b) sq : ℂ) * GelfondSarnak.e ((k : ℝ) * (α *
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
  refine clocSeq_norm_sum_le Kf.val A Kf.2 (hist.law b) (fun l => GelfondSarnak.e ((k : ℝ) *
    (α * (P.eval (hist.point b l σ : ℝ) - P'.eval (hist.X b : ℝ))))) _ ?_ ?_
  · intro l
    rw [← hist.cloc_point_take b l σ Kf.val hle]
  · intro pre hpre p'
    set D := hist.D b ⟨Kf.val, Kf.2⟩
    set Z := hist.point b pre σ
    let H : Polynomial ℝ := C ((k : ℝ) * α) * (P.comp (C (D : ℝ) * X + C ((Z : ℝ) - D * p'.val)) -
      C (P'.eval (hist.X b : ℝ)))
    obtain ⟨hH1, hH2⟩ := cloc_comp_linear P hs hdeg (D : ℝ) ((Z : ℝ) - D * p'.val)
    have hHdeg : H.natDegree ≤ s := by
      refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
      rw [natDegree_C]; exact max_le hH1 (Nat.zero_le _)
    have hHc : H.coeff s = cupRow (fun _ : Fin 1 => k) αC * (D : ℝ) ^ s := by
      simp only [H, coeff_C_mul, coeff_sub, coeff_C, if_neg (by omega : s ≠ 0), sub_zero, hH2]
      simp only [cupRow, Fin.sum_univ_one, hα]
      ring
    have hk' : (fun _ : Fin 1 => k) ≠ 0 := fun h => hk (congrFun h 0)
    have key := h6 b hb ⟨Kf.val, Kf.2⟩ pre hpre (fun _ => k) hk' (fun _ => hkQ) H hHdeg hHc
    refine le_trans (le_of_eq ?_) key
    unfold FiniteLaw.complex
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [hist.cloc_point_append b pre Kf.val Kf.2 hpre σ hle hσK p p']
    congr 1
    simp only [H, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X]
    push_cast
    simp only [D, Z]
    ring_nf

end GelfondSarnak.PisotNumeration.COst
