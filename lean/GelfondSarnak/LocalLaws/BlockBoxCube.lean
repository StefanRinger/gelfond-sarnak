import GelfondSarnak.LocalLaws.BlockTransferDefs
import GelfondSarnak.LocalLaws.BlockCubeFinal
import GelfondSarnak.LocalLaws.FibCellsB
import GelfondSarnak.LocalLaws.BlockSelD

/-!
# Transfer with the actual end of the word: the retained cube from Lemma `cllt:blockcube`

Paper, Appendix `pisot-laws.tex`, Section `cllt:block-transfer`: "At the first window of group
`g` we have the function in Lemma `cllt:blockcube` with signed frequency `±θ`. [...] The lower
selection and last active draw in that theorem, with Lemma `cllt:blockcube` at the final step,
give a local bound `O(Q^{-κ‖θ‖²})` with fixed `κ > 0`: use the constant from Lemma
`cllt:blockcube` for each of the finitely many direction counts".

* `blk_word_getD`, `blk_ret_word`: `blockRet` read on the Ostrowski circle word `[0, h)`
  (`a ≡ 1`) is the function `H` of Lemma `cllt:blockcube` with `W = h + 1`
  (`fibCircDigit (j + 1) = circDigit j`, `fib_circDigit`);
* `blk_conj_cubeH`: `conj H(θ, b) = H(−θ, conj b)`;
* `blk_cubeM_eq`: the retained multi-stream cube `costrCubeM` of `blockRet` is the cube
  `blockCubeA` of Lemma `cllt:blockcube` with frequencies `±θ` and end functions `b, conj b`;
* `blk_first_scale`: for `Q > F_{m+1}`, `h = costcFirst 1 Q` satisfies `m < h` and
  `Q ≤ φ^{h+1} ≤ φ³ Q`;
* **`blk_cube_bridge`**: the cube hypothesis of `COstRetLocalStatement` for the retained
  functions `blockRet m F h θ b`, with `Θ = ‖θ‖²`, from `blockCube_holds`. The
  offset law at the scale `Q` with constant `C₁` is one at the scale `φ^{h+1}` with `φ⁹|C₁|`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

open scoped ComplexConjugate goldenRatio

/-! ### `blockRet` on the circle word -/

lemma blk_word_getD (a : ℕ → ℕ) {h k : ℕ} (x : ℝ) (hk : k < h) :
    (costlWord a 0 h x).getD k 0 = circDigit a k x := by
  simp [costlWord, List.getD_eq_getElem?_getD, hk]

/-- `blockRet` read on the circle word `[0, h)` is `H` of Lemma `cllt:blockcube`, `W = h + 1`. -/
lemma blk_ret_word (m : ℕ) (F : (Fin m → ℕ) → ℤ) {h : ℕ} (hmh : m < h) (θ : ℝ)
    (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (x : ℝ) :
    blockRet m F h θ b (costlWord fibOneA 0 h x) = blockCubeH m F (h + 1) θ b x := by
  unfold blockRet blockCubeH blockFcirc
  have hg : ∀ k, k < h → (costlWord fibOneA 0 h x).getD k 0 = fibCircDigit (k + 1) x :=
    fun k hk => by rw [blk_word_getD _ _ hk, fib_circDigit]
  congr 1
  · congr 1
    push_cast
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Icc] at hi
    congr 2
    funext t
    have ht := t.2
    rw [hg _ (by omega)]
    congr 1; omega
  · congr 1
    · funext t
      have ht := t.2
      rw [hg _ (by omega)]
      congr 1; omega
    · funext t
      have ht := t.2
      rw [hg _ (by omega)]
      congr 1; omega

/-- `conj H(θ, b) = H(−θ, conj b)`. -/
lemma blk_conj_cubeH (m : ℕ) (F : (Fin m → ℕ) → ℤ) (W : ℕ) (θ : ℝ)
    (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (x : ℝ) :
    conj (blockCubeH m F W θ b x) =
      blockCubeH m F W (-θ) (fun u u' => conj (b u u')) x := by
  unfold blockCubeH
  rw [map_mul, ccubeK_conj_eR]
  congr 2
  ring

lemma blk_ccubeConj_sgn (s : Bool) (z : ℂ) :
    ccubeConj (if s then 1 else 0) z = if s then conj z else z := by
  cases s <;> simp [ccubeConj]

/-- The retained multi-stream cube of `blockRet` is the cube of Lemma `cllt:blockcube`. -/
lemma blk_cubeM_eq (m : ℕ) (F : (Fin m → ℕ) → ℤ) {h : ℕ} (hmh : m < h) (θ : ℝ)
    (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) {r : ℕ} (sgn : Fin r → Bool) (c : Fin r → ℝ)
    (J : ℕ) :
    costrCubeM fibOneA h (blockRet m F h θ b) sgn c J =
      blockCubeA m F (h + 1) (fun j => if sgn j then -θ else θ)
        (fun j => if sgn j then (fun u u' => conj (b u u')) else b) c J := by
  unfold costrCubeM blockCubeA blockCubeB fibCube
  congr 1
  funext z
  congr 2
  funext y
  congr 1
  funext ξ
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [blk_ccubeConj_sgn, blk_ret_word m F hmh,
    show y + c j + ∑ l, (if ξ l then z l else 0) = y + (∑ l, if ξ l then z l else 0) + c j by
      ring]
  rcases hs : sgn j
  · simp [hs]
  · simp [hs, blk_conj_cubeH]

/-! ### The scale of the first window -/

/-- For `Q > max(1, F_{m+1})`, `h = costcFirst 1 Q` satisfies `m < h`, `Q ≤ φ^{h+1}` and
`φ^{h+1} ≤ φ³ Q`. -/
lemma blk_first_scale (m : ℕ) {Q : ℝ} (hQ1 : 1 < Q) (hQm : (Nat.fib (m + 1) : ℝ) < Q) :
    m < costcFirst fibOneA Q ∧ Q ≤ φ ^ (costcFirst fibOneA Q + 1) ∧
      φ ^ (costcFirst fibOneA Q + 1) ≤ φ ^ 3 * Q := by
  obtain ⟨j, hj, hup, hlow⟩ := costc_first_spec fibOneA_bounded hQ1
  rw [fib_q] at hup hlow
  rw [hj]
  have hφ1 : (1 : ℝ) ≤ φ := by have := fib_phi_ge; linarith
  have hφ0 : (0 : ℝ) < φ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have h1 : Nat.fib (j + 1 + 1) ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
    have h2 : (Nat.fib (j + 1 + 1) : ℝ) ≤ Nat.fib (m + 1) := by exact_mod_cast h1
    linarith
  · refine hup.trans ?_
    have := fib_le_phi_pow (j + 1 + 1)
    exact this.trans (pow_le_pow_right₀ hφ1 (by omega))
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      have : φ ^ (0 + 1 + 1) ≤ φ ^ 3 := pow_le_pow_right₀ hφ1 (by omega)
      have h3 : 0 ≤ φ ^ 3 := by positivity
      nlinarith
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h1 := blk_fib_ge i
      have e : φ ^ (i + 1 + 1 + 1) = φ ^ 3 * φ ^ i := by ring
      rw [e]
      have h3 : 0 < φ ^ 3 := by positivity
      have : (Nat.fib (i + 2) : ℝ) < Q := by
        have : i + 1 + 1 = i + 2 := by omega
        rw [← this]; exact_mod_cast hlow
      nlinarith

/-! ### The bridge -/

/-- Paper: Section `cllt:block-transfer`, "use the constant from Lemma `cllt:blockcube` for
each of the finitely many direction counts": the cube hypothesis of `COstRetLocalStatement` for
the retained functions `blockRet m F h θ b` (`h = costcFirst 1 Q`), with `Θ = ‖θ‖²`, from
`blockCube_holds`. -/
theorem blk_cube_bridge (m : ℕ) (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (hspan : BlockSpan m F) :
    ∃ (κ : ℕ → ℕ → ℝ) (Ccube : ℕ → ℕ → ℝ → ℝ → ℝ), (∀ r J, 0 < κ r J) ∧
      ∀ Q : ℝ, 1 < Q → (Nat.fib (m + 1) : ℝ) < Q →
      ∀ (θ : ℝ) (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ), (∀ u u', ‖b u u'‖ ≤ 1) →
      ∀ (r J : ℕ) (hr : 1 ≤ r), 1 ≤ J → ∀ (M C₁ : ℝ) (sgn : Fin r → Bool),
        sgn ⟨0, hr⟩ = false → ∀ μ : Measure (Fin r → ℝ), CubeOffsetLaw r Q M C₁ μ →
          ∫ c, costrCubeM fibOneA (costcFirst fibOneA Q)
              (blockRet m F (costcFirst fibOneA Q) θ b) sgn c J ∂μ ≤
            Ccube r J M C₁ * Q ^ (-(κ r J * distZ θ ^ 2)) := by
  classical
  have H := fun (J r : ℕ) (hr : 1 ≤ r) (hJ : 1 ≤ J) => blockCube_holds m F hm hspan J r hr hJ
  choose κ' hκ' hC using H
  choose C' hC' using hC
  refine ⟨fun r J => if h : 1 ≤ r ∧ 1 ≤ J then κ' J r h.1 h.2 else 1,
    fun r J M C₁ => if h : 1 ≤ r ∧ 1 ≤ J then |C' J r h.1 h.2 M (φ ^ 9 * |C₁|)| else 0,
    fun r J => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hκ' J r h.1 h.2
    · exact one_pos
  intro Q hQ1 hQm θ b hb r J hr hJ M C₁ sgn hsgn μ hμ
  have hrJ : 1 ≤ r ∧ 1 ≤ J := ⟨hr, hJ⟩
  simp only [hrJ, and_self, ↓reduceDIte]
  obtain ⟨hmh, hQW, hWQ⟩ := blk_first_scale m hQ1 hQm
  set h := costcFirst fibOneA Q with hh
  set W := h + 1 with hW
  have hφ1 : (1 : ℝ) ≤ φ := by have := fib_phi_ge; linarith
  have hφ0 : (0 : ℝ) < φ := by linarith
  have hQ0 : 0 < Q := by linarith
  -- the offset law at the scale `φ^W`
  have hμW : COst.CubeOffsetLaw r (φ ^ W) M (φ ^ 9 * |C₁|) μ := by
    obtain ⟨hfin, hmass, h0, harc⟩ := hμ
    refine ⟨hfin, hmass, h0, fun j hj b' ℓ hℓ0 hℓ1 => (harc j hj b' ℓ hℓ0 hℓ1).trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    have hW0 : 0 < φ ^ W := by positivity
    have hQ3 : Q ^ (-3 : ℝ) ≤ φ ^ 9 * (φ ^ W) ^ (-3 : ℝ) := by
      have h1 : (φ ^ W) ^ (-3 : ℝ) = ((φ ^ W) ^ (3 : ℕ))⁻¹ := by
        rw [Real.rpow_neg hW0.le]; norm_cast
      have h2 : Q ^ (-3 : ℝ) = (Q ^ (3 : ℕ))⁻¹ := by
        rw [Real.rpow_neg hQ0.le]; norm_cast
      rw [h1, h2]
      have h3 : (φ ^ W) ^ 3 ≤ φ ^ 9 * Q ^ 3 := by
        have := pow_le_pow_left₀ hW0.le hWQ 3
        calc (φ ^ W) ^ 3 ≤ (φ ^ 3 * Q) ^ 3 := this
          _ = φ ^ 9 * Q ^ 3 := by ring
      have hQ30 : 0 < Q ^ 3 := by positivity
      have hW30 : 0 < (φ ^ W) ^ 3 := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hW30, inv_mul_le_iff₀ hQ30]
      linarith
    have hφ9 : (1 : ℝ) ≤ φ ^ 9 := one_le_pow₀ hφ1
    have hA : 0 ≤ |C₁| := abs_nonneg _
    calc C₁ * (ℓ + Q ^ (-3 : ℝ)) ≤ |C₁| * (ℓ + Q ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₁| * (φ ^ 9 * ℓ + φ ^ 9 * (φ ^ W) ^ (-3 : ℝ)) := by
          gcongr
          nlinarith
      _ = φ ^ 9 * |C₁| * (ℓ + (φ ^ W) ^ (-3 : ℝ)) := by ring
  have hbs : ∀ j u u', ‖(fun j => if sgn j then (fun u u' => conj (b u u')) else b) j u u'‖ ≤ 1 := by
    intro j u u'
    dsimp only
    split_ifs
    · rw [Complex.norm_conj]; exact hb u u'
    · exact hb u u'
  have hcube := hC' J r hr hJ M (φ ^ 9 * |C₁|) W (fun j => if sgn j then -θ else θ)
    (fun j => if sgn j then (fun u u' => conj (b u u')) else b) hbs μ hμW
  simp only [hsgn, Bool.false_eq_true, ↓reduceIte] at hcube
  have heq : (fun c => costrCubeM fibOneA h (blockRet m F h θ b) sgn c J) =
      fun c => blockCubeA m F W (fun j => if sgn j then -θ else θ)
        (fun j => if sgn j then (fun u u' => conj (b u u')) else b) c J :=
    funext fun c => blk_cubeM_eq m F hmh θ b sgn c J
  rw [heq]
  refine hcube.trans ?_
  have hW1 : 1 ≤ φ ^ W := one_le_pow₀ hφ1
  have hκ0 := hκ' J r hr hJ
  have hexp : (φ ^ W) ^ (-(κ' J r hr hJ * distZ θ ^ 2)) ≤
      Q ^ (-(κ' J r hr hJ * distZ θ ^ 2)) :=
    Real.rpow_le_rpow_of_nonpos hQ0 hQW (by have := sq_nonneg (distZ θ); nlinarith)
  have h0 : 0 ≤ (φ ^ W) ^ (-(κ' J r hr hJ * distZ θ ^ 2)) := Real.rpow_nonneg (by positivity) _
  calc C' J r hr hJ M (φ ^ 9 * |C₁|) * (φ ^ W) ^ (-(κ' J r hr hJ * distZ θ ^ 2))
      ≤ |C' J r hr hJ M (φ ^ 9 * |C₁|)| * (φ ^ W) ^ (-(κ' J r hr hJ * distZ θ ^ 2)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |C' J r hr hJ M (φ ^ 9 * |C₁|)| * Q ^ (-(κ' J r hr hJ * distZ θ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (abs_nonneg _)

end GelfondSarnak.LocalLaws
