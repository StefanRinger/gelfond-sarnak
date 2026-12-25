import GelfondSarnak.LocalLaws.MixedSmoothD

/-!
# Mixed laws: the modes of the smoothed retained sum and their expansion

Paper, Lemma `cllt:jointmom`, proof: "by expansion into at most `(C_q L)^t` tuples and
telescoping in each", and Paragraph "Combined modes": "the model mean is one exactly when
`S_z = S_q = 0` and zero otherwise. [...] Their sum can vanish only when both vanish since
`ℤ[φ] ∩ ℚ = ℤ`. Hence the model mean equals `1_{S=0}`."

The smoothed digits are indexed by `MixedIdx`: `inl (h, k)` is the frequency `k ∈ ℤ²` of the
Zeckendorf digit at height `h`, `inr (j, c)` the frequency `c` of the ordinary digit at height
`j`. This file provides
* the index set, the mode map (injective) and the coefficients;
* `mixed_pow_sum_expand`: `(∑_x g x)^t = ∑_{lists} ∏ g`;
* `mixed_pow_sub_pow_le`: `|a^t - b^t| ≤ t A^{t-1}|a - b|`;
* `mixed_model_phase_mean`: the model mean of `e(sU + Vθ)` is `1_{U=0} 1_{θ ∈ ℤ}`;
* `mixed_zero_criterion`: with the smallness of the two sums this is `1_{S=0}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst UnitAddTorus
open scoped goldenRatio

/-! ### Indices, modes and coefficients -/

/-- The index of one smoothed mode: Zeckendorf `(h, k)` or ordinary `(j, c)`. -/
abbrev MixedIdx := (ℕ × (Fin 2 → ℤ)) ⊕ (ℕ × ℤ)

/-- The index set: retained heights with nonzero frequencies `‖k‖_∞ ≤ K`. -/
def mixedIdxSet (Zh Oj : Finset ℕ) (K : ℕ) : Finset MixedIdx :=
  (Zh ×ˢ (torusBox (ι := Fin 2) K).erase 0).disjSum (Oj ×ˢ (Finset.Icc (-(K : ℤ)) K).erase 0)

/-- The mode of an index. -/
def mixedIdxMode : MixedIdx → MixedMode
  | .inl (h, k) => zeckMode h k
  | .inr (j, c) => .ord j c

theorem mixedIdxMode_injective : Function.Injective mixedIdxMode := by
  rintro (⟨h, k⟩ | ⟨j, c⟩) (⟨h', k'⟩ | ⟨j', c'⟩) hx <;>
    simp only [mixedIdxMode, zeckMode, reduceCtorEq, MixedMode.zeck.injEq,
      MixedMode.ord.injEq] at hx
  · obtain ⟨rfl, ha, hb⟩ := hx
    have hs : ((-1 : ℤ) ^ h) * (-1) ^ h = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    have h0 : k 0 = k' 0 := by
      have := congrArg (fun z => (-1 : ℤ) ^ h * z) hb
      simp only [← mul_assoc, hs, one_mul] at this; exact this
    have h1 : k 1 = k' 1 := by
      have := congrArg (fun z => (-1 : ℤ) ^ h * z) ha
      simp only [← mul_assoc, hs, one_mul] at this; linarith
    have : k = k' := by funext m; fin_cases m; exact h0; exact h1
    rw [this]
  · obtain ⟨rfl, rfl⟩ := hx; rfl

/-- The coefficient `a₁ w_K(k) f̂_h(k)` or `a₂ q w_K(c) ĝ(c)` of an index. -/
def mixedIdxCoeff (q K : ℕ) (a₁ a₂ : ℝ) : MixedIdx → ℂ
  | .inl (h, k) => (a₁ : ℂ) * ((fejerWeight K k : ℂ) * mFourierCoeff (mixedZeckRd h) k)
  | .inr (_, c) => (a₂ : ℂ) * (q : ℂ) *
      ((fejerWeight K (fun _ : Fin 1 => c) : ℂ) * mFourierCoeff (mixedOrdRd q) (fun _ => c))

/-- The model circle frequency `u` of an index (zero for ordinary indices). -/
def mixedIdxU : MixedIdx → ℤ
  | .inl (h, k) => zeckU h k
  | .inr _ => 0

/-- The model ordinary frequency `c/q^j` of an index (zero for Zeckendorf indices). -/
def mixedIdxTheta (q : ℕ) : MixedIdx → ℝ
  | .inl _ => 0
  | .inr (j, c) => (c : ℝ) / (q : ℝ) ^ j

/-- The arithmetic frequency splits as `u/φ + n + θ` with `n ∈ ℤ`. -/
theorem mixedIdx_freq_split (q : ℕ) (x : MixedIdx) (hx : ∀ h k, x = .inl (h, k) → 3 ≤ h) :
    ∃ n : ℤ, MixedMode.freq q (mixedIdxMode x) =
      (mixedIdxU x : ℝ) * φ⁻¹ + n + mixedIdxTheta q x := by
  rcases x with ⟨h, k⟩ | ⟨j, c⟩
  · obtain ⟨n, hn⟩ := mixed_zeck_freq_mod q h (hx h k rfl) k
    exact ⟨n, by simp only [mixedIdxMode, mixedIdxU, mixedIdxTheta, add_zero]; exact hn⟩
  · exact ⟨0, by simp [mixedIdxMode, mixedIdxU, mixedIdxTheta, MixedMode.freq]⟩

/-! ### Exponentials of sums, powers of sums -/

theorem mixed_eR_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    eR (∑ i ∈ s, f i) = ∏ i ∈ s, eR (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mixed_eR_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, mixed_eR_add, ih]

/-- `(∑_{x ∈ T} g x)^t = ∑_{l ∈ T^t} ∏_i g(l_i)`. -/
theorem mixed_pow_sum_expand {α : Type} (T : Finset α) (g : α → ℂ) (t : ℕ) :
    (∑ x ∈ T, g x) ^ t = ∑ l ∈ Fintype.piFinset (fun _ : Fin t => T), ∏ i, g (l i) := by
  rw [← Fin.prod_const, Finset.prod_univ_sum]

/-- Telescoping: `|a^t - b^t| ≤ t A^{t-1}|a - b|` for `|a|, |b| ≤ A`. -/
theorem mixed_pow_sub_pow_le (a b : ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A)
    (t : ℕ) : ‖a ^ t - b ^ t‖ ≤ t * A ^ (t - 1) * ‖a - b‖ := by
  have h := norm_prod_sub_prod_le_pow (Finset.univ : Finset (Fin t)) (fun _ => a) (fun _ => b)
    hA (fun _ _ => ha) (fun _ _ => hb)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
    nsmul_eq_mul] at h
  calc ‖a ^ t - b ^ t‖ ≤ A ^ (t - 1) * (t * ‖a - b‖) := h
    _ = _ := by ring

/-! ### The model means -/

open Classical in
/-- The uniform average over `V < N` of `e(Vθ)`, for `Nθ ∈ ℤ`: one if `θ ∈ ℤ`, else zero. -/
theorem mixed_avg_eR (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) (hNθ : ∃ z : ℤ, (N : ℝ) * θ = z) :
    ((N : ℂ))⁻¹ * ∑ V ∈ range N, eR ((V : ℝ) * θ) = if ∃ z : ℤ, θ = z then 1 else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  split_ifs with hθ
  · obtain ⟨z, hz⟩ := hθ
    have : ∀ V ∈ range N, eR ((V : ℝ) * θ) = 1 := fun V _ =>
      (mixed_eR_eq_one_iff _).2 ⟨V * z, by rw [hz]; push_cast; ring⟩
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hN0]
  · push Not at hθ
    rw [mixed_geom_eR_zero N (fun z hz => hθ z hz) hNθ, mul_zero]

open Classical in
/-- Paper: "On the circle it is the integral of `e(ux)`. On the ordinary side it is the mean of
`e(S_q V)`, zero unless `S_q ∈ ℤ`." The model mean of `e(sU + Vθ)`. -/
theorem mixed_model_phase_mean (N : ℕ) (hN : 1 ≤ N) (U : ℤ) (θ : ℝ)
    (hNθ : ∃ z : ℤ, (N : ℝ) * θ = z) :
    ∫ s in Set.Ico (0 : ℝ) 1, ((N : ℂ))⁻¹ * ∑ V ∈ range N, eR (s * U + V * θ) =
      if U = 0 ∧ ∃ z : ℤ, θ = z then 1 else 0 := by
  have : ∀ s : ℝ, ((N : ℂ))⁻¹ * ∑ V ∈ range N, eR (s * U + V * θ) =
      eR (s * U) * (((N : ℂ))⁻¹ * ∑ V ∈ range N, eR ((V : ℝ) * θ)) := by
    intro s
    simp_rw [mixed_eR_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ => by ring
  simp_rw [this]
  rw [integral_mul_const, mixed_avg_eR N hN θ hNθ, mixed_integral_eR_int U]
  by_cases hU : U = 0 <;> by_cases hθ : ∃ z : ℤ, θ = z <;> simp [hU, hθ]

/-- Paper: "`ℤ[φ] ∩ ℚ = ℤ`": with `|S_z|, |S_q| < 1/4`, `S_z ≡ u/φ (mod 1)` and
`N S_q ∈ ℤ`, the model mean `1_{u=0} 1_{S_q ∈ ℤ}` equals `1_{S_z + S_q = 0}`. -/
theorem mixed_zero_criterion (N : ℕ) (hN : 1 ≤ N) {Sz Sq : ℝ} (U m : ℤ)
    (hSz : Sz = (U : ℝ) * φ⁻¹ + m) (hz : |Sz| < 1 / 4) (hq : |Sq| < 1 / 4)
    (hNq : ∃ z : ℤ, (N : ℝ) * Sq = z) :
    (U = 0 ∧ ∃ z : ℤ, Sq = z) ↔ Sz + Sq = 0 := by
  have hint : ∀ z : ℤ, |(z : ℝ)| < 1 / 4 → z = 0 := by
    intro z hz'
    by_contra hne
    have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  constructor
  · rintro ⟨hU, z, hzq⟩
    rw [hU, Int.cast_zero, zero_mul, zero_add] at hSz
    have hm := hint m (hSz ▸ hz)
    have hz0 := hint z (hzq ▸ hq)
    rw [hSz, hzq, hm, hz0]; simp
  · intro hsum
    obtain ⟨n, hn⟩ := hNq
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    by_cases hU : U = 0
    · rw [hU, Int.cast_zero, zero_mul, zero_add] at hSz
      exact ⟨hU, -m, by push_cast; linarith⟩
    · exfalso
      have hirr : Irrational φ⁻¹ := Real.goldenRatio_irrational.inv
      have hU' : (U : ℝ) ≠ 0 := by exact_mod_cast hU
      have hlin : (U : ℝ) * N * φ⁻¹ + m * N + n = 0 := by
        linear_combination (N : ℝ) * hsum - (N : ℝ) * hSz - hn
      have : φ⁻¹ = ((-(m * N + n) : ℤ) : ℝ) / ((U * N : ℤ) : ℝ) := by
        push_cast
        rw [eq_div_iff (mul_ne_zero hU' hN'.ne')]
        linear_combination hlin
      exact hirr.ne_rational _ _ this

end GelfondSarnak.LocalLaws
