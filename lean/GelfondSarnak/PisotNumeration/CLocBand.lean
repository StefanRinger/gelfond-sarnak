import GelfondSarnak.PisotNumeration.CLocScale
import GelfondSarnak.PisotNumeration.CAlgPow
import GelfondSarnak.PisotNumeration.CSepRho

/-!
# The upper labels of the local theorem satisfy the hypotheses of `c:upper-tree`

Paper, c:pisot-local (proof): "On each upper list, `q_b = A^{b'−b} q_{b'}` for `b' ≥ b`,
also on real inputs. This order gives integral forward maps, with the band norm required in
Lemma c:upper-tree; it uses no inverse on torus points. The total normalized height … is at
most `2L_* + 4` for large `N`."

The labels are `(i, k) : Fin ng × Fin (m − H)`, `b = (H + 2 + k)W`, of normalized height
`ht = b / log_β N`; one family.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The normalized logarithmic height `log_N β^b = b / log_β N` of the upper label. -/
def clocUpperHt (ε N : ℝ) {ng n : ℕ} (b : Fin ng × Fin n) : ℝ :=
  (clocUpperB (β := β) ε N b.2 : ℝ) / Real.logb β N

/-- `A^n` acts on real vectors by `Amul^[n]`. -/
theorem cloc_calgA_pow_map_mulVec (n : ℕ) (x : Fin (dimP β) → ℝ) :
    ((calgA β ^ n).map (fun z : ℤ => (z : ℝ))) *ᵥ x = Amul^[n] x := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Function.iterate_zero, id]
    rw [show ((1 : Matrix (Fin (dimP β)) (Fin (dimP β)) ℤ).map (fun z : ℤ => (z : ℝ))) = 1 from
      (Int.castRingHom ℝ).mapMatrix.map_one, one_mulVec]
  | succ n ih =>
    rw [pow_succ, show ((calgA β ^ n * calgA β).map (fun z : ℤ => (z : ℝ))) =
        (calgA β ^ n).map (fun z : ℤ => (z : ℝ)) * (calgA β).map (fun z : ℤ => (z : ℝ)) from
      (Int.castRingHom ℝ).mapMatrix.map_mul _ _, ← mulVec_mulVec, calgA_map_mulVec, ih,
      Function.iterate_succ_apply]

/-- `q_b(1) = A^n q_{b+n}(1)`. -/
theorem cloc_csampPt_shift (hβ0 : β ≠ 0) (c : ℝ) (b n : ℕ) :
    csampPt β c b 1 = ((calgA β ^ n).map (fun z : ℤ => (z : ℝ))) *ᵥ csampPt β c (b + n) 1 := by
  rw [cloc_calgA_pow_map_mulVec, csampPt, csampPt, Amul_iterate_physPoint]
  congr 1
  rw [pow_add]
  field_simp

/-- The height bounds of the upper labels. -/
theorem cloc_upper_ht (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (Lstar N : ℝ)
    (hL0 : 0 ≤ Lstar)
    (hsc : 1 ≤ N ∧ 1 ≤ csampW β ε N ∧ (csampW β ε N : ℝ) ≤ ε * Real.logb β N ∧
      Real.logb (csampQ β ε N) N ≤ 2 / ε) (hlogN : 0 < Real.logb β N)
    {ng : ℕ} (b : Fin ng × Fin (csampUpperCount β Lstar ε N - csampH β ε N)) :
    0 ≤ clocUpperHt (β := β) ε N b ∧ clocUpperHt (β := β) ε N b ≤ Lstar + 2 := by
  obtain ⟨_, hW1, hWr, _⟩ := hsc
  have hW0 : (0 : ℝ) < csampW β ε N := by exact_mod_cast hW1
  have hlogQ := csep_logb_Q hP (ε := ε) (N := N) hW1
  have hk := b.2.2
  refine ⟨div_nonneg (Nat.cast_nonneg _) hlogN.le, ?_⟩
  unfold clocUpperHt clocUpperB
  rw [div_le_iff₀ hlogN]
  have hm : (csampH β ε N + 1 + (b.2 : ℕ) + 1 : ℝ) ≤ csampUpperCount β Lstar ε N + 1 := by
    have : csampH β ε N + 1 + (b.2 : ℕ) ≤ csampUpperCount β Lstar ε N := by omega
    exact_mod_cast (by omega : csampH β ε N + 1 + (b.2 : ℕ) + 1 ≤
      csampUpperCount β Lstar ε N + 1)
  have hmc : (csampUpperCount β Lstar ε N : ℝ) < Lstar * Real.logb (csampQ β ε N) N + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hL0 (by rw [hlogQ]; positivity))
  push_cast
  rw [hlogQ] at hmc
  have e : Lstar * (Real.logb β N / csampW β ε N) * csampW β ε N = Lstar * Real.logb β N := by
    field_simp
  calc ((csampH β ε N : ℝ) + 1 + (b.2 : ℕ) + 1) * csampW β ε N
      ≤ ((Lstar * (Real.logb β N / csampW β ε N) + 1) + 1) * csampW β ε N :=
        mul_le_mul_of_nonneg_right (by linarith) hW0.le
    _ = Lstar * Real.logb β N + 2 * csampW β ε N := by rw [add_mul, add_mul, e]; ring
    _ ≤ Lstar * Real.logb β N + 2 * Real.logb β N := by nlinarith
    _ = (Lstar + 2) * Real.logb β N := by ring

/-- Paper: c:pisot-local (proof), the band hypothesis of `c:upper-tree` for the upper
labels: inside a band of normalized width `γ/20` of one group, the label `b₀` of largest
height gives `q_b = A^{b₀−b} q_{b₀}` with `‖A^{b₀ − b}‖ ≤ C β^{b₀−b} ≤ C N^{γ/20}`. -/
theorem cloc_upper_band (hP : IsPisot β) (c : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (Lstar N : ℝ) (hL0 : 0 ≤ Lstar) {CA : ℝ} (hCA : 0 < CA)
    (hent : ∀ (j : ℕ) (i k : Fin (dimP β)), |((calgA β ^ j) i k : ℝ)| ≤ CA * β ^ j)
    (hsc : 1 ≤ N ∧ 1 ≤ csampW β ε N ∧ (csampW β ε N : ℝ) ≤ ε * Real.logb β N ∧
      Real.logb (csampQ β ε N) N ≤ 2 / ε) (hlogN : 0 < Real.logb β N) {ng : ℕ} :
    ∀ Lb : ℝ, Lstar + 2 ≤ Lb →
    CUpBandHypothesis (ι := Fin ng × Fin (csampUpperCount β Lstar ε N - csampH β ε N))
      (nfam := 1) Prod.fst (fun _ => 0) (clocUpperHt (β := β) ε N)
      (fun b => csampPt β c (clocUpperB (β := β) ε N b.2) 1) N (csampQ β ε N) 0 CA Lb := by
  classical
  have hβ1 : 1 < β := hP.2.1
  have hβ : 0 < β := by linarith
  refine fun Lb hLb => ⟨fun b => ?_, ?_⟩
  · have := cloc_upper_ht hP hε hε1 Lstar N hL0 hsc hlogN b
    exact ⟨this.1, this.2.trans hLb⟩
  intro γ hγ i φ a
  simp only
  intro ⟨b₁, hb₁⟩
  set S := (Finset.univ : Finset (Fin ng × Fin (csampUpperCount β Lstar ε N - csampH β ε N))).filter
    fun b => b.1 = i ∧ (fun _ => (0 : Fin 1)) b = φ ∧ a ≤ clocUpperHt (β := β) ε N b ∧
      clocUpperHt (β := β) ε N b ≤ a + γ / 20 with hS
  have hSne : S.Nonempty := ⟨b₁, by simp [hS, hb₁]⟩
  obtain ⟨b₀, hb₀S, hmax⟩ := Finset.exists_max_image S (fun b => (b.2 : ℕ)) hSne
  have hb₀ := (Finset.mem_filter.1 hb₀S).2
  refine ⟨b₀, hb₀, fun b hb => ?_⟩
  have hbS : b ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
  have hk : (b.2 : ℕ) ≤ b₀.2 := hmax b hbS
  set n := ((b₀.2 : ℕ) - b.2) * csampW β ε N with hn
  have hB : clocUpperB (β := β) ε N b₀.2 = clocUpperB (β := β) ε N b.2 + n := by
    unfold clocUpperB; rw [hn, ← add_mul]; congr 1; omega
  refine ⟨calgA β ^ n, fun m k => ?_, ?_⟩
  · refine (hent n m k).trans ?_
    rw [Real.rpow_zero, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ hCA.le
    -- `β^n ≤ N^{γ/20}` from the heights
    have hht : (n : ℝ) / Real.logb β N ≤ γ / 20 := by
      have e : (n : ℝ) / Real.logb β N =
          clocUpperHt (β := β) ε N b₀ - clocUpperHt (β := β) ε N b := by
        unfold clocUpperHt; rw [hB]; push_cast; ring
      rw [e]; linarith [hb₀.2.2.2, hb.2.2.1]
    have hnle : (n : ℝ) ≤ γ / 20 * Real.logb β N := by rwa [div_le_iff₀ hlogN] at hht
    have hN0 : 0 < N := by linarith [hsc.1]
    calc β ^ n = β ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ β ^ (γ / 20 * Real.logb β N) := Real.rpow_le_rpow_of_exponent_le hβ1.le hnle
      _ = N ^ (γ / 20) := by
          rw [mul_comm, Real.rpow_mul hβ.le, Real.rpow_logb hβ hβ1.ne' hN0]
  · rw [hB]; exact cloc_csampPt_shift hβ.ne' c _ n

/-- There are upper labels: `H < m`. -/
theorem cloc_H_lt_m {ε N Lstar : ℝ} (hL : 2 < Lstar)
    (hlog : 1 ≤ Real.logb (csampQ β ε N) N) :
    csampH β ε N < csampUpperCount β Lstar ε N := by
  unfold csampH csampUpperCount
  have h1 : Real.logb (csampQ β ε N) N + 1 ≤ Lstar * Real.logb (csampQ β ε N) N := by nlinarith
  have h2 : ⌈Real.logb (csampQ β ε N) N + 1⌉₊ ≤ ⌈Lstar * Real.logb (csampQ β ε N) N⌉₊ :=
    Nat.ceil_mono h1
  rw [Nat.ceil_add_one (by linarith)] at h2
  omega

/-- The number of upper labels is at most `4 L_*/ε + 2 ≤ 4 L_b/ε + 40`. -/
theorem cloc_upper_card {ε N Lstar : ℝ} (hε : 0 < ε) (hL0 : 0 ≤ Lstar) {ng : ℕ} (hng : ng ≤ 2)
    (hlog0 : 0 ≤ Real.logb (csampQ β ε N) N) (hlog : Real.logb (csampQ β ε N) N ≤ 2 / ε)
    (Lb : ℝ) (hLb : Lstar ≤ Lb) :
    (Fintype.card (Fin ng × Fin (csampUpperCount β Lstar ε N - csampH β ε N)) : ℝ) ≤
      4 * Lb / ε + 40 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hm : (csampUpperCount β Lstar ε N : ℝ) < Lstar * Real.logb (csampQ β ε N) N + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hL0 hlog0)
  have h1 : ((csampUpperCount β Lstar ε N - csampH β ε N : ℕ) : ℝ) ≤
      csampUpperCount β Lstar ε N := by exact_mod_cast Nat.sub_le _ _
  have h2 : Lstar * Real.logb (csampQ β ε N) N ≤ Lstar * (2 / ε) :=
    mul_le_mul_of_nonneg_left hlog hL0
  have hng' : (ng : ℝ) ≤ 2 := by exact_mod_cast hng
  have h3 : Lstar * (2 / ε) ≤ Lb * (2 / ε) := mul_le_mul_of_nonneg_right hLb (by positivity)
  have e : 4 * Lb / ε = 2 * (Lb * (2 / ε)) := by ring
  push_cast
  have hx : 0 ≤ ((csampUpperCount β Lstar ε N - csampH β ε N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLb0 : 0 ≤ Lb * (2 / ε) := by have : 0 ≤ Lb := hL0.trans hLb; positivity
  nlinarith

end GelfondSarnak.PisotNumeration
