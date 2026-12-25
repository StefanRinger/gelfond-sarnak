import GelfondSarnak.PisotNumeration.CSmp3AffDis

/-!
# The affine test on the support of the weight

Paper, proof of Proposition `c:arithmetic-sampling`, "The affine and slope tests": "Every
other term is a constrained row of order `l − r` in Type II and `s − r` in Type I. In Type I
the extra multiplier `m_1^l` is at most `N^{1/1000}`. Thus, on the full rectangle … each error
is at most `N^{−6}`. This proves `c:pisot-affine`."

The bracket hypothesis `hnear` of `csmp3_affine_test` is discharged on every atom of positive
weight by `csmp2_near_typeI` (Type I: weight with multiplier one and `lset = {s}`,
`M_f = |m_1|^s ≤ N^{1/1000}`) and `csmp2_near_typeII` (Type II: weight with the multipliers
of the datum and `lset = [1, s]`, `M_f = 1`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:arithmetic-sampling, test 2 (`c:pisot-affine`) in Type I, on every atom
`(y, u)` of positive Type I weight. -/
theorem csmp4_affine_typeI (hP : IsPisot β) (hd : 2 ≤ dimP β) (c : Fld β) {s : ℕ}
    (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) (hεF : ε * csampF2 β ≤ 1 / 2) (hε1 : ε ≤ 1 / 100)
    {A : ℕ} (hA : 10 ≤ A) (Bp : ℕ) (hBp : 0 < Bp) {Ca J : ℝ} (hJ : 1 ≤ J) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ (sh : CSampLocalShape β), sh.s = s →
      ∀ pp : CSmp2Poly sh, pp.Bp = Bp →
        pp.Dst = pp.Bp * (calgL0 c * calgNβ β ^ csampM0 β ε N) →
        (∀ l ≤ sh.s, |(pp.a l : ℝ)| ≤ Ca) → (∀ j, (pp.jj j : ℝ) ≤ J) →
        (∀ x : ℤ, (Bp : ℤ) ∣ ∑ l ∈ Finset.range (sh.s + 1), pp.a l * x ^ l) →
        0 < pp.a sh.s → (∀ i, 1 ≤ pp.mm i) →
        (∀ i, |(pp.mm i : ℝ)| ^ s ≤ N ^ (1 / 1000 : ℝ)) →
      ∀ (y : ℤ) (u : ℕ) (hu : 1 ≤ u),
        1 + s * Ca + 2 * N ^ 2 + 3 * ((pp.Dst * u : ℕ) : ℝ) * csampT β ε N ≤ y →
        csampRowWeight 1 (dimP β - 1) s {s} 1 N A (csampAlpha β) (fun _ => (1 : ℤ))
          (y : ℝ) (u : ℤ) ≠ 0 →
        CSampAffineTest c sh ε N (csmp2Datum pp y u hu) := by
  obtain ⟨N₀, hN₀⟩ := csmp3_affine_test hP hd c hs hε hεF hε1 hA Bp hBp (Ca := Ca) hJ
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN sh hsh pp hpB hD ha hj hint has hmm hmms y u hu
    hy hW => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  -- all multipliers are equal to one in the Type I weight; the datum carries `m`
  have hrow := hN₀ N (le_trans (le_max_left _ _) hN) sh hsh pp hpB hD ha hj hint has hmm y u hu
    hy
  refine hrow (N ^ (1 / 1000 : ℝ)) (by positivity) le_rfl ?_
  intro i p hp h1 h2 h3 k
  have h := csmp2_near_typeI hN1 A (csampAlpha β) (pp.mm i) (pp.mm_ne i) y u hW p
    (by rw [hsh] at hp; exact hp) (by omega) h2 h3 k
  exact h.trans (mul_le_mul_of_nonneg_right (hmms i) (by positivity))

/-- Paper: c:arithmetic-sampling, test 2 (`c:pisot-affine`) in Type II, on every atom
`(y, u)` of positive Type II weight (multipliers of the datum, `lset = [1, s]`). -/
theorem csmp4_affine_typeII (hP : IsPisot β) (hd : 2 ≤ dimP β) (c : Fld β) {s : ℕ}
    (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) (hεF : ε * csampF2 β ≤ 1 / 2) (hε1 : ε ≤ 1 / 100)
    {A : ℕ} (hA : 10 ≤ A) (Bp : ℕ) (hBp : 0 < Bp) {Ca J : ℝ} (hJ : 1 ≤ J) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ (sh : CSampLocalShape β), sh.s = s →
      ∀ pp : CSmp2Poly sh, pp.Bp = Bp →
        pp.Dst = pp.Bp * (calgL0 c * calgNβ β ^ csampM0 β ε N) →
        (∀ l ≤ sh.s, |(pp.a l : ℝ)| ≤ Ca) → (∀ j, (pp.jj j : ℝ) ≤ J) →
        (∀ x : ℤ, (Bp : ℤ) ∣ ∑ l ∈ Finset.range (sh.s + 1), pp.a l * x ^ l) →
        0 < pp.a sh.s → (∀ i, 1 ≤ pp.mm i) →
      ∀ (y : ℤ) (u : ℕ) (hu : 1 ≤ u),
        1 + s * Ca + 2 * N ^ 2 + 3 * ((pp.Dst * u : ℕ) : ℝ) * csampT β ε N ≤ y →
        csampRowWeight sh.ng (dimP β - 1) s (Finset.Icc 1 s) 1 N A (csampAlpha β) pp.mm
          (y : ℝ) (u : ℤ) ≠ 0 →
        CSampAffineTest c sh ε N (csmp2Datum pp y u hu) := by
  obtain ⟨N₀, hN₀⟩ := csmp3_affine_test hP hd c hs hε hεF hε1 hA Bp hBp (Ca := Ca) hJ
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN sh hsh pp hpB hD ha hj hint has hmm y u hu
    hy hW => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hrow := hN₀ N (le_trans (le_max_left _ _) hN) sh hsh pp hpB hD ha hj hint has hmm y u hu
    hy
  refine hrow 1 zero_le_one (Real.one_le_rpow hN1 (by norm_num)) ?_
  intro i p hp h1 h2 h3 k
  exact csmp2_near_typeII (by linarith) A (csampAlpha β) pp.mm y u hW i p
    (by rw [hsh] at hp; exact hp) (by omega) h2 h3 k

end GelfondSarnak.PisotNumeration
