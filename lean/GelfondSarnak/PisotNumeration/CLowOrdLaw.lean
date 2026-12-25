import GelfondSarnak.PisotNumeration.CLowLad
import GelfondSarnak.PisotNumeration.CLowDir

/-!
# The ordinary direction law along the ladder

Paper, c:pisot-lower-elimination (proof): "For a discarded ordinary window weight `p ∈ [M]`
by a smooth density … Normalize it to Haar mass one … The individual tests show that both
evaluated weights have mean `1 + O(Q^{-20})`; the mixed tests give target-character means
`O(Q^{-20})`. After normalization, independent `p, p'` satisfy `(p − p') w_{h+u_0} v_i = (x, y)
(mod 𝓛)`, `|x| ≤ Q^{-5/4}`, `|y| ≪ Q^{-η_*}`."

For the ladder weight `|G(p)|²` with the rows `e_m A^j` (`j ≤ J`) evaluated at `α`:

* `clow_lad_Z_lower`: the normalization `Z ≥ M/(2B+1)^d − 1/(2 gap)` from the individual test;
* `clow_lad_pair_bad`: the pair law misses the ladder box (`dZ(p (A^j α)_m) ≤ c₀`) with
  probability at most `2 |I| M (2Dc₀)^{-2r}/Z`;
* `clow_pair_ladder`: on the ladder box the pair displacement `(p − p')α` has a representative
  `z` with `|(A^j z)_m| ≤ 2c₀` for `j ≤ J` (`clow_ladder`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper, c:pisot-lower-elimination (proof): the normalization of the ladder weight. -/
theorem clow_lad_Z_lower (D r J : ℕ) (hD : 0 < D) (α : Fin (dimP β) → ℝ) (M B : ℕ)
    {gap : ℝ} (hgap : 0 < gap)
    (hB : ∀ (a : (Fin (J + 1) × Fin (dimP β)) × Fin r → Fin D) i,
      |clowFreq (clowLad (β := β) J) a i| ≤ B)
    (htest : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ 2 * (B : ℤ)) →
      gap ≤ dZ (dotR k α)) :
    (M : ℝ) / (2 * B + 1) ^ dimP β - 1 / (2 * gap) ≤ clowZ D r (clowLad (β := β) J) α M := by
  refine clow_weight_norm_lower D r hD _ α M hgap B hB fun a b hab => htest _ (sub_ne_zero.2 hab)
    fun i => ?_
  have h1 := hB a i
  have h2 := hB b i
  simp only [Pi.sub_apply]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

open Classical in
/-- Paper, c:pisot-lower-elimination (proof): the pair law of the ladder weight misses the
ladder box with small probability. -/
theorem clow_lad_pair_bad (D r J : ℕ) (hD : 0 < D) (α : Fin (dimP β) → ℝ) (M : ℕ)
    (hZ : 0 < clowZ D r (clowLad (β := β) J) α M) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ((clowLaw D r (clowLad J) α M hZ).prod (clowLaw D r (clowLad J) α M hZ)).real
        (fun x => if (∀ ι, dZ ((drawStep x.1 : ℝ) * dotR (clowLad J ι) α) ≤ c₀) ∧
          (∀ ι, dZ ((drawStep x.2 : ℝ) * dotR (clowLad J ι) α) ≤ c₀) then 0 else 1) ≤
      2 * (M * (1 / (2 * D * c₀)) ^ (2 * r) / clowZ D r (clowLad (β := β) J) α M) :=
  clowLaw_pair_far _ (fun p => ∀ ι, dZ ((drawStep p : ℝ) * dotR (clowLad J ι) α) ≤ c₀)
    (clowLaw_far D r hD _ α M hZ hc₀)

theorem clow_dZ_sub_le (x y : ℝ) : dZ (x - y) ≤ dZ x + dZ y := by
  rw [sub_eq_add_neg]
  exact (dZ_add_le _ _).trans (by rw [dZ_neg])

/-- Paper, c:pisot-lower-elimination (proof): on the ladder box, the pair displacement has a
representative that stays small along the whole ladder. -/
theorem clow_pair_ladder (hP : IsPisot β) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (c₀ : ℝ), 0 ≤ c₀ → C₁ * (2 * c₀) < 1 / 2 → 2 * c₀ < 1 / 2 →
      ∀ (J M : ℕ) (α : Fin (dimP β) → ℝ) (x : Fin M × Fin M),
        (∀ ι, dZ ((drawStep x.1 : ℝ) * dotR (clowLad (β := β) J ι) α) ≤ c₀) →
        (∀ ι, dZ ((drawStep x.2 : ℝ) * dotR (clowLad (β := β) J ι) α) ≤ c₀) →
        ∃ n : Fin (dimP β) → ℤ, ∀ j ≤ J, ∀ m,
          |(Amul^[j] (((drawDifference x : ℤ) : ℝ) • α - fun k => (n k : ℝ))) m| ≤ 2 * c₀ := by
  obtain ⟨C₁, hC₁, hlad⟩ := clow_ladder hP
  refine ⟨C₁, hC₁, fun c₀ hc₀ h1 h2 J M α x hx1 hx2 => hlad (2 * c₀) (by linarith) h1 h2 J _
    fun j hj m => ?_⟩
  have e1 := hx1 (⟨j, Nat.lt_succ_of_le hj⟩, m)
  have e2 := hx2 (⟨j, Nat.lt_succ_of_le hj⟩, m)
  simp only [clowLad, clow_dotR_rowA] at e1 e2
  rw [clow_Amul_iter_smul, Pi.smul_apply, smul_eq_mul]
  unfold drawDifference
  push_cast
  rw [sub_mul]
  have := clow_dZ_sub_le ((drawStep x.1 : ℝ) * (Amul^[j] α) m) ((drawStep x.2 : ℝ) * (Amul^[j] α) m)
  linarith

/-- Paper, c:pisot-lower-elimination (proof): the frequency differences of the ladder weight
lie in the anisotropic range of `c:pisot-separation`(2). -/
theorem clow_lad_sepRange (hP : IsPisot β) :
    ∃ Cξ : ℝ, 0 < Cξ ∧ ∀ (ε N : ℝ) (D r J : ℕ)
      (a b : (Fin (J + 1) × Fin (dimP β)) × Fin r → Fin D),
      clowFreq (clowLad (β := β) J) a ≠ clowFreq (clowLad J) b →
      r * ((J + 1) * dimP β) * D * Cξ * β ^ J ≤ csampQ β ε N ^ (7 / 5 : ℝ) →
      r * ((J + 1) * dimP β) * D * Cξ ≤ csampQ β ε N ^ (2 * csampEtaStar β) →
      CSampSepRange (β := β) ε N (clowFreq (clowLad J) a - clowFreq (clowLad J) b) := by
  obtain ⟨Cξ, hCξ, hb⟩ := clow_lad_xi_bound hP
  refine ⟨Cξ, hCξ, fun ε N D r J a b hab h1 h2 => ⟨sub_ne_zero.2 hab, ?_, fun σ hσ => ?_⟩⟩
  · exact ((hb D r J a b).1).trans h1
  · exact ((hb D r J a b).2 σ hσ).trans h2

/-- Paper, c:pisot-lower-elimination (proof): the target-character means of the ordinary law,
from the individual test at `R_*` (`k = 0`) and the mixed test (`k ≠ 0` in the range). -/
theorem clow_lad_target (D r J : ℕ) (c : Fld β) (ε N : ℝ) (M₀ h' M : ℕ)
    (v : Fin (dimP β - 1) → ℝ)
    (hZ : 0 < clowZ D r (clowLad (β := β) J) (csampWv β c M₀ h' v) M) (y : ℝ) {gap : ℝ}
    (hgap : 0 < gap) (h0 : gap ≤ distZ y)
    (hrange : ∀ a b : (Fin (J + 1) × Fin (dimP β)) × Fin r → Fin D,
      clowFreq (clowLad (β := β) J) a ≠ clowFreq (clowLad J) b →
      CSampSepRange (β := β) ε N (clowFreq (clowLad J) a - clowFreq (clowLad J) b))
    (hmix : ∀ k : Fin (dimP β) → ℤ, CSampSepRange (β := β) ε N k →
      gap ≤ distZ (csampRowW β c M₀ h' k v + y)) :
    ‖(clowLaw D r (clowLad J) (csampWv β c M₀ h' v) M hZ).complex
        (fun p => ePhase ((drawStep p : ℝ) * y))‖ ≤
      1 / (2 * gap) / clowZ D r (clowLad (β := β) J) (csampWv β c M₀ h' v) M := by
  refine clowLaw_char D r _ _ M hZ y hgap fun a b => ?_
  by_cases hab : clowFreq (clowLad (β := β) J) a = clowFreq (clowLad J) b
  · rw [hab, sub_self]
    have : dotR (0 : Fin (dimP β) → ℤ) (csampWv β c M₀ h' v) = 0 := by
      unfold dotR; simp
    rw [this, zero_add]
    exact h0
  · rw [clow_dotR_csampWv]
    exact hmix _ (hrange a b hab)

end GelfondSarnak.PisotNumeration
