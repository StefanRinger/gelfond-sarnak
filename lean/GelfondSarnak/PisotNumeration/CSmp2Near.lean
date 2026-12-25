import GelfondSarnak.PisotNumeration.CSmp2Affine

/-!
# The brackets of the affine test lie in the tents of the weight

Paper, proof of Proposition `c:arithmetic-sampling`, "The affine and slope tests": "Every
other term is a constrained row of order `l − r` in Type II and `s − r` in Type I. In Type I
the extra multiplier `m_1^l` is at most `N^{1/1000}`."

On the support of the row weight `𝒲(y, u)` every non-reserved bracket
`α_c m^{e+k+1} y^ρ u^{k+1}` of the affine expansion (order `o = e + k + 1 − ρ`, tent exponent
`k + 1 ≤ o`) is within `N^{−Ao}` of an integer in Type II (`csmp2_near_typeII`), and within
`|m|^s N^{−Ao}` in Type I (`csmp2_near_typeI`, the rows there are `α_c y^ρ`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

/-- A non-reserved index with nonzero coefficient is not the reserved row. -/
theorem csmp2_not_res {s : ℕ} {p : ℕ × ℕ × ℕ × ℕ} (hp : p ∈ (csmp2Ix s).erase (csmp2I0 s))
    (h1 : p.2.1 + 1 ≤ p.1) (h2 : p.2.2.1 ≤ p.1 - (p.2.1 + 1)) (h3 : p.2.2.2 ≤ p.2.2.1)
    (hres : p.2.2.1 + p.2.1 + 1 = s ∧ p.2.2.2 + 1 = s) : False := by
  have hne := (Finset.mem_erase.mp hp).1
  have hmem := (Finset.mem_erase.mp hp).2
  obtain ⟨l, k, e, ρ⟩ := p
  simp only [csmp2Ix, mem_product, mem_range] at hmem
  simp only at h1 h2 h3 hres
  apply hne
  simp only [csmp2I0, Prod.mk.injEq]
  omega

/-- Paper: c:arithmetic-sampling. The brackets of the affine test in Type II. -/
theorem csmp2_near_typeII {g r s : ℕ} {N : ℝ} (hN : 0 < N) (A : ℕ) (α : Fin r → ℝ)
    (mm : Fin g → ℤ) (y u : ℤ)
    (hW : csampRowWeight g r s (Finset.Icc 1 s) 1 N A α mm (y : ℝ) u ≠ 0) (i : Fin g) :
    ∀ p ∈ (csmp2Ix s).erase (csmp2I0 s), p.2.1 + 1 ≤ p.1 →
      p.2.2.1 ≤ p.1 - (p.2.1 + 1) → p.2.2.2 ≤ p.2.2.1 → ∀ c,
        circleNorm (csmp2Br α (mm i) y u p c) ≤
          1 * N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ))) := by
  intro p hp h1 h2 h3 c
  have hl : p.1 ≤ s := by
    have := (Finset.mem_erase.mp hp).2
    simp only [csmp2Ix, mem_product, mem_range] at this; omega
  let R : CSampRowIdx g r s (Finset.Icc 1 s) :=
    ⟨(i, c, ⟨p.2.2.1 + p.2.1 + 1, by omega⟩, ⟨p.2.2.2, by omega⟩),
      Finset.mem_Icc.mpr ⟨by simp, by simp; omega⟩, by simp; omega⟩
  have hnr : ¬ CSampReservedRow R := by
    rintro ⟨ha, hb⟩
    exact csmp2_not_res hp h1 h2 h3 ⟨ha, hb⟩
  have hord : csampConstrOrder (⟨R, hnr⟩ : CSampConstr g r s (Finset.Icc 1 s)) =
      p.2.2.1 + p.2.1 + 1 - p.2.2.2 := rfl
  have h := csamp_rowWeight_support hN A α mm (y : ℝ) u hW ⟨R, hnr⟩ (p.2.1 + 1) (by omega)
    (by rw [hord]; omega)
  rw [hord] at h
  rw [one_mul]
  refine le_of_lt (lt_of_eq_of_lt ?_ h)
  congr 1
  simp only [csmp2Br, csampConstrValue, csampRowValue, R, CSampRowIdx.coord, CSampRowIdx.grp,
    CSampRowIdx.pw, CSampRowIdx.deg]
  ring

/-- Paper: c:arithmetic-sampling. The brackets of the affine test in Type I (rows
`α_c y^ρ`, multiplier `m`, `|m| ≥ 1`). -/
theorem csmp2_near_typeI {r s : ℕ} {N : ℝ} (hN : 1 ≤ N) (A : ℕ) (α : Fin r → ℝ)
    (m : ℤ) (hm : m ≠ 0) (y u : ℤ)
    (hW : csampRowWeight 1 r s {s} 1 N A α (fun _ => (1 : ℤ)) (y : ℝ) u ≠ 0) :
    ∀ p ∈ (csmp2Ix s).erase (csmp2I0 s), p.2.1 + 1 ≤ p.1 →
      p.2.2.1 ≤ p.1 - (p.2.1 + 1) → p.2.2.2 ≤ p.2.2.1 → ∀ c,
        circleNorm (csmp2Br α m y u p c) ≤
          |(m : ℝ)| ^ s * N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ))) := by
  intro p hp h1 h2 h3 c
  have hN0 : 0 < N := by linarith
  have hl : p.1 ≤ s := by
    have := (Finset.mem_erase.mp hp).2
    simp only [csmp2Ix, mem_product, mem_range] at this; omega
  let R : CSampRowIdx 1 r s {s} :=
    ⟨(0, c, ⟨s, by omega⟩, ⟨p.2.2.2, by omega⟩), Finset.mem_singleton.mpr rfl, by simp; omega⟩
  have hnr : ¬ CSampReservedRow R := by
    rintro ⟨-, hb⟩
    change p.2.2.2 + 1 = s at hb
    exact csmp2_not_res hp h1 h2 h3 ⟨by omega, hb⟩
  have hord : csampConstrOrder (⟨R, hnr⟩ : CSampConstr 1 r s {s}) = s - p.2.2.2 := rfl
  have h := csamp_rowWeight_support hN0 A α (fun _ => (1 : ℤ)) (y : ℝ) u hW ⟨R, hnr⟩
    (p.2.1 + 1) (by omega) (by rw [hord]; omega)
  rw [hord] at h
  have hbr : csmp2Br α m y u p c = ((m ^ (p.2.2.1 + p.2.1 + 1) : ℤ) : ℝ) *
      (csampConstrValue α (fun _ => (1 : ℤ)) (y : ℝ) ⟨R, hnr⟩ * ((u : ℤ) : ℝ) ^ (p.2.1 + 1)) := by
    simp only [csmp2Br, csampConstrValue, csampRowValue, R, CSampRowIdx.coord, CSampRowIdx.grp,
      CSampRowIdx.pw, CSampRowIdx.deg]
    push_cast
    ring
  rw [hbr]
  refine (csamp_circleNorm_intMul _ _).trans ?_
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
  have hpow : |((m ^ (p.2.2.1 + p.2.1 + 1) : ℤ) : ℝ)| ≤ |(m : ℝ)| ^ s := by
    rw [Int.cast_pow, abs_pow]
    exact pow_le_pow_right₀ hm1 (by omega)
  have hexp : N ^ (-((A : ℝ) * ((s - p.2.2.2 : ℕ) : ℝ))) ≤
      N ^ (-((A : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ))) := by
    refine Real.rpow_le_rpow_of_exponent_le hN ?_
    have : ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ) ≤ ((s - p.2.2.2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p.2.2.1 + p.2.1 + 1 - p.2.2.2 ≤ s - p.2.2.2)
    have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    nlinarith
  exact mul_le_mul hpow (h.le.trans hexp) (circleNorm_nonneg _) (by positivity)

end GelfondSarnak.PisotNumeration
