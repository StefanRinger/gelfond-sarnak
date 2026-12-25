import GelfondSarnak.PisotNumeration.COstSTypeIm
import GelfondSarnak.PisotNumeration.COstSBoxII

/-!
# Ostrowski sampling: the data of a Type II pair

Paper, proof of Proposition `c:ostrowski-sampling`, Type II: the multipliers
`(m₁, m₂) ∈ [M, 2M)²` (`costsMM`), the polynomial data of the pair (`costsPP2`) and of the single
copy `w ↦ P(w + j) + b_j` (`costsPP1`), the window `J_t` of the pair, which depends only on
`(M, Y)`, and the transfer of grid-bad points of the pair to grid-bad points `w = m_i y` of the
single copy (`costs_gridBad_pair`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- The multipliers `(m₁, m₂) = (M + (m₁ − M), M + (m₂ − M))`. -/
def costsMM (M m₁ m₂ : ℕ) : Fin 2 → ℤ := csmp2Mult (M : ℤ) (m₁ - M, m₂ - M)

theorem costsMM_zero {M m₁ m₂ : ℕ} (h₁ : M ≤ m₁) : costsMM M m₁ m₂ 0 = m₁ := by
  simp only [costsMM, csmp2Mult, Matrix.cons_val_zero]; omega

theorem costsMM_one {M m₁ m₂ : ℕ} (h₂ : M ≤ m₂) : costsMM M m₁ m₂ 1 = m₂ := by
  simp only [costsMM, csmp2Mult, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega

theorem costsMM_ge (M m₁ m₂ : ℕ) (i : Fin 2) : (M : ℤ) ≤ costsMM M m₁ m₂ i := by
  fin_cases i <;> simp [costsMM, csmp2Mult]

theorem costsMM_ne {M : ℕ} (hM : 1 ≤ M) (m₁ m₂ : ℕ) (i : Fin 2) : costsMM M m₁ m₂ i ≠ 0 := by
  have := costsMM_ge M m₁ m₂ i; omega

/-- The single copy `w ↦ P(w + j) + b_j` (one group, multiplier one). -/
def costsPP1 (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (jstar : Fin S.card) (υ Lstar : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 < Lstar) (b : ℕ → ℕ) :
    COstSPoly (costsShape P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 20 hυ hL) :=
  costsPP P hP1 hlead S 1 (Or.inl rfl) jstar υ Lstar 1 20 hυ hL b (fun _ => 1)
    (fun _ => one_ne_zero)

/-- The pair `(m₁ y, m₂ y)` (two groups). -/
def costsPP2 (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (jstar : Fin S.card) (υ Lstar : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 < Lstar) (b : ℕ → ℕ) (M m₁ m₂ : ℕ) (hM : 1 ≤ M) :
    COstSPoly (costsShape P.natDegree hP1 2 (Or.inr rfl) S.card jstar υ Lstar 1 20 hυ hL) :=
  costsPP P hP1 hlead S 2 (Or.inr rfl) jstar υ Lstar 1 20 hυ hL b (costsMM M m₁ m₂)
    (costsMM_ne hM m₁ m₂)

/-- The window `J_t` of the pairs of `(M, Y)`: `Q^{J_t} ≤ (MY)^s Y^{-1/100} < Q^{J_t+1}`. -/
def costsJt2 (ε ζ Lstar : ℝ) (s M Y : ℕ) : ℕ :=
  costsJt ε ((Y : ℝ) ^ ζ) (((M : ℝ) * Y) ^ s * (Y : ℝ) ^ (-(1 / 100 : ℝ)))
    (costlH ε + (costlM Lstar ε - costlH ε))

/-- Grid-bad at the point `w` for the single copy. -/
def costsGBw (a : ℕ → ℕ) (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (jstar : Fin S.card) (υ Lstar : ℝ)
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar) (b : ℕ → ℕ) (ε N : ℝ) (R Jt : ℕ) (w : ℤ) :
    Prop :=
  costsGridBad a (costsPP1 P hP1 hlead S jstar υ Lstar hυ hL b) ε N R Jt w

/-- A grid-bad point `y` of the pair gives a grid-bad point `m_i y` of the single copy. -/
theorem costs_gridBad_pair (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (jstar : Fin S.card) (υ Lstar : ℝ)
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar) (b : ℕ → ℕ) (M m₁ m₂ : ℕ) (hM : 1 ≤ M)
    (ε N : ℝ) (R Jt : ℕ) (y : ℤ)
    (h : costsGridBad a (costsPP2 P hP1 hlead S jstar υ Lstar hυ hL b M m₁ m₂ hM) ε N R Jt y) :
    ∃ i : Fin 2, costsGBw a P hP1 hlead S jstar υ Lstar hυ hL b ε N R Jt
      (costsMM M m₁ m₂ i * y) := by
  obtain ⟨i, j, k, hk, hin⟩ := h
  refine ⟨i, ⟨0, Nat.one_pos⟩, j, k, hk, ?_⟩
  have hv : costsVN (costsPP1 P hP1 hlead S jstar υ Lstar hυ hL b) ⟨0, Nat.one_pos⟩ j
      (costsMM M m₁ m₂ i * y) =
      costsVN (costsPP2 P hP1 hlead S jstar υ Lstar hυ hL b M m₁ m₂ hM) i j y := by
    unfold costsVN costsVR
    congr 2
    show csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
        (((1 : ℤ) : ℝ) * (((costsMM M m₁ m₂ i * y : ℤ)) : ℝ) + (ccharEnum S j : ℝ)) =
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
        (((costsMM M m₁ m₂ i : ℤ) : ℝ) * (y : ℝ) + (ccharEnum S j : ℝ))
    push_cast; ring_nf
  rw [hv]
  exact hin

end GelfondSarnak.PisotNumeration.COst
