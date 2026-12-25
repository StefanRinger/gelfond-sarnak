import GelfondSarnak.PisotNumeration.COstSBad

/-!
# Ostrowski sampling: the last upper window `J_0`

Paper, proof of Proposition `c:ostrowski-sampling`: "Let `J_0 = ⌊log_Q X^{s−δ}⌋`." Here
`J_t` is the largest `r ≤ m` with `Q^r ≤ T_*` (`costsJt`); for `Q^H ≤ T_* ≤ Q^m` it satisfies
`H ≤ J_t ≤ m`, `Q^{J_t} ≤ T_* ≤ Q^{J_t + 1}`, and the high word starting at `L = h_{J_t}` has
`q_{L−1} ≥ Q^{J_t}/(A+1)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration

variable {a : ℕ → ℕ} {A : ℕ}

open Classical in
/-- `J_t = max {r ≤ M : Q^r ≤ T_*}`. -/
def costsJt (ε N Tstar : ℝ) (M : ℕ) : ℕ :=
  Nat.findGreatest (fun r => costlQ ε N ^ r ≤ Tstar) M

theorem costs_Jt_spec {ε N Tstar : ℝ} {H M : ℕ} (hQ1 : 1 ≤ costlQ ε N)
    (hH : costlQ ε N ^ H ≤ Tstar) (hHM : H ≤ M) (hM : Tstar ≤ costlQ ε N ^ M) :
    H ≤ costsJt ε N Tstar M ∧ costsJt ε N Tstar M ≤ M ∧
      costlQ ε N ^ costsJt ε N Tstar M ≤ Tstar ∧
      Tstar ≤ costlQ ε N ^ costsJt ε N Tstar M * costlQ ε N := by
  classical
  have h1 : H ≤ costsJt ε N Tstar M :=
    Nat.le_findGreatest (P := fun r => costlQ ε N ^ r ≤ Tstar) hHM hH
  have h2 : costsJt ε N Tstar M ≤ M := Nat.findGreatest_le M
  have h3 : costlQ ε N ^ costsJt ε N Tstar M ≤ Tstar :=
    Nat.findGreatest_spec (P := fun r => costlQ ε N ^ r ≤ Tstar) hHM hH
  refine ⟨h1, h2, h3, ?_⟩
  rcases Nat.lt_or_ge (costsJt ε N Tstar M) M with hlt | hge
  · have := Nat.findGreatest_is_greatest (P := fun r => costlQ ε N ^ r ≤ Tstar)
      (Nat.lt_succ_self _) (by omega : costsJt ε N Tstar M + 1 ≤ M)
    push Not at this
    rw [pow_succ] at this
    exact this.le
  · have he : costsJt ε N Tstar M = M := le_antisymm h2 hge
    rw [he]
    calc Tstar ≤ costlQ ε N ^ M := hM
      _ ≤ costlQ ε N ^ M * costlQ ε N := le_mul_of_one_le_right (by positivity) hQ1

/-- `q_{h_J − 1} ≥ Q^J/(A+1)` for `J ≥ 1`. -/
theorem costs_q_high (hb : Bounded a A) {ε N : ℝ} (hQ1 : 1 < costlQ ε N) {J : ℕ}
    (hJ : 1 ≤ J) :
    costlQ ε N ^ J / ((A : ℝ) + 1) ≤ q a (costlh a ε N J - 1) ∧
      1 ≤ costlh a ε N J := by
  obtain ⟨h1, h2, -⟩ := costl_first_bounds hb (X := costlQ ε N ^ J) (one_lt_pow₀ hQ1 (by omega))
  have h1' : 1 ≤ costlh a ε N J := h1
  have h2' : costlQ ε N ^ J ≤ q a (costlh a ε N J) := h2
  refine ⟨?_, h1'⟩
  have hs := cost_q_succ_le hb (costlh a ε N J - 1)
  rw [Nat.sub_add_cancel h1'] at hs
  have hs' : (q a (costlh a ε N J) : ℝ) ≤ ((A : ℝ) + 1) * q a (costlh a ε N J - 1) := by
    exact_mod_cast hs
  rw [div_le_iff₀ (by positivity)]
  linarith

end GelfondSarnak.PisotNumeration.COst
