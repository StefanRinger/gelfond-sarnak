import GelfondSarnak.PisotNumeration.COstSData
import GelfondSarnak.PisotNumeration.CSmp2Near

/-!
# Ostrowski sampling: test 2 (the affine test)

Paper, proof of Proposition `c:ostrowski-sampling`: "Use `R_ij(z) = F_ij(y+z)` and
`v_i = sA_0m_i^sαy^{s−1}u`. Writing `BP(x+j) = ∑_l A_{jl}x^l`, the terms in the affine
difference, up to fixed integer factors, are `α' m_i^l y^r z^{l−r−k} u^k t^k`, with
`1 ≤ k ≤ l−r`, `0 ≤ r < l ≤ s`. The term `r = s−1` is `v_i t`; every other one is constrained.
Their errors on `|z| ≤ 2N²`, `|t| ≤ 3T` are at most `O(N^{1/1000+2(l−r)−100(l−r)})`, proving
test 2 with `N^{−4}`."

With the step `u_0 = B_p u` (see `COstSData`) the expansion is `csmp2_expand` with `E = 1`; the
reduction to the brackets is `csmp2_affine_core` for the point `π = α ∈ ℝ^1` (`E = 1`, `V = 0`,
`W = 1`), and their size is `csmp2_affine_bound`. The bracket hypothesis is the support of the
weight (`csmp2_near_typeI`, `csmp2_near_typeII`).

* `costs_affine_test`: test 2 for the datum of an atom, from the brackets and the numerical
  budget;
* `costs_affine_typeI`, `costs_affine_typeII`: test 2 on the support of the Type I and Type II
  weights, for large `N`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Filter

variable {a : ℕ → ℕ}

/-- Paper: c:ostrowski-sampling, test 2 for the sampled datum. -/
theorem costs_affine_test {sh : COstLShape} (pp : COstSPoly sh) (ε N : ℝ) (y : ℤ) (u : ℕ)
    (hu : 1 ≤ u) {Ar : ℕ} (hA : 3 ≤ Ar) (hN : 1 ≤ N) (hT : (costlT ε N : ℝ) ≤ N)
    (hDN : (pp.Bp : ℝ) ≤ N ^ 2) {J Ca Mf : ℝ} (hJ : 1 ≤ J) (hj : ∀ j, (pp.jj j : ℝ) ≤ J)
    (ha : ∀ l ≤ sh.s, |(pp.cf l : ℝ)| ≤ Ca) (hMf : 0 ≤ Mf)
    (hnum : (sh.s + 1 : ℝ) ^ 4 * (Ca * 48 ^ sh.s * J ^ sh.s * 1 * Mf * N ^ (1 - (Ar : ℝ))) ≤
      N ^ (-4 : ℝ))
    (hnear : ∀ i, ∀ p ∈ (csmp2Ix sh.s).erase (csmp2I0 sh.s), p.2.1 + 1 ≤ p.1 →
      p.2.2.1 ≤ p.1 - (p.2.1 + 1) → p.2.2.2 ≤ p.2.2.1 → ∀ k,
        circleNorm (csmp2Br (costsAlpha a) (pp.mm i) y u p k) ≤
          Mf * N ^ (-((Ar : ℝ) * ((p.2.2.1 + p.2.1 + 1 - p.2.2.2 : ℕ) : ℝ)))) :
    COstLAffineTest a sh ε N (costsDatum a pp y u hu) := by
  intro i j z t hz ht
  have hπ : ∀ i' : Fin 1, ((1 : ℕ) : ℝ) * costsAlpha a i' =
      (((0 : Fin 1 → ℤ) i' : ℤ) : ℝ) + ∑ k, (((fun _ _ => (1 : ℤ)) : Fin 1 → Fin 1 → ℤ) i' k : ℝ) *
        costsAlpha a k := fun i' => by
    simp only [Nat.cast_one, one_mul, Pi.zero_apply, Int.cast_zero, Int.cast_one, zero_add,
      Fin.sum_univ_one]
    rfl
  have hcore := csmp2_affine_core sh.s sh.s_pos pp.cf pp.Bp_pos 1 (costsAlpha a)
    (fun _ _ => (1 : ℤ)) 0 (costsAlpha a) hπ (pp.mm i) (pp.jj j) y z u t 0
  have hbound := csmp2_affine_bound sh.s pp.cf pp.Bp 1 (costsAlpha a)
    (fun _ _ => (1 : ℤ)) (pp.mm i) (pp.jj j) y z u t (0 : Fin 1) (Wb := 1) hA hN hz ht hT
    (by rw [Nat.mul_one]; exact hDN) hJ
    (by rw [abs_of_nonneg (by positivity)]; exact hj j) ha (by simp) hMf (hnear i)
  rw [distZ, ← circleNorm_eq_abs_sub_round]
  refine le_trans (le_of_eq ?_) ((hcore.trans hbound).trans hnum)
  congr 1
  simp only [costsDatum, csmp2PolyX_eval, costsAlpha, Fin.sum_univ_one, Int.cast_one, one_mul]
  push_cast
  ring_nf

/-- Eventual numerical budget of the affine test. -/
theorem costs_affine_num (s : ℕ) (Ca J : ℝ) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ Ar : ℕ, 10 ≤ Ar → ∀ Mf : ℝ, 0 ≤ Mf →
      Mf ≤ N ^ (1 / 1000 : ℝ) →
      (s + 1 : ℝ) ^ 4 * (Ca * 48 ^ s * J ^ s * 1 * Mf * N ^ (1 - (Ar : ℝ))) ≤ N ^ (-4 : ℝ) := by
  have ev := (csamp_ev_mul_le ((s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * |J| ^ s))
    (p := 1 / 1000 - 9) (q := -4) (by norm_num)).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN Ar hAr Mf hMf0 hMf => ?_⟩
  obtain ⟨h1, hN1⟩ := hN₀ N (le_of_max_le_left hN)
  have hN0 : 0 < N := by linarith
  have hAr : (10 : ℝ) ≤ Ar := by exact_mod_cast hAr
  have hp1 : N ^ (1 - (Ar : ℝ)) ≤ N ^ (-9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hprod : Mf * N ^ (1 - (Ar : ℝ)) ≤ N ^ (1 / 1000 - 9 : ℝ) := by
    rw [show (1 / 1000 - 9 : ℝ) = 1 / 1000 + (-9) by ring, Real.rpow_add hN0]
    exact mul_le_mul hMf hp1 (by positivity) (by positivity)
  have hmf' : 0 ≤ Mf * N ^ (1 - (Ar : ℝ)) := mul_nonneg hMf0 (by positivity)
  calc (s + 1 : ℝ) ^ 4 * (Ca * 48 ^ s * J ^ s * 1 * Mf * N ^ (1 - (Ar : ℝ)))
      = (s + 1 : ℝ) ^ 4 * (Ca * 48 ^ s * J ^ s) * (Mf * N ^ (1 - (Ar : ℝ))) := by ring
    _ ≤ (s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * |J| ^ s) * (Mf * N ^ (1 - (Ar : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ hmf'
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc Ca * 48 ^ s * J ^ s ≤ |Ca * 48 ^ s * J ^ s| := le_abs_self _
          _ = |Ca| * 48 ^ s * |J| ^ s := by
              rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 48)]
    _ ≤ (s + 1 : ℝ) ^ 4 * (|Ca| * 48 ^ s * |J| ^ s) * N ^ (1 / 1000 - 9 : ℝ) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ N ^ (-4 : ℝ) := h1

/-- Paper: c:ostrowski-sampling, test 2 in Type I: on the support of the Type I weight (rows
`α y^ρ`, multiplier one) with `|m_1|^s ≤ N^{1/1000}`. -/
theorem costs_affine_typeI {sh : COstLShape} (pp : COstSPoly sh) (ε N : ℝ) (y : ℤ) (u : ℕ)
    (hu : 1 ≤ u) {Ar : ℕ} (hA : 10 ≤ Ar) (hN : 1 ≤ N) (hT : (costlT ε N : ℝ) ≤ N)
    (hDN : (pp.Bp : ℝ) ≤ N ^ 2) {J Ca : ℝ} (hJ : 1 ≤ J) (hj : ∀ j, (pp.jj j : ℝ) ≤ J)
    (ha : ∀ l ≤ sh.s, |(pp.cf l : ℝ)| ≤ Ca)
    (hnum : ∀ Mf : ℝ, 0 ≤ Mf → Mf ≤ N ^ (1 / 1000 : ℝ) →
      (sh.s + 1 : ℝ) ^ 4 * (Ca * 48 ^ sh.s * J ^ sh.s * 1 * Mf * N ^ (1 - (Ar : ℝ))) ≤
        N ^ (-4 : ℝ))
    (hmm : ∀ i, |(pp.mm i : ℝ)| ^ sh.s ≤ N ^ (1 / 1000 : ℝ)) (hmm1 : ∀ i i', pp.mm i = pp.mm i')
    (hW : csampRowWeight 1 1 sh.s {sh.s} 1 N Ar (costsAlpha a) (fun _ => (1 : ℤ)) (y : ℝ) u ≠ 0)
    (i₀ : Fin sh.ng) :
    COstLAffineTest a sh ε N (costsDatum a pp y u hu) := by
  refine costs_affine_test pp ε N y u hu (by omega) hN hT hDN hJ hj ha (by positivity)
    (hnum _ (by positivity) (hmm i₀)) ?_
  intro i p hp h1 h2 h3 c
  rw [hmm1 i i₀]
  exact csmp2_near_typeI hN Ar (costsAlpha a) (pp.mm i₀) (pp.mm_ne i₀) y u hW p hp h1 h2 h3 c

/-- Paper: c:ostrowski-sampling, test 2 in Type II: on the support of the Type II weight (rows
`α m_i^l y^ρ` with the multipliers of the datum). -/
theorem costs_affine_typeII {sh : COstLShape} (hng : sh.ng = 2) (pp : COstSPoly sh) (ε N : ℝ)
    (y : ℤ) (u : ℕ) (hu : 1 ≤ u) {Ar : ℕ} (hA : 10 ≤ Ar) (hN : 1 ≤ N)
    (hT : (costlT ε N : ℝ) ≤ N) (hDN : (pp.Bp : ℝ) ≤ N ^ 2) {J Ca : ℝ} (hJ : 1 ≤ J)
    (hj : ∀ j, (pp.jj j : ℝ) ≤ J) (ha : ∀ l ≤ sh.s, |(pp.cf l : ℝ)| ≤ Ca)
    (hnum : (sh.s + 1 : ℝ) ^ 4 * (Ca * 48 ^ sh.s * J ^ sh.s * 1 * 1 * N ^ (1 - (Ar : ℝ))) ≤
        N ^ (-4 : ℝ))
    (hW : csampRowWeight 2 1 sh.s (Finset.Icc 1 sh.s) 1 N Ar (costsAlpha a)
      (fun i => pp.mm (Fin.cast hng.symm i)) (y : ℝ) u ≠ 0) :
    COstLAffineTest a sh ε N (costsDatum a pp y u hu) := by
  refine costs_affine_test pp ε N y u hu (by omega) hN hT hDN hJ hj ha zero_le_one hnum ?_
  intro i p hp h1 h2 h3 c
  have h := csmp2_near_typeII (by linarith : (0 : ℝ) < N) Ar (costsAlpha a)
    (fun i => pp.mm (Fin.cast hng.symm i)) y u hW (Fin.cast hng i) p hp h1 h2 h3 c
  simpa using h

end GelfondSarnak.PisotNumeration.COst
