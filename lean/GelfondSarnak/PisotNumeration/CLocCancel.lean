import GelfondSarnak.Probability.PiDifferencing
import GelfondSarnak.Differencing.Cubes

/-!
# Shifted Cauchy–Schwarz and cancellation of the discarded factors

Paper, c:pisot-lower-elimination (proof): "Apply the shifted Cauchy–Schwarz inequality once
per discarded factor with its independent direction law. Across its own bit that factor cancels
outside the exceptional set, uniformly in all other fixed draws. The endpoint cost is
`O_J(M/T)` for `J` directions. What remains is the retained cube."

Generic form: `V = R ∏_j U_j` with unit-modulus `U_j`. If at the point `y` every `U_j` takes the
same value at the two ends of every edge of its own direction (`CLocEdgeGood`), the cube of `V`
equals the cube of `R` (`cloc_complexCube_cancel`); hence (`cloc_vdc_cancel`)
`|𝔼 V|^{2^a} ≤ 𝔼_draws |𝔼_y cube R| + 2 𝔼_draws P_y(not good) + vdError`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak
open scoped ComplexConjugate

theorem cloc_conjugatePow_eq (n : ℕ) (z : ℂ) :
    conjugatePow n z = if Even n then z else conj z := by
  induction n with
  | zero => simp [conjugatePow]
  | succ n ih =>
    simp only [conjugatePow, ih, Nat.even_add_one]
    split_ifs <;> simp

theorem cloc_conjugatePow_mul (n : ℕ) (z w : ℂ) :
    conjugatePow n (z * w) = conjugatePow n z * conjugatePow n w := by
  simp only [cloc_conjugatePow_eq]; split_ifs <;> simp

theorem cloc_conjugatePow_prod (n : ℕ) {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    conjugatePow n (∏ i ∈ s, f i) = ∏ i ∈ s, conjugatePow n (f i) := by
  simp only [cloc_conjugatePow_eq]; split_ifs
  · rfl
  · exact map_prod _ _ _

theorem cloc_norm_conjugatePow (n : ℕ) (z : ℂ) : ‖conjugatePow n z‖ = ‖z‖ := by
  simp only [cloc_conjugatePow_eq]; split_ifs <;> simp

theorem cloc_norm_complexCube_le {a : ℕ} (V : ℤ → ℂ) (hV : ∀ y, ‖V y‖ ≤ 1) (b : Fin a → ℤ)
    (y : ℤ) : ‖complexCube V b y‖ ≤ 1 := by
  unfold complexCube
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => by
    rw [cloc_norm_conjugatePow]; exact hV _

/-- The edge condition of the direction `j` at `y`: `U_j` agrees at both ends of every edge
`ω → ω ∪ {j}`. -/
def CLocEdgeGood {a : ℕ} (U : Fin a → ℤ → ℂ) (b : Fin a → ℤ) (y : ℤ) : Prop :=
  ∀ (j : Fin a) (ω : Finset (Fin a)), j ∉ ω →
    U j (y + ∑ i ∈ ω, b i) = U j (y + ∑ i ∈ ω, b i + b j)

/-- One unit-modulus factor cancels over its own direction. -/
theorem cloc_cube_factor_one {a : ℕ} (u : ℤ → ℂ) (hu : ∀ y, ‖u y‖ = 1) (b : Fin a → ℤ)
    (y : ℤ) (j : Fin a)
    (h : ∀ ω : Finset (Fin a), j ∉ ω → u (y + ∑ i ∈ ω, b i) = u (y + ∑ i ∈ ω, b i + b j)) :
    complexCube u b y = 1 := by
  classical
  unfold complexCube
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ω => j ∉ ω)]
  have hbij : ∏ ω ∈ Finset.univ.filter (fun ω : Finset (Fin a) => ¬ j ∉ ω),
      conjugatePow ω.card (u (y + ∑ i ∈ ω, b i)) =
      ∏ ω ∈ Finset.univ.filter (fun ω : Finset (Fin a) => j ∉ ω),
        conjugatePow (insert j ω).card (u (y + ∑ i ∈ insert j ω, b i)) := by
    refine (Finset.prod_nbij' (fun ω => ω.erase j) (fun ω => insert j ω) ?_ ?_ ?_ ?_ ?_)
    · intro ω hω; simp
    · intro ω hω; simp
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hω
      exact Finset.insert_erase hω
    · intro ω hω
      have hω' : j ∉ ω := by simpa using hω
      exact Finset.erase_insert hω'
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hω
      rw [Finset.insert_erase hω]
  rw [hbij, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ω hω => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
  rw [Finset.card_insert_of_notMem hω, Finset.sum_insert hω,
    show y + (b j + ∑ i ∈ ω, b i) = y + ∑ i ∈ ω, b i + b j by ring, ← h ω hω]
  simp only [conjugatePow]
  have hn : ‖conjugatePow ω.card (u (y + ∑ i ∈ ω, b i))‖ = 1 := by
    rw [cloc_norm_conjugatePow, hu]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  simp

/-- On a point where all edge conditions hold, the cube of `R ∏_j U_j` is the cube of `R`. -/
theorem cloc_complexCube_cancel {a : ℕ} (R : ℤ → ℂ) (U : Fin a → ℤ → ℂ)
    (hU : ∀ j y, ‖U j y‖ = 1) (b : Fin a → ℤ) (y : ℤ) (hg : CLocEdgeGood U b y) :
    complexCube (fun t => R t * ∏ j, U j t) b y = complexCube R b y := by
  unfold complexCube
  simp_rw [cloc_conjugatePow_mul, cloc_conjugatePow_prod, Finset.prod_mul_distrib]
  rw [Finset.prod_comm]
  have h1 : ∀ j : Fin a, ∏ ω : Finset (Fin a), conjugatePow ω.card (U j (y + ∑ i ∈ ω, b i)) = 1 :=
    fun j => cloc_cube_factor_one (U j) (hU j) b y j (hg j)
  simp_rw [h1, Finset.prod_const_one, mul_one]

/-- The mean of the cube of `R ∏ U_j` differs from that of `R` by at most twice the proportion
of points where an edge condition fails. -/
theorem cloc_intervalMean_cancel {a : ℕ} (A : ℤ) {L : ℕ} (hL : 0 < L) (R : ℤ → ℂ)
    (hR : ∀ y, ‖R y‖ ≤ 1) (U : Fin a → ℤ → ℂ) (hU : ∀ j y, ‖U j y‖ = 1) (b : Fin a → ℤ)
    (Good : ℤ → Prop) [DecidablePred Good] (hGood : ∀ y, Good y → CLocEdgeGood U b y) :
    ‖intervalMean A L (complexCube (fun t => R t * ∏ j, U j t) b)‖ ≤
      ‖intervalMean A L (complexCube R b)‖ +
        2 * ((L : ℝ)⁻¹ * ((Finset.range L).filter fun n : ℕ => ¬ Good (A + (n : ℤ))).card) := by
  have hV : ∀ y, ‖R y * ∏ j, U j y‖ ≤ 1 := fun y => by
    rw [norm_mul, norm_prod]; simp only [hU, Finset.prod_const_one, mul_one]; exact hR y
  have hdiff : ‖intervalMean A L (complexCube (fun t => R t * ∏ j, U j t) b) -
      intervalMean A L (complexCube R b)‖ ≤
      2 * ((L : ℝ)⁻¹ * ((Finset.range L).filter fun n : ℕ => ¬ Good (A + (n : ℤ))).card) := by
    unfold intervalMean intervalSum
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hpt : ∀ n ∈ Finset.range L,
        ‖complexCube (fun t => R t * ∏ j, U j t) b (A + n) - complexCube R b (A + n)‖ ≤
          if Good (A + n) then 0 else 2 := by
      intro n _
      split_ifs with hg
      · rw [cloc_complexCube_cancel R U hU b _ (hGood _ hg), sub_self, norm_zero]
      · refine (norm_sub_le _ _).trans ?_
        linarith [cloc_norm_complexCube_le _ hV b (A + n), cloc_norm_complexCube_le R hR b (A + n)]
    have hs := (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul] at hs
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    calc (L : ℝ)⁻¹ * ‖∑ n ∈ Finset.range L, (complexCube (fun t => R t * ∏ j, U j t) b (A + n) -
          complexCube R b (A + n))‖
        ≤ (L : ℝ)⁻¹ * (((Finset.range L).filter fun n : ℕ => ¬ Good (A + (n : ℤ))).card * 2) :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hL'.le)
      _ = _ := by ring
  have := norm_sub_norm_le (intervalMean A L (complexCube (fun t => R t * ∏ j, U j t) b))
    (intervalMean A L (complexCube R b))
  linarith

/-- Paper, c:pisot-lower-elimination (proof): shifted Cauchy–Schwarz once per discarded
factor, with independent direction laws `p j`, and cancellation of the discarded factors
outside the exceptional sets. -/
theorem cloc_vdc_cancel {a B L : ℕ} (ha : 0 < a) (hL : 0 < L) (p : Fin a → FiniteLaw (Fin B))
    (A : ℤ) (R : ℤ → ℂ) (hR : ∀ y, ‖R y‖ ≤ 1) (U : Fin a → ℤ → ℂ) (hU : ∀ j y, ‖U j y‖ = 1)
    (Good : (Fin a → ℤ) → ℤ → Prop) [∀ b, DecidablePred (Good b)]
    (hGood : ∀ b y, Good b y → CLocEdgeGood U b y) :
    ‖intervalMean A L (fun t => R t * ∏ j, U j t)‖ ^ (2 ^ a) ≤
      (FiniteLaw.independent (fun j => (p j).prod (p j))).real
        (fun v => ‖intervalMean A L (complexCube R (fun j => drawDifference (v j)))‖) +
      2 * (FiniteLaw.independent (fun j => (p j).prod (p j))).real
        (fun v => (L : ℝ)⁻¹ * ((Finset.range L).filter
          fun n : ℕ => ¬ Good (fun j => drawDifference (v j)) (A + (n : ℤ))).card) +
      vdError a B L := by
  have hV : ∀ y, ‖R y * ∏ j, U j y‖ ≤ 1 := fun y => by
    rw [norm_mul, norm_prod]; simp only [hU, Finset.prod_const_one, mul_one]; exact hR y
  have h1 := interval_vanDerCorput_independent ha hL p A (fun t => R t * ∏ j, U j t) hV
  have h2 := (FiniteLaw.independent (fun j => (p j).prod (p j))).real_mono
    (f := fun v => ‖intervalMean A L (complexCube (fun t => R t * ∏ j, U j t)
      (fun j => drawDifference (v j)))‖)
    (g := fun v => ‖intervalMean A L (complexCube R (fun j => drawDifference (v j)))‖ +
      2 * ((L : ℝ)⁻¹ * ((Finset.range L).filter
        fun n : ℕ => ¬ Good (fun j => drawDifference (v j)) (A + (n : ℤ))).card))
    (fun v => cloc_intervalMean_cancel A hL R hR U hU _ _ (hGood _))
  rw [FiniteLaw.real_add, FiniteLaw.real_const_mul] at h2
  linarith

end GelfondSarnak.PisotNumeration
