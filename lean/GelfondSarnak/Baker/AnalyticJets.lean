import GelfondSarnak.Baker.Plan
import LambertDigits.Transcendence.LinearForms.AnalyticCWIdentities
import LambertDigits.Transcendence.LinearForms.ExtrapolationThreshold

/-!
# Complex jets of the three-logarithm auxiliary function and their derivatives

Paper: `cllt:sparse` (Baker core). CW 1977, §4, Lemma 9 and Step 2
(pp. 187–190), for `n = 3` with the two derivative directions `log u`, `log v`.

Generalizes `LambertDigits/Transcendence/LinearForms/AnalyticJets.lean`,
`AnalyticDerivatives.lean`, `AnalyticCWJets.lean` and `AnalyticCWIdentities.lean` (one
direction) to two directions. With `α = i − l b₁/N`, `β = j − l b₂/N` the approximating entire
function is

`f_{r,k₁,k₂}(z) = 2^{−Jr} Σ c F_t^{(r)}(z/2^J) α^{k₁} β^{k₂} exp((α log u + β log v) z)`,

and `f' = f_{r+1,k₁,k₂} + log u · f_{r,k₁+1,k₂} + log v · f_{r,k₁,k₂+1}`. The iterated derivatives
are bounded by induction with weight `(1 + |log u| + |log v|)^m`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open Polynomial

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms

/-! ## Exponential polynomials with two directions -/

/-- Exponential polynomial jet with two directional orders (`exponentialPolynomialJet` of
`LambertDigits`, two directions). -/
def biExpJet {ι : Type*} [Fintype ι] (P : ι → ℂ[X]) (c α β : ι → ℂ) (A B : ℂ)
    (r k₁ k₂ : ℕ) (z : ℂ) : ℂ :=
  ∑ x, c x * (((Polynomial.derivative^[r]) (P x)).eval z) * α x ^ k₁ * β x ^ k₂ *
    Complex.exp ((α x * A + β x * B) * z)

theorem biExpJet_differentiable {ι : Type*} [Fintype ι] (P : ι → ℂ[X]) (c α β : ι → ℂ)
    (A B : ℂ) (r k₁ k₂ : ℕ) : Differentiable ℂ (biExpJet P c α β A B r k₁ k₂) := by
  unfold biExpJet
  fun_prop

theorem biExpJet_contDiff {ι : Type*} [Fintype ι] (P : ι → ℂ[X]) (c α β : ι → ℂ)
    (A B : ℂ) (r k₁ k₂ : ℕ) : ContDiff ℂ ⊤ (biExpJet P c α β A B r k₁ k₂) :=
  (biExpJet_differentiable P c α β A B r k₁ k₂).contDiff

theorem biExpJet_hasDerivAt {ι : Type*} [Fintype ι] (P : ι → ℂ[X]) (c α β : ι → ℂ)
    (A B : ℂ) (r k₁ k₂ : ℕ) (z : ℂ) :
    HasDerivAt (biExpJet P c α β A B r k₁ k₂)
      (biExpJet P c α β A B (r + 1) k₁ k₂ z + A * biExpJet P c α β A B r (k₁ + 1) k₂ z +
        B * biExpJet P c α β A B r k₁ (k₂ + 1) z) z := by
  have ht (x : ι) :=
    (((((((Polynomial.derivative^[r]) (P x)).hasDerivAt z).const_mul (c x)).mul_const
      (α x ^ k₁)).mul_const (β x ^ k₂)).mul
      (((hasDerivAt_id z).const_mul (α x * A + β x * B)).cexp))
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => ht x)
  convert hs using 1 <;> try rfl
  unfold biExpJet
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Function.iterate_succ_apply', pow_succ, id_eq]
  ring

theorem biExpJet_deriv {ι : Type*} [Fintype ι] (P : ι → ℂ[X]) (c α β : ι → ℂ)
    (A B : ℂ) (r k₁ k₂ : ℕ) :
    deriv (biExpJet P c α β A B r k₁ k₂) = fun z =>
      biExpJet P c α β A B (r + 1) k₁ k₂ z + A * biExpJet P c α β A B r (k₁ + 1) k₂ z +
        B * biExpJet P c α β A B r k₁ (k₂ + 1) z :=
  funext fun z => (biExpJet_hasDerivAt P c α β A B r k₁ k₂ z).deriv

/-- Iterated derivatives of a two-direction jet, by induction: if all jets of total extra order
`m` are bounded by `δ` at `z`, the `m`-th derivative is bounded by `(1 + ‖A‖ + ‖B‖)^m δ`. -/
theorem biExpJet_iteratedDeriv_norm_le {ι : Type*} [Fintype ι] (P : ι → ℂ[X])
    (c α β : ι → ℂ) (A B z : ℂ) (m : ℕ) :
    ∀ (r k₁ k₂ : ℕ) (δ : ℝ),
      (∀ a e₁ e₂ : ℕ, a + e₁ + e₂ = m →
        ‖biExpJet P c α β A B (r + a) (k₁ + e₁) (k₂ + e₂) z‖ ≤ δ) →
      ‖iteratedDeriv m (biExpJet P c α β A B r k₁ k₂) z‖ ≤ (1 + ‖A‖ + ‖B‖) ^ m * δ := by
  induction m with
  | zero =>
    intro r k₁ k₂ δ h
    simpa using h 0 0 0 rfl
  | succ m ih =>
    intro r k₁ k₂ δ h
    have hc : ∀ r' k₁' k₂' : ℕ, ContDiff ℂ ⊤ (biExpJet P c α β A B r' k₁' k₂') :=
      fun r' k₁' k₂' => biExpJet_contDiff P c α β A B r' k₁' k₂'
    have hcm : ∀ r' k₁' k₂' : ℕ, ContDiffAt ℂ m (biExpJet P c α β A B r' k₁' k₂') z :=
      fun r' k₁' k₂' => ((hc r' k₁' k₂').of_le le_top).contDiffAt
    rw [iteratedDeriv_succ', biExpJet_deriv]
    rw [iteratedDeriv_fun_add ((hcm _ _ _).add (contDiffAt_const.mul (hcm _ _ _)))
        (contDiffAt_const.mul (hcm _ _ _)),
      iteratedDeriv_fun_add (hcm _ _ _) (contDiffAt_const.mul (hcm _ _ _)),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    have h1 := ih (r + 1) k₁ k₂ δ (fun a e₁ e₂ hs => by
      have hh := h (a + 1) e₁ e₂ (by omega)
      rwa [show r + (a + 1) = r + 1 + a by omega] at hh)
    have h2 := ih r (k₁ + 1) k₂ δ (fun a e₁ e₂ hs => by
      have hh := h a (e₁ + 1) e₂ (by omega)
      rwa [show k₁ + (e₁ + 1) = k₁ + 1 + e₁ by omega] at hh)
    have h3 := ih r k₁ (k₂ + 1) δ (fun a e₁ e₂ hs => by
      have hh := h a e₁ (e₂ + 1) (by omega)
      rwa [show k₂ + (e₂ + 1) = k₂ + 1 + e₂ by omega] at hh)
    have hA := norm_nonneg A
    have hB := norm_nonneg B
    calc
      _ ≤ ‖iteratedDeriv m (biExpJet P c α β A B (r + 1) k₁ k₂) z‖ +
          ‖A‖ * ‖iteratedDeriv m (biExpJet P c α β A B r (k₁ + 1) k₂) z‖ +
          ‖B‖ * ‖iteratedDeriv m (biExpJet P c α β A B r k₁ (k₂ + 1)) z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
      _ ≤ (1 + ‖A‖ + ‖B‖) ^ m * δ + ‖A‖ * ((1 + ‖A‖ + ‖B‖) ^ m * δ) +
          ‖B‖ * ((1 + ‖A‖ + ‖B‖) ^ m * δ) := by
        gcongr
      _ = _ := by ring

/-! ## The scaled Feldman polynomials -/

/-- The Feldman basis polynomial composed with `z ↦ z/2^J` (`cwScaledFeldmanPolynomial` of
`LambertDigits`, for arbitrary `R, M`). -/
def tripleScaledFeldman (R M J : ℕ) (t : Fin R × Fin M) : ℂ[X] :=
  (dyadicFeldmanBasis (F := ℂ) R M t).comp (C (((2 : ℂ) ^ J)⁻¹) * X + C 0)

theorem tripleScaledFeldman_derivative_eval (R M J r : ℕ) (t : Fin R × Fin M) (z : ℂ) :
    (((Polynomial.derivative^[r]) (tripleScaledFeldman R M J t)).eval z) =
      ((2 : ℂ) ^ (J * r))⁻¹ *
        (((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := ℂ) R M t)).eval (z / (2 : ℂ) ^ J)) := by
  unfold tripleScaledFeldman
  rw [iterate_derivative_comp_affine]
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, add_zero]
  rw [inv_pow, ← pow_mul]
  congr 2
  rw [div_eq_mul_inv, mul_comm]

/-! ## The true and the approximating complex jets -/

/-- Index set of all summands. -/
abbrev TripleCols (P : TripleParameters) :=
  (Fin P.R × Fin P.M) × Fin (P.L₁ + 1) × Fin (P.L₂ + 1) × Fin (P.L₃ + 1)

/-- First direction `α = i − l b₁/N` over `ℂ`. -/
def tripleAlphaC (b₁ : ℤ) (N i l : ℕ) : ℂ := (i : ℂ) - (l : ℂ) * ((b₁ : ℂ) / (N : ℂ))

/-- The true complex jet (complexification of `tripleJet`). -/
def tripleComplexJet (b : BakerPair) (w : b.K) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) (z : ℂ) : ℂ :=
  ((2 : ℂ) ^ (J * r))⁻¹ *
    ∑ t, ∑ i, ∑ j, ∑ l, (c t i j l : ℂ) *
      (((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := ℂ) P.R P.M t)).eval (z / (2 : ℂ) ^ J)) *
      tripleAlphaC b₁ N i l ^ k₁ * tripleAlphaC b₂ N j l ^ k₂ *
      Complex.exp ((((i : ℕ) : ℂ) * (Real.log (b.u : ℝ) : ℂ) +
        ((j : ℕ) : ℂ) * (Real.log (b.v : ℝ) : ℂ) + ((l : ℕ) : ℂ) * (Real.log (w : ℝ) : ℂ)) * z)

/-- The approximating entire jet: the true frequency is replaced by
`α log u + β log v`, i.e. `log w` by `−(b₁ log u + b₂ log v)/N`. -/
def tripleAnalyticJet (b : BakerPair) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) (z : ℂ) : ℂ :=
  ((2 : ℂ) ^ (J * r))⁻¹ *
    ∑ t, ∑ i, ∑ j, ∑ l, (c t i j l : ℂ) *
      (((Polynomial.derivative^[r])
          (dyadicFeldmanBasis (F := ℂ) P.R P.M t)).eval (z / (2 : ℂ) ^ J)) *
      tripleAlphaC b₁ N i l ^ k₁ * tripleAlphaC b₂ N j l ^ k₂ *
      Complex.exp ((tripleAlphaC b₁ N i l * (Real.log (b.u : ℝ) : ℂ) +
        tripleAlphaC b₂ N j l * (Real.log (b.v : ℝ) : ℂ)) * z)

theorem tripleAnalyticJet_eq_biExpJet (b : BakerPair) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) :
    tripleAnalyticJet b P b₁ b₂ N J r k₁ k₂ c =
      biExpJet (fun x : TripleCols P => tripleScaledFeldman P.R P.M J x.1)
        (fun x => (c x.1 x.2.1 x.2.2.1 x.2.2.2 : ℂ))
        (fun x => tripleAlphaC b₁ N x.2.1 x.2.2.2) (fun x => tripleAlphaC b₂ N x.2.2.1 x.2.2.2)
        (Real.log (b.u : ℝ) : ℂ) (Real.log (b.v : ℝ) : ℂ) r k₁ k₂ := by
  funext z
  unfold tripleAnalyticJet biExpJet
  simp only [Fintype.sum_prod_type, tripleScaledFeldman_derivative_eval]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t₁ _
  apply Finset.sum_congr rfl; intro t₂ _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _
  ring

theorem tripleAnalyticJet_differentiable (b : BakerPair) (P : TripleParameters) (b₁ b₂ : ℤ)
    (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) :
    Differentiable ℂ (tripleAnalyticJet b P b₁ b₂ N J r k₁ k₂ c) := by
  rw [tripleAnalyticJet_eq_biExpJet]
  exact biExpJet_differentiable _ _ _ _ _ _ _ _ _

/-- Normalized iterated derivatives of the approximating jet. -/
theorem tripleAnalyticJet_iteratedDeriv_norm_le (b : BakerPair) (P : TripleParameters)
    (b₁ b₂ : ℤ) (N J r k₁ k₂ m : ℕ) (c : TripleCoefficients P) (z : ℂ) (δ : ℝ)
    (h : ∀ a e₁ e₂ : ℕ, a + e₁ + e₂ = m →
      ‖tripleAnalyticJet b P b₁ b₂ N J (r + a) (k₁ + e₁) (k₂ + e₂) c z‖ ≤ δ) :
    ‖iteratedDeriv m (tripleAnalyticJet b P b₁ b₂ N J r k₁ k₂ c) z‖ ≤
      (1 + |Real.log (b.u : ℝ)| + |Real.log (b.v : ℝ)|) ^ m * δ := by
  rw [tripleAnalyticJet_eq_biExpJet]
  have hh := biExpJet_iteratedDeriv_norm_le
    (fun x : TripleCols P => tripleScaledFeldman P.R P.M J x.1)
    (fun x => (c x.1 x.2.1 x.2.2.1 x.2.2.2 : ℂ))
    (fun x => tripleAlphaC b₁ N x.2.1 x.2.2.2) (fun x => tripleAlphaC b₂ N x.2.2.1 x.2.2.2)
    (Real.log (b.u : ℝ) : ℂ) (Real.log (b.v : ℝ) : ℂ) z m r k₁ k₂ δ (fun a e₁ e₂ hs => by
      have := h a e₁ e₂ hs
      rwa [tripleAnalyticJet_eq_biExpJet] at this)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hh

theorem tripleComplexJet_ofReal (b : BakerPair) (w : b.K) (P : TripleParameters)
    (b₁ b₂ : ℤ) (N J r k₁ k₂ : ℕ) (c : TripleCoefficients P) (z : ℝ) :
    tripleComplexJet b w P b₁ b₂ N J r k₁ k₂ c (z : ℂ) =
      (tripleJet b w P b₁ b₂ N J r k₁ k₂ c z : ℂ) := by
  have hp (t : Fin P.R × Fin P.M) :=
    map_eval_iterate_derivative_dyadicFeldmanBasis Complex.ofRealHom
      P.R P.M t r (z / (2 : ℝ) ^ J)
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat] at hp
  unfold tripleComplexJet tripleJet tripleAlphaC
  push_cast
  simp_rw [hp]

/-- Every Leibniz summand of a new target order lies in the original zero lattice. -/
theorem triple_interpolation_jet_order {T J r k₁ k₂ m a e₁ e₂ : ℕ}
    (hrk : (r + k₁ + k₂) * 2 ^ (J + 1) < T) (hm : m < T / 2 ^ (J + 1))
    (hs : a + e₁ + e₂ = m) :
    ((r + a) + (k₁ + e₁) + (k₂ + e₂)) * 2 ^ J < T := by
  have h := cw_interpolation_jet_order (r := r) (k := k₁ + k₂) (by
    rw [← add_assoc]; exact hrk) hm
  rw [show (r + a) + (k₁ + e₁) + (k₂ + e₂) = r + m + (k₁ + k₂) by omega]
  exact h

end GelfondSarnak.Baker
