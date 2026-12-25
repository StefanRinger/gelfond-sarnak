import GelfondSarnak.Spectral.FrobeniusNormBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Prefix-count form of the Fourier matrices

Paper: e:effective. Prefix counts compute `B_h` exactly: the entry `(i, j)` of
`additiveFourierProduct σ h z` is the sum of `e(k · z)` over the prefix count rows `k` of the
positions of `j` in `σ^h(i)`. Consequently

* `‖B_h(z)‖_F² = Σ_{i,j} Σ_{k,k'} cos (2π (k - k') · z)`, and
* `‖B_h‖_F` is Lipschitz with constant `L_h = 2π Σ_{i,j} Σ_k |k|₁` in the maximum metric.

The prefix rows are computed by the (computable) list `certFreqs σ h i j`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Spectral

open scoped BigOperators ComplexConjugate

variable {d : ℕ}

/-! ### Computable prefix rows -/

/-- A memoized copy of a frequency vector (stored as a list). -/
def certMemo (k : Fin d → ℕ) : Fin d → ℕ :=
  let l := List.ofFn k
  fun a => l.getD a 0

/-- Prefix count rows of the positions of `j` in `w`, starting from the count row `c`. -/
def certFreqAux (j : Fin d) : (Fin d → ℕ) → List (Fin d) → List (Fin d → ℕ)
  | _, [] => []
  | c, a :: w => (if a = j then [c] else []) ++ certFreqAux j (certMemo (c + Pi.single a 1)) w

/-- Paper: e:effective. The prefix count rows of the occurrences of `j` in `σ^h(i)`. -/
def certFreqs (σ : Substitution (Fin d)) (h : ℕ) (i j : Fin d) : List (Fin d → ℕ) :=
  certFreqAux j 0 (iterateSubstitution σ h i)

/-- The integer part `Σ_{i,j} Σ_k |k|₁` of the Lipschitz constant. -/
def certLipCount (σ : Substitution (Fin d)) (h : ℕ) : ℕ :=
  ∑ i, ∑ j, ((certFreqs σ h i j).map fun k => ∑ a, k a).sum

theorem certMemo_eq (k : Fin d → ℕ) : certMemo k = k := by
  funext a
  simp [certMemo, List.getD_eq_getElem?_getD]

/-! ### The entries of `B_h` -/

theorem certFreqAux_spec {R : Type*} [CommRing R] (z : Fin d → R) (j : Fin d) (w : List (Fin d))
    (c : Fin d → ℕ) :
    (∏ b, z b ^ c b) * wordFourier z w j =
      ((certFreqAux j c w).map fun k => ∏ b, z b ^ k b).sum := by
  induction w generalizing c with
  | nil => simp [wordFourier, certFreqAux]
  | cons a w ih =>
      have hprod : (∏ b, z b ^ ((c + Pi.single a 1 : Fin d → ℕ) b)) = (∏ b, z b ^ c b) * z a := by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, Pi.single_apply]
        congr 1
        rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
        simp
      rw [certFreqAux, certMemo_eq, List.map_append, List.sum_append, ← ih, hprod, wordFourier]
      split_ifs <;> simp <;> ring

/-- The real coordinates of a torus point. -/
def certTorus (x : Fin d → ℝ) : Fin d → FrequencyCircle := fun a => ((x a : ℝ) : FrequencyCircle)

/-- The phase `k · x`. -/
def certDot (k : Fin d → ℕ) (x : Fin d → ℝ) : ℝ := ∑ a, (k a : ℝ) * x a

private theorem certFourier_coe (t : ℝ) :
    fourier 1 ((t : ℝ) : FrequencyCircle) = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]; congr 1; push_cast; ring

private theorem certProd_exp (k : Fin d → ℕ) (x : Fin d → ℝ) :
    (∏ b, (fourier 1 ((x b : ℝ) : FrequencyCircle) : ℂ) ^ k b) =
      Complex.exp (((2 * Real.pi * certDot k x : ℝ) : ℂ) * Complex.I) := by
  simp_rw [certFourier_coe, ← Complex.exp_nat_mul, ← Complex.exp_sum]
  congr 1
  simp only [certDot, Finset.mul_sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Paper: e:effective. Prefix counts compute the entries of `B_h` exactly. -/
theorem certEntry (σ : Substitution (Fin d)) (h : ℕ) (x : Fin d → ℝ) (i j : Fin d) :
    additiveFourierProduct σ h (certTorus x) i j =
      ((certFreqs σ h i j).map fun k =>
        Complex.exp (((2 * Real.pi * certDot k x : ℝ) : ℂ) * Complex.I)).sum := by
  have := certFreqAux_spec (fun b => (fourier 1 ((x b : ℝ) : FrequencyCircle) : ℂ)) j
    (iterateSubstitution σ h i) 0
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul] at this
  rw [additiveFourierProduct, fourierMatrix, certFreqs]
  simp only [certTorus]
  rw [this]
  simp_rw [certProd_exp]

/-! ### Squared norms as cosine sums -/

private theorem certList_re_sum {ι : Type*} (L : List ι) (f : ι → ℂ) :
    (L.map f).sum.re = (L.map fun k => (f k).re).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

private theorem certList_conj_sum {ι : Type*} (L : List ι) (f : ι → ℂ) :
    conj (L.map f).sum = (L.map fun k => conj (f k)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

private theorem certList_mul_sum {ι : Type*} (L : List ι) (f g : ι → ℂ) :
    (L.map f).sum * (L.map g).sum = (L.map fun k => (L.map fun k' => f k * g k').sum).sum := by
  rw [← List.sum_map_mul_right]
  congr 1; apply List.map_congr_left; intro k _
  rw [← List.sum_map_mul_left]

/-- Paper: e:effective. `|Σ_k e(φ_k)|² = Σ_{k,k'} cos (2π (φ_k - φ_{k'}))`. -/
theorem certNormSq_list {ι : Type*} (L : List ι) (φ : ι → ℝ) :
    ‖(L.map fun k => Complex.exp (((2 * Real.pi * φ k : ℝ) : ℂ) * Complex.I)).sum‖ ^ 2 =
      (L.map fun k => (L.map fun k' => Real.cos (2 * Real.pi * (φ k - φ k'))).sum).sum := by
  set s := (L.map fun k => Complex.exp (((2 * Real.pi * φ k : ℝ) : ℂ) * Complex.I)).sum
  have hs : ‖s‖ ^ 2 = (s * conj s).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hs, certList_conj_sum, certList_mul_sum, certList_re_sum]
  congr 1; apply List.map_congr_left; intro k _
  rw [certList_re_sum]
  congr 1; apply List.map_congr_left; intro k' _
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have : ((2 * Real.pi * φ k : ℝ) : ℂ) * Complex.I +
      conj (((2 * Real.pi * φ k' : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * (φ k - φ k') : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- Paper: e:effective. The squared Frobenius norm of `B_h` at a real point as a cosine sum. -/
theorem certSq_eq (σ : Substitution (Fin d)) (h : ℕ) (x : Fin d → ℝ) :
    (∑ i, ∑ j, ((certFreqs σ h i j).map fun k => ((certFreqs σ h i j).map fun k' =>
        Real.cos (2 * Real.pi * (certDot k x - certDot k' x))).sum).sum) =
      ∑ i, ∑ j, ‖additiveFourierProduct σ h (certTorus x) i j‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [certEntry, certNormSq_list]

/-- Paper: e:effective. The Frobenius norm of `B_h` at a real point. -/
theorem certFrob_eq (σ : Substitution (Fin d)) (h : ℕ) (x : Fin d → ℝ) :
    frobeniusNorm (additiveFourierProduct σ h (certTorus x)) =
      Real.sqrt (∑ i, ∑ j, ((certFreqs σ h i j).map fun k => ((certFreqs σ h i j).map fun k' =>
        Real.cos (2 * Real.pi * (certDot k x - certDot k' x))).sum).sum) := by
  rw [frobeniusNorm, certSq_eq]

/-! ### The Lipschitz bound -/

private theorem certList_norm_sub_le {ι : Type*} (L : List ι) (f g : ι → ℂ) :
    ‖(L.map f).sum - (L.map g).sum‖ ≤ (L.map fun k => ‖f k - g k‖).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      calc ‖f a + (L.map f).sum - (g a + (L.map g).sum)‖
          = ‖(f a - g a) + ((L.map f).sum - (L.map g).sum)‖ := by ring_nf
        _ ≤ ‖f a - g a‖ + ‖(L.map f).sum - (L.map g).sum‖ := norm_add_le _ _
        _ ≤ _ := by gcongr

private theorem certExp_sub_le (α β : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I)‖ ≤ |α - β| := by
  have e : Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I) =
      Complex.exp ((β : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := α - β)

private theorem certFrob_le_sum (D : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusNorm D ≤ ∑ i, ∑ j, ‖D i j‖ := by
  rw [frobeniusNorm, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc (∑ i, ∑ j, ‖D i j‖ ^ 2) ≤ ∑ i, (∑ j, ‖D i j‖) ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
    _ ≤ (∑ i, ∑ j, ‖D i j‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity

private theorem certFrob_le_add (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusNorm A ≤ frobeniusNorm B + ∑ i, ∑ j, ‖A i j - B i j‖ := by
  have h := frobeniusNorm_add_le B (A - B)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (certFrob_le_sum (A - B)))

/-- Paper: e:effective. `‖B_h‖_F` is Lipschitz with constant `2π Σ_{i,j} Σ_k |k|₁` in the
maximum coordinate metric. -/
theorem certFrob_lipschitz (σ : Substitution (Fin d)) (h : ℕ) (x y : Fin d → ℝ) (δ : ℝ)
    (hδ : ∀ a, |x a - y a| ≤ δ) :
    frobeniusNorm (additiveFourierProduct σ h (certTorus x)) ≤
      frobeniusNorm (additiveFourierProduct σ h (certTorus y)) +
        2 * Real.pi * certLipCount σ h * δ := by
  have hdot : ∀ k : Fin d → ℕ, |2 * Real.pi * certDot k x - 2 * Real.pi * certDot k y| ≤
      2 * Real.pi * ((∑ a, k a : ℕ) : ℝ) * δ := fun k => by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      mul_assoc (2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [certDot]; rw [← Finset.sum_sub_distrib]; push_cast
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← mul_sub, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hδ a) (by positivity)
  have h2 : ∀ i j, ‖additiveFourierProduct σ h (certTorus x) i j -
      additiveFourierProduct σ h (certTorus y) i j‖ ≤ 2 * Real.pi *
      (((certFreqs σ h i j).map fun k => ∑ a, k a).sum : ℕ) * δ := fun i j => by
    rw [certEntry, certEntry]
    refine (certList_norm_sub_le _ _ _).trans ?_
    refine (List.sum_le_sum fun k _ => (certExp_sub_le _ _).trans (hdot k)).trans (le_of_eq ?_)
    rw [Nat.cast_list_sum, List.map_map]
    induction (certFreqs σ h i j) with
    | nil => simp
    | cons a L ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢; rw [ih]; ring
  refine (certFrob_le_add _ _).trans (add_le_add le_rfl ((Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => h2 i j).trans (le_of_eq ?_)))
  rw [certLipCount]; push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]

end GelfondSarnak.Spectral
