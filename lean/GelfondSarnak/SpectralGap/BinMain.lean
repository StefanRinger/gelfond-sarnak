import GelfondSarnak.SpectralGap.BinCases
import GelfondSarnak.SpectralGap.BinPower
import GelfondSarnak.Spectral.BinaryPrimitiveMatrix
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Paper: e:binary-proof. All primitive binary substitutions outside the irreducible Pisot case

The trichotomy for the second eigenvalue, the passage to a power with Perron root above four, and
the final simultaneous product estimates on the torus and on every positive integral line.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators Matrix

/-- The incidence matrix of an iterate is the matrix power. -/
theorem bin_incidence_iterate (σ : Substitution (Fin 2)) (n : ℕ) :
    incidenceMatrix (iterateSubstitution σ n) = incidenceMatrix σ ^ n := by
  have hcount : ∀ (w : List (Fin 2)) (j : Fin 2),
      weightedWordLength (Pi.single j (1 : ℝ)) w = (w.count j : ℝ) := by
    intro w j
    rw [weightedWordLength_eq_count_sum]
    simp [Pi.single_apply]
  induction n with
  | zero =>
      ext i j
      by_cases hij : i = j <;> simp [incidenceMatrix, hij]
  | succ n ih =>
      ext i j
      rw [pow_succ', ← ih, Matrix.mul_apply]
      have h := weightedWordLength_substitute (Pi.single j (1 : ℝ)) (iterateSubstitution σ n) (σ i)
      rw [hcount, weightedWordLength_eq_count_sum] at h
      simp only [hcount] at h
      have h' : ((substitute (iterateSubstitution σ n) (σ i)).count j) =
          ∑ k, (σ i).count k * (iterateSubstitution σ n k).count j := by exact_mod_cast h
      exact h'

theorem bin_eigen_iterate (σ : Substitution (Fin 2)) (ρ : ℝ) (x : Fin 2 → ℝ)
    (hx : BinEigen σ ρ x) (n : ℕ) : BinEigen (iterateSubstitution σ n) (ρ ^ n) x := by
  unfold BinEigen
  rw [bin_incidence_iterate]
  induction n with
  | zero => simp
  | succ n ih =>
      obtain ⟨h0, h1⟩ := hx
      obtain ⟨g0, g1⟩ := ih
      simp only [pow_succ (incidenceMatrix σ), Matrix.mul_apply, Fin.sum_univ_two]
      push_cast at g0 g1 ⊢
      rw [pow_succ]
      constructor
      · linear_combination ((incidenceMatrix σ ^ n) 0 0 : ℝ) * h0 +
          ((incidenceMatrix σ ^ n) 0 1 : ℝ) * h1 + ρ * g0
      · linear_combination ((incidenceMatrix σ ^ n) 1 0 : ℝ) * h0 +
          ((incidenceMatrix σ ^ n) 1 1 : ℝ) * h1 + ρ * g1

theorem bin_eigen_iff (σ : Substitution (Fin 2)) (ρ : ℝ) (x : Fin 2 → ℝ) :
    (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ x = ρ • x ↔ BinEigen σ ρ x := by
  unfold BinEigen
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      exact h0
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      exact h1

theorem bin_primitive_iterate (σ : Substitution (Fin 2)) (hprim : IsPrimitive σ) (a : ℕ)
    (ha : 1 ≤ a) : IsPrimitive (iterateSubstitution σ a) := by
  obtain ⟨n, hn, hpos⟩ := hprim
  refine ⟨n, hn, ?_⟩
  rw [bin_incidence_iterate, ← pow_mul, mul_comm, pow_mul]
  set N := incidenceMatrix σ ^ n
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  clear ha
  induction m with
  | zero => simpa using hpos
  | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      have := Nat.mul_pos (ih i 0) (hpos 0 j)
      omega

/-- Trace and determinant from two independent eigenvectors. -/
theorem bin_trace_det_of_eigen (σ : Substitution (Fin 2)) (lam mu b x y : ℝ) (hb : b ≠ 0)
    (hxy : x ≠ y) (h1 : BinEigen σ lam ![b, x]) (h2 : BinEigen σ mu ![b, y]) :
    lam + mu = (incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1 ∧
    lam * mu = (incidenceMatrix σ 0 0 : ℝ) * incidenceMatrix σ 1 1 -
      incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0 := by
  unfold BinEigen at h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
  obtain ⟨p0, p1⟩ := h1
  obtain ⟨q0, q1⟩ := h2
  generalize (incidenceMatrix σ 0 0 : ℝ) = A at *
  generalize (incidenceMatrix σ 0 1 : ℝ) = B at *
  generalize (incidenceMatrix σ 1 0 : ℝ) = C at *
  generalize (incidenceMatrix σ 1 1 : ℝ) = D at *
  have hδ : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hB : B = (lam - mu) * b / (x - y) := by rw [eq_div_iff hδ]; linarith
  have hD : D = (lam * x - mu * y) / (x - y) := by rw [eq_div_iff hδ]; linarith
  have hA : A = lam - (lam - mu) * x / (x - y) := by
    apply mul_right_cancel₀ hb
    rw [hB] at p0
    field_simp at p0 ⊢
    linarith
  have hC : C = (lam * x - (lam * x - mu * y) / (x - y) * x) / b := by
    rw [eq_div_iff hb, ← hD]; linarith
  rw [hA, hB, hC, hD]
  constructor
  · field_simp; ring
  · field_simp; ring

/-- The second real eigenvalue of a primitive binary matrix. -/
theorem bin_second_eigenvalue (σ : Substitution (Fin 2)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hP : IsPositivePerronValue σ θ) :
    ∃ β : ℝ, θ + β = (incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1 ∧
      θ * β = (incidenceMatrix σ 0 0 : ℝ) * incidenceMatrix σ 1 1 -
        incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0 ∧ |β| < θ := by
  obtain ⟨hb, hc, ht⟩ := primitive_binary_matrix_entries (incidenceMatrix σ) hprim
  obtain ⟨hla, hld⟩ := bin_perron_gt_diag σ θ hP hb hc
  obtain ⟨_, v, hv, he⟩ := hP
  obtain ⟨h0, h1⟩ := (bin_eigen_iff σ θ v).mp he
  have ht' : (0 : ℝ) < (incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1 := by
    exact_mod_cast ht
  have ha0 : (0 : ℝ) ≤ incidenceMatrix σ 0 0 := Nat.cast_nonneg _
  refine ⟨(incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1 - θ, by ring, ?_, ?_⟩
  · have hvv : v 0 * v 1 ≠ 0 := (mul_pos (hv 0) (hv 1)).ne'
    apply mul_right_cancel₀ hvv
    linear_combination (θ * v 1 - incidenceMatrix σ 1 1 * v 1) * h0 +
      (incidenceMatrix σ 0 1 : ℝ) * v 1 * h1
  · rw [abs_lt]; constructor <;> linarith

/-- Paper: e:binary-proof. Outside the irreducible Pisot case the second eigenvalue vanishes or
has modulus at least one. -/
theorem bin_trichotomy (σ : Substitution (Fin 2)) (θ β : ℝ)
    (htr : θ + β = (incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1)
    (hdet : θ * β = (incidenceMatrix σ 0 0 : ℝ) * incidenceMatrix σ 1 1 -
      incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0)
    (hnot : ¬ (IrreducibleIncidence σ ∧ PisotIncidence σ θ)) : β = 0 ∨ 1 ≤ |β| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hβ0, hβ1⟩ := hcon
  apply hnot
  constructor
  · unfold IrreducibleIncidence
    have hdeg : (rationalIncidence σ).charpoly.natDegree = 2 := by
      rw [Matrix.charpoly_natDegree_eq_dim]; simp
    rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three
      (Matrix.charpoly_monic _) (by omega) (by omega)]
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have hx := (Polynomial.mem_roots'.mp hx).2
    rw [Matrix.charpoly_fin_two] at hx
    simp only [Polynomial.IsRoot, Matrix.trace_fin_two, Matrix.det_fin_two, rationalIncidence,
      Matrix.map_apply, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx
    obtain ⟨L, hL⟩ := bin_rational_root x
      ((incidenceMatrix σ 0 0 : ℤ) + incidenceMatrix σ 1 1)
      ((incidenceMatrix σ 0 0 : ℤ) * incidenceMatrix σ 1 1 -
        incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0) (by push_cast; linarith)
    rw [← hL] at hx
    have hxR : (L : ℝ) ^ 2 - ((incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1) * L +
        ((incidenceMatrix σ 0 0 : ℝ) * incidenceMatrix σ 1 1 -
          incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0) = 0 := by exact_mod_cast hx
    have hf : ((L : ℝ) - θ) * (L - β) = 0 := by
      linear_combination hxR - (L : ℝ) * htr + hdet
    have hint : ∃ e : ℤ, (e : ℝ) = β := by
      rcases mul_eq_zero.mp hf with h | h
      · refine ⟨(incidenceMatrix σ 0 0 : ℤ) + incidenceMatrix σ 1 1 - L, ?_⟩
        push_cast; linarith
      · exact ⟨L, by linarith⟩
    obtain ⟨e, he⟩ := hint
    rw [← he] at hβ0 hβ1
    have h1 : |e| < 1 := by exact_mod_cast hβ1
    have h2 : e = 0 := Int.abs_lt_one_iff.mp h1
    exact hβ0 (by rw [h2]; simp)
  · intro α hα hne
    unfold incidenceRoots at hα
    rw [Multiset.mem_toFinset] at hα
    have hx := (Polynomial.mem_roots'.mp hα).2
    rw [Matrix.charpoly_fin_two] at hx
    simp only [Polynomial.IsRoot, Matrix.trace_fin_two, Matrix.det_fin_two, complexIncidence,
      Matrix.map_apply, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hx
    have ht : ((θ : ℂ) + β) = (incidenceMatrix σ 0 0 : ℂ) + incidenceMatrix σ 1 1 := by
      exact_mod_cast htr
    have hd : ((θ : ℂ) * β) = (incidenceMatrix σ 0 0 : ℂ) * incidenceMatrix σ 1 1 -
        incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0 := by exact_mod_cast hdet
    have hf : (α - θ) * (α - β) = 0 := by linear_combination hx - α * ht + hd
    have h1 := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hne)
    rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs]
    exact hβ1

/-- A power with Perron root above four and a normalized second eigenvalue. -/
theorem bin_exists_power (θ β : ℝ) (hθ : 1 < θ) (h : β = 0 ∨ 1 ≤ |β|) :
    ∃ a : ℕ, 1 ≤ a ∧ 4 < θ ^ a ∧ (3 ≤ |β ^ a| ∨ β ^ a = 1 ∨ β ^ a = 0) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hθ).eventually_gt_atTop 4)
  rcases h with h | h
  · exact ⟨N + 1, by omega, hN _ (by omega), Or.inr (Or.inr (by rw [h]; simp))⟩
  · rcases h.lt_or_eq with h1 | h1
    · obtain ⟨N', hN'⟩ := Filter.eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually_ge_atTop 3)
      refine ⟨N + N' + 1, by omega, hN _ (by omega), Or.inl ?_⟩
      rw [abs_pow]; exact hN' _ (by omega)
    · refine ⟨2 * (N + 1), by omega, hN _ (by omega), Or.inr (Or.inl ?_)⟩
      rw [pow_mul, ← sq_abs, ← h1]; simp

/-- Eigenvalue data of a power. -/
theorem bin_data_power (σ : Substitution (Fin 2)) (θ β : ℝ) (hprim : IsPrimitive σ)
    (hP : IsPositivePerronValue σ θ)
    (htr : θ + β = (incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1)
    (hdet : θ * β = (incidenceMatrix σ 0 0 : ℝ) * incidenceMatrix σ 1 1 -
      incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0) (hβ : |β| < θ)
    (a : ℕ) (ha : 1 ≤ a) (h4 : 4 < θ ^ a) :
    BinData (iterateSubstitution σ a) (θ ^ a) (β ^ a) := by
  obtain ⟨hb, hc, _⟩ := primitive_binary_matrix_entries (incidenceMatrix σ) hprim
  obtain ⟨hb', hc', _⟩ := primitive_binary_matrix_entries (incidenceMatrix (iterateSubstitution σ a))
    (bin_primitive_iterate σ hprim a ha)
  have hb0 : (incidenceMatrix σ 0 1 : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hlb : θ ≠ β := by have := le_abs_self β; intro he; linarith
  obtain ⟨t1, t2⟩ := bin_trace_det_of_eigen (iterateSubstitution σ a) (θ ^ a) (β ^ a) _ _ _ hb0
    (by intro he; exact hlb (by linarith))
    (bin_eigen_iterate σ θ _ (bin_eigen_pair σ θ β htr hdet) a)
    (bin_eigen_iterate σ β _ (bin_eigen_pair σ β θ (by linarith) (by linarith)) a)
  refine ⟨?_, hb', hc', t1, t2, h4, ?_⟩
  · obtain ⟨hθ, v, hv, he⟩ := hP
    exact ⟨by linarith, v, hv, (bin_eigen_iff _ _ _).mpr
      (bin_eigen_iterate σ θ v ((bin_eigen_iff _ _ _).mp he) a)⟩
  · rw [abs_pow]; exact pow_lt_pow_left₀ hβ (abs_nonneg _) (by omega)

/-- The interval `[0, n)` of the full torus estimate. -/
theorem bin_torusProducts_of_base (σ : Substitution (Fin 2)) (θ : ℝ)
    (h : BaseSubproducts (letterTorusHaar 2) id σ θ) : TorusProducts σ θ := by
  obtain ⟨C, c, a, ω, hC, hc, _, _, hlt, h⟩ := h
  refine ⟨C, c, a + ω, hC, hc, hlt, fun n hn => ?_⟩
  obtain ⟨E, hEm, hEμ, hE⟩ := h n hn
  refine ⟨E, hEm, hEμ, fun z hz => ?_⟩
  have := hE z hz 0 n (by omega)
  refine this.trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add, add_mul]

/-- Paper: e:binary-proof. Every primitive binary substitution outside the irreducible Pisot
case satisfies the exponential large-deviation estimate on the full torus and the simultaneous
subproduct estimate on every positive integral output line. -/
theorem binary_nonPisot_products (σ : Substitution (Fin 2)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ)
    (hnot : ¬ (IrreducibleIncidence σ ∧ PisotIncidence σ θ)) :
    TorusProducts σ θ ∧ ∀ u : Fin 2 → ℕ, (∀ i, 0 < u i) → LineSubproducts σ θ u := by
  obtain ⟨β, htr, hdet, hβ⟩ := bin_second_eigenvalue σ θ hprim hθ
  obtain ⟨a, ha, h4, hcase⟩ := bin_exists_power θ β hθ.1 (bin_trichotomy σ θ β htr hdet hnot)
  have hdata := bin_data_power σ θ β hprim hθ htr hdet hβ a ha h4
  refine ⟨?_, fun u hu => ?_⟩
  · exact bin_torusProducts_of_base σ θ
      (bin_power_reduction σ θ a ha (bin_torus_case _ _ _ hdata hcase))
  · exact bin_power_reduction σ θ a ha (bin_line_case _ _ _ hdata hcase u hu)

end GelfondSarnak.Spectral
