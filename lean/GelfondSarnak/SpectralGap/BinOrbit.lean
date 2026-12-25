import GelfondSarnak.SpectralGap.Interface
import GelfondSarnak.SpectralGap.BinDeviation
import GelfondSarnak.SpectralGap.BinMatrixStep
import GelfondSarnak.SpectralGap.BinMajorant
import GelfondSarnak.Spectral.BinaryDeterminantVertices

/-!
# Simultaneous subproducts on an arbitrary base

Paper: e:binary-scalar-products and e:binary-matrix-products. A determinant majorant, lacunary
nonresonant frequencies and nonvanishing small divisor frequencies give simultaneous bounds for
all matrix subproducts outside one exponentially small set.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- Simultaneous subproduct bounds on a base `π : X → 𝕋²`. -/
def BaseSubproducts {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (π : X → Fin 2 → FrequencyCircle) (σ : Substitution (Fin 2)) (θ : ℝ) : Prop :=
  ∃ C c a ω : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ a ∧ 0 < ω ∧ a + ω < Real.log θ / 2 ∧
    ∀ K : ℕ, 1 ≤ K → ∃ E : Set X, MeasurableSet E ∧
      μ E ≤ ENNReal.ofReal (C * Real.exp (-c * K)) ∧
      ∀ x ∉ E, ∀ i m : ℕ, i + m ≤ K →
        frobeniusNorm (additiveFourierProduct σ m ((incidenceTorusAction σ)^[i] (π x))) ≤
          C * Real.exp (a * K) * Real.exp (ω * m)

/-- The integral incidence matrix. -/
def binInt (σ : Substitution (Fin 2)) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => (incidenceMatrix σ i j : ℤ)

theorem bin_phase_action (σ : Substitution (Fin 2)) (k : Fin 2 → ℤ)
    (z : Fin 2 → FrequencyCircle) :
    torusPhase k (incidenceTorusAction σ z) =
      torusPhase (integerFrequencyPullback (binInt σ) k) z := by
  rw [← integerTorusHom_incidence]
  exact torusPhase_integerTorusHom _ _ _

theorem bin_phase_action_iterate (σ : Substitution (Fin 2)) (j : ℕ) :
    ∀ (k : Fin 2 → ℤ) (z : Fin 2 → FrequencyCircle),
    torusPhase k ((incidenceTorusAction σ)^[j] z) =
      torusPhase ((integerFrequencyPullback (binInt σ))^[j] k) z := by
  induction j with
  | zero => intro k z; rfl
  | succ j ih =>
      intro k z
      rw [Function.iterate_succ_apply', bin_phase_action, ih, Function.iterate_succ_apply]

theorem bin_phase_single (a : Fin 2) (z : Fin 2 → FrequencyCircle) :
    torusPhase (Pi.single a (1 : ℤ)) z = fourier 1 (z a) := by
  fin_cases a <;> simp [torusPhase, Fin.prod_univ_two]

/-- The one-step Fourier matrix is uniformly bounded. -/
theorem bin_exists_bound (σ : Substitution (Fin 2)) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ z, frobeniusNorm (additiveFourierProduct σ n z) ≤ A := by
  have hcont : Continuous (fun z => frobeniusNorm (additiveFourierProduct σ n z)) := by
    unfold frobeniusNorm
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _ =>
      continuous_finsetSum _ (fun j _ => ?_)))
    exact ((continuous_wordFourier (fun (z : Fin 2 → FrequencyCircle) a => fourier 1 (z a))
      (fun a => (fourier 1).continuous.comp (continuous_apply a)) _ j).norm.pow 2)
  obtain ⟨A, hA⟩ := (isCompact_range hcont).bddAbove
  exact ⟨max A 1, le_max_right _ _, fun z => (hA ⟨z, rfl⟩).trans (le_max_left _ _)⟩

theorem bin_exists_det_bound (σ : Substitution (Fin 2)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ z, ‖binaryTorusDeterminant σ z‖ ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_range (binaryTorusDeterminant σ).continuous.norm).bddAbove
  exact ⟨max A 1, le_max_right _ _, fun z => (hA ⟨z, rfl⟩).trans (le_max_left _ _)⟩

theorem bin_det_eq (σ : Substitution (Fin 2)) (z : Fin 2 → FrequencyCircle) :
    (additiveFourierProduct σ 1 z).det = binaryTorusDeterminant σ z := by
  rw [binaryTorusDeterminant_apply]
  simp only [additiveFourierProduct, iterateSubstitution_one]

/-- Paper: e:binary-scalar-products and e:binary-matrix-products on an arbitrary base. -/
theorem bin_base_subproducts {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {Γ : Type*} [AddCommGroup Γ] (B : BinCharacterBase μ Γ)
    (σ : Substitution (Fin 2)) (θ : ℝ) (hθ : 1 < θ)
    (π : X → Fin 2 → FrequencyCircle) (φ : (Fin 2 → ℤ) → Γ)
    (hπ : ∀ k x, torusPhase k (π x) = B.char (φ k) x)
    (N : (Fin 2 → ℤ) → Prop) (Z : Set (Fin 2 → FrequencyCircle)) (J : ℕ)
    (hmaj : BinMajorant (binaryTorusDeterminant σ) N Z (Real.log θ / 2))
    (hZ : ∀ j, J ≤ j → ∀ x, (incidenceTorusAction σ)^[j] (π x) ∈ Z)
    (hlac : ∀ k, ¬ N k → EventuallyLacunary
      (fun j => φ ((integerFrequencyPullback (binInt σ))^[j] k)))
    (hsmall : ∀ j, φ ((integerFrequencyPullback (binInt σ))^[j] (Pi.single 0 1)) ≠ 0) :
    BaseSubproducts μ π σ θ := by
  classical
  obtain ⟨γ₀, b, S, c, hγ₀, hD, hres⟩ := hmaj
  have hg : 0 < Real.log θ / 2 := by have := Real.log_pos hθ; linarith
  set g := Real.log θ / 2 with hgdef
  let γ := min γ₀ (g / 2)
  have hγ : 0 < γ := lt_min hγ₀ (by linarith)
  let ω := g - γ
  have hω : 0 < ω := by have : γ ≤ g / 2 := min_le_right _ _; simp only [ω]; linarith
  have hωγ : g - γ₀ ≤ ω := by have : γ ≤ γ₀ := min_le_left _ _; simp only [ω]; linarith
  let η := γ / 10
  have hη : 0 < η := by positivity
  let P := S.filter (fun k => ¬ N k)
  obtain ⟨J₁, hdev⟩ := B.lacunary_simultaneous P c
    (fun k j => φ ((integerFrequencyPullback (binInt σ))^[j] k))
    (fun k hk => hlac k (Finset.mem_filter.mp hk).2)
  obtain ⟨C₁, κ₁, hC₁, hκ₁, hE₁⟩ := hdev η hη
  obtain ⟨C₂, κ₂, hC₂, hκ₂, hE₂⟩ := B.small_divisors _ hsmall η hη
  obtain ⟨A, hA, hAb⟩ := bin_exists_bound σ 1
  obtain ⟨A', hA', hAb'⟩ := bin_exists_det_bound σ
  obtain ⟨C₃, hC₃, hsq⟩ := bin_sq_le_exp η hη
  let J₂ := max J J₁
  let Pc := A' ^ J₂
  have hPc : 1 ≤ Pc := one_le_pow₀ hA'
  let C := (C₁ + C₂) + 60 * A * C₃ * Pc
  refine ⟨C, min κ₁ κ₂, 5 * η, ω, by positivity, lt_min hκ₁ hκ₂, by positivity, hω, ?_, ?_⟩
  · simp only [ω, η]; linarith
  intro K hK
  obtain ⟨E₁, hE₁m, hE₁μ, hE₁⟩ := hE₁ K
  obtain ⟨E₂, hE₂m, hE₂μ, hE₂⟩ := hE₂ K
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine ⟨E₁ ∪ E₂, hE₁m.union hE₂m, ?_, ?_⟩
  · rw [← ofReal_measureReal (μ := μ) (s := E₁ ∪ E₂)]
    apply ENNReal.ofReal_le_ofReal
    refine (measureReal_union_le _ _).trans ?_
    have e1 : Real.exp (-κ₁ * K) ≤ Real.exp (-min κ₁ κ₂ * K) := by
      apply Real.exp_le_exp.mpr
      have := min_le_left κ₁ κ₂
      nlinarith
    have e2 : Real.exp (-κ₂ * K) ≤ Real.exp (-min κ₁ κ₂ * K) := by
      apply Real.exp_le_exp.mpr
      have := min_le_right κ₁ κ₂
      nlinarith
    calc _ ≤ C₁ * Real.exp (-min κ₁ κ₂ * K) + C₂ * Real.exp (-min κ₁ κ₂ * K) :=
          add_le_add (hE₁μ.trans (by gcongr)) (hE₂μ.trans (by gcongr))
      _ = (C₁ + C₂) * Real.exp (-min κ₁ κ₂ * K) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have : 0 ≤ 60 * A * C₃ * Pc := by positivity
        simp only [C]; linarith
  · intro x hx i m him
    rw [Set.mem_union, not_or] at hx
    let z : ℕ → Fin 2 → FrequencyCircle := fun j => (incidenceTorusAction σ)^[j] (π x)
    have hzadd : ∀ i j, (incidenceTorusAction σ)^[j] (z i) = z (i + j) := by
      intro i j
      simp only [z]
      rw [add_comm, Function.iterate_add_apply]
    -- one step bound at high levels
    have hhigh : ∀ j, J₂ ≤ j → ‖binaryTorusDeterminant σ (z j)‖ ≤
        Real.exp (ω + ∑ k ∈ P, B.term (c k)
          (φ ((integerFrequencyPullback (binInt σ))^[j] k)) x) := by
      intro j hj
      refine (hD (z j)).trans (Real.exp_le_exp.mpr ?_)
      have h1 := hres (z j) (hZ j ((le_max_left _ _).trans hj) x)
      have h2 : ∑ k ∈ S, (c k * torusPhase k (z j)).re =
          ∑ k ∈ S, (if N k then (c k * torusPhase k (z j)).re else 0) +
            ∑ k ∈ P, (c k * torusPhase k (z j)).re := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : N k <;> simp [hk]
      have h3 : ∑ k ∈ P, (c k * torusPhase k (z j)).re = ∑ k ∈ P, B.term (c k)
          (φ ((integerFrequencyPullback (binInt σ))^[j] k)) x := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [z]
        rw [bin_phase_action_iterate, hπ]
        rfl
      rw [h2, h3]
      linarith
    have hsc : ∀ j ≤ m, ∏ l ∈ Finset.range j,
        ‖(additiveFourierProduct σ 1 ((incidenceTorusAction σ)^[l] (z i))).det‖ ≤
          (Pc * Real.exp (η * K)) * Real.exp (ω * j) := by
      intro j hj
      simp only [bin_det_eq, hzadd]
      have hlow : ∀ s, s ≤ J₂ → ∏ l ∈ Finset.range s, ‖binaryTorusDeterminant σ (z (i + l))‖ ≤
          Pc := by
        intro s hs
        calc _ ≤ ∏ _l ∈ Finset.range s, A' :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hAb' _)
          _ = A' ^ s := by simp
          _ ≤ _ := pow_le_pow_right₀ hA' hs
      have hexp1 : 1 ≤ Real.exp (η * K) := Real.one_le_exp (by positivity)
      by_cases hij : i + j ≤ J₂
      · have hexp2 : 1 ≤ Real.exp (ω * j) := Real.one_le_exp (by positivity)
        calc _ ≤ Pc := hlow j (by omega)
          _ = Pc * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      · obtain ⟨s, r, hsr, hs, hr⟩ : ∃ s r, j = s + r ∧ s ≤ J₂ ∧ J₂ ≤ i + s :=
          ⟨J₂ - i, j - (J₂ - i), by omega, by omega, by omega⟩
        rw [hsr, Finset.prod_range_add]
        have hsecond : ∏ l ∈ Finset.range r, ‖binaryTorusDeterminant σ (z (i + (s + l)))‖ ≤
            Real.exp (η * K) * Real.exp (ω * (s + r : ℕ)) := by
          calc _ ≤ ∏ l ∈ Finset.range r, Real.exp (ω + ∑ k ∈ P, B.term (c k)
                  (φ ((integerFrequencyPullback (binInt σ))^[i + s + l] k)) x) := by
                apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                intro l _
                rw [← add_assoc]
                exact hhigh _ (by omega)
            _ = Real.exp (r * ω + ∑ k ∈ P, ∑ l ∈ Finset.range r, B.term (c k)
                  (φ ((integerFrequencyPullback (binInt σ))^[i + s + l] k)) x) := by
                rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_comm]
                simp
            _ ≤ Real.exp (η * K + ω * (s + r : ℕ)) := by
                apply Real.exp_le_exp.mpr
                have h1 := hE₁ x hx.1 (i + s) r ((le_max_right _ _).trans hr) (by omega)
                have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
                push_cast
                nlinarith
            _ = _ := Real.exp_add _ _
        calc _ ≤ Pc * (Real.exp (η * K) * Real.exp (ω * (s + r : ℕ))) :=
              mul_le_mul (hlow s hs) hsecond
                (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
          _ = _ := by ring
    have hdiv : ∀ j ≤ m, Real.exp (-η * K) ≤
        ‖binSection ((incidenceTorusAction σ)^[j] (z i)) 0‖ := by
      intro j hj
      rw [hzadd]
      have h := hE₂ x hx.2 (i + j) (by omega)
      unfold binSection
      rw [← bin_phase_single, show z (i + j) = (incidenceTorusAction σ)^[i + j] (π x) from rfl,
        bin_phase_action_iterate, hπ]
      exact h
    have hfin := bin_matrix_product_bound σ A hA hAb (z i) m (Real.exp (-η * K))
      (Pc * Real.exp (η * K)) ω (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (by nlinarith)) (one_le_mul_of_one_le_of_one_le hPc
        (Real.one_le_exp (by positivity))) hω.le hdiv hsc
    refine hfin.trans ?_
    have h1 : (m : ℝ) + 1 ≤ C₃ * Real.exp (η * K) := by
      refine le_trans ?_ (hsq K)
      have : (m : ℝ) ≤ K := by exact_mod_cast (by omega : m ≤ K)
      nlinarith
    have h2 : 1 / Real.exp (-η * K) = Real.exp (η * K) := by
      rw [one_div, ← Real.exp_neg]; ring_nf
    rw [h2]
    calc 60 * A * (m + 1) * (Pc * Real.exp (η * K)) * Real.exp (η * K) ^ 3 * Real.exp (ω * m)
        ≤ 60 * A * (C₃ * Real.exp (η * K)) * (Pc * Real.exp (η * K)) * Real.exp (η * K) ^ 3 *
          Real.exp (ω * m) := by gcongr
      _ = 60 * A * C₃ * Pc * Real.exp (η * K) ^ 5 * Real.exp (ω * m) := by ring
      _ = 60 * A * C₃ * Pc * Real.exp (5 * η * K) * Real.exp (ω * m) := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := by
        have : 60 * A * C₃ * Pc ≤ C := by simp only [C]; linarith
        gcongr

end GelfondSarnak.Spectral
