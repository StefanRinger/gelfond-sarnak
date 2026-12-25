import GelfondSarnak.Effective.GapRows
import GelfondSarnak.Effective.GapFibre

/-!
# Effective savings: two letters with a rational Perron direction

Paper: e:effective. If an integral row annihilates the Perron column of a substitution on two
letters, then the Perron column is a multiple of a positive integral column `V`, both eigenvalues
`θ` and `β` are integers, and the rows which annihilate `V` are left eigenvectors for `β`. For
`β = ±1` there is a second integral eigencolumn `W`, on which all iterated images have bounded
weight.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix

/-- The integral pairing with a column on two letters. -/
def effGapPair (V : Fin 2 → ℕ) (k : Fin 2 → ℤ) : ℤ := k 0 * V 0 + k 1 * V 1

theorem effGap_step_two (σ : Substitution (Fin 2)) (k : Fin 2 → ℤ) (j : Fin 2) :
    effStep σ k j = k 0 * incidenceMatrix σ 0 j + k 1 * incidenceMatrix σ 1 j := by
  rw [effGap_step]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, effGapInt]

/-- A positive column annihilated by a nonzero integral row is proportional to a positive integral
column. -/
theorem effGap_integral_direction (v : Fin 2 → ℝ) (hv : ∀ i, 0 < v i) (k : Fin 2 → ℤ)
    (hk : k ≠ 0) (h0 : ∑ i, (k i : ℝ) * v i = 0) :
    ∃ V : Fin 2 → ℕ, (∀ i, 0 < V i) ∧ (V 0 : ℝ) * v 1 = V 1 * v 0 := by
  rw [Fin.sum_univ_two] at h0
  have hv0 := hv 0
  have hv1 := hv 1
  have h00 : k 0 ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_mul, zero_add] at h0
    have h1 : k 1 = 0 := by exact_mod_cast (mul_eq_zero.mp h0).resolve_right hv1.ne'
    exact hk (by funext i; fin_cases i <;> assumption)
  have h11 : k 1 ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_mul, add_zero] at h0
    exact h00 (by exact_mod_cast (mul_eq_zero.mp h0).resolve_right hv0.ne')
  refine ⟨![(k 1).natAbs, (k 0).natAbs], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Int.natAbs_pos.mpr h11
    · exact Int.natAbs_pos.mpr h00
  · have h1 : (k 1 : ℝ) * v 1 = -(k 0 * v 0) := by linarith
    have h2 := congrArg abs h1
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hv0, abs_of_pos hv1] at h2
    simpa [Nat.cast_natAbs] using h2

/-- Paper: e:effective. The integral eigendata in the presence of an integral row which
annihilates the Perron column. -/
theorem effGap_binary_data (σ : Substitution (Fin 2)) (θ : ℝ) (hθ : 1 < θ) (v : Fin 2 → ℝ)
    (hv : ∀ i, 0 < v i) (hev : ampRealIncidence σ *ᵥ v = θ • v) (k₀ : Fin 2 → ℤ) (hk₀ : k₀ ≠ 0)
    (h0 : ∑ i, (k₀ i : ℝ) * v i = 0) :
    ∃ (V : Fin 2 → ℕ) (β : ℤ), (∀ i, 0 < V i) ∧
      (∀ k : Fin 2 → ℤ, ∑ i, (k i : ℝ) * v i = 0 ↔ effGapPair V k = 0) ∧
      (∀ k, effGapPair V k = 0 → ∀ i, effStep σ k i = β * k i) ∧
      (|β| = 1 → ∃ (W : Fin 2 → ℤ) (w : ℤ), (V 0 : ℤ) * W 1 - W 0 * V 1 ≠ 0 ∧ 0 ≤ w ∧
        ∀ h a, |((iterateSubstitution σ h a).map W).sum| ≤ w) := by
  obtain ⟨V, hV, hVv⟩ := effGap_integral_direction v hv k₀ hk₀ h0
  have hv0 := hv 0
  have hv1 := hv 1
  have hV0 : (0 : ℝ) < V 0 := by exact_mod_cast hV 0
  have hV1 : (0 : ℝ) < V 1 := by exact_mod_cast hV 1
  have hV0' : (0 : ℤ) < V 0 := by exact_mod_cast hV 0
  have hV1' : (0 : ℤ) < V 1 := by exact_mod_cast hV 1
  have e0 := congrFun hev 0
  have e1 := congrFun hev 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    ampRealIncidence, Matrix.map_apply] at e0 e1
  -- the eigenvalue equation on `V`
  have g0 : (incidenceMatrix σ 0 0 : ℝ) * V 0 + incidenceMatrix σ 0 1 * V 1 = θ * V 0 := by
    have : ((incidenceMatrix σ 0 0 : ℝ) * V 0 + incidenceMatrix σ 0 1 * V 1 - θ * V 0) *
        v 0 = 0 := by
      linear_combination (V 0 : ℝ) * e0 - (incidenceMatrix σ 0 1 : ℝ) * hVv
    linarith [(mul_eq_zero.mp this).resolve_right hv0.ne']
  have g1 : (incidenceMatrix σ 1 0 : ℝ) * V 0 + incidenceMatrix σ 1 1 * V 1 = θ * V 1 := by
    have : ((incidenceMatrix σ 1 0 : ℝ) * V 0 + incidenceMatrix σ 1 1 * V 1 - θ * V 1) *
        v 1 = 0 := by
      linear_combination (V 1 : ℝ) * e1 + (incidenceMatrix σ 1 0 : ℝ) * hVv
    linarith [(mul_eq_zero.mp this).resolve_right hv1.ne']
  -- the Perron value is an integer
  obtain ⟨L, hL⟩ : ∃ L : ℤ, (L : ℝ) = θ := by
    let q : ℚ := ((incidenceMatrix σ 0 0 : ℚ) * V 0 + incidenceMatrix σ 0 1 * V 1) / V 0
    have hq : (q : ℝ) = θ := by
      simp only [q]; push_cast
      rw [div_eq_iff hV0.ne', g0]
    have hroot : q ^ 2 - (((incidenceMatrix σ 0 0 : ℤ) + incidenceMatrix σ 1 1 : ℤ) : ℚ) * q +
        (((incidenceMatrix σ 0 0 : ℤ) * incidenceMatrix σ 1 1 -
          incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0 : ℤ) : ℚ) = 0 := by
      have : ((q ^ 2 - (((incidenceMatrix σ 0 0 : ℤ) + incidenceMatrix σ 1 1 : ℤ) : ℚ) * q +
        (((incidenceMatrix σ 0 0 : ℤ) * incidenceMatrix σ 1 1 -
          incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0 : ℤ) : ℚ) : ℚ) : ℝ) = 0 := by
        push_cast
        rw [hq]
        have h2 : (θ ^ 2 - ((incidenceMatrix σ 0 0 : ℝ) + incidenceMatrix σ 1 1) * θ +
          ((incidenceMatrix σ 0 0 : ℝ) * incidenceMatrix σ 1 1 -
            incidenceMatrix σ 0 1 * incidenceMatrix σ 1 0)) * (V 0 * V 1) = 0 := by
          linear_combination (-(θ - incidenceMatrix σ 1 1) * V 1) * g0 -
            ((incidenceMatrix σ 0 1 : ℝ) * V 1) * g1
        exact (mul_eq_zero.mp h2).resolve_right (mul_pos hV0 hV1).ne'
      exact_mod_cast this
    obtain ⟨L, hL⟩ := bin_rational_root q _ _ hroot
    exact ⟨L, by rw [← hq, ← hL]; push_cast; rfl⟩
  have hL1 : 1 < L := by exact_mod_cast hL ▸ hθ
  rw [← hL] at g0 g1
  set a : ℤ := (incidenceMatrix σ 0 0 : ℤ) with ha
  set b : ℤ := (incidenceMatrix σ 0 1 : ℤ) with hb
  set c : ℤ := (incidenceMatrix σ 1 0 : ℤ) with hc
  set d : ℤ := (incidenceMatrix σ 1 1 : ℤ) with hd
  have f0 : a * V 0 + b * V 1 = L * V 0 := by exact_mod_cast g0
  have f1 : c * V 0 + d * V 1 = L * V 1 := by exact_mod_cast g1
  refine ⟨V, a + d - L, hV, ?_, ?_, ?_⟩
  · intro k
    rw [Fin.sum_univ_two, effGapPair]
    have h1 : ((k 0 : ℝ) * v 0 + k 1 * v 1) * V 0 = (k 0 * V 0 + k 1 * V 1 : ℝ) * v 0 := by
      linear_combination (k 1 : ℝ) * hVv
    constructor
    · intro h
      rw [h, zero_mul] at h1
      exact_mod_cast (mul_eq_zero.mp h1.symm).resolve_right hv0.ne'
    · intro h
      have h' : (k 0 * V 0 + k 1 * V 1 : ℝ) = 0 := by exact_mod_cast h
      rw [h', zero_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_right hV0.ne'
  · intro k hk i
    rw [effGapPair] at hk
    rw [effGap_step_two]
    fin_cases i
    · change k 0 * a + k 1 * c = (a + d - L) * k 0
      have : (k 0 * a + k 1 * c - (a + d - L) * k 0) * (V 0 * V 1) = 0 := by
        linear_combination (c * V 0) * hk - (k 0 * V 0) * f1
      linarith [(mul_eq_zero.mp this).resolve_right (mul_pos hV0' hV1').ne']
    · change k 0 * b + k 1 * d = (a + d - L) * k 1
      have : (k 0 * b + k 1 * d - (a + d - L) * k 1) * (V 0 * V 1) = 0 := by
        linear_combination (b * V 1) * hk - (k 1 * V 1) * f0
      linarith [(mul_eq_zero.mp this).resolve_right (mul_pos hV0' hV1').ne']
  · intro hβ
    set β := a + d - L with hβdef
    refine ⟨![b, β - a], |b| + |β - a|, ?_, by positivity, ?_⟩
    · change (V 0 : ℤ) * (β - a) - b * V 1 ≠ 0
      have h1 : (V 0 : ℤ) * (β - a) - b * V 1 = V 0 * (β - L) := by linear_combination -f0
      rw [h1]
      refine mul_ne_zero hV0'.ne' (fun h => ?_)
      have := le_abs_self β
      omega
    · have hdet : L * β = a * d - b * c := by
        have : (L * β - (a * d - b * c)) * (V 0 * V 1) = 0 := by
          rw [hβdef]
          linear_combination ((L - d) * V 1) * f0 + (b * V 1) * f1
        linarith [(mul_eq_zero.mp this).resolve_right (mul_pos hV0' hV1').ne']
      have hW : (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ
          (fun i => ((![b, β - a] i : ℤ) : ℝ)) = (β : ℝ) • fun i => ((![b, β - a] i : ℤ) : ℝ) := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        fin_cases i
        · change (incidenceMatrix σ 0 0 : ℝ) * (b : ℤ) + incidenceMatrix σ 0 1 * ((β - a : ℤ) : ℝ) =
            β * (b : ℤ)
          have : a * b + b * (β - a) = β * b := by ring
          exact_mod_cast this
        · change (incidenceMatrix σ 1 0 : ℝ) * (b : ℤ) + incidenceMatrix σ 1 1 * ((β - a : ℤ) : ℝ) =
            β * ((β - a : ℤ) : ℝ)
          have : c * b + d * (β - a) = β * (β - a) := by
            have hdL : d = β + L - a := by rw [hβdef]; ring
            linear_combination (β - a) * hdL + hdet + a * hdL
          exact_mod_cast this
      intro h i
      have h1 := certWeight_iterate σ (β : ℝ) _ hW h i
      have h2 : ((iterateSubstitution σ h i).map ![b, β - a]).sum = β ^ h * ![b, β - a] i := by
        have h3 : ((((iterateSubstitution σ h i).map ![b, β - a]).sum : ℤ) : ℝ) =
            ((β ^ h * ![b, β - a] i : ℤ) : ℝ) := by
          rw [Int.cast_list_sum, List.map_map]
          push_cast
          exact h1
        exact_mod_cast h3
      rw [h2, abs_mul, abs_pow, hβ, one_pow, one_mul]
      fin_cases i
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)

end GelfondSarnak.Spectral
