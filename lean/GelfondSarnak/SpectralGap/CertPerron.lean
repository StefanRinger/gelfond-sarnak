import GelfondSarnak.Spectral.Statements

/-!
# Rational lower bounds for powers of the Perron value

Paper: e:effective (choice of a rational lower bound for `θ`). For a positive Perron
eigenvector `u` the weight `Σ_{a ∈ σ^n(i)} u_a` equals `θ^n u_i`. Hence the shortest image
length `min_i |σ^n(i)| = min_i (M^n 1)_i` is a lower bound for `θ^n` and is at least `ρ θ^n`
for the fixed ratio `ρ = min u / max u > 0`. The lengths are computed exactly by
`certLengths`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix

variable {d : ℕ}

/-- Paper: e:effective. The image lengths `|σ^n(i)| = (M^n 1)_i`, computed by recursion. -/
def certLengths (σ : Substitution (Fin d)) : ℕ → List ℕ
  | 0 => List.replicate d 1
  | n + 1 =>
      let L := certLengths σ n
      List.ofFn fun i : Fin d => ((σ i).map fun a : Fin d => L.getD a.val 0).sum

theorem certLengths_length (σ : Substitution (Fin d)) (n : ℕ) : (certLengths σ n).length = d := by
  cases n <;> simp [certLengths]

theorem certLengths_getD (σ : Substitution (Fin d)) (n : ℕ) (i : Fin d) :
    (certLengths σ n).getD i 0 = (iterateSubstitution σ n i).length := by
  induction n generalizing i with
  | zero => simp [certLengths, List.getD_eq_getElem?_getD, i.isLt]
  | succ n ih =>
      simp only [certLengths, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        iterateSubstitution_succ, List.length_flatMap]
      simp only [Fin.is_lt, Option.getD_some, dite_eq_left]
      congr 1
      apply List.map_congr_left
      intro a _
      have := ih a
      rw [List.getD_eq_getElem?_getD] at this
      exact this

private theorem certCount_sum (u : Fin d → ℝ) (w : List (Fin d)) :
    (∑ j, (w.count j : ℝ) * u j) = (w.map u).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
      simp only [List.count_cons, List.map_cons, List.sum_cons, beq_iff_eq]
      push_cast
      simp only [add_mul, Finset.sum_add_distrib, ih, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring

private theorem certSum_flatMap (u : Fin d → ℝ) (g : Fin d → List (Fin d)) (l : List (Fin d)) :
    ((l.flatMap g).map u).sum = (l.map fun a => ((g a).map u).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- Paper: e:effective. The eigenweight of an iterated image. -/
theorem certWeight_iterate (σ : Substitution (Fin d)) (θ : ℝ) (u : Fin d → ℝ)
    (hu : (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ u = θ • u) (n : ℕ) (i : Fin d) :
    ((iterateSubstitution σ n i).map u).sum = θ ^ n * u i := by
  have h1 : ∀ i, ((σ i).map u).sum = θ * u i := fun i => by
    have := congrFun hu i
    simp only [Matrix.mulVec, dotProduct, incidenceMatrix, Pi.smul_apply, smul_eq_mul] at this
    rw [← certCount_sum, this]
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
      rw [iterateSubstitution_succ, certSum_flatMap]
      simp only [ih]
      rw [List.sum_map_mul_left, h1]; ring

private theorem certLength_le_weight (u : Fin d → ℝ) (c : ℝ) (hc : ∀ a, c ≤ u a)
    (w : List (Fin d)) : (w.length : ℝ) * c ≤ (w.map u).sum := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; push_cast
                   linarith [hc a]

private theorem certWeight_le_length (u : Fin d → ℝ) (c : ℝ) (hc : ∀ a, u a ≤ c)
    (w : List (Fin d)) : (w.map u).sum ≤ (w.length : ℝ) * c := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; push_cast
                   linarith [hc a]

/-- Paper: e:effective. Some image length is a lower bound for every power of `θ`. -/
theorem certLength_le_pow (σ : Substitution (Fin d)) (θ : ℝ) (hθ : IsPositivePerronValue σ θ)
    [Nonempty (Fin d)] : ∃ i₀ : Fin d, ∀ n : ℕ,
      ((iterateSubstitution σ n i₀).length : ℝ) ≤ θ ^ n := by
  obtain ⟨-, u, hpos, hu⟩ := hθ
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  refine ⟨i₀, fun n => ?_⟩
  have h1 := certLength_le_weight u (u i₀) (fun a => hmin a (Finset.mem_univ a))
    (iterateSubstitution σ n i₀)
  rw [certWeight_iterate σ θ u hu] at h1
  exact le_of_mul_le_mul_right h1 (hpos i₀)

/-- Paper: e:effective. All image lengths are at least a fixed multiple of `θ^n`. -/
theorem certLength_ge_pow (σ : Substitution (Fin d)) (θ : ℝ) (hθ : IsPositivePerronValue σ θ)
    [Nonempty (Fin d)] : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (n : ℕ) (i : Fin d),
      ρ * θ ^ n ≤ ((iterateSubstitution σ n i).length : ℝ) := by
  obtain ⟨hθ1, u, hpos, hu⟩ := hθ
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  obtain ⟨i₁, -, hmax⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  refine ⟨u i₀ / u i₁, div_pos (hpos i₀) (hpos i₁), fun n i => ?_⟩
  have h1 := certWeight_le_length u (u i₁) (fun a => hmax a (Finset.mem_univ a))
    (iterateSubstitution σ n i)
  rw [certWeight_iterate σ θ u hu] at h1
  have hθn : 0 ≤ θ ^ n := pow_nonneg (by linarith) n
  rw [div_mul_eq_mul_div, div_le_iff₀ (hpos i₁)]
  calc u i₀ * θ ^ n ≤ θ ^ n * u i := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hmin i (Finset.mem_univ i)) hθn
    _ ≤ _ := h1

end GelfondSarnak.Spectral
