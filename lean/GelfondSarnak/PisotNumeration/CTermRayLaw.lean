import GelfondSarnak.PisotNumeration.CTermEquid

/-!
# The first three parts of Lemma `c:ray-tori`

Paper, Lemma `c:ray-tori`: the representation `A^{−R}ω/(cD₀) = (a + Uα)/M` with
`M = C_{β,c}D₀N_β^R` and entries `O(β^{2R})`, the common torus (eq. `c:common-torus`) and the
class laws (eq. `c:class-torus-law`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset Filter MeasureTheory

open scoped Topology

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:ray-tori, eq. `c:class-torus-law`. On the class `v ≡ r (mod M)` the points
`x_{r+Mm}` are equidistributed for the class law `ν_{r,M} = law(ar/M + Ut)`. -/
theorem cterm_class_law (c : ℝ) (D R M : ℕ) (hM : 0 < M)
    (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ)
    (hrep : ∀ k, physPoint β (-((1 / c) / ((D : ℝ) * β ^ R))) k =
        ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M)
    (r : ℕ) (f : (Fin (dimP β) → ℝ) → ℂ) (hf : Continuous f)
    (hper : ∀ (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ), f (x + fun k => (z k : ℝ)) = f x) :
    Tendsto (fun N : ℕ => ((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N,
        f (cTermPt β c D R ((r + M * m : ℕ) : ℝ)))
      atTop (𝓝 (cTermClassLaw a U M r f)) := by
  set g : (Fin (dimP β - 1) → ℝ) → ℂ := fun t =>
    f fun k => (a k : ℝ) * r / M + ∑ p, (U k p : ℝ) * t p with hg
  have hgc : Continuous g := by
    rw [hg]
    refine hf.comp (continuous_pi fun k => ?_)
    exact continuous_const.add (continuous_finsetSum _ fun p _ =>
      continuous_const.mul (continuous_apply p))
  have hgper : ∀ (t : Fin (dimP β - 1) → ℝ) (z : Fin (dimP β - 1) → ℤ),
      g (t + fun i => (z i : ℝ)) = g t := by
    intro t z
    simp only [hg]
    rw [← hper _ (fun k => -∑ p, U k p * z p)]
    congr 1
    funext k
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    push_cast
    ring
  have hα : ∀ n : Fin (dimP β - 1) → ℤ, n ≠ 0 →
      ePhase (∑ i, (n i : ℝ) * β ^ ((i : ℕ) + 1)) ≠ 1 := by
    intro n hn
    have := ray_nonres (β := β) (a := 1) one_pos n hn
    simpa [dotR] using this
  have hW := cterm_weyl_torus (fun i : Fin (dimP β - 1) => β ^ ((i : ℕ) + 1))
    (fun i => β ^ ((i : ℕ) + 1) * r / M) hα g hgc hgper
  unfold cTermClassLaw
  refine hW.congr fun N => ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [hg]
  rw [← hper _ (fun k => a k * m)]
  congr 1
  funext k
  simp only [Pi.add_apply]
  rw [cterm_pt_eq_mul, hrep k]
  have hs : ∑ p, (U k p : ℝ) * (β ^ ((p : ℕ) + 1) * r / M + m * β ^ ((p : ℕ) + 1)) =
      ((r : ℝ) / M + m) * ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hs]
  push_cast
  field_simp
  ring

/-- Paper: c:ray-tori, parts 1–3: the representation with `M = C_{β,c}D₀N_β^R` and entries
`O(β^{2R})`, the common torus on classes modulo `s!M`, and the class laws. -/
theorem cterm_ray_tori_rep (hP : IsPisot β) (c : ℝ) (hc : ∃ x : Fld β, (x : ℝ) = c)
    (hc0 : 0 < c) :
    ∃ (Cβc : ℕ) (Csize : ℝ), 0 < Cβc ∧
    (∀ D R : ℕ, 0 < D → ∃ (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
      (∀ k, physPoint β (-((1 / c) / ((D : ℝ) * β ^ R))) k =
        ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / (Cβc * D * cTermNβ β ^ R : ℕ)) ∧
      (∀ k, |(a k : ℝ)| ≤ Csize * β ^ (2 * R)) ∧ (∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * R)) ∧
      (∀ (P : Polynomial ℚ), IntegerValued P → ∀ j : ℕ, ∃ A : Fin P.natDegree → ℤ,
        (∀ n : ℕ, ((P.natDegree.factorial : ℕ) : ℚ) * (P.eval ((n + j : ℕ) : ℚ) - P.eval (j : ℚ)) =
          ∑ l : Fin P.natDegree, (A l : ℚ) * (n : ℚ) ^ ((l : ℕ) + 1)) ∧
        ∀ (bj : ℤ) (u n : ℕ),
          n ≡ u [MOD P.natDegree.factorial * (Cβc * D * cTermNβ β ^ R)] →
          ∃ z : Fin (dimP β) → ℤ, ∀ k,
            cTermPt β c D R ((intEval P (n + j) + bj : ℤ) : ℝ) k =
              cTermTorusPt a U (Cβc * D * cTermNβ β ^ R) (intEval P (u + j) + bj)
                (intEval P j + bj) A
                (cTermParam β P.natDegree (P.natDegree.factorial * (Cβc * D * cTermNβ β ^ R)) n) k
                + z k) ∧
      (∀ (r : ℕ) (f : (Fin (dimP β) → ℝ) → ℂ), Continuous f →
        (∀ (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ), f (x + fun k => (z k : ℝ)) = f x) →
        Tendsto (fun N : ℕ => ((N : ℂ))⁻¹ * ∑ m ∈ Finset.range N,
            f (cTermPt β c D R ((r + (Cβc * D * cTermNβ β ^ R) * m : ℕ) : ℝ)))
          atTop (𝓝 (cTermClassLaw a U (Cβc * D * cTermNβ β ^ R) r f)))) := by
  obtain ⟨Cβc, Csize, hC, hrep⟩ := cterm_rep hP c hc hc0
  refine ⟨Cβc, Csize, hC, fun D R hD => ?_⟩
  obtain ⟨a, U, h1, h2, h3⟩ := hrep D R hD
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  have hM : 0 < Cβc * D * cTermNβ β ^ R :=
    Nat.mul_pos (Nat.mul_pos hC hD) (pow_pos (calgNβ_pos (β := β) hβ0) R)
  exact ⟨a, U, h1, h2, h3, fun P hP j => cterm_common_torus c D R _ hM a U h1 P hP j,
    fun r f hf hper => cterm_class_law c D R _ hM a U h1 r f hf hper⟩

end GelfondSarnak.PisotNumeration
