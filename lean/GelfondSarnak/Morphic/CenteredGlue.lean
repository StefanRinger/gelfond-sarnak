import GelfondSarnak.Morphic.CenteredBounds

/-!
# `AutomaticCenteredApproximation` from the centred comparison `d:integral-centering`

Paper, proof of Lemma d:integral-pair, last two paragraphs: cylinders of width `H` read
through the composed-transition machine on blocks of length `L₀ = k^l`; discarded classes;
d:integral-centering summed over the classes; the two-ends approximation `V'` of the orbit
average, constant on top-digit intervals times residues modulo `L₀ D₁ k^t`; the cell sums of
`G' − V` by Corollary b:aut-progressions; uniform approximation of continuous functions by
cylinders and scaling of norms.

`automaticCenteredApproximation_of : IntegralCentering → AutomaticCenteredApproximation`.
-/

set_option autoImplicit false

open Filter ComplexConjugate Topology

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

/-- The conclusion of `AutomaticCenteredApproximation` for fixed `D, p, q, F, G, δ`. -/
def CenteredConclusion (P : MorphicPresentation) (D p q : ℕ) (F G : C(P.OrbitClosure, ℂ))
    (δ : ℝ) : Prop :=
  ∃ B₁ B₂ : ℕ, 1 ≤ B₂ ∧ ∀ᶠ N : ℕ in atTop, ∀ x y : P.OrbitClosure,
    ∃ (c : ℕ → ℕ) (V' : ℕ → ℂ) (V : ℕ → ℕ → ℂ), Monotone c ∧ c 0 = 0 ∧ c B₁ = N ∧
      (∀ i < B₁, ∀ t < B₂, ∀ m < cellLen (c (i + 1) - c i) B₂ t,
        V' (c i + t + B₂ * m) = V i t) ∧
      ‖∑ n ∈ Finset.range N, F (P.orbitShift^[D * p * n] x) *
          conj (G (P.orbitShift^[D * q * n] y) - V' n)‖ ≤ δ * N ∧
      ∑ i ∈ Finset.range B₁, ∑ t ∈ Finset.range B₂,
        (cellLen (c (i + 1) - c i) B₂ t : ℝ) *
          ‖V i t - cellSum (fun n => G (P.orbitShift^[D * q * n] y)) (c i)
              (c (i + 1) - c i) B₂ t / cellLen (c (i + 1) - c i) B₂ t‖ ^ 2 ≤ δ ^ 2 * N

/-- Scaling of the observables. -/
theorem centeredConclusion_of_scaled (P : MorphicPresentation) (D p q : ℕ)
    (F G : C(P.OrbitClosure, ℂ)) (δ s u : ℝ) (hs : 1 ≤ s) (hu : 1 ≤ u)
    (h : CenteredConclusion P D p q (((s : ℂ)⁻¹) • F) (((u : ℂ)⁻¹) • G) (δ / (s * u))) :
    CenteredConclusion P D p q F G δ := by
  obtain ⟨B₁, B₂, hB₂, hev⟩ := h
  refine ⟨B₁, B₂, hB₂, hev.mono fun N hN x y => ?_⟩
  obtain ⟨c, V', V, hc, h0, hcB, hV, h1, h2⟩ := hN x y
  have hs0 : (0 : ℝ) < s := by linarith
  have hu0 : (0 : ℝ) < u := by linarith
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  refine ⟨c, fun n => u * V' n, fun i t => u * V i t, hc, h0, hcB, ?_, ?_, ?_⟩
  · intro i hi t ht m hm
    simp only [hV i hi t ht m hm]
  · have e : ∑ n ∈ Finset.range N, F (P.orbitShift^[D * p * n] x) *
        conj (G (P.orbitShift^[D * q * n] y) - u * V' n) =
        ((s : ℂ) * u) * ∑ n ∈ Finset.range N, (((s : ℂ)⁻¹) • F) (P.orbitShift^[D * p * n] x) *
          conj ((((u : ℂ)⁻¹) • G) (P.orbitShift^[D * q * n] y) - V' n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [ContinuousMap.smul_apply, smul_eq_mul, map_sub, map_mul, map_inv₀,
        Complex.conj_ofReal]
      field_simp
    rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs0.le,
      Real.norm_of_nonneg hu0.le]
    calc s * u * ‖_‖ ≤ s * u * (δ / (s * u) * N) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ * N := by field_simp
  · have hcell : ∀ i t, cellSum (fun n => (((u : ℂ)⁻¹) • G) (P.orbitShift^[D * q * n] y)) (c i)
        (c (i + 1) - c i) B₂ t =
        (u : ℂ)⁻¹ * cellSum (fun n => G (P.orbitShift^[D * q * n] y)) (c i) (c (i + 1) - c i) B₂ t := by
      intro i t
      unfold cellSum
      rw [Finset.mul_sum]
      rfl
    have e : ∀ i t, ‖(u : ℂ) * V i t - cellSum (fun n => G (P.orbitShift^[D * q * n] y)) (c i)
          (c (i + 1) - c i) B₂ t / cellLen (c (i + 1) - c i) B₂ t‖ ^ 2 =
        u ^ 2 * ‖V i t - cellSum (fun n => (((u : ℂ)⁻¹) • G) (P.orbitShift^[D * q * n] y)) (c i)
          (c (i + 1) - c i) B₂ t / cellLen (c (i + 1) - c i) B₂ t‖ ^ 2 := by
      intro i t
      have hn : ∀ z : ℂ, ‖(u : ℂ) * z‖ ^ 2 = u ^ 2 * ‖z‖ ^ 2 := fun z => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le, mul_pow]
      rw [hcell, ← hn]
      congr 2
      rw [mul_sub, ← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ huC, one_mul]
    simp only [e]
    calc _ = u ^ 2 * ∑ i ∈ Finset.range B₁, ∑ t ∈ Finset.range B₂,
          (cellLen (c (i + 1) - c i) B₂ t : ℝ) *
            ‖V i t - cellSum (fun n => (((u : ℂ)⁻¹) • G) (P.orbitShift^[D * q * n] y)) (c i)
              (c (i + 1) - c i) B₂ t / cellLen (c (i + 1) - c i) B₂ t‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
      _ ≤ u ^ 2 * ((δ / (s * u)) ^ 2 * N) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ ^ 2 * N / s ^ 2 := by field_simp
      _ ≤ δ ^ 2 * N := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ hs
          have : 0 ≤ δ ^ 2 * N := by positivity
          nlinarith

end

end GelfondSarnak.Morphic
