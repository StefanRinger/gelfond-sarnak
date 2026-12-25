import GelfondSarnak.PisotNumeration.CQuadFinite

/-!
# Quadratic units: the reflection of the torus points

Paper, Lemma `c:quadratic-reflection`. In the coordinates `(x, x^γ)` of `V = ℝ²/Γ`,
`Γ = {(x, x^γ) : x ∈ ℤ[β]}`, the point of the input `v` at the height `l ∈ ℤ` is
`p_l(v) = (−β^{−l}v, 0)`. With `R(x, y) = (y, x)`,

`p_{−l}(v) ≡ −σ^l R p_l(v) (mod Γ)`,

since the difference is the lattice point `−(β^l v, γ^l v)` and `γ = σβ^{−1}`. The identity holds in
both norms and for every `l ∈ ℤ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Polynomial

namespace CQuadData

variable (q : CQuadData)

/-- The lattice `Γ = {(x, x^γ) : x ∈ ℤ[β]}`, spanned by `(1, 1)` and `(β, γ)`. -/
def lattice : AddSubgroup (ℝ × ℝ) where
  carrier := {p | ∃ m k : ℤ, p = ((m : ℝ) + k * q.β, (m : ℝ) + k * q.γ)}
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨m, k, rfl⟩ ⟨m', k', rfl⟩
    refine ⟨m + m', k + k', ?_⟩
    ext <;> push_cast <;> simp only [Prod.mk_add_mk] <;> ring
  neg_mem' := by
    rintro _ ⟨m, k, rfl⟩
    refine ⟨-m, -k, ?_⟩
    ext <;> push_cast <;> simp only [Prod.neg_mk] <;> ring

/-- Every `p ∈ ℤ[X]` gives the lattice point `(p(β), p(γ))`. -/
theorem aeval_mem_lattice (p : ℤ[X]) : (aeval q.β p, aeval q.γ p) ∈ q.lattice := by
  obtain ⟨m, k, h1, h2⟩ := q.pair p
  exact ⟨m, k, by rw [h1, h2]⟩

/-- The point `p_l(t) = (−β^{−l}t, 0)` at the height `l ∈ ℤ`. -/
def pt (l : ℤ) (t : ℝ) : ℝ × ℝ := (-(q.β ^ (-l) * t), 0)

theorem sigma_ne_zero : (q.σ : ℝ) ≠ 0 := by
  rcases q.hσ with h | h <;> rw [h] <;> norm_num

theorem sigma_mul_self : (q.σ : ℝ) * q.σ = 1 := by
  rcases q.hσ with h | h <;> rw [h] <;> norm_num

theorem gamma_ne_zero : q.γ ≠ 0 := by
  intro h
  have := q.mul_eq
  rw [h, mul_zero] at this
  exact q.sigma_ne_zero this.symm

theorem gamma_zpow (l : ℤ) : q.γ ^ l = (q.σ : ℝ) ^ l * q.β ^ (-l) := by
  have h : q.γ = q.σ * q.β⁻¹ := by
    rw [← q.mul_eq, mul_comm q.β, mul_assoc, mul_inv_cancel₀ q.beta_pos.ne', mul_one]
  rw [h, mul_zpow, inv_zpow']

/-- The lattice point `(β^l v, γ^l v)`, `l ∈ ℤ`. -/
theorem zpow_mem_lattice (v l : ℤ) : (q.β ^ l * v, q.γ ^ l * v) ∈ q.lattice := by
  rcases Int.eq_nat_or_neg l with ⟨n, rfl | rfl⟩
  · have h := q.aeval_mem_lattice (X ^ n * C v)
    simpa using h
  · have h := q.aeval_mem_lattice ((C q.σ * (C q.a - X)) ^ n * C v)
    obtain ⟨h1, h2⟩ := q.inv_pow_poly n
    rw [map_mul, map_mul, h1, h2] at h
    have e : ((q.σ : ℝ) * q.β) ^ n = q.γ ^ (-(n : ℤ)) := by
      rw [q.gamma_zpow, neg_neg, zpow_natCast, zpow_neg, zpow_natCast, mul_pow]
      congr 1
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← mul_pow, q.sigma_mul_self, one_pow]
    rw [e] at h
    simpa [zpow_neg, zpow_natCast, one_div] using h

/-- Paper: c:quadratic-reflection. `p_{−l}(v) ≡ −σ^l R p_l(v) (mod Γ)` with `R(x, y) = (y, x)`, in
both norms, for every integer `v` and every height `l ∈ ℤ`. -/
theorem cquad_pt_reflect (v l : ℤ) :
    q.pt (-l) v - (-(q.σ : ℝ) ^ l) • (q.pt l v).swap ∈ q.lattice := by
  have h := q.lattice.neg_mem (q.zpow_mem_lattice v l)
  have e : q.pt (-l) v - (-(q.σ : ℝ) ^ l) • (q.pt l v).swap =
      -(q.β ^ l * (v : ℝ), q.γ ^ l * (v : ℝ)) := by
    rw [q.gamma_zpow]
    ext
    · simp [pt]
    · simp [pt]; ring
  rw [e]
  exact h

end CQuadData

end GelfondSarnak.PisotNumeration
