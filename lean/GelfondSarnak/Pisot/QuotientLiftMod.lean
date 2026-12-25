import GelfondSarnak.Pisot.QuotientLift

/-!
# The congruence of the high word (Appendix C, Lemma `c:quotient-lift`)

Write `x̃` for any lift of the torus point `x_v = p_R(x/D₀)`, `x = v/c`. The paper states

`(Y_l, Y_l') ≡ (−r_l, y_l) − D₀A^{R−l}x̃ (mod D₀𝓛)`   (c:high-lift).

In power-basis coordinates the lattice point `(Y_l, Y_l')` is the integer coordinate vector `u` of
`Y_l ∈ ℤ[β]`, and the lift `(−r_l, y_l)` is the vector `z` with physical value `−r_l` and conjugates
`σ(Y_l)`. `high_lift_congr` proves `u = z − D₀A^{R−l}x̃ + D₀n` with `n ∈ ℤ^d`, for every level `l ≤ R`
and every modulus `D₀ ≠ 0`. `high_lift_marker` adds the consequence at a marker: the chart recovers
`Y_l` modulo `D₀ℤ[β]`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:quotient-lift, formula (c:high-lift). Let `x̃ = p_R(x/D) + m`, `m ∈ ℤ^d`, be any lift
of the torus point. The coordinate vector `u ∈ ℤ^d` of `Y_l(x)` and the lift `z = (−r_l, y_l)`
(physical value `−r_l(x)`, conjugates `σ(Y_l(x))`) satisfy `u = z − D A^{R−l}x̃ + D n` with
`n ∈ ℤ^d`. -/
theorem high_lift_congr (hβ : 1 < β) (x : ℝ) {D : ℕ} (hD : 0 < D) {l R : ℕ} (hl : l ≤ R)
    (m : Fin (dimP β) → ℤ) :
    ∃ (u n : Fin (dimP β) → ℤ) (z : Fin (dimP β) → ℝ),
      ofCoords β u = hornerK β (highDigits β x l) ∧
      phys β z = -rh β x l ∧
      (∀ σ : Emb β, σ ≠ realEmb β → conjF β σ z = σ (hornerK β (highDigits β x l))) ∧
      ∀ k, (u k : ℝ) = z k - (D : ℝ) * Amul^[R - l]
        (physPoint β (-(x / ((D : ℝ) * β ^ R))) + fun k => (m k : ℝ)) k + (D : ℝ) * n k := by
  obtain ⟨u, hu, h1, h2⟩ := exists_lift (β := β) x l
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨u, AmulZ^[R - l] m, _, hu, h1, h2, fun k => ?_⟩
  rw [Amul_iterate_lift, physPoint_level_scaled hβ x hD' hl]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Paper: c:quotient-lift, last sentence. At a marker detected through any lift
`x̃ = p_R(x/D) + m` of the torus point, with the integer vector `c` of the marker box, the chart
recovers `Y_{h−J₀}` modulo `D ℤ[β]`: `Y_{h−J₀} = β^{J₀}(t − ∑_k c_kβ^k) + D z`, `z ∈ ℤ[β]`, and the
remainder is the affine function `r_{h−J₀} = −β^{J₀}(phys(D A^{R−h}x̃ − c) + t)` of the chart. -/
theorem high_lift_marker (hP : IsPisot β) {J₀ : ℕ} {t v ε : ℝ}
    (hmk : ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
      (∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
      Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
      v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v)
    {D : ℕ} (hD : 0 < D) {x : ℝ} (hx : 0 ≤ x) {h R : ℕ} (hJh : J₀ ≤ h) (hhR : h ≤ R)
    (m c : Fin (dimP β) → ℤ)
    (hc : ∀ k, |((D : ℝ) • Amul^[R - h]
        (physPoint β (-(x / ((D : ℝ) * β ^ R))) + fun k => (m k : ℝ))) k -
        physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) :
    (∃ z ∈ Algebra.adjoin ℤ ({β} : Set ℝ),
      Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) + (D : ℝ) * z) ∧
    rh β x (h - J₀) = -(β ^ J₀ * (phys β ((D : ℝ) • Amul^[R - h]
        (physPoint β (-(x / ((D : ℝ) * β ^ R))) + fun k => (m k : ℝ)) -
          fun k => (c k : ℝ)) + t)) ∧
    v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v := by
  have hβ : 1 < β := hP.2.1
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  set w := AmulZ^[R - h] m with hw
  have hca : ∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k -
      ((c k - (D : ℤ) * w k : ℤ) : ℝ)| < ε := by
    intro k
    have h1 := hc k
    rw [Amul_iterate_lift, smul_add, ← physPoint_level_scaled hβ x hD' hhR] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    convert h1 using 2
    push_cast
    ring
  obtain ⟨hY, hr1, hr2⟩ := hmk x hx h hJh (fun k => c k - (D : ℤ) * w k) hca
  refine ⟨⟨_, intSum_mem_adjoin (β := β) w (fun k => (k : ℕ) + J₀), ?_⟩, ?_, hr1, hr2⟩
  swap
  · -- the remainder in the chart
    have hvec : (D : ℝ) • Amul^[R - h]
        (physPoint β (-(x / ((D : ℝ) * β ^ R))) + fun k => (m k : ℝ)) - (fun k => (c k : ℝ)) =
        physPoint β (-(x / β ^ h)) - fun k => ((c k - (D : ℤ) * w k : ℤ) : ℝ) := by
      rw [Amul_iterate_lift, smul_add, ← physPoint_level_scaled hβ x hD' hhR]
      funext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hvec, phys_sub, phys_physPoint, phys_intVec]
    unfold rh
    rw [hY]
    have hpow : β ^ h = β ^ (h - J₀) * β ^ J₀ := by rw [← pow_add, Nat.sub_add_cancel hJh]
    have h1 : β ^ (h - J₀) ≠ 0 := pow_ne_zero _ (by linarith)
    have h2 : β ^ J₀ ≠ 0 := pow_ne_zero _ (by linarith)
    rw [hpow]
    field_simp
    ring
  rw [hY]
  have e1 : ∑ k : Fin (dimP β), ((c k - (D : ℤ) * w k : ℤ) : ℝ) * β ^ (k : ℕ) =
      ∑ k : Fin (dimP β), (c k : ℝ) * β ^ (k : ℕ) -
        (D : ℝ) * ∑ k : Fin (dimP β), (w k : ℝ) * β ^ (k : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  have e2 : ∑ k : Fin (dimP β), (w k : ℝ) * β ^ ((k : ℕ) + J₀) =
      β ^ J₀ * ∑ k : Fin (dimP β), (w k : ℝ) * β ^ (k : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
  rw [e1, e2]
  ring

end

end GelfondSarnak.Pisot
