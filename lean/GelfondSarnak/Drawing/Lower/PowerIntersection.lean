module

public import GelfondSarnak.Drawing.Lower.PowerSupport

@[expose] public section

/-! # The unweighted intersection budget for the two power relations -/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Drawing

open Classical
open scoped BigOperators

/-- Paper: `b:sp-lowerdraw`, both directions of the power relation have the same original-law event
budget. -/
theorem power_related_intersection_le {ι : Type*} [Fintype ι]
    (p : FiniteLaw ι) (x y : ι → UnitAddCircle) {Q R : ℕ} (hQ : 2 ≤ Q)
    (hRQ : Q ≤ R) (hR8 : R ≤ Q ^ 8) {σ : ℝ}
    (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1) (I J : ArcSet)
    (hI : I.length = σ / Q) (hJ : J.length = σ / Q)
    (hrel : (∀ i, y i = R • x i) ∨ (∀ i, x i = R • y i))
    (hdiscx : ∀ A : ArcSet, p.real (fun i => if x i ∈ A.carrier then 1 else 0) ≤ A.length + 3 / (Q : ℝ) ^ 15)
    (hdiscy : ∀ A : ArcSet, p.real (fun i => if y i ∈ A.carrier then 1 else 0) ≤ A.length + 3 / (Q : ℝ) ^ 15) :
    p.real (fun i => if y i ∈ J.carrier ∧ x i ∈ I.carrier then 1 else 0) ≤
      12 * σ / (Q : ℝ) ^ 2 := by
  rcases hrel with hrel | hrel
  · have hh := power_related_arc_probability_le p x hQ hRQ hR8 I J hσ hσone (by norm_num : (0 : ℝ) ≤ 3) hI hJ hdiscx
    have heq : (fun i => if y i ∈ J.carrier ∧ x i ∈ I.carrier then (1 : ℝ) else 0) =
        (fun i => if x i ∈ I.carrier ∧ R • x i ∈ J.carrier then (1 : ℝ) else 0) := by
      funext i
      simp only [hrel i, and_comm]
    rw [heq]
    norm_num at hh ⊢
    exact hh
  · have hh := power_related_arc_probability_le p y hQ hRQ hR8 J I hσ hσone (by norm_num : (0 : ℝ) ≤ 3) hJ hI hdiscy
    have heq : (fun i => if y i ∈ J.carrier ∧ x i ∈ I.carrier then (1 : ℝ) else 0) =
        (fun i => if y i ∈ J.carrier ∧ R • y i ∈ I.carrier then (1 : ℝ) else 0) := by
      funext i
      simp only [hrel i]
    rw [heq]
    norm_num at hh ⊢
    exact hh

/-- Paper: `b:sp-lowerdraw`, the power-related single-tent event is bounded using the original laws
of both slopes. -/
theorem power_related_support_intersection_le {W Q R : ℕ} (hW : 0 < W) (hQ : 2 ≤ Q)
    (hRQ : Q ≤ R) (hR8 : R ≤ Q ^ 8) {σ : ℝ}
    (hσ : 1 / (Q : ℝ) ≤ σ) (hσone : σ ≤ 1)
    (v v0 : ℝ) (u : UnitAddCircle) (I : ArcSet) (hI : I.length = σ / Q)
    (hrel : circleNorm (v - (R : ℝ) * v0) = 0 ∨ circleNorm (v0 - (R : ℝ) * v) = 0)
    (hdisc : ∀ (slope : ℝ), slope = v ∨ slope = v0 → ∀ A : ArcSet,
      (1 / (W : ℝ)) * ∑ p : Fin W,
        (if (((p.val : ℝ) * slope : ℝ) : UnitAddCircle) ∈ A.carrier then (1 : ℝ) else 0) ≤
          A.length + 3 / (Q : ℝ) ^ 15) :
    let rho := σ / (2 * (Q : ℝ))
    let S := (Finset.univ : Finset (Fin W)).filter fun p =>
      Fourier.circleTent rho ((((p.val : ℝ) * v : ℝ) : UnitAddCircle) - u) ≠ 0
    let E := (Finset.univ : Finset (Fin W)).filter fun p =>
      (((p.val : ℝ) * v0 : ℝ) : UnitAddCircle) ∈ I.carrier
    ((S ∩ E).card : ℝ) / W ≤ 12 * σ / (Q : ℝ) ^ 2 := by
  haveI : NeZero W := ⟨hW.ne'⟩
  have hQR : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hσpos : 0 < σ := (one_div_pos.2 hQR).trans_le hσ
  let rho := σ / (2 * (Q : ℝ))
  have hrho : 0 < rho := by dsimp [rho]; positivity
  have hhalf : rho ≤ 1 / 2 := by
    change σ / (2 * (Q : ℝ)) ≤ 1 / 2
    apply (div_le_iff₀ (by positivity)).2
    have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
    linarith
  let J := lowerSupportArc rho hrho.le hhalf u
  have hJ : J.length = σ / Q := by
    change 2 * (σ / (2 * (Q : ℝ))) = σ / Q
    ring
  let x (p : Fin W) : UnitAddCircle := (((p.val : ℝ) * v0 : ℝ) : UnitAddCircle)
  let y (p : Fin W) : UnitAddCircle := (((p.val : ℝ) * v : ℝ) : UnitAddCircle)
  let law := FiniteLaw.uniform (Fin W)
  have hrel' : (∀ p, y p = R • x p) ∨ (∀ p, x p = R • y p) := by
    rcases hrel with h | h
    · exact Or.inl (fun p => sample_power_relation h p.val)
    · exact Or.inr (fun p => sample_power_relation h p.val)
  have hdx (A : ArcSet) : law.real (fun p => if x p ∈ A.carrier then 1 else 0) ≤ A.length + 3 / (Q : ℝ) ^ 15 := by
    simpa only [law, FiniteLaw.uniform_real, Fintype.card_fin, one_div, x] using hdisc v0 (Or.inr rfl) A
  have hdy (A : ArcSet) : law.real (fun p => if y p ∈ A.carrier then 1 else 0) ≤ A.length + 3 / (Q : ℝ) ^ 15 := by
    simpa only [law, FiniteLaw.uniform_real, Fintype.card_fin, one_div, y] using hdisc v (Or.inl rfl) A
  have hbound := power_related_intersection_le law x y hQ hRQ hR8 hσ hσone I J hI hJ hrel' hdx hdy
  dsimp only
  let S := (Finset.univ : Finset (Fin W)).filter fun p => Fourier.circleTent rho (y p - u) ≠ 0
  let E := (Finset.univ : Finset (Fin W)).filter fun p => x p ∈ I.carrier
  have hmono : law.real (fun p => if p ∈ S ∩ E then 1 else 0) ≤
      law.real (fun p => if y p ∈ J.carrier ∧ x p ∈ I.carrier then 1 else 0) := by
    apply law.real_mono
    intro p
    by_cases hp : p ∈ S ∩ E
    · have hps := (Finset.mem_filter.1 (Finset.mem_inter.1 hp).1).2
      have hpe := (Finset.mem_filter.1 (Finset.mem_inter.1 hp).2).2
      have hpy := mem_lowerSupportArc_of_tent_ne_zero hrho hhalf u (y p) hps
      change y p ∈ J.carrier at hpy
      simp only [if_pos hp, if_pos (And.intro hpy hpe), le_refl]
    · simp only [if_neg hp]
      split_ifs <;> norm_num
  have hcard : law.real (fun p => if p ∈ S ∩ E then (1 : ℝ) else 0) = ((S ∩ E).card : ℝ) / W := by
    simp only [law, FiniteLaw.uniform_real, Fintype.card_fin]
    rw [Finset.sum_boole]
    have heq : Finset.univ.filter (fun p => p ∈ S ∩ E) = S ∩ E := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq]
    ring
  rw [hcard] at hmono
  exact hmono.trans hbound

end GelfondSarnak.Drawing
