import GelfondSarnak.PisotNumeration.CCubeLExtPt
import GelfondSarnak.PisotNumeration.CTorWindow

/-!
# Hitting an open box by separated Haar trials (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "Separated trials give a common zero
run in each outer band" (separated trials for Haar measure, `ctorTor_trials_positive_gen`).

`ccubeL_hits`: for an open set `B` of positive measure, the Haar measure of the points `q` with
`A^{m+k} q ∉ B` for all `k ≤ U/4` is `O(β^{−cU})`, uniformly in the base depth `m`.

`ccubeL_window_pre`: the robust-window bad set of `ctor_window_a`, pulled back by `A^d`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem ccubeL_mp (hP : IsPisot β) (k : ℕ) :
    MeasurePreserving ((ctorA β)^[k]) volume volume := by
  unfold ctorA
  exact ctorTor_endo_iterate_measurePreserving _ (ctorTor_calgA_det_ne_zero hP) _

/-- Paper: c:cube (separated trials hit an open box). -/
theorem ccubeL_hits (hP : IsPisot β) (B : Set (CTorV β)) (hBo : IsOpen B)
    (hBpos : 0 < volume B) :
    ∃ c C : ℝ, 0 < c ∧ ∃ U₀ : ℕ, ∀ U : ℕ, U₀ ≤ U → ∀ m : ℕ,
      volume {q : CTorV β | ∀ k : ℕ, k ≤ U / 4 → (ctorA β)^[m + k] q ∉ B} ≤
        ENNReal.ofReal (C * ((β : ℝ) ^ U) ^ (-c)) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨δ₁, hδ₁, G, hG⟩ := ctorTor_trials_positive_gen hβ (calgA β) (ctorTor_domHyp_V hP)
    (ctorTor_growthHyp_V hP) B hBo hBpos (η := 1) (κ := 1 / 4) (by norm_num) (by norm_num)
  set G' := G + 1 with hG'
  have hG'0 : (0 : ℝ) < G' := by positivity
  obtain ⟨c₁, C₁, hc₁, W₁, hW₁⟩ := hG (1 / (8 * G')) (by positivity)
  refine ⟨c₁, C₁, hc₁, max W₁ (8 * G'), fun U hU m => ?_⟩
  have hU₁ : W₁ ≤ U := le_trans (le_max_left _ _) hU
  have hU₂ : 8 * G' ≤ U := le_trans (le_max_right _ _) hU
  set Q : ℝ := β ^ U with hQ
  have hQ0 : 0 < Q := pow_pos hβ0 _
  set L : ℕ := U / (4 * G') with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Nat.le_div_iff_mul_le (by omega)]; omega
  set e : Fin L → ℕ := fun j => (j : ℕ) * G' with he
  have hgap : ∀ i j : Fin L, i < j → e i + G ≤ e j := by
    intro i j hij
    have : (i : ℕ) + 1 ≤ j := hij
    have := Nat.mul_le_mul_right G' this
    simp only [he]
    rw [add_mul, one_mul] at this
    omega
  have he4 : ∀ j : Fin L, 4 * e j ≤ U := by
    intro j
    have h1 : (j : ℕ) < U / (4 * G') := j.2
    simp only [he]
    calc 4 * ((j : ℕ) * G') = (j : ℕ) * (4 * G') := by ring
      _ ≤ (U / (4 * G')) * (4 * G') := Nat.mul_le_mul_right _ h1.le
      _ ≤ U := Nat.div_mul_le_self _ _
  have heκ : ∀ j : Fin L, (e j : ℝ) ≤ 1 / 4 * U := by
    intro j
    have : ((4 * e j : ℕ) : ℝ) ≤ U := by exact_mod_cast he4 j
    push_cast at this
    linarith
  have hlam : 1 / (8 * (G' : ℝ)) * U ≤ L := by
    have hdm := Nat.div_add_mod U (4 * G')
    have hmod := Nat.mod_lt U (show 4 * G' > 0 by omega)
    have hGL := Nat.mul_le_mul_left G' hL1
    have h2 : U ≤ 8 * G' * L := by rw [hL]; nlinarith
    have h3 : (U : ℝ) ≤ 8 * G' * L := by exact_mod_cast h2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hNM := hW₁ U hU₁ volume inferInstance (ctorTor_fourierSmall_volume _ _ hQ0.le) L e hgap
    heκ hlam (fun _ => 0)
  set NM : Set (CTorV β) :=
    {x | (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) B x : ℝ) < δ₁ * L} with hNMd
  have hsub : {q : CTorV β | ∀ k : ℕ, k ≤ U / 4 → (ctorA β)^[m + k] q ∉ B} ⊆
      (ctorA β)^[m] ⁻¹' NM := by
    intro q hq
    show (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) B ((ctorA β)^[m] q) : ℝ) < δ₁ * L
    have h0 : ctorHits (ctorEndo (calgA β)) e (fun _ => 0) B ((ctorA β)^[m] q) = 0 := by
      unfold ctorHits
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      rw [add_zero]
      have hk : e j ≤ U / 4 := by have := he4 j; omega
      have := hq (e j) hk
      rwa [Nat.add_comm, Function.iterate_add_apply] at this
    rw [h0, Nat.cast_zero]
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    positivity
  refine (measure_mono hsub).trans ((ctorTor_mp_preimage_le (ccubeL_mp hP m) NM).trans ?_)
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hNM

/-- The bad set of `ctor_window_a` pulled back by `A^d`. -/
theorem ccubeL_window_pre (hP : IsPisot β) (d : ℕ) {E : Set (CTorV β)} {a : ENNReal}
    (hE : volume E ≤ a) : volume ((ctorA β)^[d] ⁻¹' E) ≤ a :=
  (ctorTor_mp_preimage_le (ccubeL_mp hP d) E).trans hE

end GelfondSarnak.PisotNumeration
