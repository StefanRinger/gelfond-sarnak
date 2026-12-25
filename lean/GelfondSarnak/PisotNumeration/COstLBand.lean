import GelfondSarnak.PisotNumeration.COstLConj

/-!
# Ostrowski local estimate: the band hypothesis of c:upper-tree (for the assembly)

Paper, c:ostrowski-local (proof): "The upper coordinates are `P_{h_r}(1) = b_{h_r}`. In a
height band `h_r ≤ h_{r'}` with `ε(r' − r) ≤ γ/20`, c:ostrowski-directions gives an integer
matrix `b_{h_r} = M b_{h_{r'}}` with `|M| ≪ q_{h_{r'}}/q_{h_r} ≪ N^{γ/20}`."

`costl_band`: `CUpBandHypothesis` for the labels `(i, k)`, heights `ε (H + 1 + k)`, coordinates
`costlUpperV`, with `C₀ = 0` and a constant `CA = C (A + 1)` depending only on `A`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak

/-- Paper, c:ostrowski-local (proof): the band hypothesis of c:upper-tree. -/
theorem costl_band (A : ℕ) : ∃ CA : ℝ, 0 ≤ CA ∧ ∀ (a : ℕ → ℕ), Bounded a A →
    ∀ (sh : COstLShape) (ε N Lb : ℝ), 0 < ε → 1 < costlQ ε N → 1 ≤ N →
    (∀ k : Fin (costlUpperCount sh ε), ε * ((costlH ε + 1 + k : ℕ) : ℝ) ≤ Lb) →
    CUpBandHypothesis (Prod.fst : Fin sh.ng × Fin (costlUpperCount sh ε) → Fin sh.ng)
      (fun _ => (0 : Fin 1)) (fun b => ε * ((costlH ε + 1 + b.2 : ℕ) : ℝ))
      (costlUpperV a sh ε N) N (costlQ ε N) 0 CA Lb := by
  obtain ⟨C, hC, hdet⟩ := cost_det_matrix A
  refine ⟨C * (A + 1), by positivity, fun a hb sh ε N Lb hε0 hQ1 hN1 hLb => ?_⟩
  classical
  refine ⟨fun b => ⟨by positivity, hLb b.2⟩, fun γ hγ i φ a' => ?_⟩
  intro band hex
  have hne : (univ.filter band).Nonempty := by
    obtain ⟨b, hb'⟩ := hex
    exact ⟨b, mem_filter.2 ⟨mem_univ _, hb'⟩⟩
  obtain ⟨b₀, hb₀, hmax⟩ := exists_max_image (univ.filter band) (fun b => b.2.val) hne
  refine ⟨b₀, (mem_filter.1 hb₀).2, fun b hbb => ?_⟩
  set Q := costlQ ε N with hQdef
  set r := costlH ε + 1 + b.2.val with hr
  set r₀ := costlH ε + 1 + b₀.2.val with hr₀
  have hkk : b.2.val ≤ b₀.2.val := hmax b (mem_filter.2 ⟨mem_univ _, hbb⟩)
  have hrr : r ≤ r₀ := by omega
  have hQr : 1 < Q ^ r := one_lt_pow₀ hQ1 (by omega)
  have hQrr : Q ^ r ≤ Q ^ r₀ := pow_le_pow_right₀ hQ1.le hrr
  have hhh : costlh a ε N r ≤ costlh a ε N r₀ := costl_first_mono hb hQr hQrr
  obtain ⟨M, hMv, hMb⟩ := hdet a hb _ _ hhh
  refine ⟨M, fun m n => ?_, ?_⟩
  · -- the size of the matrix
    have hb1 := costl_first_bounds hb hQr
    have hb2 := costl_first_bounds hb (lt_of_lt_of_le hQr hQrr)
    have hq0 : (0 : ℝ) < q a (costlh a ε N r) := cost_q_pos_real hb _
    have hrat : (q a (costlh a ε N r₀) : ℝ) / q a (costlh a ε N r) ≤ (A + 1) * Q ^ (r₀ - r) := by
      rw [div_le_iff₀ hq0]
      calc (q a (costlh a ε N r₀) : ℝ) ≤ (A + 1) * Q ^ r₀ := hb2.2.2
        _ = (A + 1) * Q ^ (r₀ - r) * Q ^ r := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hrr]
        _ ≤ (A + 1) * Q ^ (r₀ - r) * q a (costlh a ε N r) :=
            mul_le_mul_of_nonneg_left hb1.2.1 (by positivity)
    have hQN : Q ^ (r₀ - r) ≤ N ^ (γ / 20) := by
      have hN0 : 0 < N := by linarith
      rw [hQdef, costlQ, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      have h1 := (mem_filter.1 hb₀).2.2.2.2
      have h2 := hbb.2.2.1
      have : (((r₀ - r : ℕ)) : ℝ) = (r₀ : ℝ) - r := by push_cast [hrr]; ring
      rw [this]
      simp only [hr, hr₀] at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      nlinarith
    calc |((M m n : ℤ) : ℝ)| ≤ C * q a (costlh a ε N r₀) / q a (costlh a ε N r) := hMb m n
      _ = C * ((q a (costlh a ε N r₀) : ℝ) / q a (costlh a ε N r)) := by ring
      _ ≤ C * ((A + 1) * Q ^ (r₀ - r)) := mul_le_mul_of_nonneg_left hrat hC.le
      _ ≤ C * ((A + 1) * N ^ (γ / 20)) := by gcongr
      _ = C * (A + 1) * Q ^ (0 : ℝ) * N ^ (γ / 20) := by rw [Real.rpow_zero]; ring
  · -- the coordinates
    have := hMv 1
    simp only [one_smul] at this
    exact this

end GelfondSarnak.PisotNumeration.COst
