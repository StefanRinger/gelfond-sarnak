import GelfondSarnak.LocalLaws.BlockRetLLocal

/-!
# Theorem `c:ostrowski-local` with a retained first-window function

Paper, Section `cllt:block-transfer` ("In the proof of Theorem `c:ostrowski-local`, keep the
retained factor through the upper elimination and lower pairings. Only its modulus bound and
`O(Q)` endpoints are used until the final cube. [...] The lower selection and last active draw
in that theorem, with Lemma `cllt:blockcube` at the final step, give a local bound"), in the
form `COstRetLocalStatement` (`LocalLaws/BlockTransferDefs.lean`): one copy per group
(`nS = 1`), an arbitrary bounded retained function `ret` of the first window `[0, h_1)` in the
distinguished group, and the integrated multi-stream cubes of `ret` as hypothesis.

The proof splits at `Θ₀ = 6/κ(1,1)`:

* `Θ ≤ Θ₀`: the four-test local estimate with the retained function (`brl_local_bounded`);
* `Θ > Θ₀`: the cube hypothesis with one stream, dimension one and offset zero makes the retained
  function pointwise `≪ Q^{-κ(1,1)Θ/8}` (`brl_ret_small`), and the original means are bounded by
  it (`brl_originalMean_le`).

`costRetLocal_holds : COstRetLocalStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst

/-- The offset law of one stream at offset zero. -/
lemma brl_dirac_law (Q : ℝ) :
    CubeOffsetLaw 1 Q 1 0 (Measure.dirac (fun _ : Fin 1 => (0 : ℝ))) := by
  refine ⟨inferInstance, by simp, ?_, fun j hj => absurd (by omega : j.val = 0) hj⟩
  rw [ae_dirac_eq]
  exact Filter.eventually_pure.2 fun j _ => rfl

/-- The lower value of the distinguished copy is bounded by its retained function. -/
lemma brl_lowerValue_le_ret (a : ℕ → ℕ) {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) {F : COstRFactors}
    (hF : F.Bounded) (v : ℝ) :
    ‖costrLowerValue a g₀ ε N g₀ F v‖ ≤
      ‖F.ret (costlWord a 0 (costlh a ε N 1) (alpha a * v))‖ := by
  unfold costrLowerValue
  rw [if_pos rfl, norm_mul, brl_win_one]
  have h1 : ‖∏ r ∈ costlDisc g₀ ε g₀, F.disc r (costlWin a ε N r (alpha a * v))‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun r _ => hF.1 _ _)
  calc ‖∏ r ∈ costlDisc g₀ ε g₀, F.disc r (costlWin a ε N r (alpha a * v))‖ *
      ‖F.ret (costlWord a 0 (costlh a ε N 1) (alpha a * v))‖ ≤
      1 * ‖F.ret (costlWord a 0 (costlh a ε N 1) (alpha a * v))‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := one_mul _

/-- Paper: Theorem `c:ostrowski-local` with a retained first-window function, for one copy
per group, as used in Section `cllt:block-transfer`. -/
theorem costRetLocal_holds : COstRetLocalStatement := by
  classical
  intro a A hb sh hnS d₀
  obtain ⟨ε₀, hε₀, hε₀1, hloc⟩ := brl_local_bounded a A hb sh hnS d₀
  refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hεlt hε₀1
  intro κ Ccube hκ
  set κ₁ : ℝ := κ 1 1 with hκ₁def
  have hκ₁ : 0 < κ₁ := hκ 1 1
  set Θ₀ : ℝ := 6 / κ₁ with hΘ₀def
  have hΘ₀ : 0 < Θ₀ := by positivity
  obtain ⟨C₁c, c₁, N₁, hc₁, hbd⟩ := hloc ε hε hεlt κ Ccube hκ Θ₀ hΘ₀
  set MB : ℝ := max sh.massBound 0 with hMB
  have hMB0 : 0 ≤ MB := le_max_right _ _
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  set K₂ : ℝ := (64 * (A + 1) ^ 3 * max (Ccube 1 1 1 0) 0) ^ (1 / 4 : ℝ) with hK₂
  have hK₂0 : 0 ≤ K₂ := Real.rpow_nonneg (by positivity) _
  set c : ℝ := min c₁ (κ₁ / 8) with hc
  have hc0 : 0 < c := lt_min hc₁ (by positivity)
  refine ⟨max C₁c 0 + MB * K₂, c, max N₁ 2, hc0, fun N hN => ?_⟩
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  set Q := costlQ ε N with hQdef
  have hQ1' : 1 < Q := Real.one_lt_rpow (by linarith) hε
  have hQ1 : 1 ≤ Q := hQ1'.le
  have hQ0 : 0 < Q := by linarith
  have hJ1 : 1 ≤ costlJ sh.g₀ ε := costl_J_pos sh.g₀ hε hε1
  intro data hyp tw htw f hf F hF Θ hΘ0 hcube
  have hmsum : ∑ ι, data.mass ι ≤ MB := hyp.mass_le.trans (le_max_left _ _)
  have hC0 : 0 ≤ max C₁c 0 + MB * K₂ := add_nonneg (le_max_right _ _) (mul_nonneg hMB0 hK₂0)
  by_cases hΘ : Θ ≤ Θ₀
  · -- bounded `Θ`: the local estimate
    have h := hbd N hN₁ data hyp tw htw f hf F hF Θ hΘ0 hΘ hcube
    refine h.trans ?_
    calc C₁c * Q ^ (-(c₁ * Θ)) ≤ max C₁c 0 * Q ^ (-(c₁ * Θ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)
      _ ≤ (max C₁c 0 + MB * K₂) * Q ^ (-(c * Θ)) := by
          refine mul_le_mul (le_add_of_nonneg_right (mul_nonneg hMB0 hK₂0))
            (cloc_rpow_anti hQ1 (mul_le_mul_of_nonneg_right (min_le_left _ _) hΘ0))
            (Real.rpow_nonneg hQ0.le _) hC0
  · -- large `Θ`: the retained function is small
    push Not at hΘ
    have hlarge : 6 ≤ κ₁ * Θ := by
      have := mul_lt_mul_of_pos_left hΘ hκ₁
      rw [hΘ₀def, mul_div_cancel₀ _ hκ₁.ne'] at this
      linarith
    set R := (F sh.g₀ sh.jstar).ret with hR
    have hR1 : ∀ w, ‖R w‖ ≤ 1 := (hF sh.g₀ sh.jstar).2
    have hcube1 : costrCubeM a (costlh a ε N 1) R (fun _ : Fin 1 => false) (fun _ => 0) 1 ≤
        Ccube 1 1 1 0 * Q ^ (-(κ₁ * Θ)) := by
      have h := hcube 1 1 le_rfl le_rfl hJ1 1 0 (fun _ => false) rfl
        (Measure.dirac (fun _ : Fin 1 => (0 : ℝ))) (brl_dirac_law Q)
      rwa [integral_dirac] at h
    have hq : (q a (costlh a ε N 1) : ℝ) ≤ (A + 1) * Q := by
      rw [costl_h_one]; exact (costl_first_bounds hb hQ1').2.2
    set η : ℝ := K₂ * Q ^ (-(κ₁ * Θ / 8)) with hη
    have hη0 : 0 ≤ η := mul_nonneg hK₂0 (Real.rpow_nonneg hQ0.le _)
    have hret : ∀ y, ‖R (costlWord a 0 (costlh a ε N 1) y)‖ ≤ η := fun y =>
      brl_ret_small hb hR1 hQ1 hq hcube1 hlarge y
    have hFl : ∀ i j y, ‖costrLowerValue a sh.g₀ ε N i (F i j) y‖ ≤ 1 :=
      fun i j y => brl_lowerValue_norm_le a sh.g₀ ε N i (hF i j) y
    have hX : ∀ ι, ‖cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw ι)
        (data.datum ι).P Prod.fst (costlUpperV a sh ε N) (f ι)
        (fun i j => costrLowerValue a sh.g₀ ε N i (F i j))‖ ≤ η := fun ι =>
      brl_originalMean_le _ _ _ _ _ _ _ (f ι) (fun b j y => (hf ι b j).2 y) _ hFl sh.g₀ sh.jstar
        (fun y => (brl_lowerValue_le_ret a sh.g₀ ε N (hF sh.g₀ sh.jstar) y).trans (hret _))
    calc ∑ ι, data.mass ι * ‖cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) (data.datum ι).step (tw ι)
          (data.datum ι).P Prod.fst (costlUpperV a sh ε N) (f ι)
          (fun i j => costrLowerValue a sh.g₀ ε N i (F i j))‖ ≤ ∑ ι, data.mass ι * η :=
          Finset.sum_le_sum fun ι _ => mul_le_mul_of_nonneg_left (hX ι) (data.mass_nonneg ι)
      _ = (∑ ι, data.mass ι) * η := by rw [Finset.sum_mul]
      _ ≤ MB * η := mul_le_mul_of_nonneg_right hmsum hη0
      _ = MB * K₂ * Q ^ (-(κ₁ * Θ / 8)) := by rw [hη]; ring
      _ ≤ (max C₁c 0 + MB * K₂) * Q ^ (-(c * Θ)) := by
          refine mul_le_mul (le_add_of_nonneg_left (le_max_right _ _))
            (cloc_rpow_anti hQ1 ?_) (Real.rpow_nonneg hQ0.le _) hC0
          have : c * Θ ≤ κ₁ / 8 * Θ := mul_le_mul_of_nonneg_right (min_le_right _ _) hΘ0
          linarith

end GelfondSarnak.LocalLaws
