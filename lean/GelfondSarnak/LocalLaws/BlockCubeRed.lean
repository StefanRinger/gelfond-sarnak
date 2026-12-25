import GelfondSarnak.LocalLaws.BlockCubeOne

/-!
# Block cube: reduction of the cube of order `J' + 1` to order one

Paper, Appendix `pisot-laws.tex`, proof of Lemma `cllt:blockcube`. Copied and adapted from
`PisotNumeration/COstKRedA.lean` (`costk_cubeProd_cons`, `costk_cubeA_eq`): the cube of order `J' + 1`
is written with its first direction `x` separated; for fixed `w ∈ [0,1)^{J'}` the cube product is
`B'(y) 𝒞B'(y + x)` with the streams `Fin r × (Fin J' → Bool)`, the offsets
`c'_{(j,ξ)} = c_j + ∑_l ξ_l w_l`, the frequencies `θ'_{(j,ξ)} = (-1)^{|ξ|} θ_j` and the end
functions `b'_{(j,ξ)} = 𝒞^{|ξ|} b_j`.

* `bc_cubeProd_cons`: the product identity;
* `bc_cubeA_eq`: `𝒜_{J'+1}(c) = ∫_w 𝒜₁(θ', b', c'(w))`;
* `bc_A1_reindex`: `𝒜₁` is invariant under relabelling the streams.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration ComplexConjugate
open scoped goldenRatio

local notation "λI" => COst.costkLam

variable {m : ℕ} (F : (Fin m → ℕ) → ℤ) (W : ℕ)

lemma bc_conj_H (n : ℕ) (θ : ℝ) (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (x : ℝ) :
    ccubeConj n (blockCubeH m F W θ b x) =
      blockCubeH m F W ((if Even n then 1 else -1) * θ) (fun v v' => ccubeConj n (b v v')) x := by
  unfold ccubeConj blockCubeH
  split_ifs
  · rw [one_mul]
  · rw [map_mul, COst.costk_conj_eR]; congr 2; ring

lemma bc_conj_prod {ι : Type*} [Fintype ι] (n : ℕ) (f : ι → ℂ) :
    ccubeConj n (∏ i, f i) = ∏ i, ccubeConj n (f i) := by
  unfold ccubeConj; split_ifs
  · rfl
  · exact map_prod _ _ _

lemma bc_conj_norm (n : ℕ) (z : ℂ) : ‖ccubeConj n z‖ = ‖z‖ := by
  unfold ccubeConj; split_ifs
  · rfl
  · exact Complex.norm_conj z

/-- The end functions of the reduced cube `b'_{(j,ξ)} = 𝒞^{|ξ|} b_j`. -/
def bcRb {r J : ℕ} (b : Fin r → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) :
    Fin r × (Fin J → Bool) → (Fin m → ℕ) → (Fin m → ℕ) → ℂ :=
  fun q v v' => ccubeConj (ccubeWeight q.2) (b q.1 v v')

lemma bc_Rb_norm {r J : ℕ} {b : Fin r → (Fin m → ℕ) → (Fin m → ℕ) → ℂ}
    (hb : ∀ j v v', ‖b j v v'‖ ≤ 1) (q : Fin r × (Fin J → Bool)) (v v' : Fin m → ℕ) :
    ‖bcRb (J := J) b q v v'‖ ≤ 1 := by
  unfold bcRb; rw [bc_conj_norm]; exact hb _ _ _

lemma bc_blockCubeB_eq {r : ℕ} (θ : Fin r → ℝ) (b : Fin r → (Fin m → ℕ) → (Fin m → ℕ) → ℂ)
    (c : Fin r → ℝ) (t : ℝ) : blockCubeB m F W θ b c t = bcB m F W θ b c t := rfl

/-- Paper: cllt:blockcube. The cube product with its first direction separated. -/
theorem bc_cubeProd_cons {r J : ℕ} (θ : Fin r → ℝ) (b : Fin r → (Fin m → ℕ) → (Fin m → ℕ) → ℂ)
    (c : Fin r → ℝ) (x : ℝ) (w : Fin J → ℝ) (y : ℝ) :
    ∏ ω : Fin (J + 1) → Bool, ccubeConj (ccubeWeight ω) (blockCubeB m F W θ b c
      (y + ∑ l, if ω l then (Fin.cons x w : Fin (J + 1) → ℝ) l else 0)) =
      bcB m F W (COst.costkRθ θ) (bcRb b) (COst.costkRc c w) y *
        conj (bcB m F W (COst.costkRθ θ) (bcRb b) (COst.costkRc c w) (y + x)) := by
  have hT : ∀ ξ : Fin J → Bool,
      ccubeConj (ccubeWeight (Fin.cons true ξ : Fin (J + 1) → Bool))
        (blockCubeB m F W θ b c (y + COst.costkVsum (Fin.cons true ξ : Fin (J + 1) → Bool)
          (Fin.cons x w : Fin (J + 1) → ℝ))) =
      conj (∏ j, blockCubeH m F W (COst.costkRθ θ (j, ξ)) (bcRb b (j, ξ))
        (y + x + COst.costkRc c w (j, ξ))) := by
    intro ξ
    simp only [COst.costk_weight_cons, COst.costk_vsum_cons, ↓reduceIte]
    rw [COst.costk_conj_succ]
    congr 1
    unfold blockCubeB
    rw [bc_conj_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [bc_conj_H]
    unfold COst.costkRθ COst.costkRc COst.costkSgn bcRb
    congr 1
    ring
  have hF : ∀ ξ : Fin J → Bool,
      ccubeConj (ccubeWeight (Fin.cons false ξ : Fin (J + 1) → Bool))
        (blockCubeB m F W θ b c (y + COst.costkVsum (Fin.cons false ξ : Fin (J + 1) → Bool)
          (Fin.cons x w : Fin (J + 1) → ℝ))) =
      ∏ j, blockCubeH m F W (COst.costkRθ θ (j, ξ)) (bcRb b (j, ξ))
        (y + COst.costkRc c w (j, ξ)) := by
    intro ξ
    simp only [COst.costk_weight_cons, COst.costk_vsum_cons, Bool.false_eq_true, ↓reduceIte,
      zero_add]
    unfold blockCubeB
    rw [bc_conj_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [bc_conj_H]
    unfold COst.costkRθ COst.costkRc COst.costkSgn bcRb
    congr 1
    ring
  have hB : ∀ t, bcB m F W (COst.costkRθ θ) (bcRb b) (COst.costkRc c w) t =
      ∏ ξ : Fin J → Bool, ∏ j, blockCubeH m F W (COst.costkRθ θ (j, ξ)) (bcRb b (j, ξ))
        (t + COst.costkRc c w (j, ξ)) := by
    intro t
    unfold bcB
    rw [Fintype.prod_prod_type, Finset.prod_comm]
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Bool) (fun p : Bool × (Fin J → Bool) =>
    ccubeConj (ccubeWeight (Fin.cons p.1 p.2 : Fin (J + 1) → Bool))
      (blockCubeB m F W θ b c (y + COst.costkVsum (Fin.cons p.1 p.2 : Fin (J + 1) → Bool)
        (Fin.cons x w : Fin (J + 1) → ℝ)))) _ (fun p => rfl)]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [hT, hF]
  rw [hB, hB, map_prod, mul_comm]

lemma bc_cubeInt_measurable {r J : ℕ} (θ : Fin r → ℝ)
    (b : Fin r → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (c : Fin r → ℝ) :
    Measurable fun z : Fin J → ℝ => ‖∫ x in Set.Ico (0 : ℝ) 1, ∏ ω : Fin J → Bool,
      ccubeConj (ccubeWeight ω) (blockCubeB m F W θ b c (x + ∑ l, if ω l then z l else 0))‖ := by
  have hP : Measurable fun q : (Fin J → ℝ) × ℝ => ∏ ω : Fin J → Bool,
      ccubeConj (ccubeWeight ω) (bcB m F W θ b c (q.2 + ∑ l, if ω l then q.1 l else 0)) := by
    refine Finset.measurable_prod _ fun ω _ => (COst.costk_ccubeConj_measurable _).comp ?_
    refine bc_B_measurable_comp m F W θ b (cf := fun _ => c) measurable_const
      (measurable_snd.add (Finset.measurable_sum _ fun l _ => ?_))
    by_cases hl : ω l
    · simp only [hl, ite_true]; exact (measurable_pi_apply l).comp measurable_fst
    · simp only [hl, Bool.false_eq_true, ite_false]; exact measurable_const
  exact (hP.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))).measurable.norm

lemma bc_cubeInt_le {r J : ℕ} (θ : Fin r → ℝ) (b : Fin r → (Fin m → ℕ) → (Fin m → ℕ) → ℂ)
    (hb : ∀ j v v', ‖b j v v'‖ ≤ 1) (c : Fin r → ℝ) (z : Fin J → ℝ) :
    ‖∫ x in Set.Ico (0 : ℝ) 1, ∏ ω : Fin J → Bool,
      ccubeConj (ccubeWeight ω) (blockCubeB m F W θ b c (x + ∑ l, if ω l then z l else 0))‖ ≤ 1 := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ico (0 : ℝ) 1) (C := 1)
    (f := fun x => ∏ ω : Fin J → Bool,
      ccubeConj (ccubeWeight ω) (blockCubeB m F W θ b c (x + ∑ l, if ω l then z l else 0)))
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) (fun x _ => by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => by
        rw [bc_conj_norm]; exact bc_B_norm m F W θ b hb c _)
  rwa [bc_vol_Ico, one_mul] at this

/-- Paper: cllt:blockcube. `𝒜_{J'+1}(c) = ∫_w 𝒜₁(θ', b', c'(w))`. -/
theorem bc_cubeA_eq {r J : ℕ} (θ : Fin r → ℝ) (b : Fin r → (Fin m → ℕ) → (Fin m → ℕ) → ℂ)
    (hb : ∀ j v v', ‖b j v v'‖ ≤ 1) (c : Fin r → ℝ) :
    blockCubeA m F W θ b c (J + 1) =
      ∫ w, bcA1 m F W (COst.costkRθ θ) (bcRb b) (COst.costkRc c w)
        ∂(Measure.pi fun _ : Fin J => λI) := by
  set Fz : (Fin (J + 1) → ℝ) → ℝ := fun z => ‖∫ x in Set.Ico (0 : ℝ) 1,
    ∏ ω : Fin (J + 1) → Bool, ccubeConj (ccubeWeight ω)
      (blockCubeB m F W θ b c (x + ∑ l, if ω l then z l else 0))‖ with hFz
  have hFm : Measurable Fz := bc_cubeInt_measurable F W θ b c
  have hres : (volume : Measure (Fin (J + 1) → ℝ)).restrict (fibCube (J + 1)) =
      Measure.pi fun _ => λI := by
    unfold fibCube; rw [volume_pi, Measure.restrict_pi_pi]
  unfold blockCubeA
  rw [hres]
  change ∫ z, Fz z ∂(Measure.pi fun _ => λI) = _
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (J + 1) => λI) 0
  rw [← (MeasurePreserving.symm _ hmp).integral_comp' Fz]
  have hint : Integrable (fun q => Fz ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm q))
      (λI.prod (Measure.pi fun _ : Fin J => λI)) :=
    Integrable.of_bound (hFm.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable 1
      (ae_of_all _ fun q => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact bc_cubeInt_le F W θ b hb c _)
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  change ∫ x, Fz (Fin.cons x w : Fin (J + 1) → ℝ) ∂λI = _
  unfold bcA1 bcI
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hFz]
  congr 2
  funext y
  exact bc_cubeProd_cons F W θ b c x w y

/-! ### Relabelling the streams -/

lemma bc_B_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (ε : ι ≃ ι') (θ : ι → ℝ)
    (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (c : ι → ℝ) (t : ℝ) :
    bcB m F W θ b c t = bcB m F W (θ ∘ ε.symm) (b ∘ ε.symm) (c ∘ ε.symm) t := by
  unfold bcB
  exact Fintype.prod_equiv ε _ _ fun i => by simp

lemma bc_A1_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (ε : ι ≃ ι') (θ : ι → ℝ)
    (b : ι → (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (c : ι → ℝ) :
    bcA1 m F W θ b c = bcA1 m F W (θ ∘ ε.symm) (b ∘ ε.symm) (c ∘ ε.symm) := by
  unfold bcA1 bcI
  simp only [bc_B_reindex F W ε θ b c]

end GelfondSarnak.LocalLaws
