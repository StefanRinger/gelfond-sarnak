import GelfondSarnak.LocalLaws.BlockCubeMove

/-!
# Block cube: the block classes form a system of classes

Paper, Appendix `pisot-laws.tex`, Lemma `cllt:fibonacci-block-averaging` (first paragraph) and
the proof of Lemma `cllt:blockcube`: the moves at separated centres act on disjoint windows, so
they commute and the joint move is the union of the single moves.

* `bc_multi`: the digits after the joint move at all centres of `T`;
* `bc_classes`: `FibClasses 3 K (fun k => bcCls p (k - 1) c)`.

The Fib centre `k` corresponds to the COst centre `κ = k - 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration
open scoped goldenRatio

variable {R : ℕ}

lemma bc_win_disj {p : BcPar} {k k' : ℕ} (hk : p.E₁ + 2 ≤ k) (hk' : p.E₁ + 2 ≤ k')
    (h : k + 2 * p.E₁ ≤ k' ∨ k' + 2 * p.E₁ ≤ k) {j : ℕ} (hj : k - 1 - p.E₁ ≤ j ∧ j < k - 1 + p.E₁) :
    ¬ (k' - 1 - p.E₁ ≤ j ∧ j < k' - 1 + p.E₁) := by
  omega

/-- Paper: cllt:blockcube. The joint move at the separated centres of `T` is the union of the
single moves. -/
theorem bc_multi {m : ℕ} {p : BcPar} {c : Fin (R + 1) → ℝ} {u : Fin 3 → ℝ}
    (A : ℕ → Fin 3 → ℤ) (T : Finset ℕ) (hp : ∀ k ∈ T, BcOK m p (k - 1))
    (hsep : ∀ k ∈ T, ∀ k' ∈ T, k ≠ k' → k + 2 * p.E₁ ≤ k' ∨ k' + 2 * p.E₁ ≤ k)
    (hA : ∀ k ∈ T, A k ∈ bcCls p (k - 1) c u) :
    (∀ s b j, (∀ k ∈ T, ¬ (k - 1 - p.E₁ ≤ j ∧ j < k - 1 + p.E₁)) →
      bcD c (fibShift u (∑ k ∈ T, A k)) s b j = bcD c u s b j) ∧
    (∀ k ∈ T, ∀ s b j, k - 1 - p.E₁ ≤ j → j < k - 1 + p.E₁ →
      bcD c (fibShift u (∑ k ∈ T, A k)) s b j = bcD c (fibShift u (A k)) s b j) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun s b j _ => by rw [sum_empty, fibavg_shift_zero], fun k hk => absurd hk (notMem_empty k)⟩
  | insert k₀ T hk₀ ih =>
    have hpT : ∀ k ∈ T, BcOK m p (k - 1) := fun k hk => hp k (mem_insert_of_mem hk)
    obtain ⟨ih1, ih2⟩ := ih hpT (fun k hk k' hk' => hsep k (mem_insert_of_mem hk) k'
      (mem_insert_of_mem hk')) (fun k hk => hA k (mem_insert_of_mem hk))
    have hp0 := hp k₀ (mem_insert_self _ _)
    have hk0E : p.E₁ + 2 ≤ k₀ := by have := hp0.hκ; omega
    have hkE : ∀ k ∈ T, p.E₁ + 2 ≤ k := fun k hk => by have := (hpT k hk).hκ; omega
    have hsep0 : ∀ k ∈ T, k₀ + 2 * p.E₁ ≤ k ∨ k + 2 * p.E₁ ≤ k₀ := fun k hk =>
      hsep k₀ (mem_insert_self _ _) k (mem_insert_of_mem hk) fun h => hk₀ (h ▸ hk)
    set u' := fibShift u (∑ k ∈ T, A k) with hu'
    have hagree : ∀ s b j, k₀ - 1 - p.E₁ ≤ j → j < k₀ - 1 + p.E₁ →
        bcD c u' s b j = bcD c u s b j := fun s b j h1 h2 =>
      ih1 s b j fun k hk => bc_win_disj hk0E (hkE k hk) (hsep0 k hk) ⟨h1, h2⟩
    have hA0 := hA k₀ (mem_insert_self _ _)
    have hA0' : A k₀ ∈ bcCls p (k₀ - 1) c u' := by
      rw [bc_cls_congr hp0 hagree]; exact hA0
    have hsum : fibShift u (∑ k ∈ insert k₀ T, A k) = fibShift u' (A k₀) := by
      rw [sum_insert hk₀, hu', fibavg_shift_shift, add_comm]
    rw [hsum]
    refine ⟨fun s b j hj => ?_, fun k hk s b j h1 h2 => ?_⟩
    · rw [bc_move_out hp0 hA0' s b j (hj k₀ (mem_insert_self _ _))]
      exact ih1 s b j fun k hk => hj k (mem_insert_of_mem hk)
    · rcases mem_insert.mp hk with rfl | hk
      · exact bc_move_det hp0 hA0 hagree s b j h1 h2
      · rw [bc_move_out hp0 hA0' s b j (bc_win_disj (hkE k hk) hk0E
          ((hsep0 k hk).symm) ⟨h1, h2⟩)]
        exact ih2 k hk s b j h1 h2

/-! ### Measurability -/

lemma bc_vert_measurable (c : Fin (R + 1) → ℝ) (s : Fin (R + 1)) (b : Bool) :
    Measurable fun u : Fin 3 → ℝ => bcVert c u s b := by
  unfold bcVert
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] <;> fun_prop

lemma bc_D_measurable (c : Fin (R + 1) → ℝ) (s : Fin (R + 1)) (b : Bool) (j : ℕ) :
    Measurable fun u : Fin 3 → ℝ => bcD c u s b j :=
  (COst.costk_circDigit_measurable fibOneA_bounded j).comp (bc_vert_measurable c s b)

/-- The digits below `N` as a point of a countable discrete space. -/
def bcTrunc (N : ℕ) (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) : Fin (R + 1) → Bool → Fin N → ℕ :=
  fun s b j => bcD c u s b j

/-- The extension by zero. -/
def bcExt {N : ℕ} (g : Fin (R + 1) → Bool → Fin N → ℕ) : Fin (R + 1) → Bool → ℕ → ℕ :=
  fun s b j => if h : j < N then g s b ⟨j, h⟩ else 0

lemma bc_trunc_measurable (N : ℕ) (c : Fin (R + 1) → ℝ) :
    Measurable (bcTrunc N c) :=
  Measurable.of_eval fun s => Measurable.of_eval fun b =>
    Measurable.of_eval fun j => bc_D_measurable c s b j

lemma bc_ext_trunc {N : ℕ} (c : Fin (R + 1) → ℝ) (u : Fin 3 → ℝ) (s : Fin (R + 1)) (b : Bool)
    (j : ℕ) (hj : j < N) : bcExt (bcTrunc N c u) s b j = bcD c u s b j := by
  simp [bcExt, bcTrunc, hj]

lemma bc_fw_measurable {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) (c : Fin (R + 1) → ℝ) :
    MeasurableSet {u : Fin 3 → ℝ | bcFw p κ (bcD c u)} := by
  have : {u : Fin 3 → ℝ | bcFw p κ (bcD c u)} =
      bcTrunc (κ + p.E₁) c ⁻¹' {g | bcFw p κ (bcExt g)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact bc_fw_congr p κ hp.hU' hp.hU hp.hE fun s b j _ h2 => (bc_ext_trunc c u s b j h2).symm
  rw [this]
  exact bc_trunc_measurable _ c (Set.to_countable _).measurableSet

lemma bc_bw_measurable {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) (c : Fin (R + 1) → ℝ) :
    MeasurableSet {u : Fin 3 → ℝ | bcBw p κ (bcD c u)} := by
  have : {u : Fin 3 → ℝ | bcBw p κ (bcD c u)} =
      bcTrunc (κ + p.E₁) c ⁻¹' {g | bcBw p κ (bcExt g)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact bc_bw_congr p κ hp.hU' hp.hU hp.hE fun s b j _ h2 => (bc_ext_trunc c u s b j h2).symm
  rw [this]
  exact bc_trunc_measurable _ c (Set.to_countable _).measurableSet

lemma bc_cls_measurable {m : ℕ} {p : BcPar} {κ : ℕ} (hp : BcOK m p κ) (c : Fin (R + 1) → ℝ)
    (S : Finset (Fin 3 → ℤ)) : MeasurableSet {u : Fin 3 → ℝ | bcCls p κ c u = S} := by
  classical
  have hF := bc_fw_measurable hp c
  have hB := bc_bw_measurable hp c
  have : {u : Fin 3 → ℝ | bcCls p κ c u = S} =
      ({u | bcFw p κ (bcD c u)} ∩ {_u | ({0, bcVec κ} : Finset (Fin 3 → ℤ)) = S}) ∪
      ({u | bcFw p κ (bcD c u)}ᶜ ∩ {u | bcBw p κ (bcD c u)} ∩
        {_u | ({0, -bcVec κ} : Finset (Fin 3 → ℤ)) = S}) ∪
      ({u | bcFw p κ (bcD c u)}ᶜ ∩ {u | bcBw p κ (bcD c u)}ᶜ ∩
        {_u | ({0} : Finset (Fin 3 → ℤ)) = S}) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, bcCls]
    split_ifs with h1 h2 <;> tauto
  rw [this]
  exact ((hF.inter (MeasurableSet.const _)).union ((hF.compl.inter hB).inter
    (MeasurableSet.const _))).union ((hF.compl.inter hB.compl).inter (MeasurableSet.const _))

/-! ### The system of classes -/

/-- Paper: cllt:fibonacci-block-averaging, cllt:blockcube. The block classes at separated
centres form a system of classes. -/
theorem bc_classes {m : ℕ} {p : BcPar} (K : Finset ℕ) (hp : ∀ k ∈ K, BcOK m p (k - 1))
    (hsep : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → k + 2 * p.E₁ ≤ k' ∨ k' + 2 * p.E₁ ≤ k)
    (c : Fin (R + 1) → ℝ) : FibClasses 3 K (fun k => bcCls p (k - 1) c) where
  zero_mem k _ u := bc_cls_zero_mem p (k - 1) c u
  periodic k _ u n := by unfold bcCls; rw [bc_D_add_int]
  measurable k hk S := bc_cls_measurable (hp k hk) c S
  shift k hk u a ha := bc_cls_shift (hp k hk) ha
  commute k hk k' hk' hne u a ha := by
    have hkE : p.E₁ + 2 ≤ k := by have := (hp k hk).hκ; omega
    have hk'E : p.E₁ + 2 ≤ k' := by have := (hp k' hk').hκ; omega
    exact bc_cls_congr (hp k' hk') fun s b j h1 h2 => bc_move_out (hp k hk) ha s b j
      (bc_win_disj hk'E hkE (hsep k' hk' k hk (Ne.symm hne)) ⟨h1, h2⟩)

end GelfondSarnak.LocalLaws
