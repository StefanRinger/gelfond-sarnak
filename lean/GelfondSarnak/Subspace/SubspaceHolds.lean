import GelfondSarnak.Subspace.Statement
import GelfondSarnak.Subspace.Places
import GelfondSarnak.Subspace.Vendor.DiophantineApproximation.SubspaceGeneralPosition
import GelfondSarnak.Subspace.Vendor.ArithmeticHeights.Northcott
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The fixed-form Subspace Theorem (Grieve–Wang, Theorem 2.1)

`subspace_holds : FixedFormSubspaceTheorem`, derived from Vojta's refinement of the Subspace Theorem
for forms in general position, `NumberField.exists_finset_submodule_of_generalProd_le`
(Bombieri–Gubler, Theorem 7.2.9), taken over from Subspace-Theorems (R. Stephan, Apache 2.0; see
`Vendor/NOTICE.md`).

Bridge: `F = K`, `w = id`; at each place the maximising subset `J_v` in general position, finitely
many choices `(J_v)_{v ∈ S}`; the factors `‖L_j‖_v` are a constant absorbed by `ε/2`, the points of
bounded height are finitely many lines (Northcott); the case `n = 0` is trivial.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Subspace

open NumberField Real

namespace SubspaceBridge

variable {K : Type*} [Field K] [NumberField K]

/-! ### The case `n = 0` -/

/-- In `ℙ⁰` every Weil function vanishes. -/
theorem weil_fin_one (v : Place K) (L x : Fin (0 + 1) → K) : weil (n := 0) v L x = 0 := by
  have h1 : placeNorm v x = placeAbs v (x 0) := by
    unfold placeNorm
    exact ciSup_unique (ι := Fin 1) (s := fun i => placeAbs v (x i))
  have h2 : placeNorm v L = placeAbs v (L 0) := by
    unfold placeNorm
    exact ciSup_unique (ι := Fin 1) (s := fun i => placeAbs v (L i))
  have h3 : L ⬝ᵥ x = L 0 * x 0 := by
    simp [dotProduct]
  unfold weil
  rw [h1, h2, h3, placeAbs_mul]
  by_cases hx : placeAbs v (x 0) = 0
  · simp [hx]
  by_cases hL : placeAbs v (L 0) = 0
  · simp [hL]
  rw [mul_comm (placeAbs v (x 0)), div_self (mul_ne_zero hL hx), Real.log_one]

/-- The theorem for `n = 0`: all Weil functions vanish, take `F = ∅`. -/
theorem case_zero (S : Finset (Place K)) (q : ℕ) (L : Fin q → Fin (0 + 1) → K) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ F : Finset (Submodule K (Fin (0 + 1) → K)), (∀ W ∈ F, W ≠ ⊤) ∧
      ∀ x : Fin (0 + 1) → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) → (∀ W ∈ F, x ∉ W) →
        ∑ v ∈ S, (⨆ J : {J : Finset (Fin q) // GeneralPosition L J},
            ∑ j ∈ J.1, weil v (L j) x) ≤
          (((0 : ℕ) : ℝ) + 1 + ε) * Height.logHeight x := by
  refine ⟨∅, by simp, fun x _ _ _ => ?_⟩
  have h : ∀ v ∈ S, (⨆ J : {J : Finset (Fin q) // GeneralPosition L J},
      ∑ j ∈ J.1, weil v (L j) x) = 0 := by
    intro v _
    simp only [weil_fin_one, Finset.sum_const_zero, Real.iSup_const_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_const_zero]
  exact mul_nonneg (by push_cast; linarith) (Height.logHeight_nonneg x)

/-! ### Places as absolute values -/

/-- The absolute value underlying a place. -/
def av : Place K → AbsoluteValue K ℝ
  | .inl w => w.1
  | .inr v => v.1

omit [NumberField K] in
/-- An infinite place takes the value `2` at `2`. -/
theorem infinitePlace_two (w : InfinitePlace K) : w.1 (2 : K) = 2 := by
  have h : w.1 (2 : K) = ‖w.embedding (2 : K)‖ := (InfinitePlace.norm_embedding_eq w 2).symm
  rw [h, map_ofNat]
  simp

/-- A finite place takes a value `≤ 1` at `2`. -/
theorem finitePlace_two_le (v : FinitePlace K) : v.1 (2 : K) ≤ 1 := by
  have h := FinitePlace.add_le v 1 1
  rw [map_one, max_self, one_add_one_eq_two] at h
  exact h

/-- No infinite place has the absolute value of a finite place. -/
theorem inf_ne_fin (w : InfinitePlace K) (v : FinitePlace K) : w.1 ≠ v.1 := by
  intro h
  have h1 := infinitePlace_two w
  have h2 := finitePlace_two_le v
  rw [h] at h1
  linarith

/-- Distinct places have distinct absolute values. -/
theorem av_injective : Function.Injective (av (K := K)) := by
  rintro (w | v) (w' | v') h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact absurd h (inf_ne_fin w v')
  · exact absurd h.symm (inf_ne_fin w' v)
  · exact congrArg Sum.inr (Subtype.ext h)

/-! ### General position -/

omit [NumberField K] in
/-- The empty family is in general position. -/
theorem gp_empty {n q : ℕ} (L : Fin q → Fin (n + 1) → K) : GeneralPosition L ∅ := by
  intro s hs _
  rw [Finset.subset_empty.mp hs]
  have : IsEmpty (∅ : Finset (Fin q)) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  exact linearIndependent_empty_type

omit [NumberField K] in
/-- General position of coefficient vectors gives general position of the dual forms
`x ↦ L j ⬝ᵥ x` (`dotProductEquiv` is injective; `Nat.card (Fin (n + 1)) = n + 1`). -/
theorem isGP_of_GP {n q : ℕ} (L : Fin q → Fin (n + 1) → K) (J : Finset (Fin q))
    (h : GeneralPosition L J) :
    Module.Dual.IsGeneralPosition K J (fun j => dotProductEquiv K (Fin (n + 1)) (L j)) := by
  intro s hs hcard
  rw [Nat.card_fin] at hcard
  exact (h s hs hcard).map' (dotProductEquiv K (Fin (n + 1))).toLinearMap
    (LinearEquiv.ker _)

/-! ### The subsets chosen at the places of `S` -/

open scoped Classical in
/-- The subset of forms at an absolute value, given a choice at every place of `S`. -/
def bset (S : Finset (Place K)) {n q : ℕ} (L : Fin q → Fin (n + 1) → K)
    (c : S → {J : Finset (Fin q) // GeneralPosition L J}) (u : AbsoluteValue K ℝ) :
    Finset (Fin q) :=
  if h : ∃ v : S, av v.1 = u then (c (Classical.choose h)).1 else ∅

/-- At a place of `S` the subset is the chosen one (`av` is injective). -/
theorem bset_av (S : Finset (Place K)) {n q : ℕ} (L : Fin q → Fin (n + 1) → K)
    (c : S → {J : Finset (Fin q) // GeneralPosition L J}) (v : Place K) (hv : v ∈ S) :
    bset S L c (av v) = (c ⟨v, hv⟩).1 := by
  have h : ∃ v' : S, av v'.1 = av v := ⟨⟨v, hv⟩, rfl⟩
  rw [bset, dite_eq_left h]
  have heq : Classical.choose h = ⟨v, hv⟩ := Subtype.ext (av_injective (Classical.choose_spec h))
  rw [heq]

/-- Every chosen subset is in general position. -/
theorem bset_gp (S : Finset (Place K)) {n q : ℕ} (L : Fin q → Fin (n + 1) → K)
    (c : S → {J : Finset (Fin q) // GeneralPosition L J}) (u : AbsoluteValue K ℝ) :
    GeneralPosition L (bset S L c u) := by
  unfold bset
  split_ifs with h
  · exact (c _).2
  · exact gp_empty L

/-! ### The central quantity in our normalisation -/

/-- A finite supremum of nonnegative reals commutes with powers. -/
theorem iSup_pow_eq' {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (m : ℕ) : (⨆ i, f i) ^ m = ⨆ i, f i ^ m := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := f)
  rw [← hj]
  apply le_antisymm
  · exact Finite.le_ciSup_of_le j le_rfl
  · refine ciSup_le fun i => pow_le_pow_left₀ (hf i) ?_ m
    rw [hj]
    exact Finite.le_ciSup_of_le i le_rfl

/-- `‖x‖_w = (max_j w(x_j))^{mult w}` at an infinite place. -/
theorem placeNorm_inl {ι : Type*} [Fintype ι] [Nonempty ι] (w : InfinitePlace K) (x : ι → K) :
    placeNorm (.inl w) x = (⨆ j, w (x j)) ^ w.mult := by
  rw [iSup_pow_eq' _ (fun j => apply_nonneg _ _)]
  rfl

/-- The central quantity of the vendored theorem with `F = K`, `w = id` and the forms
`x ↦ L j ⬝ᵥ x` is `∏_{v ∈ S} ∏_{j ∈ B_v} |L_j(x)|_v / ‖x‖_v` in our normalisation. -/
theorem generalProd_eq (S : Finset (Place K)) {n q : ℕ} (B : AbsoluteValue K ℝ → Finset (Fin q))
    (L : Fin q → Fin (n + 1) → K) (x : Fin (n + 1) → K) :
    NumberField.generalProd S.toLeft S.toRight (fun u => u) B
        (fun _ j => dotProductEquiv K (Fin (n + 1)) (L j)) x =
      ∏ v ∈ S, ∏ j ∈ B (av v), placeAbs v (L j ⬝ᵥ x) / placeNorm v x := by
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := S)]
  rw [Finset.prod_disjSum, NumberField.generalProd]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl (fun w _ => ?_)
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [div_pow, placeNorm_inl]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, dotProductEquiv_apply_apply]
    rfl
  · rfl

/-! ### The main estimate -/

/-- `λ_{L,v}(x) = log ‖L‖_v − log (|L(x)|_v / ‖x‖_v)`. -/
theorem weil_eq {n : ℕ} (v : Place K) {L x : Fin (n + 1) → K} (hL : L ≠ 0) (hx : x ≠ 0)
    (hLx : L ⬝ᵥ x ≠ 0) :
    weil v L x = log (placeNorm v L) - log (placeAbs v (L ⬝ᵥ x) / placeNorm v x) := by
  have h1 := placeNorm_pos v hx
  have h2 := placeNorm_pos v hL
  have h3 := placeAbs_pos v hLx
  unfold weil
  rw [Real.log_div (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
    Real.log_div h3.ne' h1.ne']
  ring

/-- The coefficient factors at `v` are bounded by a constant independent of `J`. -/
theorem sum_log_placeNorm_le {n q : ℕ} (v : Place K) (L : Fin q → Fin (n + 1) → K)
    (hL : ∀ j, L j ≠ 0) (J : Finset (Fin q)) :
    ∑ j ∈ J, log (placeNorm v (L j)) ≤ ∑ j, log (max 1 (placeNorm v (L j))) := by
  calc ∑ j ∈ J, log (placeNorm v (L j)) ≤ ∑ j ∈ J, log (max 1 (placeNorm v (L j))) :=
        Finset.sum_le_sum fun j _ => Real.log_le_log (placeNorm_pos v (hL j)) (le_max_right _ _)
    _ ≤ ∑ j, log (max 1 (placeNorm v (L j))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => Real.log_nonneg (le_max_left _ _))

/-- The sum of Weil functions is at most a constant minus the log of the local factors. -/
theorem sum_weil_le {n q : ℕ} (S : Finset (Place K)) (L : Fin q → Fin (n + 1) → K)
    (hL : ∀ j, L j ≠ 0) (B : Place K → Finset (Fin q)) {x : Fin (n + 1) → K} (hx : x ≠ 0)
    (hLx : ∀ j, L j ⬝ᵥ x ≠ 0) :
    ∑ v ∈ S, ∑ j ∈ B v, weil v (L j) x ≤
      (∑ v ∈ S, ∑ j, log (max 1 (placeNorm v (L j)))) -
        log (∏ v ∈ S, ∏ j ∈ B v, placeAbs v (L j ⬝ᵥ x) / placeNorm v x) := by
  have hg : ∀ v j, 0 < placeAbs v (L j ⬝ᵥ x) / placeNorm v x := fun v j =>
    div_pos (placeAbs_pos v (hLx j)) (placeNorm_pos v hx)
  have hlog : log (∏ v ∈ S, ∏ j ∈ B v, placeAbs v (L j ⬝ᵥ x) / placeNorm v x) =
      ∑ v ∈ S, ∑ j ∈ B v, log (placeAbs v (L j ⬝ᵥ x) / placeNorm v x) := by
    rw [Real.log_prod (fun v _ => (Finset.prod_pos fun j _ => hg v j).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_prod (fun j _ => (hg v j).ne')
  rw [hlog, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.sum_congr rfl fun j _ => weil_eq v (hL j) hx (hLx j), Finset.sum_sub_distrib]
  linarith [sum_log_placeNorm_le v L hL (B v)]

/-- The theorem for `n ≥ 1`, from `NumberField.exists_finset_submodule_of_generalProd_le` with
`ε / 2` for every choice of subsets, plus the lines of height `≤ exp (2a/ε)` (Northcott). -/
theorem main_case (S : Finset (Place K)) (n q : ℕ) (hn : 1 ≤ n)
    (L : Fin q → Fin (n + 1) → K) (hL : ∀ j, L j ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset (Submodule K (Fin (n + 1) → K)), (∀ W ∈ F, W ≠ ⊤) ∧
      ∀ x : Fin (n + 1) → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) → (∀ W ∈ F, x ∉ W) →
        ∑ v ∈ S, (⨆ J : {J : Finset (Fin q) // GeneralPosition L J},
            ∑ j ∈ J.1, weil v (L j) x) ≤
          ((n : ℝ) + 1 + ε) * Height.logHeight x := by
  classical
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hfam : ∀ c : S → {J : Finset (Fin q) // GeneralPosition L J},
      ∃ T : Finset (Submodule K (Fin (n + 1) → K)), (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ x : Fin (n + 1) → K, x ≠ 0 →
          (∏ v ∈ S, ∏ j ∈ bset S L c (av v), placeAbs v (L j ⬝ᵥ x) / placeNorm v x) ≤
            Height.mulHeight x ^ (-(((n + 1 : ℕ) : ℝ)) - ε / 2) → ∃ W ∈ T, x ∈ W := by
    intro c
    obtain ⟨T, hT1, hT2⟩ := NumberField.exists_finset_submodule_of_generalProd_le
      (ι := Fin (n + 1)) (κ := Fin q) S.toLeft S.toRight (fun u => u)
      (fun v _ => AbsoluteValue.liesOver_self v.1) (fun v _ => AbsoluteValue.liesOver_self v.1)
      (bset S L c) (fun _ j => dotProductEquiv K (Fin (n + 1)) (L j))
      (fun v _ => isGP_of_GP L _ (bset_gp S L c _))
      (fun v _ => isGP_of_GP L _ (bset_gp S L c _)) (half_pos hε)
    refine ⟨T, hT1, fun x hx hle => hT2 x hx ?_⟩
    rw [generalProd_eq, Fintype.card_fin]
    exact hle
  choose T hT1 hT2 using hfam
  set a : ℝ := ∑ v ∈ S, ∑ j, log (max 1 (placeNorm v (L j))) with ha
  set Q₀ : ℝ := exp (2 * a / ε) with hQ₀
  have hNor : {P : Projectivization K (Fin (n + 1) → K) | P.mulHeight ≤ Q₀}.Finite :=
    Projectivization.finite_setOfPred_mulHeight_le Q₀
  set Tsmall : Finset (Submodule K (Fin (n + 1) → K)) :=
    (hNor.image Projectivization.submodule).toFinset with hTsmall
  refine ⟨Tsmall ∪ Finset.univ.biUnion T, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_union.1 hW with hW | hW
    · rw [hTsmall, Set.Finite.mem_toFinset] at hW
      obtain ⟨P, -, rfl⟩ := hW
      intro h
      have h1 : Module.finrank K P.submodule = 1 := by
        rw [Projectivization.submodule_eq]
        exact finrank_span_singleton P.rep_nonzero
      rw [h, finrank_top, Module.finrank_fin_fun] at h1
      omega
    · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 hW
      exact hT1 c W hc
  · intro x hx hLx hxF
    refine le_of_not_gt fun hlt => ?_
    have hmax : ∀ v : Place K, ∃ J : {J : Finset (Fin q) // GeneralPosition L J},
        ∑ j ∈ J.1, weil v (L j) x =
          ⨆ J : {J : Finset (Fin q) // GeneralPosition L J}, ∑ j ∈ J.1, weil v (L j) x := by
      intro v
      have : Nonempty {J : Finset (Fin q) // GeneralPosition L J} := ⟨⟨∅, gp_empty L⟩⟩
      exact exists_eq_ciSup_of_finite
    choose cm hcm using hmax
    set c : S → {J : Finset (Fin q) // GeneralPosition L J} := fun v => cm v.1 with hc
    have hsum : ∑ v ∈ S, (⨆ J : {J : Finset (Fin q) // GeneralPosition L J},
        ∑ j ∈ J.1, weil v (L j) x) = ∑ v ∈ S, ∑ j ∈ bset S L c (av v), weil v (L j) x := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [bset_av S L c v hv]
      exact (hcm v).symm
    set G : ℝ := ∏ v ∈ S, ∏ j ∈ bset S L c (av v), placeAbs v (L j ⬝ᵥ x) / placeNorm v x
      with hG
    have hGpos : 0 < G := Finset.prod_pos fun v _ => Finset.prod_pos fun j _ =>
      div_pos (placeAbs_pos v (hLx j)) (placeNorm_pos v hx)
    have hle := sum_weil_le S L hL (fun v => bset S L c (av v)) hx hLx
    set h := Height.logHeight x with hh
    have hlogG : log G < a - ((n : ℝ) + 1 + ε) * h := by
      rw [hsum] at hlt
      linarith
    have hHpos : 0 < Height.mulHeight x := Height.mulHeight_pos x
    have hHlog : log (Height.mulHeight x) = h := (Height.logHeight_eq_log_mulHeight x).symm
    rcases le_or_gt h (2 * a / ε) with hsmall | hlarge
    · have hQ : Height.mulHeight x ≤ Q₀ := by
        rw [← Real.exp_log hHpos, hHlog]
        exact Real.exp_le_exp.mpr hsmall
      have hmem : (Projectivization.mk K x hx).submodule ∈ Tsmall := by
        rw [hTsmall, Set.Finite.mem_toFinset]
        exact ⟨Projectivization.mk K x hx, by simpa [Projectivization.mulHeight_mk] using hQ, rfl⟩
      have hxmem : x ∈ (Projectivization.mk K x hx).submodule := by
        rw [Projectivization.submodule_mk]
        exact Submodule.mem_span_singleton_self x
      exact hxF _ (Finset.mem_union_left _ hmem) hxmem
    · have ha' : a < ε / 2 * h := by
        rw [div_lt_iff₀ hε] at hlarge
        linarith
      have hGle : G ≤ Height.mulHeight x ^ (-(((n + 1 : ℕ) : ℝ)) - ε / 2) := by
        rw [Real.rpow_def_of_pos hHpos, hHlog, ← Real.exp_log hGpos]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        linarith
      obtain ⟨W, hW, hxW⟩ := hT2 c x hx hGle
      exact hxF W (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hW⟩))
        hxW

end SubspaceBridge

/-- **The fixed-form Subspace Theorem** (Grieve–Wang, Theorem 2.1). The distinctness hypothesis
is not needed: general position already excludes proportional forms in a chosen subset. -/
theorem subspace_holds : FixedFormSubspaceTheorem := by
  intro K _ _ S n q L hL _ ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact SubspaceBridge.case_zero S q L ε hε
  · exact SubspaceBridge.main_case S n q hn L hL ε hε

end GelfondSarnak.Subspace
