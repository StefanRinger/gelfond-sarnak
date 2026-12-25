import GelfondSarnak.Subspace.Statement

/-!
# Places, S-units and heights (bookkeeping for `c:small-coefficients`)

Paper, proof of Lemma `c:small-coefficients`: "Outside the fixed places,
`∑_w |log|x_i|_w| ≤ 2h(a_i) = o(H)`" and the height comparisons of tuples `x_i = a_i u_i`.
`sPlaces S` is the set of all infinite places together with the finite places in `S`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Subspace

open NumberField Real Height

variable {K : Type*} [Field K] [NumberField K]

/-- `u` is a unit at every finite place outside `S`. -/
def IsSUnit (S : Finset (FinitePlace K)) (u : K) : Prop := ∀ v : FinitePlace K, v ∉ S → v u = 1

/-- All infinite places together with the finite places in `S`. -/
def sPlaces (S : Finset (FinitePlace K)) : Finset (Place K) := Finset.univ.disjSum S

private lemma log_le_posLog' (x : ℝ) : log x ≤ log⁺ x := by
  rw [posLog_apply]
  exact le_max_right _ _

private lemma sum_sPlaces (S : Finset (FinitePlace K)) (f : Place K → ℝ) :
    ∑ v ∈ sPlaces S, f v = ∑ w : InfinitePlace K, f (.inl w) + ∑ v ∈ S, f (.inr v) := by
  simp [sPlaces, Finset.sum_disjSum]

private lemma exists_finset_eq_one {a : K} (ha : a ≠ 0) :
    ∃ T : Finset (FinitePlace K), ∀ v, v ∉ T → v a = 1 := by
  have h : (Function.mulSupport fun w : FinitePlace K => w a).Finite :=
    FinitePlace.hasFiniteMulSupport ha
  refine ⟨h.toFinset, fun v hv => ?_⟩
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport, not_not] at hv
  exact hv

/-- Product formula with the finite part written as a `Finset` sum. -/
private lemma pf_finset {a : K} (ha : a ≠ 0) (T : Finset (FinitePlace K))
    (hT : ∀ v, v ∉ T → v a = 1) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * log (w a)) + ∑ v ∈ T, log (v a) = 0 := by
  have h := NumberField.prod_abs_eq_one ha
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun v hv => by
    by_contra h'
    exact hv (hT v h'))] at h
  have h2 := congrArg Real.log h
  rw [Real.log_mul, Real.log_prod, Real.log_prod] at h2
  · simpa [Real.log_pow] using h2
  · exact fun v _ => (FinitePlace.pos_iff.mpr ha).ne'
  · exact fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr ha) _).ne'
  · exact (Finset.prod_pos fun w _ => pow_pos (InfinitePlace.pos_iff.mpr ha) _).ne'
  · exact (Finset.prod_pos fun v _ => FinitePlace.pos_iff.mpr ha).ne'

private lemma inf_posLog_nonneg (a : K) :
    0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (w a) :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

private lemma inf_add_sum_posLog_le {a : K} (ha : a ≠ 0) (T : Finset (FinitePlace K)) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (w a)) + ∑ v ∈ T, log⁺ (v a) ≤
      logHeight₁ a := by
  classical
  rw [NumberField.logHeight₁_eq]
  gcongr
  obtain ⟨T', hT'⟩ := exists_finset_eq_one ha
  rw [finsum_eq_sum_of_support_subset (s := T ∪ T') _ ?_]
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => posLog_nonneg)
  · intro v hv
    simp only [Function.mem_support] at hv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
    right
    by_contra h
    exact hv (by rw [hT' v h, posLog_one])

private lemma iSup_pow_eq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (n : ℕ) : (⨆ i, f i) ^ n = ⨆ i, f i ^ n := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := f)
  rw [← hj]
  apply le_antisymm
  · exact Finite.le_ciSup_of_le j le_rfl
  · refine ciSup_le fun i => pow_le_pow_left₀ (hf i) ?_ n
    rw [hj]
    exact Finite.le_ciSup_of_le i le_rfl

private lemma mulHeight_prod_le {ι κ : Type*} [Fintype ι] (s : Finset κ) (z : κ → ι → K) :
    mulHeight (∏ j ∈ s, z j) ≤ ∏ j ∈ s, mulHeight (z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mulHeight_one]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (mulHeight_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (mulHeight_pos _).le)


theorem placeAbs_mul (v : Place K) (x y : K) :
    placeAbs v (x * y) = placeAbs v x * placeAbs v y := by
  rcases v with w | v
  · simp [placeAbs, mul_pow]
  · simp [placeAbs]

theorem placeAbs_nonneg (v : Place K) (x : K) : 0 ≤ placeAbs v x := by
  rcases v with w | v
  · exact pow_nonneg (apply_nonneg _ _) _
  · exact apply_nonneg _ _

theorem placeAbs_pos (v : Place K) {x : K} (hx : x ≠ 0) : 0 < placeAbs v x := by
  rcases v with w | v
  · exact pow_pos (InfinitePlace.pos_iff.mpr hx) _
  · exact FinitePlace.pos_iff.mpr hx

@[simp] theorem placeAbs_zero (v : Place K) : placeAbs v 0 = 0 := by
  rcases v with w | v
  · simp [placeAbs, InfinitePlace.mult_ne_zero]
  · simp [placeAbs]

@[simp] theorem placeAbs_one (v : Place K) : placeAbs v 1 = 1 := by
  rcases v with w | v
  · simp [placeAbs]
  · simp [placeAbs]

theorem placeAbs_neg (v : Place K) (x : K) : placeAbs v (-x) = placeAbs v x := by
  rcases v with w | v
  · simp [placeAbs, show w (-x) = w x from w.1.map_neg x]
  · simp [placeAbs]

theorem le_placeNorm {ι : Type*} [Fintype ι] (v : Place K) (x : ι → K) (i : ι) :
    placeAbs v (x i) ≤ placeNorm v x := by
  exact Finite.le_ciSup_of_le i le_rfl

theorem placeNorm_pos {ι : Type*} [Fintype ι] (v : Place K) {x : ι → K} (hx : x ≠ 0) :
    0 < placeNorm v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (placeAbs_pos v hi) (le_placeNorm v x i)

/-- `‖x‖_v` is attained at some coordinate. -/
theorem exists_placeNorm_eq {ι : Type*} [Fintype ι] [Nonempty ι] (v : Place K) (x : ι → K) :
    ∃ i, placeAbs v (x i) = placeNorm v x := by
  exact exists_eq_ciSup_of_finite

/-- Product formula restricted to the `S`-places for an `S`-unit. -/
theorem sum_log_placeAbs_of_isSUnit {S : Finset (FinitePlace K)} {u : K} (hu : IsSUnit S u)
    (hu0 : u ≠ 0) : ∑ v ∈ sPlaces S, log (placeAbs v u) = 0 := by
  rw [sum_sPlaces]
  simp only [placeAbs, Real.log_pow]
  exact pf_finset hu0 S (fun v hv => hu v hv)

/-- The `S`-part of `∑_v log |a|_v` is bounded by the height:
`|∑_{v ∈ S'} log |a|_v| ≤ h(a)` for `a ≠ 0`. -/
theorem abs_sum_log_placeAbs_le (S : Finset (FinitePlace K)) {a : K} (ha : a ≠ 0) :
    |∑ v ∈ sPlaces S, log (placeAbs v a)| ≤ logHeight₁ a := by
  classical
  obtain ⟨T', hT'⟩ := exists_finset_eq_one ha
  have hpf := pf_finset ha (S ∪ T') (fun v hv => hT' v (fun h => hv (Finset.mem_union_right _ h)))
  rw [← Finset.sum_sdiff (Finset.subset_union_left (s₂ := T'))] at hpf
  have hL1 := inf_add_sum_posLog_le ha S
  have hL2 := inf_add_sum_posLog_le ha ((S ∪ T') \ S)
  have hinf := inf_posLog_nonneg a
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w a) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (w a) :=
    Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (log_le_posLog' _) (Nat.cast_nonneg _))
  have e2 : ∀ T : Finset (FinitePlace K), ∑ v ∈ T, log (v a) ≤ ∑ v ∈ T, log⁺ (v a) :=
    fun T => Finset.sum_le_sum (fun v _ => log_le_posLog' _)
  have e3 := e2 S
  have e4 := e2 ((S ∪ T') \ S)
  have e5 : ∀ T : Finset (FinitePlace K), 0 ≤ ∑ v ∈ T, log⁺ (v a) :=
    fun T => Finset.sum_nonneg (fun _ _ => posLog_nonneg)
  have e6 := e5 S
  have e7 := e5 ((S ∪ T') \ S)
  rw [sum_sPlaces]
  simp only [placeAbs, Real.log_pow]
  rw [abs_le]
  constructor <;> linarith

/-- For an `S`-unit `u` and `a ≠ 0`: `|∑_{v ∈ S'} log |a u|_v| ≤ h(a)`. -/
theorem abs_sum_log_placeAbs_mul_le {S : Finset (FinitePlace K)} {a u : K} (ha : a ≠ 0)
    (hu : IsSUnit S u) (hu0 : u ≠ 0) :
    |∑ v ∈ sPlaces S, log (placeAbs v (a * u))| ≤ logHeight₁ a := by
  have h : ∑ v ∈ sPlaces S, log (placeAbs v (a * u)) =
      ∑ v ∈ sPlaces S, log (placeAbs v a) + ∑ v ∈ sPlaces S, log (placeAbs v u) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [placeAbs_mul, Real.log_mul (placeAbs_pos v ha).ne' (placeAbs_pos v hu0).ne']
  rw [h, sum_log_placeAbs_of_isSUnit hu hu0, add_zero]
  exact abs_sum_log_placeAbs_le S ha

/-- The height of `(a_i u_i)_i` exceeds its `S`-part by at most `∑ h(a_i)`. -/
theorem logHeight_le_sum_log_placeNorm_add {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Finset (FinitePlace K)} (a u : ι → K) (ha : ∀ i, a i ≠ 0) (hu : ∀ i, IsSUnit S (u i))
    (hu0 : ∀ i, u i ≠ 0) :
    logHeight (fun i => a i * u i) ≤
      ∑ v ∈ sPlaces S, log (placeNorm v (fun i => a i * u i)) + ∑ i, logHeight₁ (a i) := by
  classical
  set y : ι → K := fun i => a i * u i with hy_def
  have hy : ∀ i, y i ≠ 0 := fun i => mul_ne_zero (ha i) (hu0 i)
  have hy0 : y ≠ 0 := fun h => hy (Classical.arbitrary ι) (by rw [h]; rfl)
  choose T hT using fun i => exists_finset_eq_one (ha i)
  set U : Finset (FinitePlace K) := S ∪ Finset.univ.biUnion T with hU
  have hSU : S ⊆ U := Finset.subset_union_left
  have hout : ∀ v, v ∉ U → ∀ i, v (y i) = 1 := by
    intro v hv i
    have h1 : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
    have h2 : v ∉ T i := fun h =>
      hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))
    simp only [hy_def, map_mul, hT i v h2, hu i v h1, mul_one]
  have hmh : mulHeight y = (∏ w : InfinitePlace K, placeNorm (.inl w) y) *
      ∏ v ∈ U, placeNorm (.inr v) y := by
    rw [NumberField.mulHeight_eq hy0, finprod_eq_prod_of_mulSupport_subset (s := U)]
    · congr 1
      refine Finset.prod_congr rfl (fun w _ => ?_)
      simp only [placeNorm, placeAbs]
      exact iSup_pow_eq _ (fun i => apply_nonneg _ _) _
    · intro v hv
      by_contra h
      apply hv
      simp only [hout v h, ciSup_const]
  have hlog : logHeight y = ∑ w : InfinitePlace K, log (placeNorm (.inl w) y) +
      ∑ v ∈ U, log (placeNorm (.inr v) y) := by
    rw [logHeight_eq_log_mulHeight, hmh, Real.log_mul, Real.log_prod, Real.log_prod]
    · exact fun v _ => (placeNorm_pos _ hy0).ne'
    · exact fun v _ => (placeNorm_pos _ hy0).ne'
    · exact (Finset.prod_pos fun v _ => placeNorm_pos _ hy0).ne'
    · exact (Finset.prod_pos fun v _ => placeNorm_pos _ hy0).ne'
  rw [hlog, sum_sPlaces, ← Finset.sum_sdiff hSU]
  have key : ∑ v ∈ U \ S, log (placeNorm (.inr v) y) ≤ ∑ i, logHeight₁ (a i) := by
    calc ∑ v ∈ U \ S, log (placeNorm (.inr v) y) ≤ ∑ v ∈ U \ S, ∑ i, log⁺ (v (a i)) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
          obtain ⟨j, hj⟩ := exists_placeNorm_eq (.inr v) y
          rw [← hj]
          have : placeAbs (.inr v) (y j) = v (a j) := by simp [placeAbs, hy_def, hu j v hvS]
          rw [this]
          exact (log_le_posLog' _).trans (Finset.single_le_sum (f := fun i => log⁺ (v (a i)))
            (fun i _ => posLog_nonneg) (Finset.mem_univ j))
      _ = ∑ i, ∑ v ∈ U \ S, log⁺ (v (a i)) := Finset.sum_comm
      _ ≤ ∑ i, logHeight₁ (a i) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have h1 := inf_add_sum_posLog_le (ha i) (U \ S)
          have h2 := inf_posLog_nonneg (a i)
          linarith
  linarith

/-- The height of a tuple is at most the sum of the heights of its coordinates. -/
theorem logHeight_le_sum_logHeight₁ {ι : Type*} [Fintype ι] (x : ι → K) :
    logHeight x ≤ ∑ i, logHeight₁ (x i) := by
  classical
  set z : ι → ι → K := fun j i => if i = j then x j else 1 with hz_def
  have hx : x = ∏ j, z j := by
    ext i
    simp [z, Finset.prod_apply]
  have hz : ∀ j, mulHeight (z j) ≤ mulHeight₁ (x j) := by
    intro j
    rw [mulHeight₁_eq_mulHeight]
    have : z j = ![x j, 1] ∘ (fun i => if i = j then 0 else 1) := by
      ext i
      by_cases h : i = j <;> simp [z, h]
    rw [this]
    exact mulHeight_comp_le _ _
  have h1 : mulHeight x ≤ ∏ j, mulHeight₁ (x j) := by
    calc mulHeight x = mulHeight (∏ j, z j) := by rw [← hx]
      _ ≤ ∏ j, mulHeight (z j) := mulHeight_prod_le _ _
      _ ≤ ∏ j, mulHeight₁ (x j) :=
          Finset.prod_le_prod₀ (fun j _ => (mulHeight_pos _).le) (fun j _ => hz j)
  rw [logHeight_eq_log_mulHeight]
  simp only [logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_prod (fun j _ => (mulHeight₁_pos _).ne')]
  exact Real.log_le_log (mulHeight_pos _) h1

/-- The height of a coordinate ratio is at most the height of the tuple. -/
theorem logHeight₁_div_le_logHeight {ι : Type*} [Fintype ι] (x : ι → K) (i j : ι)
    (hj : x j ≠ 0) : logHeight₁ (x i / x j) ≤ logHeight x := by
  clear hj
  rw [logHeight₁_div_eq_logHeight]
  have : ![x i, x j] = x ∘ ![i, j] := by
    ext k
    fin_cases k <;> rfl
  rw [this]
  exact logHeight_comp_le _ _

/-- `h(x/y) ≤ h(x) + h(y)`. -/
theorem logHeight₁_div_le (x y : K) : logHeight₁ (x / y) ≤ logHeight₁ x + logHeight₁ y := by
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le _ _).trans (by rw [logHeight₁_inv])

end GelfondSarnak.Subspace
