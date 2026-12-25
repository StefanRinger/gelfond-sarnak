import GelfondSarnak.PisotNumeration.CTorLift
import GelfondSarnak.PisotNumeration.COstCBox

/-!
# Grid cells on the torus and visits of linear flows

Paper, c:pisot-lower-elimination (proof): "Pull them back to height `h + u_0` and cover them
by boxes of denominator `⌈Q^5⌉` … the grid error is `O(Q^{-4.9})`, and the discrepancy cost is
`O(Q^{5d-100d})`" and "use discrepancy on a grid of denominator `⌈Q^{15}⌉`".

* `clowCell N g`: the cell `∏ (g_i/N, (g_i+1)/N]` of the canonical lift into `(0,1]^ι`;
  measurable, of Haar measure `N^{-|ι|}` (`clowCell_volume`);
* `clowIdx N x`: the cell containing `x` (`clow_mem_cell_idx`);
* `clow_orbit_mem_cell_iff`: the orbit `π(γ + nθ)` is in the cell iff a box condition of
  `costc_box_count` holds; hence `clow_cell_count` (two-sided per-cell discrepancy);
* `clow_cell_disp`: points of one cell differ by a displacement `< 1/N` in every coordinate;
* `clow_count_bad`: if every cell meeting `S` lies in `S'`, then the number of `n < T` with
  `π(γ + nθ) ∈ S` is at most `T (vol S' + N^{|ι|} err)`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The cell `∏ (g_i/N, (g_i+1)/N]` (in the canonical lift into `(0,1]^ι`). -/
def clowCell (N : ℕ) (g : ι → Fin N) : Set (UnitAddTorus ι) :=
  ctorLift 0 ⁻¹' Set.univ.pi fun i => Set.Ioc (((g i : ℕ) : ℝ) / N) (((g i : ℕ) + 1 : ℝ) / N)

theorem clowCell_measurable (N : ℕ) (g : ι → Fin N) : MeasurableSet (clowCell N g) :=
  ctorTor_lift_measurable 0 (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

omit [DecidableEq ι] in
theorem clow_volume_lift_preimage_eq {S : Set (ι → ℝ)} (hS : MeasurableSet S)
    (hsub : S ⊆ Set.univ.pi fun _ => Set.Ioc (0 : ℝ) 1) :
    volume (ctorLift 0 ⁻¹' S) = volume S := by
  set cube : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Ioc (0 : ℝ) (0 + 1) with hcube
  have hT : MeasurableSet (ctorLift 0 ⁻¹' S) := ctorTor_lift_measurable 0 hS
  have hmp := ctorTor_proj_measurePreserving (ι := ι) 0
  rw [← Measure.restrict_pi_pi] at hmp
  calc volume (ctorLift 0 ⁻¹' S)
      = ((Measure.pi fun _ => (volume : Measure ℝ)).restrict cube)
          (ctorProj ⁻¹' (ctorLift 0 ⁻¹' S)) := (hmp.measure_preimage hT.nullMeasurableSet).symm
    _ = (Measure.pi fun _ => (volume : Measure ℝ)) (ctorProj ⁻¹' (ctorLift 0 ⁻¹' S) ∩ cube) :=
        Measure.restrict_apply' (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
    _ = (Measure.pi fun _ => (volume : Measure ℝ)) S := by
        congr 1
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨h1, h2⟩
          rwa [ctorTor_lift_proj 0 (fun i => by simpa [cube] using h2 i)] at h1
        · intro hy
          have h2 : y ∈ cube := by
            have := hsub hy
            simpa [cube] using this
          refine ⟨?_, h2⟩
          rwa [ctorTor_lift_proj 0 (fun i => by simpa [cube] using h2 i)]
    _ = volume S := rfl

/-- Paper, c:pisot-lower-elimination (proof): a cell of denominator `N` has Haar measure
`N^{-|ι|}`. -/
theorem clowCell_volume {N : ℕ} (hN : 0 < N) (g : ι → Fin N) :
    volume (clowCell N g) = ENNReal.ofReal ((1 / (N : ℝ)) ^ Fintype.card ι) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold clowCell
  rw [clow_volume_lift_preimage_eq (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
  · rw [Real.volume_pi_Ioc (a := fun i => ((g i : ℕ) : ℝ) / N)
      (b := fun i => (((g i : ℕ) : ℝ) + 1) / N)]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
      rw [← sub_div]; exact div_nonneg (by linarith) hN0.le)]
    congr 1
    rw [Finset.prod_congr rfl (fun i _ => show (((g i : ℕ) : ℝ) + 1) / N - ((g i : ℕ) : ℝ) / N =
      1 / N by ring), Finset.prod_const, Finset.card_univ]
  · intro y hy
    simp only [Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Ioc] at hy ⊢
    intro i
    obtain ⟨h1, h2⟩ := hy i
    have hg : ((g i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (g i).2
    constructor
    · exact lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hN0.le) h1
    · exact h2.trans ((div_le_one hN0).2 hg)

/-! ### The cell of a point -/

/-- The index of the cell containing `x`. -/
def clowIdx (N : ℕ) (hN : 0 < N) (x : UnitAddTorus ι) : ι → Fin N := fun i =>
  ⟨⌈(N : ℝ) * ctorLift 0 x i⌉₊ - 1, by
    have h := ctorTor_lift_mem 0 x i
    simp only [Pi.zero_apply, zero_add, Set.mem_Ioc] at h
    have h1 : ⌈(N : ℝ) * ctorLift 0 x i⌉₊ ≤ N := by
      rw [Nat.ceil_le]
      calc (N : ℝ) * ctorLift 0 x i ≤ N * 1 := by gcongr; exact h.2
        _ = N := mul_one _
    omega⟩

theorem clow_mem_cell_idx {N : ℕ} (hN : 0 < N) (x : UnitAddTorus ι) :
    x ∈ clowCell N (clowIdx N hN x) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [clowCell, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Ioc]
  intro i
  have h := ctorTor_lift_mem 0 x i
  simp only [Pi.zero_apply, zero_add, Set.mem_Ioc] at h
  have hpos : 0 < (N : ℝ) * ctorLift 0 x i := mul_pos hN0 h.1
  have hc1 : 1 ≤ ⌈(N : ℝ) * ctorLift 0 x i⌉₊ := Nat.one_le_iff_ne_zero.2
    (by rw [Ne, Nat.ceil_eq_zero, not_le]; exact hpos)
  simp only [clowIdx]
  rw [Nat.cast_sub hc1, Nat.cast_one]
  constructor
  · rw [div_lt_iff₀ hN0]
    have := Nat.ceil_lt_add_one hpos.le
    linarith
  · rw [le_div_iff₀ hN0, sub_add_cancel]
    linarith [Nat.le_ceil ((N : ℝ) * ctorLift 0 x i)]

omit [DecidableEq ι] in
theorem clow_cell_disjoint {N : ℕ} {g g' : ι → Fin N} (h : g ≠ g') :
    Disjoint (clowCell N g) (clowCell N g') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply h
  funext i
  simp only [clowCell, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff,
    Set.mem_Ioc] at hx hx'
  obtain ⟨h1, h2⟩ := hx i
  obtain ⟨h3, h4⟩ := hx' i
  have hN : (0 : ℝ) < N := by exact_mod_cast (g i).pos
  rw [div_lt_iff₀ hN] at h1 h3
  rw [le_div_iff₀ hN] at h2 h4
  have e1 : ((g i : ℕ) : ℝ) < (g' i : ℕ) + 1 := by nlinarith
  have e2 : ((g' i : ℕ) : ℝ) < (g i : ℕ) + 1 := by nlinarith
  have e1' : (g i : ℕ) < (g' i : ℕ) + 1 := by exact_mod_cast e1
  have e2' : (g' i : ℕ) < (g i : ℕ) + 1 := by exact_mod_cast e2
  exact Fin.ext (by omega)

omit [DecidableEq ι] in
/-- Points of one cell differ by a displacement `< 1/N`. -/
theorem clow_cell_disp {N : ℕ} {g : ι → Fin N} {x x' : UnitAddTorus ι}
    (hx : x ∈ clowCell N g) (hx' : x' ∈ clowCell N g) :
    ∃ δ : ι → ℝ, x' = x + ctorProj δ ∧ ∀ i, |δ i| < 1 / N := by
  refine ⟨ctorLift 0 x' - ctorLift 0 x, ?_, fun i => ?_⟩
  · funext i
    have e1 := congrFun (ctorTor_proj_lift 0 x') i
    have e2 := congrFun (ctorTor_proj_lift 0 x) i
    simp only [ctorProj] at e1 e2 ⊢
    rw [Pi.add_apply, ← e1, ← e2]
    show _ = _ + ((ctorLift 0 x' i - ctorLift 0 x i : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_sub]
    abel
  · simp only [clowCell, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff,
      Set.mem_Ioc] at hx hx'
    obtain ⟨h1, h2⟩ := hx i
    obtain ⟨h3, h4⟩ := hx' i
    simp only [Pi.sub_apply]
    rw [abs_lt]
    have e : (((g i : ℕ) : ℝ) + 1) / N - ((g i : ℕ) : ℝ) / N = 1 / N := by ring
    constructor <;> linarith

/-! ### Orbits and cells -/

theorem clow_lift_proj_eq (y : ι → ℝ) (i : ι) :
    ctorLift 0 (ctorProj y) i = 1 - Int.fract (-y i) := by
  have hmem : ∀ j, (fun j => 1 - Int.fract (-y j)) j ∈ Set.Ioc ((0 : ι → ℝ) j) ((0 : ι → ℝ) j + 1) := by
    intro j
    simp only [Pi.zero_apply, zero_add, Set.mem_Ioc]
    constructor <;> linarith [Int.fract_nonneg (-y j), Int.fract_lt_one (-y j)]
  have hproj : ctorProj (fun j => 1 - Int.fract (-y j)) = ctorProj y := by
    funext j
    simp only [ctorProj]
    rw [Int.fract, show (1 - (-y j - (⌊-y j⌋ : ℝ))) = y j + ((1 + ⌊-y j⌋ : ℤ) : ℝ) by
      push_cast; ring, AddCircle.coe_add]
    have : (((1 + ⌊-y j⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨1 + ⌊-y j⌋, by simp⟩
    rw [this, add_zero]
  rw [← hproj, ctorTor_lift_proj 0 hmem]

theorem clow_orbit_mem_cell_iff {N : ℕ} (hN : 0 < N) (g : ι → Fin N) (y : ι → ℝ) :
    ctorProj y ∈ clowCell N g ↔
      ∀ i, Int.fract (-y i - ((N - 1 - (g i : ℕ) : ℕ) : ℝ) / N) < 1 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [clowCell, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Ioc,
    clow_lift_proj_eq]
  refine forall_congr' fun i => ?_
  have hg := (g i).2
  have hcast : (((N - 1 - (g i : ℕ) : ℕ) : ℝ)) = N - 1 - (g i : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [hcast]
  set f := Int.fract (-y i) with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  have e : Int.fract (-y i - (N - 1 - (g i : ℕ)) / N) = Int.fract (f - (N - 1 - (g i : ℕ)) / N) := by
    rw [hf, Int.fract, Int.fract, Int.fract]
    have : (-y i - (N - 1 - (g i : ℕ)) / N) = (-y i - ⌊-y i⌋ - (N - 1 - (g i : ℕ)) / N) +
        ((⌊-y i⌋ : ℤ) : ℝ) := by ring
    rw [this, Int.floor_add_intCast]
    push_cast; ring
  rw [e]
  have hb0 : 0 ≤ ((N : ℝ) - 1 - (g i : ℕ)) / N := by
    apply div_nonneg _ hN0.le
    have : ((g i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hg
    linarith
  have hb1 : ((N : ℝ) - 1 - (g i : ℕ)) / N < 1 := by
    rw [div_lt_one hN0]; linarith [(Nat.cast_nonneg (g i : ℕ) : (0 : ℝ) ≤ _)]
  constructor
  · rintro ⟨h1, h2⟩
    have hx0 : 0 ≤ f - (N - 1 - (g i : ℕ)) / N := by
      rw [le_div_iff₀ hN0] at h2
      rw [sub_nonneg, div_le_iff₀ hN0]
      linarith
    have hx1 : f - (N - 1 - (g i : ℕ)) / N < 1 / N := by
      rw [div_lt_iff₀ hN0] at h1
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN0]
      linarith
    have hN1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hN
    rw [Int.fract_eq_self.2 ⟨hx0, by linarith⟩]
    exact hx1
  · intro h
    by_cases hx0 : 0 ≤ f - (N - 1 - (g i : ℕ)) / N
    · rw [Int.fract_eq_self.2 ⟨hx0, by linarith⟩] at h
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN0] at h
      rw [sub_nonneg, div_le_iff₀ hN0] at hx0
      constructor
      · rw [div_lt_iff₀ hN0]; linarith
      · rw [le_div_iff₀ hN0]; linarith
    · exfalso
      push Not at hx0
      have e2 : Int.fract (f - (N - 1 - (g i : ℕ)) / N) = f - (N - 1 - (g i : ℕ)) / N + 1 := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
      rw [e2] at h
      rw [show f - (N - 1 - (g i : ℕ)) / N + 1 = f + (1 + (g i : ℕ)) / N by field_simp; ring] at h
      have : (0 : ℝ) ≤ (1 + (g i : ℕ)) / N - 1 / N := by
        rw [← sub_div]; exact div_nonneg (by simp) hN0.le
      linarith

open Classical in
/-- Per-cell two-sided discrepancy for the linear flow `n ↦ π(γ + nθ)`. -/
theorem clow_cell_count {N T K : ℕ} (hN : 0 < N) (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ)
    (θ γ : ι → ℝ)
    (hres : ∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) → δ ≤ dZ (dotR k θ)) (g : ι → Fin N) :
    |(((range T).filter (fun n : ℕ => ctorProj (fun i => γ i + n * θ i) ∈ clowCell N g)).card :
        ℝ) / T - (1 / (N : ℝ)) ^ Fintype.card ι| ≤
      18 * Fintype.card ι / Real.sqrt (K + 1) + ((K : ℝ) + 1) ^ (2 * Fintype.card ι) / (δ * T) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := COst.costc_box_count hT hδ (fun i => -θ i) (fun i => -γ i)
    (fun i => ((N - 1 - (g i : ℕ) : ℕ) : ℝ) / N) (fun _ => 1 / (N : ℝ))
    (fun _ => by positivity) (fun _ => by rw [div_le_one hN0]; exact_mod_cast hN)
    (fun k hk hkK => by
      have e : dotR k (fun i => -θ i) = -dotR k θ := by
        unfold dotR; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, dZ_neg]; exact hres k hk hkK)
  rw [Finset.prod_const, Finset.card_univ] at h
  convert h using 6
  ext n
  simp only [Finset.mem_filter, clow_orbit_mem_cell_iff hN]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [show -(γ i + n * θ i) - ((N - 1 - (g i : ℕ) : ℕ) : ℝ) / N =
    (n : ℝ) * -θ i + -γ i - ((N - 1 - (g i : ℕ) : ℕ) : ℝ) / N by ring]

open Classical in
/-- Paper, c:pisot-lower-elimination (proof): counting visits of a linear flow to a set `S`
whose meeting cells lie in `S'`. -/
theorem clow_count_bad {N T K : ℕ} (hN : 0 < N) (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ)
    (θ γ : ι → ℝ)
    (hres : ∀ k : ι → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) → δ ≤ dZ (dotR k θ))
    (S S' : Set (UnitAddTorus ι))
    (hS' : ∀ g : ι → Fin N, (∃ x ∈ S, x ∈ clowCell N g) → clowCell N g ⊆ S') :
    (((range T).filter (fun n : ℕ => ctorProj (fun i => γ i + n * θ i) ∈ S)).card : ℝ) / T ≤
      (volume S').toReal + (N : ℝ) ^ Fintype.card ι *
        (18 * Fintype.card ι / Real.sqrt (K + 1) +
          ((K : ℝ) + 1) ^ (2 * Fintype.card ι) / (δ * T)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set err := 18 * Fintype.card ι / Real.sqrt (K + 1) +
    ((K : ℝ) + 1) ^ (2 * Fintype.card ι) / (δ * T) with herr
  set G := (Finset.univ : Finset (ι → Fin N)).filter fun g => ∃ x ∈ S, x ∈ clowCell N g
  set P : ℕ → UnitAddTorus ι := fun n => ctorProj (fun i => γ i + n * θ i)
  -- each visit lies in a cell of `G`
  have hcount : ((range T).filter (fun n => P n ∈ S)).card ≤
      ∑ g ∈ G, ((range T).filter (fun n => P n ∈ clowCell N g)).card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_biUnion]
      refine ⟨clowIdx N hN (P n), ?_, Finset.mem_filter.2 ⟨hn.1, clow_mem_cell_idx hN _⟩⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, P n, hn.2, clow_mem_cell_idx hN _⟩
    · intro g _ g' _ hgg'
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn hn'
      exact Set.disjoint_left.1 (clow_cell_disjoint hgg') (Finset.mem_filter.1 hn).2
        (Finset.mem_filter.1 hn').2
  -- the cells of `G` lie in `S'`
  have hvol : (G.card : ℝ) * (1 / (N : ℝ)) ^ Fintype.card ι ≤ (volume S').toReal := by
    have hU : volume (⋃ g ∈ G, clowCell N g) = ∑ g ∈ G, volume (clowCell N g) :=
      measure_biUnion_finset (fun g _ g' _ h => clow_cell_disjoint h)
        (fun g _ => clowCell_measurable N g)
    have hsub : (⋃ g ∈ G, clowCell N g) ⊆ S' := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨g, hg, hxg⟩ := hx
      exact hS' g (Finset.mem_filter.1 hg).2 hxg
    have h1 : (volume (⋃ g ∈ G, clowCell N g)).toReal ≤ (volume S').toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    rw [hU, Finset.sum_congr rfl (fun g _ => clowCell_volume hN g), Finset.sum_const,
      nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    simpa using h1
  have hGcard : (G.card : ℝ) ≤ (N : ℝ) ^ Fintype.card ι := by
    have : G.card ≤ N ^ Fintype.card ι := by
      calc G.card ≤ (Finset.univ : Finset (ι → Fin N)).card := Finset.card_le_card
            (Finset.filter_subset _ _)
        _ = N ^ Fintype.card ι := by simp
    exact_mod_cast this
  have herr0 : 0 ≤ err := by positivity
  have hcell : ∀ g, (((range T).filter (fun n => P n ∈ clowCell N g)).card : ℝ) / T ≤
      (1 / (N : ℝ)) ^ Fintype.card ι + err := fun g =>
    by linarith [(abs_le.1 (clow_cell_count hN hT hδ θ γ hres g)).2]
  calc (((range T).filter (fun n => P n ∈ S)).card : ℝ) / T
      ≤ (∑ g ∈ G, (((range T).filter (fun n => P n ∈ clowCell N g)).card : ℝ)) / T := by
        gcongr; exact_mod_cast hcount
    _ = ∑ g ∈ G, (((range T).filter (fun n => P n ∈ clowCell N g)).card : ℝ) / T :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _g ∈ G, ((1 / (N : ℝ)) ^ Fintype.card ι + err) := Finset.sum_le_sum fun g _ => hcell g
    _ = G.card * (1 / (N : ℝ)) ^ Fintype.card ι + G.card * err := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_add]
    _ ≤ (volume S').toReal + (N : ℝ) ^ Fintype.card ι * err := by
        gcongr

end GelfondSarnak.PisotNumeration
