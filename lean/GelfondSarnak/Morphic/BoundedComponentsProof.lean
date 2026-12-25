import GelfondSarnak.Morphic.BoundedLetters

/-!
# Proof of d:bounded-components, second sentence

Paper, d:bounded-components: "The other ergodic probabilities belong to a fixed finite list
of periodic orbit measures." Proof in the paper: "A typical point of zero growing-slot mass
contains only bounded slots. Its long prefixes are concatenations of boundedly many pieces from
the finite periodic list, up to bounded errors. … Ergodicity makes it one of them."

Here the typical point is again replaced by integration against the invariant measure. Every
segment of a point without growing slots is a concatenation of at most seven pieces
(`bounded_infix_pieces`), so all but `7 (R + B)` of its `R`-windows lie inside a power of a
word from a finite list; integrating, these windows have probability one for every `R`
(`measure_powEvent_compl`). A point all of whose prefixes lie in powers of one word is
periodic, and the periodic points of the finitely many periods form a finite set. An ergodic
probability on a finite set of periodic points is the uniform measure on one orbit.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace GelfondSarnak.Morphic

noncomputable section

/-- The window lies in a power of a word from `𝒲`. -/
def powEvent (𝒲 : Finset (List ℂ)) (R : ℕ) (v : Fin R → ℂ) : Prop :=
  ∃ W ∈ 𝒲, ∃ q, List.ofFn v <:+: (List.replicate q W).flatten

theorem ofFn_window {p : List ℂ} {R j : ℕ} (h : j + R ≤ p.length) :
    List.ofFn (window R p j) = (p.drop j).take R := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, List.length_drop]
    omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop, window]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn] at h1; omega)]

theorem windowCount_powEvent_of_infix (𝒲 : Finset (List ℂ)) (R : ℕ) {p W : List ℂ}
    (hW : W ∈ 𝒲) {q : ℕ} (hp : p <:+: (List.replicate q W).flatten) :
    p.length + 1 - R ≤ windowCount R (powEvent 𝒲 R) p := by
  classical
  unfold windowCount
  rw [Finset.filter_true_of_mem, Finset.card_range]
  intro j hj
  rw [Finset.mem_range] at hj
  refine ⟨W, hW, q, ?_⟩
  rw [ofFn_window (by omega)]
  exact ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix).trans hp

/-- All but `C (R + B)` windows of a concatenation of `C` pieces lie in powers. -/
theorem length_le_windowCount_of_pieces {𝒲 : Finset (List ℂ)} {B C R : ℕ} (hR : 1 ≤ R)
    {s : List ℂ} (h : Runs.Pieces 𝒲 B C s) :
    s.length ≤ windowCount R (powEvent 𝒲 R) s + C * (R + B) := by
  obtain ⟨ps, rfl, hps, hp⟩ := h
  have key : ∀ qs : List (List ℂ), (∀ p ∈ qs, p.length ≤ B ∨
      ∃ W ∈ 𝒲, ∃ q, p <:+: (List.replicate q W).flatten) →
      qs.flatten.length ≤ windowCount R (powEvent 𝒲 R) qs.flatten + qs.length * (R + B) := by
    intro qs
    induction qs with
    | nil => intro _; simp
    | cons p qs ih =>
      intro hq
      have h1 := ih (fun p' hp' => hq p' (List.mem_cons_of_mem p hp'))
      have h2 := windowCount_append_ge R hR (powEvent 𝒲 R) p qs.flatten
      have h3 : p.length ≤ windowCount R (powEvent 𝒲 R) p + R + B := by
        rcases hq p List.mem_cons_self with h | ⟨W, hW, q, hpW⟩
        · omega
        · have := windowCount_powEvent_of_infix 𝒲 R hW hpW
          omega
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      nlinarith
  have h1 := key ps hp
  have h2 : ps.length * (R + B) ≤ C * (R + B) := Nat.mul_le_mul_right _ hps
  omega

theorem getD_flatten_replicate_add {W : List ℂ} {q m : ℕ}
    (h : m + W.length < ((List.replicate q W).flatten).length) :
    ((List.replicate q W).flatten).getD (m + W.length) 0 =
      ((List.replicate q W).flatten).getD m 0 := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := by
    rcases q with _ | q'
    · simp at h
    · exact ⟨q', rfl⟩
  have e1 : (List.replicate (q' + 1) W).flatten = W ++ (List.replicate q' W).flatten := by
    simp [List.replicate_succ]
  have e2 : (List.replicate (q' + 1) W).flatten = (List.replicate q' W).flatten ++ W := by
    simp [List.replicate_succ']
  have hlen := congrArg List.length e2
  rw [List.length_append] at hlen
  conv_lhs => rw [e1]
  conv_rhs => rw [e2]
  rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
    Nat.add_sub_cancel]

theorem seg_eq_ofFn (y : ℕ → ℂ) (R : ℕ) : List.ofFn (fun i : Fin R => y i) = seg y R := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [seg]

theorem seg_prefix (y : ℕ → ℂ) {m R : ℕ} (h : m ≤ R) : seg y m <+: seg y R := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [seg, seg, List.range_add, List.map_append]
  exact List.prefix_append _ _

/-- A sequence all of whose prefixes lie in powers of `W` has period `|W|`. -/
theorem periodic_of_infix {y : ℕ → ℂ} {W : List ℂ}
    (h : ∀ R, ∃ q, seg y R <:+: (List.replicate q W).flatten) (t : ℕ) :
    y (t + W.length) = y t := by
  obtain ⟨q, a, b, hab⟩ := h (t + W.length + 1)
  have hgetD : ∀ i, i < t + W.length + 1 →
      ((List.replicate q W).flatten).getD (a.length + i) 0 = y i := by
    intro i hi
    rw [← hab, List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, seg_getD hi]
  have hFlen : a.length + (t + W.length + 1) ≤ ((List.replicate q W).flatten).length := by
    rw [← hab]; simp
  rw [← hgetD t (by omega), ← hgetD (t + W.length) (by omega), ← add_assoc]
  exact getD_flatten_replicate_add (by omega)

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- Almost every point carries no slot of a growing letter. -/
theorem ae_noGrowing (μ : Measure D.OrbitClosure) (hT : MeasurePreserving D.orbitShift μ μ)
    (h0 : ∀ a, D.Growing a → D.letterMass μ a = 0) :
    ∀ᵐ x ∂μ, ∀ i, ∀ g, D.Growing g → x.1 i ∉ D.out g := by
  classical
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  set U : Set D.OrbitClosure :=
    ⋃ g ∈ Finset.univ.filter D.Growing, {x | x.1 0 ∈ D.out g} with hU
  have hUm : MeasurableSet U := by
    refine Finset.measurableSet_biUnion _ fun g _ => ?_
    exact (D.measurable_coord 0 (D.out g).toFinset.finite_toSet.measurableSet).congr
      (by ext x; simp)
  have hU0 : μ U = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun g hg => ?_
    exact h0 g (Finset.mem_filter.mp hg).2
  refine measure_mono_null (fun x hx => ?_)
    (((hT.iterate i).measure_preimage hUm.nullMeasurableSet).trans hU0)
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hx
  obtain ⟨g, hg, hxg⟩ := hx
  simp only [hU, Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_prop, Set.mem_ofPred_eq, D.iterate_val, zero_add]
  exact ⟨g, hg, hxg⟩

theorem finite_periodic (p : ℕ) (hp : 0 < p) :
    {x : D.OrbitClosure | ∀ t, x.1 (t + p) = x.1 t}.Finite := by
  let f : D.OrbitClosure → (Fin p → D.outputAlphabet) := fun x i =>
    ⟨x.1 i, D.mem_outputAlphabet_of_mem_orbitClosure x.2 i⟩
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) ?_
  intro x hx y hy hxy
  apply Subtype.ext
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < p
    · have := congrArg Subtype.val (congrFun hxy ⟨t, ht⟩)
      simpa [f] using this
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp ht)
      rw [add_comm, hx s, hy s]
      exact ih s (by omega)

theorem sum_range_shift {M : Type*} [AddCommMonoid M] (F : ℕ → M) (P : ℕ)
    (hF : ∀ i, F (i + P) = F i) (j : ℕ) :
    ∑ i ∈ Finset.range P, F (i + j) = ∑ i ∈ Finset.range P, F i := by
  have aux : ∀ G : ℕ → M, G P = G 0 →
      ∑ i ∈ Finset.range P, G (i + 1) = ∑ i ∈ Finset.range P, G i := by
    intro G hGP
    rcases P with _ | P
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_succ', hGP]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have := aux (fun k => F (k + j)) (by simp only [zero_add]; rw [add_comm]; exact hF j)
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring

end MorphicPresentation

open MorphicPresentation in
/-- Paper, d:bounded-components, second sentence: the ergodic probabilities of the
decorated system giving no mass to growing letters belong to a fixed finite list of periodic
orbit measures. -/
theorem boundedComponents_of : BoundedComponents := by
  intro D hD
  classical
  obtain ⟨B, 𝒲, hpieces⟩ := D.bounded_infix_pieces hD
  set 𝒲' := 𝒲.filter (fun W => W ≠ []) with h𝒲'
  set P := ∏ W ∈ 𝒲', W.length with hP
  have hP0 : 0 < P := Finset.prod_pos fun W hW =>
    List.length_pos_of_ne_nil (Finset.mem_filter.mp hW).2
  set Fper : Set D.OrbitClosure := {x | ∃ W ∈ 𝒲', ∀ t, x.1 (t + W.length) = x.1 t} with hFper
  have hFfin : Fper.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion 𝒲'.finite_toSet fun W hW =>
      D.finite_periodic W.length
        (List.length_pos_of_ne_nil (Finset.mem_filter.mp (Finset.mem_coe.mp hW)).2)) ?_
    intro x hx
    obtain ⟨W, hW, hper⟩ := hx
    exact Set.mem_biUnion (Finset.mem_coe.mpr hW) hper
  have hper : ∀ x ∈ Fper, D.orbitShift^[P] x = x := by
    intro x hx
    obtain ⟨W, hW, hxW⟩ := hx
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun W => W.length) hW
    have hmul : ∀ k t, x.1 (t + W.length * k) = x.1 t := by
      intro k
      induction k with
      | zero => intro t; simp
      | succ k ih =>
        intro t
        rw [show t + W.length * (k + 1) = (t + W.length * k) + W.length by ring, hxW, ih]
    apply Subtype.ext
    funext t
    rw [D.iterate_val]
    show x.1 (t + P) = x.1 t
    rw [hP, hm]
    exact hmul m t
  let orb : D.OrbitClosure → Measure D.OrbitClosure := fun z =>
    (P : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range P, Measure.dirac (D.orbitShift^[i] z)
  refine ⟨orb '' Fper, hFfin.image orb, fun μ hμ herg h0 => ?_⟩
  have hT := herg.toMeasurePreserving
  have hG := D.ae_noGrowing μ hT h0
  -- the windows lie in powers
  have hE : ∀ R, 1 ≤ R → μ (D.windowEvent R (powEvent 𝒲 R))ᶜ = 0 := by
    intro R hR
    have hge : 1 ≤ μ.real (D.windowEvent R (powEvent 𝒲 R)) := by
      refine ge_of_linear_bound (b := 1) (c := ((7 * (R + B) : ℕ) : ℝ)) R fun H _ => ?_
      have hpt : ∀ᵐ x ∂μ, (1 : ℝ) * H - ((7 * (R + B) : ℕ) : ℝ) ≤
          (windowCount R (powEvent 𝒲 R) (seg x.1 H) : ℝ) := by
        filter_upwards [hG] with x hx
        obtain ⟨N, -, n, hseg⟩ := D.exists_segment_infix x.1 x.2 H 0
        have hp := hpieces N n H (by
          rw [hseg]
          intro v hv g hg hvg
          obtain ⟨i, rfl⟩ := mem_seg hv
          exact hx i g hg hvg)
        rw [hseg] at hp
        have h1 := length_le_windowCount_of_pieces hR hp
        rw [seg_length] at h1
        have h2 : (H : ℝ) ≤ windowCount R (powEvent 𝒲 R) (seg x.1 H) +
            ((7 * (R + B) : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hint := integral_mono_ae (integrable_const _) (D.integrable_windowCount_seg μ R _ H) hpt
      rw [D.integral_windowCount_seg μ hT, integral_const, probReal_univ, one_smul] at hint
      exact hint
    have hEm := D.measurableSet_windowEvent R (powEvent 𝒲 R)
    have h1 : μ (D.windowEvent R (powEvent 𝒲 R)) = 1 := by
      have hle : μ (D.windowEvent R (powEvent 𝒲 R)) ≤ 1 := prob_le_one
      have hr : μ.real (D.windowEvent R (powEvent 𝒲 R)) ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
      have : μ.real (D.windowEvent R (powEvent 𝒲 R)) = 1 := le_antisymm hr hge
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, this,
        ENNReal.ofReal_one]
    rw [measure_compl hEm (measure_ne_top μ _), measure_univ, h1, tsub_self]
  have hEall : ∀ᵐ x ∂μ, ∀ R, 1 ≤ R → x ∈ D.windowEvent R (powEvent 𝒲 R) := by
    rw [ae_all_iff]
    intro R
    by_cases hR : 1 ≤ R
    · have := ae_iff.mpr (hE R hR)
      filter_upwards [this] with x hx
      intro _
      simpa using hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hR
  -- such points are periodic
  have hFae : ∀ᵐ x ∂μ, x ∈ Fper := by
    filter_upwards [hEall] with x hx
    have hW : ∃ W ∈ 𝒲, ∀ R, ∃ q, seg x.1 R <:+: (List.replicate q W).flatten := by
      by_contra hno
      push Not at hno
      have hc : ∀ W, ∃ R, W ∈ 𝒲 → ∀ q, ¬ seg x.1 R <:+: (List.replicate q W).flatten := by
        intro W
        by_cases hW : W ∈ 𝒲
        · obtain ⟨R, hR⟩ := hno W hW
          exact ⟨R, fun _ => hR⟩
        · exact ⟨0, fun h => absurd h hW⟩
      choose f hf using hc
      set R₀ := 1 + ∑ W ∈ 𝒲, f W with hR₀
      obtain ⟨W, hW, q, hq⟩ := hx R₀ (by omega)
      rw [seg_eq_ofFn] at hq
      have hle : f W ≤ R₀ := by
        have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hW
        omega
      exact hf W hW q ((seg_prefix x.1 hle).isInfix.trans hq)
    obtain ⟨W, hW, hWR⟩ := hW
    have hWne : W ≠ [] := by
      rintro rfl
      obtain ⟨q, hq⟩ := hWR 1
      have := hq.length_le
      simp [seg] at this
    exact ⟨W, Finset.mem_filter.mpr ⟨hW, hWne⟩, periodic_of_infix hWR⟩
  refine ⟨?_, P, hP0, hFae.mono fun x hx => hper x hx⟩
  -- an ergodic probability on finitely many periodic points is an orbit measure
  have hFc : μ Fperᶜ = 0 := ae_iff.mp hFae
  obtain ⟨z, hzF, hz⟩ : ∃ z ∈ Fper, μ {z} ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 : μ Fper = 0 := by
      rw [← Set.biUnion_of_singleton Fper]
      exact (measure_biUnion_null_iff hFfin.countable).mpr hno
    have h2 : μ Set.univ ≤ μ Fper + μ Fperᶜ := by
      rw [← Set.union_compl_self Fper]
      exact measure_union_le _ _
    rw [measure_univ, h1, hFc, add_zero] at h2
    exact absurd h2 (by simp)
  set O : Set D.OrbitClosure := (fun i => D.orbitShift^[i] z) '' (Set.Iio P) with hO
  have hOfin : O.Finite := (Set.finite_Iio P).image _
  have hOm : MeasurableSet O := hOfin.measurableSet
  have hzP : D.orbitShift^[P] z = z := hper z hzF
  have hOsub : O ⊆ D.orbitShift ⁻¹' O := by
    rintro _ ⟨i, hi, rfl⟩
    simp only [Set.mem_preimage, hO, Set.mem_image, Set.mem_Iio]
    by_cases h : i + 1 < P
    · exact ⟨i + 1, h, by rw [Function.iterate_succ_apply']⟩
    · refine ⟨0, hP0, ?_⟩
      have : i + 1 = P := by simp only [Set.mem_Iio] at hi; omega
      rw [Function.iterate_zero_apply, ← Function.iterate_succ_apply' D.orbitShift i z,
        show Nat.succ i = P by omega, hzP]
  have hOc : μ Oᶜ = 0 := by
    rcases herg.ae_empty_or_univ_of_ae_le_preimage' hOm.nullMeasurableSet
        (Filter.Eventually.of_forall hOsub) (measure_ne_top μ _) with h | h
    · exfalso
      have hzO : {z} ⊆ O := by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        exact ⟨0, hP0, by rw [hy]; rfl⟩
      have := measure_mono hzO (μ := μ)
      rw [measure_congr h, measure_empty] at this
      exact hz (nonpos_iff_eq_zero.mp this)
    · exact ae_eq_univ.mp h
  refine ⟨z, hzF, ?_⟩
  ext A hA
  have hmeas : ∀ i, MeasurableSet (D.orbitShift^[i] ⁻¹' A) := fun i =>
    (D.continuous_orbitShift.iterate i).measurable hA
  set F : ℕ → D.OrbitClosure → ℝ≥0∞ := fun i x =>
    (D.orbitShift^[i] ⁻¹' A).indicator 1 x with hFdef
  have hFshift : ∀ i j, F i (D.orbitShift^[j] z) = F (i + j) z := by
    intro i j
    simp only [hFdef, Set.indicator_apply, Set.mem_preimage, Function.iterate_add_apply,
      Pi.one_apply]
  have hFper' : ∀ i, F (i + P) z = F i z := by
    intro i
    simp only [hFdef, Set.indicator_apply, Set.mem_preimage, Function.iterate_add_apply, hzP]
  have hconst : ∀ᵐ x ∂μ, ∑ i ∈ Finset.range P, F i x = ∑ i ∈ Finset.range P, F i z := by
    have : ∀ᵐ x ∂μ, x ∈ O := ae_iff.mpr hOc
    filter_upwards [this] with x hx
    obtain ⟨j, -, rfl⟩ := hx
    simp only [hFshift]
    exact sum_range_shift (fun i => F i z) P hFper' j
  have hsum : ∑ i ∈ Finset.range P, μ (D.orbitShift^[i] ⁻¹' A) =
      ∑ i ∈ Finset.range P, F i z := by
    have h1 : ∀ i ∈ Finset.range P, μ (D.orbitShift^[i] ⁻¹' A) = ∫⁻ x, F i x ∂μ := by
      intro i _
      rw [hFdef]
      exact (lintegral_indicator_one (hmeas i)).symm
    rw [Finset.sum_congr rfl h1, ← lintegral_finsetSum _ fun i _ =>
      measurable_one.indicator (hmeas i), lintegral_congr_ae hconst, lintegral_const,
      measure_univ, mul_one]
  have hμA : (P : ℝ≥0∞) * μ A = ∑ i ∈ Finset.range P, F i z := by
    rw [← hsum]
    have : ∀ i ∈ Finset.range P, μ (D.orbitShift^[i] ⁻¹' A) = μ A := fun i _ =>
      (hT.iterate i).measure_preimage hA.nullMeasurableSet
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have horb : orb z A = (P : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range P, F i z := by
    simp only [orb, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.dirac_apply' _ hA]
    simp only [hFdef, Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
  have hPne : (P : ℝ≥0∞) ≠ 0 := by exact_mod_cast hP0.ne'
  have hPtop : (P : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top P
  rw [horb, ← hμA, ← mul_assoc, ENNReal.inv_mul_cancel hPne hPtop, one_mul]

end

end GelfondSarnak.Morphic
