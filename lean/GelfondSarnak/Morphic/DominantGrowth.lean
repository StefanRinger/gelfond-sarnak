import GelfondSarnak.Morphic.ReturnPerron

/-!
# Dominant descendant growth (Paper, d:dominant-component)

The growth form of Lemma d:dominant-component used in subsection d:returns: for an ergodic
probability, a growing letter `a₀` of positive slot mass whose strict predecessors carry no
mass, and a positive Perron vector `r` of its component with value `Λ`, every strict descendant
`c` of `a₀` satisfies `L_m(c) / Λ^m → 0`.

The proof follows the paper. The active letters have positive density in the active tiles
(`activeCount_growth`, from d:tile-frequencies), and the number of active letters of `σ^m(a₀)`
is `≍ Λ^m` (it is the `r`-weight `Λ^m r(a₀)` up to the extreme values of `r`). Hence
`L_m(a₀) ≪ Λ^m`. Passive subtiles below active letters of different levels are disjoint
(`sum_active_passive_le`), so `∑_{j ≤ n} Λ^j L_{n−j}(c) ≪ L_{n+1}(a₀) ≪ Λ^{n+1}`, the series
`∑_i L_i(c)/Λ^i` converges and its terms tend to zero.

* `dominantDescendantGrowth_of : DominantDescendantGrowth`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology

/-! ### Weighted counts on lists -/

theorem list_sum_map_le_mul_countP {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) (R : ℝ)
    (h0 : ∀ x, p x = false → f x = 0) (hR : ∀ x, p x = true → f x ≤ R) :
    (l.map f).sum ≤ R * l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.countP_cons]
    by_cases hp : p a = true
    · have := hR a hp
      simp only [hp, ite_true, Nat.cast_add, Nat.cast_one]
      linarith
    · have hpf : p a = false := by simpa using hp
      rw [h0 a hpf]
      simp only [hpf, Bool.false_eq_true, ite_false, add_zero, zero_add]
      exact ih

theorem mul_countP_le_list_sum {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) (ρ : ℝ)
    (h0 : ∀ x, 0 ≤ f x) (hρ : ∀ x, p x = true → ρ ≤ f x) :
    ρ * l.countP p ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.countP_cons]
    by_cases hp : p a = true
    · have := hρ a hp
      simp only [hp, ite_true, Nat.cast_add, Nat.cast_one]
      linarith
    · have hpf : p a = false := by simpa using hp
      simp only [hpf, Bool.false_eq_true, ite_false, add_zero]
      linarith [h0 a]

namespace MorphicPresentation

variable (D : MorphicPresentation)

theorem sum_map_eq_sum_count_real (l : List D.Letter) (h : D.Letter → ℝ) :
    (l.map h).sum = ∑ c, (l.count c : ℝ) * h c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

/-- The `r`-weight of `σ^j(a)`. -/
def iterWeight (r : D.Letter → ℝ) (j : ℕ) (a : D.Letter) : ℝ := ((D.letterIter j a).map r).sum

theorem iterWeight_succ (r : D.Letter → ℝ) (j : ℕ) (a : D.Letter) :
    D.iterWeight r (j + 1) a = ((D.subst a).map (D.iterWeight r j)).sum := by
  unfold iterWeight
  rw [D.letterIter_add j 1 a, letterIter_one, List.map_flatMap, List.flatMap_def, List.sum_flatten,
    List.map_map]
  rfl

theorem iterWeight_passive {a₀ : D.Letter} {r : D.Letter → ℝ}
    (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0) {c : D.Letter} (hc : D.Passive a₀ c) (j : ℕ) :
    D.iterWeight r j c = 0 := by
  have h := D.activeCount_passive hc j
  unfold activeCount at h
  rw [List.countP_eq_zero] at h
  unfold iterWeight
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hr0 y fun hact => h y hy (by simpa using hact)

theorem iterWeight_active {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ}
    (hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0)
    (heig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b) :
    ∀ j a, D.Active a₀ a → D.iterWeight r j a = Λ ^ j * r a := by
  intro j
  induction j with
  | zero => intro a _; simp [iterWeight, letterIter]
  | succ j ih =>
    intro a ha
    rw [iterWeight_succ]
    have hcongr : (D.subst a).map (D.iterWeight r j) = (D.subst a).map (fun c => Λ ^ j * r c) := by
      refine List.map_congr_left fun c hc => ?_
      by_cases hca : D.Active a₀ c
      · exact ih c hca
      · rw [D.iterWeight_passive hr0 (D.passive_of_mem_subst ha hc hca) j, hr0 c hca, mul_zero]
    rw [hcongr, List.sum_map_mul_left, D.sum_map_eq_sum_count_real]
    have h2 : ∑ c, ((D.subst a).count c : ℝ) * r c = ∑ c, (D.incidence a c : ℝ) * r c := by
      simp [incidence]
    rw [h2, heig a ha, pow_succ]
    ring

end MorphicPresentation

open MorphicPresentation in
/-- Paper, d:dominant-component in growth form: for an ergodic probability, a growing
letter `a₀` of positive slot mass with no strict predecessor of positive mass, and a Perron vector
`r` of its component with value `Λ`, every strict descendant `c` satisfies `L_m(c)/Λ^m → 0`.
In the paper: "A strict descendant of value `Λ` would supply `≫ mΛ^m` slots", here as the
convergence of `∑_i L_i(c)/Λ^i`. -/
theorem dominantDescendantGrowth_of : DominantDescendantGrowth := by
  classical
  intro D hD ν hprob herg a₀ hgr hmass hpred Λ r hrpos hr0 heig c hac hca
  haveI := hprob
  have hT := herg.toMeasurePreserving
  have hG := D.ae_noPred ν hT a₀ hpred
  have ha₀ := D.active_self_of_mass hD ν hT hG hmass
  have hself : a₀ ∈ D.subst a₀ := (D.reaches_iff_mem_subst hD.2.1).mp ha₀.1
  have hmono : Monotone fun m => (D.tile m a₀).length :=
    monotone_nat_of_le_succ fun m => D.tile_length_le_of_mem_subst hself m
  have htop : Tendsto (fun m => (D.tile m a₀).length) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hmono fun b => ?_
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := not_bddAbove_iff.mp hgr b
    exact ⟨m, hm.le⟩
  have hL : Tendsto (fun m => ((D.tile m a₀).length : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp htop
  obtain ⟨c₁, hc₁, hev⟩ := D.activeCount_growth hD ν herg ha₀ hG hmass hL
  have hW := D.iterWeight_active hr0 heig
  have hr_nonneg : ∀ x, 0 ≤ r x := fun x => by
    by_cases hx : D.Active a₀ x
    · exact (hrpos x hx).le
    · exact (hr0 x hx).ge
  have hra₀ := hrpos a₀ ha₀
  -- `Λ ≥ 1`, since `a₀ ∈ σ(a₀)`
  have hΛ1 : 1 ≤ Λ := by
    have h1 : r a₀ ≤ D.iterWeight r 1 a₀ := by
      unfold iterWeight
      rw [letterIter_one]
      refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem hself)
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact hr_nonneg y
    rw [hW 1 a₀ ha₀, pow_one] at h1
    by_contra hlt
    push Not at hlt
    nlinarith
  have hΛ : 0 < Λ := by linarith
  -- extreme values of `r` on the component
  obtain ⟨x₀, hx₀, hmin⟩ := (Finset.univ.filter (D.Active a₀)).exists_min_image r
    ⟨a₀, by simp [ha₀]⟩
  set ρ := r x₀ with hρdef
  have hρ : 0 < ρ := hrpos x₀ (Finset.mem_filter.mp hx₀).2
  have hρle : ∀ x, D.Active a₀ x → ρ ≤ r x := fun x hx => hmin x (by simp [hx])
  set R := ∑ x, r x with hRdef
  have hRle : ∀ x, r x ≤ R := fun x =>
    Finset.single_le_sum (f := r) (fun y _ => hr_nonneg y) (Finset.mem_univ x)
  have hR : 0 < R := lt_of_lt_of_le hra₀ (hRle a₀)
  -- the number of active letters of `σ^j(a₀)` is `≍ Λ^j`
  have hup : ∀ j, ρ * (D.activeCount a₀ j a₀ : ℝ) ≤ Λ ^ j * r a₀ := by
    intro j
    rw [← hW j a₀ ha₀]
    unfold activeCount iterWeight
    exact mul_countP_le_list_sum _ _ _ _ hr_nonneg fun x hx => hρle x (by simpa using hx)
  have hlow : ∀ j, Λ ^ j * r a₀ ≤ R * (D.activeCount a₀ j a₀ : ℝ) := by
    intro j
    rw [← hW j a₀ ha₀]
    unfold activeCount iterWeight
    exact list_sum_map_le_mul_countP _ _ _ _ (fun x hx => hr0 x (by simpa using hx))
      fun x _ => hRle x
  -- the descendant is passive
  have hpc : D.Passive a₀ c := ⟨hac, fun h => hca h.2⟩
  have hpl : ∀ i, (D.tile i c).length ≤ D.passiveLength a₀ i := by
    intro i
    unfold passiveLength
    exact Finset.single_le_sum (f := fun e => (D.tile i e).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩)
  set f : ℕ → ℝ := fun i => ((D.tile i c).length : ℝ) / Λ ^ i with hfdef
  have hf0 : ∀ i, 0 ≤ f i := fun i => by positivity
  set B := Λ * R / (c₁ * ρ) with hBdef
  have hev' := (tendsto_add_atTop_nat 1).eventually hev
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev'
  have hpart : ∀ n, n₀ ≤ n → ∑ i ∈ Finset.range (n + 1), f i ≤ B := by
    intro n hn
    have hcn := hn₀ n hn
    -- `∑_j Λ^j L_{n−j}(c) ≤ Λ^n B`
    have hkey : r a₀ * ∑ j ∈ Finset.range (n + 1), Λ ^ j * ((D.tile (n - j) c).length : ℝ)
        ≤ r a₀ * (Λ ^ n * B) := by
      have hnat := D.sum_active_passive_le hD a₀ n a₀ ha₀
      have hnat' : ∑ j ∈ Finset.range (n + 1),
          (D.activeCount a₀ j a₀ : ℝ) * ((D.tile (n - j) c).length : ℝ) ≤
            ((D.tile (n + 1) a₀).length : ℝ) := by
        have : ∑ j ∈ Finset.range (n + 1), D.activeCount a₀ j a₀ * (D.tile (n - j) c).length ≤
            (D.tile (n + 1) a₀).length :=
          le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hpl (n - j))) hnat
        exact_mod_cast this
      calc r a₀ * ∑ j ∈ Finset.range (n + 1), Λ ^ j * ((D.tile (n - j) c).length : ℝ)
          = ∑ j ∈ Finset.range (n + 1), (Λ ^ j * r a₀) * ((D.tile (n - j) c).length : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j ∈ Finset.range (n + 1),
              (R * (D.activeCount a₀ j a₀ : ℝ)) * ((D.tile (n - j) c).length : ℝ) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlow j) (by positivity)
        _ = R * ∑ j ∈ Finset.range (n + 1),
              (D.activeCount a₀ j a₀ : ℝ) * ((D.tile (n - j) c).length : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ R * ((D.tile (n + 1) a₀).length : ℝ) := mul_le_mul_of_nonneg_left hnat' hR.le
        _ ≤ R * ((D.activeCount a₀ (n + 1) a₀ : ℝ) / c₁) := by
            refine mul_le_mul_of_nonneg_left ?_ hR.le
            rw [le_div_iff₀ hc₁]
            linarith
        _ ≤ R * (Λ ^ (n + 1) * r a₀ / ρ / c₁) := by
            refine mul_le_mul_of_nonneg_left ?_ hR.le
            refine div_le_div_of_nonneg_right ?_ hc₁.le
            rw [le_div_iff₀ hρ]
            linarith [hup (n + 1)]
        _ = r a₀ * (Λ ^ n * B) := by
            rw [hBdef, pow_succ]
            field_simp
    have hS := le_of_mul_le_mul_left hkey hra₀
    have hrefl : ∑ i ∈ Finset.range (n + 1), f i =
        ∑ j ∈ Finset.range (n + 1), f (n - j) := by
      rw [← Finset.sum_range_reflect f (n + 1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
    rw [hrefl]
    have hterm : ∀ j ∈ Finset.range (n + 1), f (n - j) =
        Λ ^ j * ((D.tile (n - j) c).length : ℝ) / Λ ^ n := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hfdef, div_eq_div_iff (pow_pos hΛ _).ne' (pow_pos hΛ _).ne',
        ← pow_sub_mul_pow Λ hjn]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_le_iff₀ (pow_pos hΛ _)]
    linarith
  have hbound : ∀ N, ∑ i ∈ Finset.range N, f i ≤ B := by
    intro N
    calc ∑ i ∈ Finset.range N, f i ≤ ∑ i ∈ Finset.range (N + n₀ + 1), f i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun i _ _ => hf0 i
      _ ≤ B := hpart (N + n₀) (by omega)
  have hs : Summable f := summable_of_sum_range_le hf0 hbound
  have := hs.tendsto_atTop_zero
  refine this.congr fun m => ?_
  simp [hfdef, tileLen]

end

end GelfondSarnak.Morphic
