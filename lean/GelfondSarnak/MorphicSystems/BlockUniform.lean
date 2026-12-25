import GelfondSarnak.MorphicSystems.Unconditional

/-!
# The uniform form from the block form, and continuous factors

Paper, proof of d:block (sections/morphic-block-conclusion): "For a selected interval and
shifted orbit, partition into that interval and its at most two complementary intervals, and
start its block at `T^{Da_I+s}x`. This gives the asserted uniform interval result."

Everything is proved for an arbitrary system `(X, T)`: `BlockOrthogonality P D F b` is by
definition `FactorBlockOrthogonality P.orbitShift D F b`, and `ArrayUniformLinearOrthogonality`,
`UniformLinearOrthogonality` are the corresponding instances of
`FactorArrayUniformLinearOrthogonality`.
-/

set_option autoImplicit false

namespace GelfondSarnak.MorphicSystems

open Filter Topology GelfondSarnak.Morphic
open scoped BigOperators

/-! ### The partition into one selected interval and its complement -/

theorem nextStart_eq_of {S : Finset ℕ} {N a c : ℕ} (hmin : ∀ s ∈ S, a < s → c ≤ s)
    (hc : (c ∈ S ∧ a < c) ∨ (c = N + 1 ∧ ∀ s ∈ S, s ≤ a)) : nextStart S N a = c := by
  unfold nextStart
  split_ifs with h
  · rcases hc with ⟨hcS, hac⟩ | ⟨-, hle⟩
    · refine le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hcS, hac⟩)) ?_
      exact Finset.le_min' _ _ _ fun s hs =>
        hmin s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
    · obtain ⟨s, hs⟩ := h
      have h1 := hle s (Finset.mem_filter.mp hs).1
      have h2 := (Finset.mem_filter.mp hs).2
      omega
  · rcases hc with ⟨hcS, hac⟩ | ⟨rfl, -⟩
    · exact absurd ⟨c, Finset.mem_filter.mpr ⟨hcS, hac⟩⟩ h
    · rfl

/-- The left endpoints of the partition of `[1,N]` into `[1,lo)`, `[lo,hi]`, `(hi,N]`. -/
def triStarts (N lo hi : ℕ) : Finset ℕ :=
  ({1, lo, hi + 1} : Finset ℕ).filter fun a => 1 ≤ a ∧ a ≤ N

theorem triStarts_partition (N lo hi : ℕ) : IsIntervalPartitionStarts (triStarts N lo hi) N :=
  ⟨fun a ha => Finset.mem_Icc.mpr (Finset.mem_filter.mp ha).2,
    fun hN => Finset.mem_filter.mpr ⟨by simp, le_rfl, hN⟩⟩

theorem card_triStarts_le (N lo hi : ℕ) : (triStarts N lo hi).card ≤ 3 :=
  (Finset.card_filter_le _ _).trans Finset.card_le_three

theorem triStarts_sparse (lo hi : ℕ → ℕ) :
    Tendsto (fun N : ℕ => ((triStarts N (lo N) (hi N)).card : ℝ) / N) atTop (𝓝 0) := by
  refine squeeze_zero (fun N => by positivity) (fun N => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat 3)
  have h : ((triStarts N (lo N) (hi N)).card : ℝ) ≤ 3 := by
    exact_mod_cast card_triStarts_le N (lo N) (hi N)
  gcongr

theorem mem_triStarts_lo {N lo hi : ℕ} (hlo : 1 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ N) :
    lo ∈ triStarts N lo hi :=
  Finset.mem_filter.mpr ⟨by simp, hlo, by omega⟩

theorem block_triStarts {N lo hi : ℕ} (hlo : 1 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ N) :
    block (triStarts N lo hi) N lo = Finset.Icc lo hi := by
  have hnext : nextStart (triStarts N lo hi) N lo = hi + 1 := by
    refine nextStart_eq_of (fun s hs hlt => ?_) ?_
    · have hs' := (Finset.mem_filter.mp hs).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
      rcases hs' with rfl | rfl | rfl <;> omega
    · rcases Nat.lt_or_ge hi N with h | h
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨by simp, by omega, by omega⟩, by omega⟩
      · refine Or.inr ⟨by omega, fun s hs => ?_⟩
        obtain ⟨hs', -, hsN⟩ := Finset.mem_filter.mp hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
        rcases hs' with rfl | rfl | rfl <;> omega
  rw [block, hnext]
  ext n
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-! ### From the block form to the uniform interval form -/

/-- Generic interval form: from a block bound for the observable family `f k x` (`f k x`
plays the role of `F(T^{Dk} x)`), one interval with an arbitrary point. -/
theorem uniform_of_blockFamily {X : Type*} {f : ℕ → X → ℂ} {b : ℕ → ℕ → ℂ}
    (h : ∀ starts : ℕ → Finset ℕ, (∀ N, IsIntervalPartitionStarts (starts N) N) →
      Tendsto (fun N : ℕ => ((starts N).card : ℝ) / N) atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x : ℕ → X,
        ∑ a ∈ starts N, ‖∑ n ∈ block (starts N) N a, b N n * f (n - a) (x a)‖ ≤ ε * N) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (x : X) (lo hi : ℕ), 1 ≤ lo → hi ≤ N →
      ‖∑ n ∈ Finset.Icc lo hi, b N n * f (n - lo) x‖ ≤ ε * N := by
  intro ε hε
  set Q : ℕ → Prop := fun N => ∀ (x : X) (lo hi : ℕ), 1 ≤ lo → hi ≤ N →
      ‖∑ n ∈ Finset.Icc lo hi, b N n * f (n - lo) x‖ ≤ ε * N with hQ
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨x₀⟩ : Nonempty X := by
    obtain ⟨N, hN⟩ := hcon.exists
    simp only [not_forall] at hN
    obtain ⟨x, -⟩ := hN
    exact ⟨x⟩
  have hdata : ∀ N : ℕ, ∃ t : X × ℕ × ℕ, ¬ Q N →
      1 ≤ t.2.1 ∧ t.2.2 ≤ N ∧
        ε * N < ‖∑ n ∈ Finset.Icc t.2.1 t.2.2, b N n * f (n - t.2.1) t.1‖ := by
    intro N
    by_cases hN : Q N
    · exact ⟨(x₀, 0, 0), fun h' => absurd hN h'⟩
    · have hN' := hN
      simp only [hQ, not_forall, not_le] at hN'
      obtain ⟨x, lo, hi, hlo, hhi, hlt⟩ := hN'
      exact ⟨(x, lo, hi), fun _ => ⟨hlo, hhi, hlt⟩⟩
  choose t ht using hdata
  have hev := h (fun N => triStarts N (t N).2.1 (t N).2.2)
    (fun N => triStarts_partition _ _ _) (triStarts_sparse _ _) ε hε
  obtain ⟨N, hN1, hN2⟩ := (hcon.and_eventually hev).exists
  obtain ⟨hlo, hhi, hlt⟩ := ht N hN1
  by_cases hle : (t N).2.1 ≤ (t N).2.2
  · have hmem := mem_triStarts_lo hlo hle hhi
    have hsum := hN2 fun _ => (t N).1
    have hsingle := Finset.single_le_sum
      (f := fun a => ‖∑ n ∈ block (triStarts N (t N).2.1 (t N).2.2) N a,
        b N n * f (n - a) (t N).1‖) (fun _ _ => norm_nonneg _) hmem
    rw [block_triStarts hlo hle hhi] at hsingle
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero] at hlt
    have : (0 : ℝ) ≤ ε * N := by positivity
    linarith

theorem iterate_mul_sub_add {X : Type*} (T : X → X) (D s lo n : ℕ) (hn : lo ≤ n) (x : X) :
    T^[D * (n - lo)] (T^[D * lo + s] x) = T^[D * n + s] x := by
  rw [← Function.iterate_add_apply]
  congr 1
  have : D * n = D * (n - lo) + D * lo := by rw [← Nat.mul_add, Nat.sub_add_cancel hn]
  omega

/-- Paper: d:block, last sentence, for an arbitrary system `(X, T)`: the block form implies
the uniform point, shift and interval form. -/
theorem FactorBlockOrthogonality.arrayUniform {X : Type*} [TopologicalSpace X] {T : X → X}
    {D : ℕ} {F : C(X, ℂ)} {b : ℕ → ℕ → ℂ} (h : FactorBlockOrthogonality T D F b) :
    FactorArrayUniformLinearOrthogonality T D F b := by
  intro ε hε
  have hu := uniform_of_blockFamily (f := fun k x => F (T^[D * k] x)) h ε hε
  filter_upwards [hu] with N hN x s lo hi hlo hhi
  have := hN (T^[D * lo + s] x) lo hi hlo hhi
  have e : ∑ n ∈ Finset.Icc lo hi, b N n * F (T^[D * n + s] x) =
      ∑ n ∈ Finset.Icc lo hi, b N n * F (T^[D * (n - lo)] (T^[D * lo + s] x)) :=
    Finset.sum_congr rfl fun n hn => by
      rw [iterate_mul_sub_add T D s lo n (Finset.mem_Icc.mp hn).1]
  rw [e]
  exact this

/-! ### Continuous factors -/

theorem iterate_factor {X Y : Type*} {T : X → X} {S : Y → Y} {φ : X → Y}
    (hcomm : ∀ x, φ (T x) = S (φ x)) (k : ℕ) (x : X) : S^[k] (φ x) = φ (T^[k] x) :=
  ((Function.Semiconj.iterate_right (f := φ) (fun x => hcomm x) k) x).symm

/-- The block form passes to every continuous shift-commuting factor. -/
theorem factorBlock_of_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : X → X} {S : Y → Y} (φ : C(X, Y)) (hsurj : Function.Surjective φ)
    (hcomm : ∀ x, φ (T x) = S (φ x)) {D : ℕ} {G : C(Y, ℂ)} {b : ℕ → ℕ → ℂ}
    (h : FactorBlockOrthogonality T D (G.comp φ) b) : FactorBlockOrthogonality S D G b := by
  intro starts hS hsp ε hε
  filter_upwards [h starts hS hsp ε hε] with N hN y
  have := hN fun a => Function.surjInv hsurj (y a)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_) this
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ContinuousMap.comp_apply, ← iterate_factor hcomm, Function.surjInv_eq hsurj]

/-- The uniform form passes to every continuous shift-commuting factor. -/
theorem factorArrayUniform_of_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : X → X} {S : Y → Y} (φ : C(X, Y)) (hsurj : Function.Surjective φ)
    (hcomm : ∀ x, φ (T x) = S (φ x)) {D : ℕ} {G : C(Y, ℂ)} {b : ℕ → ℕ → ℂ}
    (h : FactorArrayUniformLinearOrthogonality T D (G.comp φ) b) :
    FactorArrayUniformLinearOrthogonality S D G b := by
  intro ε hε
  filter_upwards [h ε hε] with N hN y s lo hi hlo hhi
  obtain ⟨x, rfl⟩ := hsurj y
  have := hN x s lo hi hlo hhi
  simpa only [ContinuousMap.comp_apply, iterate_factor hcomm] using this

/-! ### The one-sided system -/

theorem arrayUniform_of_block {P : MorphicPresentation} {D : ℕ} {F : C(P.OrbitClosure, ℂ)}
    {b : ℕ → ℕ → ℂ} (h : BlockOrthogonality P D F b) : ArrayUniformLinearOrthogonality P D F b :=
  FactorBlockOrthogonality.arrayUniform (T := P.orbitShift) h

/-- Paper: d:block on the one-sided system and its factors (block and uniform forms), for every
array satisfying the hypotheses of d:block, unconditional. -/
theorem blockConclusion_oneSided (P : MorphicPresentation) (D : ℕ) (hD : 1 ≤ D)
    (b : ℕ → ℕ → ℂ) (C : ℝ) (hb : ∀ N n, ‖b N n‖ ≤ C)
    (hmult : ∀ N, CoprimeMultiplicative (b N)) (htwo : TwoPointCondition b) :
    (∀ F : C(P.OrbitClosure, ℂ),
      BlockOrthogonality P D F b ∧ ArrayUniformLinearOrthogonality P D F b) ∧
    (∀ (Y : Type) [TopologicalSpace Y] (S : Y → Y) (φ : C(P.OrbitClosure, Y)),
      Function.Surjective φ → (∀ x, φ (P.orbitShift x) = S (φ x)) →
      ∀ G : C(Y, ℂ),
        FactorBlockOrthogonality S D G b ∧ FactorArrayUniformLinearOrthogonality S D G b) := by
  have hB : ∀ F : C(P.OrbitClosure, ℂ), BlockOrthogonality P D F b := fun F =>
    blockOrthogonality_holds P D hD F b C hb hmult htwo
  refine ⟨fun F => ⟨hB F, arrayUniform_of_block (hB F)⟩, ?_⟩
  intro Y _ S φ hsurj hcomm G
  have hfb : FactorBlockOrthogonality S D G b :=
    factorBlock_of_surjective (T := P.orbitShift) φ hsurj hcomm (hB (G.comp φ))
  exact ⟨hfb, hfb.arrayUniform⟩

end GelfondSarnak.MorphicSystems
