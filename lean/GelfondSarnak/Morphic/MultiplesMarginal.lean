import GelfondSarnak.Morphic.TransferAssembly

/-!
# Marginals along multiples (Appendix E, `d:multiples-marginal`)

A limit `ρ_h` of `(h/N) ∑_{m ≤ N/h} δ_{x_{N,hm}}` is `≤ hρ`, `T^{Dh}`-invariant, and its
first `h` translates under `T^D` average to `ρ` (blocks of length `h`, dropping the
blocks with a reset). The density argument `d:density-power` (built on
`d:rational-primes`) makes `ρ_h` itself `T^D`-invariant when the prime divisors of `h`
avoid a finite set; then `ρ_h = ρ`. Here `ρ_h` is obtained as the first marginal of the
pair limit of `PairLimits.lean` with `p = q = h` on the full data.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate BoundedContinuousFunction ENNReal NNReal

variable {P : MorphicPresentation}

/-- Statement, proved (`densityPower_of`).
Paper: d:density-power (first assertion), with the finite prime set of
d:rational-primes. For a `T`-invariant probability `ν` on the tagged system carried by
finitely many tags there is a finite set `E` of primes such that, whenever no prime divisor
of `h` lies in `E`, every finite `T^{Dh}`-invariant measure `μ ≤ K ν` is `T^D`-invariant.
(Paper: "truncate its invariant density. The finite Fourier transform of its first `Dh`
translates splits each truncation into eigenvectors of orders dividing `Dh`. Such orders
divide `D`.") -/
def DensityPower : Prop :=
  ∀ (P : MorphicPresentation) (D : ℕ), 1 ≤ D →
    ∀ (ν : Measure P.SysPoint) [IsProbabilityMeasure ν],
      MeasurePreserving (P.sysStep 1) ν ν →
      (∃ T : Set ℂ, T.Finite ∧ ν {p | p.2 ∉ T} = 0) →
    ∃ E : Finset ℕ, ∀ h : ℕ, 1 ≤ h → (∀ p : ℕ, p.Prime → p ∣ h → p ∉ E) →
      ∀ (μ : Measure P.SysPoint) [IsFiniteMeasure μ],
        MeasurePreserving (P.sysStep (D * h)) μ μ →
        (∃ K : ℝ≥0∞, K ≠ ∞ ∧ μ ≤ K • ν) → μ.map (P.sysStep D) = μ

namespace EmpiricalData

variable (d : EmpiricalData P)

theorem full_pairSet_self {h : ℕ} (hh : 1 ≤ h) (j : ℕ) :
    d.full.pairSet j h h = Finset.Icc 1 (d.N j / h) := by
  classical
  unfold pairSet
  rw [max_self]
  refine Finset.filter_true_of_mem fun m hm => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
  have hle : h * m ≤ d.N j :=
    le_trans (Nat.mul_le_mul_left h h2) (Nat.mul_div_le (d.N j) h)
  have hpos : 1 ≤ h * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hmem : h * m ∈ d.full.window j := Finset.mem_Icc.mpr ⟨hpos, hle⟩
  exact ⟨hmem, hmem⟩

/-- Inside a block `[hm, hm+h)` without reset, `x_{hm+r} = T^{Dr} x_{hm}`. -/
theorem point_block_add {D j h m r : ℕ} (hh : 1 ≤ h) (hm1 : 1 ≤ m) (hhm : h * m ≤ d.N j)
    (hbad1 : m ∉ (d.resetSet D j).image (· / h)) (hbad2 : m ≠ d.N j / h) (hr : r ≤ h) :
    d.point j (h * m + r) = P.sysStep (D * r) (d.point j (h * m)) := by
  refine d.point_add_of_no_reset D j (h * m) r fun n h1 h2 => ?_
  have hdiv : n / h = m := Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h1)
    (by rw [add_mul, one_mul, mul_comm]; omega)
  have hnN : n ≤ d.N j := by
    by_contra hlt
    rw [not_le] at hlt
    apply hbad2
    exact (Nat.div_eq_of_lt_le (by rw [mul_comm]; exact hhm)
      (by rw [add_mul, one_mul, mul_comm]; omega)).symm
  have hn1 : 1 ≤ n := le_trans (le_trans hm1 (Nat.le_mul_of_pos_left m hh)) h1
  refine d.point_succ_of_notMem_resetSet (Finset.mem_Icc.mpr ⟨hn1, hnN⟩) fun hR => ?_
  exact hbad1 (Finset.mem_image.mpr ⟨n, hR, hdiv⟩)

/-- Regrouping `[h, h(M+1))` into the blocks `[hm, hm+h)`, `1 ≤ m ≤ M`. -/
theorem sum_blocks_eq {M : Type*} [AddCommMonoid M] (g : ℕ → M) {h : ℕ} (hh : 1 ≤ h)
    (K : ℕ) :
    ∑ r ∈ Finset.range h, ∑ m ∈ Finset.Icc 1 K, g (h * m + r) =
      ∑ n ∈ Finset.Ico h (h * K + h), g n := by
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => h * p.1 + p.2) (fun n => (n / h, n % h)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, r⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    simp only [Finset.mem_Ico]
    have h1 : h * 1 ≤ h * m := Nat.mul_le_mul_left h hp.1.1
    have h2 : h * m ≤ h * K := Nat.mul_le_mul_left h hp.1.2
    omega
  · intro n hn
    simp only [Finset.mem_Ico] at hn
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    refine ⟨⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by omega), ?_⟩, Nat.mod_lt _ (by omega)⟩
    have : n < (K + 1) * h := by rw [add_mul, one_mul, mul_comm]; exact hn.2
    have := (Nat.div_lt_iff_lt_mul (by omega)).mpr this
    omega
  · rintro ⟨m, r⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    simp only [Prod.mk.injEq]
    constructor
    · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp.2, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
  · intro n _
    exact Nat.div_add_mod n h
  · intro p _
    rfl

/-- Blocks of length `h`: `‖∑_{n ≤ N} f(x_n) - ∑_{r<h} ∑_{m ≤ N/h} f(T^{Dr} x_{hm})‖ ≤
2‖f‖ h (#resets + 2)`. -/
theorem norm_sum_sub_blocks_le (D j : ℕ) {h : ℕ} (hh : 1 ≤ h) (f : P.SysPoint →ᵇ ℂ) :
    ‖∑ n ∈ Finset.Icc 1 (d.N j), f (d.point j n) -
      ∑ r ∈ Finset.range h, ∑ m ∈ Finset.Icc 1 (d.N j / h),
        f (P.sysStep (D * r) (d.point j (h * m)))‖ ≤
      2 * ‖f‖ * h * ((d.resetSet D j).card + 2) := by
  classical
  set N := d.N j with hNdef
  set M := N / h with hM
  set G : ℕ → ℂ := fun n => f (d.point j n) with hG
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg _
  have hGb : ∀ n, ‖G n‖ ≤ ‖f‖ := fun n => f.norm_coe_le_norm _
  have hMN : h * M ≤ N := Nat.mul_div_le N h
  have hNM : N < h * M + h := by
    have := Nat.lt_div_mul_add (a := N) (b := h) (by omega)
    rw [mul_comm h M]; exact this
  -- the boundary
  have hB : ‖∑ n ∈ Finset.Icc 1 N, G n - ∑ n ∈ Finset.Ico h (h * M + h), G n‖ ≤
      2 * h * ‖f‖ := by
    rw [← Finset.sum_sdiff_sub_sum_sdiff]
    have hc1 : (Finset.Icc 1 N \ Finset.Ico h (h * M + h)).card ≤ h := by
      calc _ ≤ (Finset.Ico 1 h).card := by
            refine Finset.card_le_card fun n hn => ?_
            simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ico, not_and, not_lt] at hn
            simp only [Finset.mem_Ico]
            by_contra hlt
            have := hn.2 (by omega)
            omega
        _ ≤ h := by simp
    have hc2 : (Finset.Ico h (h * M + h) \ Finset.Icc 1 N).card ≤ h := by
      calc _ ≤ (Finset.Ico (N + 1) (h * M + h)).card := by
            refine Finset.card_le_card fun n hn => ?_
            simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ico, not_and, not_le] at hn
            simp only [Finset.mem_Ico]
            exact ⟨hn.2 (by omega), hn.1.2⟩
        _ ≤ h := by rw [Nat.card_Ico]; omega
    calc _ ≤ ‖∑ n ∈ Finset.Icc 1 N \ Finset.Ico h (h * M + h), G n‖ +
          ‖∑ n ∈ Finset.Ico h (h * M + h) \ Finset.Icc 1 N, G n‖ := norm_sub_le _ _
      _ ≤ (Finset.Icc 1 N \ Finset.Ico h (h * M + h)).card * ‖f‖ +
          (Finset.Ico h (h * M + h) \ Finset.Icc 1 N).card * ‖f‖ :=
          add_le_add (norm_sum_le_card_mul fun n _ => hGb n)
            (norm_sum_le_card_mul fun n _ => hGb n)
      _ ≤ h * ‖f‖ + h * ‖f‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) hf0)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hc2) hf0)
      _ = 2 * h * ‖f‖ := by ring
  -- the blocks with a reset
  set bad := (Finset.Icc 1 M).filter
    (fun m => m ∈ (d.resetSet D j).image (· / h) ∨ m = N / h) with hbad
  have hbadc : (bad.card : ℝ) ≤ (d.resetSet D j).card + 1 := by
    have : bad.card ≤ ((d.resetSet D j).image (· / h) ∪ {N / h}).card := by
      refine Finset.card_le_card fun m hm => ?_
      rcases (Finset.mem_filter.mp hm).2 with h1 | h1
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h1)
    have h2 := (Finset.card_union_le ((d.resetSet D j).image (· / h)) {N / h}).trans
      (add_le_add (Finset.card_image_le (s := d.resetSet D j) (f := (· / h))) le_rfl)
    rw [Finset.card_singleton] at h2
    exact_mod_cast this.trans h2
  have hE : ‖∑ r ∈ Finset.range h, ∑ m ∈ Finset.Icc 1 M,
      (G (h * m + r) - f (P.sysStep (D * r) (d.point j (h * m))))‖ ≤
      2 * ‖f‖ * h * ((d.resetSet D j).card + 1) := by
    rw [Finset.sum_comm]
    have hz : ∀ m ∈ Finset.Icc 1 M, m ∉ bad → ∑ r ∈ Finset.range h,
        (G (h * m + r) - f (P.sysStep (D * r) (d.point j (h * m)))) = 0 := by
      intro m hm hmb
      have hm' := Finset.mem_Icc.mp hm
      simp only [hbad, Finset.mem_filter, not_and, not_or] at hmb
      obtain ⟨hb1, hb2⟩ := hmb hm
      refine Finset.sum_eq_zero fun r hr => ?_
      have hhm : h * m ≤ N := le_trans (Nat.mul_le_mul_left h hm'.2) hMN
      rw [hG]
      simp only
      rw [d.point_block_add hh hm'.1 hhm hb1 hb2 (Finset.mem_range.mp hr).le, sub_self]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hz]
    have hin : ∀ m ∈ bad, ‖∑ r ∈ Finset.range h,
        (G (h * m + r) - f (P.sysStep (D * r) (d.point j (h * m))))‖ ≤ h * (2 * ‖f‖) := by
      intro m _
      have hterm : ∀ r ∈ Finset.range h,
          ‖G (h * m + r) - f (P.sysStep (D * r) (d.point j (h * m)))‖ ≤ 2 * ‖f‖ := by
        intro r _
        have e1 := hGb (h * m + r)
        have e2 := f.norm_coe_le_norm (P.sysStep (D * r) (d.point j (h * m)))
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add e1 e2
          _ = 2 * ‖f‖ := by ring
      have := norm_sum_le_card_mul hterm
      rwa [Finset.card_range] at this
    calc _ ≤ bad.card * (h * (2 * ‖f‖)) := norm_sum_le_card_mul hin
      _ ≤ ((d.resetSet D j).card + 1) * (h * (2 * ‖f‖)) := by gcongr
      _ = 2 * ‖f‖ * h * ((d.resetSet D j).card + 1) := by ring
  -- assembly
  have hsplit : ∑ n ∈ Finset.Icc 1 N, G n - ∑ r ∈ Finset.range h, ∑ m ∈ Finset.Icc 1 M,
      f (P.sysStep (D * r) (d.point j (h * m))) =
      (∑ n ∈ Finset.Icc 1 N, G n - ∑ n ∈ Finset.Ico h (h * M + h), G n) +
      ∑ r ∈ Finset.range h, ∑ m ∈ Finset.Icc 1 M,
        (G (h * m + r) - f (P.sysStep (D * r) (d.point j (h * m)))) := by
    rw [← sum_blocks_eq G hh M]
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * h * ‖f‖ + 2 * ‖f‖ * h * ((d.resetSet D j).card + 1) := add_le_add hB hE
    _ = 2 * ‖f‖ * h * ((d.resetSet D j).card + 2) := by ring

end EmpiricalData

theorem MorphicPresentation.sysStep_iterate (P : MorphicPresentation) (D r : ℕ) :
    (P.sysStep D)^[r] = P.sysStep (D * r) := by
  funext z
  induction r generalizing z with
  | zero => simp [MorphicPresentation.sysStep_zero]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← MorphicPresentation.sysStep_add, mul_add, mul_one,
        add_comm]

/-- Proof of d:multiples-marginal, first part: along a subsequence of any subsequence, the
measures `N⁻¹ ∑_{m ≤ N/h} δ_{x_{N,hm}}` converge to a finite measure `μ` (so `ρ_h = h μ`)
which is `T^{Dh}`-invariant, satisfies `μ ≤ ρ`, and whose first `h` translates under `T^D`
sum to `ρ` (blocks of length `h`, dropping the blocks with a reset). -/
theorem exists_multiples_limit {D : ℕ} {d : EmpiricalData P} (hN : Tendsto d.N atTop atTop)
    (hres : d.FewResets D) (htags : d.FiniteTags) {ρ : Measure P.SysPoint}
    (hρ : IsFullLimit d ρ) {h : ℕ} (hh : 1 ≤ h) (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure P.SysPoint, IsFiniteMeasure μ ∧
      MeasurePreserving (P.sysStep (D * h)) μ μ ∧ μ ≤ ρ ∧
      (∀ f : P.SysPoint →ᵇ ℂ, Tendsto (fun j => (h : ℂ) / d.N (ns (φ j)) *
        ∑ m ∈ Finset.Icc 1 (d.N (ns (φ j)) / h), f (d.point (ns (φ j)) (h * m))) atTop
          (𝓝 ((h : ℂ) * ∫ x, f x ∂μ))) ∧
      ∀ f : P.SysPoint →ᵇ ℂ,
        ∫ x, f x ∂ρ = ∑ r ∈ Finset.range h, ∫ x, f (P.sysStep (D * r) x) ∂μ := by
  classical
  have := hρ.1
  set T0 : Set ℂ := Set.range fun p : ℕ × ℕ => (d.point p.1 p.2).2 with hT0
  have hK1 : IsCompact (Set.univ ×ˢ T0 : Set P.SysPoint) :=
    isCompact_univ.prod htags.isCompact
  have hKK : IsCompact ((Set.univ ×ˢ T0 : Set P.SysPoint) ×ˢ (Set.univ ×ˢ T0)) :=
    hK1.prod hK1
  set d1 := d.reindex ns with hd1
  obtain ⟨φ, hφ, τ, hτfin, hτ⟩ := exists_subseq_tendsto_finiteMeasure hKK
    (fun j => d1.full.pairMeasure j h h) (fun j => d1.full.pairMeasure_univ_le j h h)
    (fun j => d1.full.pairMeasure_compl j h h hKK.isClosed.measurableSet fun m =>
      ⟨⟨Set.mem_univ _, ⟨(ns j, h * m), rfl⟩⟩, ⟨Set.mem_univ _, ⟨(ns j, h * m), rfl⟩⟩⟩)
  set ψ : ℕ → ℕ := ns ∘ φ with hψdef
  have hψ : Tendsto ψ atTop atTop := hns.comp hφ.tendsto_atTop
  set e := d.reindex ψ with he
  have hτe : ∀ f : P.SysPoint × P.SysPoint →ᵇ ℂ,
      Tendsto (fun j => ∫ z, f z ∂(e.full.pairMeasure j h h)) atTop (𝓝 (∫ z, f z ∂τ)) := hτ
  have hwin : ∀ j, e.full.window j ⊆ Finset.Icc 1 (e.full.N j) := fun j =>
    Finset.Subset.refl _
  have hres' : e.full.FewResets D := hres.comp hψ
  have hN' : Tendsto e.full.N atTop atTop := hN.comp hψ
  have hinv := pairLimit_invariant (d := e.full) hh hh hres' hN' hwin hτe
  have hρe : IsFullLimit e.full ρ := ⟨hρ.1, fun f => (hρ.2 f).comp hψ⟩
  have hmarg := pairLimit_marginal_le (d := e.full) hh Prod.fst continuous_fst
    (fun j m => rfl) (fun j m hm => (Finset.mem_filter.mp hm).2.1) hwin hρe hτe
  have hint : ∀ j (g : P.SysPoint →ᵇ ℂ), ∫ z, g z.1 ∂(e.full.pairMeasure j h h) =
      ((e.N j : ℂ))⁻¹ * ∑ m ∈ Finset.Icc 1 (e.N j / h), g (e.point j (h * m)) := by
    intro j g
    have := e.full.integral_pairMeasure j h h (g.compContinuous ⟨Prod.fst, continuous_fst⟩)
    rw [e.full_pairSet_self hh j] at this
    exact this
  have hmap : ∀ g : P.SysPoint →ᵇ ℂ, ∫ z, g z.1 ∂τ = ∫ x, g x ∂(τ.map Prod.fst) := fun g =>
    (integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable).symm
  refine ⟨φ, hφ, τ.map Prod.fst, inferInstance, ?_, hmarg, ?_, ?_⟩
  · -- invariance of the first marginal
    refine ⟨P.measurable_sysStep _, ?_⟩
    rw [Measure.map_map (P.measurable_sysStep _) measurable_fst]
    have : P.sysStep (D * h) ∘ Prod.fst =
        Prod.fst ∘ Prod.map (P.sysStep (D * h)) (P.sysStep (D * h)) := rfl
    rw [this, ← Measure.map_map measurable_fst hinv.measurable, hinv.map_eq]
  · -- the averages along multiples
    intro f
    have h1 := (hτe (f.compContinuous ⟨Prod.fst, continuous_fst⟩)).const_mul (h : ℂ)
    have h2 : ∫ z, (f.compContinuous ⟨Prod.fst, continuous_fst⟩) z ∂τ =
        ∫ x, f x ∂(τ.map Prod.fst) := hmap f
    rw [h2] at h1
    refine h1.congr fun j => ?_
    rw [show ∫ z, (f.compContinuous ⟨Prod.fst, continuous_fst⟩) z ∂(e.full.pairMeasure j h h) =
      ∫ z, f z.1 ∂(e.full.pairMeasure j h h) from rfl, hint j f, div_eq_mul_inv, mul_assoc]
    rfl
  · -- the translates average to `ρ`
    intro f
    let fr : ℕ → P.SysPoint →ᵇ ℂ := fun r =>
      f.compContinuous ⟨P.sysStep (D * r), P.continuous_sysStep _⟩
    have ha : Tendsto (fun j => ((e.N j : ℂ))⁻¹ *
        ∑ n ∈ Finset.Icc 1 (e.N j), f (e.point j n)) atTop (𝓝 (∫ x, f x ∂ρ)) := hρe.2 f
    have hb : Tendsto (fun j => ∑ r ∈ Finset.range h, ((e.N j : ℂ))⁻¹ *
        ∑ m ∈ Finset.Icc 1 (e.N j / h), f (P.sysStep (D * r) (e.point j (h * m)))) atTop
        (𝓝 (∑ r ∈ Finset.range h, ∫ x, f (P.sysStep (D * r) x) ∂(τ.map Prod.fst))) := by
      refine tendsto_finsetSum _ fun r _ => ?_
      have h1 := hτe ((fr r).compContinuous ⟨Prod.fst, continuous_fst⟩)
      rw [show ∫ z, ((fr r).compContinuous ⟨Prod.fst, continuous_fst⟩) z ∂τ =
        ∫ z, fr r z.1 ∂τ from rfl, hmap (fr r)] at h1
      refine h1.congr fun j => ?_
      rw [show ∫ z, ((fr r).compContinuous ⟨Prod.fst, continuous_fst⟩) z
        ∂(e.full.pairMeasure j h h) = ∫ z, fr r z.1 ∂(e.full.pairMeasure j h h) from rfl,
        hint j (fr r)]
      rfl
    have hRN : Tendsto (fun j => ((e.resetSet D j).card : ℝ) / e.N j) atTop (𝓝 0) :=
      hres.comp hψ
    have hinvN : Tendsto (fun j => ((e.N j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN')
    have hmaj : Tendsto (fun j => 2 * ‖f‖ * h * (((e.resetSet D j).card : ℝ) / e.N j +
        2 * ((e.N j : ℝ))⁻¹)) atTop (𝓝 0) := by
      simpa using (hRN.add (hinvN.const_mul 2)).const_mul (2 * ‖f‖ * h)
    have hdiff : Tendsto (fun j => ((e.N j : ℂ))⁻¹ *
        ∑ n ∈ Finset.Icc 1 (e.N j), f (e.point j n) - ∑ r ∈ Finset.range h, ((e.N j : ℂ))⁻¹ *
        ∑ m ∈ Finset.Icc 1 (e.N j / h), f (P.sysStep (D * r) (e.point j (h * m)))) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [hN'.eventually_ge_atTop 1] with j hj
      rw [← Finset.mul_sum, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
      have hNpos : (0 : ℝ) < e.N j := by exact_mod_cast hj
      calc ((e.N j : ℝ))⁻¹ * ‖∑ n ∈ Finset.Icc 1 (e.N j), f (e.point j n) -
            ∑ r ∈ Finset.range h, ∑ m ∈ Finset.Icc 1 (e.N j / h),
              f (P.sysStep (D * r) (e.point j (h * m)))‖
          ≤ ((e.N j : ℝ))⁻¹ * (2 * ‖f‖ * h * ((e.resetSet D j).card + 2)) :=
            mul_le_mul_of_nonneg_left (e.norm_sum_sub_blocks_le D j hh f) (by positivity)
        _ = 2 * ‖f‖ * h * (((e.resetSet D j).card : ℝ) / e.N j + 2 * ((e.N j : ℝ))⁻¹) := by
            field_simp
    have hlim := hb.add hdiff
    simp only [add_sub_cancel, add_zero] at hlim
    exact tendsto_nhds_unique ha hlim

/-- Two finite measures with the same integrals of all complex bounded continuous
functions agree. -/
theorem measure_eq_of_integral_bcf_eq {μ μ' : Measure P.SysPoint} [IsFiniteMeasure μ]
    [IsFiniteMeasure μ'] (h : ∀ f : P.SysPoint →ᵇ ℂ, ∫ x, f x ∂μ = ∫ x, f x ∂μ') : μ = μ' := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have h1 := h (bcfOfReal g)
  have e1 : ∫ x, bcfOfReal g x ∂μ = ((∫ x, g x ∂μ : ℝ) : ℂ) := integral_ofReal
  have e2 : ∫ x, bcfOfReal g x ∂μ' = ((∫ x, g x ∂μ' : ℝ) : ℂ) := integral_ofReal
  rw [e1, e2] at h1
  exact_mod_cast h1

/-- The full limit is `T^D`-invariant (the case `h = 1` of `exists_multiples_limit`). -/
theorem IsFullLimit.invariant {D : ℕ} {d : EmpiricalData P} (hN : Tendsto d.N atTop atTop)
    (hres : d.FewResets D) (htags : d.FiniteTags) {ρ : Measure P.SysPoint}
    (hρ : IsFullLimit d ρ) : MeasurePreserving (P.sysStep D) ρ ρ := by
  have := hρ.1
  obtain ⟨-, -, μ, hμfin, hμinv, -, -, hid⟩ :=
    exists_multiples_limit hN hres htags hρ le_rfl id tendsto_id
  have hμρ : μ = ρ := by
    refine measure_eq_of_integral_bcf_eq fun f => ?_
    rw [hid f, Finset.sum_range_one, mul_zero, P.sysStep_zero]
    rfl
  rw [mul_one, hμρ] at hμinv
  exact hμinv

/-- The tags of `ν = D⁻¹ ∑ T^r_* ρ` lie in the finite set of tags of the data. -/
theorem exists_tags_averagedMeasure {D : ℕ} {d : EmpiricalData P} (hst : d.Standing)
    (htags : d.FiniteTags) {ρ : Measure P.SysPoint} (hρ : IsFullLimit d ρ) :
    ∃ T : Set ℂ, T.Finite ∧ averagedMeasure D ρ {p | p.2 ∉ T} = 0 := by
  have := hρ.1
  set T0 : Set ℂ := Set.range fun p : ℕ × ℕ => (d.point p.1 p.2).2 with hT0
  have hcl0 : IsClosed {p : P.SysPoint | p.2 ∈ T0} := htags.isClosed.preimage continuous_snd
  have h1 := hρ.measure_closed_eq_one (hst.tendsto_N.eventually_ge_atTop 1) hcl0
    (fun j n => ⟨(j, n), rfl⟩)
  have hρT : ρ {p | p.2 ∉ T0} = 0 := (prob_compl_eq_zero_iff hcl0.measurableSet).mpr h1
  exact ⟨T0, htags, averagedMeasure_tags ρ htags.measurableSet hρT⟩

/-- Paper: d:multiples-marginal. Proves `MultiplesMarginal` from
`d:density-power` (`DensityPower`): a limit `ρ_h` is `≤ hρ ≤ hDν`, `T^{Dh}`-invariant, its
`h` translates under `T^D` average to `ρ`, and `d:density-power` makes it `T^D`-invariant,
so `ρ_h = ρ`; every subsequence has a further subsequence with this limit. -/
theorem multiplesMarginal_of (hDP : DensityPower) : MultiplesMarginal := by
  intro P D hD d hst hres htags ρ hρ
  have := hρ.1
  have hρinv : MeasurePreserving (P.sysStep D) ρ ρ :=
    hρ.invariant hst.tendsto_N hres htags
  have : IsProbabilityMeasure (averagedMeasure D ρ) := isProbabilityMeasure_averagedMeasure hD ρ
  have hν := averagedMeasure_invariant hD hρinv
  obtain ⟨E, hE⟩ := hDP P D hD (averagedMeasure D ρ) hν
    (exists_tags_averagedMeasure hst htags hρ)
  refine ⟨E, fun h hh hhE f => ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, -, μ, hμfin, hμinv, hμρ, hlim, hid⟩ :=
    exists_multiples_limit hst.tendsto_N hres htags hρ hh ns hns
  have hμD : μ.map (P.sysStep D) = μ := hE h hh hhE μ hμinv
    ⟨D, ENNReal.natCast_ne_top D, hμρ.trans (le_smul_averagedMeasure hD ρ)⟩
  have hmp : MeasurePreserving (P.sysStep D) μ μ := ⟨P.measurable_sysStep D, hμD⟩
  have hμr : ∀ r, ∫ x, f (P.sysStep (D * r) x) ∂μ = ∫ x, f x ∂μ := by
    intro r
    have hit := hmp.iterate r
    rw [P.sysStep_iterate] at hit
    rw [← integral_map hit.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      hit.map_eq]
  have hρf : ∫ x, f x ∂ρ = (h : ℂ) * ∫ x, f x ∂μ := by
    rw [hid f, Finset.sum_congr rfl fun r _ => hμr r, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  refine ⟨φ, ?_⟩
  rw [hρf]
  exact hlim f

end

end GelfondSarnak.Morphic
