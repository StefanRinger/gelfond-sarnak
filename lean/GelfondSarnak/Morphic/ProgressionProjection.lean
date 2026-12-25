import GelfondSarnak.Morphic.CyclicApprox

/-!
# The progression projection (`d:progression-projection`)

Paper, Appendix E, proof of `d:integral-pair`: "We also need the following spectral
observation, which uses only unique ergodicity. Partition `[0,N)` into at most `B₁` intervals,
then into residues modulo `B₂`, with `B₁, B₂` fixed. If `E_N` is conditional expectation onto
this partition, then
`limsup_N sup_{x, 𝒫_N} ‖E_N(F(T^{an}x))‖_{L²([0,N))} ≤ √a ‖F_s‖₂`.
Without `E_N` the corresponding bound is `√a ‖F‖₂`."

Formalization. An interval `[lo, lo + L)` splits into the progressions
`lo + t + B₂ m`, `t < B₂`, `m < cellLen L B₂ t` (the residue classes modulo `B₂`, counted
from the left end). The unnormalized squared norm of the conditional expectation is
`projSq f c B₁ B₂ = ∑_{i<B₁} ∑_{t<B₂} |cell sum|² / |cell|` for cut points
`c 0 ≤ c 1 ≤ … ≤ c B₁ ≤ N`; the theorem `progression_projection` says
`projSq ≤ N (a ‖F_s‖₂² + ε)` for all large `N`, uniformly in the point and the cut points.
`empirical_sq_bound` is the version without `E_N`: `∑_{n<N} |G(T^{an}x)|² ≤ N (a ‖G‖₂² + ε)`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GelfondSarnak.Morphic

noncomputable section

/-! ### Cells of an interval -/

/-- The number of `m ≥ 0` with `t + B m < L`. -/
def cellLen (L B t : ℕ) : ℕ := (L + (B - 1) - t) / B

/-- The sum of `f` over the cell `lo + t + B m`, `m < cellLen L B t`. -/
def cellSum (f : ℕ → ℂ) (lo L B t : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (cellLen L B t), f (lo + t + B * m)

/-- The unnormalized squared `L²` norm of the conditional expectation of `f` onto the
partition of `[c 0, c B₁)` into `B₁` intervals and residues modulo `B₂`. -/
def projSq (f : ℕ → ℂ) (c : ℕ → ℕ) (B₁ B₂ : ℕ) : ℝ :=
  ∑ i ∈ Finset.range B₁, ∑ t ∈ Finset.range B₂,
    ‖cellSum f (c i) (c (i + 1) - c i) B₂ t‖ ^ 2 / cellLen (c (i + 1) - c i) B₂ t

theorem cellLen_ge (L B t : ℕ) (ht : t < B) : L / B ≤ cellLen L B t :=
  Nat.div_le_div_right (by omega)

theorem cellLen_le (L B t : ℕ) (hB : 1 ≤ B) : cellLen L B t ≤ L / B + 1 := by
  calc cellLen L B t ≤ (L + B) / B := Nat.div_le_div_right (by omega)
    _ = L / B + 1 := Nat.add_div_right L (by omega)

theorem cell_term_le (f : ℕ → ℂ) (S : ℝ) (hS : ∀ n, ‖f n‖ ≤ S) (lo L B t : ℕ) :
    ‖cellSum f lo L B t‖ ^ 2 / cellLen L B t ≤ cellLen L B t * S ^ 2 := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hsum : ‖cellSum f lo L B t‖ ≤ cellLen L B t * S := by
    unfold cellSum
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.range (cellLen L B t), ‖f (lo + t + B * m)‖
        ≤ ∑ m ∈ Finset.range (cellLen L B t), S := Finset.sum_le_sum fun m _ => hS _
      _ = cellLen L B t * S := by simp
  rcases Nat.eq_zero_or_pos (cellLen L B t) with h0 | hpos
  · rw [h0]; simp
  · have hp : (0 : ℝ) < cellLen L B t := by exact_mod_cast hpos
    rw [div_le_iff₀ hp]
    have := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    nlinarith

/-- Short intervals: the cells of an interval of length `L` contribute at most
`(L + B) S²`. -/
theorem sum_cell_terms_le (f : ℕ → ℂ) (S : ℝ) (hS : ∀ n, ‖f n‖ ≤ S) (lo L B : ℕ)
    (hB : 1 ≤ B) :
    ∑ t ∈ Finset.range B, ‖cellSum f lo L B t‖ ^ 2 / cellLen L B t ≤ (L + B) * S ^ 2 := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  calc ∑ t ∈ Finset.range B, ‖cellSum f lo L B t‖ ^ 2 / cellLen L B t
      ≤ ∑ t ∈ Finset.range B, ((L / B + 1 : ℕ) : ℝ) * S ^ 2 := by
        refine Finset.sum_le_sum fun t _ => (cell_term_le f S hS lo L B t).trans ?_
        gcongr
        exact_mod_cast cellLen_le L B t hB
    _ = (B * (L / B) + B : ℕ) * S ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        push_cast
        ring
    _ ≤ (L + B) * S ^ 2 := by
        gcongr
        have := Nat.mul_div_le L B
        exact_mod_cast (by omega : B * (L / B) + B ≤ L + B)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace.PseudoMetrizableSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-! ### The cyclic tuple bound for a continuous function -/

theorem cyclic_le_smul {T : X → X} (hT : Measurable T) {ν : Measure X}
    [IsProbabilityMeasure ν]
    (hUE : ∀ μ : Measure X, IsProbabilityMeasure μ → μ.map T = μ → μ = ν)
    {a B : ℕ} (ha : 1 ≤ a) (hB : 1 ≤ B) (ξ : ℕ → Measure X)
    [hξp : ∀ r, IsProbabilityMeasure (ξ r)]
    (hcyc : ∀ r, (ξ r).map (T^[a]) = ξ (r + 1)) (hper : ∀ r, ξ (r + B) = ξ r) :
    ∀ r ∈ Finset.range B, ξ r ≤ ((a * B : ℕ) : ℝ≥0∞) • ν := by
  set S := ∑ r ∈ Finset.range B, ξ r with hSdef
  have hS : S.map (T^[a]) = S := by
    rw [hSdef, map_finset_sum' _ _ (hT.iterate a)]
    simp_rw [hcyc]
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    rw [Finset.sum_range_succ (fun r => ξ (r + 1)), Finset.sum_range_succ' (fun r => ξ r)]
    rw [show B' + 1 = 0 + (B' + 1) by omega, hper 0]
  have hSu : S Set.univ = B := by
    rw [hSdef, Measure.coe_finsetSum, Finset.sum_apply]
    simp
  have hSle : S ≤ ((a * B : ℕ) : ℝ≥0∞) • ν := by
    have := le_smul_of_map_iterate_eq hT hUE ha S hS
    rwa [hSu, ← Nat.cast_mul] at this
  intro r hr
  refine le_trans (Measure.le_iff'.mpr fun s => ?_) hSle
  rw [hSdef, Measure.coe_finsetSum, Finset.sum_apply]
  exact Finset.single_le_sum (f := fun r => ξ r s) (fun _ _ => zero_le) hr

theorem sum_sq_integral_le_of_cyclic_fun {T : X → X} (hT : Measurable T) {ν : Measure X}
    [IsProbabilityMeasure ν] (hν : MeasurePreserving T ν ν)
    (hUE : ∀ μ : Measure X, IsProbabilityMeasure μ → μ.map T = μ → μ = ν)
    {a B : ℕ} (ha : 1 ≤ a) (hB : 1 ≤ B) (ξ : ℕ → Measure X)
    [hξp : ∀ r, IsProbabilityMeasure (ξ r)]
    (hcyc : ∀ r, (ξ r).map (T^[a]) = ξ (r + 1)) (hper : ∀ r, ξ (r + B) = ξ r)
    (v : Lp ℂ 2 ν) (F : X → ℂ) (hFv : (v : X → ℂ) =ᵐ[ν] F) :
    ∑ r ∈ Finset.range B, ‖∫ x, F x ∂(ξ r)‖ ^ 2 ≤ a * B * acDist (koopman hν) v ^ 2 := by
  have hle := cyclic_le_smul hT hUE ha hB ξ hcyc hper
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun r hr => ?_))
    (sum_sq_integral_le_of_cyclic hT hν hUE ha hB ξ hcyc hper v)
  have hac : ξ r ≪ ν := Measure.absolutelyContinuous_of_le_smul (hle r hr)
  rw [integral_congr_ae (hac.ae_le hFv)]

/-! ### The progression projection -/

/-- Paper, equation d:progression-projection (in `d:integral-pair`), proved from unique
ergodicity: for fixed `a`, `B₁`, `B₂`, a continuous `F` and `ε > 0`, for all large `N`, all
points `z` and all cut points `c 0 ≤ … ≤ c B₁ ≤ N`, the conditional expectation of
`n ↦ F(T^{an} z)` onto the partition into `B₁` intervals and residues modulo `B₂` has squared
norm at most `N (a ‖F_s‖₂² + ε)`. -/
theorem progression_projection {T : X → X} (hT : Continuous T) {ν : Measure X}
    [IsProbabilityMeasure ν] (hν : MeasurePreserving T ν ν)
    (hUE : ∀ μ : Measure X, IsProbabilityMeasure μ → μ.map T = μ → μ = ν)
    {a B₁ B₂ : ℕ} (ha : 1 ≤ a) (hB₂ : 1 ≤ B₂) (F : X →ᵇ ℂ) (v : Lp ℂ 2 ν)
    (hFv : (v : X → ℂ) =ᵐ[ν] F) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ z : X, ∀ c : ℕ → ℕ, Monotone c → c B₁ ≤ N →
      projSq (fun n => F (T^[a * n] z)) c B₁ B₂ ≤
        N * (a * acDist (koopman hν) v ^ 2 + ε) := by
  set S := ‖F‖ with hSdef
  set s := acDist (koopman hν) v with hsdef
  have hS0 : 0 ≤ S := norm_nonneg _
  have hs0 : 0 ≤ s := Metric.infDist_nonneg
  have hFS : ∀ x, ‖F x‖ ≤ S := fun x => F.norm_coe_le_norm x
  -- parameters
  set e₀ := min 1 (ε / (3 * (2 * S + 1))) with he₀def
  have hden : 0 < 3 * (2 * S + 1) := by positivity
  have he₀ : 0 < e₀ := lt_min one_pos (div_pos hε hden)
  have he₀1 : e₀ ≤ 1 := min_le_left _ _
  have he₀2 : e₀ * (2 * S + 1) ≤ ε / 3 := by
    have h := min_le_right 1 (ε / (3 * (2 * S + 1)))
    rw [← he₀def] at h
    calc e₀ * (2 * S + 1) ≤ ε / (3 * (2 * S + 1)) * (2 * S + 1) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = ε / 3 := by field_simp
  obtain ⟨M₀, hM₀⟩ := exists_cyclic_approx T hT a B₂ hB₂ F (e₀ / 2) (by positivity)
  obtain ⟨M₁, hM₁⟩ := exists_nat_ge (2 * S / e₀)
  set M₂ := max (max M₀ 1) M₁ with hM₂
  set η := ε / (3 * (B₁ * S ^ 2 + 1)) with hηdef
  have hη : 0 < η := div_pos hε (by positivity)
  have hηS : B₁ * η * S ^ 2 ≤ ε / 3 := by
    have h1 : (B₁ : ℝ) * S ^ 2 ≤ B₁ * S ^ 2 + 1 := by linarith
    calc (B₁ : ℝ) * η * S ^ 2 = B₁ * S ^ 2 * η := by ring
      _ ≤ (B₁ * S ^ 2 + 1) * η := mul_le_mul_of_nonneg_right h1 hη.le
      _ = ε / 3 := by rw [hηdef]; field_simp
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((B₂ * (M₂ + 1)) / η + 3 * B₁ * B₂ * S ^ 2 / ε)
  filter_upwards [eventually_ge_atTop N₁] with N hN z c hc hcN
  have hNr : (N₁ : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (B₂ * (M₂ + 1) : ℝ) ≤ η * N := by
    have h1 : B₂ * (M₂ + 1) / η ≤ N := by
      have : 0 ≤ 3 * B₁ * B₂ * S ^ 2 / ε := by positivity
      linarith
    rw [div_le_iff₀ hη] at h1
    linarith
  have hN2 : (B₁ * B₂ * S ^ 2 : ℝ) ≤ N * (ε / 3) := by
    have h1 : 3 * B₁ * B₂ * S ^ 2 / ε ≤ N := by
      have : 0 ≤ B₂ * (M₂ + 1) / η := by positivity
      linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  set f : ℕ → ℂ := fun n => F (T^[a * n] z) with hf
  have hfS : ∀ n, ‖f n‖ ≤ S := fun n => hFS _
  -- the bound for one interval
  have hint : ∀ i, ∑ t ∈ Finset.range B₂,
      ‖cellSum f (c i) (c (i + 1) - c i) B₂ t‖ ^ 2 / cellLen (c (i + 1) - c i) B₂ t ≤
        (c (i + 1) - c i : ℕ) * (a * s ^ 2 + ε / 3) + (η * N + B₂) * S ^ 2 := by
    intro i
    set lo := c i
    set L := c (i + 1) - c i with hL
    have hbase : 0 ≤ (L : ℝ) * (a * s ^ 2 + ε / 3) := by positivity
    by_cases hshort : (L : ℝ) < η * N
    · refine (sum_cell_terms_le f S hfS lo L B₂ hB₂).trans ?_
      have : ((L : ℝ) + B₂) * S ^ 2 ≤ (η * N + B₂) * S ^ 2 := by gcongr
      linarith
    push Not at hshort
    -- long interval
    set M := L / B₂ with hMdef
    have hMge : M₂ + 1 ≤ M := by
      rw [hMdef, Nat.le_div_iff_mul_le (by omega)]
      have : ((M₂ + 1) * B₂ : ℕ) ≤ (L : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hM₀M : M₀ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (by omega : M₂ ≤ M)
    have hM1 : 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (by omega : M₂ ≤ M)
    have hM₁M : (M₁ : ℝ) ≤ M := by
      exact_mod_cast le_trans (le_max_right _ _) (by omega : M₂ ≤ M)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    have hSM : S ≤ M * (e₀ / 2) := by
      have h1 : 2 * S / e₀ ≤ M := hM₁.trans hM₁M
      rw [div_le_iff₀ he₀] at h1
      linarith
    obtain ⟨ξ, hξp, hcyc, hper, happ⟩ := hM₀ M hM₀M (T^[a * lo] z)
    have hspec := sum_sq_integral_le_of_cyclic_fun hT.measurable hν hUE ha hB₂ ξ hcyc hper v F
      hFv
    have hx : ∀ t, ‖∫ x, F x ∂(ξ t)‖ ≤ S := fun t => by
      haveI := hξp t
      exact F.norm_integral_le_norm (μ := ξ t)
    -- each cell
    have hcell : ∀ t ∈ Finset.range B₂,
        ‖cellSum f lo L B₂ t‖ ^ 2 / cellLen L B₂ t ≤
          M * (‖∫ x, F x ∂(ξ t)‖ ^ 2 + ε / 3) := by
      intro t ht
      have htB : t < B₂ := Finset.mem_range.mp ht
      set A := ∑ m ∈ Finset.range M, F (T^[a * (B₂ * m + t)] (T^[a * lo] z)) with hA
      set x := ‖∫ x, F x ∂(ξ t)‖ with hxdef
      have hpt : ∀ m, f (lo + t + B₂ * m) = F (T^[a * (B₂ * m + t)] (T^[a * lo] z)) := by
        intro m
        simp only [hf]
        rw [← Function.iterate_add_apply]
        congr 2
        ring
      have hlen1 := cellLen_ge L B₂ t htB
      have hlen2 := cellLen_le L B₂ t hB₂
      have hdiff : ‖cellSum f lo L B₂ t - A‖ ≤ S := by
        unfold cellSum
        simp_rw [hpt]
        rcases (by omega : cellLen L B₂ t = M ∨ cellLen L B₂ t = M + 1) with h | h
        · rw [h, hA, sub_self, norm_zero]; exact hS0
        · rw [h, Finset.sum_range_succ, hA, add_sub_cancel_left]; exact hFS _
      have hAle : ‖A‖ ≤ M * (x + e₀ / 2) := by
        have h1 := happ t htB
        have h2 : ‖(M : ℂ)⁻¹ * A‖ ≤ x + e₀ / 2 := by
          have := norm_sub_norm_le ((M : ℂ)⁻¹ * A) (∫ x, F x ∂(ξ t))
          linarith
        rw [norm_mul, norm_inv, Complex.norm_natCast] at h2
        rw [inv_mul_le_iff₀ hMpos] at h2
        exact h2
      have hcs : ‖cellSum f lo L B₂ t‖ ≤ M * (x + e₀) := by
        have := norm_le_insert' (cellSum f lo L B₂ t) A
        have h3 : ‖cellSum f lo L B₂ t‖ ≤ ‖A‖ + S := by
          have := norm_le_norm_add_norm_sub' (cellSum f lo L B₂ t) A
          linarith
        nlinarith
      have hcl : (M : ℝ) ≤ cellLen L B₂ t := by exact_mod_cast hlen1
      have hx0 : 0 ≤ x := norm_nonneg _
      calc ‖cellSum f lo L B₂ t‖ ^ 2 / cellLen L B₂ t
          ≤ ‖cellSum f lo L B₂ t‖ ^ 2 / M :=
            div_le_div_of_nonneg_left (sq_nonneg _) hMpos hcl
        _ ≤ (M * (x + e₀)) ^ 2 / M := by
            gcongr
        _ = M * (x + e₀) ^ 2 := by field_simp
        _ ≤ M * (x ^ 2 + ε / 3) := by
            gcongr
            have hxS : x ≤ S := hx t
            nlinarith
    calc ∑ t ∈ Finset.range B₂, ‖cellSum f lo L B₂ t‖ ^ 2 / cellLen L B₂ t
        ≤ ∑ t ∈ Finset.range B₂, M * (‖∫ x, F x ∂(ξ t)‖ ^ 2 + ε / 3) :=
          Finset.sum_le_sum hcell
      _ = M * (∑ t ∈ Finset.range B₂, ‖∫ x, F x ∂(ξ t)‖ ^ 2 + B₂ * (ε / 3)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp
      _ ≤ M * (a * B₂ * s ^ 2 + B₂ * (ε / 3)) := by gcongr
      _ = (M * B₂ : ℕ) * (a * s ^ 2 + ε / 3) := by push_cast; ring
      _ ≤ L * (a * s ^ 2 + ε / 3) := by
          gcongr
          exact_mod_cast Nat.div_mul_le_self L B₂
      _ ≤ L * (a * s ^ 2 + ε / 3) + (η * N + B₂) * S ^ 2 := by
          have : 0 ≤ (η * N + B₂) * S ^ 2 := by positivity
          linarith
  -- sum over the intervals
  have htel : ∑ i ∈ Finset.range B₁, (c (i + 1) - c i : ℕ) ≤ N := by
    rw [Finset.sum_range_tsub hc]
    omega
  have htel' : ∑ i ∈ Finset.range B₁, ((c (i + 1) - c i : ℕ) : ℝ) ≤ N := by
    exact_mod_cast htel
  calc projSq f c B₁ B₂
      ≤ ∑ i ∈ Finset.range B₁,
          (((c (i + 1) - c i : ℕ) : ℝ) * (a * s ^ 2 + ε / 3) + (η * N + B₂) * S ^ 2) :=
        Finset.sum_le_sum fun i _ => hint i
    _ = (∑ i ∈ Finset.range B₁, ((c (i + 1) - c i : ℕ) : ℝ)) * (a * s ^ 2 + ε / 3) +
          B₁ * ((η * N + B₂) * S ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
        simp
    _ ≤ N * (a * s ^ 2 + ε / 3) + B₁ * ((η * N + B₂) * S ^ 2) := by
        gcongr
    _ ≤ N * (a * s ^ 2 + ε) := by
        have h1 : (B₁ : ℝ) * ((η * N + B₂) * S ^ 2) = N * (B₁ * η * S ^ 2) + B₁ * B₂ * S ^ 2 := by
          ring
        have h2 : (N : ℝ) * (B₁ * η * S ^ 2) ≤ N * (ε / 3) :=
          mul_le_mul_of_nonneg_left hηS (Nat.cast_nonneg _)
        nlinarith

/-- Paper, d:progression-projection, last sentence: "Without `E_N` the corresponding bound
is `√a ‖F‖₂`": `∑_{n<N} |G(T^{an}z)|² ≤ N (a ‖G‖₂² + ε)` for all large `N`, uniformly in `z`. -/
theorem empirical_sq_bound {T : X → X} (hT : Continuous T) {ν : Measure X}
    [IsProbabilityMeasure ν]
    (hUE : ∀ μ : Measure X, IsProbabilityMeasure μ → μ.map T = μ → μ = ν)
    {a : ℕ} (ha : 1 ≤ a) (G : X →ᵇ ℂ) (w : Lp ℂ 2 ν) (hGw : (w : X → ℂ) =ᵐ[ν] G)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ z : X,
      ∑ n ∈ Finset.range N, ‖G (T^[a * n] z)‖ ^ 2 ≤ N * (a * ‖w‖ ^ 2 + ε) := by
  -- the bounded continuous function `|G|²`
  set H : X →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => ((‖G x‖ ^ 2 : ℝ) : ℂ), by fun_prop⟩ with hH
  obtain ⟨M₀, hM₀⟩ := exists_cyclic_approx T hT a 1 le_rfl H ε hε
  filter_upwards [eventually_ge_atTop (max M₀ 1)] with N hN z
  obtain ⟨ξ, hξp, hcyc, hper, happ⟩ := hM₀ N (le_trans (le_max_left _ _) hN) z
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hinv : (ξ 0).map (T^[a]) = ξ 0 := by rw [hcyc 0, hper 0]
  have hle : ξ 0 ≤ (a : ℝ≥0∞) • ν := by
    have := le_smul_of_map_iterate_eq hT.measurable hUE ha (ξ 0) hinv
    simpa using this
  have hac : ξ 0 ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  -- the integral against `ξ 0`
  have hwmem : MemLp (fun x => ‖(w : X → ℂ) x‖ ^ 2) 1 ν := by
    have := (Lp.memLp w).norm_rpow (p := 2) (by norm_num) (by norm_num)
    simpa using this
  have hint1 : ∫ x, ‖G x‖ ^ 2 ∂(ξ 0) ≤ a * ‖w‖ ^ 2 := by
    have hcongr : ∀ᵐ x ∂ν, ‖G x‖ ^ 2 = ‖(w : X → ℂ) x‖ ^ 2 := by
      filter_upwards [hGw] with x hx; rw [hx]
    have hi : Integrable (fun x => ‖G x‖ ^ 2) ν :=
      (hwmem.integrable le_rfl).congr (hcongr.mono fun x hx => hx.symm)
    calc ∫ x, ‖G x‖ ^ 2 ∂(ξ 0) ≤ ∫ x, ‖G x‖ ^ 2 ∂((a : ℝ≥0∞) • ν) :=
          integral_mono_measure hle (Eventually.of_forall fun x => sq_nonneg _)
            (hi.smul_measure (ENNReal.natCast_ne_top a))
      _ = a * ∫ x, ‖G x‖ ^ 2 ∂ν := by rw [integral_smul_measure]; simp
      _ = a * ‖w‖ ^ 2 := by rw [norm_sq_L2, integral_congr_ae hcongr]
  have hHint : ∫ x, H x ∂(ξ 0) = ((∫ x, ‖G x‖ ^ 2 ∂(ξ 0) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    rfl
  have h1 := happ 0 one_pos
  simp only [mul_zero, add_zero, one_mul, hHint] at h1
  have hsum : ∑ m ∈ Finset.range N, H (T^[a * m] z) =
      ((∑ n ∈ Finset.range N, ‖G (T^[a * n] z)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    rfl
  rw [hsum] at h1
  set R := ∑ n ∈ Finset.range N, ‖G (T^[a * n] z)‖ ^ 2 with hR
  set I := ∫ x, ‖G x‖ ^ 2 ∂(ξ 0) with hI
  have h2 : (N : ℝ)⁻¹ * R - I ≤ ε := by
    have : ‖((N : ℂ)⁻¹ * (R : ℂ) - (I : ℂ))‖ = |(N : ℝ)⁻¹ * R - I| := by
      have e : ((N : ℂ)⁻¹ * (R : ℂ) - (I : ℂ)) = (((N : ℝ)⁻¹ * R - I : ℝ) : ℂ) := by
        push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs]
    rw [this] at h1
    exact (le_abs_self _).trans h1
  have h3 : (N : ℝ)⁻¹ * R ≤ a * ‖w‖ ^ 2 + ε := by linarith
  rw [inv_mul_le_iff₀ hNpos] at h3
  exact h3

end

end GelfondSarnak.Morphic
