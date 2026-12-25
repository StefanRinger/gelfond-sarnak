import GelfondSarnak.Morphic.ProgressionProjection
import GelfondSarnak.Morphic.PairStatements

/-!
# `d:integral-pair` from the progression projection and the centred machine approximation

Paper, Appendix E, Lemma `d:integral-pair`. The proof in the paper has two kinds of
ingredients.

* The finite-machine part: the address conversion (`c:trace-address` in degree one,
  `b:integer-conversion`), the centred comparison `d:integral-centering`
  (`b:two-slopes`, the completion argument of `b:aut-progressions`), the two-ends
  construction (`b:two-ends`) and `b:aut-progressions`, together with the passage between
  cylinders and their row readouts. Its outcome, as used in the final display of the proof,
  is a function `V'` on `[0,N)` that is constant on a partition into boundedly many intervals
  and residue classes, such that `⟨F(T^{an}x), G(T^{a'n}y) − V'⟩ = o(1)` and
  `‖E_N G(T^{a'n}y) − V'‖ = o(1)` (normalized on `[0,N)`). This is
  `IntegralCenteredApproximation`; besides the statements from Appendices B and C it contains the
  readout and discarding arguments of Appendix E.
* The spectral part, `d:progression-projection` and its version without `E_N`, proved in
  `ProgressionProjection.lean` from the unique ergodicity of primitive output systems
  (`PrimitiveUnique.lean`).

`integralPair_of` assembles the lemma exactly as the final display of the paper's proof:
"Orthogonal projection and (d:progression-projection) give
`limsup_N sup_{x,y} |⟨F(T^{an}x), G(T^{a'n}y)⟩| ≤ … + (√a ‖F_s‖₂ + Δ_l)(√a' ‖G‖₂ + Δ_l)`."
The statement `IntegralCenteredApproximation` does not mention spectral data.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology ComplexConjugate
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GelfondSarnak.Morphic

noncomputable section

/-! ### Cells partition the range -/

theorem lt_cellLen_iff {L B t m : ℕ} (hB : 1 ≤ B) (ht : t < B) :
    m < cellLen L B t ↔ t + B * m < L := by
  unfold cellLen
  rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le (by omega)]
  have e : (m + 1) * B = B * m + B := by ring
  rw [e]
  generalize B * m = y
  omega

/-- An interval is the disjoint union of its cells. -/
theorem sum_cells {M : Type*} [AddCommMonoid M] (h : ℕ → M) (lo L B : ℕ) (hB : 1 ≤ B) :
    ∑ n ∈ Finset.range L, h (lo + n) =
      ∑ t ∈ Finset.range B, ∑ m ∈ Finset.range (cellLen L B t), h (lo + t + B * m) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun n => ⟨n % B, n / B⟩) (fun p => p.1 + B * p.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_sigma, Finset.mem_range] at hn ⊢
    have hlt : n % B < B := Nat.mod_lt _ (by omega)
    refine ⟨hlt, (lt_cellLen_iff hB hlt).mpr ?_⟩
    rw [Nat.mod_add_div]
    exact hn
  · rintro ⟨t, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    exact (lt_cellLen_iff hB hp.1).mp hp.2
  · intro n _
    exact Nat.mod_add_div n B
  · rintro ⟨t, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have h1 : (t + B * m) % B = t := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
    have h2 : (t + B * m) / B = m := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hp.1, zero_add]
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro n _
    simp only
    rw [add_assoc, Nat.mod_add_div]

theorem sum_range_eq_sum_intervals {M : Type*} [AddCommMonoid M] (h : ℕ → M) (c : ℕ → ℕ)
    (hc : Monotone c) (h0 : c 0 = 0) (j : ℕ) :
    ∑ n ∈ Finset.range (c j), h n =
      ∑ i ∈ Finset.range j, ∑ n ∈ Finset.range (c (i + 1) - c i), h (c i + n) := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
      have hj : c j ≤ c (j + 1) := hc (Nat.le_add_right j 1)
      rw [Finset.sum_range_succ, ← ih, ← Finset.sum_range_add,
        show c j + (c (j + 1) - c j) = c (j + 1) by omega]

/-- `[0, c B₁)` is the disjoint union of the cells of the partition. -/
theorem sum_range_eq_sum_cells {M : Type*} [AddCommMonoid M] (h : ℕ → M) (c : ℕ → ℕ)
    (hc : Monotone c) (h0 : c 0 = 0) (B₁ B₂ : ℕ) (hB₂ : 1 ≤ B₂) :
    ∑ n ∈ Finset.range (c B₁), h n =
      ∑ i ∈ Finset.range B₁, ∑ t ∈ Finset.range B₂,
        ∑ m ∈ Finset.range (cellLen (c (i + 1) - c i) B₂ t), h (c i + t + B₂ * m) := by
  rw [sum_range_eq_sum_intervals h c hc h0]
  exact Finset.sum_congr rfl fun i _ => sum_cells h (c i) _ B₂ hB₂

/-! ### Cauchy–Schwarz over cells -/

theorem cs_cells {ι : Type*} (s : Finset ι) (ℓ : ι → ℕ) (u S : ι → ℂ)
    (hS : ∀ i ∈ s, ℓ i = 0 → S i = 0) :
    (∑ i ∈ s, ‖u i‖ * ‖S i‖) ^ 2 ≤
      (∑ i ∈ s, (ℓ i : ℝ) * ‖u i‖ ^ 2) * (∑ i ∈ s, ‖S i‖ ^ 2 / ℓ i) := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (ℓ i) * ‖u i‖)
    (fun i => ‖S i‖ / Real.sqrt (ℓ i))
  have e1 : ∀ i ∈ s, Real.sqrt (ℓ i) * ‖u i‖ * (‖S i‖ / Real.sqrt (ℓ i)) = ‖u i‖ * ‖S i‖ := by
    intro i hi
    rcases Nat.eq_zero_or_pos (ℓ i) with h0 | hpos
    · rw [hS i hi h0, h0]; simp
    · have : 0 < Real.sqrt (ℓ i) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
      field_simp
  have e2 : ∀ i ∈ s, (Real.sqrt (ℓ i) * ‖u i‖) ^ 2 = (ℓ i : ℝ) * ‖u i‖ ^ 2 := by
    intro i _
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have e3 : ∀ i ∈ s, (‖S i‖ / Real.sqrt (ℓ i)) ^ 2 = ‖S i‖ ^ 2 / ℓ i := by
    intro i _
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at key
  exact key

/-- The conditional expectation is a contraction: `projSq f ≤ ∑_{n < c B₁} |f n|²`. -/
theorem projSq_le_sum_sq (f : ℕ → ℂ) (c : ℕ → ℕ) (hc : Monotone c) (h0 : c 0 = 0)
    (B₁ B₂ : ℕ) (hB₂ : 1 ≤ B₂) :
    projSq f c B₁ B₂ ≤ ∑ n ∈ Finset.range (c B₁), ‖f n‖ ^ 2 := by
  rw [sum_range_eq_sum_cells (fun n => ‖f n‖ ^ 2) c hc h0 B₁ B₂ hB₂]
  unfold projSq
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => ?_
  set ℓ := cellLen (c (i + 1) - c i) B₂ t
  unfold cellSum
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · rw [hℓ]; simp
  · have hp : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    rw [div_le_iff₀ hp]
    have h1 := norm_sum_le (Finset.range ℓ) fun m => f (c i + t + B₂ * m)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range ℓ) (fun _ => (1 : ℝ))
      (fun m => ‖f (c i + t + B₂ * m)‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith

/-! ### The machine statement -/

/-- Statement, proved (`integralCenteredApproximation_of` in `IntegralMachine.lean`, from
`TraceAddressInteger` and the centred comparison; the finite-machine part of
`d:integral-pair`). Paper, proof of Lemma d:integral-pair: the address conversion of a power
of the substitution to a padded high-first machine in base `K = k^b` (`c:trace-address` in
degree one, `b:integer-conversion`), the centred comparison `d:integral-centering`
(`b:two-slopes` in cube dimension two, the completion argument of `b:aut-progressions`), the
readout of forward cylinders as bounded rows with the discarded residue classes (cost `Δ_l`),
the two-ends approximation `V'` of the orbit average (`b:two-ends`, cost `C √ρ_t`) and
`E_N(G' − V) → 0` (`b:aut-progressions`). Its outcome: for primes `p₀ < p < q`, continuous
`F, G` and `δ > 0` there are `B₁, B₂` such that for all large `N` and all `x, y` some function
`V'` on `[0,N)`, constant on the cells of a partition of `[0,N)` into `B₁` intervals and
residues modulo `B₂`, satisfies `|N⁻¹ ∑_{n<N} F(T^{Dpn}x) conj(G(T^{Dqn}y) − V'(n))| ≤ δ` and
`N⁻¹ ∑_{cells} |cell| · |V' − (cell mean of G(T^{Dqn}y))|² ≤ δ²`. The cell values are `V i t`;
`V'` agrees with them on the cells. -/
def IntegralCenteredApproximation : Prop :=
  ∀ (P : MorphicPresentation), P.Nonerasing → P.Primitive → ∀ k : ℕ, 2 ≤ k → ∀ i0 : ℕ,
    P.LengthRelation (Polynomial.X - Polynomial.C (k : ℤ)) i0 →
    ∃ p₀ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ p q : ℕ, p.Prime → q.Prime → p₀ < p → p < q →
    ∀ (F G : C(P.OrbitClosure, ℂ)) (δ : ℝ), 0 < δ →
    ∃ B₁ B₂ : ℕ, 1 ≤ B₂ ∧ ∀ᶠ N : ℕ in atTop, ∀ x y : P.OrbitClosure,
      ∃ (c : ℕ → ℕ) (V' : ℕ → ℂ) (V : ℕ → ℕ → ℂ), Monotone c ∧ c 0 = 0 ∧ c B₁ = N ∧
        (∀ i < B₁, ∀ t < B₂, ∀ m < cellLen (c (i + 1) - c i) B₂ t,
          V' (c i + t + B₂ * m) = V i t) ∧
        ‖∑ n ∈ Finset.range N, F (P.orbitShift^[D * p * n] x) *
            conj (G (P.orbitShift^[D * q * n] y) - V' n)‖ ≤ δ * N ∧
        ∑ i ∈ Finset.range B₁, ∑ t ∈ Finset.range B₂,
          (cellLen (c (i + 1) - c i) B₂ t : ℝ) *
            ‖V i t - cellSum (fun n => G (P.orbitShift^[D * q * n] y)) (c i)
                (c (i + 1) - c i) B₂ t / cellLen (c (i + 1) - c i) B₂ t‖ ^ 2 ≤ δ ^ 2 * N

/-! ### The assembly -/

theorem sqrt_mul_add_le (A B e : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e) :
    Real.sqrt ((A + e) * (B + e)) ≤ Real.sqrt (A * B) + Real.sqrt (e * (A + B + e)) := by
  have : (A + e) * (B + e) = A * B + e * (A + B + e) := by ring
  rw [this]
  have hx : 0 ≤ A * B := by positivity
  have hy : 0 ≤ e * (A + B + e) := by positivity
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  have h3 : 0 ≤ Real.sqrt (A * B) * Real.sqrt (e * (A + B + e)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Paper, Lemma d:integral-pair, from the centred machine approximation
(`IntegralCenteredApproximation`) and the proved spectral part
(`progression_projection`, `empirical_sq_bound`, unique ergodicity of primitive systems). -/
theorem integralPair_of (hIC : IntegralCenteredApproximation) : IntegralPair := by
  intro P hne hprim k hk i0 hrel ν _ hν
  obtain ⟨p₀, hp₀⟩ := hIC P hne hprim k hk i0 hrel
  refine ⟨p₀, fun D hD p q hp hq hp₀p hpq F G ε hε => ?_⟩
  set T := P.orbitShift with hTdef
  have hT : Continuous T := P.continuous_orbitShift
  have hUE : ∀ μ : Measure P.OrbitClosure, IsProbabilityMeasure μ → μ.map T = μ → μ = ν :=
    fun μ hμ hmap => P.eq_of_invariant_of_primitive hne hprim μ ν ⟨hT.measurable, hmap⟩ hν
  have ha : 1 ≤ D * p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hp.ne_zero)
  have ha' : 1 ≤ D * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hq.ne_zero)
  set Fb : P.OrbitClosure →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact F with hFb
  set Gb : P.OrbitClosure →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact G with hGb
  set v := ContinuousMap.toLp (E := ℂ) 2 ν ℂ F with hv
  set w := ContinuousMap.toLp (E := ℂ) 2 ν ℂ G with hw
  have hFv : (v : P.OrbitClosure → ℂ) =ᵐ[ν] Fb := ContinuousMap.coeFn_toLp (E := ℂ) ν F
  have hGw : (w : P.OrbitClosure → ℂ) =ᵐ[ν] Gb := ContinuousMap.coeFn_toLp (E := ℂ) ν G
  set s := acDist (koopman hν) v with hs
  set g := ‖w‖ with hg
  have hs0 : 0 ≤ s := Metric.infDist_nonneg
  have hg0 : 0 ≤ g := norm_nonneg _
  set A : ℝ := (D * q : ℕ) * g ^ 2 with hA
  set Bq : ℝ := (D * p : ℕ) * s ^ 2 with hBq
  have hA0 : 0 ≤ A := by positivity
  have hBq0 : 0 ≤ Bq := by positivity
  -- parameters
  set e : ℝ := min 1 (ε ^ 2 / (4 * (A + Bq + 1))) with hedef
  have he : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : Real.sqrt (e * (A + Bq + e)) ≤ ε / 2 := by
    have h1 : e ≤ ε ^ 2 / (4 * (A + Bq + 1)) := min_le_right _ _
    have h2 : e * (A + Bq + e) ≤ (ε / 2) ^ 2 := by
      calc e * (A + Bq + e) ≤ e * (A + Bq + 1) := by gcongr
        _ ≤ ε ^ 2 / (4 * (A + Bq + 1)) * (A + Bq + 1) := by gcongr
        _ = (ε / 2) ^ 2 := by field_simp; ring
    calc Real.sqrt (e * (A + Bq + e)) ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt h2
      _ = ε / 2 := Real.sqrt_sq (by positivity)
  set δ : ℝ := ε / (2 * (1 + Real.sqrt (Bq + 1))) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ2 : δ * (1 + Real.sqrt (Bq + e)) ≤ ε / 2 := by
    have h1 : Real.sqrt (Bq + e) ≤ Real.sqrt (Bq + 1) := Real.sqrt_le_sqrt (by linarith)
    calc δ * (1 + Real.sqrt (Bq + e)) ≤ δ * (1 + Real.sqrt (Bq + 1)) := by gcongr
      _ = ε / 2 := by rw [hδdef]; field_simp
  obtain ⟨B₁, B₂, hB₂, hev⟩ := hp₀ D hD p q hp hq hp₀p hpq F G δ hδ
  have hPP := progression_projection (B₁ := B₁) hT hν hUE ha hB₂ Fb v hFv e he
  have hES := empirical_sq_bound hT hUE ha' Gb w hGw e he
  filter_upwards [hev, hPP, hES, eventually_ge_atTop 1] with N hN hNP hNE hN1 x y
  obtain ⟨c, V', V, hc, hc0, hcN, hconst, hAx, hBx⟩ := hN x y
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set Fs : ℕ → ℂ := fun n => F (T^[D * p * n] x) with hFs
  set Gs : ℕ → ℂ := fun n => G (T^[D * q * n] y) with hGs
  set L : ℕ → ℕ := fun i => c (i + 1) - c i with hL
  set ℓ : ℕ × ℕ → ℕ := fun it => cellLen (L it.1) B₂ it.2 with hℓ
  set SF : ℕ × ℕ → ℂ := fun it => cellSum Fs (c it.1) (L it.1) B₂ it.2 with hSF
  set SG : ℕ × ℕ → ℂ := fun it => cellSum Gs (c it.1) (L it.1) B₂ it.2 with hSG
  set gc : ℕ × ℕ → ℂ := fun it => SG it / ℓ it with hgc
  set I := Finset.range B₁ ×ˢ Finset.range B₂ with hI
  -- the spectral bounds
  have hPF : ∑ it ∈ I, ‖SF it‖ ^ 2 / ℓ it ≤ N * (Bq + e) := by
    have := hNP x c hc hcN.le
    rw [hI, Finset.sum_product]
    unfold projSq at this
    simpa [hBq, hSF, hℓ, hL, hFs, mul_comm (D : ℝ), mul_assoc, Fb] using this
  have hPG : ∑ it ∈ I, ‖SG it‖ ^ 2 / ℓ it ≤ N * (A + e) := by
    have h1 := projSq_le_sum_sq Gs c hc hc0 B₁ B₂ hB₂
    rw [hcN] at h1
    have h2 := hNE y
    have h3 : ∑ n ∈ Finset.range N, ‖Gs n‖ ^ 2 ≤ N * (A + e) := by
      simpa [hA, hGs, Gb, mul_assoc] using h2
    rw [hI, Finset.sum_product]
    unfold projSq at h1
    exact le_trans (by simpa [hSG, hℓ, hL] using h1) h3
  -- empty cells have zero sums
  have hSF0 : ∀ it ∈ I, ℓ it = 0 → SF it = 0 := by
    intro it _ h0
    simp only [hSF, cellSum]
    rw [show cellLen (L it.1) B₂ it.2 = 0 from h0]
    simp
  -- the pairing with `V'` through the cells
  have hVsum : ∑ n ∈ Finset.range N, Fs n * conj (V' n) =
      ∑ it ∈ I, conj (V it.1 it.2) * SF it := by
    rw [← hcN, sum_range_eq_sum_cells (fun n => Fs n * conj (V' n)) c hc hc0 B₁ B₂ hB₂, hI,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun t ht => ?_
    simp only [hSF, cellSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hconst i (Finset.mem_range.mp hi) t (Finset.mem_range.mp ht) m (Finset.mem_range.mp hm)]
    ring
  -- the two cell pairings
  have hcs1 : ‖∑ it ∈ I, conj (V it.1 it.2 - gc it) * SF it‖ ≤ δ * N * Real.sqrt (Bq + e) := by
    have h1 : ‖∑ it ∈ I, conj (V it.1 it.2 - gc it) * SF it‖ ≤
        ∑ it ∈ I, ‖V it.1 it.2 - gc it‖ * ‖SF it‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun it _ => ?_))
      rw [norm_mul, Complex.norm_conj]
    have h2 := cs_cells I ℓ (fun it => V it.1 it.2 - gc it) SF hSF0
    have hBx' : ∑ it ∈ I, (ℓ it : ℝ) * ‖V it.1 it.2 - gc it‖ ^ 2 ≤ δ ^ 2 * N := by
      rw [hI, Finset.sum_product]
      simpa [hℓ, hgc, hSG, hL, hGs] using hBx
    have h3 : (∑ it ∈ I, ‖V it.1 it.2 - gc it‖ * ‖SF it‖) ^ 2 ≤ (δ * N * Real.sqrt (Bq + e)) ^ 2 := by
      refine h2.trans ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have := mul_le_mul hBx' hPF (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      nlinarith
    exact h1.trans (abs_le_of_sq_le_sq' h3 (by positivity)).2
  have hcs2 : ‖∑ it ∈ I, conj (gc it) * SF it‖ ≤ N * Real.sqrt ((A + e) * (Bq + e)) := by
    have h1 : ‖∑ it ∈ I, conj (gc it) * SF it‖ ≤ ∑ it ∈ I, ‖gc it‖ * ‖SF it‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun it _ => ?_))
      rw [norm_mul, Complex.norm_conj]
    have h2 := cs_cells I ℓ gc SF hSF0
    have hgsum : ∑ it ∈ I, (ℓ it : ℝ) * ‖gc it‖ ^ 2 = ∑ it ∈ I, ‖SG it‖ ^ 2 / ℓ it := by
      refine Finset.sum_congr rfl fun it _ => ?_
      simp only [hgc, norm_div, Complex.norm_natCast]
      rcases Nat.eq_zero_or_pos (ℓ it) with h0 | hpos
      · rw [h0]; simp
      · have : (0 : ℝ) < ℓ it := by exact_mod_cast hpos
        field_simp
    rw [hgsum] at h2
    have h3 : (∑ it ∈ I, ‖gc it‖ * ‖SF it‖) ^ 2 ≤ (N * Real.sqrt ((A + e) * (Bq + e))) ^ 2 := by
      refine h2.trans ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have := mul_le_mul hPG hPF (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      nlinarith
    exact h1.trans (abs_le_of_sq_le_sq' h3 (by positivity)).2
  -- the total
  have htot : ‖∑ n ∈ Finset.range N, Fs n * conj (Gs n)‖ ≤
      δ * N + δ * N * Real.sqrt (Bq + e) + N * Real.sqrt ((A + e) * (Bq + e)) := by
    have hsplit : ∑ n ∈ Finset.range N, Fs n * conj (Gs n) =
        ∑ n ∈ Finset.range N, Fs n * conj (Gs n - V' n) +
          (∑ it ∈ I, conj (V it.1 it.2 - gc it) * SF it + ∑ it ∈ I, conj (gc it) * SF it) := by
      rw [← Finset.sum_add_distrib, ← hVsum.trans (Finset.sum_congr rfl fun it _ => by
        rw [map_sub]; ring), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_sub]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hA' : ‖∑ n ∈ Finset.range N, Fs n * conj (Gs n - V' n)‖ ≤ δ * N := hAx
    have := norm_add_le (∑ it ∈ I, conj (V it.1 it.2 - gc it) * SF it)
      (∑ it ∈ I, conj (gc it) * SF it)
    linarith
  -- normalize
  have hsq : Real.sqrt (A * Bq) = D * Real.sqrt (p * q) * s * g := by
    have : A * Bq = (D * Real.sqrt (p * q) * s * g) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hA, hBq]
      push_cast
      ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hfin : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, Fs n * conj (Gs n)‖ ≤
      D * Real.sqrt (p * q) * s * g + ε := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hNpos]
    have h1 := sqrt_mul_add_le A Bq e hA0 hBq0 he.le
    have h2 : δ * N + δ * N * Real.sqrt (Bq + e) = N * (δ * (1 + Real.sqrt (Bq + e))) := by ring
    calc ‖∑ n ∈ Finset.range N, Fs n * conj (Gs n)‖
        ≤ N * (δ * (1 + Real.sqrt (Bq + e))) + N * Real.sqrt ((A + e) * (Bq + e)) := by
          rw [← h2]; exact htot
      _ ≤ N * (ε / 2) + N * (Real.sqrt (A * Bq) + ε / 2) := by
          gcongr
          exact h1.trans (by linarith)
      _ = N * (D * Real.sqrt (p * q) * s * g + ε) := by rw [hsq]; ring
  simpa [hFs, hGs, hs, hg, hv, hw] using hfin

end

end GelfondSarnak.Morphic
