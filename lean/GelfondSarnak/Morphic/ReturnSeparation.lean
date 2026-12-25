import GelfondSarnak.Morphic.TranslationConfig
import Mathlib.Combinatorics.Pigeonhole

/-!
# Secondary separation and the pigeonhole step of Proposition d:translation-configurations

Paper, subsection d:returns, proof of Proposition d:translation-configurations:
"Pass first to a subsequence `S^m1 → z`. Once endpoint letters agree, `V = W(t_j) − W(t_i)`
belongs to `𝓡`. It is enough to arrange (d:secondary-separation) `|Vg(S^{-k}z)| > R+1`: if
`Vr ≠ 0` the Perron term diverges, while otherwise (d:return-asymptotic) gives the assertion after
division by `(m−k)^h ρ^{m−k} ≥ 1`. To obtain endpoint and local-coordinate agreement, first
construct `KB₀` separated points with margins, where `B₀ = |𝓒|²(1+⌈r₊/ε⌉)²`, then pigeonhole
the two letters and bins. Before this last step the extended columns `g` may be evaluated on
arbitrary rows."

* `ReturnSeparation` (proved in `ReturnSpectral.lean`): the return asymptotics (d:return-asymptotic)
  along a subsequence, in the form `(V L_{m−k} − Λ^{m−k} V r)/((m−k)^h ρ^{m−k}) → Ψ_k V` for return
  rows `V` with linear functionals `Ψ_k = (V ↦ V g(S^{-k} z))`, together with arbitrarily many
  points with margins and (d:secondary-separation);
* `eventually_lt_abs_of_asymp`: the Perron term diverges or the division by
  `(m−k)^h ρ^{m−k} ≥ 1`;
* `translationConfigurations_of`: the pigeonhole step over the two terminal letters
  and the bins of the two local coordinates proves `TranslationConfigurations`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

/-- Statement, proved (`returnSeparation_of` in `ReturnSpectral.lean`, from the spectral data
with the return asymptotics, `ReturnAsymptotics`, and the secondary separation for all such data,
`SecondarySeparation`). Paper, subsection d:returns, (d:return-asymptotic) on `𝓡` along a
subsequence with `S^m 1 → z`, together with the construction of separated points with margins
(d:secondary-separation) from the proofs of Proposition d:translation-configurations
(Lemmas d:prefix-graphs, d:local-modulus when `ρ > 1`; Lemmas d:neutral-diameters,
d:neutral-multidepth when `ρ = 1`), before the pigeonhole step.

In the setting of `TranslationConfigurations` there are `δ > 0` and `1 ≤ ρ < Λ`, `h`, such that
for active `A, B`, an interval `(j₀, j₁)` with `X₁(t) = Dpt + b₁ ∈ (0, r_A)` and
`X₂(t) = Dqt + b₂ ∈ (0, r_B)`, and every sequence `m → ∞`, there are a subsequence and linear
functionals `Ψ_k` on rows with:
* for every return row `V = P_k(i) − P_k(i')` of `σ^k(a)` (`a` active, the same active letter at
  positions `i, i'`), `(V L_{m−k} − Λ^{m−k} V r)/((m−k)^h ρ^{m−k}) → Ψ_k V` along the
  subsequence;
* for every number `M` of points and every `R`, at some depth `k` there are `M` points `t_j` whose
  intervals of radius `2δΛ^{-k}` lie in `(j₀, j₁)` and inside a cell of an active letter in each
  coordinate, with `|Ψ_k(W(t_j) − W(t_i))| > R` for `i ≠ j`, `W = qP₁ − pP₂`. -/
def ReturnSeparation : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν], Ergodic D.orbitShift ν →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Dm : ℕ, 1 ≤ Dm → ∀ p q : ℕ, 1 ≤ p → p < q →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ → (∃ z ∈ D.returnRoots a₀, z ≠ (Λ : ℂ) ∧ 1 ≤ ‖z‖) →
    ∀ r : D.Letter → ℝ, (∀ c, ¬ D.Active a₀ c → r c = 0) →
      (∀ a, D.Active a₀ a →
        Tendsto (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) atTop (𝓝 (r a))) →
    ∃ δ : ℝ, 0 < δ ∧ ∃ (ρ : ℝ) (h : ℕ), 1 ≤ ρ ∧ ρ < Λ ∧
    ∀ A B : D.Letter, D.Active a₀ A → D.Active a₀ B →
    ∀ b₁ b₂ j₀ j₁ : ℝ, j₀ < j₁ →
      (∀ t ∈ Set.Ioo j₀ j₁, 0 < (Dm * p : ℝ) * t + b₁ ∧ (Dm * p : ℝ) * t + b₁ < r A) →
      (∀ t ∈ Set.Ioo j₀ j₁, 0 < (Dm * q : ℝ) * t + b₂ ∧ (Dm * q : ℝ) * t + b₂ < r B) →
    ∀ mseq : ℕ → ℕ, StrictMono mseq →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Ψ : ℕ → (D.Letter → ℝ) →ₗ[ℝ] ℝ,
      (∀ (k : ℕ) (a : D.Letter) (i i' : ℕ) (β : D.Letter), D.Active a₀ a → D.Active a₀ β →
        (D.letterIter k a)[i]? = some β → (D.letterIter k a)[i']? = some β →
        Tendsto (fun n =>
          (∑ c, ((D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) *
              ((D.tile (mseq (φ n) - k) c).length : ℝ) -
            Λ ^ (mseq (φ n) - k) * ∑ c, ((D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) * r c) /
            (((mseq (φ n) - k : ℕ) : ℝ) ^ h * ρ ^ (mseq (φ n) - k))) atTop
          (𝓝 (Ψ k (fun c => (D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c)))) ∧
      ∀ (M : ℕ) (R : ℝ), ∃ (k : ℕ) (t : Fin M → ℝ) (i₁ i₂ : Fin M → ℕ) (β₁ β₂ : Fin M → D.Letter),
        (∀ j, D.Active a₀ (β₁ j) ∧ D.Active a₀ (β₂ j)) ∧
        (∀ j, (D.letterIter k A)[i₁ j]? = some (β₁ j) ∧ (D.letterIter k B)[i₂ j]? = some (β₂ j)) ∧
        (∀ j, j₀ ≤ t j - 2 * δ / Λ ^ k ∧ t j + 2 * δ / Λ ^ k ≤ j₁) ∧
        (∀ j, ∀ s : ℝ, |s - t j| ≤ 2 * δ / Λ ^ k →
          D.rowVal (D.prefixRow k A (i₁ j)) r ≤ Λ ^ k * ((Dm * p : ℝ) * s + b₁) ∧
          Λ ^ k * ((Dm * p : ℝ) * s + b₁) ≤ D.rowVal (D.prefixRow k A (i₁ j)) r + r (β₁ j) ∧
          D.rowVal (D.prefixRow k B (i₂ j)) r ≤ Λ ^ k * ((Dm * q : ℝ) * s + b₂) ∧
          Λ ^ k * ((Dm * q : ℝ) * s + b₂) ≤ D.rowVal (D.prefixRow k B (i₂ j)) r + r (β₂ j)) ∧
        ∀ i j, i ≠ j →
          R < |Ψ k (fun c => ((q : ℝ) * D.prefixRow k A (i₁ j) c - p * D.prefixRow k B (i₂ j) c) -
              ((q : ℝ) * D.prefixRow k A (i₁ i) c - p * D.prefixRow k B (i₂ i) c))|

/-- Paper, proof of Proposition d:translation-configurations: from (d:return-asymptotic) and
(d:secondary-separation) to (d:translation-separation). If `Vr ≠ 0` the Perron term diverges;
otherwise divide by `(m−k)^h ρ^{m−k} ≥ 1`. -/
theorem eventually_lt_abs_of_asymp {Λ ρ : ℝ} {h : ℕ} (hρ : 1 ≤ ρ) (hρΛ : ρ < Λ)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {a : ℕ → ℝ} {b Ψ R : ℝ} (hΨ : R < |Ψ|)
    (ha : Tendsto (fun n => (a n - Λ ^ m n * b) / ((m n : ℝ) ^ h * ρ ^ m n)) atTop (𝓝 Ψ)) :
    ∀ᶠ n in atTop, R < |a n| := by
  set den : ℕ → ℝ := fun n => (m n : ℝ) ^ h * ρ ^ m n with hden_def
  set E : ℕ → ℝ := fun n => (a n - Λ ^ m n * b) / den n with hE_def
  have hden1 : ∀ᶠ n in atTop, 1 ≤ den n := by
    filter_upwards [hm.eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℝ) ≤ (m n : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hn)
    have h2 : (1 : ℝ) ≤ ρ ^ m n := one_le_pow₀ hρ
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (m n : ℝ) ^ h * ρ ^ m n := mul_le_mul h1 h2 zero_le_one (by linarith)
  have hrepr : ∀ᶠ n in atTop, a n = Λ ^ m n * b + den n * E n := by
    filter_upwards [hden1] with n hn
    simp only [hE_def]
    field_simp
    ring
  have hEabs : Tendsto (fun n => |E n|) atTop (𝓝 |Ψ|) := (continuous_abs.tendsto Ψ).comp ha
  by_cases hb : b = 0
  · filter_upwards [hrepr, hden1, hEabs.eventually (lt_mem_nhds hΨ)] with n hn hd hE
    rw [hn, hb, mul_zero, zero_add, abs_mul, abs_of_pos (by linarith)]
    exact hE.trans_le (le_mul_of_one_le_left (abs_nonneg _) hd)
  · have hΛ : 1 < Λ := lt_of_le_of_lt hρ hρΛ
    have hbpos : 0 < |b| := abs_pos.mpr hb
    have hpow : Tendsto (fun n => Λ ^ m n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hΛ).comp hm
    have hratio : Tendsto (fun n => den n / Λ ^ m n) atTop (𝓝 0) := by
      have hr : |ρ / Λ| < 1 := by
        rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_lt_one (by linarith)]
        exact hρΛ
      have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one h hr).comp hm
      refine this.congr (fun n => ?_)
      simp only [Function.comp, hden_def, div_pow]
      ring
    have hprod : Tendsto (fun n => den n / Λ ^ m n * |E n|) atTop (𝓝 0) := by
      simpa using hratio.mul hEabs
    filter_upwards [hrepr, hden1, hprod.eventually (gt_mem_nhds (half_pos hbpos)),
      hpow.eventually_gt_atTop (2 * |R| / |b|), hpow.eventually_gt_atTop 0] with n hn hd hs hP hP0
    have hden_eq : den n * |E n| = Λ ^ m n * (den n / Λ ^ m n * |E n|) := by
      field_simp
    have hlow : Λ ^ m n * |b| - den n * |E n| ≤ |a n| := by
      have h1 := abs_add_le (Λ ^ m n * b + den n * E n) (-(den n * E n))
      rw [add_neg_cancel_right, abs_neg, abs_mul (den n), abs_mul, abs_of_pos hP0,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ den n)] at h1
      rw [hn]
      linarith
    have h2 : den n * |E n| ≤ Λ ^ m n * (|b| / 2) := by
      rw [hden_eq]
      exact mul_le_mul_of_nonneg_left hs.le hP0.le
    have h3 : 2 * |R| < Λ ^ m n * |b| := by
      rwa [div_lt_iff₀ hbpos] at hP
    linarith [le_abs_self R]

/-- Linear combination of two differences inside a sum. -/
theorem sum_combo {ι : Type*} [Fintype ι] (q p : ℝ) (P₁ P₁' P₂ P₂' x : ι → ℝ) :
    ∑ c, ((q * P₁ c - p * P₂ c) - (q * P₁' c - p * P₂' c)) * x c =
      q * ∑ c, (P₁ c - P₁' c) * x c - p * ∑ c, (P₂ c - P₂' c) * x c := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- Linear combination of two differences under a linear functional. -/
theorem linear_combo {ι : Type*} (Ψ : (ι → ℝ) →ₗ[ℝ] ℝ) (q p : ℝ) (P₁ P₁' P₂ P₂' : ι → ℝ) :
    Ψ (fun c => (q * P₁ c - p * P₂ c) - (q * P₁' c - p * P₂' c)) =
      q * Ψ (fun c => P₁ c - P₁' c) - p * Ψ (fun c => P₂ c - P₂' c) := by
  have : (fun c => (q * P₁ c - p * P₂ c) - (q * P₁' c - p * P₂' c)) =
      q • (fun c => P₁ c - P₁' c) - p • (fun c => P₂ c - P₂' c) := by
    funext c
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Equal bins of width `ε` give coordinates within `ε`. -/
theorem abs_sub_le_of_floor_eq {ε x y : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : ⌊x / ε⌋₊ = ⌊y / ε⌋₊) : |x - y| ≤ ε := by
  have h1 := Nat.floor_le (div_nonneg hx hε.le)
  have h2 := Nat.lt_floor_add_one (x / ε)
  have h3 := Nat.floor_le (div_nonneg hy hε.le)
  have h4 := Nat.lt_floor_add_one (y / ε)
  rw [hxy] at h1 h2
  have : |x / ε - y / ε| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rwa [← sub_div, abs_div, abs_of_pos hε, div_le_one hε] at this

/-- Paper, proof of Proposition d:translation-configurations: "To obtain endpoint and
local-coordinate agreement, first construct `KB₀` separated points with margins, where
`B₀ = |𝓒|²(1+⌈r₊/ε⌉)²`, then pigeonhole the two letters and bins", and the passage from
(d:secondary-separation) to (d:translation-separation) through (d:return-asymptotic). Here the
whole alphabet replaces `𝓒` and `r₊ = Σ_c |r_c|`. -/
theorem translationConfigurations_of (hRS : ReturnSeparation) : TranslationConfigurations := by
  intro D hD ν _ hν a₀ hgr hmass hpred Dm hDm p q hp hpq Λ hΛ hroot r hr0 hr
  obtain ⟨δ, hδ, ρ, h, hρ1, hρΛ, hRS'⟩ :=
    hRS D hD ν hν a₀ hgr hmass hpred Dm hDm p q hp hpq Λ hΛ hroot r hr0 hr
  refine ⟨δ, hδ, ?_⟩
  intro A B hA hB b₁ b₂ j₀ j₁ hj hX₁ hX₂ mseq hmseq
  obtain ⟨φ, hφ, Ψ, hasym, hsep⟩ := hRS' A B hA hB b₁ b₂ j₀ j₁ hj hX₁ hX₂ mseq hmseq
  refine ⟨φ, hφ, ?_⟩
  intro K hK ε hε R
  set N : ℕ := ⌈(∑ c, |r c|) / ε⌉₊ with hN
  set T : Finset (D.Letter × D.Letter × ℕ × ℕ) :=
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) with hT
  obtain ⟨k, t, i₁, i₂, β₁, β₂, hact, hlet, hmar, hcell, hsep'⟩ := hsep (T.card * K) (R + 1)
  set loc₁ : Fin (T.card * K) → ℝ := fun j =>
    Λ ^ k * ((Dm * p : ℝ) * t j + b₁) - D.rowVal (D.prefixRow k A (i₁ j)) r with hloc₁
  set loc₂ : Fin (T.card * K) → ℝ := fun j =>
    Λ ^ k * ((Dm * q : ℝ) * t j + b₂) - D.rowVal (D.prefixRow k B (i₂ j)) r with hloc₂
  set cls : Fin (T.card * K) → D.Letter × D.Letter × ℕ × ℕ := fun j =>
    (β₁ j, β₂ j, ⌊loc₁ j / ε⌋₊, ⌊loc₂ j / ε⌋₊) with hcls
  have hrp : ∀ c, r c ≤ ∑ c, |r c| := fun c =>
    (le_abs_self _).trans (Finset.single_le_sum (fun c _ => abs_nonneg (r c)) (Finset.mem_univ c))
  have hloc : ∀ j, (0 ≤ loc₁ j ∧ loc₁ j ≤ r (β₁ j)) ∧ (0 ≤ loc₂ j ∧ loc₂ j ≤ r (β₂ j)) := by
    intro j
    have hc := hcell j (t j) (by
      rw [sub_self, abs_zero]
      exact div_nonneg (by linarith) (pow_nonneg (by linarith [hΛ.1]) k))
    simp only [hloc₁, hloc₂]
    exact ⟨⟨by linarith [hc.1], by linarith [hc.2.1]⟩, ⟨by linarith [hc.2.2.1], by linarith [hc.2.2.2]⟩⟩
  have hbin : ∀ x : ℝ, 0 ≤ x → x ≤ ∑ c, |r c| → ⌊x / ε⌋₊ < N + 1 := by
    intro x _ hx
    have h1 : ⌊x / ε⌋₊ ≤ ⌊(∑ c, |r c|) / ε⌋₊ :=
      Nat.floor_le_floor (div_le_div_of_nonneg_right hx hε.le)
    exact Nat.lt_succ_of_le (h1.trans (Nat.floor_le_ceil _))
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin (T.card * K))), cls j ∈ T := by
    intro j _
    simp only [hT, hcls, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    exact ⟨hbin _ (hloc j).1.1 ((hloc j).1.2.trans (hrp _)),
      hbin _ (hloc j).2.1 ((hloc j).2.2.trans (hrp _))⟩
  have hTne : T.Nonempty := ⟨(A, A, 0, 0), by simp [hT]⟩
  have hcard : T.card * K ≤ (Finset.univ : Finset (Fin (T.card * K))).card := by simp
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps hTne hcard
  set F := Finset.univ.filter (fun j => cls j = y) with hF
  set e : Fin K → Fin (T.card * K) := fun j => F.orderEmbOfFin rfl (Fin.castLE hy j) with he
  have he_inj : Function.Injective e := fun a b hab =>
    Fin.castLE_injective hy ((F.orderEmbOfFin rfl).injective hab)
  have he_cls : ∀ j, cls (e j) = y := fun j =>
    (Finset.mem_filter.mp (F.orderEmbOfFin_mem rfl (Fin.castLE hy j))).2
  obtain ⟨y₁, y₂, n₁, n₂⟩ := y
  have hcl : ∀ j, β₁ (e j) = y₁ ∧ β₂ (e j) = y₂ ∧ ⌊loc₁ (e j) / ε⌋₊ = n₁ ∧
      ⌊loc₂ (e j) / ε⌋₊ = n₂ := by
    intro j
    have := he_cls j
    simp only [hcls, Prod.mk.injEq] at this
    exact this
  have j0 : Fin K := ⟨0, by omega⟩
  have hy₁ : D.Active a₀ y₁ := (hcl j0).1 ▸ (hact (e j0)).1
  have hy₂ : D.Active a₀ y₂ := (hcl j0).2.1 ▸ (hact (e j0)).2
  have hletA : ∀ j, (D.letterIter k A)[i₁ (e j)]? = some y₁ := fun j => (hcl j).1 ▸ (hlet (e j)).1
  have hletB : ∀ j, (D.letterIter k B)[i₂ (e j)]? = some y₂ := fun j =>
    (hcl j).2.1 ▸ (hlet (e j)).2
  have hm : Tendsto (fun n => mseq (φ n) - k) atTop atTop :=
    (tendsto_sub_atTop_nat k).comp (hmseq.comp hφ).tendsto_atTop
  refine ⟨k, fun j => t (e j), fun j => i₁ (e j), fun j => i₂ (e j), y₁, y₂, hy₁, hy₂,
    fun j => ⟨hletA j, hletB j⟩, fun j => hmar (e j), ?_, ?_, ?_⟩
  · intro j s hs
    have hc := hcell (e j) s hs
    rw [(hcl j).1, (hcl j).2.1] at hc
    exact hc
  · intro i j
    have hi := hloc (e i)
    have hj' := hloc (e j)
    constructor
    · exact abs_sub_le_of_floor_eq hε hi.1.1 hj'.1.1 ((hcl i).2.2.1.trans (hcl j).2.2.1.symm)
    · exact abs_sub_le_of_floor_eq hε hi.2.1 hj'.2.1 ((hcl i).2.2.2.trans (hcl j).2.2.2.symm)
  · refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    have hA' := hasym k A (i₁ (e j)) (i₁ (e i)) y₁ hA hy₁ (hletA j) (hletA i)
    have hB' := hasym k B (i₂ (e j)) (i₂ (e i)) y₂ hB hy₂ (hletB j) (hletB i)
    have hlim := (hA'.const_mul (q : ℝ)).sub (hB'.const_mul (p : ℝ))
    have hΨ := hsep' (e i) (e j) (he_inj.ne hij)
    rw [linear_combo] at hΨ
    have key := eventually_lt_abs_of_asymp hρ1 hρΛ hm
      (a := fun n => q * ∑ c, ((D.prefixRow k A (i₁ (e j)) c : ℝ) - D.prefixRow k A (i₁ (e i)) c) *
          ((D.tile (mseq (φ n) - k) c).length : ℝ) -
        p * ∑ c, ((D.prefixRow k B (i₂ (e j)) c : ℝ) - D.prefixRow k B (i₂ (e i)) c) *
          ((D.tile (mseq (φ n) - k) c).length : ℝ))
      (b := q * ∑ c, ((D.prefixRow k A (i₁ (e j)) c : ℝ) - D.prefixRow k A (i₁ (e i)) c) * r c -
        p * ∑ c, ((D.prefixRow k B (i₂ (e j)) c : ℝ) - D.prefixRow k B (i₂ (e i)) c) * r c)
      (by linarith : R < |_|) (hlim.congr fun n => by ring)
    filter_upwards [key] with n hn _
    rw [sum_combo]
    exact hn

end

end GelfondSarnak.Morphic
