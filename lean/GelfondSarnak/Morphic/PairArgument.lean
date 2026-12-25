import GelfondSarnak.Morphic.GeometricPairCore
import GelfondSarnak.Morphic.PositiveTile
import GelfondSarnak.Morphic.RiemannLebesgue
import GelfondSarnak.Morphic.CyclicTuples

/-!
# The pair argument of (d:geometric-pair-bound)

Paper, subsection d:returns, proof of (d:geometric-pair-bound), from "For this pair every
interval `I_m ⊂ [0, Λ^m)` …" to "This contradicts the choice of the pair".

The geometric input (Proposition d:translation-configurations together with the passage to
fixed parent types, the windows `I`, the shifts `r_j, s_j` and the identical child words) is
collected in `PairConfigurations`. Everything else is proved here:

* long-interval means (`tendsto_interval_mean`);
* the reindexing by `h_j` and the residues `b'_j` (`reindex_sum`);
* Cauchy–Schwarz, (d:positive-eq) for the windows of `G_m` and `Φ_m` (`positive_tile_sum`);
* the spectral splitting of `‖Φ_m‖₂²` (`norm_sq_sum_iterate_le`) and the Riemann–Lebesgue lemma
  (`tendsto_inner_iterate_of_hasACSpectrum`);
* the limit `m → ∞`, `ε ↓ 0`, `R → ∞`, `K → ∞` (`geometricPairCore_of`).
-/

set_option autoImplicit false

open MeasureTheory Filter ComplexConjugate Topology
open scoped ENNReal InnerProductSpace

namespace GelfondSarnak.Morphic

noncomputable section

/-! ### Isometries and separated sums -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : E →ₗᵢ[ℂ] E)

theorem iterate_inner_map_map (d : ℕ) (u v : E) : ⟪(⇑U)^[d] u, (⇑U)^[d] v⟫_ℂ = ⟪u, v⟫_ℂ := by
  induction d generalizing u v with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, U.inner_map_map]

theorem norm_iterate_map (d : ℕ) (u : E) : ‖(⇑U)^[d] u‖ = ‖u‖ := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, ih, U.norm_map]

theorem iterate_map_add (d : ℕ) (u v : E) : (⇑U)^[d] (u + v) = (⇑U)^[d] u + (⇑U)^[d] v := by
  induction d generalizing u v with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

/-- Two iterates at distance at least `R₀` pair as `⟪a, U^{|d-e|} a⟫`. -/
theorem norm_inner_iterate_le (a : E) {R₀ : ℕ} {η : ℝ}
    (hη : ∀ n, R₀ ≤ n → ‖⟪a, (⇑U)^[n] a⟫_ℂ‖ ≤ η) {d e : ℕ}
    (hde : R₀ ≤ d - e ∨ R₀ ≤ e - d) (hne : d ≠ e) :
    ‖⟪(⇑U)^[d] a, (⇑U)^[e] a⟫_ℂ‖ ≤ η := by
  rcases le_total d e with h | h
  · have he : e = d + (e - d) := by omega
    rw [he, Function.iterate_add_apply, iterate_inner_map_map]
    refine hη _ ?_
    rcases hde with h1 | h1
    · omega
    · exact h1
  · have hd : d = e + (d - e) := by omega
    rw [← inner_conj_symm, RCLike.norm_conj, hd, Function.iterate_add_apply,
      iterate_inner_map_map]
    refine hη _ ?_
    rcases hde with h1 | h1
    · exact h1
    · omega

/-- Spectral splitting, first half: a sum of separated iterates of one vector. -/
theorem norm_sq_sum_iterate_le {ι : Type*} (s : Finset ι) (d : ι → ℕ) (a : E) {R₀ : ℕ} {η : ℝ}
    (hη : ∀ n, R₀ ≤ n → ‖⟪a, (⇑U)^[n] a⟫_ℂ‖ ≤ η)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i ≠ d j ∧ (R₀ ≤ d i - d j ∨ R₀ ≤ d j - d i)) :
    ‖∑ j ∈ s, (⇑U)^[d j] a‖ ^ 2 ≤ s.card * ‖a‖ ^ 2 + (s.card : ℝ) ^ 2 * η := by
  classical
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη R₀ le_rfl)
  rw [@norm_sq_eq_re_inner ℂ, sum_inner]
  simp_rw [inner_sum]
  rw [map_sum]
  have hterm : ∀ i ∈ s, RCLike.re (∑ j ∈ s, ⟪(⇑U)^[d i] a, (⇑U)^[d j] a⟫_ℂ) ≤
      ‖a‖ ^ 2 + s.card * η := by
    intro i hi
    rw [map_sum, ← Finset.add_sum_erase s _ hi]
    have h1 : RCLike.re ⟪(⇑U)^[d i] a, (⇑U)^[d i] a⟫_ℂ = ‖a‖ ^ 2 := by
      rw [iterate_inner_map_map, ← @norm_sq_eq_re_inner ℂ]
    rw [h1]
    have h2 : ∑ j ∈ s.erase i, RCLike.re ⟪(⇑U)^[d i] a, (⇑U)^[d j] a⟫_ℂ ≤
        ∑ j ∈ s.erase i, η := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hjs : j ∈ s := Finset.mem_of_mem_erase hj
      obtain ⟨hne, hde⟩ := hsep i hi j hjs (Ne.symm hji)
      exact (RCLike.re_le_norm _).trans (norm_inner_iterate_le U a hη hde hne)
    have h3 : ∑ j ∈ s.erase i, η ≤ s.card * η := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hη0
    simp only [RCLike.re_to_complex] at h2 ⊢
    linarith
  calc ∑ i ∈ s, RCLike.re (∑ j ∈ s, ⟪(⇑U)^[d i] a, (⇑U)^[d j] a⟫_ℂ)
      ≤ ∑ i ∈ s, (‖a‖ ^ 2 + s.card * η) := Finset.sum_le_sum hterm
    _ = s.card * ‖a‖ ^ 2 + (s.card : ℝ) ^ 2 * η := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Spectral splitting: `‖∑_{j∈S} U^{d_j}(a + s)‖² ≤ 2|S|‖a‖² + 2|S|²η + 2|S|²‖s‖²`. -/
theorem norm_sq_sum_iterate_add_le {ι : Type*} (S : Finset ι) (d : ι → ℕ) (a s : E) {R₀ : ℕ}
    {η : ℝ} (hη : ∀ n, R₀ ≤ n → ‖⟪a, (⇑U)^[n] a⟫_ℂ‖ ≤ η)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → d i ≠ d j ∧ (R₀ ≤ d i - d j ∨ R₀ ≤ d j - d i)) :
    ‖∑ j ∈ S, (⇑U)^[d j] (a + s)‖ ^ 2 ≤
      2 * S.card * ‖a‖ ^ 2 + 2 * (S.card : ℝ) ^ 2 * η + 2 * (S.card : ℝ) ^ 2 * ‖s‖ ^ 2 := by
  have hsplit : ∑ j ∈ S, (⇑U)^[d j] (a + s) =
      ∑ j ∈ S, (⇑U)^[d j] a + ∑ j ∈ S, (⇑U)^[d j] s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => iterate_map_add U _ a s
  have hA := norm_sq_sum_iterate_le U S d a hη hsep
  have hB : ‖∑ j ∈ S, (⇑U)^[d j] s‖ ≤ S.card * ‖s‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_iterate_map]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]
  have h1 := norm_add_le (∑ j ∈ S, (⇑U)^[d j] a) (∑ j ∈ S, (⇑U)^[d j] s)
  have h0 : 0 ≤ ‖∑ j ∈ S, (⇑U)^[d j] (a + s)‖ := norm_nonneg _
  set X := ‖∑ j ∈ S, (⇑U)^[d j] a‖
  set Y := ‖∑ j ∈ S, (⇑U)^[d j] s‖
  have hX0 : 0 ≤ X := norm_nonneg _
  have hY0 : 0 ≤ Y := norm_nonneg _
  have hsq : ‖∑ j ∈ S, (⇑U)^[d j] a + ∑ j ∈ S, (⇑U)^[d j] s‖ ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (X - Y)]
  have hY2 : Y ^ 2 ≤ (S.card * ‖s‖) ^ 2 := pow_le_pow_left₀ hY0 hB 2
  nlinarith

end Hilbert

/-! ### `L²` norms of finite sums of iterates -/

section L2

variable {X : Type*} [MeasurableSpace X]

theorem coeFn_sum_iterate {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ)
    {F : X → ℂ} (hF : MemLp F 2 μ) {ι : Type*} (S : Finset ι) (d : ι → ℕ) (c : ι → ℂ) :
    ((∑ j ∈ S, c j • (⇑(koopman hT))^[d j] (hF.toLp F) : Lp ℂ 2 μ) : X → ℂ)
      =ᵐ[μ] fun z => ∑ j ∈ S, c j * F (T^[d j] z) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 μ
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [ih, Lp.coeFn_smul (c i) ((⇑(koopman hT))^[d i] (hF.toLp F)),
      koopman_iterate_ae hT hF (d i)] with z h1 h2 h3
    rw [Pi.add_apply, h1, h2, Pi.smul_apply, h3, smul_eq_mul]
    rfl

theorem integral_norm_sq_sum_iterate {μ : Measure X} {T : X → X}
    (hT : MeasurePreserving T μ μ) {F : X → ℂ} (hF : MemLp F 2 μ) {ι : Type*} (S : Finset ι)
    (d : ι → ℕ) (c : ι → ℂ) :
    ∫ z, ‖∑ j ∈ S, c j * F (T^[d j] z)‖ ^ 2 ∂μ =
      ‖∑ j ∈ S, c j • (⇑(koopman hT))^[d j] (hF.toLp F)‖ ^ 2 := by
  rw [norm_sq_L2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sum_iterate hT hF S d c] with z hz
  rw [hz]

theorem integral_norm_sq_eq {μ : Measure X} {F : X → ℂ} (hF : MemLp F 2 μ) :
    ∫ z, ‖F z‖ ^ 2 ∂μ = ‖hF.toLp F‖ ^ 2 := by
  rw [norm_sq_L2]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with z hz
  rw [hz]

end L2

/-! ### Long-interval means -/

/-- Paper, proof of (d:geometric-pair-bound): "For this pair every interval `I_m` … of length
at least a fixed positive multiple of `Λ^m` has mean tending to `Z`, by subtraction of prefix
sums." -/
theorem tendsto_interval_mean {a : ℕ → ℂ} {M : ℝ} (ha : ∀ n, ‖a n‖ ≤ M) {Z : ℂ}
    (hZ : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 Z))
    (A : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ H₀ : ℕ, ∀ H τ : ℕ, H₀ ≤ H → τ + H ≤ A * H →
      ‖(H : ℂ)⁻¹ * ∑ n ∈ Finset.range H, a (τ + n) - Z‖ ≤ θ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (ha 0)
  set θ' := θ / (4 * (A + 1)) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  set e : ℕ → ℂ := fun N => ∑ n ∈ Finset.range N, a n - N * Z with he
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hZ) θ' hθ'0
  have he1 : ∀ N, N₀ ≤ N → ‖e N‖ ≤ N * θ' := by
    intro N hN
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [he, h0]
    have hN' := (hN₀ N hN).le
    rw [dist_eq_norm] at hN'
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have : e N = N * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, a n - Z) := by
      rw [he]; field_simp
    rw [this, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hN' (Nat.cast_nonneg _)
  have he2 : ∀ N, ‖e N‖ ≤ N * (M + ‖Z‖) := by
    intro N
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast, mul_add]
    refine add_le_add ?_ le_rfl
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range N, ‖a n‖ ≤ ∑ n ∈ Finset.range N, M := Finset.sum_le_sum fun n _ => ha n
      _ = N * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set B : ℝ := N₀ * (M + ‖Z‖) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨H₁, hH₁⟩ := exists_nat_gt (4 * B / θ)
  refine ⟨max (max N₀ H₁) 1, fun H τ hH hτ => ?_⟩
  have hHN : N₀ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH1 : (H₁ : ℝ) ≤ H := by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hHpos : 0 < H := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hH)
  have hHr : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hsum : ∑ n ∈ Finset.range H, a (τ + n) - H * Z = e (τ + H) - e τ := by
    rw [he]
    simp only
    rw [Finset.sum_range_add]
    push_cast
    ring
  have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast hHpos.ne'
  have hrw : (H : ℂ)⁻¹ * ∑ n ∈ Finset.range H, a (τ + n) - Z =
      (H : ℂ)⁻¹ * (e (τ + H) - e τ) := by
    rw [← hsum]; field_simp
  rw [hrw, norm_mul, norm_inv, Complex.norm_natCast]
  have hτH : ((τ + H : ℕ) : ℝ) ≤ A * H := by exact_mod_cast hτ
  have hA : (A : ℝ) * θ' ≤ θ / 4 := by
    rw [hθ']
    have : (0 : ℝ) < 4 * (A + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ this (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have h1 : ‖e (τ + H)‖ ≤ H * (θ / 4) := by
    refine (he1 _ (le_trans hHN (Nat.le_add_left _ _))).trans ?_
    calc ((τ + H : ℕ) : ℝ) * θ' ≤ (A * H) * θ' := mul_le_mul_of_nonneg_right hτH hθ'0.le
      _ = H * (A * θ') := by ring
      _ ≤ H * (θ / 4) := mul_le_mul_of_nonneg_left hA hHr.le
  have h2 : ‖e τ‖ ≤ H * (θ / 4) + B := by
    rcases le_total N₀ τ with hτ0 | hτ0
    · refine (he1 τ hτ0).trans ?_
      have : (τ : ℝ) ≤ A * H := le_trans (by exact_mod_cast Nat.le_add_right τ H) hτH
      calc (τ : ℝ) * θ' ≤ (A * H) * θ' := mul_le_mul_of_nonneg_right this hθ'0.le
        _ = H * (A * θ') := by ring
        _ ≤ H * (θ / 4) := mul_le_mul_of_nonneg_left hA hHr.le
        _ ≤ H * (θ / 4) + B := le_add_of_nonneg_right hB0
    · refine (he2 τ).trans ?_
      have : (τ : ℝ) * (M + ‖Z‖) ≤ B := by
        rw [hB]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hτ0) (by positivity)
      have : 0 ≤ H * (θ / 4) := by positivity
      linarith
  have hBH : B ≤ H * (θ / 4) := by
    have : 4 * B / θ < H := lt_of_lt_of_le hH₁ hH1
    rw [div_lt_iff₀ hθ] at this
    linarith
  rw [inv_mul_le_iff₀ hHr]
  calc ‖e (τ + H) - e τ‖ ≤ ‖e (τ + H)‖ + ‖e τ‖ := norm_sub_le _ _
    _ ≤ H * θ := by linarith

/-! ### Window sums along an arithmetic progression inside a tile occurrence -/

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- A function of the first `K` coordinates, as a function on words. -/
def wordFun (K : ℕ) (g : D.OrbitClosure → ℝ) (v : Fin K → ℂ) : ℝ :=
  open Classical in
  if h : ∃ z : D.OrbitClosure, ∀ i : Fin K, z.1 i = v i then g h.choose else 0

theorem wordFun_apply (K : ℕ) (g : D.OrbitClosure → ℝ)
    (hg : ∀ z z' : D.OrbitClosure, (∀ i < K, z.1 i = z'.1 i) → g z = g z')
    (z : D.OrbitClosure) : D.wordFun K g (fun i : Fin K => z.1 i) = g z := by
  have h : ∃ z' : D.OrbitClosure, ∀ i : Fin K, z'.1 i = z.1 i := ⟨z, fun _ => rfl⟩
  rw [wordFun, dif_pos h]
  exact hg _ _ fun i hi => h.choose_spec ⟨i, hi⟩

theorem wordFun_nonneg (K : ℕ) (g : D.OrbitClosure → ℝ) (hg : ∀ z, 0 ≤ g z) (v : Fin K → ℂ) :
    0 ≤ D.wordFun K g v := by
  unfold wordFun
  split_ifs
  · exact hg _
  · exact le_rfl

/-- Sums of a nonnegative function of `K` coordinates along an arithmetic progression of
positions inside one occurrence of a word `U` are at most the window sum over `U`. -/
theorem sum_progression_le_windowSum (K : ℕ) (g : D.OrbitClosure → ℝ) (hg0 : ∀ z, 0 ≤ g z)
    (hg : ∀ z z' : D.OrbitClosure, (∀ i < K, z.1 i = z'.1 i) → g z = g z')
    (x : D.OrbitClosure) (U : List ℂ) (c : ℕ) (hocc : ∀ i < U.length, x.1 (c + i) = U.getD i 0)
    (e t N : ℕ) (he : 1 ≤ e) (hpos : ∀ n < N, c ≤ t + e * n ∧ t + e * n + K ≤ c + U.length) :
    ∑ n ∈ Finset.range N, g (D.orbitShift^[t + e * n] x) ≤ windowSum K (D.wordFun K g) U := by
  classical
  unfold windowSum
  have hterm : ∀ n ∈ Finset.range N, g (D.orbitShift^[t + e * n] x) =
      D.wordFun K g (window K U (t + e * n - c)) := by
    intro n hn
    rw [Finset.mem_range] at hn
    obtain ⟨h1, h2⟩ := hpos n hn
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h1
    rw [hu] at h2 ⊢
    rw [Nat.add_sub_cancel_left]
    have hw : window K U u = fun i : Fin K => (D.orbitShift^[c + u] x).1 i := by
      funext i
      rw [window, MorphicPresentation.orbitShift_iterate_val, MorphicPresentation.seqShift_iterate]
      have hi : u + i < U.length := by have := i.2; omega
      rw [← hocc _ hi]
      show x.1 (c + (u + (i : ℕ))) = x.1 ((i : ℕ) + (c + u))
      rw [show c + (u + (i : ℕ)) = (i : ℕ) + (c + u) by ring]
    rw [hw, wordFun_apply D K g hg]
  rw [Finset.sum_congr rfl hterm]
  have hinj : Set.InjOn (fun n => t + e * n - c) (Finset.range N : Set ℕ) := by
    intro n hn n' hn' h
    simp only [Finset.coe_range, Set.mem_Iio] at hn hn'
    have := (hpos n hn).1
    have := (hpos n' hn').1
    simp only at h
    have : e * n = e * n' := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  rw [← Finset.sum_image (f := fun j => D.wordFun K g (window K U j)) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => D.wordFun_nonneg K g hg0 _
  intro j hj
  rw [Finset.mem_image] at hj
  obtain ⟨n, hn, rfl⟩ := hj
  rw [Finset.mem_range] at hn ⊢
  have := hpos n hn
  omega

end MorphicPresentation

/-! ### Finite sums: reindexing and Cauchy–Schwarz -/

/-- Dropping `e` terms at the start and `h` at the end of a sum of bounded terms. -/
theorem norm_sum_sub_shift_le (f : ℕ → ℂ) {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) (e H' h : ℕ) :
    ‖∑ n ∈ Finset.range (e + H' + h), f n - ∑ n ∈ Finset.range H', f (e + n)‖ ≤
      (e + h) * M := by
  rw [add_assoc, Finset.sum_range_add, Finset.sum_range_add]
  have hs : ∑ x ∈ Finset.range e, f x + (∑ x ∈ Finset.range H', f (e + x) +
      ∑ x ∈ Finset.range h, f (e + (H' + x))) - ∑ n ∈ Finset.range H', f (e + n) =
      ∑ x ∈ Finset.range e, f x + ∑ x ∈ Finset.range h, f (e + (H' + x)) := by ring
  rw [hs]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖∑ x ∈ Finset.range e, f x‖ ≤ e * M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x ∈ Finset.range e, ‖f x‖ ≤ ∑ x ∈ Finset.range e, M := Finset.sum_le_sum fun x _ => hf x
      _ = e * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ‖∑ x ∈ Finset.range h, f (e + (H' + x))‖ ≤ h * M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x ∈ Finset.range h, ‖f (e + (H' + x))‖ ≤ ∑ x ∈ Finset.range h, M :=
          Finset.sum_le_sum fun x _ => hf _
      _ = h * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- Cauchy–Schwarz for a double sum. -/
theorem norm_sq_double_sum_le (N d : ℕ) (u v : ℕ → ℕ → ℂ) :
    ‖∑ n ∈ Finset.range N, ∑ b ∈ Finset.range d, u n b * conj (v n b)‖ ^ 2 ≤
      (∑ n ∈ Finset.range N, ∑ b ∈ Finset.range d, ‖u n b‖ ^ 2) *
        (∑ n ∈ Finset.range N, ∑ b ∈ Finset.range d, ‖v n b‖ ^ 2) := by
  simp_rw [← Finset.sum_product' (f := fun n b => u n b * conj (v n b)),
    ← Finset.sum_product' (f := fun n b => ‖u n b‖ ^ 2),
    ← Finset.sum_product' (f := fun n b => ‖v n b‖ ^ 2)]
  set P := Finset.range N ×ˢ Finset.range d
  have h1 : ‖∑ x ∈ P, u x.1 x.2 * conj (v x.1 x.2)‖ ≤ ∑ x ∈ P, ‖u x.1 x.2‖ * ‖v x.1 x.2‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, RCLike.norm_conj]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq P (fun x => ‖u x.1 x.2‖) (fun x => ‖v x.1 x.2‖)
  have h0 : 0 ≤ ‖∑ x ∈ P, u x.1 x.2 * conj (v x.1 x.2)‖ := norm_nonneg _
  calc ‖∑ x ∈ P, u x.1 x.2 * conj (v x.1 x.2)‖ ^ 2
      ≤ (∑ x ∈ P, ‖u x.1 x.2‖ * ‖v x.1 x.2‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2

/-- Blocks of `d` consecutive positions. -/
theorem sum_range_mul_add {R : Type*} [AddCommMonoid R] (d N : ℕ) (φ : ℕ → R) :
    ∑ n ∈ Finset.range N, ∑ b ∈ Finset.range d, φ (d * n + b) =
      ∑ u ∈ Finset.range (d * N), φ u := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

/-! ### The spectral splitting of `‖Φ_m‖₂²` -/

/-- Paper, proof of (d:geometric-pair-bound): "Different residues have no cross terms; equal
residues satisfy `q|t'_j − t'_i| > R`. Splitting into spectral types bounds `‖Φ_m‖₂²` by
`‖F‖₂²/K + ‖F_s‖₂² + sup_{|d|>R/q} |⟨F_ac∘T^d, F_ac⟩|`" (here with a factor `2`). -/
theorem integral_fiber_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {F : X → ℂ} (hF : MemLp F 2 μ)
    (a s : Lp ℂ 2 μ) (hdec : hF.toLp F = a + s) {K : ℕ} (hK : 1 ≤ K) (dq : ℕ)
    (bj : Fin K → ℕ) (hb : ∀ j, bj j < dq) (δ : Fin K → ℕ) {R₀ : ℕ} {η : ℝ}
    (hη : ∀ n, R₀ ≤ n → ‖⟪a, (⇑(koopman hT))^[n] a⟫_ℂ‖ ≤ η)
    (hsep : ∀ i j, i ≠ j → bj i = bj j → δ i ≠ δ j ∧ (R₀ ≤ δ i - δ j ∨ R₀ ≤ δ j - δ i)) :
    ∫ z, ∑ b ∈ Finset.range dq,
        ‖∑ j ∈ Finset.univ.filter (fun j => bj j = b), (K : ℂ)⁻¹ * F (T^[δ j] z)‖ ^ 2 ∂μ ≤
      2 * ‖a‖ ^ 2 / K + 2 * η + 2 * ‖s‖ ^ 2 := by
  classical
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη R₀ le_rfl)
  set U := koopman hT
  set S : ℕ → Finset (Fin K) := fun b => Finset.univ.filter (fun j => bj j = b) with hSdef
  have hint : ∀ b ∈ Finset.range dq, Integrable
      (fun z => ‖∑ j ∈ S b, (K : ℂ)⁻¹ * F (T^[δ j] z)‖ ^ 2) μ := by
    intro b _
    have hm : MemLp (fun z => ∑ j ∈ S b, (K : ℂ)⁻¹ * F (T^[δ j] z)) 2 μ :=
      memLp_finsetSum (S b) (f := fun j z => (K : ℂ)⁻¹ * F (T^[δ j] z))
        fun j _ => (hF.comp_measurePreserving (hT.iterate (δ j))).const_mul _
    exact hm.norm.integrable_sq
  rw [integral_finsetSum _ hint]
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hterm : ∀ b ∈ Finset.range dq,
      ∫ z, ‖∑ j ∈ S b, (K : ℂ)⁻¹ * F (T^[δ j] z)‖ ^ 2 ∂μ ≤
        ((K : ℝ)⁻¹) ^ 2 * (2 * (S b).card * ‖a‖ ^ 2 + 2 * ((S b).card : ℝ) ^ 2 * η +
          2 * ((S b).card : ℝ) ^ 2 * ‖s‖ ^ 2) := by
    intro b _
    rw [integral_norm_sq_sum_iterate hT hF (S b) δ (fun _ => (K : ℂ)⁻¹), ← Finset.smul_sum,
      norm_smul, mul_pow, hdec]
    have hn : ‖(K : ℂ)⁻¹‖ = (K : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
    rw [hn]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine norm_sq_sum_iterate_add_le U (S b) δ a s hη fun i hi j hj hij => ?_
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hsep i j hij (hi.trans hj.symm)
  refine (Finset.sum_le_sum hterm).trans ?_
  have hcard : ∑ b ∈ Finset.range dq, ((S b).card : ℝ) = K := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin K)))
      (t := Finset.range dq) (f := bj) (fun j _ => Finset.mem_range.mpr (hb j))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  have hcard2 : ∑ b ∈ Finset.range dq, ((S b).card : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
    calc ∑ b ∈ Finset.range dq, ((S b).card : ℝ) ^ 2
        ≤ ∑ b ∈ Finset.range dq, ((S b).card : ℝ) * K := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [sq]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have : (S b).card ≤ K := by
            calc (S b).card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_filter_le _ _
              _ = K := by rw [Finset.card_univ, Fintype.card_fin]
          exact_mod_cast this
      _ = (K : ℝ) ^ 2 := by rw [← Finset.sum_mul, hcard, sq]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hcard]
  have ha0 : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  have hs0 : 0 ≤ ‖s‖ ^ 2 := sq_nonneg _
  have e1 : ((K : ℝ)⁻¹) ^ 2 * (2 * K * ‖a‖ ^ 2) = 2 * ‖a‖ ^ 2 / K := by
    field_simp
  have hX : ((K : ℝ)⁻¹) ^ 2 * (2 * (∑ b ∈ Finset.range dq, ((S b).card : ℝ) ^ 2) * η) ≤
      2 * η := by
    have : ((K : ℝ)⁻¹) ^ 2 * (K : ℝ) ^ 2 = 1 := by field_simp
    calc ((K : ℝ)⁻¹) ^ 2 * (2 * (∑ b ∈ Finset.range dq, ((S b).card : ℝ) ^ 2) * η)
        ≤ ((K : ℝ)⁻¹) ^ 2 * (2 * (K : ℝ) ^ 2 * η) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = 2 * η := by rw [show ((K : ℝ)⁻¹) ^ 2 * (2 * (K : ℝ) ^ 2 * η) =
          2 * η * (((K : ℝ)⁻¹) ^ 2 * (K : ℝ) ^ 2) by ring, this, mul_one]
  have hY : ((K : ℝ)⁻¹) ^ 2 * (2 * (∑ b ∈ Finset.range dq, ((S b).card : ℝ) ^ 2) * ‖s‖ ^ 2) ≤
      2 * ‖s‖ ^ 2 := by
    have : ((K : ℝ)⁻¹) ^ 2 * (K : ℝ) ^ 2 = 1 := by field_simp
    calc ((K : ℝ)⁻¹) ^ 2 * (2 * (∑ b ∈ Finset.range dq, ((S b).card : ℝ) ^ 2) * ‖s‖ ^ 2)
        ≤ ((K : ℝ)⁻¹) ^ 2 * (2 * (K : ℝ) ^ 2 * ‖s‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = 2 * ‖s‖ ^ 2 := by rw [show ((K : ℝ)⁻¹) ^ 2 * (2 * (K : ℝ) ^ 2 * ‖s‖ ^ 2) =
          2 * ‖s‖ ^ 2 * (((K : ℝ)⁻¹) ^ 2 * (K : ℝ) ^ 2) by ring, this, mul_one]
  have hsplit : ((K : ℝ)⁻¹) ^ 2 * (2 * K * ‖a‖ ^ 2 +
      2 * (∑ b ∈ Finset.range dq, ((S b).card : ℝ) ^ 2) * η +
      2 * (∑ b ∈ Finset.range dq, ((S b).card : ℝ) ^ 2) * ‖s‖ ^ 2) =
      ((K : ℝ)⁻¹) ^ 2 * (2 * K * ‖a‖ ^ 2) +
      ((K : ℝ)⁻¹) ^ 2 * (2 * (∑ b ∈ Finset.range dq, ((S b).card : ℝ) ^ 2) * η) +
      ((K : ℝ)⁻¹) ^ 2 * (2 * (∑ b ∈ Finset.range dq, ((S b).card : ℝ) ^ 2) * ‖s‖ ^ 2) := by ring
  rw [hsplit, e1]
  linarith [hX, hY]

/-! ### The configurations and the pair argument -/

/-- Statement, proved (`pairConfigurations_of` in `TranslationConfig.lean`, from
`TranslationConfigurations`). Paper, subsection d:returns, Proposition
d:translation-configurations together with its use in the proof of (d:geometric-pair-bound): "Pass
to fixed parent types `A,B` and convergent parent origins divided by `Λ^m` … Use Proposition
d:translation-configurations on `J = (0, γ/(2Dq))`. At its fixed depth `k` let `l = m − k`, let `I`
be the integers within `δΛ^l/2` of `Λ^m t₁`, and choose `Δ_j` nearest to `Λ^m(t_j − t₁)` … The
local-coordinate condition gives `|r_j|, |s_j| ≤ 2εΛ^l`, and separation gives
`|q(r_j − r_i) − p(s_j − s_i)| > R`. Identical child words give exactly
`a_{n+Δ_j} = F(T^{Dpn+r_j}x) conj G(T^{Dqn+s_j}y)` … The windows of `G_m` are internal to the second
reference subtile …; those of `Φ_m` are internal to the first."

Discrete form, with the time origin at `k_m` (`GeometricPairCore`): there is `κ > 0` (in the
paper `δ`, up to the constant of `H = δΛ^l + O(1)`) such that for every pair `(x, y)` lying in
`E_{m,γ}²` at infinitely many levels, every `K ≥ 1`, `ε > 0`, separation `R` and cylinder
radius `w`, there are, at arbitrarily large scales `H`, a level `l` with `κΛ^l ≤ H`, active
letters `b₁, b₂` with occurrences of `U_l(b₁)` in `x` at `c₁` and of `U_l(b₂)` in `y` at `c₂`,
starting times `τ_j` of `K` time windows of length `H` (with `τ_j + H ≤ AH`, `A` independent
of `H`; the windows `I + Δ_j`), and reference positions `α_j, β_j` (the positions
`Dp·min I + r_j`, `Dq·min I + s_j` in the reference child tiles) such that the words of `x`
and `y` at the times of the `j`-th window agree with the reference words at `α_j + Dpn`,
`β_j + Dqn`, the separation `|q(α_j − α_i) − p(β_j − β_i)| > R` holds for `i ≠ j`, the
`β_j` spread by at most `εH`, and all reference windows lie in the reference child tiles. -/
def PairConfigurations : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν], Ergodic D.orbitShift ν →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Dm : ℕ, 1 ≤ Dm → ∀ p q : ℕ, 1 ≤ p → p < q →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ → (∃ z ∈ D.returnRoots a₀, z ≠ (Λ : ℂ) ∧ 1 ≤ ‖z‖) →
    ∃ κ : ℝ, 0 < κ ∧ ∀ γ : ℝ, 0 < γ → ∀ x y : D.OrbitClosure,
      (∃ᶠ m in atTop,
          D.orbitShift^[Dm * p * D.tileMax a₀ m - D.tileMax a₀ m] x ∈
            D.centreEvent a₀ m ⌊γ * Λ ^ m⌋₊ (D.tileMax a₀ m) ∧
          D.orbitShift^[Dm * q * D.tileMax a₀ m - D.tileMax a₀ m] y ∈
            D.centreEvent a₀ m ⌊γ * Λ ^ m⌋₊ (D.tileMax a₀ m)) →
      ∀ K : ℕ, 1 ≤ K → ∀ ε : ℝ, 0 < ε → ∀ R w : ℕ, ∃ A : ℕ, ∀ H₀ : ℕ,
        ∃ (H l c₁ c₂ : ℕ) (b₁ b₂ : D.Letter) (τ α β : Fin K → ℕ),
          H₀ ≤ H ∧ D.Active a₀ b₁ ∧ D.Active a₀ b₂ ∧ κ * Λ ^ l ≤ H ∧
          (∀ j, τ j + H ≤ A * H) ∧
          (∀ j, ∀ n < H, ∀ i < w,
            x.1 (Dm * p * (τ j + n) + i) = x.1 (Dm * p * n + α j + i) ∧
            y.1 (Dm * q * (τ j + n) + i) = y.1 (Dm * q * n + β j + i)) ∧
          (∀ i j, i ≠ j →
            (R : ℤ) < |(q : ℤ) * ((α j : ℤ) - α i) - (p : ℤ) * ((β j : ℤ) - β i)|) ∧
          (∀ i j, (β j : ℝ) - β i ≤ ε * H) ∧
          (∀ i < (D.tile l b₁).length, x.1 (c₁ + i) = (D.tile l b₁).getD i 0) ∧
          (∀ i < (D.tile l b₂).length, y.1 (c₂ + i) = (D.tile l b₂).getD i 0) ∧
          (∀ j, c₁ ≤ α j ∧ α j + Dm * p * H + w ≤ c₁ + (D.tile l b₁).length) ∧
          (∀ j, c₂ ≤ β j ∧ β j + Dm * q * H + w ≤ c₂ + (D.tile l b₂).length)

/-- `GeometricPairCore`, proved from the configurations `PairConfigurations`:
Paper, proof of (d:geometric-pair-bound), from "For this pair every interval `I_m` …" to
"This contradicts the choice of the pair": long-interval means, reindexing by `h_j`,
Cauchy–Schwarz in (d:reindexed-pair), (d:positive-eq) for the windows of `G_m` and `Φ_m`,
the spectral splitting of `‖Φ_m‖₂²` and the Riemann–Lebesgue lemma, then `m → ∞`, `ε ↓ 0`,
`R → ∞`, `K → ∞`. The constant is `√2 C₊/κ` with `C₊` from (d:positive-eq). -/
theorem geometricPairCore_of (hconf : PairConfigurations) : GeometricPairCore := by
  intro D hD ν _ hν a₀ hgr hmass hpred Dm hDm p q hp hpq Λ hΛ hroot
  obtain ⟨κ, hκ, hcf⟩ := hconf D hD ν hν a₀ hgr hmass hpred Dm hDm p q hp hpq Λ hΛ hroot
  obtain ⟨C₀, hC₀, hpos⟩ := positive_tile_sum D hD ν hν a₀ hgr hmass hpred Λ hΛ
  refine ⟨C₀ / κ * Real.sqrt 2, fun F G hFc hGc hF hG a s hdec ha _ γ hγ x y Z hZ hfreq => ?_⟩
  set gn := ‖hG.toLp G‖ with hgn
  have key : ∀ θ : ℝ, 0 < θ →
      ‖Z‖ ≤ C₀ / κ * Real.sqrt (2 * θ + 2 * ‖s‖ ^ 2) * gn + θ := by
    intro θ hθ
    set T := D.orbitShift with hTdef
    have hTm : MeasurePreserving T ν ν := hν.toMeasurePreserving
    -- bounds and cylinder radii
    obtain ⟨MF, hMF⟩ : ∃ M : ℝ, ∀ z, ‖F z‖ ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuous.continuousOn
      exact ⟨M, fun z => hM z (Set.mem_univ z)⟩
    obtain ⟨MG, hMG⟩ : ∃ M : ℝ, ∀ z, ‖G z‖ ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hGc.continuous.continuousOn
      exact ⟨M, fun z => hM z (Set.mem_univ z)⟩
    have hMF0 : 0 ≤ MF := (norm_nonneg _).trans (hMF x)
    have hMG0 : 0 ≤ MG := (norm_nonneg _).trans (hMG x)
    obtain ⟨wF, hwF⟩ := hFc
    obtain ⟨wG, hwG⟩ := hGc
    set w := max (max wF wG) 1 with hw
    have hw1 : 1 ≤ w := le_max_right _ _
    have hFw : ∀ z z' : D.OrbitClosure, (∀ i < w, z.1 i = z'.1 i) → F z = F z' :=
      fun z z' h => hwF z z' fun i hi => h i (lt_of_lt_of_le hi
        (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hGw : ∀ z z' : D.OrbitClosure, (∀ i < w, z.1 i = z'.1 i) → G z = G z' :=
      fun z z' h => hwG z z' fun i hi => h i (lt_of_lt_of_le hi
        (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hshift : ∀ (m i : ℕ) (z : D.OrbitClosure), (T^[m] z).1 i = z.1 (m + i) := by
      intro m i z
      rw [hTdef, MorphicPresentation.orbitShift_iterate_val, MorphicPresentation.seqShift_iterate]
      simp only
      rw [add_comm]
    -- Riemann–Lebesgue
    obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, ∀ n, R₀ ≤ n →
        ‖⟪a, (⇑(koopman hTm))^[n] a⟫_ℂ‖ ≤ θ / 4 := by
      obtain ⟨R₀, hR⟩ := (Metric.tendsto_atTop.mp (tendsto_inner_iterate_of_hasACSpectrum ha))
        (θ / 4) (by positivity)
      exact ⟨R₀, fun n hn => by have := hR n hn; rw [dist_zero_right] at this; exact this.le⟩
    -- number of points
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (4 * ‖a‖ ^ 2 / θ)
    set K := K₁ + 1 with hKdef
    have hK1 : 1 ≤ K := Nat.le_add_left 1 K₁
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
    have haK : 2 * ‖a‖ ^ 2 / K ≤ θ / 2 := by
      have h1 : 4 * ‖a‖ ^ 2 / θ < K := lt_of_lt_of_le hK₁ (by rw [hKdef]; push_cast; linarith)
      rw [div_lt_iff₀ hθ] at h1
      rw [div_le_iff₀ hKr]
      nlinarith
    -- the spread
    set ε := min 1 (θ / (4 * (MF * MG + 1))) with hεdef
    have hε : 0 < ε := lt_min one_pos (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hεM : ε * (MF * MG) ≤ θ / 4 := by
      have h1 : ε ≤ θ / (4 * (MF * MG + 1)) := min_le_right _ _
      have h2 : ε * (MF * MG + 1) ≤ θ / 4 := by
        calc ε * (MF * MG + 1) ≤ θ / (4 * (MF * MG + 1)) * (MF * MG + 1) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = θ / 4 := by field_simp
      nlinarith
    obtain ⟨A, hA⟩ := hcf γ hγ x y hfreq K hK1 ε hε (q * R₀) w
    -- long-interval means
    set an : ℕ → ℂ := fun n => F (T^[Dm * p * n] x) * conj (G (T^[Dm * q * n] y)) with handef
    have han : ∀ n, ‖an n‖ ≤ MF * MG := by
      intro n
      rw [handef, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hMF _) (hMG _) (norm_nonneg _) hMF0
    obtain ⟨H₀, hH₀⟩ := tendsto_interval_mean han hZ A (θ := θ / 4) (by positivity)
    obtain ⟨H, l, c₁, c₂, b₁, b₂, τ, α, β, hH, hb₁, hb₂, hκH, hτ, hword, hsep, hspread,
      hocc₁, hocc₂, hin₁, hin₂⟩ := hA (max H₀ 1)
    have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH
    have hHH₀ : H₀ ≤ H := le_trans (le_max_left _ _) hH
    have hHr : (0 : ℝ) < H := by exact_mod_cast hH1
    set Q := Dm * q with hQ
    set P := Dm * p with hP
    have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty
    set βm := Finset.univ.inf' hne β with hβm
    have hβm_le : ∀ j, βm ≤ β j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' hne β
    rw [← hβm] at hj₀
    set hh : Fin K → ℕ := fun j => (β j - βm) / Q with hhdef
    set bb : Fin K → ℕ := fun j => (β j - βm) % Q with hbbdef
    have hβdec : ∀ j, β j = βm + Q * hh j + bb j := fun j => by
      have h1 := Nat.div_add_mod (β j - βm) Q
      have h2 := hβm_le j
      simp only [hhdef, hbbdef]
      omega
    have hbb : ∀ j, bb j < Q := fun j => Nat.mod_lt _ (by omega)
    set hmax := Finset.univ.sup' hne hh with hmaxdef
    have hh_le : ∀ j, hh j ≤ hmax := fun j => Finset.le_sup' hh (Finset.mem_univ j)
    have hmaxε : (hmax : ℝ) ≤ ε * H := by
      obtain ⟨j₁, -, hj₁⟩ := Finset.exists_mem_eq_sup' hne hh
      rw [← hmaxdef] at hj₁
      have h1 := hspread j₀ j₁
      have h2 : hmax ≤ β j₁ - β j₀ := by
        have := hβdec j₁
        have : hh j₁ ≤ Q * hh j₁ := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have h3 : (hmax : ℝ) ≤ (β j₁ : ℝ) - β j₀ := by
        have h4 : β j₀ ≤ β j₁ := hj₀ ▸ hβm_le j₁
        exact_mod_cast (show (hmax : ℤ) ≤ (β j₁ : ℤ) - β j₀ by omega)
      linarith
    have hmaxH : hmax ≤ H := by
      have : (hmax : ℝ) ≤ H := hmaxε.trans (by nlinarith)
      exact_mod_cast this
    set H' := H - hmax with hH'def
    set TT : Fin K → ℕ := fun j => α j + P * (hmax - hh j) with hTTdef
    set Tm := Finset.univ.inf' hne TT with hTmdef
    set TM := Finset.univ.sup' hne TT with hTMdef
    have hTm_le : ∀ j, Tm ≤ TT j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
    have hTM_ge : ∀ j, TT j ≤ TM := fun j => Finset.le_sup' TT (Finset.mem_univ j)
    set B := βm + Q * hmax with hBdef
    set K' := TM - Tm + w with hK'def
    -- the reindexed summands
    set f₂ : Fin K → ℕ → ℂ := fun j n =>
      F (T^[P * n + TT j] x) * conj (G (T^[Q * n + B + bb j] y)) with hf₂def
    have hstep : ∀ j, ‖∑ n ∈ Finset.range H, an (τ j + n) - ∑ n ∈ Finset.range H', f₂ j n‖ ≤
        hmax * (MF * MG) := by
      intro j
      set f₁ : ℕ → ℂ := fun n => F (T^[P * n + α j] x) * conj (G (T^[Q * n + β j] y))
        with hf₁def
      have e1 : ∑ n ∈ Finset.range H, an (τ j + n) = ∑ n ∈ Finset.range H, f₁ n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_range] at hn
        simp only [handef, hf₁def]
        congr 1
        · refine hFw _ _ fun i hi => ?_
          rw [hshift, hshift]
          exact (hword j n hn i hi).1
        · congr 1
          refine hGw _ _ fun i hi => ?_
          rw [hshift, hshift]
          exact (hword j n hn i hi).2
      have hf₁ : ∀ n, ‖f₁ n‖ ≤ MF * MG := by
        intro n
        rw [hf₁def, norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hMF _) (hMG _) (norm_nonneg _) hMF0
      set e := hmax - hh j with hedef
      have heh : e + hh j = hmax := by have := hh_le j; omega
      have hsplit : H = e + H' + hh j := by omega
      have h1 := norm_sum_sub_shift_le f₁ hf₁ e H' (hh j)
      rw [← hsplit] at h1
      have e2 : ∑ n ∈ Finset.range H', f₁ (e + n) = ∑ n ∈ Finset.range H', f₂ j n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [hf₁def, hf₂def]
        have a1 : P * (e + n) + α j = P * n + TT j := by
          simp only [hTTdef]; rw [← hedef]; ring
        have a2 : Q * (e + n) + β j = Q * n + B + bb j := by
          rw [hβdec j, hBdef, ← heh]; ring
        rw [a1, a2]
      rw [e1, ← e2]
      refine h1.trans (le_of_eq ?_)
      congr 1
      exact_mod_cast heh
    -- the averaged means
    set MH : ℂ := (K : ℂ)⁻¹ * ∑ j, ((H : ℂ)⁻¹ * ∑ n ∈ Finset.range H, an (τ j + n)) with hMHdef
    set Y : ℂ := (K : ℂ)⁻¹ * ∑ j, ((H : ℂ)⁻¹ * ∑ n ∈ Finset.range H', f₂ j n) with hYdef
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
    have hnK : ‖(K : ℂ)⁻¹‖ = (K : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
    have hnH : ‖(H : ℂ)⁻¹‖ = (H : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
    have hMY : ‖MH - Y‖ ≤ θ / 4 := by
      have e : MH - Y = (K : ℂ)⁻¹ * ∑ j, ((H : ℂ)⁻¹ *
          (∑ n ∈ Finset.range H, an (τ j + n) - ∑ n ∈ Finset.range H', f₂ j n)) := by
        rw [hMHdef, hYdef, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e, norm_mul, hnK]
      have hb : ‖∑ j, ((H : ℂ)⁻¹ *
          (∑ n ∈ Finset.range H, an (τ j + n) - ∑ n ∈ Finset.range H', f₂ j n))‖ ≤
          K * ((H : ℝ)⁻¹ * (hmax * (MF * MG))) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j, ‖(H : ℂ)⁻¹ *
              (∑ n ∈ Finset.range H, an (τ j + n) - ∑ n ∈ Finset.range H', f₂ j n)‖
            ≤ ∑ _j : Fin K, (H : ℝ)⁻¹ * (hmax * (MF * MG)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, hnH]
              exact mul_le_mul_of_nonneg_left (hstep j) (by positivity)
          _ = K * ((H : ℝ)⁻¹ * (hmax * (MF * MG))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (K : ℝ)⁻¹ * ‖∑ j, ((H : ℂ)⁻¹ *
            (∑ n ∈ Finset.range H, an (τ j + n) - ∑ n ∈ Finset.range H', f₂ j n))‖
          ≤ (K : ℝ)⁻¹ * (K * ((H : ℝ)⁻¹ * (hmax * (MF * MG)))) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (hmax : ℝ) / H * (MF * MG) := by field_simp
        _ ≤ ε * (MF * MG) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ hHr]; exact hmaxε
        _ ≤ θ / 4 := hεM
    have hMZ : ‖MH - Z‖ ≤ θ / 4 := by
      have e : MH - Z = (K : ℂ)⁻¹ * ∑ j, ((H : ℂ)⁻¹ * ∑ n ∈ Finset.range H, an (τ j + n) - Z) := by
        rw [hMHdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]
        field_simp
      rw [e, norm_mul, hnK]
      have hb : ‖∑ j, ((H : ℂ)⁻¹ * ∑ n ∈ Finset.range H, an (τ j + n) - Z)‖ ≤ K * (θ / 4) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j, ‖(H : ℂ)⁻¹ * ∑ n ∈ Finset.range H, an (τ j + n) - Z‖
            ≤ ∑ _j : Fin K, θ / 4 := Finset.sum_le_sum fun j _ => hH₀ H (τ j) hHH₀ (hτ j)
          _ = K * (θ / 4) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (K : ℝ)⁻¹ * ‖∑ j, ((H : ℂ)⁻¹ * ∑ n ∈ Finset.range H, an (τ j + n) - Z)‖
          ≤ (K : ℝ)⁻¹ * (K * (θ / 4)) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = θ / 4 := by field_simp
    have hYb : ‖Y‖ ≤ C₀ / κ * Real.sqrt (2 * θ + 2 * ‖s‖ ^ 2) * gn := by
      classical
      set fib : ℕ → Finset (Fin K) := fun b => Finset.univ.filter (fun j => bb j = b)
        with hfib
      set Φ : ℕ → ℕ → ℂ := fun n b => ∑ j ∈ fib b, (K : ℂ)⁻¹ * F (T^[P * n + TT j] x)
        with hΦ
      set Gv : ℕ → ℕ → ℂ := fun n b => G (T^[Q * n + B + b] y) with hGv
      -- (d:reindexed-pair) with the vectors `F_m`, `G_m`
      have hYe : Y = (H : ℂ)⁻¹ *
          ∑ n ∈ Finset.range H', ∑ b ∈ Finset.range Q, Φ n b * conj (Gv n b) := by
        have e1 : Y = (H : ℂ)⁻¹ * ∑ n ∈ Finset.range H', ∑ j, (K : ℂ)⁻¹ * f₂ j n := by
          rw [hYdef]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [e1]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range Q) (g := bb)
          (fun j _ => Finset.mem_range.mpr (hbb j))]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hΦ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_filter] at hj
        simp only [hf₂def, hGv, ← hj.2]
        ring
      -- the windows of `G_m`
      have hG2 : ∑ n ∈ Finset.range H', ∑ b ∈ Finset.range Q, ‖Gv n b‖ ^ 2 ≤
          C₀ * Λ ^ l * gn ^ 2 := by
        have e1 : ∑ n ∈ Finset.range H', ∑ b ∈ Finset.range Q, ‖Gv n b‖ ^ 2 =
            ∑ u ∈ Finset.range (Q * H'), ‖G (T^[B + 1 * u] y)‖ ^ 2 := by
          rw [← sum_range_mul_add Q H' (fun u => ‖G (T^[B + 1 * u] y)‖ ^ 2)]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [hGv]
          rw [show Q * n + B + b = B + 1 * (Q * n + b) by ring]
        rw [e1]
        have hg : ∀ z z' : D.OrbitClosure, (∀ i < w, z.1 i = z'.1 i) →
            ‖G z‖ ^ 2 = ‖G z'‖ ^ 2 := fun z z' h => by rw [hGw z z' h]
        have hc : c₂ ≤ βm := by rw [hj₀]; exact (hin₂ j₀).1
        have hend := (hin₂ j₀).2
        rw [← hj₀] at hend
        have hQH : Q * hmax + Q * H' = Q * H := by rw [← mul_add]; congr 1; omega
        have h2 := D.sum_progression_le_windowSum w (fun z => ‖G z‖ ^ 2) (fun z => sq_nonneg _)
          hg y (D.tile l b₂) c₂ hocc₂ 1 B (Q * H') le_rfl (fun n hn => by
            simp only [hBdef]; constructor <;> omega)
        refine h2.trans ?_
        refine (hpos l b₂ hb₂ w hw1 _
          (D.wordFun_nonneg w _ (fun z => sq_nonneg _))).trans (le_of_eq ?_)
        congr 1
        rw [show (∫ z, D.wordFun w (fun z => ‖G z‖ ^ 2) (fun i : Fin w => z.1 i) ∂ν) =
            ∫ z, ‖G z‖ ^ 2 ∂ν from integral_congr_ae
              (Eventually.of_forall fun z => D.wordFun_apply w _ hg z),
          integral_norm_sq_eq hG]
      -- the windows of `Φ_m`
      set δ : Fin K → ℕ := fun j => TT j - Tm with hδ
      set g : D.OrbitClosure → ℝ := fun z => ∑ b ∈ Finset.range Q,
        ‖∑ j ∈ Finset.univ.filter (fun j => bb j = b), (K : ℂ)⁻¹ * F (T^[δ j] z)‖ ^ 2
        with hgdef
      have hΦg : ∀ n, ∑ b ∈ Finset.range Q, ‖Φ n b‖ ^ 2 = g (T^[Tm + P * n] x) := by
        intro n
        simp only [hgdef, hΦ, hfib]
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Function.iterate_add_apply]
        congr 3
        have := hTm_le j
        simp only [hδ]
        omega
      have hgK : ∀ z z' : D.OrbitClosure, (∀ i < K', z.1 i = z'.1 i) → g z = g z' := by
        intro z z' h
        simp only [hgdef]
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        refine hFw _ _ fun i hi => ?_
        rw [hshift, hshift]
        refine h _ ?_
        have := hTM_ge j
        have := hTm_le j
        simp only [hδ, hK'def]
        omega
      have hg0 : ∀ z, 0 ≤ g z := fun z => Finset.sum_nonneg fun b _ => sq_nonneg _
      have hsepδ : ∀ i j, i ≠ j → bb i = bb j →
          δ i ≠ δ j ∧ (R₀ ≤ δ i - δ j ∨ R₀ ≤ δ j - δ i) := by
        intro i j hij hbij
        have h1 := hsep i j hij
        have hβij : (β j : ℤ) - β i = Q * ((hh j : ℤ) - hh i) := by
          rw [hβdec i, hβdec j, hbij]; push_cast; ring
        have hTTi : (TT i : ℤ) = α i + P * ((hmax : ℤ) - hh i) := by
          simp only [hTTdef]; push_cast [Nat.cast_sub (hh_le i)]; ring
        have hTTj : (TT j : ℤ) = α j + P * ((hmax : ℤ) - hh j) := by
          simp only [hTTdef]; push_cast [Nat.cast_sub (hh_le j)]; ring
        have hkey : (q : ℤ) * ((α j : ℤ) - α i) - (p : ℤ) * ((β j : ℤ) - β i) =
            q * ((TT j : ℤ) - TT i) := by
          rw [hβij, hTTi, hTTj, hQ, hP]; push_cast; ring
        have hq0 : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
        rw [hkey, abs_mul, abs_of_pos hq0] at h1
        push_cast at h1
        have h2 : (R₀ : ℤ) < |(TT j : ℤ) - TT i| := lt_of_mul_lt_mul_left h1 hq0.le
        have hi' := hTm_le i
        have hj' := hTm_le j
        simp only [hδ]
        rcases lt_abs.mp h2 with h3 | h3 <;> omega
      have hΦ2 : ∑ n ∈ Finset.range H', ∑ b ∈ Finset.range Q, ‖Φ n b‖ ^ 2 ≤
          C₀ * Λ ^ l * (2 * ‖a‖ ^ 2 / K + 2 * (θ / 4) + 2 * ‖s‖ ^ 2) := by
        rw [Finset.sum_congr rfl fun n _ => hΦg n]
        have hc : c₁ ≤ Tm := Finset.le_inf' _ _ fun j _ => by
          have := (hin₁ j).1
          simp only [hTTdef]
          omega
        obtain ⟨j₂, -, hj₂⟩ := Finset.exists_mem_eq_sup' hne TT
        rw [← hTMdef] at hj₂
        have hend := (hin₁ j₂).2
        have hTMm : Tm ≤ TM := (hTm_le j₂).trans (hTM_ge j₂)
        have h2 := D.sum_progression_le_windowSum K' g hg0 hgK x (D.tile l b₁) c₁ hocc₁ P Tm H'
          hP1 (fun n hn => by
            refine ⟨le_trans hc (Nat.le_add_right _ _), ?_⟩
            have h3 : P * (hmax - hh j₂) + P * n ≤ P * H := by
              rw [← mul_add]
              exact Nat.mul_le_mul_left P (by have := hh_le j₂; omega)
            have h4 : TM = α j₂ + P * (hmax - hh j₂) := by rw [hj₂]
            simp only [hK'def]
            omega)
        refine h2.trans ?_
        have hK'1 : 1 ≤ K' := by simp only [hK'def]; omega
        refine (hpos l b₁ hb₁ K' hK'1 _ (D.wordFun_nonneg K' g hg0)).trans ?_
        have hΛ0 : 0 ≤ Λ := by linarith [hΛ.1]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₀.le (pow_nonneg hΛ0 l))
        rw [show (∫ z, D.wordFun K' g (fun i : Fin K' => z.1 i) ∂ν) = ∫ z, g z ∂ν from
          integral_congr_ae (Eventually.of_forall fun z => D.wordFun_apply K' g hgK z)]
        exact integral_fiber_le hTm hF a s hdec hK1 Q bb hbb δ hR₀ hsepδ
      -- Cauchy–Schwarz and the scale `κΛ^l ≤ H`
      have hΛ0 : 0 ≤ Λ := by linarith [hΛ.1]
      have hL : 0 ≤ C₀ * Λ ^ l := mul_nonneg hC₀.le (pow_nonneg hΛ0 l)
      have hCS := norm_sq_double_sum_le H' Q Φ Gv
      have hV : 2 * ‖a‖ ^ 2 / K + 2 * (θ / 4) + 2 * ‖s‖ ^ 2 ≤ 2 * θ + 2 * ‖s‖ ^ 2 := by
        linarith [haK]
      have hs2 : 0 ≤ ∑ n ∈ Finset.range H', ∑ b ∈ Finset.range Q, ‖Gv n b‖ ^ 2 :=
        Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      have hY2 : ‖Y‖ ^ 2 ≤ (C₀ / κ * Real.sqrt (2 * θ + 2 * ‖s‖ ^ 2) * gn) ^ 2 := by
        rw [hYe, norm_mul, hnH, mul_pow]
        have hratio : ((H : ℝ)⁻¹) ^ 2 * (C₀ * Λ ^ l) ^ 2 ≤ (C₀ / κ) ^ 2 := by
          have h1 : C₀ * Λ ^ l / H ≤ C₀ / κ := by
            rw [div_le_div_iff₀ hHr hκ]
            nlinarith [hκH]
          have h0 : 0 ≤ C₀ * Λ ^ l / H := div_nonneg hL hHr.le
          calc ((H : ℝ)⁻¹) ^ 2 * (C₀ * Λ ^ l) ^ 2 = (C₀ * Λ ^ l / H) ^ 2 := by
                ring
            _ ≤ (C₀ / κ) ^ 2 := pow_le_pow_left₀ h0 h1 2
        have hsq : (Real.sqrt (2 * θ + 2 * ‖s‖ ^ 2)) ^ 2 = 2 * θ + 2 * ‖s‖ ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hA' : ∑ n ∈ Finset.range H', ∑ b ∈ Finset.range Q, ‖Φ n b‖ ^ 2 ≤
            C₀ * Λ ^ l * (2 * θ + 2 * ‖s‖ ^ 2) :=
          hΦ2.trans (mul_le_mul_of_nonneg_left hV hL)
        calc ((H : ℝ)⁻¹) ^ 2 *
              ‖∑ n ∈ Finset.range H', ∑ b ∈ Finset.range Q, Φ n b * conj (Gv n b)‖ ^ 2
            ≤ ((H : ℝ)⁻¹) ^ 2 * ((∑ n ∈ Finset.range H', ∑ b ∈ Finset.range Q, ‖Φ n b‖ ^ 2) *
                (∑ n ∈ Finset.range H', ∑ b ∈ Finset.range Q, ‖Gv n b‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hCS (by positivity)
          _ ≤ ((H : ℝ)⁻¹) ^ 2 * ((C₀ * Λ ^ l * (2 * θ + 2 * ‖s‖ ^ 2)) *
                (C₀ * Λ ^ l * gn ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul hA' hG2 hs2 ?_) (by positivity)
              exact mul_nonneg hL (by positivity)
          _ = ((H : ℝ)⁻¹) ^ 2 * (C₀ * Λ ^ l) ^ 2 * ((2 * θ + 2 * ‖s‖ ^ 2) * gn ^ 2) := by ring
          _ ≤ (C₀ / κ) ^ 2 * ((2 * θ + 2 * ‖s‖ ^ 2) * gn ^ 2) :=
              mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = (C₀ / κ * Real.sqrt (2 * θ + 2 * ‖s‖ ^ 2) * gn) ^ 2 := by
              rw [mul_pow, mul_pow, hsq]; ring
      have hR0 : 0 ≤ C₀ / κ * Real.sqrt (2 * θ + 2 * ‖s‖ ^ 2) * gn := by positivity
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR0 two_ne_zero).mp hY2
    calc ‖Z‖ = ‖Y + ((MH - Y) - (MH - Z))‖ := by congr 1; ring
      _ ≤ ‖Y‖ + ‖(MH - Y) - (MH - Z)‖ := norm_add_le _ _
      _ ≤ ‖Y‖ + (‖MH - Y‖ + ‖MH - Z‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ C₀ / κ * Real.sqrt (2 * θ + 2 * ‖s‖ ^ 2) * gn + θ := by linarith
  have hcont : Continuous fun θ : ℝ => C₀ / κ * Real.sqrt (2 * θ + 2 * ‖s‖ ^ 2) * gn + θ := by
    fun_prop
  have ht : Tendsto (fun θ : ℝ => C₀ / κ * Real.sqrt (2 * θ + 2 * ‖s‖ ^ 2) * gn + θ)
      (𝓝[>] 0) (𝓝 (C₀ / κ * Real.sqrt (2 * 0 + 2 * ‖s‖ ^ 2) * gn + 0)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      ‖Z‖ ≤ C₀ / κ * Real.sqrt (2 * θ + 2 * ‖s‖ ^ 2) * gn + θ :=
    eventually_nhdsWithin_of_forall fun θ hθ => key θ hθ
  have hlim := ge_of_tendsto ht hev
  have hsq : Real.sqrt (2 * 0 + 2 * ‖s‖ ^ 2) = Real.sqrt 2 * ‖s‖ := by
    rw [mul_zero, zero_add, Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
  rw [hsq, add_zero] at hlim
  calc ‖Z‖ ≤ C₀ / κ * (Real.sqrt 2 * ‖s‖) * gn := hlim
    _ = C₀ / κ * Real.sqrt 2 * ‖s‖ * gn := by ring

end

end GelfondSarnak.Morphic
