import GelfondSarnak.Morphic.ExpPhaseSplit

/-!
# The discarded mass tends to zero

Paper, Appendix E, proof of Lemma `d:exponential-phase`, first paragraph: "An edge to a smaller
exponential rate or a polynomial child therefore costs a tail of the convergent series
`∑_{k : L_k(a) > KRs} L_{k-1}(b)/L_k(a) = o(1)`. Equal-type children cannot be discarded by the
choice of `K`. For equal exponential rate but lower polynomial degree, discard only when
`L_k(a) > KRs` and `L_{k-1}(b) < Rs`. These conditions give `k = log_λ s + O_R(log log s)`, with
upper error `O_R(1)`, and the length ratio is `O(1/k)`. Their total is `O_R(log log s/log s)`.
There are finitely many edges."

Per edge `a → b` (parent level `i + 1`, child level `i`, `u_i = L_{i+1}(a)`, `v_i = L_i(b)`):
* `tail_window`: lower rate (including polynomial children), a tail of a convergent series;
* `log_window`: equal rate, lower degree, a window of `O(log i)` levels with ratio `O(1/i)`;
* equal type: empty for `K` above the limiting ratio;
* higher type: impossible (`v ≤ u`).
`discard_small` sums over the finitely many edges.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-- Two-sided bounds from a positive growth limit. -/
theorem GrowthLim.eventually_bounds {f : ℕ → ℝ} {d : ℕ} {lam κ : ℝ} (hlam : 0 < lam)
    (hκ : 0 < κ) (hf : GrowthLim f d lam κ) :
    ∀ᶠ i : ℕ in atTop, κ / 2 * ((i : ℝ) ^ d * lam ^ i) ≤ f i ∧
      f i ≤ 2 * κ * ((i : ℝ) ^ d * lam ^ i) := by
  have hf' : Tendsto (fun j : ℕ => f j / ((j : ℝ) ^ d * lam ^ j)) atTop (𝓝 κ) := hf
  filter_upwards [hf'.eventually (Ioo_mem_nhds (show κ / 2 < κ by linarith)
    (show κ < 2 * κ by linarith)), eventually_ge_atTop (1 : ℕ)] with i hi hi1
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hp : (0 : ℝ) < (i : ℝ) ^ d * lam ^ i := by positivity
  obtain ⟨h1, h2⟩ := hi
  rw [lt_div_iff₀ hp] at h1
  rw [div_lt_iff₀ hp] at h2
  constructor <;> linarith

/-- A nonnegative summable sequence has small sums over sets of large indices; a positive `u`
exceeding `T` forces large indices. -/
theorem tail_window {f u : ℕ → ℝ} (_hf0 : ∀ i, 0 ≤ f i) (hfs : Summable f) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ S : Finset ℕ, (∀ i ∈ S, T < u i) →
      ∑ i ∈ S, f i ≤ ε := by
  intro ε hε
  obtain ⟨s, hs⟩ := hfs.vanishing (Metric.ball_mem_nhds (0 : ℝ) hε)
  set M : ℕ := s.sup id + 1 with hM
  filter_upwards [eventually_ge_atTop (∑ i ∈ range M, |u i|)] with T hT S hS
  have hdisj : Disjoint S s := by
    rw [Finset.disjoint_left]
    intro i hiS his
    have hi : i < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) his)
    have h1 : u i ≤ ∑ i ∈ range M, |u i| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr hi))
    linarith [hS i hiS]
  have h := hs S hdisj
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h
  exact ((le_abs_self _).trans h.le)

/-- Equal rate, lower degree: the window of levels where the parent exceeds `T` and the child
does not has `O(log i)` levels, each of ratio `O(1/i)`. -/
theorem log_window {u v : ℕ → ℝ} {d d' : ℕ} {lam κu κv : ℝ} (hlam : 1 < lam) (hκu : 0 < κu)
    (hκv : 0 < κv) (hd : d' < d) (hu : GrowthLim u d lam κu) (hv : GrowthLim v d' lam κv) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ S : Finset ℕ, (∀ i ∈ S, T < u i ∧ v i < T) →
      ∑ i ∈ S, v i / u i ≤ ε := by
  intro ε hε
  have hlam0 : 0 < lam := by linarith
  have hloglam : 0 < Real.log lam := Real.log_pos hlam
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp ((hu.eventually_bounds hlam0 hκu).and
    ((hv.eventually_bounds hlam0 hκv).and (eventually_ge_atTop 1)))
  set C : ℝ := 4 * κv / κu with hC
  set D : ℝ := 4 * κu / κv with hD
  have hC0 : 0 < C := by positivity
  have hD0 : 0 < D := by positivity
  -- the bound function `g(m) = ((|log D| + d log m)/log λ + 1) C/m → 0`
  have hg : Tendsto (fun m : ℕ => ((|Real.log D| + d * Real.log m) / Real.log lam + 1) * C / m)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / m) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have h3 := ((h1.const_mul ((|Real.log D| / Real.log lam + 1) * C)).add
      (h2.const_mul (d / Real.log lam * C)))
    rw [mul_zero, mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    field_simp
    ring
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((hg.eventually (ge_mem_nhds hε)).and
    (eventually_ge_atTop i₀))
  filter_upwards [eventually_ge_atTop (∑ i ∈ range M₀, |u i|)] with T hT S hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe, Finset.sum_empty]
    exact hε.le
  set i₁ := S.min' hSne with hi₁
  have hi₁S : i₁ ∈ S := S.min'_mem hSne
  have hbig : ∀ i ∈ S, M₀ ≤ i := by
    intro i hi
    by_contra h
    push Not at h
    have h1 : u i ≤ ∑ i ∈ range M₀, |u i| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr h))
    linarith [(hS i hi).1]
  have hM₀i₁ := hbig i₁ hi₁S
  obtain ⟨hgi₁, hi₀M⟩ := hM₀ i₁ hM₀i₁
  have hi₁0 : (0 : ℝ) < i₁ := by exact_mod_cast (show 0 < i₁ by have := (hi₀ i₁ (by omega)).2.2; omega)
  -- the ratio bound
  have hratio : ∀ i ∈ S, v i / u i ≤ C / i₁ := by
    intro i hi
    have hii₁ : i₁ ≤ i := S.min'_le i hi
    obtain ⟨⟨hu1, _⟩, ⟨_, hv2⟩, hi1⟩ := hi₀ i (by omega)
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hp : (0 : ℝ) < lam ^ i := by positivity
    have hpu : 0 < (i : ℝ) ^ d * lam ^ i := by positivity
    have hupos : 0 < u i := lt_of_lt_of_le (by positivity) hu1
    rw [div_le_div_iff₀ hupos hi₁0]
    have hpow : (i : ℝ) ^ d' * i ≤ (i : ℝ) ^ d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by exact_mod_cast hi1) hd
    have hii : (i₁ : ℝ) ≤ i := by exact_mod_cast hii₁
    -- `v i · i₁ ≤ v i · i ≤ 2κv i^{d'+1} λ^i ≤ 2κv i^d λ^i = C (κu/2) i^d λ^i ≤ C u i`
    have hv0 : 0 ≤ v i := le_trans (by positivity) (hi₀ i (by omega)).2.1.1
    calc v i * i₁ ≤ v i * i := mul_le_mul_of_nonneg_left hii hv0
      _ ≤ 2 * κv * ((i : ℝ) ^ d' * lam ^ i) * i := mul_le_mul_of_nonneg_right hv2 hi0.le
      _ = 2 * κv * lam ^ i * ((i : ℝ) ^ d' * i) := by ring
      _ ≤ 2 * κv * lam ^ i * (i : ℝ) ^ d := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C * (κu / 2 * ((i : ℝ) ^ d * lam ^ i)) := by rw [hC]; field_simp; ring
      _ ≤ C * u i := mul_le_mul_of_nonneg_left hu1 hC0.le
  -- the window
  set x : ℝ := (Real.log D + d * Real.log i₁) / Real.log lam with hx
  have hwin : ∀ i ∈ S, ((i - i₁ : ℕ) : ℝ) < x := by
    intro i hi
    have hii₁ : i₁ ≤ i := S.min'_le i hi
    obtain ⟨_, ⟨hv1, _⟩, hi1⟩ := hi₀ i (by omega)
    obtain ⟨⟨_, hu2⟩, _, _⟩ := hi₀ i₁ (by omega)
    have hlt : v i < u i₁ := lt_trans (hS i hi).2 (hS i₁ hi₁S).1
    have hi0 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hpow1 : (1 : ℝ) ≤ (i : ℝ) ^ d' := one_le_pow₀ hi0
    have hlp : 0 < lam ^ i₁ := by positivity
    have hsplit : lam ^ i = lam ^ (i - i₁) * lam ^ i₁ := by rw [← pow_add, Nat.sub_add_cancel hii₁]
    have key : lam ^ (i - i₁) < D * (i₁ : ℝ) ^ d := by
      have h1 : κv / 2 * lam ^ i ≤ κv / 2 * ((i : ℝ) ^ d' * lam ^ i) := by
        have : lam ^ i ≤ (i : ℝ) ^ d' * lam ^ i := le_mul_of_one_le_left (by positivity) hpow1
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : κv / 2 * (lam ^ (i - i₁) * lam ^ i₁) < 2 * κu * ((i₁ : ℝ) ^ d * lam ^ i₁) := by
        rw [← hsplit]
        linarith
      have h3 : lam ^ (i - i₁) * (κv / 2 * lam ^ i₁) < D * (i₁ : ℝ) ^ d * (κv / 2 * lam ^ i₁) := by
        have : D * (i₁ : ℝ) ^ d * (κv / 2 * lam ^ i₁) = 2 * κu * ((i₁ : ℝ) ^ d * lam ^ i₁) := by
          rw [hD]; field_simp; ring
        rw [this]
        nlinarith
      exact lt_of_mul_lt_mul_right h3 (by positivity)
    have hlog := Real.log_lt_log (by positivity) key
    rw [Real.log_pow, Real.log_mul hD0.ne' (by positivity), Real.log_pow] at hlog
    rw [hx, lt_div_iff₀ hloglam]
    have : (((i - i₁ : ℕ) : ℕ) : ℝ) = ((i - i₁ : ℕ) : ℝ) := rfl
    linarith
  have hx0 : 0 ≤ x := by
    have := hwin i₁ hi₁S
    rw [Nat.sub_self, Nat.cast_zero] at this
    exact this.le
  have hsub : S ⊆ Finset.Ico i₁ (i₁ + ⌈x⌉₊) := by
    intro i hi
    have hii₁ : i₁ ≤ i := S.min'_le i hi
    have := Nat.lt_ceil.mpr (hwin i hi)
    rw [Finset.mem_Ico]
    omega
  have hcard : (S.card : ℝ) ≤ x + 1 := by
    have h1 : S.card ≤ ⌈x⌉₊ := by
      have := Finset.card_le_card hsub
      simpa using this
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    have h3 : (S.card : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast h1
    linarith
  calc ∑ i ∈ S, v i / u i ≤ ∑ i ∈ S, C / i₁ := Finset.sum_le_sum hratio
    _ = S.card * (C / i₁) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (x + 1) * (C / i₁) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ ((|Real.log D| + d * Real.log i₁) / Real.log lam + 1) * C / i₁ := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : Real.log D ≤ |Real.log D| := le_abs_self _
        rw [hx]
        gcongr
    _ ≤ ε := hgi₁

/-- A polynomial letter has growth rate at most one. -/
theorem lam_le_one_of_poly {f : ℕ → ℝ} {d : ℕ} {lam κ : ℝ} (hlam : 0 < lam) (hκ : 0 < κ)
    (hf : GrowthLim f d lam κ) {C : ℝ} {e : ℕ} (hC : ∀ k, f k ≤ C * ((k : ℝ) + 1) ^ e)
    (hf0 : ∀ k, 0 ≤ f k) : lam ≤ 1 := by
  by_contra hl
  push Not at hl
  have h0 := tendsto_div_lower (d := e) (d' := d) zero_lt_one (Or.inl hl)
  have h1 : Tendsto (fun j : ℕ => C * 2 ^ e * (((j : ℝ) ^ e * 1 ^ j) / ((j : ℝ) ^ d * lam ^ j)))
      atTop (𝓝 0) := by simpa using h0.const_mul (C * 2 ^ e)
  have h2 : κ ≤ 0 := by
    refine le_of_tendsto_of_tendsto hf h1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hp : 0 < (j : ℝ) ^ d * lam ^ j := by positivity
    rw [one_pow, mul_one, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hp.le
    refine (hC j).trans ?_
    have : ((j : ℝ) + 1) ^ e ≤ 2 ^ e * (j : ℝ) ^ e := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) e
    have hC0 : 0 ≤ C := by
      have := hC 0
      simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at this
      linarith [hf0 0]
    nlinarith
  linarith

/-- One edge `a → b` of the splitting: the discarded relative mass over all levels where the
parent exceeds `T` tends to zero as `T → ∞`. -/
theorem edge_small {u v : ℕ → ℝ} {d d' : ℕ} {lam lam' κu κv K : ℝ} (hlam : 1 < lam)
    (hlam' : 0 < lam') (hκu : 0 < κu) (hκv : 0 < κv) (hu : GrowthLim u d lam κu)
    (hv : GrowthLim v d' lam' κv) (hupos : ∀ i, 0 < u i) (hv0 : ∀ i, 0 ≤ v i)
    (hvu : ∀ i, v i ≤ u i) (hK : 1 ≤ K) (hKu : κu < K * κv) {P : Prop} (hP : P → lam' < lam) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ S : Finset ℕ, (∀ i ∈ S, T < u i ∧ (P ∨ v i < T / K)) →
      ∑ i ∈ S, v i / u i ≤ ε := by
  intro ε hε
  have hlam0 : 0 < lam := by linarith
  have hK0 : 0 < K := by linarith
  rcases lt_trichotomy lam' lam with hl | rfl | hl
  · -- lower rate: a tail of a convergent series
    have hsum : Summable fun i => v i / u i := by
      have hg : Summable fun i : ℕ => (i : ℝ) ^ d' * (lam' / lam) ^ i :=
        summable_pow_mul_geometric_of_norm_lt_one d' (by
          rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one hlam0]
          exact hl)
      refine summable_of_isBigO_nat hg (Asymptotics.IsBigO.of_bound (4 * κv / κu) ?_)
      filter_upwards [hu.eventually_bounds hlam0 hκu, hv.eventually_bounds hlam' hκv,
        eventually_ge_atTop 1] with i ⟨hu1, _⟩ ⟨_, hv2⟩ hi1
      have hi0 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      have hpd : (1 : ℝ) ≤ (i : ℝ) ^ d := one_le_pow₀ hi0
      have hp : 0 < lam ^ i := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hv0 i) (hupos i).le),
        abs_of_nonneg (by positivity), div_le_iff₀ (hupos i), div_pow]
      have hu' : κu / 2 * lam ^ i ≤ u i := le_trans (by
        have : lam ^ i ≤ (i : ℝ) ^ d * lam ^ i := le_mul_of_one_le_left hp.le hpd
        exact mul_le_mul_of_nonneg_left this (by positivity)) hu1
      calc v i ≤ 2 * κv * ((i : ℝ) ^ d' * lam' ^ i) := hv2
        _ = 4 * κv / κu * ((i : ℝ) ^ d' * (lam' ^ i / lam ^ i)) * (κu / 2 * lam ^ i) := by
            field_simp
            ring
        _ ≤ 4 * κv / κu * ((i : ℝ) ^ d' * (lam' ^ i / lam ^ i)) * u i :=
            mul_le_mul_of_nonneg_left hu' (by positivity)
    filter_upwards [tail_window (f := fun i => v i / u i) (u := u)
      (fun i => div_nonneg (hv0 i) (hupos i).le) hsum ε hε] with T hT S hS
    exact hT S fun i hi => (hS i hi).1
  · rcases lt_trichotomy d' d with hd | rfl | hd
    · -- equal rate, lower degree
      filter_upwards [log_window hlam hκu hκv hd hu hv ε hε, eventually_ge_atTop 0]
        with T hT hT0 S hS
      refine hT S fun i hi => ⟨(hS i hi).1, ?_⟩
      rcases (hS i hi).2 with hPi | hvi
      · exact absurd (hP hPi) (lt_irrefl _)
      · exact lt_of_lt_of_le hvi (div_le_self hT0 hK)
    · -- equal type: nothing is discarded
      set m : ℝ := (κu + K * κv) / 2 with hm
      have hm1 : κu < m := by rw [hm]; linarith
      have hm2 : m / K < κv := by rw [div_lt_iff₀ hK0, hm]; linarith
      have hu' : Tendsto (fun j : ℕ => u j / ((j : ℝ) ^ d' * lam' ^ j)) atTop (𝓝 κu) := hu
      have hv' : Tendsto (fun j : ℕ => v j / ((j : ℝ) ^ d' * lam' ^ j)) atTop (𝓝 κv) := hv
      obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp ((hu'.eventually (gt_mem_nhds hm1)).and
        ((hv'.eventually (lt_mem_nhds hm2)).and (eventually_ge_atTop (1 : ℕ))))
      filter_upwards [eventually_ge_atTop (∑ i ∈ range i₀, |u i|)] with T hT S hS
      have hSe : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨hTu, hdisc⟩ := hS i hi
        have hii₀ : i₀ ≤ i := by
          by_contra h
          push Not at h
          have h1 : u i ≤ ∑ i ∈ range i₀, |u i| := (le_abs_self _).trans
            (Finset.single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _)
              (Finset.mem_range.mpr h))
          linarith
        obtain ⟨h1, h2, h3⟩ := hi₀ i hii₀
        have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
        have hp : 0 < (i : ℝ) ^ d' * lam' ^ i := by positivity
        rw [div_lt_iff₀ hp] at h1
        rw [lt_div_iff₀ hp] at h2
        have huv : u i < K * v i := by
          have : m * ((i : ℝ) ^ d' * lam' ^ i) = K * (m / K * ((i : ℝ) ^ d' * lam' ^ i)) := by
            field_simp
          nlinarith
        rcases hdisc with hPi | hvi
        · exact absurd (hP hPi) (lt_irrefl _)
        · rw [lt_div_iff₀ hK0] at hvi
          nlinarith
      rw [hSe, Finset.sum_empty]
      exact hε.le
    · -- higher degree: impossible
      exfalso
      have h0 := hu.lower hlam0 (d' := d') (lam' := lam') (Or.inr ⟨rfl, hd⟩)
      have : κv ≤ 0 := le_of_tendsto_of_tendsto' hv h0 fun j =>
        div_le_div_of_nonneg_right (hvu j) (by positivity)
      linarith
  · -- higher rate: impossible
    exfalso
    have h0 := hu.lower hlam0 (d' := d') (Or.inl hl)
    have : κv ≤ 0 := le_of_tendsto_of_tendsto' hv h0 fun j =>
      div_le_div_of_nonneg_right (hvu j) (by positivity)
    linarith

namespace MorphicPresentation

variable {Q : MorphicPresentation}

/-- Paper, Appendix E, proof of Lemma `d:exponential-phase`: "The discarded relative length
tends to zero at fixed `R`." There is `K ≥ 1` (above all limiting parent/child ratios of equal
type) such that `∑_i ψ_T(i) → 0` as `T → ∞`, uniformly in the number of levels. -/
theorem discard_small (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      ∑ i ∈ range n, Q.discardMass T K i ≤ ε := by
  classical
  choose lam hlam d κ hκ hg using fun c => exists_growthLim hPF hne hcl c
  have hLpos : ∀ n c, (0 : ℝ) < Q.tileLength n c := fun n c => by
    have := one_le_tileLength hne n c
    exact_mod_cast (show 0 < Q.tileLength n c by omega)
  set K : ℝ := 1 + ∑ c, ∑ c', κ c * lam c / κ c' with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ ∑ c, ∑ c', κ c * lam c / κ c' := Finset.sum_nonneg fun c _ =>
      Finset.sum_nonneg fun c' _ => div_nonneg (mul_nonneg (hκ c).le (hlam c).le) (hκ c').le
    linarith
  have hKpair : ∀ c c', κ c * lam c < K * κ c' := by
    intro c c'
    have h1 : κ c * lam c / κ c' ≤ ∑ c', κ c * lam c / κ c' :=
      Finset.single_le_sum (f := fun c' => κ c * lam c / κ c') (fun c' _ =>
        div_nonneg (mul_nonneg (hκ c).le (hlam c).le) (hκ c').le) (Finset.mem_univ c')
    have h2 : ∑ c', κ c * lam c / κ c' ≤ ∑ c, ∑ c', κ c * lam c / κ c' :=
      Finset.single_le_sum (f := fun c => ∑ c', κ c * lam c / κ c') (fun c _ =>
        Finset.sum_nonneg fun c' _ => div_nonneg (mul_nonneg (hκ c).le (hlam c).le) (hκ c').le)
        (Finset.mem_univ c)
    have h3 : κ c * lam c / κ c' < K := by linarith
    rwa [div_lt_iff₀ (hκ c')] at h3
  refine ⟨K, hK1, fun ε hε => ?_⟩
  set E : ℝ := ∑ c, ∑ c', ((Q.subst c).count c' : ℝ) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set ε' : ℝ := ε / (E + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  -- one pair
  have hpair : ∀ c c', ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, ((Q.subst c).count c' : ℝ) *
      ∑ i ∈ range n, (if ¬ Q.IsPolyLetter c ∧ T < Q.tileLength (i + 1) c ∧
        (Q.IsPolyLetter c' ∨ (Q.tileLength i c' : ℝ) < T / K) then
        (Q.tileLength i c' : ℝ) / Q.tileLength (i + 1) c else 0) ≤
        ((Q.subst c).count c' : ℝ) * ε' := by
    intro c c'
    by_cases hc : Q.IsPolyLetter c
    · refine Eventually.of_forall fun T n => ?_
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.1 hc))]
      simp only [mul_zero]
      positivity
    by_cases hmem : c' ∈ Q.subst c
    swap
    · refine Eventually.of_forall fun T n => ?_
      rw [List.count_eq_zero.mpr hmem]
      simp
    have hlamc : 1 < lam c := by
      have h1 : 1 ≤ lam c := (hg c).one_le_lam (hlam c) fun j => by
        exact_mod_cast one_le_tileLength hne j c
      rcases h1.lt_or_eq with h | h
      · exact h
      · exfalso
        have h' := hg c
        rw [← h] at h'
        exact hc (isPolyLetter_of_growthLim_one h')
    have hu := (hg c).shift (hlam c)
    have hP : Q.IsPolyLetter c' → lam c' < lam c := by
      intro hp
      obtain ⟨C, e, hC⟩ := hp
      have := lam_le_one_of_poly (hlam c') (hκ c') (hg c') hC fun k => Nat.cast_nonneg _
      linarith
    have hedge := edge_small (u := fun i => (Q.tileLength (i + 1) c : ℝ))
      (v := fun i => (Q.tileLength i c' : ℝ)) hlamc (hlam c') (mul_pos (hκ c) (hlam c)) (hκ c')
      hu (hg c') (fun i => hLpos _ _) (fun i => Nat.cast_nonneg _)
      (fun i => by exact_mod_cast tileLength_le_of_mem hmem) hK1 (hKpair c c') hP ε' hε'0
    filter_upwards [hedge] with T hT n
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← Finset.sum_filter]
    refine hT _ fun i hi => ?_
    exact (Finset.mem_filter.mp hi).2.2
  filter_upwards [Filter.eventually_all.mpr fun c => Filter.eventually_all.mpr fun c' =>
    hpair c c'] with T hT n
  unfold discardMass
  rw [Finset.sum_comm]
  calc ∑ c, ∑ i ∈ range n, ∑ c', ((Q.subst c).count c' : ℝ) *
        (if ¬ Q.IsPolyLetter c ∧ T < Q.tileLength (i + 1) c ∧
          (Q.IsPolyLetter c' ∨ (Q.tileLength i c' : ℝ) < T / K) then
          (Q.tileLength i c' : ℝ) / Q.tileLength (i + 1) c else 0)
      = ∑ c, ∑ c', ((Q.subst c).count c' : ℝ) * ∑ i ∈ range n,
        (if ¬ Q.IsPolyLetter c ∧ T < Q.tileLength (i + 1) c ∧
          (Q.IsPolyLetter c' ∨ (Q.tileLength i c' : ℝ) < T / K) then
          (Q.tileLength i c' : ℝ) / Q.tileLength (i + 1) c else 0) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ c, ∑ c', ((Q.subst c).count c' : ℝ) * ε' :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => hT c c' n
    _ = E * ε' := by rw [hE, Finset.sum_mul]; simp_rw [Finset.sum_mul]
    _ ≤ ε := by
        rw [hε', mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith

end MorphicPresentation

end

end GelfondSarnak.Morphic
