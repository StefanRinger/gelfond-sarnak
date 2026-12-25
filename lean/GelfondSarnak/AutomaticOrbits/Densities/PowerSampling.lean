import GelfondSarnak.AutomaticOrbits.Densities.Sampling
import GelfondSarnak.AutomaticOrbits.Densities.PrimeCounting
import GelfondSarnak.AutomaticOrbits.NormalPositionsIrrational
import GelfondSarnak.Supplements.PowerCylinders

/-!
# Powers of integers and of primes are regular samplings

For `cor:adm-densities`. For `λ > 0` and nonintegral `c > 1` the sequences `⌊λ n ^ c⌋` (`n ≥ 1`)
and `⌊λ p_n ^ c⌋` are regular samplings of index `1 / c`. Equidistribution modulo `M` is
`b:power-phase-cylinders` (power case with a fixed modulus) on dyadic intervals; the growth of the
counting function is elementary for integers and is the prime number theorem for primes.

Both cases are treated together: the indices are the elements `n_0 < n_1 < …` of an infinite set
`{n : P n}` with regularly varying counting function.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits.Densities

open Classical Filter Topology Finset
open GelfondSarnak.Targets
open scoped BigOperators

/-- The value `⌊λ n_ℓ ^ c⌋`, where `n_0 < n_1 < …` are the elements of `{n : P n}`. -/
def powerValue (scale c : ℝ) (P : ℕ → Prop) (ℓ : ℕ) : ℕ :=
  ⌊scale * ((Nat.nth P ℓ : ℕ) : ℝ) ^ c⌋₊

/-- The least integer `n` with `λ n ^ c ≥ b`. -/
def powerCut (scale c : ℝ) (b : ℕ) : ℕ := ⌈((b : ℝ) / scale) ^ c⁻¹⌉₊

theorem floor_power_lt_iff {scale c : ℝ} (hs : 0 < scale) (hc : 0 < c) (n b : ℕ) :
    ⌊scale * (n : ℝ) ^ c⌋₊ < b ↔ n < powerCut scale c b := by
  unfold powerCut
  rw [Nat.floor_lt (by positivity), Nat.lt_ceil, mul_comm, ← lt_div_iff₀ hs,
    ← Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg n) (by positivity) hc]

theorem powerCut_mono {scale c : ℝ} (hs : 0 < scale) (hc : 0 < c) :
    Monotone (powerCut scale c) := by
  intro a b hab
  refine Nat.ceil_mono (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hs.le

theorem powerCut_tendsto {scale c : ℝ} (hs : 0 < scale) (hc : 0 < c) :
    Tendsto (powerCut scale c) atTop atTop := by
  refine tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (inv_pos.mpr hc)).comp ?_)
  exact tendsto_natCast_atTop_atTop.atTop_div_const hs

/-- Rounding up changes the ratio of two numbers `x ≤ z` by at most `1 / z`. -/
theorem abs_ceil_ratio_sub_le {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) (hz : 0 < z) :
    |(⌈x⌉₊ : ℝ) / ⌈z⌉₊ - x / z| ≤ 1 / z := by
  have h1 := Nat.le_ceil x
  have h2 := (Nat.ceil_lt_add_one hx).le
  have h3 := Nat.le_ceil z
  have h4 := (Nat.ceil_lt_add_one hz.le).le
  set a : ℝ := (⌈x⌉₊ : ℝ)
  set b : ℝ := (⌈z⌉₊ : ℝ)
  have hb : 0 < b := hz.trans_le h3
  rw [div_sub_div _ _ hb.ne' hz.ne', abs_div, abs_of_pos (mul_pos hb hz),
    div_le_div_iff₀ (mul_pos hb hz) hz, one_mul]
  refine mul_le_mul_of_nonneg_right ?_ hz.le
  rw [abs_le]
  constructor <;> nlinarith

theorem powerCut_regular {scale c : ℝ} (hs : 0 < scale) (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℕ in atTop, ∀ b ≤ Y,
      |(powerCut scale c b : ℝ) / powerCut scale c Y - ((b : ℝ) / Y) ^ c⁻¹| ≤ η := by
  have hlim : Tendsto (fun Y : ℕ => ((Y : ℝ) / scale) ^ c⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hc)).comp (tendsto_natCast_atTop_atTop.atTop_div_const hs)
  filter_upwards [hlim.eventually (eventually_ge_atTop (1 / η)), eventually_ge_atTop 1]
    with Y hY hY1 b hb
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hz : 0 < ((Y : ℝ) / scale) ^ c⁻¹ := Real.rpow_pos_of_pos (by positivity) _
  have hxz : ((b : ℝ) / scale) ^ c⁻¹ ≤ ((Y : ℝ) / scale) ^ c⁻¹ :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hb) hs.le) (by positivity)
  have h1 := abs_ceil_ratio_sub_le (by positivity : 0 ≤ ((b : ℝ) / scale) ^ c⁻¹) hxz hz
  have h2 : ((b : ℝ) / scale) ^ c⁻¹ / ((Y : ℝ) / scale) ^ c⁻¹ = ((b : ℝ) / Y) ^ c⁻¹ := by
    rw [← Real.div_rpow (by positivity) (by positivity), div_div_div_cancel_right₀ hs.ne']
  rw [h2] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ hη] at hY
  rw [div_le_iff₀ hz]
  linarith

/-! ### Sums over the elements of a set -/

/-- The sum over the elements below `X` of `{n : P n}` is the sum over the first `#{n < X : P n}`
elements. -/
theorem sum_filter_range_eq_sum_nth {P : ℕ → Prop} [DecidablePred P]
    (hinf : (Set.ofPred P).Infinite) (g : ℕ → ℝ) (X : ℕ) :
    ∑ n ∈ range X with P n, g n = ∑ ℓ ∈ range (Nat.count P X), g (Nat.nth P ℓ) := by
  refine sum_nbij' (Nat.count P) (Nat.nth P) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.mp hn
    exact mem_range.mpr (Nat.count_strict_mono h2 (mem_range.mp h1))
  · intro ℓ hℓ
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.lt_nth_iff_count_lt hinf).mp (mem_range.mp hℓ)),
      Nat.nth_mem_of_infinite hinf ℓ⟩
  · intro n hn
    exact Nat.nth_count (mem_filter.mp hn).2
  · intro ℓ _
    exact Nat.count_nth_of_infinite hinf ℓ
  · intro n hn
    rw [Nat.nth_count (mem_filter.mp hn).2]

/-- Means over the elements of a set, indexed by the elements or by their upper bound. -/
theorem mean_nth_tendsto_iff {P : ℕ → Prop} [DecidablePred P] (hinf : (Set.ofPred P).Infinite)
    (g : ℕ → ℝ) (d : ℝ) :
    Tendsto (fun N : ℕ => (∑ ℓ ∈ range N, g (Nat.nth P ℓ)) / (N : ℝ)) atTop (𝓝 d) ↔
      Tendsto (fun X : ℕ => (∑ n ∈ range X with P n, g n) / (Nat.count P X : ℝ)) atTop
        (𝓝 d) := by
  constructor
  · intro h
    have hcount : Tendsto (Nat.count P) atTop atTop := by
      refine tendsto_atTop.mpr fun b => (eventually_ge_atTop (Nat.nth P b)).mono fun N hN => ?_
      calc b = Nat.count P (Nat.nth P b) := (Nat.count_nth_of_infinite hinf b).symm
        _ ≤ Nat.count P N := Nat.count_monotone P hN
    refine (h.comp hcount).congr fun X => ?_
    simp only [Function.comp_apply]
    rw [sum_filter_range_eq_sum_nth hinf]
  · intro h
    refine (h.comp (Nat.nth_strictMono hinf).tendsto_atTop).congr fun N => ?_
    simp only [Function.comp_apply]
    rw [sum_filter_range_eq_sum_nth hinf, Nat.count_nth_of_infinite hinf]

/-! ### Dyadic recursion -/

/-- A bounded sequence with `a N ≤ (3 / 4) a (g N) + o(1)` and `g N → ∞` tends to zero. -/
theorem tendsto_zero_of_contraction {a : ℕ → ℝ} {g : ℕ → ℕ} (h0 : ∀ N, 0 ≤ a N)
    (h1 : ∀ N, a N ≤ 1) (hg : Tendsto g atTop atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, a N ≤ 3 / 4 * a (g N) + ε) :
    Tendsto a atTop (𝓝 0) := by
  have hiter : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∀ᶠ N in atTop, a N ≤ (3 / 4) ^ k + 4 * ε := by
    intro ε hε k
    induction k with
    | zero => exact Eventually.of_forall fun N => by have := h1 N; rw [pow_zero]; linarith
    | succ k ih =>
      filter_upwards [h ε hε, hg.eventually ih] with N h2 h3
      rw [pow_succ]
      linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
    (by norm_num : (3 / 4 : ℝ) < 1)
  filter_upwards [hiter (ε / 16) (by positivity) k] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 N)]
  linarith

/-- Regular samplings from powers. Let `n_0 < n_1 < …` be the elements of an infinite set whose
counting function `C` satisfies `C K / C N = K / N + o(1)` uniformly in `K ≤ N`. If
`⌊λ n ^ c⌋` is equidistributed modulo every `M` along the elements in `[N / 2, N)`, then
`⌊λ n_ℓ ^ c⌋` is a regular sampling of index `1 / c`. -/
theorem isRegularSampling_powerValue {scale c : ℝ} (hs : 0 < scale) (hc : 0 < c) {P : ℕ → Prop}
    [DecidablePred P] (hinf : (Set.ofPred P).Infinite)
    (hreg : ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∀ K ≤ N,
      |(Nat.count P K : ℝ) / Nat.count P N - (K : ℝ) / N| ≤ η)
    (hblock : ∀ M : ℕ, 0 < M → ∀ ρ < M, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      |((((Ico ((N + 1) / 2) N).filter P).filter
          fun n : ℕ => ⌊scale * (n : ℝ) ^ c⌋₊ % M = ρ).card : ℝ) -
        ((Ico ((N + 1) / 2) N).filter P).card / M| ≤ ε * Nat.count P N) :
    IsRegularSampling (powerValue scale c P) (fun b => Nat.count P (powerCut scale c b)) c⁻¹ where
  lt_iff ℓ b := by
    rw [Nat.lt_nth_iff_count_lt hinf, ← floor_power_lt_iff hs hc]
    rfl
  growth η hη := by
    filter_upwards [(powerCut_tendsto hs hc).eventually (hreg (η / 2) (by positivity)),
      powerCut_regular hs hc (η := η / 2) (by positivity)] with Y h1 h2 b hb
    have h3 := h1 _ (powerCut_mono hs hc hb)
    have h4 := h2 b hb
    calc _ = |((Nat.count P (powerCut scale c b) : ℝ) / Nat.count P (powerCut scale c Y) -
          (powerCut scale c b : ℝ) / powerCut scale c Y) +
          ((powerCut scale c b : ℝ) / powerCut scale c Y - ((b : ℝ) / Y) ^ c⁻¹)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add h3 h4
      _ = η := by ring
  equidistributed M hM ρ hρ := by
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hM0 : (0 : ℝ) < M := by linarith
    set R : ℕ → Prop := fun n => ⌊scale * (n : ℝ) ^ c⌋₊ % M = ρ with hR
    set S : ℕ → ℝ := fun N => ((((range N).filter P).filter R).card : ℝ) with hSdef
    set C : ℕ → ℝ := fun N => (Nat.count P N : ℝ) with hCdef
    have hCcard : ∀ N, C N = ((range N).filter P).card := fun N => by
      simp only [hCdef, Nat.count_eq_card_filter_range]
    have hC0 : ∀ N, 0 ≤ C N := fun N => Nat.cast_nonneg _
    have hS0 : ∀ N, 0 ≤ S N := fun N => Nat.cast_nonneg _
    have hSC : ∀ N, S N ≤ C N := fun N => by
      rw [hCcard]
      simp only [hSdef]
      exact_mod_cast card_le_card (filter_subset _ _)
    set a : ℕ → ℝ := fun N => |S N - C N / M| / C N with hadef
    have ha0 : ∀ N, 0 ≤ a N := fun N => div_nonneg (abs_nonneg _) (hC0 N)
    have ha1 : ∀ N, a N ≤ 1 := by
      intro N
      refine div_le_one_of_le₀ ?_ (hC0 N)
      have h1 : C N / M ≤ C N := div_le_self (hC0 N) hMr
      have h2 : 0 ≤ C N / M := div_nonneg (hC0 N) hM0.le
      rw [abs_le]
      constructor <;> linarith [hS0 N, hSC N]
    have hhalf : Tendsto (fun N : ℕ => (N + 1) / 2) atTop atTop :=
      tendsto_atTop.mpr fun b => (eventually_ge_atTop (2 * b)).mono fun N hN => by omega
    have hCtop : Tendsto (fun N => Nat.count P N) atTop atTop := by
      refine tendsto_atTop.mpr fun b => (eventually_ge_atTop (Nat.nth P b)).mono fun N hN => ?_
      calc b = Nat.count P (Nat.nth P b) := (Nat.count_nth_of_infinite hinf b).symm
        _ ≤ Nat.count P N := Nat.count_monotone P hN
    have hazero : Tendsto a atTop (𝓝 0) := by
      refine tendsto_zero_of_contraction ha0 ha1 hhalf fun ε hε => ?_
      filter_upwards [hblock M hM ρ hρ ε hε, hreg (1 / 8) (by norm_num), eventually_ge_atTop 4,
        hCtop.eventually (eventually_ge_atTop 1),
        (hCtop.comp hhalf).eventually (eventually_ge_atTop 1)] with N h1 h2 hN h3 h4
      set H := (N + 1) / 2 with hH
      have hHN : H ≤ N := by omega
      have hCN : 0 < C N := by simp only [hCdef]; exact_mod_cast h3
      have hCH : 0 < C H := by simp only [hCdef]; exact_mod_cast h4
      have hratio : C H / C N ≤ 3 / 4 := by
        have h5 := (abs_le.mp (h2 H hHN)).2
        have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
        have h6 : (H : ℝ) / N ≤ 5 / 8 := by
          rw [div_le_iff₀ (by linarith)]
          have h7 : 2 * H ≤ N + 1 := by omega
          have h8 : 2 * (H : ℝ) ≤ N + 1 := by exact_mod_cast h7
          linarith
        simp only [hCdef]
        linarith
      have hsplitP : (range N).filter P = (range H).filter P ∪ (Ico H N).filter P := by
        rw [← filter_union, range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le H) hHN]
      have hdisj : Disjoint ((range H).filter P) ((Ico H N).filter P) := by
        refine disjoint_filter_filter ?_
        rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive 0 H N
      have hCsplit : C N = C H + ((Ico H N).filter P).card := by
        rw [hCcard, hCcard, hsplitP, card_union_of_disjoint hdisj]; push_cast; rfl
      have hSsplit : S N = S H + (((Ico H N).filter P).filter R).card := by
        simp only [hSdef]
        rw [hsplitP, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
        push_cast; rfl
      have h9 : |S N - C N / M| ≤ |S H - C H / M| + ε * C N := by
        have h10 : S N - C N / M = (S H - C H / M) +
            ((((Ico H N).filter P).filter R).card - (((Ico H N).filter P).card : ℝ) / M) := by
          rw [hCsplit, hSsplit]; ring
        rw [h10]
        exact (abs_add_le _ _).trans (add_le_add le_rfl h1)
      have h11 : |S H - C H / M| = a H * C H := by
        simp only [hadef]; rw [div_mul_cancel₀ _ hCH.ne']
      change |S N - C N / M| / C N ≤ 3 / 4 * a H + ε
      rw [div_le_iff₀ hCN]
      rw [h11] at h9
      rw [div_le_iff₀ hCN] at hratio
      have h12 := mul_le_mul_of_nonneg_left hratio (ha0 H)
      linarith
    -- pass from all integers to the elements of the set
    have hnthTop : Tendsto (Nat.nth P) atTop atTop := (Nat.nth_strictMono hinf).tendsto_atTop
    have hcard : ∀ N, (((range N).filter fun ℓ => powerValue scale c P ℓ % M = ρ).card : ℝ) =
        S (Nat.nth P N) := by
      intro N
      have h1 := sum_filter_range_eq_sum_nth hinf (fun n => if R n then (1 : ℝ) else 0)
        (Nat.nth P N)
      rw [Nat.count_nth_of_infinite hinf, sum_boole, sum_boole] at h1
      exact h1.symm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (hazero.comp hnthTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hCN : C (Nat.nth P N) = N := by
      simp only [hCdef, Nat.count_nth_of_infinite hinf]
    simp only [Function.comp_apply, hadef]
    rw [hcard N, hCN, Real.norm_eq_abs, show S (Nat.nth P N) / (N : ℝ) - 1 / M =
      (S (Nat.nth P N) - N / M) / N by field_simp, abs_div, abs_of_pos hNr]

/-! ### Integers and primes -/

/-- `b:power-phase-cylinders` for one residue class and the elements of `[N / 2, N)`. -/
theorem power_residue_block {scale c : ℝ} (hs : 0 < scale) (hc : 1 < c)
    (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) {M : ℕ} (hM : 0 < M) {ρ : ℕ} (hρ : ρ < M) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |(((Ico ((N + 1) / 2) N).filter
          fun n : ℕ => ⌊scale * (n : ℝ) ^ c⌋₊ % M = ρ).card : ℝ) -
        ((Ico ((N + 1) / 2) N).card : ℝ) / M| ≤ ε * (N / 2) ∧
      |((((Ico ((N + 1) / 2) N).filter Nat.Prime).filter
          fun n : ℕ => ⌊scale * (n : ℝ) ^ c⌋₊ % M = ρ).card : ℝ) -
        ((Ico ((N + 1) / 2) N).filter Nat.Prime).card / M| ≤
          ε * (N / 2) / Real.log (N / 2) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨X₀, hX₀⟩ := Supplements.powerResidueArcsStatement_holds scale c hs hc hnot 0 M hM ε hε
  have hhalf : Tendsto (fun N : ℕ => (N : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  filter_upwards [hhalf.eventually (eventually_ge_atTop X₀)] with N hN
  let I : Arithmetic.SummationInterval ((N : ℝ) / 2) :=
    { indices := Ico ((N + 1) / 2) N
      orderConnected := by rw [coe_Ico]; exact Set.ordConnected_Ico
      lower := by
        intro n hn
        have h1 : N ≤ 2 * n := by have := (mem_Ico.mp hn).1; omega
        have h2 : (N : ℝ) ≤ 2 * n := by exact_mod_cast h1
        linarith
      upper := by
        intro n hn
        have h2 : (n : ℝ) < N := by exact_mod_cast (mem_Ico.mp hn).2
        linarith }
  set A : ArcSet := (CircleArc.mk ((ρ : ℝ) / M) (1 / M) (by positivity)
    (by rw [div_le_one hMr]; exact_mod_cast hM)).asArcSet with hA
  have hAlen : A.length = 1 / M := rfl
  have hmem : ∀ n : ℕ, (((AdmissibleInput.power scale c hs hc hnot).eval
      ((n : ℝ) + 0) / (M : ℝ) : ℝ) : UnitAddCircle) ∈ A.carrier ↔
      ⌊scale * (n : ℝ) ^ c⌋₊ % M = ρ := by
    intro n
    rw [hA]
    simp only [CircleArc.asArcSet, CircleArc.coe_mem_toSet_iff]
    rw [normal_arc_contains_iff M hM ρ, add_zero]
    have h1 : (AdmissibleInput.power scale c hs hc hnot).eval (n : ℝ) = scale * (n : ℝ) ^ c := rfl
    have h2 : 0 ≤ scale * (n : ℝ) ^ c := by positivity
    rw [h1, ← Int.natCast_floor_eq_floor h2, Int.cast_natCast, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq, Nat.mod_eq_of_lt hρ]
  obtain ⟨hint, hprime⟩ := hX₀ _ hN I A
  have hcount : ∀ T : Finset ℕ, Supplements.arcCount T (fun n => (AdmissibleInput.power scale c hs hc
      hnot).eval ((n : ℝ) + 0) / (M : ℝ)) A =
      (T.filter fun n : ℕ => ⌊scale * (n : ℝ) ^ c⌋₊ % M = ρ).card := by
    intro T
    unfold Supplements.arcCount
    congr 1
    exact filter_congr fun n _ => hmem n
  rw [hcount, hAlen, one_div_mul_eq_div] at hint hprime
  exact ⟨hint, hprime⟩

theorem positive_infinite : (Set.ofPred fun n : ℕ => 0 < n).Infinite :=
  Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => by
    have h1 : B + 1 ≤ B := hB (Nat.succ_pos B)
    omega

theorem count_positive (N : ℕ) : Nat.count (fun n : ℕ => 0 < n) (N + 1) = N := by
  induction N with
  | zero => simp [Nat.count_succ]
  | succ N ih => rw [Nat.count_succ, ih]; simp

theorem nth_positive (ℓ : ℕ) : Nat.nth (fun n : ℕ => 0 < n) ℓ = ℓ + 1 := by
  have h := Nat.nth_count (p := fun n : ℕ => 0 < n) (Nat.succ_pos ℓ)
  rwa [Nat.succ_eq_add_one, count_positive] at h

/-- The sequence `⌊λ n ^ c⌋`, `n ≥ 1`, is a regular sampling of index `1 / c`. -/
theorem integer_powers_regular {scale c : ℝ} (hs : 0 < scale) (hc : 1 < c)
    (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) :
    IsRegularSampling (powerValue scale c fun n => 0 < n)
      (fun b => Nat.count (fun n => 0 < n) (powerCut scale c b)) c⁻¹ := by
  have hcount : ∀ N, 1 ≤ N → Nat.count (fun n : ℕ => 0 < n) N = N - 1 := by
    intro N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [count_positive]; rfl
  refine isRegularSampling_powerValue hs (by linarith) positive_infinite ?_ ?_
  · intro η hη
    have hlim : Tendsto (fun N : ℕ => 1 / ((N : ℝ) - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      exact h1.inv_tendsto_atTop.congr fun N => by simp
    filter_upwards [hlim.eventually (ge_mem_nhds hη), eventually_ge_atTop 2] with N hN hN2 K hK
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    rw [hcount N (by omega), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    refine le_trans ?_ hN
    rcases Nat.eq_zero_or_pos K with rfl | hK0
    · simpa using hN1.le
    · have hKr : (K : ℝ) ≤ N := by exact_mod_cast hK
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
      rw [hcount K hK0, Nat.cast_sub hK0, Nat.cast_one, show ((K : ℝ) - 1) / (N - 1) - K / N =
        -((N - K) / N * (1 / (N - 1))) by field_simp; ring, abs_neg, abs_of_nonneg (by
          apply mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity))]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one (by linarith)]
      linarith
  · intro M hM ρ hρ ε hε
    filter_upwards [power_residue_block hs hc hnot hM hρ hε, eventually_ge_atTop 2] with N h1 hN
    have hall : (Ico ((N + 1) / 2) N).filter (fun n => 0 < n) = Ico ((N + 1) / 2) N :=
      filter_true_of_mem fun n hn => by have := (mem_Ico.mp hn).1; omega
    rw [hall, hcount N (by omega), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    refine h1.1.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith

/-- The sequence `⌊λ p_ℓ ^ c⌋`, where `p_ℓ` runs through the primes, is a regular sampling of
index `1 / c`. -/
theorem prime_powers_regular {scale c : ℝ} (hs : 0 < scale) (hc : 1 < c)
    (hnot : ∀ z : ℤ, c ≠ (z : ℝ)) :
    IsRegularSampling (powerValue scale c Nat.Prime)
      (fun b => Nat.count Nat.Prime (powerCut scale c b)) c⁻¹ := by
  refine isRegularSampling_powerValue hs (by linarith) Nat.infinite_setOfPred_prime
    (fun η hη => count_prime_regular hη) ?_
  intro M hM ρ hρ ε hε
  filter_upwards [power_residue_block hs hc hnot hM hρ (ε := ε / 4) (by positivity),
    half_div_log_le_count_prime] with N h1 h2
  refine h1.2.trans ?_
  calc ε / 4 * ((N : ℝ) / 2) / Real.log (N / 2) = ε / 4 * ((N : ℝ) / 2 / Real.log (N / 2)) := by
        ring
    _ ≤ ε / 4 * (4 * Nat.count Nat.Prime N) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ε * Nat.count Nat.Prime N := by ring

end GelfondSarnak.AutomaticOrbits.Densities
