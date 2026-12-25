import GelfondSarnak.Morphic.Master

/-!
# `d:moving-windows` from `d:block`

"From a failure choose `H → ∞` and then `N ≥ H²` along a violating sequence. Discard the
last `H` starts at cost `O(C‖F‖_∞ H/N)`. Group the other starts modulo `H`. The normalized
total is the average, over those `H` classes, of the sums of their unnormalized block
suprema divided by `N`. A maximizing class consists of disjoint windows and at most two end
gaps. Adding the gaps gives a partition into `O(N/H + 1) = o(N)` intervals, contradicting
Theorem d:block."
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology
open scoped BigOperators

variable {P : MorphicPresentation}

/-- The window sum `∑_{j<H} b_N(n+j) F(T^{Dj} y)`. -/
def windowSum (P : MorphicPresentation) (D : ℕ) (F : C(P.OrbitClosure, ℂ)) (b : ℕ → ℕ → ℂ)
    (N H : ℕ) (y : P.OrbitClosure) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range H, b N (n + j) * F (P.orbitShift^[D * j] y)

/-- The normalized total `N⁻¹ ∑_{n ≤ N} |H⁻¹ ∑_{j<H} b_N(n+j) F(T^{Dj} x_n)|`, the point
`x_n` chosen separately for every start `n`. -/
def windowAverage (P : MorphicPresentation) (D : ℕ) (F : C(P.OrbitClosure, ℂ))
    (b : ℕ → ℕ → ℂ) (N H : ℕ) (x : ℕ → P.OrbitClosure) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖(H : ℂ)⁻¹ * windowSum P D F b N H (x n) n‖

/-- Paper: d:moving-windows (Corollary "Moving windows"):
`lim_{H→∞} limsup_{N→∞} N⁻¹ ∑_{n ≤ N} sup_x |H⁻¹ ∑_{j<H} b_N(n+j) F(T^{Dj} x)| = 0`.
The supremum over `x` at each start is expressed by an arbitrary choice of one point per
start, uniformly in the choice. -/
def MovingWindows (P : MorphicPresentation) (D : ℕ) (F : C(P.OrbitClosure, ℂ))
    (b : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ᶠ N : ℕ in atTop,
    ∀ x : ℕ → P.OrbitClosure, windowAverage P D F b N H x ≤ ε

/-! ### Residue-class partitions -/

/-- The starts of the partition of `[1,N]` into the windows `[n, n+H)` with `n ≡ ρ (mod H)`
and the two end gaps. -/
def classStarts (N H ρ : ℕ) : Finset ℕ :=
  insert 1 ((Finset.Icc 1 N).filter (fun n => n % H = ρ)) ∩ Finset.Icc 1 N

theorem classStarts_partition (N H ρ : ℕ) : IsIntervalPartitionStarts (classStarts N H ρ) N :=
  ⟨Finset.inter_subset_right, fun hN =>
    Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩⟩

theorem card_filter_mod_le (N H ρ : ℕ) (hH : 1 ≤ H) :
    ((Finset.Icc 1 N).filter (fun n => n % H = ρ)).card ≤ N / H + 1 := by
  have h := Finset.card_le_card_of_injOn (fun n => n / H)
    (s := (Finset.Icc 1 N).filter (fun n => n % H = ρ))
    (t := Finset.range (N / H + 1)) (fun n hn => by
      have hn' := (Finset.mem_filter.mp hn).1
      simp only [Finset.coe_range, Set.mem_Iio]
      have := Nat.div_le_div_right (c := H) (Finset.mem_Icc.mp hn').2
      omega) (fun n hn m hm hnm => by
      have h1 := (Finset.mem_filter.mp hn).2
      have h2 := (Finset.mem_filter.mp hm).2
      have e1 := Nat.div_add_mod n H
      have e2 := Nat.div_add_mod m H
      simp only at hnm
      rw [hnm, h1] at e1
      rw [h2] at e2
      omega)
  simpa using h

theorem card_classStarts_le (N H ρ : ℕ) (hH : 1 ≤ H) :
    (classStarts N H ρ).card ≤ N / H + 2 := by
  calc (classStarts N H ρ).card
      ≤ (insert 1 ((Finset.Icc 1 N).filter (fun n => n % H = ρ))).card :=
        Finset.card_le_card Finset.inter_subset_left
    _ ≤ ((Finset.Icc 1 N).filter (fun n => n % H = ρ)).card + 1 := Finset.card_insert_le _ _
    _ ≤ N / H + 2 := by have := card_filter_mod_le N H ρ hH; omega

/-- Inside the class, the next start after `a` is `a + H`. -/
theorem nextStart_classStarts {N H ρ a : ℕ} (hH : 1 ≤ H) (ha : 1 ≤ a) (haρ : a % H = ρ)
    (haN : a + H ≤ N) : nextStart (classStarts N H ρ) N a = a + H := by
  have hmem : a + H ∈ (classStarts N H ρ).filter (fun s => a < s) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem ?_, ?_⟩, by omega⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, haN⟩, ?_⟩
      rw [Nat.add_mod_right, haρ]
    · exact Finset.mem_Icc.mpr ⟨by omega, haN⟩
  have hne : ((classStarts N H ρ).filter (fun s => a < s)).Nonempty := ⟨_, hmem⟩
  unfold nextStart
  split_ifs with h'
  refine le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ fun y hy => ?_)
  obtain ⟨hyS, hay⟩ := Finset.mem_filter.mp hy
  obtain ⟨hyI, -⟩ := Finset.mem_inter.mp hyS
  rcases Finset.mem_insert.mp hyI with rfl | hyc
  · omega
  · have hyρ := (Finset.mem_filter.mp hyc).2
    by_contra hlt
    push Not at hlt
    have hmod : a % H = y % H := by rw [haρ, hyρ]
    have hdvd : H ∣ y - a := (Nat.modEq_iff_dvd' hay.le).mp hmod
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

/-- The block sum of a class window is the window sum. -/
theorem blockSum_classStarts (D : ℕ) (F : C(P.OrbitClosure, ℂ)) (b : ℕ → ℕ → ℂ)
    {N H ρ a : ℕ} (hH : 1 ≤ H) (ha : 1 ≤ a) (haρ : a % H = ρ) (haN : a + H ≤ N)
    (y : P.OrbitClosure) :
    ∑ n ∈ block (classStarts N H ρ) N a, b N n * F (P.orbitShift^[D * (n - a)] y) =
      windowSum P D F b N H y a := by
  rw [block, nextStart_classStarts hH ha haρ haN, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left, windowSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_sub_cancel_left]

theorem norm_windowSum_le {D : ℕ} {F : C(P.OrbitClosure, ℂ)} {b : ℕ → ℕ → ℂ} {C : ℝ}
    (hb : ∀ N n, ‖b N n‖ ≤ C) (N H : ℕ) (y : P.OrbitClosure) (n : ℕ) :
    ‖windowSum P D F b N H y n‖ ≤ H * (C * ‖F‖) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 0)
  unfold windowSum
  calc ‖∑ j ∈ Finset.range H, b N (n + j) * F (P.orbitShift^[D * j] y)‖
      ≤ ∑ j ∈ Finset.range H, ‖b N (n + j) * F (P.orbitShift^[D * j] y)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range H, C * ‖F‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hb _ _) (F.norm_coe_le_norm _) (norm_nonneg _) hC
    _ = H * (C * ‖F‖) := by simp

/-- The core estimate: along `H_N → ∞` with `H_N² ≤ N`, the normalized window totals tend
to zero, for every choice of points. Group the starts modulo `H_N`, keep a maximizing class
and apply d:block to the class partition. -/
theorem tendsto_windowAverage_of_block {D : ℕ} {F : C(P.OrbitClosure, ℂ)} {b : ℕ → ℕ → ℂ}
    (hblock : BlockOrthogonality P D F b) {C : ℝ} (hb : ∀ N n, ‖b N n‖ ≤ C)
    (Hs : ℕ → ℕ) (hHs1 : ∀ N, 1 ≤ Hs N) (hHs : Tendsto Hs atTop atTop)
    (hHsN : ∀ᶠ N in atTop, Hs N ^ 2 ≤ N) (xs : ℕ → ℕ → P.OrbitClosure) :
    Tendsto (fun N => windowAverage P D F b N (Hs N) (xs N)) atTop (𝓝 0) := by
  classical
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 0)
  set W : ℕ → ℕ → ℝ := fun N n => ‖windowSum P D F b N (Hs N) (xs N n) n‖ with hW
  set good : ℕ → Finset ℕ := fun N => (Finset.Icc 1 N).filter (fun n => n + Hs N ≤ N)
    with hgood
  set Scl : ℕ → ℕ → ℝ := fun N ρ =>
    ∑ n ∈ (good N).filter (fun n => n % Hs N = ρ), W N n with hScl
  have hmax : ∀ N, ∃ ρ ∈ Finset.range (Hs N), ∀ ρ' ∈ Finset.range (Hs N),
      Scl N ρ' ≤ Scl N ρ := fun N =>
    Finset.exists_max_image _ _ (Finset.nonempty_range_iff.mpr (by have := hHs1 N; omega))
  choose ρs hρs hρmax using hmax
  set starts : ℕ → Finset ℕ := fun N => classStarts N (Hs N) (ρs N) with hstarts
  have hpart : ∀ N, IsIntervalPartitionStarts (starts N) N := fun N =>
    classStarts_partition _ _ _
  have hHinf : Tendsto (fun N => (Hs N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hHs
  have hcard : Tendsto (fun N => ((starts N).card : ℝ) / N) atTop (𝓝 0) := by
    have hle : ∀ N, 1 ≤ N → ((starts N).card : ℝ) / N ≤ (Hs N : ℝ)⁻¹ + 2 / N := by
      intro N hN
      have h1 := card_classStarts_le N (Hs N) (ρs N) (hHs1 N)
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hHpos : (0 : ℝ) < Hs N := by exact_mod_cast hHs1 N
      have h2 : ((N / Hs N : ℕ) : ℝ) ≤ (N : ℝ) / Hs N := Nat.cast_div_le
      have h3 : ((starts N).card : ℝ) ≤ (N : ℝ) / Hs N + 2 := by
        have : ((starts N).card : ℝ) ≤ ((N / Hs N : ℕ) : ℝ) + 2 := by exact_mod_cast h1
        linarith
      calc ((starts N).card : ℝ) / N ≤ ((N : ℝ) / Hs N + 2) / N := by gcongr
        _ = (Hs N : ℝ)⁻¹ + 2 / N := by field_simp
    have hlim : Tendsto (fun N : ℕ => (Hs N : ℝ)⁻¹ + 2 / N) atTop (𝓝 0) := by
      have a1 := tendsto_inv_atTop_zero.comp hHinf
      have a2 := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
      simpa using a1.add a2
    exact squeeze_zero' (Eventually.of_forall fun N => by positivity)
      ((eventually_ge_atTop 1).mono fun N hN => hle N hN) hlim
  -- the estimate at a fixed accuracy
  have hev : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ N in atTop,
      windowAverage P D F b N (Hs N) (xs N) ≤ 2 * ε' := by
    intro ε' hε'
    have hB := hblock starts hpart hcard ε' hε'
    have hH : ∀ᶠ N in atTop, C * ‖F‖ ≤ ε' * Hs N := by
      filter_upwards [hHinf.eventually_ge_atTop (C * ‖F‖ / ε')] with N hN
      have := (div_le_iff₀ hε').mp hN
      linarith
    filter_upwards [hB, hHsN, hH, eventually_ge_atTop 1] with N hBN hHN hHH hN1
    have hH1 := hHs1 N
    set H := Hs N with hHdef
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
    -- the maximizing class is bounded by d:block
    have hcls : Scl N (ρs N) ≤ ε' * N := by
      have hsub : (good N).filter (fun n => n % H = ρs N) ⊆ starts N := by
        intro a ha
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
        obtain ⟨ha3, -⟩ := Finset.mem_filter.mp ha1
        refine Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨ha3, ha2⟩), ha3⟩
      calc Scl N (ρs N)
          = ∑ a ∈ (good N).filter (fun n => n % H = ρs N),
              ‖∑ n ∈ block (starts N) N a, b N n * F (P.orbitShift^[D * (n - a)] (xs N a))‖ := by
            refine Finset.sum_congr rfl fun a ha => ?_
            obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
            obtain ⟨ha3, ha4⟩ := Finset.mem_filter.mp ha1
            rw [hstarts, blockSum_classStarts D F b hH1 (Finset.mem_Icc.mp ha3).1 ha2 ha4]
        _ ≤ ∑ a ∈ starts N,
              ‖∑ n ∈ block (starts N) N a, b N n * F (P.orbitShift^[D * (n - a)] (xs N a))‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
        _ ≤ ε' * N := hBN (xs N)
    -- all classes, and the discarded last starts
    have hkey : (H : ℝ) * (C * ‖F‖) ≤ ε' * N := by
      have hHN' : ((H : ℝ)) ^ 2 ≤ N := by exact_mod_cast hHN
      calc (H : ℝ) * (C * ‖F‖) ≤ H * (ε' * H) := by gcongr
        _ = ε' * (H : ℝ) ^ 2 := by ring
        _ ≤ ε' * N := by gcongr
    have htot : ∑ n ∈ Finset.Icc 1 N, W N n ≤ 2 * ε' * N * H := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => n + H ≤ N)]
      have h1 : ∑ n ∈ good N, W N n = ∑ ρ ∈ Finset.range H, Scl N ρ :=
        (Finset.sum_fiberwise_of_maps_to (s := good N) (g := fun n => n % H)
          (fun n _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) (W N)).symm
      have h2 : ∑ ρ ∈ Finset.range H, Scl N ρ ≤ H * Scl N (ρs N) := by
        calc ∑ ρ ∈ Finset.range H, Scl N ρ ≤ ∑ ρ ∈ Finset.range H, Scl N (ρs N) :=
              Finset.sum_le_sum fun ρ hρ => hρmax N ρ hρ
          _ = H * Scl N (ρs N) := by simp
      have hcardbad : ((Finset.Icc 1 N).filter (fun n => ¬ n + H ≤ N)).card ≤ H := by
        have hsub : (Finset.Icc 1 N).filter (fun n => ¬ n + H ≤ N) ⊆ Finset.Ioc (N - H) N := by
          intro n hn
          obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
          have := Finset.mem_Icc.mp hn1
          exact Finset.mem_Ioc.mpr ⟨by omega, this.2⟩
        calc _ ≤ (Finset.Ioc (N - H) N).card := Finset.card_le_card hsub
          _ = N - (N - H) := Nat.card_Ioc _ _
          _ ≤ H := by omega
      have h3 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n + H ≤ N), W N n ≤
          H * (H * (C * ‖F‖)) := by
        calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n + H ≤ N), W N n
            ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n + H ≤ N), (H : ℝ) * (C * ‖F‖) :=
              Finset.sum_le_sum fun n _ => norm_windowSum_le hb _ _ _ _
          _ = (((Finset.Icc 1 N).filter (fun n => ¬ n + H ≤ N)).card : ℝ) *
                ((H : ℝ) * (C * ‖F‖)) := by simp
          _ ≤ H * (H * (C * ‖F‖)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcardbad) (by positivity)
      have hgoodeq : (Finset.Icc 1 N).filter (fun n => n + H ≤ N) = good N := rfl
      rw [hgoodeq, h1]
      have hH0 : (0 : ℝ) ≤ H := hHpos.le
      nlinarith [mul_le_mul_of_nonneg_left hcls hH0, mul_le_mul_of_nonneg_left hkey hH0]
    -- the normalized total
    have havg : windowAverage P D F b N H (xs N) = (N : ℝ)⁻¹ * ((H : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, W N n) := by
      unfold windowAverage
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast]
    rw [havg]
    calc (N : ℝ)⁻¹ * ((H : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, W N n)
        ≤ (N : ℝ)⁻¹ * ((H : ℝ)⁻¹ * (2 * ε' * N * H)) := by gcongr
      _ = 2 * ε' := by field_simp
  -- conclusion
  have hnn : ∀ N, 0 ≤ windowAverage P D F b N (Hs N) (xs N) := fun N =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun N => lt_of_lt_of_le ha (hnn N),
    fun a ha => ?_⟩
  filter_upwards [hev (a / 4) (by positivity)] with N hN
  linarith

/-- Paper: d:moving-windows, proved from d:block (`BlockOrthogonality`) for bounded
weights, by a diagonal sequence of violations with `H → ∞` and `N ≥ H²`. -/
theorem movingWindows_of_block {D : ℕ} {F : C(P.OrbitClosure, ℂ)} {b : ℕ → ℕ → ℂ}
    (hblock : BlockOrthogonality P D F b) {C : ℝ} (hb : ∀ N n, ‖b N n‖ ≤ C) :
    MovingWindows P D F b := by
  classical
  by_contra hfail
  unfold MovingWindows at hfail
  push Not at hfail
  obtain ⟨ε, hε, hH⟩ := hfail
  choose Hf hHf hfreq using hH
  have hfreq' : ∀ k M : ℕ, ∃ N, N ≥ M ∧ ∃ x : ℕ → P.OrbitClosure,
      ε < windowAverage P D F b N (Hf (k + 1)) x := fun k M =>
    (hfreq (k + 1)).forall_exists_of_atTop M
  choose Nf hNf xf hxf using hfreq'
  -- a strictly increasing sequence of violations with `N_k ≥ H_k²`
  obtain ⟨Ns, hNs0, hNsS⟩ : ∃ Ns : ℕ → ℕ, Ns 0 = Nf 0 (Hf 1 ^ 2) ∧
      ∀ k, Ns (k + 1) = Nf (k + 1) (max (Hf (k + 2) ^ 2) (Ns k + 1)) :=
    ⟨fun k => Nat.rec (motive := fun _ => ℕ) (Nf 0 (Hf 1 ^ 2))
      (fun k prev => Nf (k + 1) (max (Hf (k + 2) ^ 2) (prev + 1))) k, rfl, fun k => rfl⟩
  obtain ⟨Ms, hMs⟩ : ∃ Ms : ℕ → ℕ, ∀ k, Ms k =
      if k = 0 then Hf 1 ^ 2 else max (Hf (k + 1) ^ 2) (Ns (k - 1) + 1) := ⟨_, fun k => rfl⟩
  have hNsMs : ∀ k, Ns k = Nf k (Ms k) := by
    intro k
    cases k with
    | zero => rw [hNs0, hMs]; simp
    | succ k => rw [hNsS, hMs]; simp
  have hMsH : ∀ k, Hf (k + 1) ^ 2 ≤ Ms k := by
    intro k
    rw [hMs]
    split_ifs with hk
    · subst hk; exact le_rfl
    · exact le_max_left _ _
  have hMsS : ∀ k, Ns k + 1 ≤ Ms (k + 1) := fun k => by rw [hMs]; simp
  have hNsH : ∀ k, Hf (k + 1) ^ 2 ≤ Ns k := fun k => by
    rw [hNsMs]; exact (hMsH k).trans (hNf k (Ms k))
  have hmono : StrictMono Ns := strictMono_nat_of_lt_succ fun k => by
    have h1 := hMsS k
    have h2 := hNf (k + 1) (Ms (k + 1))
    rw [hNsMs (k + 1)]
    omega
  have hid : ∀ k, k ≤ Ns k := hmono.id_le
  -- the index of the last violation below `N`
  obtain ⟨kOf, hkOfdef⟩ : ∃ kOf : ℕ → ℕ, ∀ N, kOf N = Nat.findGreatest (fun k => Ns k ≤ N) N :=
    ⟨_, fun N => rfl⟩
  have hkOf : ∀ k, kOf (Ns k) = k := by
    intro k
    rw [hkOfdef]
    refine (Nat.findGreatest_eq_iff.mpr ⟨hid k, fun _ => le_rfl, fun n hkn hn hle => ?_⟩)
    have := hmono hkn
    omega
  have hkOf_ge : ∀ m N, Ns m ≤ N → m ≤ kOf N := fun m N h => by
    rw [hkOfdef]; exact Nat.le_findGreatest ((hid m).trans h) h
  have hkOf_spec : ∀ N, Ns 0 ≤ N → Ns (kOf N) ≤ N := fun N h => by
    rw [hkOfdef]; exact Nat.findGreatest_spec (P := fun k => Ns k ≤ N) (Nat.zero_le N) h
  set Hs : ℕ → ℕ := fun N => Hf (kOf N + 1) with hHs
  set xs : ℕ → ℕ → P.OrbitClosure := fun N => xf (kOf N) (Ms (kOf N)) with hxs
  have hHs1 : ∀ N, 1 ≤ Hs N := fun N => by have := hHf (kOf N + 1); simp only [hHs]; omega
  have hHst : Tendsto Hs atTop atTop := by
    refine tendsto_atTop.2 fun m => eventually_atTop.2 ⟨Ns m, fun N hN => ?_⟩
    have h1 := hkOf_ge m N hN
    have h2 := hHf (kOf N + 1)
    simp only [hHs]
    omega
  have hHsN : ∀ᶠ N in atTop, Hs N ^ 2 ≤ N := by
    filter_upwards [eventually_ge_atTop (Ns 0)] with N hN
    exact (hNsH (kOf N)).trans (hkOf_spec N hN)
  have hlim := tendsto_windowAverage_of_block hblock hb Hs hHs1 hHst hHsN xs
  have hev := (hlim.comp hmono.tendsto_atTop).eventually (gt_mem_nhds hε)
  obtain ⟨k, hk⟩ := hev.exists
  have hviol := hxf k (Ms k)
  simp only [Function.comp_apply, hHs, hxs, hkOf] at hk
  rw [← hNsMs] at hviol
  linarith

/-- Paper: d:moving-windows (Corollary "Moving windows"), under the hypotheses of
Theorem d:block, from the hypothesis of `d:block` (`BlockMobiusInputs`); without this hypothesis:
`MorphicSystems.movingWindows_oneSided`. -/
theorem moving_windows (h : BlockMobiusInputs) (P : MorphicPresentation) (D : ℕ) (hD : 1 ≤ D)
    (F : C(P.OrbitClosure, ℂ)) (b : ℕ → ℕ → ℂ) (C : ℝ) (hb : ∀ N n, ‖b N n‖ ≤ C)
    (hmult : ∀ N, CoprimeMultiplicative (b N)) (htwo : TwoPointCondition b) :
    MovingWindows P D F b := by
  have hAC : ACTransfer := h.acTransfer
  exact movingWindows_of_block (block_orthogonality MorphicInputs.lebesgueSpectralDecomposition_holds blockExtraction
    jointLimitInvariance twoPointFlatSpectrum hAC P D hD F b C hb hmult htwo) hb

end

end GelfondSarnak.Morphic
