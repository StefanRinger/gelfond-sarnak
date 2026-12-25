import GelfondSarnak.Subspace.Weil

/-!
# No vanishing subsums (proof of Lemma `c:small-coefficients`, first part)

Paper, proof of Lemma `c:small-coefficients`: "a failure for arbitrarily small `η` gives
`H → ∞` with `h(a_i) = o(H)`. Put `x_i = a_i u_i`. [...] There cannot be a fixed nontrivial
relation on an infinite subsequence. Choose one of smallest support `k` over all such
subsequences and absorb its fixed nonzero coefficients into the `a_i`, so it is
`x_1 + ⋯ + x_k = 0`. The ratio condition excludes `k = 2`. In `k − 1` coordinates use the
coordinate forms and their sum; at each place omit a form with largest absolute value. [...]
The Subspace Theorem with slack `1/2` gives a smaller relation on an infinite subsequence, a
contradiction."

* `SmallData S r c₀`: sequences `H_m → ∞`, `S`-units `u_{m,i}` with `h(u_{m,i}/u_{m,j}) ≥ c₀ H_m`,
  and nonzero `a_{m,i}` with `h(a_{m,i}) = o(H_m)`; stable under subsequences (`comp`) and under
  absorbing fixed nonzero coefficients (`scale`).
* `frequently_relation`: the Subspace Theorem with the coordinate forms and their sum, applied to
  a sequence of points violating its inequality eventually, gives a fixed nonzero linear relation
  on an infinite subsequence.
* `eventually_sum_ne_zero`: for every nonempty `T`, eventually `∑_{i ∈ T} a_{m,i} u_{m,i} ≠ 0`
  (strong induction on `|T|`; the minimal-support argument of the paper).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Subspace

open NumberField Real Height Filter

variable {K : Type} [Field K] [NumberField K]

/-- The data of a failing sequence in the proof of `c:small-coefficients`. -/
structure SmallData (S : Finset (FinitePlace K)) (r : ℕ) (c₀ : ℝ) where
  /-- The height parameter `H_m → ∞`. -/
  H : ℕ → ℝ
  /-- The `S`-units `u_{m,i}`. -/
  u : ℕ → Fin r → K
  /-- The small coefficients `a_{m,i}`. -/
  a : ℕ → Fin r → K
  tendsto_H : Tendsto H atTop atTop
  sUnit : ∀ m i, IsSUnit S (u m i)
  u_ne : ∀ m i, u m i ≠ 0
  a_ne : ∀ m i, a m i ≠ 0
  ratio : ∀ m i j, i ≠ j → c₀ * H m ≤ logHeight₁ (u m i / u m j)
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ i, logHeight₁ (a m i) ≤ ε * H m

namespace SmallData

variable {S : Finset (FinitePlace K)} {r : ℕ} {c₀ : ℝ}

/-- `x_{m,i} = a_{m,i} u_{m,i}`. -/
def x (D : SmallData S r c₀) (m : ℕ) (i : Fin r) : K := D.a m i * D.u m i

theorem x_ne (D : SmallData S r c₀) (m : ℕ) (i : Fin r) : D.x m i ≠ 0 :=
  mul_ne_zero (D.a_ne m i) (D.u_ne m i)

/-- A subsequence. -/
def comp (D : SmallData S r c₀) (φ : ℕ → ℕ) (hφ : StrictMono φ) : SmallData S r c₀ where
  H := D.H ∘ φ
  u m := D.u (φ m)
  a m := D.a (φ m)
  tendsto_H := D.tendsto_H.comp hφ.tendsto_atTop
  sUnit m := D.sUnit (φ m)
  u_ne m := D.u_ne (φ m)
  a_ne m := D.a_ne (φ m)
  ratio m := D.ratio (φ m)
  small ε hε := hφ.tendsto_atTop.eventually (D.small ε hε)

theorem comp_x (D : SmallData S r c₀) (φ : ℕ → ℕ) (hφ : StrictMono φ) (m : ℕ) (i : Fin r) :
    (D.comp φ hφ).x m i = D.x (φ m) i := rfl

/-- Absorbing fixed nonzero coefficients `b_i` into the `a_i`. -/
def scale (D : SmallData S r c₀) (b : Fin r → K) (hb : ∀ i, b i ≠ 0) : SmallData S r c₀ where
  H := D.H
  u := D.u
  a m i := b i * D.a m i
  tendsto_H := D.tendsto_H
  sUnit := D.sUnit
  u_ne := D.u_ne
  a_ne m i := mul_ne_zero (hb i) (D.a_ne m i)
  ratio := D.ratio
  small ε hε := by
    have h1 := D.small (ε / 2) (by positivity)
    have h2 : ∀ᶠ m in atTop, ∀ i, logHeight₁ (b i) ≤ ε / 2 * D.H m := by
      rw [eventually_all]
      intro i
      filter_upwards [D.tendsto_H.eventually_ge_atTop (logHeight₁ (b i) / (ε / 2))] with m hm
      rwa [div_le_iff₀ (by positivity), mul_comm] at hm
    filter_upwards [h1, h2] with m hm1 hm2 i
    calc logHeight₁ (b i * D.a m i) ≤ logHeight₁ (b i) + logHeight₁ (D.a m i) :=
          logHeight₁_mul_le _ _
      _ ≤ ε / 2 * D.H m + ε / 2 * D.H m := add_le_add (hm2 i) (hm1 i)
      _ = ε * D.H m := by ring

theorem scale_x (D : SmallData S r c₀) (b : Fin r → K) (hb : ∀ i, b i ≠ 0) (m : ℕ) (i : Fin r) :
    (D.scale b hb).x m i = b i * D.x m i := by
  simp only [x, scale, mul_assoc]

/-- `A_m = ∑_i h(a_{m,i})`. -/
def A (D : SmallData S r c₀) (m : ℕ) : ℝ := ∑ i, logHeight₁ (D.a m i)

theorem A_nonneg (D : SmallData S r c₀) (m : ℕ) : 0 ≤ D.A m :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

theorem eventually_H_pos (D : SmallData S r c₀) : ∀ᶠ m in atTop, 0 < D.H m :=
  D.tendsto_H.eventually_gt_atTop 0

theorem small_A (D : SmallData S r c₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, D.A m ≤ ε * D.H m := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  filter_upwards [D.small (ε / (r + 1)) (by positivity), D.eventually_H_pos] with m hm hH
  calc D.A m ≤ ∑ _i : Fin r, ε / (r + 1) * D.H m := Finset.sum_le_sum fun i _ => hm i
    _ = r * (ε / (r + 1)) * D.H m := by simp [Finset.sum_const]; ring
    _ ≤ ε * D.H m := by
        gcongr
        rw [← mul_div_assoc, div_le_iff₀ hr]
        nlinarith

theorem logHeight₁_a_le_A (D : SmallData S r c₀) (m : ℕ) (i : Fin r) :
    logHeight₁ (D.a m i) ≤ D.A m :=
  Finset.single_le_sum (fun j _ => zero_le_logHeight₁ (D.a m j)) (Finset.mem_univ i)

theorem logHeight₁_a_add_le_A (D : SmallData S r c₀) (m : ℕ) {i j : Fin r} (hij : i ≠ j) :
    logHeight₁ (D.a m i) + logHeight₁ (D.a m j) ≤ D.A m := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => logHeight₁ (D.a m k))
    (Finset.subset_univ {i, j}) (fun k _ _ => zero_le_logHeight₁ _)
  rwa [Finset.sum_pair hij] at this

theorem sum_comp_le_A (D : SmallData S r c₀) (m : ℕ) {k : ℕ} (g : Fin k → Fin r)
    (hg : Function.Injective g) : ∑ i, logHeight₁ (D.a m (g i)) ≤ D.A m := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => logHeight₁ (D.a m j))
    (Finset.subset_univ (Finset.univ.image g)) (fun j _ _ => zero_le_logHeight₁ _)
  rwa [Finset.sum_image fun a _ b _ hab => hg hab] at h

end SmallData

open SmallData

/-- The Subspace Theorem with the coordinate forms and their sum: a sequence of points which
eventually violates its inequality satisfies a fixed nonzero linear relation infinitely often. -/
theorem frequently_relation (hSub : FixedFormSubspaceTheorem) (S' : Finset (Place K)) {n : ℕ}
    (hn : 1 ≤ n) (y : ℕ → Fin (n + 1) → K) (hy : ∀ m i, y m i ≠ 0)
    (hs : ∀ᶠ m in atTop, ∑ i, y m i ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hfail : ∀ᶠ m in atTop, ((n : ℝ) + 1 + ε) * logHeight (y m) <
      ∑ v ∈ S', ⨆ J : {J : Finset (Fin (n + 2)) // GeneralPosition (csForm K n) J},
        ∑ j ∈ J.1, weil v (csForm K n j) (y m)) :
    ∃ b : Fin (n + 1) → K, b ≠ 0 ∧ ∃ᶠ m in atTop, b ⬝ᵥ y m = 0 := by
  obtain ⟨F, hF, hineq⟩ := hSub K S' n (n + 2) (csForm K n) (csForm_ne_zero n)
    (fun i j hij c => csForm_distinct hn i j hij c) ε hε
  have hmem : ∀ᶠ m in atTop, ∃ W ∈ F, y m ∈ W := by
    filter_upwards [hfail, hs] with m hm hsm
    by_contra hno
    push Not at hno
    have hx0 : y m ≠ 0 := fun h => hy m 0 (congrFun h 0)
    have hL : ∀ j, csForm K n j ⬝ᵥ y m ≠ 0 := by
      intro j
      induction j using Fin.lastCases with
      | last => rw [csForm_dotProduct_last]; exact hsm
      | cast i => rw [csForm_dotProduct_castSucc]; exact hy m i
    exact absurd (hineq (y m) hx0 hL hno) (not_le.2 hm)
  have hfreq : ∃ W ∈ F, ∃ᶠ m in atTop, y m ∈ W := by
    by_contra hno
    push Not at hno
    have hev : ∀ᶠ m in atTop, ∀ W ∈ F, y m ∉ W :=
      (eventually_all_finset F).2 hno
    obtain ⟨m, ⟨W, hW, hyW⟩, hm2⟩ := (hmem.and hev).exists
    exact hm2 W hW hyW
  obtain ⟨W, hW, hfr⟩ := hfreq
  obtain ⟨b, hb0, hb⟩ := exists_dotProduct_eq_zero_of_ne_top W (hF W hW)
  exact ⟨b, hb0, hfr.mono fun m hm => hb _ hm⟩

variable {S : Finset (FinitePlace K)} {r : ℕ} {c₀ : ℝ}

open Classical in
/-- Absorbing a fixed nonzero relation `∑ b_j x_j = 0` into the coefficients: the support of `b`
carries a vanishing subsum of a modified sequence infinitely often. -/
theorem absorb (D : SmallData S r c₀) (b : Fin r → K) (hb : b ≠ 0)
    (hfr : ∃ᶠ m in atTop, ∑ j, b j * D.x m j = 0) :
    ∃ D' : SmallData S r c₀, (Finset.univ.filter fun j => b j ≠ 0).Nonempty ∧
      ∃ᶠ m in atTop, ∑ j ∈ Finset.univ.filter (fun j => b j ≠ 0), D'.x m j = 0 := by
  let b' : Fin r → K := fun j => if b j = 0 then 1 else b j
  have hb' : ∀ j, b' j ≠ 0 := by
    intro j
    by_cases h : b j = 0 <;> simp [b', h]
  refine ⟨D.scale b' hb', ?_, ?_⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    exact hb (funext fun j => by simpa using hne (Finset.mem_univ j))
  · refine hfr.mono fun m hm => ?_
    calc ∑ j ∈ Finset.univ.filter (fun j => b j ≠ 0), (D.scale b' hb').x m j
        = ∑ j ∈ Finset.univ.filter (fun j => b j ≠ 0), b j * D.x m j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_filter] at hj
          rw [scale_x]
          simp [b', hj.2]
      _ = ∑ j, b j * D.x m j :=
          Finset.sum_filter_of_ne fun j _ h hb0 => h (by rw [hb0, zero_mul])
      _ = 0 := hm

/-- The vanishing-sum step for `|T| ≥ 3`: if `x_t + ∑_i x_{g(i)} = 0` along the whole sequence
(`g` injective, `t ∉ g(Fin (n + 1))`, `n ≥ 1`), the Subspace Theorem in the `n + 1` coordinates
`x_{g(i)}` with the coordinate forms and their sum (slack `1/2`) gives a fixed nonzero relation
among the `x_{g(i)}` on an infinite subsequence. -/
theorem vanishing_step (hSub : FixedFormSubspaceTheorem) (hc₀ : 0 < c₀) (D : SmallData S r c₀)
    {n : ℕ} (hn : 1 ≤ n) (g : Fin (n + 1) → Fin r) (hg : Function.Injective g) (t : Fin r)
    (hv : ∀ m, D.x m t + ∑ i, D.x m (g i) = 0) :
    ∃ b : Fin (n + 1) → K, b ≠ 0 ∧ ∃ᶠ m in atTop, ∑ i, b i * D.x m (g i) = 0 := by
  let y : ℕ → Fin (n + 1) → K := fun m i => D.a m (g i) * D.u m (g i)
  have hy : ∀ m i, y m i ≠ 0 := fun m i => D.x_ne m (g i)
  have hsum : ∀ m, ∑ i, y m i = -D.a m t * D.u m t := by
    intro m
    have h := hv m
    simp only [SmallData.x] at h
    simp only [y]
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_right h
  have hs' : ∀ m, ∑ i, y m i ≠ 0 := fun m => by
    rw [hsum m]
    exact mul_ne_zero (neg_ne_zero.2 (D.a_ne m t)) (D.u_ne m t)
  have hε : (0 : ℝ) < c₀ / (2 * n + 11) := by positivity
  obtain ⟨b, hb, hfr⟩ := frequently_relation hSub (sPlaces S) hn y hy
    (Eventually.of_forall hs') (ε := 1 / 2) (by norm_num) (by
      filter_upwards [D.small_A hε, D.eventually_H_pos] with m hA hH
      have hloc := Finset.sum_le_sum fun v (_ : v ∈ sPlaces S) =>
        prox_omit v n (y m) (hy m) (hs' m)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_comm] at hloc
      have hP : logHeight (y m) - D.A m ≤ ∑ v ∈ sPlaces S, log (placeNorm v (y m)) := by
        have h1 := logHeight_le_sum_log_placeNorm_add (S := S) (fun i => D.a m (g i))
          (fun i => D.u m (g i)) (fun i => D.a_ne m (g i)) (fun i => D.sUnit m (g i))
          (fun i => D.u_ne m (g i))
        have h2 := D.sum_comp_le_A m g hg
        change logHeight (y m) ≤ ∑ v ∈ sPlaces S, log (placeNorm v (y m)) +
          ∑ i, logHeight₁ (D.a m (g i)) at h1
        linarith
      have hQ : ∑ i, ∑ v ∈ sPlaces S, log (placeAbs v (y m i)) ≤ D.A m :=
        calc ∑ i, ∑ v ∈ sPlaces S, log (placeAbs v (y m i))
            ≤ ∑ i, logHeight₁ (D.a m (g i)) := Finset.sum_le_sum fun i _ =>
              (abs_le.1 (abs_sum_log_placeAbs_mul_le (D.a_ne m (g i)) (D.sUnit m (g i))
                (D.u_ne m (g i)))).2
          _ ≤ D.A m := D.sum_comp_le_A m g hg
      have hR : ∑ v ∈ sPlaces S, log (placeAbs v (∑ i, y m i)) ≤ D.A m := by
        rw [hsum m]
        have h := abs_sum_log_placeAbs_mul_le (neg_ne_zero.2 (D.a_ne m t)) (D.sUnit m t)
          (D.u_ne m t)
        rw [logHeight₁_neg] at h
        exact (abs_le.1 h).2.trans (D.logHeight₁_a_le_A m t)
      have h01 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by
        simp [Fin.ext_iff]
      have hY : c₀ * D.H m - D.A m ≤ logHeight (y m) := by
        set p := g ⟨0, by omega⟩ with hp
        set q := g ⟨1, by omega⟩ with hq
        have hpq : p ≠ q := hg.ne h01
        have h1 := logHeight₁_div_le_logHeight (y m) ⟨0, by omega⟩ ⟨1, by omega⟩ (hy m _)
        have hrat := D.ratio m p q hpq
        have key : D.u m p / D.u m q =
            (y m ⟨0, by omega⟩ / y m ⟨1, by omega⟩) * (D.a m q / D.a m p) := by
          simp only [y, ← hp, ← hq]
          have := D.a_ne m p; have := D.a_ne m q; have := D.u_ne m p; have := D.u_ne m q
          field_simp
        have h2 : logHeight₁ (D.u m p / D.u m q) ≤
            logHeight₁ (y m ⟨0, by omega⟩ / y m ⟨1, by omega⟩) +
              (logHeight₁ (D.a m q) + logHeight₁ (D.a m p)) := by
          rw [key]
          exact (logHeight₁_mul_le _ _).trans (add_le_add le_rfl (logHeight₁_div_le _ _))
        have h3 := D.logHeight₁_a_add_le_A m hpq
        linarith
      have hc : (2 * (n : ℝ) + 9) * (c₀ / (2 * n + 11)) < c₀ := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith
      have hAH : (2 * (n : ℝ) + 9) * D.A m < c₀ * D.H m := by
        calc (2 * (n : ℝ) + 9) * D.A m ≤ (2 * (n : ℝ) + 9) * (c₀ / (2 * n + 11) * D.H m) :=
              mul_le_mul_of_nonneg_left hA (by positivity)
          _ = (2 * (n : ℝ) + 9) * (c₀ / (2 * n + 11)) * D.H m := by ring
          _ < c₀ * D.H m := mul_lt_mul_of_pos_right hc hH
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith)
  exact ⟨b, hb, hfr.mono fun m hm => by simpa [dotProduct, y, SmallData.x] using hm⟩

open Classical in
/-- Paper, proof of `c:small-coefficients`: no vanishing subsums on an infinite subsequence.
For every nonempty `T`, eventually `∑_{i ∈ T} a_{m,i} u_{m,i} ≠ 0`. -/
theorem eventually_sum_ne_zero (hSub : FixedFormSubspaceTheorem) (hc₀ : 0 < c₀) :
    ∀ (k : ℕ) (T : Finset (Fin r)), T.card = k → T.Nonempty → ∀ D : SmallData S r c₀,
      ∀ᶠ m in atTop, ∑ i ∈ T, D.x m i ≠ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro T hTk hT D
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hφv⟩ := extraction_of_frequently_atTop (hcon.mono fun m h => not_not.1 h)
  let D' := D.comp φ hφ
  have hv : ∀ m, ∑ i ∈ T, D'.x m i = 0 := hφv
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k
    · rw [Finset.card_eq_zero] at hTk
      exact hT.ne_empty hTk
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hTk
      have := hv 0
      rw [Finset.sum_singleton] at this
      exact D'.x_ne 0 i this
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hTk
      obtain ⟨m, hA, hH⟩ := ((D'.small_A (half_pos hc₀)).and D'.eventually_H_pos).exists
      have hv' : D'.a m i * D'.u m i + D'.a m j * D'.u m j = 0 := by
        have := hv m
        rwa [Finset.sum_pair hij] at this
      have key : D'.u m i / D'.u m j = -D'.a m j / D'.a m i := by
        have := D'.a_ne m i; have := D'.u_ne m j
        rw [div_eq_div_iff (D'.u_ne m j) (D'.a_ne m i)]
        linear_combination hv'
      have h1 := D'.ratio m i j hij
      rw [key] at h1
      have h2 := logHeight₁_div_le (-D'.a m j) (D'.a m i)
      rw [logHeight₁_neg] at h2
      have h3 := D'.logHeight₁_a_add_le_A m hij
      nlinarith
  · obtain ⟨t, ht⟩ := hT
    have hcard : (T.erase t).card = (k - 2) + 1 := by
      rw [Finset.card_erase_of_mem ht, hTk]; omega
    let g := (T.erase t).orderEmbOfFin hcard
    have hgmem : ∀ i, g i ∈ T.erase t := fun i => Finset.orderEmbOfFin_mem _ _ i
    have hsum : ∀ m, D'.x m t + ∑ i, D'.x m (g i) = 0 := by
      intro m
      rw [← hv m, ← Finset.add_sum_erase T _ ht]
      congr 1
      rw [← Finset.map_orderEmbOfFin_univ (T.erase t) hcard, Finset.sum_map]
      rfl
    obtain ⟨b, hb0, hfr⟩ := vanishing_step hSub hc₀ D' (n := k - 2) (by omega) g g.injective t
      hsum
    let b' : Fin r → K := Function.extend g b 0
    have hb'g : ∀ i, b' (g i) = b i := fun i => g.injective.extend_apply b 0 i
    have hb'out : ∀ j, (¬ ∃ i, g i = j) → b' j = 0 := fun j hj => by
      simp only [b']
      rw [Function.extend_apply' _ _ _ hj]
      rfl
    have hsum' : ∀ m, ∑ j, b' j * D'.x m j = ∑ i, b i * D'.x m (g i) := by
      intro m
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map g.toEmbedding)), Finset.sum_map]
      · exact Finset.sum_congr rfl fun i _ => by
          change b' (g i) * D'.x m (g i) = b i * D'.x m (g i)
          rw [hb'g]
      · intro j _ hj
        rw [hb'out j, zero_mul]
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ i))
    have hb'0 : b' ≠ 0 := fun h => hb0 (funext fun i => by rw [← hb'g i, h]; rfl)
    obtain ⟨D'', hne, hfr''⟩ := absorb D' b' hb'0 (hfr.mono fun m hm => by rw [hsum' m]; exact hm)
    have hlt : (Finset.univ.filter fun j => b' j ≠ 0).card < k := by
      calc (Finset.univ.filter fun j => b' j ≠ 0).card ≤ (T.erase t).card := by
            refine Finset.card_le_card fun j hj => ?_
            rw [Finset.mem_filter] at hj
            by_contra hjT
            refine hj.2 (hb'out j ?_)
            rintro ⟨i, rfl⟩
            exact hjT (hgmem i)
        _ < k := by rw [hcard]; omega
    obtain ⟨m, h1, h2⟩ := ((ih _ hlt _ rfl hne D'').and_frequently hfr'').exists
    exact h1 h2

end GelfondSarnak.Subspace
