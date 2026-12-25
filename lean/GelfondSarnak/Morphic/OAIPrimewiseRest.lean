import GelfondSarnak.Morphic.OAIPrimewise

/-!
# Primewise integration: primes without tree occurrences, background primes and (16.7)

OAI, Section 16.3, proof of Lemma 16.4: "List primes and background primes. For a list prime
absent from the tree, qualification supplies one specified residue. All other factors, including
charged factors, are bounded by one: any activity in the tree is isolated, and at a vertex of `U`
its factor is again `β_C e^κ ≤ 1`. This yields `1/p` for that prime. For any remaining prime,
discard return factors by the absolute bounds. The positive tree multiplier is
`∏_{v active} β_a^{s(v)} exp{κ 1_{a=C} #(U ∩ {v active})} ≤ 1`. If the tree offsets are pairwise
distinct modulo `p`, its integral is exactly `1 − (S_a(T) − 1_{a=C} β_C (e^κ − 1)|U|)/p`. (16.7)
For offset collisions we use the bound one. A prime occurring only on a return divides the
nonzero difference between that return's two distinct vertices, so is automatically one of these
collision primes. It entails no independently chosen prime slot. The omitted background primes
are tree or list primes, or divide one of the `O(ℓ²)` nonzero differences of size `O(ℓH)`. There
are `O(B log B)` tree and list slots. Since every prime is at least `P₀` and
`log(ℓH + 2) = O(B + log B)`, their reciprocal mass, multiplied by `ℓ + 1`, is `o(1)`, uniformly
in the valid assignment. For example each nonzero difference has at most `log(O(ℓH) + 2)/log P₀`
prime divisors from `S`. Using `1 − x ≤ e^{−x}` in (16.7) and restoring the omitted harmonic
masses gives the remaining exponent in (16.5), with an `o(1)` error. The numerator in (16.7) is
nonnegative, since at every charged vertex `β_C e^κ ≤ 1`."

## Lean form

Throughout `b = pathOff h sg lab`, `T = lineTree n b` and `Ch = chargeSet n b U` with
`U ⊆ goodOrigins n b`. Departures are indexed by `i < n` (departure `i` starts at `b i`, the
offset of the vertex `firstVisit b i`); they split into return steps (`returnSteps`) and tree
steps (`i + 1 ∈ V`). If `p` has no tree occurrences, every factor `edgeFac` sits on a return step
and the charges pair with departures:

* the label factor and the charge `(i, i)` of a return step `i` pair with the normalization
  `β^{[p ∣ z + b_i]}` of departure `i`; their product lies in `[0, 1]` for core primes
  (`A β_C ≤ 1`, `β_C e^κ ≤ 1`) and has absolute value `≤ 1` for center primes
  (`pwr_ret_core`, `pwr_ret_center`);
* the charge `(u − 1, u)` of `u ∈ U` is bounded by `e^{κ [p ∣ z + b_u]}`; a good origin `u` is a
  vertex with `s(u) = 1`, `u ≠ 0`, `u < n`, and departure `u` is a tree step (`pwr_goodOrigin`);
* the tree departures, grouped by their origin, give `∏_{v ∈ V} β^{s(v) [p ∣ z + b_v]}`
  (`pwr_tree_prod`).

Hence `0 ≤ chFac · locFac ≤ pwrM` (core) and `|locFac| ≤ pwrM` (center), where
`pwrM z = ∏_{v active at z} pwrW v` and `pwrW v = β_a^{s(v)} e^{κ 1_{a=C} [v ∈ U]} ∈ (0, 1]`
(`pwr_core_bound`, `pwr_center_bound`). Since every vertex weight is at most one, the bound one
does not need isolated activity. The Rankin weight `λ^{−tok}` is at most one, so in all three
branches `primeAvg ≤ p⁻¹ ∑_a pwrM(a) listFac(a)` (`pwr_primeAvg_le`). This gives:

* `primeAvg_le_one_of_treeOcc_empty`: the bound one (collision primes, return-only primes);
* `primeAvg_le_inv_of_list`: a list prime off the line has `listFac(a) ≤ 1_{p ∣ a + e}`
  (`pwr_listFac_le_ind`), whence `p⁻¹`. A prime off the line has no tree occurrence, since a
  step with label `0` is a return step (`pwr_treeOcc_empty`);
* `primeAvg_le_background`, (16.7): `listFac ≡ 1` (`pwr_listFac_eq_one`, list labels nonzero);
  by `hdist` at most one vertex is active, so `pwrM = 1 − ∑_{v active} (1 − pwrW v)`, and each
  vertex is active at exactly one residue: `∑_a pwrM(a) = p − ∑_v (1 − pwrW v) = p − sBg`
  (`pwr_sum_pwrM`, `pwr_sum_one_sub_pwrW`);
* `sBg_nonneg` (each `1 − pwrW v ≥ 0`), `sBg_le_card`;
* `prod_le_of_primewise`: combining the primewise bounds with `1 − x ≤ e^{−x}`;
* `sum_inv_collision_le`: the reciprocal mass of the collision primes, via
  `sum_inv_bandSet_dvd_le` for each of the at most `|V|²` nonzero differences. As written, the
  binder of its filter elaborates in `ℤ` (the sum runs over the image of `bandSet B` in `ℤ`);
  `pwr_sum_inv_collision_le_nat` is the same bound over `ℕ`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators
/-! ### Constants -/

theorem pwr_kappa_pos : 0 < oaiKappa := by
  unfold oaiKappa oaiEta oaiEps; norm_num

theorem pwr_beta_core {B : ℝ} {p : ℕ} (hpC : p ∈ coreBand B) : oaiBeta B p = (1 + oaiA)⁻¹ := by
  simp [oaiBeta, hpC]

theorem pwr_exp_le_A : Real.exp oaiKappa ≤ oaiA := by
  unfold oaiA; exact Real.exp_le_exp.2 (by linarith [pwr_kappa_pos])

/-- `β_C e^κ ≤ 1`, since `A = e^{2κ} ≥ e^κ`. -/
theorem pwr_beta_exp_le : (1 + oaiA)⁻¹ * Real.exp oaiKappa ≤ 1 := by
  have h1 := pwr_exp_le_A
  have h2 := one_le_oaiA
  rw [inv_mul_le_iff₀ (by linarith)]; linarith

/-- `A β_C ≤ 1`. -/
theorem pwr_A_beta_le : oaiA * (1 + oaiA)⁻¹ ≤ 1 := by
  have h2 := one_le_oaiA
  rw [mul_inv_le_iff₀ (by linarith)]; linarith

theorem pwr_mul_le_one {a c : ℝ} (ha : a ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ 1) : a * c ≤ 1 := by
  nlinarith

/-! ### Structure of the first-visit tree -/

/-- A good origin `u` is a non-root vertex with one child, `u < n`, and the step leaving `u`
at time `u` is a tree step. -/
theorem pwr_goodOrigin {n : ℕ} {b : ℕ → ℤ} {u : ℕ} (hu : u ∈ goodOrigins n b) :
    u ∈ (lineTree n b).V ∧ u ≠ 0 ∧ u < n ∧ u ∉ returnSteps n b ∧
      (lineTree n b).nChild u = 1 := by
  unfold goodOrigins at hu
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨hcE, hg⟩ := Finset.mem_filter.1 hc
  obtain ⟨hc0, hcV⟩ := Finset.mem_erase.1 hcE
  obtain ⟨h1, -, h3, h4, -⟩ := hg
  refine ⟨(lineTree n b).par_mem c hcV hc0, h3, ?_, ?_, h1⟩
  · have hcn := (mem_lineTree_V.1 hcV).1
    have := (lineTree n b).par_lt c hcV hc0
    omega
  · intro hr
    apply h4
    unfold returnVerts
    refine Finset.mem_biUnion.2 ⟨_, hr, ?_⟩
    have hfv := (mem_lineTree_V.1 ((lineTree n b).par_mem c hcV hc0)).2
    rw [hfv]; exact Finset.mem_insert_self _ _

theorem pwr_succ_mem {n : ℕ} {b : ℕ → ℤ} {i : ℕ} (hi : i < n) (hr : i ∉ returnSteps n b) :
    i + 1 ∈ (lineTree n b).V := by
  unfold returnSteps at hr
  simp only [Finset.mem_filter, Finset.mem_range, not_and, not_not] at hr
  exact mem_lineTree_V.2 ⟨by omega, hr hi⟩

/-- Without tree occurrences, every occurrence of `p` is a return step. -/
theorem pwr_occ_ret {n : ℕ} {b : ℕ → ℤ} {lab : ℕ → ℕ} {p : ℕ}
    (hocc : treeOcc (lineTree n b) lab p = ∅) : ∀ i < n, p ∣ lab i → i ∈ returnSteps n b := by
  intro i hi hpi
  by_contra hr
  have hmem : i + 1 ∈ treeOcc (lineTree n b) lab p := by
    unfold treeOcc
    refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨by omega, pwr_succ_mem hi hr⟩, ?_⟩
    simpa using hpi
  rw [hocc] at hmem
  simp at hmem

/-- A prime off the line has no tree occurrences (a step with label `0` is a return step). -/
theorem pwr_treeOcc_empty {h n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (hpl : p ∉ lineSupp n lab) : treeOcc (lineTree n (pathOff h sg lab)) lab p = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro c hc
  unfold treeOcc at hc
  obtain ⟨hcE, hpc⟩ := Finset.mem_filter.1 hc
  obtain ⟨hc0, hcV⟩ := Finset.mem_erase.1 hcE
  obtain ⟨hcn, hfv⟩ := mem_lineTree_V.1 hcV
  by_cases hl : lab (c - 1) = 0
  · have hb : pathOff h sg lab c = pathOff h sg lab (c - 1) := by
      have := pathOff_succ h sg lab (c - 1)
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hc0), hl] at this
      simpa using this
    have := firstVisit_min (pathOff h sg lab) hb.symm
    omega
  · apply hpl
    unfold lineSupp
    refine Finset.mem_biUnion.2 ⟨c - 1, Finset.mem_range.2 (by omega), ?_⟩
    exact Nat.mem_primeFactors.2 ⟨hp, hpc, hl⟩

/-! ### Splitting the charges and the kernel factor -/

/-- The charges split into the return charges `(i, i)` and the charges `(u − 1, u)`, `u ∈ U`. -/
theorem pwr_chFac_split {n : ℕ} (lab : ℕ → ℕ) (b : ℕ → ℤ) {U : Finset ℕ}
    (hU : U ⊆ goodOrigins n b) (p : ℕ) (z : ℤ) :
    chFac lab b (chargeSet n b U) p z =
      (∏ i ∈ returnSteps n b, (if p ∣ lab i then 1 else
        if (p : ℤ) ∣ z + b i then Real.exp oaiKappa else 1)) *
      ∏ u ∈ U, (if p ∣ lab (u - 1) then 1 else
        if (p : ℤ) ∣ z + b u then Real.exp oaiKappa else 1) := by
  have hdisj : Disjoint ((returnSteps n b).image fun i => (i, i))
      (U.image fun u => (u - 1, u)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨u, hu, hu'⟩ := Finset.mem_image.1 hx'
    have h1 := (Prod.ext_iff.1 hu').1
    have h2 := (Prod.ext_iff.1 hu').2
    have h0 := (pwr_goodOrigin (hU hu)).2.1
    simp only at h1 h2
    omega
  unfold chFac chargeSet
  rw [Finset.prod_union hdisj, Finset.prod_image, Finset.prod_image]
  · intro x _ y _ hxy
    exact (Prod.ext_iff.1 hxy).2
  · intro x _ y _ hxy
    exact (Prod.ext_iff.1 hxy).1

/-- The kernel factor splits into the return departures (with their label factors) and the
tree departures. -/
theorem pwr_locFac_split (B : ℝ) {n : ℕ} (lab : ℕ → ℕ) (b : ℕ → ℤ) {p : ℕ}
    (hocc : ∀ i < n, p ∣ lab i → i ∈ returnSteps n b) (z : ℤ) :
    locFac B n lab b p z =
      (∏ i ∈ returnSteps n b, ((if p ∣ lab i then edgeFac B p (z + b i) else 1) *
        (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1))) *
      ∏ i ∈ Finset.range n \ returnSteps n b,
        (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1) := by
  have hRsub : returnSteps n b ⊆ Finset.range n := Finset.filter_subset _ _
  have hocc' : occ n lab p = (returnSteps n b).filter fun i => p ∣ lab i := by
    ext i
    simp only [occ, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hpi⟩; exact ⟨hocc i hi hpi, hpi⟩
    · rintro ⟨hr, hpi⟩; exact ⟨Finset.mem_range.1 (hRsub hr), hpi⟩
  unfold locFac
  rw [hocc', Finset.prod_filter, ← Finset.prod_sdiff hRsub, Finset.prod_mul_distrib]
  ring

/-- The tree departures from `v` are indexed by the children of `v`. -/
theorem pwr_card_fiber {n : ℕ} {b : ℕ → ℤ} (v : ℕ) :
    ((Finset.range n \ returnSteps n b).filter fun i => firstVisit b i = v).card =
      (lineTree n b).nChild v := by
  unfold RTree.nChild
  refine Finset.card_nbij' (fun i => i + 1) (fun c => c - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range] at hi ⊢
    obtain ⟨⟨hin, hr⟩, hfv⟩ := hi
    refine ⟨pwr_succ_mem hin hr, by omega, ?_⟩
    rw [lineTree_par, Nat.add_sub_cancel, hfv]
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range] at hc ⊢
    obtain ⟨hcV, hc0, hpar⟩ := hc
    obtain ⟨hcn, hfv⟩ := mem_lineTree_V.1 hcV
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · unfold returnSteps
      simp only [Finset.mem_filter, Finset.mem_range, not_and, not_not]
      intro _
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hc0)]
      exact hfv
    · rw [lineTree_par] at hpar; exact hpar
  · intro i _
    simp
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter] at hc
    show c - 1 + 1 = c
    omega

/-- The tree departures, grouped by their origin: `∏_{v ∈ V} β^{s(v) [p ∣ z + b v]}`. -/
theorem pwr_tree_prod (B : ℝ) {n : ℕ} (b : ℕ → ℤ) (p : ℕ) (z : ℤ) :
    ∏ i ∈ Finset.range n \ returnSteps n b, (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1) =
      ∏ v ∈ (lineTree n b).V, (if (p : ℤ) ∣ z + b v then
        oaiBeta B p ^ (lineTree n b).nChild v else 1) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := firstVisit b) (t := (lineTree n b).V) ?_]
  · refine Finset.prod_congr rfl fun v _ => ?_
    have hc : ∀ i ∈ (Finset.range n \ returnSteps n b).filter (fun i => firstVisit b i = v),
        (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1) =
          (if (p : ℤ) ∣ z + b v then oaiBeta B p else 1) := by
      intro i hi
      rw [← (Finset.mem_filter.1 hi).2, firstVisit_spec b i]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, pwr_card_fiber]
    split_ifs <;> simp
  · intro i hi
    have hin := Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1
    exact mem_lineTree_V.2 ⟨by have := firstVisit_le b i; omega, firstVisit_firstVisit b i⟩
/-! ### The tree majorant -/

/-- The weight of an active vertex in the tree majorant: `β_a^{s(v)}`, times `e^κ` for core
primes at the charged vertices `v ∈ U`. -/
def pwrW (B : ℝ) (T : RTree) (U : Finset ℕ) (p v : ℕ) : ℝ :=
  oaiBeta B p ^ T.nChild v * (if p ∈ coreBand B ∧ v ∈ U then Real.exp oaiKappa else 1)

/-- The tree majorant at `z`: the product of the weights of the active vertices,
`∏_{v active} β_a^{s(v)} exp{κ 1_{a=C} [v ∈ U]}`. -/
def pwrM (B : ℝ) (n : ℕ) (b : ℕ → ℤ) (U : Finset ℕ) (p : ℕ) (z : ℤ) : ℝ :=
  ∏ v ∈ (lineTree n b).V, if (p : ℤ) ∣ z + b v then pwrW B (lineTree n b) U p v else 1

theorem pwrW_pos (B : ℝ) (T : RTree) (U : Finset ℕ) (p v : ℕ) : 0 < pwrW B T U p v := by
  unfold pwrW; have := oaiBeta_pos B p; split_ifs <;> positivity

/-- Every vertex weight is at most one: at `u ∈ U` it is `β_C e^κ ≤ 1` since `s(u) = 1`. -/
theorem pwrW_le_one {B : ℝ} {n : ℕ} {b : ℕ → ℤ} {U : Finset ℕ} (hU : U ⊆ goodOrigins n b)
    (p v : ℕ) : pwrW B (lineTree n b) U p v ≤ 1 := by
  unfold pwrW
  split_ifs with h
  · rw [(pwr_goodOrigin (hU h.2)).2.2.2.2, pow_one, pwr_beta_core h.1]; exact pwr_beta_exp_le
  · rw [mul_one]; exact pow_le_one₀ (oaiBeta_pos B p).le (oaiBeta_le_one B p)

theorem pwrM_nonneg (B : ℝ) (n : ℕ) (b : ℕ → ℤ) (U : Finset ℕ) (p : ℕ) (z : ℤ) :
    0 ≤ pwrM B n b U p z :=
  Finset.prod_nonneg fun v _ => by
    split_ifs
    · exact (pwrW_pos B _ U p v).le
    · norm_num

theorem pwrM_le_one {B : ℝ} {n : ℕ} {b : ℕ → ℤ} {U : Finset ℕ} (hU : U ⊆ goodOrigins n b)
    (p : ℕ) (z : ℤ) : pwrM B n b U p z ≤ 1 :=
  Finset.prod_le_one₀ (fun v _ => by
      split_ifs
      · exact (pwrW_pos B _ U p v).le
      · norm_num)
    fun v _ => by
      split_ifs
      · exact pwrW_le_one hU p v
      · exact le_rfl

theorem pwrM_eq (B : ℝ) (n : ℕ) (b : ℕ → ℤ) (U : Finset ℕ) (p : ℕ) (z : ℤ) :
    pwrM B n b U p z =
      (∏ v ∈ (lineTree n b).V, (if (p : ℤ) ∣ z + b v then
        oaiBeta B p ^ (lineTree n b).nChild v else 1)) *
      ∏ v ∈ (lineTree n b).V, (if (p : ℤ) ∣ z + b v then
        (if p ∈ coreBand B ∧ v ∈ U then Real.exp oaiKappa else 1) else 1) := by
  unfold pwrM pwrW
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-! ### Return factors -/

/-- A return departure of a core prime together with its charge lies in `[0, 1]`. -/
theorem pwr_ret_core {B : ℝ} {p : ℕ} (hpC : p ∈ coreBand B) (l : ℕ) (x : ℤ) :
    0 ≤ (if p ∣ l then edgeFac B p x else 1) * (if (p : ℤ) ∣ x then oaiBeta B p else 1) *
        (if p ∣ l then 1 else if (p : ℤ) ∣ x then Real.exp oaiKappa else 1) ∧
    (if p ∣ l then edgeFac B p x else 1) * (if (p : ℤ) ∣ x then oaiBeta B p else 1) *
        (if p ∣ l then 1 else if (p : ℤ) ∣ x then Real.exp oaiKappa else 1) ≤ 1 := by
  have hA := one_le_oaiA
  have h1 := pwr_A_beta_le
  have h2 := pwr_beta_exp_le
  have he := Real.exp_pos oaiKappa
  have hb : 0 < (1 + oaiA)⁻¹ := inv_pos.2 (by linarith)
  simp only [edgeFac, hpC, ↓reduceIte, pwr_beta_core hpC]
  by_cases hl : p ∣ l <;> by_cases hx : (p : ℤ) ∣ x <;> simp only [hl, hx, ↓reduceIte]
  · exact ⟨by positivity, by simpa using h1⟩
  · simp
  · exact ⟨by positivity, by simpa using h2⟩
  · simp

/-- A return departure of a center prime has absolute value at most one. -/
theorem pwr_ret_center {B : ℝ} {p : ℕ} (hp0 : 0 < p) (hpC : p ∉ coreBand B) (l : ℕ) (x : ℤ) :
    |(if p ∣ l then edgeFac B p x else 1) * (if (p : ℤ) ∣ x then oaiBeta B p else 1)| ≤ 1 := by
  rw [abs_mul]
  have hβ0 := oaiBeta_pos B p
  have hβ1 := oaiBeta_le_one B p
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
  have hθ0 : 0 ≤ oaiTheta / p := by unfold oaiTheta; positivity
  have hθ1 : oaiTheta / p ≤ 1 := by
    rw [div_le_one (by linarith)]; unfold oaiTheta; linarith
  refine pwr_mul_le_one ?_ (abs_nonneg _) ?_
  · split_ifs
    · simp only [edgeFac, hpC, ↓reduceIte]
      rw [abs_le]
      split_ifs <;> constructor <;> linarith
    · simp
  · split_ifs
    · rw [abs_of_pos hβ0]; exact hβ1
    · simp

/-! ### The primewise majorants -/

/-- Core primes without tree occurrences: `0 ≤ chFac · locFac ≤ pwrM`. -/
theorem pwr_core_bound {B : ℝ} {n : ℕ} (lab : ℕ → ℕ) (b : ℕ → ℤ) {U : Finset ℕ}
    (hU : U ⊆ goodOrigins n b) {p : ℕ} (hpC : p ∈ coreBand B)
    (hocc : ∀ i < n, p ∣ lab i → i ∈ returnSteps n b) (z : ℤ) :
    0 ≤ chFac lab b (chargeSet n b U) p z * locFac B n lab b p z ∧
      chFac lab b (chargeSet n b U) p z * locFac B n lab b p z ≤ pwrM B n b U p z := by
  rw [pwr_chFac_split lab b hU, pwr_locFac_split B lab b hocc, pwr_tree_prod, pwrM_eq]
  set Tp := ∏ v ∈ (lineTree n b).V, (if (p : ℤ) ∣ z + b v then
    oaiBeta B p ^ (lineTree n b).nChild v else 1) with hTp
  set Up := ∏ u ∈ U, (if p ∣ lab (u - 1) then 1 else
    if (p : ℤ) ∣ z + b u then Real.exp oaiKappa else 1) with hUp
  set Ub := ∏ v ∈ (lineTree n b).V, (if (p : ℤ) ∣ z + b v then
    (if p ∈ coreBand B ∧ v ∈ U then Real.exp oaiKappa else 1) else 1) with hUb
  have hRe : ∀ i ∈ returnSteps n b,
      0 ≤ (if p ∣ lab i then edgeFac B p (z + b i) else 1) *
        (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1) *
        (if p ∣ lab i then 1 else if (p : ℤ) ∣ z + b i then Real.exp oaiKappa else 1) ∧
      (if p ∣ lab i then edgeFac B p (z + b i) else 1) *
        (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1) *
        (if p ∣ lab i then 1 else if (p : ℤ) ∣ z + b i then Real.exp oaiKappa else 1) ≤ 1 :=
    fun i _ => pwr_ret_core hpC (lab i) (z + b i)
  have hR0 := Finset.prod_nonneg fun i hi => (hRe i hi).1
  have hR1 := Finset.prod_le_one₀ (fun i hi => (hRe i hi).1) fun i hi => (hRe i hi).2
  have he1 : 1 ≤ Real.exp oaiKappa := Real.one_le_exp pwr_kappa_pos.le
  have hTp0 : 0 ≤ Tp := Finset.prod_nonneg fun v _ => by
    split_ifs
    · exact pow_nonneg (oaiBeta_pos B p).le _
    · norm_num
  have hUp0 : 0 ≤ Up := Finset.prod_nonneg fun v _ => by
    split_ifs <;> first | exact (Real.exp_pos _).le | exact zero_le_one
  have hUUb : Up ≤ Ub := by
    have hUV : U ⊆ (lineTree n b).V := fun u hu => (pwr_goodOrigin (hU hu)).1
    rw [hUb, ← Finset.prod_subset hUV (fun v _ hv => by simp [hv])]
    refine Finset.prod_le_prod₀ (fun v _ => by
      split_ifs <;> first | exact (Real.exp_pos _).le | exact zero_le_one) fun v hv => ?_
    simp only [hpC, hv, and_self, ↓reduceIte]
    split_ifs <;> first | exact he1 | exact le_rfl
  have heq : (∏ i ∈ returnSteps n b, (if p ∣ lab i then 1 else
        if (p : ℤ) ∣ z + b i then Real.exp oaiKappa else 1)) * Up *
      ((∏ i ∈ returnSteps n b, ((if p ∣ lab i then edgeFac B p (z + b i) else 1) *
        (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1))) * Tp) =
      (∏ i ∈ returnSteps n b, ((if p ∣ lab i then edgeFac B p (z + b i) else 1) *
        (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1) *
        (if p ∣ lab i then 1 else if (p : ℤ) ∣ z + b i then Real.exp oaiKappa else 1))) *
      (Tp * Up) := by
    simp only [Finset.prod_mul_distrib]; ring
  rw [heq]
  refine ⟨mul_nonneg hR0 (mul_nonneg hTp0 hUp0), ?_⟩
  calc _ ≤ 1 * (Tp * Ub) :=
        mul_le_mul hR1 (mul_le_mul_of_nonneg_left hUUb hTp0) (mul_nonneg hTp0 hUp0) zero_le_one
    _ = Tp * Ub := one_mul _

/-- Center primes without tree occurrences: `|locFac| ≤ pwrM`. -/
theorem pwr_center_bound {B : ℝ} {n : ℕ} (lab : ℕ → ℕ) (b : ℕ → ℤ) (U : Finset ℕ) {p : ℕ}
    (hp0 : 0 < p) (hpC : p ∉ coreBand B) (hocc : ∀ i < n, p ∣ lab i → i ∈ returnSteps n b)
    (z : ℤ) : |locFac B n lab b p z| ≤ pwrM B n b U p z := by
  rw [pwr_locFac_split B lab b hocc, pwr_tree_prod, pwrM_eq, abs_mul, Finset.abs_prod]
  have hUb : ∏ v ∈ (lineTree n b).V, (if (p : ℤ) ∣ z + b v then
      (if p ∈ coreBand B ∧ v ∈ U then Real.exp oaiKappa else 1) else (1 : ℝ)) = 1 :=
    Finset.prod_eq_one fun v _ => by simp [hpC]
  rw [hUb, mul_one]
  have hTp0 : 0 ≤ ∏ v ∈ (lineTree n b).V, (if (p : ℤ) ∣ z + b v then
      oaiBeta B p ^ (lineTree n b).nChild v else 1) := Finset.prod_nonneg fun v _ => by
    split_ifs
    · exact pow_nonneg (oaiBeta_pos B p).le _
    · norm_num
  rw [abs_of_nonneg hTp0]
  have hR1 := Finset.prod_le_one₀ (fun i _ => abs_nonneg _)
    fun i (_ : i ∈ returnSteps n b) => pwr_ret_center hp0 hpC (lab i) (z + b i)
  calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hR1 hTp0
    _ = _ := one_mul _
/-! ### From the majorants to the primewise averages -/

/-- In each of the three branches of `primeAvg`, the Rankin weight is at most one and the kernel
factor is bounded by a majorant `M`: `primeAvg ≤ p⁻¹ ∑_a M(a) listFac(a)`. -/
theorem pwr_primeAvg_le {h : ℕ} {B : ℝ} {n : ℕ} (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) (Ch : Finset (ℕ × ℕ)) {lam : ℝ} (hlam : 1 ≤ lam) {p : ℕ}
    (M : ℤ → ℝ)
    (hcore : p ∈ coreBand B → ∀ z, 0 ≤ chFac lab (pathOff h sg lab) Ch p z *
      locFac B n lab (pathOff h sg lab) p z ∧ chFac lab (pathOff h sg lab) Ch p z *
      locFac B n lab (pathOff h sg lab) p z ≤ M z)
    (hcen : p ∉ coreBand B → ∀ z, |locFac B n lab (pathOff h sg lab) p z| ≤ M z) :
    primeAvg h B n sg lab L Ch lam p ≤
      (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, M a * listFac h (pathOff h sg lab) L p a := by
  have hl0 : 0 ≤ lam⁻¹ := inv_nonneg.2 (by linarith)
  have hl1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  have hpow : ∀ k : ℕ, 0 ≤ lam⁻¹ ^ k ∧ lam⁻¹ ^ k ≤ 1 :=
    fun k => ⟨pow_nonneg hl0 k, pow_le_one₀ hl0 hl1⟩
  have hpinv : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg p)
  have hLf := listFac_nonneg h (pathOff h sg lab) L p
  unfold primeAvg
  split_ifs with hC hF
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hpinv
    obtain ⟨h0, h1⟩ := hcore hC a
    have hk := hpow (tokAt h B n sg lab L p a)
    rw [mul_assoc (lam⁻¹ ^ _) (chFac _ _ _ _ _)]
    refine mul_le_mul_of_nonneg_right ?_ (hLf a)
    calc _ ≤ 1 * (chFac lab (pathOff h sg lab) Ch p a * locFac B n lab (pathOff h sg lab) p a) :=
          mul_le_mul_of_nonneg_right hk.2 h0
      _ ≤ M a := by rw [one_mul]; exact h1
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hpinv
    have hk := hpow (tokAt h B n sg lab L p a)
    refine mul_le_mul_of_nonneg_right ?_ (hLf a)
    calc _ ≤ 1 * |locFac B n lab (pathOff h sg lab) p a| :=
          mul_le_mul_of_nonneg_right hk.2 (abs_nonneg _)
      _ ≤ M a := by rw [one_mul]; exact hcen hC a
  · have hk := hpow (tokAt h B n sg lab L p 0)
    calc _ ≤ 1 * |(p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, locFac B n lab (pathOff h sg lab) p a *
          listFac h (pathOff h sg lab) L p a| := mul_le_mul_of_nonneg_right hk.2 (abs_nonneg _)
      _ = (p : ℝ)⁻¹ * |∑ a ∈ Finset.range p, locFac B n lab (pathOff h sg lab) p a *
          listFac h (pathOff h sg lab) L p a| := by rw [one_mul, abs_mul, abs_of_nonneg hpinv]
      _ ≤ (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, |locFac B n lab (pathOff h sg lab) p a *
          listFac h (pathOff h sg lab) L p a| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpinv
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hpinv
          rw [abs_mul, abs_of_nonneg (hLf a)]
          exact mul_le_mul_of_nonneg_right (hcen hC a) (hLf a)

/-! ### Lists -/

/-- A list prime fixes one residue: `listFac(z) ≤ 1_{p ∣ z + e}` for some `e`. -/
theorem pwr_listFac_le_ind (h : ℕ) (b : ℕ → ℤ) {L : Finset (ℕ × PathSpec)} {p : ℕ}
    (hpL : p ∈ listPrimes L) :
    ∃ e : ℤ, ∀ z : ℤ, listFac h b L p z ≤ if (p : ℤ) ∣ z + e then 1 else 0 := by
  unfold listPrimes at hpL
  obtain ⟨c, hcL, hpc⟩ := Finset.mem_biUnion.1 hpL
  set F : ℕ × PathSpec → ℤ → ℝ := fun c z => if (c.2.p = p → (p : ℤ) ∣ z + b c.1) ∧
      ∀ i < c.2.m, p ∣ c.2.lab i → (p : ℤ) ∣ z + b c.1 + c.2.off h i then 1 else 0 with hF
  have hle : ∀ z, listFac h b L p z ≤ F c z := by
    intro z
    have hsplit := (Finset.mul_prod_erase L (fun c => F c z) hcL).symm
    have h0 : 0 ≤ F c z := by rw [hF]; dsimp only; split_ifs <;> norm_num
    have h1 : ∏ c' ∈ L.erase c, F c' z ≤ 1 :=
      Finset.prod_le_one₀ (fun c' _ => by rw [hF]; dsimp only; split_ifs <;> norm_num)
        fun c' _ => by rw [hF]; dsimp only; split_ifs <;> norm_num
    calc listFac h b L p z = ∏ c' ∈ L, F c' z := rfl
      _ = F c z * ∏ c' ∈ L.erase c, F c' z := hsplit
      _ ≤ F c z * 1 := mul_le_mul_of_nonneg_left h1 h0
      _ = F c z := mul_one _
  unfold PathSpec.supp at hpc
  rcases Finset.mem_insert.1 hpc with hpe | hpi
  · refine ⟨b c.1, fun z => (hle z).trans ?_⟩
    rw [hF]; dsimp only
    by_cases hd : (p : ℤ) ∣ z + b c.1
    · simp only [hd, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hd, ↓reduceIte]
      split_ifs with h1
      · exact (h1.1 hpe.symm).elim
      · exact le_rfl
  · obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.1 hpi
    refine ⟨b c.1 + c.2.off h i, fun z => (hle z).trans ?_⟩
    rw [hF]; dsimp only
    by_cases hd : (p : ℤ) ∣ z + (b c.1 + c.2.off h i)
    · simp only [hd, ↓reduceIte]; split_ifs <;> norm_num
    · have hn : ¬ ((c.2.p = p → (p : ℤ) ∣ z + b c.1) ∧ ∀ i < c.2.m, p ∣ c.2.lab i →
          (p : ℤ) ∣ z + b c.1 + c.2.off h i) := by
        intro hc
        apply hd
        rw [← add_assoc]
        exact hc.2 i (Finset.mem_range.1 hi) (Nat.dvd_of_mem_primeFactors hpi)
      simp only [hd, hn, ↓reduceIte, le_refl]

/-- A prime outside the list primes satisfies all qualification conditions vacuously (list
labels are nonzero). -/
theorem pwr_listFac_eq_one (h : ℕ) (b : ℕ → ℤ) {L : Finset (ℕ × PathSpec)}
    (hL : ∀ c ∈ L, ∀ i < c.2.m, c.2.lab i ≠ 0) {p : ℕ} (hp : p.Prime)
    (hpL : p ∉ listPrimes L) (z : ℤ) : listFac h b L p z = 1 := by
  unfold listFac
  refine Finset.prod_eq_one fun c hc => ?_
  have hns : p ∉ c.2.supp := fun hs => hpL (Finset.mem_biUnion.2 ⟨c, hc, hs⟩)
  have hcond : (c.2.p = p → (p : ℤ) ∣ z + b c.1) ∧
      ∀ i < c.2.m, p ∣ c.2.lab i → (p : ℤ) ∣ z + b c.1 + c.2.off h i := by
    refine ⟨fun hcp => absurd (hcp ▸ Finset.mem_insert_self _ _) hns, fun i hi hpi => ?_⟩
    exact absurd (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi,
      Nat.mem_primeFactors.2 ⟨hp, hpi, hL c hc i hi⟩⟩) : p ∈ c.2.supp) hns
  rw [ite_eq_left_iff]
  exact fun hn => absurd hcond hn

/-! ### The background integral -/

/-- With pairwise distinct tree offsets modulo `p`, at most one vertex is active, so the tree
majorant is `1 − ∑_{v active} (1 − pwrW v)`. -/
theorem pwrM_eq_of_dist {B : ℝ} {n : ℕ} {b : ℕ → ℤ} {U : Finset ℕ} {p : ℕ}
    (hdist : ∀ v ∈ (lineTree n b).V, ∀ w ∈ (lineTree n b).V, v ≠ w → ¬ (p : ℤ) ∣ b v - b w)
    (z : ℤ) :
    pwrM B n b U p z = 1 - ∑ v ∈ (lineTree n b).V,
      (if (p : ℤ) ∣ z + b v then 1 - pwrW B (lineTree n b) U p v else 0) := by
  unfold pwrM
  by_cases hex : ∃ v ∈ (lineTree n b).V, (p : ℤ) ∣ z + b v
  · obtain ⟨v0, hv0, hd0⟩ := hex
    have huniq : ∀ w ∈ (lineTree n b).V, w ≠ v0 → ¬ (p : ℤ) ∣ z + b w := by
      intro w hw hne hdw
      apply hdist w hw v0 hv0 hne
      have := dvd_sub hdw hd0
      rwa [show z + b w - (z + b v0) = b w - b v0 by ring] at this
    rw [Finset.prod_eq_single v0 (fun w hw hne => by simp [huniq w hw hne])
        (fun h => absurd hv0 h),
      Finset.sum_eq_single v0 (fun w hw hne => by simp [huniq w hw hne]) (fun h => absurd hv0 h)]
    simp [hd0]
  · push Not at hex
    rw [Finset.prod_eq_one (fun v hv => by simp [hex v hv]),
      Finset.sum_eq_zero (fun v hv => by simp [hex v hv])]
    simp

/-- Summing over residues: each vertex is active at exactly one residue. -/
theorem pwr_sum_pwrM {B : ℝ} {n : ℕ} {b : ℕ → ℤ} {U : Finset ℕ} {p : ℕ} (hp0 : 0 < p)
    (hdist : ∀ v ∈ (lineTree n b).V, ∀ w ∈ (lineTree n b).V, v ≠ w → ¬ (p : ℤ) ∣ b v - b w) :
    ∑ a ∈ Finset.range p, pwrM B n b U p (a : ℤ) =
      p - ∑ v ∈ (lineTree n b).V, (1 - pwrW B (lineTree n b) U p v) := by
  rw [Finset.sum_congr rfl fun (a : ℕ) _ => pwrM_eq_of_dist (B := B) (U := U) hdist (a : ℤ),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have hc : ∀ a ∈ Finset.range p, (if (p : ℤ) ∣ (a : ℤ) + b v then
      1 - pwrW B (lineTree n b) U p v else 0) =
      (1 - pwrW B (lineTree n b) U p v) * (if (p : ℤ) ∣ (a : ℤ) + b v then 1 else 0) :=
    fun a _ => by split_ifs <;> simp
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, sum_range_ind_dvd_add hp0, mul_one]

/-- `∑_{v ∈ V} (1 − pwrW v) = S_a(T) − 1_{a=C} β_C (e^κ − 1) |U|`, the background exponent. -/
theorem pwr_sum_one_sub_pwrW {B : ℝ} {n : ℕ} {b : ℕ → ℤ} {U : Finset ℕ}
    (hU : U ⊆ goodOrigins n b) (p : ℕ) :
    ∑ v ∈ (lineTree n b).V, (1 - pwrW B (lineTree n b) U p v) = sBg (lineTree n b) B U p := by
  have hUV : U ⊆ (lineTree n b).V := fun u hu => (pwr_goodOrigin (hU hu)).1
  have hpt : ∀ v, 1 - pwrW B (lineTree n b) U p v =
      (1 - oaiBeta B p ^ (lineTree n b).nChild v) -
      (if p ∈ coreBand B ∧ v ∈ U then
        oaiBeta B p ^ (lineTree n b).nChild v * (Real.exp oaiKappa - 1) else 0) := by
    intro v; unfold pwrW; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun v _ => hpt v, Finset.sum_sub_distrib]
  unfold sBg sBand
  congr 1
  by_cases hpC : p ∈ coreBand B
  · simp only [hpC, true_and, ↓reduceIte]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hUV]
    have hc : ∀ u ∈ U, oaiBeta B p ^ (lineTree n b).nChild u * (Real.exp oaiKappa - 1) =
        (1 + oaiA)⁻¹ * (Real.exp oaiKappa - 1) := fun u hu => by
      rw [(pwr_goodOrigin (hU hu)).2.2.2.2, pow_one, pwr_beta_core hpC]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    ring
  · simp [hpC]
/-! ### The primewise bounds of Lemma 16.4 for primes without tree occurrences -/

/-- Primes without tree occurrences: every primewise factor is at most one. -/
theorem primeAvg_le_one_of_treeOcc_empty {h : ℕ} {B : ℝ} {n : ℕ} (sg : ℕ → Bool)
    (lab : ℕ → ℕ) (L : Finset (ℕ × PathSpec)) (U : Finset ℕ)
    (hU : U ⊆ goodOrigins n (pathOff h sg lab)) {lam : ℝ} (hlam : 1 ≤ lam) {p : ℕ}
    (hp : p ∈ bandSet B)
    (hocc : treeOcc (lineTree n (pathOff h sg lab)) lab p = ∅) :
    primeAvg h B n sg lab L (chargeSet n (pathOff h sg lab) U) lam p ≤ 1 := by
  have hp0 : 0 < p := (bandSet_prime hp).pos
  have hret := pwr_occ_ret hocc
  refine (pwr_primeAvg_le sg lab L _ hlam (pwrM B n (pathOff h sg lab) U p)
    (fun hC z => pwr_core_bound lab _ hU hC hret z)
    (fun hC z => pwr_center_bound lab _ U hp0 hC hret z)).trans ?_
  have hs : ∑ a ∈ Finset.range p, pwrM B n (pathOff h sg lab) U p a *
      listFac h (pathOff h sg lab) L p a ≤ ∑ a ∈ Finset.range p, (1 : ℝ) :=
    Finset.sum_le_sum fun a _ => pwr_mul_le_one (pwrM_le_one hU p a)
      (listFac_nonneg h _ L p a) (listFac_le_one h _ L p a)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  calc _ ≤ (p : ℝ)⁻¹ * p := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hpr.le)
    _ = 1 := inv_mul_cancel₀ hpr.ne'

/-- List primes off the line: qualification fixes one residue. -/
theorem primeAvg_le_inv_of_list {h : ℕ} {B : ℝ} {n : ℕ} (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) (hL : ∀ c ∈ L, ∀ i < c.2.m, c.2.lab i ≠ 0) (U : Finset ℕ)
    (hU : U ⊆ goodOrigins n (pathOff h sg lab)) {lam : ℝ} (hlam : 1 ≤ lam) {p : ℕ}
    (hp : p ∈ bandSet B) (hpl : p ∉ lineSupp n lab) (hpL : p ∈ listPrimes L) :
    primeAvg h B n sg lab L (chargeSet n (pathOff h sg lab) U) lam p ≤ (p : ℝ)⁻¹ := by
  -- nonzero list labels are not needed here: `p ∈ e.primeFactors` already gives `p ∣ e`
  have _ := hL
  have hp0 : 0 < p := (bandSet_prime hp).pos
  have hret := pwr_occ_ret (pwr_treeOcc_empty (h := h) (sg := sg) (bandSet_prime hp) hpl)
  refine (pwr_primeAvg_le sg lab L _ hlam (pwrM B n (pathOff h sg lab) U p)
    (fun hC z => pwr_core_bound lab _ hU hC hret z)
    (fun hC z => pwr_center_bound lab _ U hp0 hC hret z)).trans ?_
  obtain ⟨e, he⟩ := pwr_listFac_le_ind h (pathOff h sg lab) hpL
  have hs : ∑ a ∈ Finset.range p, pwrM B n (pathOff h sg lab) U p a *
      listFac h (pathOff h sg lab) L p a ≤
        ∑ a ∈ Finset.range p, (if (p : ℤ) ∣ (a : ℤ) + e then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun a _ => ?_
    calc _ ≤ 1 * listFac h (pathOff h sg lab) L p a :=
          mul_le_mul_of_nonneg_right (pwrM_le_one hU p a) (listFac_nonneg h _ L p a)
      _ ≤ _ := by rw [one_mul]; exact he a
  rw [sum_range_ind_dvd_add hp0] at hs
  calc _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg p))
    _ = (p : ℝ)⁻¹ := mul_one _

/-- (16.7): background primes with pairwise distinct tree offsets modulo `p`. -/
theorem primeAvg_le_background {h : ℕ} {B : ℝ} {n : ℕ} (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) (hL : ∀ c ∈ L, ∀ i < c.2.m, c.2.lab i ≠ 0) (U : Finset ℕ)
    (hU : U ⊆ goodOrigins n (pathOff h sg lab)) {lam : ℝ} (hlam : 1 ≤ lam) {p : ℕ}
    (hp : p ∈ bandSet B) (hpl : p ∉ lineSupp n lab) (hpL : p ∉ listPrimes L)
    (hdist : ∀ v ∈ (lineTree n (pathOff h sg lab)).V, ∀ w ∈ (lineTree n (pathOff h sg lab)).V,
      v ≠ w → ¬ (p : ℤ) ∣ pathOff h sg lab v - pathOff h sg lab w) :
    primeAvg h B n sg lab L (chargeSet n (pathOff h sg lab) U) lam p ≤
      1 - sBg (lineTree n (pathOff h sg lab)) B U p / p := by
  have hp0 : 0 < p := (bandSet_prime hp).pos
  have hret := pwr_occ_ret (pwr_treeOcc_empty (h := h) (sg := sg) (bandSet_prime hp) hpl)
  refine (pwr_primeAvg_le sg lab L _ hlam (pwrM B n (pathOff h sg lab) U p)
    (fun hC z => pwr_core_bound lab _ hU hC hret z)
    (fun hC z => pwr_center_bound lab _ U hp0 hC hret z)).trans (le_of_eq ?_)
  have hLf := pwr_listFac_eq_one h (pathOff h sg lab) hL (bandSet_prime hp) hpL
  simp only [hLf, mul_one]
  rw [pwr_sum_pwrM hp0 hdist, pwr_sum_one_sub_pwrW hU]
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
  rw [mul_sub, inv_mul_cancel₀ hpr, div_eq_inv_mul]

/-! ### The background exponent -/

theorem sBg_nonneg {n : ℕ} {b : ℕ → ℤ} {B : ℝ} {U : Finset ℕ} (hU : U ⊆ goodOrigins n b)
    (p : ℕ) : 0 ≤ sBg (lineTree n b) B U p := by
  rw [← pwr_sum_one_sub_pwrW hU]
  exact Finset.sum_nonneg fun v _ => sub_nonneg.2 (pwrW_le_one hU p v)

theorem sBg_le_card {n : ℕ} {b : ℕ → ℤ} {B : ℝ} (U : Finset ℕ) (p : ℕ) :
    sBg (lineTree n b) B U p ≤ ((lineTree n b).V.card : ℝ) := by
  unfold sBg sBand
  have h1 : ∑ v ∈ (lineTree n b).V, (1 - oaiBeta B p ^ (lineTree n b).nChild v) ≤
      ((lineTree n b).V.card : ℝ) := by
    calc _ ≤ ∑ v ∈ (lineTree n b).V, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
          have := pow_pos (oaiBeta_pos B p) ((lineTree n b).nChild v); linarith
      _ = _ := by simp
  have h2 : 0 ≤ (if p ∈ coreBand B then
      (1 + oaiA)⁻¹ * (Real.exp oaiKappa - 1) * (U.card : ℝ) else 0) := by
    split_ifs
    · have hA := one_le_oaiA
      have he := Real.one_le_exp pwr_kappa_pos.le
      exact mul_nonneg (mul_nonneg (inv_nonneg.2 (by linarith)) (by linarith))
        (Nat.cast_nonneg _)
    · exact le_rfl
  linarith

/-! ### Combining the primewise bounds -/

/-- Combining primewise bounds: exceptional primes keep their bound `g p`, the others
contribute `exp(−s_p/p)`. -/
theorem prod_le_of_primewise {P Ex : Finset ℕ} (f g s : ℕ → ℝ) {S0 : ℝ}
    (hP0 : ∀ p ∈ P, 0 < p) (hf0 : ∀ p ∈ P, 0 ≤ f p) (hg0 : ∀ p, 0 ≤ g p)
    (hEx : ∀ p ∈ P, p ∈ Ex → f p ≤ g p) (hbg : ∀ p ∈ P, p ∉ Ex → f p ≤ 1 - s p / p)
    (hs0 : ∀ p ∈ P, 0 ≤ s p) (hsS : ∀ p ∈ P, s p ≤ S0) :
    ∏ p ∈ P, f p ≤ Real.exp (S0 * ∑ p ∈ P ∩ Ex, (p : ℝ)⁻¹) *
      Real.exp (-∑ p ∈ P, s p / p) * ∏ p ∈ P ∩ Ex, g p := by
  -- `1 − x ≤ e^{−x}` holds for every real `x`, so the sign of `s` is not needed
  have _ := hs0
  have h1 : ∏ p ∈ P ∩ Ex, f p ≤ ∏ p ∈ P ∩ Ex, g p :=
    Finset.prod_le_prod₀ (fun p hp => hf0 p (Finset.mem_inter.1 hp).1)
      (fun p hp => hEx p (Finset.mem_inter.1 hp).1 (Finset.mem_inter.1 hp).2)
  have h2 : ∏ p ∈ P \ Ex, f p ≤ Real.exp (-∑ p ∈ P \ Ex, s p / p) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp => hf0 p (Finset.mem_sdiff.1 hp).1) (fun p hp => ?_)
    obtain ⟨hpP, hpE⟩ := Finset.mem_sdiff.1 hp
    calc f p ≤ 1 - s p / p := hbg p hpP hpE
      _ ≤ Real.exp (-(s p / p)) := by have := Real.add_one_le_exp (-(s p / p)); linarith
  have h3 : ∑ p ∈ P ∩ Ex, s p / p ≤ S0 * ∑ p ∈ P ∩ Ex, (p : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpP := (Finset.mem_inter.1 hp).1
    have hp' : (0 : ℝ) < p := by exact_mod_cast hP0 p hpP
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hsS p hpP) (inv_nonneg.2 hp'.le)
  have hsplit : ∑ p ∈ P, s p / p = ∑ p ∈ P ∩ Ex, s p / p + ∑ p ∈ P \ Ex, s p / p :=
    (Finset.sum_inter_add_sum_sdiff P Ex _).symm
  have hexp : Real.exp (-∑ p ∈ P \ Ex, s p / p) ≤
      Real.exp (S0 * ∑ p ∈ P ∩ Ex, (p : ℝ)⁻¹) * Real.exp (-∑ p ∈ P, s p / p) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by rw [hsplit]; linarith)
  rw [← Finset.prod_inter_mul_prod_sdiff P Ex f]
  have hg : 0 ≤ ∏ p ∈ P ∩ Ex, g p := Finset.prod_nonneg fun p _ => hg0 p
  have hfE : 0 ≤ ∏ p ∈ P \ Ex, f p :=
    Finset.prod_nonneg fun p hp => hf0 p (Finset.mem_sdiff.1 hp).1
  calc (∏ p ∈ P ∩ Ex, f p) * ∏ p ∈ P \ Ex, f p ≤
        (∏ p ∈ P ∩ Ex, g p) * Real.exp (-∑ p ∈ P \ Ex, s p / p) := mul_le_mul h1 h2 hfE hg
    _ ≤ (∏ p ∈ P ∩ Ex, g p) * (Real.exp (S0 * ∑ p ∈ P ∩ Ex, (p : ℝ)⁻¹) *
        Real.exp (-∑ p ∈ P, s p / p)) := mul_le_mul_of_nonneg_left hexp hg
    _ = _ := by ring

/-! ### Collision primes -/

theorem pwr_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- The reciprocal mass of the primes of `S` dividing one of the nonzero differences
`b v − b w`, `v ≠ w ∈ V`, for an arbitrary finite set `V` on which `b` is injective. -/
theorem pwr_sum_inv_collision_aux {B : ℝ} (hB : 1 ≤ B) (V : Finset ℕ) (b : ℕ → ℤ) (R : ℝ)
    (hinj : ∀ v ∈ V, ∀ w ∈ V, b v = b w → v = w)
    (hR : ∀ v ∈ V, ∀ w ∈ V, |((b v - b w : ℤ) : ℝ)| ≤ R) (hR1 : 1 ≤ R) :
    ∑ p ∈ (bandSet B).filter (fun p : ℕ => ∃ v ∈ V, ∃ w ∈ V, v ≠ w ∧ (p : ℤ) ∣ b v - b w),
        (p : ℝ)⁻¹ ≤ (V.card : ℝ) ^ 2 * Real.log R / (B ^ (1 - oaiEps) * oaiP0 B) := by
  have hDpos : 0 < B ^ (1 - oaiEps) * oaiP0 B :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
  set D := B ^ (1 - oaiEps) * oaiP0 B with hD
  set pairs := (V ×ˢ V).filter (fun x : ℕ × ℕ => x.1 ≠ x.2) with hpairs
  have hsub : (bandSet B).filter (fun p : ℕ => ∃ v ∈ V, ∃ w ∈ V, v ≠ w ∧ (p : ℤ) ∣ b v - b w) ⊆
      pairs.biUnion (fun x : ℕ × ℕ => (bandSet B).filter
        (fun p : ℕ => (p : ℤ) ∣ b x.1 - b x.2)) := by
    intro p hp
    obtain ⟨hpS, v, hv, w, hw, hne, hd⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_biUnion.2 ⟨(v, w), Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨hv, hw⟩, hne⟩, Finset.mem_filter.2 ⟨hpS, hd⟩⟩
  have hinv : ∀ p : ℕ, (0 : ℝ) ≤ (p : ℝ)⁻¹ := fun p => inv_nonneg.2 (Nat.cast_nonneg p)
  have hpair : ∀ x ∈ pairs, ∑ p ∈ (bandSet B).filter (fun p : ℕ => (p : ℤ) ∣ b x.1 - b x.2),
      (p : ℝ)⁻¹ ≤ Real.log R / D := by
    intro x hx
    obtain ⟨hxV, hne⟩ := Finset.mem_filter.1 hx
    obtain ⟨hv, hw⟩ := Finset.mem_product.1 hxV
    have hZ : b x.1 - b x.2 ≠ 0 := sub_ne_zero.2 (fun h => hne (hinj _ hv _ hw h))
    refine (sum_inv_bandSet_dvd_le hB hZ).trans ?_
    refine div_le_div_of_nonneg_right ?_ hDpos.le
    exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 hZ)) (hR _ hv _ hw)
  have hcard : (pairs.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by
    have : pairs.card ≤ V.card ^ 2 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, sq])
    exact_mod_cast this
  have hlog : 0 ≤ Real.log R / D := div_nonneg (Real.log_nonneg hR1) hDpos.le
  calc _ ≤ ∑ p ∈ pairs.biUnion (fun x : ℕ × ℕ => (bandSet B).filter
          (fun p : ℕ => (p : ℤ) ∣ b x.1 - b x.2)), (p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hinv p)
    _ ≤ ∑ x ∈ pairs, ∑ p ∈ (bandSet B).filter (fun p : ℕ => (p : ℤ) ∣ b x.1 - b x.2),
          (p : ℝ)⁻¹ := pwr_sum_biUnion_le _ _ _ hinv
    _ ≤ ∑ x ∈ pairs, Real.log R / D := Finset.sum_le_sum hpair
    _ = pairs.card * (Real.log R / D) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (V.card : ℝ) ^ 2 * (Real.log R / D) := mul_le_mul_of_nonneg_right hcard hlog
    _ = _ := by rw [mul_div_assoc]

/-- The reciprocal mass of the collision primes, summed over natural numbers. -/
theorem pwr_sum_inv_collision_le_nat {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (b : ℕ → ℤ) (R : ℝ)
    (hR : ∀ v ∈ (lineTree n b).V, ∀ w ∈ (lineTree n b).V, |((b v - b w : ℤ) : ℝ)| ≤ R)
    (hR1 : 1 ≤ R) :
    ∑ p ∈ (bandSet B).filter (fun p : ℕ => ∃ v ∈ (lineTree n b).V,
        ∃ w ∈ (lineTree n b).V, v ≠ w ∧ (p : ℤ) ∣ b v - b w), (p : ℝ)⁻¹ ≤
      ((lineTree n b).V.card : ℝ) ^ 2 * Real.log R / (B ^ (1 - oaiEps) * oaiP0 B) :=
  pwr_sum_inv_collision_aux hB _ b R (fun _ hv _ hw h => lineTree_inj hv hw h) hR hR1

/-- The reciprocal mass of the collision primes. (As written, the binder `p` of the filter is
elaborated in `ℤ`, over the image of `bandSet B` in `ℤ`; the proof reduces to the version over
`ℕ`, `pwr_sum_inv_collision_le_nat`.) -/
theorem sum_inv_collision_le {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (b : ℕ → ℤ) (R : ℝ)
    (hR : ∀ v ∈ (lineTree n b).V, ∀ w ∈ (lineTree n b).V, |((b v - b w : ℤ) : ℝ)| ≤ R)
    (hR1 : 1 ≤ R) :
    ∑ p ∈ (bandSet B).filter (fun p => ∃ v ∈ (lineTree n b).V, ∃ w ∈ (lineTree n b).V,
        v ≠ w ∧ (p : ℤ) ∣ b v - b w), (p : ℝ)⁻¹ ≤
      ((lineTree n b).V.card : ℝ) ^ 2 * Real.log R / (B ^ (1 - oaiEps) * oaiP0 B) := by
  refine le_of_eq_of_le ?_ (pwr_sum_inv_collision_le_nat hB b R hR hR1)
  refine Finset.sum_nbij' (fun p : ℤ => p.toNat) (fun a : ℕ => (a : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    simp at hx
    obtain ⟨⟨a, ha, rfl⟩, hP⟩ := hx
    simp only [Int.toNat_natCast]
    exact ⟨ha, hP⟩
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    simpa using ha
  · intro x hx
    simp only [Finset.mem_filter] at hx
    simp at hx
    obtain ⟨⟨a, -, rfl⟩, -⟩ := hx
    simp
  · intro a _
    simp
  · intro x hx
    simp only [Finset.mem_filter] at hx
    simp at hx
    obtain ⟨⟨a, -, rfl⟩, -⟩ := hx
    simp

end

end GelfondSarnak.Morphic
