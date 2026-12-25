import GelfondSarnak.Morphic.OAIMainTermDefs
import GelfondSarnak.Morphic.OAIPrimewiseFactor
import GelfondSarnak.Morphic.OAIPrimewiseFixed
import GelfondSarnak.Morphic.OAIPrimewiseFree
import GelfondSarnak.Morphic.OAIPrimewiseRest
import GelfondSarnak.Morphic.OAITokenBound
import GelfondSarnak.Morphic.OAIListSum
import GelfondSarnak.Morphic.OAIPivotFacts
import GelfondSarnak.Morphic.OAIExceptionalClass

/-!
# OAI Lemma 16.4 for one line, summed over the attached lists

OAI, Lemma 16.4: "Uniformly over retained lines, lists and assigned records,
`I(R) ≤ exp{o(1) − κ(v_C − T√v_C)(r_* + |U|)} × exp{−v_C S_C(T) − v_Z S_Z(T) + v_C β_C(e^κ − 1)|U|}
× ∏_{p distinct, p in tree or list} 1/p ∏_{tagged tokens} weight ∏_{untagged tokens (a,Q)} ũ_a(Q)`.
(16.5) Primes occurring only on returns need not appear in the product over tree or list primes.
The `o(1)` tends to zero as `B` tends to infinity, uniformly in the line, list and record, with
`h, τ, C₀, T` and the constants in (10.1) fixed."

OAI, proof of Lemma 16.4: "For offset collisions we use the bound one. A prime occurring only on
a return divides the nonzero difference between that return's two distinct vertices, so is
automatically one of these collision primes. It entails no independently chosen prime slot.
The omitted background primes are tree or list primes, or divide one of the `O(ℓ²)` nonzero
differences of size `O(ℓH)`. There are `O(B log B)` tree and list slots. Since every prime is at
least `P₀` and `log(ℓH + 2) = O(B + log B)`, their reciprocal mass, multiplied by `ℓ + 1`, is
`o(1)`, uniformly in the valid assignment. For example each nonzero difference has at most
`log(O(ℓH) + 2)/log P₀` prime divisors from `S`. Using `1 − x ≤ e^{−x}` in (16.7) and restoring
the omitted harmonic masses gives the remaining exponent in (16.5), with an `o(1)` error. The
numerator in (16.7) is nonnegative, since at every charged vertex `β_C e^κ ≤ 1`. [...]
Combining the primewise bounds proves the lemma."

## Lean form

Fix a line `(ε, e)` of length `n = ℓ`, write `lab = extLab e`, `b = pathOff h (extSgn ε) lab`,
`T₀ = lineTree n b`, `U = chargedSet` (the charged good origins), `Ch = chargeSet n b U` and
`λ = B²` (Rankin parameter), `N = N_exc`.

* `mtl_mainLL_le_list` (one list `L`): `mainLL ≤ 2 λ^N · lineWeight · ∏_{q ∈ Π(L) ∖ lineSupp} q⁻¹`.
  It combines the factorization `mainLL_le_prod_primeAvg` with `prod_le_of_primewise`. The
  exceptional primes are `Ex = lineSupp ∪ Π(L) ∪ Coll` (`Coll`: primes of `S` dividing a nonzero
  difference of tree offsets); on them the primewise bound is
  `g p = optW_p(o_p) · (p⁻¹ if p is a list prime off the line, else 1)` (fixed tree primes:
  `primeAvg_le_optW_fixed`, nonfixed center tree primes: `primeAvg_le_optW_free`, primes without
  tree occurrence: `primeAvg_le_inv_of_list`, `primeAvg_le_one_of_treeOcc_empty`); the other
  primes have the background bound (16.7) `primeAvg_le_background`. The restored harmonic mass
  `exp((ℓ + 1) ∑_{p ∈ S ∩ Ex} 1/p)` is at most `2` for large `B` (this is the `o(1)` of (16.5)):
  `|lineSupp| ≤ ℓJ`, `|Π(L)| ≤ t₀(LJ + 1)`, the collision primes have reciprocal mass at most
  `(ℓ + 1)² log R / P₀` with `R = 4ℓh e^{C₀B} + 1` (`pwr_sum_inv_collision_le_nat`), every prime of
  `S` exceeds `P₀ = exp(B^{1−ε})` (`mtl_numerics`).
* `sum_lists_le_lineWeight`: summing over the lists of fewer than `t₀` entries with
  `sum_lowLists_le` (the paid set is `lineSupp`, of size at most `ℓJ`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-! ### Numerics -/

/-- `P₀ = exp(B^{1−ε})` beats every fixed multiple of `B⁵`. -/
theorem mtl_exp_dominates (K : ℝ) : ∀ᶠ B : ℝ in atTop, K * B ^ 5 ≤ oaiP0 B := by
  have hδ : 0 < 1 - oaiEps := by unfold oaiEps; norm_num
  have hK1 : 0 < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (isLittleO_log_rpow_atTop hδ).def (by norm_num : (0 : ℝ) < 1 / 10),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop (2 * Real.log (max K 1))] with B hB1 hlog hbig
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogB,
    abs_of_nonneg (Real.rpow_nonneg hB0.le _)] at hlog
  have hpos : 0 < max K 1 * B ^ 5 := by positivity
  have h1 : K * B ^ 5 ≤ max K 1 * B ^ 5 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine h1.trans ?_
  unfold oaiP0
  rw [← Real.log_le_iff_le_exp hpos, Real.log_mul hK1.ne' (by positivity), Real.log_pow]
  push_cast
  linarith

/-- The numerics of the exceptional primes: for large `B`, `h + 2ℓ < P₀` and
`(ℓ + 1)(ℓJ + t₀(LJ + 1) + (ℓ + 1)² log(4ℓh e^{C₀B} + 1))/P₀ ≤ log 2`. -/
theorem mtl_numerics (h : ℕ) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∀ᶠ B : ℝ in atTop,
    1 ≤ B ∧ (h : ℝ) + 2 * (oaiEll B : ℝ) < oaiP0 B ∧
    ((oaiEll B : ℝ) + 1) * (((oaiEll B : ℝ) * oaiJ C₀ B +
        oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) + ((oaiEll B : ℝ) + 1) ^ 2 *
          Real.log (4 * oaiEll B * h * Real.exp (C₀ * B) + 1)) / oaiP0 B) ≤ Real.log 2 := by
  set M : ℝ := C₀ + h + 1 with hM
  filter_upwards [eventually_ge_atTop (1 : ℝ), mtl_exp_dominates (8 * (2 * M) ^ 5)] with B hB1 hK
  have hB0 : 0 < B := by linarith
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hM2 : 2 ≤ M := by rw [hM]; linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 2 * M * B := ⟨_, rfl⟩
  have hm1 : 4 * B ≤ m := by rw [hm]; nlinarith
  have hm4 : 4 ≤ m := by linarith
  -- the individual quantities
  set x : ℝ := (oaiEll B : ℝ) with hx
  set j : ℝ := (oaiJ C₀ B : ℝ) with hj
  set t : ℝ := (oaiT0 B : ℝ) with ht
  set l : ℝ := (oaiSpecLen B : ℝ) with hl
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hj0 : 0 ≤ j := Nat.cast_nonneg _
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have hxB : x ≤ 2 * B := by
    rw [hx]; unfold oaiEll; push_cast
    have := Nat.floor_le hB0.le; linarith
  have hlogB : Real.log B ≤ B := by have := Real.log_le_sub_one_of_pos hB0; linarith
  have hjB : j ≤ C₀ * B + 1 := by
    have := oaiJ_le (by linarith : (0 : ℝ) ≤ C₀) hB1
    have : C₀ * Real.log B ≤ C₀ * B := mul_le_mul_of_nonneg_left hlogB (by linarith)
    linarith
  have htB : t ≤ B + 1 := by
    have h1 : B ^ (4 * oaiEps) ≤ B := by
      calc B ^ (4 * oaiEps) ≤ B ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiEps; norm_num)
        _ = B := Real.rpow_one B
    have h2 := Nat.ceil_lt_add_one (Real.rpow_nonneg hB0.le (4 * oaiEps))
    rw [ht]; unfold oaiT0; linarith
  have hlB : l ≤ B := by
    have h1 : B ^ (1 - oaiRho) ≤ B := by
      calc B ^ (1 - oaiRho) ≤ B ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiRho; norm_num)
        _ = B := Real.rpow_one B
    have h2 := Nat.floor_le (Real.rpow_nonneg hB0.le (1 - oaiRho))
    rw [hl]; unfold oaiSpecLen; linarith
  set r : ℝ := Real.log (4 * x * h * Real.exp (C₀ * B) + 1) with hr
  have hE1 : 1 ≤ Real.exp (C₀ * B) := Real.one_le_exp (by positivity)
  have hR0 : 0 ≤ 4 * x * h * Real.exp (C₀ * B) := by positivity
  have hr0 : 0 ≤ r := Real.log_nonneg (by linarith)
  have hrB : r ≤ (8 * h + C₀) * B := by
    have hR : 4 * x * h * Real.exp (C₀ * B) + 1 ≤ (4 * x * h + 1) * Real.exp (C₀ * B) := by
      nlinarith
    have hpos : 0 < 4 * x * h * Real.exp (C₀ * B) + 1 := by positivity
    have h1 : r ≤ Real.log (4 * x * h + 1) + C₀ * B := by
      calc r ≤ Real.log ((4 * x * h + 1) * Real.exp (C₀ * B)) := Real.log_le_log hpos hR
        _ = Real.log (4 * x * h + 1) + C₀ * B := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have h2 : Real.log (4 * x * h + 1) ≤ 4 * x * h := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * x * h + 1 by positivity)
      linarith
    have h3 : 4 * x * h ≤ 8 * h * B := by nlinarith
    linarith
  clear_value x j t l r
  -- comparison with `m = 2MB`
  have hxm : x + 1 ≤ m := by linarith
  have hjm : j ≤ m := by rw [hm]; nlinarith
  have htm : t ≤ m := by linarith
  have hlm : l ≤ m := by linarith
  have hrm : r ≤ m ^ 2 := by
    have h1 : (8 * h + C₀) * B ≤ (8 * h + C₀) * B ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h2 : 8 * h + C₀ ≤ 4 * M ^ 2 := by rw [hM]; nlinarith
    have h3 : (8 * h + C₀) * B ^ 2 ≤ 4 * M ^ 2 * B ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    calc r ≤ 4 * M ^ 2 * B ^ 2 := by linarith
      _ = m ^ 2 := by rw [hm]; ring
  have hstuff : x * j + t * (l * j + 1) + (x + 1) ^ 2 * r ≤ 4 * m ^ 4 := by
    have h1 : x * j ≤ m * m := mul_le_mul (by linarith) hjm hj0 (by linarith)
    have hlj : l * j ≤ m * m := mul_le_mul hlm hjm hj0 (by linarith)
    have h2 : t * (l * j + 1) ≤ m * (m * m + 1) :=
      mul_le_mul htm (by linarith) (by positivity) (by linarith)
    have h3 : (x + 1) ^ 2 * r ≤ m ^ 2 * m ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) hxm 2) hrm hr0 (by positivity)
    have h4 : m * m + m * (m * m + 1) + m ^ 2 * m ^ 2 ≤ 4 * m ^ 4 := by
      have e1 : m * m ≤ m ^ 4 := by
        calc m * m = m ^ 2 := by ring
          _ ≤ m ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have e2 : m * (m * m) ≤ m ^ 4 := by
        calc m * (m * m) = m ^ 3 := by ring
          _ ≤ m ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have e3 : m ≤ m ^ 4 := by
        calc m = m ^ 1 := (pow_one m).symm
          _ ≤ m ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have e4 : m ^ 2 * m ^ 2 = m ^ 4 := by ring
      have e5 : m * (m * m + 1) = m * (m * m) + m := by ring
      linarith
    linarith
  have hK' : 8 * m ^ 5 ≤ oaiP0 B := by
    calc 8 * m ^ 5 = 8 * (2 * M) ^ 5 * B ^ 5 := by rw [hm]; ring
      _ ≤ oaiP0 B := hK
  have hP0 : 0 < oaiP0 B := Real.exp_pos _
  have hm5 : m ≤ m ^ 5 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hm5pos : 0 < m ^ 5 := by positivity
  refine ⟨hB1, ?_, ?_⟩
  · have : (h : ℝ) + 2 * x ≤ m := by
      have e1 : (h : ℝ) ≤ h * B := le_mul_of_one_le_right hh0 hB1
      have e2 : B ≤ C₀ * B := le_mul_of_one_le_left hB0.le hC₀
      have e3 : m = 2 * (C₀ * B) + 2 * (h * B) + 2 * B := by rw [hm, hM]; ring
      rw [e3]; linarith
    linarith
  · have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    refine le_trans ?_ hlog2
    rw [mul_div_assoc', div_le_iff₀ hP0]
    have : (x + 1) * (x * j + t * (l * j + 1) + (x + 1) ^ 2 * r) ≤ m * (4 * m ^ 4) :=
      mul_le_mul hxm hstuff (by positivity) (by linarith)
    have e : m * (4 * m ^ 4) = 4 * m ^ 5 := by ring
    linarith

/-! ### Elementary facts -/

/-- Primewise averages are nonnegative (for `λ ≥ 0`): core local factors, charges and list
factors are nonnegative, the other branches carry absolute values. -/
theorem mtl_primeAvg_nonneg (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) (Ch : Finset (ℕ × ℕ)) {lam : ℝ} (hlam : 0 ≤ lam) (p : ℕ) :
    0 ≤ primeAvg h B n sg lab L Ch lam p := by
  unfold primeAvg
  have hl : ∀ k : ℕ, 0 ≤ lam⁻¹ ^ k := fun k => pow_nonneg (inv_nonneg.2 hlam) k
  split_ifs with hC hF
  · refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun a _ => ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (hl _) (chFac_nonneg lab _ Ch p a))
      (pwf_locFac_nonneg_core hC _)) (listFac_nonneg h _ L p a)
  · refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun a _ => ?_)
    exact mul_nonneg (mul_nonneg (hl _) (abs_nonneg _)) (listFac_nonneg h _ L p a)
  · exact mul_nonneg (hl _) (abs_nonneg _)

/-- The weight of a line is nonnegative. -/
theorem mtl_lineWeight_nonneg (n h : ℕ) (B : ℝ) (D : Finset ℕ) (ε : Fin n → Bool)
    (e : Fin n → D) {lam : ℝ} (hlam : 0 < lam) (ch : ℝ) :
    0 ≤ lineWeight n h B D ε e lam ch := by
  unfold lineWeight
  exact mul_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le)
    (Finset.prod_nonneg fun p _ => optW_nonneg _ _ _ _ hlam _ _)

/-- A prime with a tree occurrence is a prime of the line. -/
theorem mtl_mem_lineSupp {n : ℕ} {b : ℕ → ℤ} {lab : ℕ → ℕ} (hlab0 : ∀ i < n, lab i ≠ 0)
    {p : ℕ} (hp : p.Prime) (hocc : treeOcc (lineTree n b) lab p ≠ ∅) : p ∈ lineSupp n lab := by
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 hocc
  unfold treeOcc at hc
  obtain ⟨hcV, hpc⟩ := Finset.mem_filter.1 hc
  obtain ⟨hc0, hcV⟩ := Finset.mem_erase.1 hcV
  have hcn := (mem_lineTree_V.1 hcV).1
  have hi : c - 1 < n := by omega
  exact Finset.mem_biUnion.2
    ⟨c - 1, Finset.mem_range.2 hi, Nat.mem_primeFactors.2 ⟨hp, hpc, hlab0 _ hi⟩⟩

/-- A line of length `n` with labels of at most `J` prime factors has at most `nJ` primes. -/
theorem mtl_card_lineSupp_le {B : ℝ} {D : Finset ℕ} {J n : ℕ} (hD : LabelsOK B D J)
    {lab : ℕ → ℕ} (hlab : ∀ i < n, lab i ∈ D) : (lineSupp n lab).card ≤ n * J := by
  unfold lineSupp
  calc _ ≤ ∑ i ∈ Finset.range n, ((lab i).primeFactors).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range n, J :=
        Finset.sum_le_sum fun i hi => (hD _ (hlab i (Finset.mem_range.1 hi))).2.2
    _ = n * J := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- The primes of a list of valid specifications lie in `S`. -/
theorem mtl_listPrimes_subset {h : ℕ} {B : ℝ} {Lmax : ℕ} {D : Finset ℕ}
    (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) {L : Finset (ℕ × PathSpec)}
    (hL : ∀ c ∈ L, c.2.Valid h B Lmax D) : listPrimes L ⊆ bandSet B := by
  intro q hq
  obtain ⟨c, hc, hqc⟩ := Finset.mem_biUnion.1 hq
  have hv := hL c hc
  unfold PathSpec.supp at hqc
  rcases Finset.mem_insert.1 hqc with rfl | hq'
  · exact hv.2.2.2.2.1
  · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.1 hq'
    exact hband _ (hv.2.2.1 i (Finset.mem_range.1 hi)) hqi

/-- The offsets of a line are bounded by the sum of the steps. -/
theorem mtl_abs_pathOff_le (h : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ) {n v : ℕ} (hv : v ≤ n) :
    |((pathOff h sg lab v : ℤ) : ℝ)| ≤ ∑ i ∈ Finset.range n, (h : ℝ) * lab i := by
  unfold pathOff
  push_cast
  calc |∑ i ∈ Finset.range v, (oaiSgn (sg i) : ℝ) * h * lab i|
      ≤ ∑ i ∈ Finset.range v, |(oaiSgn (sg i) : ℝ) * h * lab i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range v, (h : ℝ) * lab i := Finset.sum_congr rfl fun i _ => by
        have hs : |(oaiSgn (sg i) : ℝ)| = 1 := by unfold oaiSgn; split_ifs <;> simp
        rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (Nat.cast_nonneg h),
          abs_of_nonneg (Nat.cast_nonneg (lab i))]
    _ ≤ ∑ i ∈ Finset.range n, (h : ℝ) * lab i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hv)
          fun i _ _ => by positivity

/-! ### The exceptional primes -/

/-- The collision primes: primes of `S` dividing a nonzero difference of tree offsets. -/
def mtlColl (B : ℝ) (n : ℕ) (b : ℕ → ℤ) : Finset ℕ :=
  (bandSet B).filter (fun p : ℕ => ∃ v ∈ (lineTree n b).V, ∃ w ∈ (lineTree n b).V,
    v ≠ w ∧ (p : ℤ) ∣ b v - b w)

/-- The reciprocal mass of the exceptional primes `S ∩ (A ∪ Coll)`:
at most `(|A| + (n + 1)² log R)/P₀`. -/
theorem mtl_exc_mass {B : ℝ} (hB1 : 1 ≤ B) {n : ℕ} (b : ℕ → ℤ) (A : Finset ℕ) (R : ℝ)
    (hR : ∀ v ∈ (lineTree n b).V, ∀ w ∈ (lineTree n b).V, |((b v - b w : ℤ) : ℝ)| ≤ R)
    (hR1 : 1 ≤ R) :
    ∑ p ∈ bandSet B ∩ (A ∪ mtlColl B n b), (p : ℝ)⁻¹ ≤
      ((A.card : ℝ) + ((n : ℝ) + 1) ^ 2 * Real.log R) / oaiP0 B := by
  have hP0 : 0 < oaiP0 B := Real.exp_pos _
  have hinv : ∀ p : ℕ, (0 : ℝ) ≤ (p : ℝ)⁻¹ := fun p => inv_nonneg.2 (Nat.cast_nonneg p)
  have hsub : bandSet B ∩ (A ∪ mtlColl B n b) ⊆ (bandSet B ∩ A) ∪ mtlColl B n b := by
    intro p hp
    simp only [Finset.mem_inter, Finset.mem_union] at hp ⊢
    tauto
  have h1 : ∑ p ∈ bandSet B ∩ A, (p : ℝ)⁻¹ ≤ (A.card : ℝ) / oaiP0 B := by
    calc _ ≤ ∑ _p ∈ bandSet B ∩ A, (oaiP0 B)⁻¹ := Finset.sum_le_sum fun p hp =>
          inv_anti₀ hP0 (oaiP0_lt_of_mem_bandSet' hB1 (Finset.mem_inter.1 hp).1).le
      _ = ((bandSet B ∩ A).card : ℝ) * (oaiP0 B)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * (oaiP0 B)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
            (inv_nonneg.2 hP0.le)
      _ = _ := (div_eq_mul_inv _ _).symm
  have h2 : ∑ p ∈ mtlColl B n b, (p : ℝ)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 * Real.log R / oaiP0 B := by
    refine (pwr_sum_inv_collision_le_nat hB1 b R hR hR1).trans ?_
    have hV : ((lineTree n b).V.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast tkb_card_V_le n b
    have hlog : 0 ≤ Real.log R := Real.log_nonneg hR1
    have hBe : 1 ≤ B ^ (1 - oaiEps) := Real.one_le_rpow hB1 (by unfold oaiEps; norm_num)
    have hD : oaiP0 B ≤ B ^ (1 - oaiEps) * oaiP0 B := le_mul_of_one_le_left hP0.le hBe
    rw [div_le_div_iff₀ (by positivity) hP0]
    have e1 : ((lineTree n b).V.card : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hV 2
    calc ((lineTree n b).V.card : ℝ) ^ 2 * Real.log R * oaiP0 B
        ≤ ((n : ℝ) + 1) ^ 2 * Real.log R * oaiP0 B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e1 hlog) hP0.le
      _ ≤ ((n : ℝ) + 1) ^ 2 * Real.log R * (B ^ (1 - oaiEps) * oaiP0 B) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
  calc ∑ p ∈ bandSet B ∩ (A ∪ mtlColl B n b), (p : ℝ)⁻¹
      ≤ ∑ p ∈ (bandSet B ∩ A) ∪ mtlColl B n b, (p : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hinv p
    _ ≤ ∑ p ∈ bandSet B ∩ A, (p : ℝ)⁻¹ + ∑ p ∈ mtlColl B n b, (p : ℝ)⁻¹ := by
        have := Finset.sum_union_inter (s₁ := bandSet B ∩ A) (s₂ := mtlColl B n b)
          (f := fun p : ℕ => (p : ℝ)⁻¹)
        have h0 : 0 ≤ ∑ p ∈ (bandSet B ∩ A) ∩ mtlColl B n b, (p : ℝ)⁻¹ :=
          Finset.sum_nonneg fun p _ => hinv p
        linarith
    _ ≤ _ := by rw [add_div]; linarith

/-- Combining the exceptional bounds: the product of `g p = optW_p(o_p) · (p⁻¹ or 1)` over the
exceptional primes is `∏_{p∈S} optW_p(o_p) · ∏_{q ∈ Π(L) ∖ lineSupp} q⁻¹`. -/
theorem mtl_prod_g_eq {n : ℕ} {b : ℕ → ℤ} {B : ℝ} {U : Finset ℕ} {lam : ℝ} {lab : ℕ → ℕ}
    {LS LP Ex : Finset ℕ} (hLS : LS ⊆ Ex) (hLP : LP ⊆ Ex) (hLPS : LP ⊆ bandSet B)
    (hocc : ∀ p ∈ bandSet B, p ∉ LS → treeOcc (lineTree n b) lab p = ∅) :
    ∏ p ∈ bandSet B ∩ Ex, optW n b B U lam p (treeOcc (lineTree n b) lab p) *
        (if p ∈ LP \ LS then (p : ℝ)⁻¹ else 1) =
      (∏ p ∈ bandSet B, optW n b B U lam p (treeOcc (lineTree n b) lab p)) *
        ∏ q ∈ LP \ LS, (q : ℝ)⁻¹ := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem]
  congr 1
  · refine Finset.prod_subset (show bandSet B ∩ Ex ⊆ bandSet B from
      Finset.inter_subset_left) fun p hpS hpn => ?_
    have hpE : p ∉ Ex := fun hE => hpn (Finset.mem_inter.2 ⟨hpS, hE⟩)
    rw [hocc p hpS fun hl => hpE (hLS hl), optW_empty]
  · congr 1
    refine Finset.inter_eq_right.2 fun q hq => ?_
    obtain ⟨hq1, -⟩ := Finset.mem_sdiff.1 hq
    exact Finset.mem_inter.2 ⟨hLPS hq1, hLP hq1⟩

/-! ### The primewise bounds -/

/-- OAI Lemma 16.4, one prime of `S`: the primewise average is at most
`optW_p(o_p) · (p⁻¹ if p is a list prime off the line, else 1)`. Fixed tree primes:
`primeAvg_le_optW_fixed`; nonfixed tree primes are center primes: `primeAvg_le_optW_free`;
primes without tree occurrence: `primeAvg_le_inv_of_list`, `primeAvg_le_one_of_treeOcc_empty`.
Here `p > P₀ > h + 2n` gives `p ∤ h` and `2n ≤ p`. -/
theorem mtl_primeAvg_le {h : ℕ} (hh : 1 ≤ h) {B : ℝ} (hB1 : 1 ≤ B) {n : ℕ} (sg : ℕ → Bool)
    (lab : ℕ → ℕ) (hlab0 : ∀ i < n, lab i ≠ 0) (L : Finset (ℕ × PathSpec))
    (hL0 : ∀ c ∈ L, ∀ i < c.2.m, c.2.lab i ≠ 0) {lam : ℝ} (hlam : 1 ≤ lam)
    (hP0 : (h : ℝ) + 2 * n < oaiP0 B) {p : ℕ} (hp : p ∈ bandSet B) :
    primeAvg h B n sg lab L (chargeSet n (pathOff h sg lab) (chargedSet B n lab (pathOff h sg lab)))
        lam p ≤
      optW n (pathOff h sg lab) B (chargedSet B n lab (pathOff h sg lab)) lam p
          (treeOcc (lineTree n (pathOff h sg lab)) lab p) *
        (if p ∈ listPrimes L \ lineSupp n lab then (p : ℝ)⁻¹ else 1) := by
  have hpP := bandSet_prime hp
  have hpgt : oaiP0 B < p := oaiP0_lt_of_mem_bandSet' hB1 hp
  have hph : ¬ p ∣ h := fun hd => by
    have h1 : p ≤ h := Nat.le_of_dvd (by omega) hd
    have h2 : (p : ℝ) ≤ h := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hU := chargedSet_subset B n lab (pathOff h sg lab)
  by_cases hocc : treeOcc (lineTree n (pathOff h sg lab)) lab p = ∅
  · rw [hocc, optW_empty, one_mul]
    split_ifs with hLP
    · exact primeAvg_le_inv_of_list sg lab L hL0 _ hU hlam hp (Finset.mem_sdiff.1 hLP).2
        (Finset.mem_sdiff.1 hLP).1
    · exact primeAvg_le_one_of_treeOcc_empty sg lab L _ hU hlam hp hocc
  · have hpl : p ∈ lineSupp n lab := mtl_mem_lineSupp hlab0 hpP hocc
    have hnl : p ∉ listPrimes L \ lineSupp n lab := fun h' => (Finset.mem_sdiff.1 h').2 hpl
    simp only [hnl, ↓reduceIte, mul_one]
    by_cases hpF : p ∈ fixedSet B n lab
    · exact primeAvg_le_optW_fixed sg lab L _ hU hlam hp hph hpF hocc
        fun hC u hu => tops_ne_of_chargedSet hC hu
    · have hpC : p ∉ coreBand B := fun hC => hpF (Finset.mem_filter.2 ⟨hpl, Or.inl hC⟩)
      have hpZ : p ∈ centerBand B := (Finset.mem_union.1 hp).resolve_left hpC
      have hpn : 2 * n ≤ p := by
        have h1 : ((2 * n : ℕ) : ℝ) < p := by
          push_cast
          have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
          linarith
        exact_mod_cast h1.le
      exact primeAvg_le_optW_free sg lab L hL0 _ hU hlam hpZ hph hpF hpn hocc

/-- OAI Lemma 16.4 for one line and one list `L`, after combining the primewise bounds:
`mainLL ≤ 2 λ^N · lineWeight · ∏_{q ∈ Π(L) ∖ lineSupp} q⁻¹` with `λ = B²`, provided the
numerics `h + 2n < P₀` and `(n + 1)(nJ + t(LJ + 1) + (n + 1)² log R)/P₀ ≤ log 2`
(`R = 4nh e^{C₀B} + 1`) hold and `N` bounds the number of tags on the retained set. -/
theorem mtl_mainLL_le_list (h : ℕ) (hh : 1 ≤ h) {B τ C₀ H T : ℝ} (hτ : τ < 2) {D : Finset ℕ}
    (hadm : IsAdmissibleFamily B τ C₀ H D) {n : ℕ} (ε : Fin n → Bool) (e : Fin n → D)
    (w : ℕ → ℤ → ℝ) (hw : ∀ d ∈ D, IsPermittedCutoff B T d (w d)) {t : ℕ}
    (L : Finset (ℕ × PathSpec)) (hL : L ∈ lowLists h B n (oaiSpecLen B) D t)
    (hB1 : 1 ≤ B) (hP0 : (h : ℝ) + 2 * n < oaiP0 B)
    (hnum : ((n : ℝ) + 1) * (((n : ℝ) * oaiJ C₀ B + t * (oaiSpecLen B * oaiJ C₀ B + 1) +
        ((n : ℝ) + 1) ^ 2 * Real.log (4 * n * h * Real.exp (C₀ * B) + 1)) / oaiP0 B) ≤
      Real.log 2)
    (N : ℕ) (htok : ∀ z : ℤ, Retained h B D ε e z →
      ∑ p ∈ bandSet B, tokAt h B n (extSgn ε) (extLab e) L p z ≤ N) :
    mainLL h B D ε e w L ≤ 2 * (B ^ 2) ^ N * lineWeight n h B D ε e (B ^ 2) (oaiCharge B T) *
      ∏ q ∈ listPrimes L \ lineSupp n (extLab e), (q : ℝ)⁻¹ := by
  -- the data of the line
  set lab := extLab e with hlab
  set sg := extSgn ε with hsg
  set b := pathOff h sg lab with hb
  set U := chargedSet B n lab b with hUdef
  set lam : ℝ := B ^ 2 with hlamdef
  have hU : U ⊆ goodOrigins n b := chargedSet_subset B n lab b
  have hlam : 1 ≤ lam := by rw [hlamdef]; nlinarith
  have hlam0 : 0 < lam := by linarith
  -- admissibility
  obtain ⟨hH1, hHB, hDp⟩ := hadm
  have hsq : ∀ d ∈ D, Squarefree d := fun d hd => (hDp d hd).1
  have hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B := fun d hd p hp => (hDp d hd).2.1 p hp
  have hD0 : ∀ d ∈ D, d ≠ 0 := fun d hd => by have := (hDp d hd).2.2.1; omega
  have hDok : LabelsOK B D (oaiJ C₀ B) := labelsOK_of_admissible ⟨hH1, hHB, hDp⟩
  have hlabD : ∀ i < n, lab i ∈ D := fun i hi => extLab_mem e hi
  have hlab0 : ∀ i < n, lab i ≠ 0 := fun i hi => hD0 _ (hlabD i hi)
  have hlabR : ∀ i < n, (lab i : ℝ) ≤ 2 * Real.exp (C₀ * B) := fun i hi => by
    have h1 := (hDp _ (hlabD i hi)).2.2.2.2.1
    have h2 : τ * H ≤ 2 * H := mul_le_mul_of_nonneg_right hτ.le (by linarith)
    linarith
  -- the list
  obtain ⟨hLsub, hLcard⟩ := mem_lowLists.1 hL
  have hLV : ∀ c ∈ L, c.2.Valid h B (oaiSpecLen B) D := fun c hc =>
    (mem_entrySet.1 (hLsub hc)).2.2.1
  have hL0 : ∀ c ∈ L, ∀ i < c.2.m, c.2.lab i ≠ 0 := fun c hc i hi =>
    hD0 _ ((hLV c hc).2.2.1 i hi)
  have hLPS : listPrimes L ⊆ bandSet B := mtl_listPrimes_subset hband hLV
  -- Step 1: the factorization
  have step1 := mainLL_le_prod_primeAvg hsq hband hD0 ε e w hw L hLV (chargeSet n b U)
    (chargeSet_spec hU) hlam N htok
  -- Step 2: combining the primewise bounds
  set Ex : Finset ℕ := (lineSupp n lab ∪ listPrimes L) ∪ mtlColl B n b with hEx
  have hbs : ∀ p ∈ bandSet B, p ∉ Ex →
      primeAvg h B n sg lab L (chargeSet n b U) lam p ≤
        1 - sBg (lineTree n b) B U p / p := by
    intro p hp hpE
    refine primeAvg_le_background sg lab L hL0 U hU hlam hp
      (fun h' => hpE (Finset.mem_union_left _ (Finset.mem_union_left _ h')))
      (fun h' => hpE (Finset.mem_union_left _ (Finset.mem_union_right _ h'))) ?_
    intro v hv w' hw' hne hd
    exact hpE (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, v, hv, w', hw', hne, hd⟩))
  have step2 := prod_le_of_primewise (P := bandSet B) (Ex := Ex)
    (fun p => primeAvg h B n sg lab L (chargeSet n b U) lam p)
    (fun p => optW n b B U lam p (treeOcc (lineTree n b) lab p) *
      (if p ∈ listPrimes L \ lineSupp n lab then (p : ℝ)⁻¹ else 1))
    (fun p => sBg (lineTree n b) B U p) (S0 := (n : ℝ) + 1)
    (fun p hp => (bandSet_prime hp).pos)
    (fun p _ => mtl_primeAvg_nonneg h B n sg lab L _ hlam0.le p)
    (fun p => mul_nonneg (optW_nonneg _ _ _ _ hlam0 _ _) (by split_ifs <;> positivity))
    (fun p hp _ => mtl_primeAvg_le hh hB1 sg lab hlab0 L hL0 hlam hP0 hp)
    hbs (fun p _ => sBg_nonneg hU p)
    (fun p _ => (sBg_le_card U p).trans (by exact_mod_cast tkb_card_V_le n b))
  -- Step 3: the exceptional mass
  set R : ℝ := 4 * n * h * Real.exp (C₀ * B) + 1 with hRdef
  have hR0 : 0 ≤ 4 * (n : ℝ) * h * Real.exp (C₀ * B) := by positivity
  have hR1 : 1 ≤ R := by rw [hRdef]; linarith
  have hsumlab : ∑ i ∈ Finset.range n, (h : ℝ) * lab i ≤ n * (h * (2 * Real.exp (C₀ * B))) := by
    calc ∑ i ∈ Finset.range n, (h : ℝ) * lab i
        ≤ ∑ _i ∈ Finset.range n, (h : ℝ) * (2 * Real.exp (C₀ * B)) :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hlabR i (Finset.mem_range.1 hi)) (Nat.cast_nonneg h)
      _ = n * (h * (2 * Real.exp (C₀ * B))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hR : ∀ v ∈ (lineTree n b).V, ∀ w' ∈ (lineTree n b).V,
      |((b v - b w' : ℤ) : ℝ)| ≤ R := by
    intro v hv w' hw'
    have h1 := mtl_abs_pathOff_le h sg lab (mem_lineTree_V.1 hv).1
    have h2 := mtl_abs_pathOff_le h sg lab (mem_lineTree_V.1 hw').1
    push_cast
    calc |(b v : ℝ) - b w'| ≤ |(b v : ℝ)| + |(b w' : ℝ)| := abs_sub _ _
      _ ≤ R := by rw [hRdef]; linarith
  have hmass := mtl_exc_mass hB1 b (lineSupp n lab ∪ listPrimes L) R hR hR1
  have hcardA : (((lineSupp n lab ∪ listPrimes L).card : ℕ) : ℝ) ≤
      (n : ℝ) * oaiJ C₀ B + t * (oaiSpecLen B * oaiJ C₀ B + 1) := by
    have h1 := mtl_card_lineSupp_le hDok hlabD
    have h2 := tkb_card_listPrimes_le hDok hLsub
    have h3 : L.card * (oaiSpecLen B * oaiJ C₀ B + 1) ≤ t * (oaiSpecLen B * oaiJ C₀ B + 1) :=
      Nat.mul_le_mul_right _ hLcard.le
    have h4 : (lineSupp n lab ∪ listPrimes L).card ≤
        n * oaiJ C₀ B + t * (oaiSpecLen B * oaiJ C₀ B + 1) :=
      (Finset.card_union_le _ _).trans (by omega)
    exact_mod_cast h4
  have step3 : Real.exp (((n : ℝ) + 1) * ∑ p ∈ bandSet B ∩ Ex, (p : ℝ)⁻¹) ≤ 2 := by
    have hP0pos : 0 < oaiP0 B := Real.exp_pos _
    have h1 : ((n : ℝ) + 1) * ∑ p ∈ bandSet B ∩ Ex, (p : ℝ)⁻¹ ≤ Real.log 2 := by
      refine le_trans ?_ hnum
      refine mul_le_mul_of_nonneg_left (hmass.trans ?_) (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) hP0pos.le
    calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h1
      _ = 2 := Real.exp_log (by norm_num)
  -- Step 4: the exceptional product
  have step4 := mtl_prod_g_eq (n := n) (b := b) (B := B) (U := U) (lam := lam) (lab := lab)
    (LS := lineSupp n lab) (LP := listPrimes L) (Ex := Ex)
    (fun q hq => Finset.mem_union_left _ (Finset.mem_union_left _ hq))
    (fun q hq => Finset.mem_union_left _ (Finset.mem_union_right _ hq)) hLPS
    (fun p hpS hp => by
      by_contra hne
      exact hp (mtl_mem_lineSupp hlab0 (bandSet_prime hpS) hne))
  -- assembling
  have hX0 : 0 ≤ Real.exp (-∑ p ∈ bandSet B, sBg (lineTree n b) B U p / p) *
      ∏ p ∈ bandSet B ∩ Ex, optW n b B U lam p (treeOcc (lineTree n b) lab p) *
        (if p ∈ listPrimes L \ lineSupp n lab then (p : ℝ)⁻¹ else 1) :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun p _ =>
      mul_nonneg (optW_nonneg _ _ _ _ hlam0 _ _) (by split_ifs <;> positivity))
  have hpre : 0 ≤ lam ^ N * Real.exp (-oaiCharge B T) ^ (chargeSet n b U).card := by positivity
  calc mainLL h B D ε e w L
      ≤ lam ^ N * Real.exp (-oaiCharge B T) ^ (chargeSet n b U).card *
          ∏ p ∈ bandSet B, primeAvg h B n sg lab L (chargeSet n b U) lam p := step1
    _ ≤ lam ^ N * Real.exp (-oaiCharge B T) ^ (chargeSet n b U).card *
          (2 * (Real.exp (-∑ p ∈ bandSet B, sBg (lineTree n b) B U p / p) *
            ∏ p ∈ bandSet B ∩ Ex, optW n b B U lam p (treeOcc (lineTree n b) lab p) *
              (if p ∈ listPrimes L \ lineSupp n lab then (p : ℝ)⁻¹ else 1))) := by
        refine mul_le_mul_of_nonneg_left (step2.trans ?_) hpre
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right step3 hX0
    _ = 2 * lam ^ N * lineWeight n h B D ε e lam (oaiCharge B T) *
          ∏ q ∈ listPrimes L \ lineSupp n lab, (q : ℝ)⁻¹ := by
        rw [step4, card_chargeSet hU]
        unfold lineWeight
        ring

/-! ### OAI Lemma 16.4 for one line, summed over the lists -/

/-- OAI Lemma 16.4 assembled for one line (with Lemma 16.6's sum over the attached lists): for
large `B`, every admissible family, all permitted cutoffs and every line `(ε, e)` of length `ℓ`,
the retained conditional main terms summed over the lists of fewer than `t₀` entries are at
most `2 λ^{N_exc} (t₀ + 1) X^{t₀} · lineWeight` with `λ = B²` and
`X = (ℓ + 1)(L + 1)² 2^L (S_c + v + 1)((S_c + 1)^J e^v)^L`, `S_c = ℓJ + t₀(LJ + 1)`,
`v = bandMass B`. -/
theorem sum_lists_le_lineWeight (h : ℕ) (hh : 1 ≤ h) (τ C₀ : ℝ) (hτ1 : 1 < τ) (hτ : τ < 2)
    (hC₀ : 1 ≤ C₀) (T : ℝ) :
    ∀ᶠ B : ℝ in Filter.atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      ∀ w : ℕ → ℤ → ℝ, (∀ d ∈ D, IsPermittedCutoff B T d (w d)) →
      ∀ (ε : Fin (oaiEll B) → Bool) (e : Fin (oaiEll B) → D),
        ∑ L ∈ lowLists h B (oaiEll B) (oaiSpecLen B) D (oaiT0 B), mainLL h B D ε e w L ≤
          2 * (B ^ 2) ^ oaiNexc B *
            (((oaiT0 B : ℝ) + 1) *
              (((oaiEll B : ℝ) + 1) * ((oaiSpecLen B : ℝ) + 1) ^ 2 * 2 ^ oaiSpecLen B *
                ((oaiEll B : ℝ) * oaiJ C₀ B + oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) +
                  bandMass B + 1) *
                ((((oaiEll B : ℝ) * oaiJ C₀ B + oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) + 1) ^
                  oaiJ C₀ B * Real.exp (bandMass B)) ^ oaiSpecLen B)) ^ oaiT0 B) *
            lineWeight (oaiEll B) h B D ε e (B ^ 2) (oaiCharge B T) := by
  -- `1 < τ` is not needed
  have _ := hτ1
  filter_upwards [tokAt_sum_le h τ C₀ hC₀, mtl_numerics h C₀ hC₀] with B htokB hnumB
  obtain ⟨hB1, hP0, hnum⟩ := hnumB
  intro H D hadm w hw ε e
  have hDok := labelsOK_of_admissible hadm
  have hlabD : ∀ i < oaiEll B, extLab e i ∈ D := fun i hi => extLab_mem e hi
  have hlam0 : (0 : ℝ) < B ^ 2 := by positivity
  have hW0 := mtl_lineWeight_nonneg (oaiEll B) h B D ε e hlam0 (oaiCharge B T)
  have hLS : ((lineSupp (oaiEll B) (extLab e)).card : ℝ) ≤ (oaiEll B : ℝ) * oaiJ C₀ B := by
    exact_mod_cast mtl_card_lineSupp_le hDok hlabD
  have hsum := sum_lowLists_le (h := h) hDok (oaiEll B) (oaiSpecLen B) (oaiT0 B)
    (lineSupp (oaiEll B) (extLab e))
  have hbm := bandMass_nonneg B
  have hmono :
      ((oaiT0 B : ℝ) + 1) *
        (((oaiEll B : ℝ) + 1) * ((oaiSpecLen B : ℝ) + 1) ^ 2 * 2 ^ oaiSpecLen B *
          (((lineSupp (oaiEll B) (extLab e)).card : ℝ) +
            oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) + bandMass B + 1) *
          (((((lineSupp (oaiEll B) (extLab e)).card : ℝ) +
            oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) + 1) ^ oaiJ C₀ B *
              Real.exp (bandMass B)) ^ oaiSpecLen B)) ^ oaiT0 B ≤
      ((oaiT0 B : ℝ) + 1) *
        (((oaiEll B : ℝ) + 1) * ((oaiSpecLen B : ℝ) + 1) ^ 2 * 2 ^ oaiSpecLen B *
          ((oaiEll B : ℝ) * oaiJ C₀ B + oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) +
            bandMass B + 1) *
          ((((oaiEll B : ℝ) * oaiJ C₀ B + oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) + 1) ^
            oaiJ C₀ B * Real.exp (bandMass B)) ^ oaiSpecLen B)) ^ oaiT0 B := by
    gcongr
  have hper : ∀ L ∈ lowLists h B (oaiEll B) (oaiSpecLen B) D (oaiT0 B),
      mainLL h B D ε e w L ≤
        2 * (B ^ 2) ^ oaiNexc B * lineWeight (oaiEll B) h B D ε e (B ^ 2) (oaiCharge B T) *
          ∏ q ∈ listPrimes L \ lineSupp (oaiEll B) (extLab e), (q : ℝ)⁻¹ := fun L hL =>
    mtl_mainLL_le_list h hh hτ hadm ε e w hw L hL hB1 hP0 hnum (oaiNexc B)
      (htokB H D hadm ε e L hL)
  have hc0 : 0 ≤ 2 * (B ^ 2) ^ oaiNexc B *
      lineWeight (oaiEll B) h B D ε e (B ^ 2) (oaiCharge B T) := by positivity
  calc ∑ L ∈ lowLists h B (oaiEll B) (oaiSpecLen B) D (oaiT0 B), mainLL h B D ε e w L
      ≤ ∑ L ∈ lowLists h B (oaiEll B) (oaiSpecLen B) D (oaiT0 B),
          2 * (B ^ 2) ^ oaiNexc B * lineWeight (oaiEll B) h B D ε e (B ^ 2) (oaiCharge B T) *
            ∏ q ∈ listPrimes L \ lineSupp (oaiEll B) (extLab e), (q : ℝ)⁻¹ :=
        Finset.sum_le_sum hper
    _ = 2 * (B ^ 2) ^ oaiNexc B * lineWeight (oaiEll B) h B D ε e (B ^ 2) (oaiCharge B T) *
          ∑ L ∈ lowLists h B (oaiEll B) (oaiSpecLen B) D (oaiT0 B),
            ∏ q ∈ listPrimes L \ lineSupp (oaiEll B) (extLab e), (q : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (hsum.trans hmono) hc0).trans (le_of_eq ?_)
        ring

end

end GelfondSarnak.Morphic
