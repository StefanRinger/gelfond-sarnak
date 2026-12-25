import GelfondSarnak.Morphic.OAIPrimewise

/-!
# The list metadata and the list prime slots: OAI Lemma 16.6 and (16.8)

OAI, Section 16.4: "For a fixed topology, record the tagged tokens in an ordered list and record
all list metadata: lengths, signs, attachments, suffix choices, band choices, prime-slot sizes and
equalities. Apart from the token shapes and prime values themselves, this costs
`exp(O(N_exc log B))`. (16.8) Indeed there are at most `N_exc` objects and slots; each positional
index has at most a fixed power of `B` choices, and their equality pattern has at most
`N_exc^{N_exc}` possibilities. Multiple tagged tokens may share a prime, and each resulting group
has one prime variable."

Proof of Lemma 16.6: "For the tagged/list groups, unrestricted prime sums cost at most
`(1 + v_C + v_Z)^{O(N_exc)}`. [...] Together with (16.8), the lost skipped-edge savings and the
cylinder prefactor, their logarithm is `O(N_exc log B + M₀ log B) = o(ℓ)`. (16.11)"

## Lean form

The list part of the main term is `∑_{L ∈ lowLists} ∏_{q ∈ Π(L) ∖ S} q⁻¹`: a list `L` is a set
of fewer than `t` entries `(j, σ)` (`j ≤ n`, `σ` a normalized valid primitive specification of
length at most `L_max`, `entrySet`), `Π(L)` is the union of the supports (`listPrimes`), and
every prime of `Π(L)` outside a set `S` of already paid primes costs `q⁻¹`. `sum_lowLists_le`
bounds this sum by `(t + 1) X^t`, where
`X = (n + 1)(L_max + 1)² 2^{L_max} (S_c + v + 1) ((S_c + 1)^J e^v)^{L_max}`,
`S_c = |S| + t(L_max J + 1)` and `v = ∑_{p ∈ bandSet B} 1/p = v_C + v_Z` (`bandMass`). Its
logarithm is `O(t (log(n + 1) + L_max + log(S_c + v + 1) + L_max (J log(S_c + 1) + v)))`.

Bookkeeping (not a change in the mathematics): instead of ordered lists, metadata and equality
patterns of prime slots, the Lean proof sums unordered lists one entry at a time. A list of
`k + 1` entries arises by inserting an entry into a list of `k` entries
(`lsm_sum_powersetCard_le`); the inserted entry pays only its primes that are not yet used
(`lsm_prod_union_sdiff`). Within one specification the extra prime costs `1` if it is used and
`p⁻¹` otherwise (`lsm_sum_extra_le`, giving `S_c + v`), and each label pays its new primes,
`∑_{d∈D} ∏_{q ∣ d, q ∉ U} q⁻¹ ≤ (|U| + 1)^J ∏_{q ∈ bandSet B}(1 + q⁻¹)` (`sum_new_primes_le`,
giving `(S_c + 1)^J e^v` per label, `lsm_sum_labSupp_sdiff_le`); the used set never exceeds
`S_c` primes. The metadata (attachment `j ≤ n`, length `m ≤ L_max`, signs, suffix index `i₀ < m`)
give the factor `(n + 1)(L_max + 1)² 2^{L_max}` (`lsm_sum_specSet_le`, `lsm_sum_entrySet_le`),
and `∑_{k<t} X^k ≤ (t + 1) X^t` since `X ≥ 1`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-- Splitting the new primes of a union: `(A ∪ C) ∖ U = (A ∖ U) ⊔ (C ∖ (U ∪ A))`. -/
theorem lsm_prod_union_sdiff (f : ℕ → ℝ) (A C U : Finset ℕ) :
    ∏ q ∈ (A ∪ C) \ U, f q = (∏ q ∈ A \ U, f q) * ∏ q ∈ C \ (U ∪ A), f q := by
  have hdisj : Disjoint (A \ U) (C \ (U ∪ A)) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_sdiff, Finset.mem_union] at hq hq'
    exact hq'.2 (Or.inr hq.1)
  have heq : (A ∪ C) \ U = (A \ U) ∪ (C \ (U ∪ A)) := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [heq, Finset.prod_union hdisj]

/-- Products of reciprocals are nonnegative. -/
theorem lsm_prod_inv_nonneg (A : Finset ℕ) : 0 ≤ ∏ q ∈ A, (q : ℝ)⁻¹ :=
  Finset.prod_nonneg fun q _ => by positivity

/-- Summing label tuples with a set `U` of already used primes:
`∑_{e ∈ D^m} ∏_{q ∈ Π(e) ∖ U} q⁻¹ ≤ ((|U| + mJ + 1)^J ∏_{q ∈ bandSet B}(1 + q⁻¹))^m`. -/
theorem lsm_sum_labSupp_sdiff_le {B : ℝ} {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J)
    (U : Finset ℕ) : ∀ m : ℕ, ∑ e : Fin m → D, ∏ q ∈ labSupp e \ U, (q : ℝ)⁻¹ ≤
      ((((U.card + m * J : ℕ) : ℝ) + 1) ^ J * ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹)) ^ m
  | 0 => by simp [labSupp]
  | n + 1 => by
    set E := ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹) with hE
    have hE0 : 0 ≤ E := Finset.prod_nonneg fun q _ => by positivity
    have ih := lsm_sum_labSupp_sdiff_le hD U n
    set X : ℕ → ℝ := fun k => ((((U.card + k * J : ℕ) : ℝ) + 1) ^ J * E) with hX
    have hXmono : X n ≤ X (n + 1) := by
      simp only [X]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ J) hE0
      have : U.card + n * J ≤ U.card + (n + 1) * J :=
        Nat.add_le_add_left (Nat.mul_le_mul_right J (Nat.le_succ n)) _
      have : ((U.card + n * J : ℕ) : ℝ) ≤ ((U.card + (n + 1) * J : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    have hX0 : 0 ≤ X n := by simp only [X]; positivity
    have hstep : ∀ e' : Fin n → D,
        ∑ d : D, ∏ q ∈ labSupp (Fin.cons d e' : Fin (n + 1) → D) \ U, (q : ℝ)⁻¹ ≤
          X (n + 1) * ∏ q ∈ labSupp e' \ U, (q : ℝ)⁻¹ := by
      intro e'
      have hP0 := lsm_prod_inv_nonneg (labSupp e' \ U)
      calc ∑ d : D, ∏ q ∈ labSupp (Fin.cons d e' : Fin (n + 1) → D) \ U, (q : ℝ)⁻¹
          = ∑ d : D, (∏ q ∈ labSupp e' \ U, (q : ℝ)⁻¹) *
              ∏ q ∈ (d : ℕ).primeFactors \ (U ∪ labSupp e'), (q : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [labSupp_cons, Finset.union_comm, lsm_prod_union_sdiff]
        _ = (∏ q ∈ labSupp e' \ U, (q : ℝ)⁻¹) *
              ∑ d ∈ D, ∏ q ∈ d.primeFactors \ (U ∪ labSupp e'), (q : ℝ)⁻¹ := by
            rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_coe_sort D
              (fun d => ∏ q ∈ d.primeFactors \ (U ∪ labSupp e'), (q : ℝ)⁻¹)
        _ ≤ (∏ q ∈ labSupp e' \ U, (q : ℝ)⁻¹) *
              ((((U ∪ labSupp e').card : ℝ) + 1) ^ J * E) :=
            mul_le_mul_of_nonneg_left (sum_new_primes_le hD _) hP0
        _ ≤ (∏ q ∈ labSupp e' \ U, (q : ℝ)⁻¹) * X (n + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hP0
            simp only [X]
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ J) hE0
            have h1 := card_labSupp_le hD e'
            have h2 : n * J ≤ (n + 1) * J := Nat.mul_le_mul_right J (Nat.le_succ n)
            have h3 := Finset.card_union_le U (labSupp e')
            have : ((U ∪ labSupp e').card : ℝ) ≤ ((U.card + (n + 1) * J : ℕ) : ℝ) := by
              exact_mod_cast (h3.trans (Nat.add_le_add_left (h1.trans h2) _))
            linarith
        _ = X (n + 1) * ∏ q ∈ labSupp e' \ U, (q : ℝ)⁻¹ := mul_comm _ _
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => (D : Type))).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    calc ∑ e' : Fin n → D, ∑ d : D,
          ∏ q ∈ labSupp ((Fin.consEquiv fun _ : Fin (n + 1) => (D : Type)) (d, e')) \ U,
            (q : ℝ)⁻¹
        ≤ ∑ e' : Fin n → D, X (n + 1) * ∏ q ∈ labSupp e' \ U, (q : ℝ)⁻¹ :=
          Finset.sum_le_sum fun e' _ => hstep e'
      _ = X (n + 1) * ∑ e' : Fin n → D, ∏ q ∈ labSupp e' \ U, (q : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ X (n + 1) * X n ^ n :=
          mul_le_mul_of_nonneg_left ih (by simp only [X]; positivity)
      _ ≤ X (n + 1) * X (n + 1) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hXmono n)
            (by simp only [X]; positivity)
      _ = X (n + 1) ^ (n + 1) := by ring

/-- The support of `specOf`: the extra prime and the label primes. -/
theorem lsm_supp_specOf {D : Finset ℕ} (m : ℕ) (ε : Fin m → Bool) (e : Fin m → D) (p i0 : ℕ) :
    (specOf m ε e p i0).supp = insert p (labSupp e) := by
  unfold PathSpec.supp
  rw [specOf_edges]
  rfl

/-- The extra prime costs `1` if it is already used and `p⁻¹` otherwise:
`∑_{p ∈ bandSet B} ∏_{q ∈ {p} ∖ U} q⁻¹ ≤ |U| + ∑_{p ∈ bandSet B} 1/p`. -/
theorem lsm_sum_extra_le (B : ℝ) (U : Finset ℕ) :
    ∑ p ∈ bandSet B, ∏ q ∈ {p} \ U, (q : ℝ)⁻¹ ≤ (U.card : ℝ) + bandMass B := by
  have hpt : ∀ p : ℕ, ∏ q ∈ {p} \ U, (q : ℝ)⁻¹ ≤ (if p ∈ U then 1 else 0) + 1 / (p : ℝ) := by
    intro p
    by_cases hp : p ∈ U
    · rw [Finset.sdiff_eq_empty_iff_subset.2 (Finset.singleton_subset_iff.2 hp)]
      simp only [Finset.prod_empty, hp, ↓reduceIte]
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
    · rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_left.2 hp)]
      simp [hp]
  calc ∑ p ∈ bandSet B, ∏ q ∈ {p} \ U, (q : ℝ)⁻¹
      ≤ ∑ p ∈ bandSet B, ((if p ∈ U then 1 else 0) + 1 / (p : ℝ)) :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = (((bandSet B).filter (· ∈ U)).card : ℝ) + bandMass B := by
        rw [Finset.sum_add_distrib, Finset.sum_boole]
        rfl
    _ ≤ (U.card : ℝ) + bandMass B := by
        have : ((bandSet B).filter (· ∈ U)).card ≤ U.card :=
          Finset.card_le_card fun q hq => (Finset.mem_filter.1 hq).2
        have : (((bandSet B).filter (· ∈ U)).card : ℝ) ≤ U.card := by exact_mod_cast this
        linarith

/-- The sum over the parameters `(ε, e, p, i₀)` of the specifications of length `m`. -/
theorem lsm_sum_specOf_eq {B : ℝ} {D : Finset ℕ} (U : Finset ℕ) (m : ℕ) :
    ∑ c ∈ (Finset.univ : Finset ((Fin m → Bool) × (Fin m → D))) ×ˢ
        (bandSet B ×ˢ Finset.range m),
      ∏ q ∈ (specOf m c.1.1 c.1.2 c.2.1 c.2.2).supp \ U, (q : ℝ)⁻¹ =
      2 ^ m * m * ∑ p ∈ bandSet B, (∏ q ∈ {p} \ U, (q : ℝ)⁻¹) *
        ∑ e : Fin m → D, ∏ q ∈ labSupp e \ (U ∪ {p}), (q : ℝ)⁻¹ := by
  simp only [lsm_supp_specOf, Finset.insert_eq, lsm_prod_union_sdiff]
  rw [Finset.sum_product, ← Finset.univ_product_univ, Finset.sum_product]
  dsimp only
  simp only [Finset.sum_product, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  push_cast
  ring

/-- The specifications of length `m`, before the validity filter. -/
def lsmDom (B : ℝ) (D : Finset ℕ) (m : ℕ) :
    Finset (((Fin m → Bool) × (Fin m → D)) × (ℕ × ℕ)) :=
  (Finset.univ : Finset ((Fin m → Bool) × (Fin m → D))) ×ˢ (bandSet B ×ˢ Finset.range m)

/-- One specification, summed over everything with a set `U` of used primes:
`∑_{σ} ∏_{q ∈ Π(σ) ∖ U} q⁻¹ ≤ (L+1)² 2^L (Sc + v + 1) ((Sc + 1)^J e^v)^L` whenever
`|U| + LJ + 1 ≤ Sc`, where `v = ∑_{p ∈ bandSet B} 1/p`. -/
theorem lsm_sum_specSet_le (h : ℕ) {B : ℝ} {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J)
    (Lmax : ℕ) (U : Finset ℕ) {Sc : ℝ} (hU : (U.card : ℝ) + Lmax * J + 1 ≤ Sc) :
    ∑ σ ∈ specSet h B Lmax D, ∏ q ∈ σ.supp \ U, (q : ℝ)⁻¹ ≤
      ((Lmax : ℝ) + 1) ^ 2 * 2 ^ Lmax * (Sc + bandMass B + 1) *
        (((Sc + 1) ^ J * Real.exp (bandMass B)) ^ Lmax) := by
  set W := (Sc + 1) ^ J * Real.exp (bandMass B) with hW
  set G : PathSpec → ℝ := fun σ => ∏ q ∈ σ.supp \ U, (q : ℝ)⁻¹ with hG
  have hG0 : ∀ σ, 0 ≤ G σ := fun σ => lsm_prod_inv_nonneg _
  have hbm := bandMass_nonneg B
  have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  have hLJ : (0 : ℝ) ≤ (Lmax : ℝ) * J := by positivity
  have hSc0 : 0 ≤ Sc := by linarith
  have hW1 : 1 ≤ W :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (Real.one_le_exp hbm)
  have hW0 : 0 ≤ W := by linarith
  have hE0 : 0 ≤ ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹) := Finset.prod_nonneg fun q _ => by positivity
  -- the labels, with the extra prime already used
  have hlab : ∀ m ≤ Lmax, ∀ p : ℕ,
      ∑ e : Fin m → D, ∏ q ∈ labSupp e \ (U ∪ {p}), (q : ℝ)⁻¹ ≤ W ^ m := by
    intro m hm p
    refine (lsm_sum_labSupp_sdiff_le hD (U ∪ {p}) m).trans
      (pow_le_pow_left₀ (by positivity) ?_ m)
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ J) (prod_one_add_inv_le_exp B) hE0
      (by positivity)
    have h1 : (U ∪ {p}).card ≤ U.card + 1 :=
      (Finset.card_union_le _ _).trans (by rw [Finset.card_singleton])
    have h2 : m * J ≤ Lmax * J := Nat.mul_le_mul_right J hm
    have : (((U ∪ {p}).card + m * J : ℕ) : ℝ) ≤ (U.card : ℝ) + 1 + Lmax * J := by
      have := Nat.add_le_add h1 h2
      exact_mod_cast this
    linarith
  -- the specifications of length `m`
  have hm : ∀ m ≤ Lmax, ∑ c ∈ lsmDom B D m, G (specOf m c.1.1 c.1.2 c.2.1 c.2.2) ≤
      2 ^ m * m * ((U.card : ℝ) + bandMass B) * W ^ m := by
    intro m hmL
    calc ∑ c ∈ lsmDom B D m, G (specOf m c.1.1 c.1.2 c.2.1 c.2.2)
        = 2 ^ m * m * ∑ p ∈ bandSet B, (∏ q ∈ {p} \ U, (q : ℝ)⁻¹) *
            ∑ e : Fin m → D, ∏ q ∈ labSupp e \ (U ∪ {p}), (q : ℝ)⁻¹ :=
          lsm_sum_specOf_eq U m
      _ ≤ 2 ^ m * m * ∑ p ∈ bandSet B, (∏ q ∈ {p} \ U, (q : ℝ)⁻¹) * W ^ m := by
          gcongr with p
          exact hlab m hmL p
      _ = 2 ^ m * m * (∑ p ∈ bandSet B, ∏ q ∈ {p} \ U, (q : ℝ)⁻¹) * W ^ m := by
          rw [← Finset.sum_mul]; ring
      _ ≤ 2 ^ m * m * ((U.card : ℝ) + bandMass B) * W ^ m := by
          gcongr
          exact lsm_sum_extra_le B U
  have hdisj : ((Finset.range (Lmax + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint fun m =>
      (lsmDom B D m).image fun c => specOf m c.1.1 c.1.2 c.2.1 c.2.2 := by
    intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.2 fun σ h₁ h₂ => hne ?_
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨c₂, -, hc₂⟩ := Finset.mem_image.1 h₂
    exact (congrArg PathSpec.m hc₂).symm
  have hsub : specSet h B Lmax D ⊆ (Finset.range (Lmax + 1)).biUnion fun m =>
      (lsmDom B D m).image fun c => specOf m c.1.1 c.1.2 c.2.1 c.2.2 := by
    unfold specSet
    exact Finset.filter_subset _ _
  calc ∑ σ ∈ specSet h B Lmax D, G σ
      ≤ ∑ σ ∈ (Finset.range (Lmax + 1)).biUnion (fun m =>
          (lsmDom B D m).image fun c => specOf m c.1.1 c.1.2 c.2.1 c.2.2), G σ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun σ _ _ => hG0 σ
    _ = ∑ m ∈ Finset.range (Lmax + 1), ∑ σ ∈ (lsmDom B D m).image
          (fun c => specOf m c.1.1 c.1.2 c.2.1 c.2.2), G σ := Finset.sum_biUnion hdisj
    _ ≤ ∑ m ∈ Finset.range (Lmax + 1), ∑ c ∈ lsmDom B D m,
          G (specOf m c.1.1 c.1.2 c.2.1 c.2.2) :=
        Finset.sum_le_sum fun m _ => Finset.sum_image_le_of_nonneg fun σ _ => hG0 σ
    _ ≤ ∑ m ∈ Finset.range (Lmax + 1), 2 ^ m * m * ((U.card : ℝ) + bandMass B) * W ^ m :=
        Finset.sum_le_sum fun m hm' => hm m (by have := Finset.mem_range.1 hm'; omega)
    _ ≤ ∑ _m ∈ Finset.range (Lmax + 1), 2 ^ Lmax * (Lmax : ℝ) * (Sc + bandMass B + 1) *
          W ^ Lmax := by
        refine Finset.sum_le_sum fun m hm' => ?_
        have hmL : m ≤ Lmax := by have := Finset.mem_range.1 hm'; omega
        have h1 : (2 : ℝ) ^ m ≤ 2 ^ Lmax := pow_le_pow_right₀ (by norm_num) hmL
        have h2 : (m : ℝ) ≤ Lmax := by exact_mod_cast hmL
        have h3 : (U.card : ℝ) + bandMass B ≤ Sc + bandMass B + 1 := by linarith
        have h4 : W ^ m ≤ W ^ Lmax := pow_le_pow_right₀ hW1 hmL
        gcongr
    _ = ((Lmax : ℝ) + 1) * (2 ^ Lmax * (Lmax : ℝ) * (Sc + bandMass B + 1) * W ^ Lmax) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ ((Lmax : ℝ) + 1) ^ 2 * 2 ^ Lmax * (Sc + bandMass B + 1) * W ^ Lmax := by
        have hL0 : (0 : ℝ) ≤ Lmax := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ 2 ^ Lmax * (Sc + bandMass B + 1) * W ^ Lmax := by positivity
        nlinarith

/-- One entry `(j, σ)`, summed over the entry set with a set `U` of used primes. -/
theorem lsm_sum_entrySet_le (h : ℕ) {B : ℝ} {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J)
    (n Lmax : ℕ) (U : Finset ℕ) {Sc : ℝ} (hU : (U.card : ℝ) + Lmax * J + 1 ≤ Sc) :
    ∑ c ∈ entrySet h B n Lmax D, ∏ q ∈ c.2.supp \ U, (q : ℝ)⁻¹ ≤
      ((n : ℝ) + 1) * (((Lmax : ℝ) + 1) ^ 2 * 2 ^ Lmax * (Sc + bandMass B + 1) *
        (((Sc + 1) ^ J * Real.exp (bandMass B)) ^ Lmax)) := by
  unfold entrySet
  rw [Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact mul_le_mul_of_nonneg_left (lsm_sum_specSet_le h hD Lmax U hU) (by positivity)

/-- A valid specification has at most `LJ + 1` support primes. -/
theorem lsm_card_supp_le {h : ℕ} {B : ℝ} {Lmax : ℕ} {D : Finset ℕ} {J : ℕ}
    (hD : LabelsOK B D J) {σ : PathSpec} (hσ : σ.Valid h B Lmax D) :
    σ.supp.card ≤ Lmax * J + 1 := by
  unfold PathSpec.supp
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  calc ((Finset.range σ.m).biUnion fun i => (σ.lab i).primeFactors).card
      ≤ ∑ i ∈ Finset.range σ.m, ((σ.lab i).primeFactors).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range σ.m, J := Finset.sum_le_sum fun i hi =>
        (hD _ (hσ.2.2.1 i (Finset.mem_range.1 hi))).2.2
    _ = σ.m * J := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ Lmax * J := Nat.mul_le_mul_right _ hσ.2.1

/-- Unordered lists of entries, built by insertion: if every entry has at most `K` primes and one
entry added to a used set `U` with `|U| + K ≤ M` costs at most `Z` in total, then the lists of
`k` entries with `|S| + kK ≤ M` cost at most `Z^k`:
`∑_{L ⊆ E, |L| = k} ∏_{q ∈ ⋃_{c∈L} s(c) ∖ S} q⁻¹ ≤ Z^k`. -/
theorem lsm_sum_powersetCard_le {α : Type*} (E : Finset α) (s : α → Finset ℕ) {K : ℕ}
    (hs : ∀ c ∈ E, (s c).card ≤ K) (S : Finset ℕ) {M : ℕ} {Z : ℝ} (hZ0 : 0 ≤ Z)
    (hZ : ∀ U : Finset ℕ, U.card + K ≤ M → ∑ c ∈ E, ∏ q ∈ s c \ U, (q : ℝ)⁻¹ ≤ Z) :
    ∀ k : ℕ, S.card + k * K ≤ M →
      ∑ L ∈ E.powersetCard k, ∏ q ∈ L.biUnion s \ S, (q : ℝ)⁻¹ ≤ Z ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    have hkK : k * K ≤ (k + 1) * K := Nat.mul_le_mul_right K (Nat.le_succ k)
    have ih := lsm_sum_powersetCard_le E s hs S hZ0 hZ k (by omega)
    set F : Finset α → ℝ := fun L => ∏ q ∈ L.biUnion s \ S, (q : ℝ)⁻¹ with hF
    have hF0 : ∀ L, 0 ≤ F L := fun L => lsm_prod_inv_nonneg _
    have hsub : E.powersetCard (k + 1) ⊆
        (E.powersetCard k ×ˢ E).image fun x => insert x.2 x.1 := by
      intro L hL
      rw [Finset.mem_powersetCard] at hL
      obtain ⟨c, hc⟩ : L.Nonempty := Finset.card_pos.1 (by omega)
      refine Finset.mem_image.2 ⟨(L.erase c, c), ?_, Finset.insert_erase hc⟩
      rw [Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨⟨(Finset.erase_subset c L).trans hL.1, ?_⟩, hL.1 hc⟩
      rw [Finset.card_erase_of_mem hc, hL.2, Nat.add_sub_cancel]
    have hstep : ∀ L' ∈ E.powersetCard k, ∑ c ∈ E, F (insert c L') ≤ Z * F L' := by
      intro L' hL'
      rw [Finset.mem_powersetCard] at hL'
      have hcard : (S ∪ L'.biUnion s).card + K ≤ M := by
        have h1 : (L'.biUnion s).card ≤ k * K := by
          calc (L'.biUnion s).card ≤ ∑ c ∈ L', (s c).card := Finset.card_biUnion_le
            _ ≤ ∑ _c ∈ L', K := Finset.sum_le_sum fun c hc => hs c (hL'.1 hc)
            _ = k * K := by rw [Finset.sum_const, hL'.2, smul_eq_mul]
        have h2 := Finset.card_union_le S (L'.biUnion s)
        have h3 : (k + 1) * K = k * K + K := Nat.succ_mul k K
        omega
      calc ∑ c ∈ E, F (insert c L')
          = ∑ c ∈ E, F L' * ∏ q ∈ s c \ (S ∪ L'.biUnion s), (q : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [F]
            rw [Finset.biUnion_insert, Finset.union_comm, lsm_prod_union_sdiff]
        _ = F L' * ∑ c ∈ E, ∏ q ∈ s c \ (S ∪ L'.biUnion s), (q : ℝ)⁻¹ := by
            rw [Finset.mul_sum]
        _ ≤ F L' * Z := mul_le_mul_of_nonneg_left (hZ _ hcard) (hF0 L')
        _ = Z * F L' := mul_comm _ _
    calc ∑ L ∈ E.powersetCard (k + 1), F L
        ≤ ∑ L ∈ (E.powersetCard k ×ˢ E).image (fun x => insert x.2 x.1), F L :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun L _ _ => hF0 L
      _ ≤ ∑ x ∈ E.powersetCard k ×ˢ E, F (insert x.2 x.1) :=
          Finset.sum_image_le_of_nonneg fun L _ => hF0 L
      _ = ∑ L' ∈ E.powersetCard k, ∑ c ∈ E, F (insert c L') := Finset.sum_product _ _ _
      _ ≤ ∑ L' ∈ E.powersetCard k, Z * F L' := Finset.sum_le_sum hstep
      _ = Z * ∑ L' ∈ E.powersetCard k, F L' := by rw [Finset.mul_sum]
      _ ≤ Z * Z ^ k := mul_le_mul_of_nonneg_left ih hZ0
      _ = Z ^ (k + 1) := by ring

/-- OAI Lemma 16.6, the list metadata and list prime slots: the lists of fewer than `t` entries,
each prime outside `S` costing `q⁻¹`, have total cost at most `(t + 1) X^t` with
`X = (n + 1)(L + 1)² 2^L (S_c + v + 1)((S_c + 1)^J e^v)^L`, `S_c = |S| + t(LJ + 1)`,
`v = ∑_{p ∈ bandSet B} 1/p`. -/
theorem sum_lowLists_le {h : ℕ} {B : ℝ} {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J)
    (n Lmax t : ℕ) (S : Finset ℕ) :
    ∑ L ∈ lowLists h B n Lmax D t, ∏ q ∈ listPrimes L \ S, (q : ℝ)⁻¹ ≤
      ((t : ℝ) + 1) * (((n : ℝ) + 1) * ((Lmax : ℝ) + 1) ^ 2 * 2 ^ Lmax *
        ((S.card : ℝ) + t * (Lmax * J + 1) + bandMass B + 1) *
        ((((S.card : ℝ) + t * (Lmax * J + 1) + 1) ^ J * Real.exp (bandMass B)) ^ Lmax)) ^ t := by
  set Sc : ℝ := (S.card : ℝ) + t * (Lmax * J + 1) with hSc
  set X : ℝ := ((n : ℝ) + 1) * ((Lmax : ℝ) + 1) ^ 2 * 2 ^ Lmax * (Sc + bandMass B + 1) *
    (((Sc + 1) ^ J * Real.exp (bandMass B)) ^ Lmax) with hX
  set E := entrySet h B n Lmax D with hE
  set F : Finset (ℕ × PathSpec) → ℝ := fun L => ∏ q ∈ listPrimes L \ S, (q : ℝ)⁻¹ with hF
  have hbm := bandMass_nonneg B
  have hSc0 : 0 ≤ Sc := by positivity
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h2 : (1 : ℝ) ≤ ((Lmax : ℝ) + 1) ^ 2 := one_le_pow₀ (by
      have : (0 : ℝ) ≤ Lmax := Nat.cast_nonneg Lmax
      linarith)
    have h3 : (1 : ℝ) ≤ 2 ^ Lmax := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ Sc + bandMass B + 1 := by linarith
    have h5 : (1 : ℝ) ≤ ((Sc + 1) ^ J * Real.exp (bandMass B)) ^ Lmax :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
        (Real.one_le_exp hbm))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5
  have hZ : ∀ U : Finset ℕ, U.card + (Lmax * J + 1) ≤ S.card + t * (Lmax * J + 1) →
      ∑ c ∈ E, ∏ q ∈ c.2.supp \ U, (q : ℝ)⁻¹ ≤ X := by
    intro U hU
    have hU' : (U.card : ℝ) + Lmax * J + 1 ≤ Sc := by
      have : ((U.card + (Lmax * J + 1) : ℕ) : ℝ) ≤ ((S.card + t * (Lmax * J + 1) : ℕ) : ℝ) := by
        exact_mod_cast hU
      push_cast at this
      linarith
    calc ∑ c ∈ E, ∏ q ∈ c.2.supp \ U, (q : ℝ)⁻¹
        ≤ ((n : ℝ) + 1) * (((Lmax : ℝ) + 1) ^ 2 * 2 ^ Lmax * (Sc + bandMass B + 1) *
            (((Sc + 1) ^ J * Real.exp (bandMass B)) ^ Lmax)) :=
          lsm_sum_entrySet_le h hD n Lmax U hU'
      _ = X := by rw [hX]; ring
  have hs : ∀ c ∈ E, c.2.supp.card ≤ Lmax * J + 1 := fun c hc =>
    lsm_card_supp_le hD (mem_entrySet.1 hc).2.2.1
  have hk : ∀ k < t, ∑ L ∈ E.powersetCard k, F L ≤ X ^ k := fun k hk =>
    lsm_sum_powersetCard_le E (fun c => c.2.supp) hs S (by linarith) hZ k
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk.le) _)
  calc ∑ L ∈ lowLists h B n Lmax D t, F L
      = ∑ k ∈ Finset.range t, ∑ L ∈ (lowLists h B n Lmax D t).filter (fun L => L.card = k),
          F L :=
        (Finset.sum_fiberwise_of_maps_to
          (fun L hL => Finset.mem_range.2 (mem_lowLists.1 hL).2) F).symm
    _ ≤ ∑ k ∈ Finset.range t, ∑ L ∈ E.powersetCard k, F L := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun L _ _ => lsm_prod_inv_nonneg _
        intro L hL
        rw [Finset.mem_filter, mem_lowLists] at hL
        exact Finset.mem_powersetCard.2 ⟨hL.1.1, hL.2⟩
    _ ≤ ∑ _k ∈ Finset.range t, X ^ t := Finset.sum_le_sum fun k hk' =>
        (hk k (Finset.mem_range.1 hk')).trans
          (pow_le_pow_right₀ hX1 (Finset.mem_range.1 hk').le)
    _ = (t : ℝ) * X ^ t := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((t : ℝ) + 1) * X ^ t := by
        have : 0 ≤ X ^ t := by positivity
        nlinarith

end

end GelfondSarnak.Morphic
