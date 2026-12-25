import GelfondSarnak.Morphic.OAIPrimewise

/-!
# Option sums of the primewise weights (OAI Lemma 16.2 and (16.4) applied)

OAI, Section 16.1, (16.2)–(16.4): "For `a ∈ {C, Z}` and a subtree `Q` with at least one
edge define `u_a(Q) = A_a^{|E(Q)|} ∏_{v∈V(Q)} β_a^{s(v)}`,
`S_a(T) = ∑_{v∈V(T)} (1 − β_a^{s(v)})`. The degrees in this definition are those of the full
tree. [Lemma 16.2] For every finite rooted tree and every `A_a > 0` with
`β_a = (1 + A_a)^{−1}`, `∑_{Q: |E(Q)|≥1} u_a(Q) = S_a(T) ≤ |V(T)|`. (16.3)
... Set `ũ_C = u_C`. In the center band keep `ũ_Z(Q) = u_Z(Q)` unless `Q` consists of one edge;
for a single good edge set `ũ_Z(Q) = θ/2`, and for a single nongood edge set
`ũ_Z(Q) = u_Z(Q) + θ`. Since both endpoint degrees of a good edge are one, its original weight
is `β_Z² = θ`. Thus `∑_Q ũ_Z(Q) − S_Z(T) = −(θ/2)|G| + θ|E(T) ∖ G|`. (16.4)"

OAI, proof of Lemma 16.6: "For the tagged/list groups, unrestricted prime sums cost at most
`(1 + v_C + v_Z)^{O(N_exc)}`. A tagged subtree shape can be summed with its weight using (16.3),
at a cost at most `ℓ + 1`; a ghost has at most `ℓ` possible edges and weight 2. Ignoring
compatibility between token shapes increases these positive sums. ... For the untagged tokens,
retain (16.9) and sum over unrestricted multiplicities. ... These are finite products of positive
convergent series. They cancel the unmodified background terms `−v_C S_C(T) − v_Z S_Z(T)` in
(16.5). By (16.4), the remaining exponential is
`exp(−(θ/2) v_Z |G| + θ v_Z |E(T) ∖ G|) ≤ B^{−(ε/10)|G| + ε|E(T)∖G|}`."

## Lean form

Edge sets `o ⊆ V ∖ {0}` of a rooted tree `T` name the edge `par c → c` by `c`; their components
have tops `tops T o` and vertex sets `comp T o t` (`OAIPrimewise`). We prove:

* `sum_tops_singleton_eq`: the one-component edge sets with top `t` are exactly the sets
  `Q.erase t` for the subtrees `Q` with top `t` and at least one edge (`ops_sum_fiber` is the
  fibrewise form). Every component is a subtree (`ops_isSubtree_comp`, `ops_two_le_card_comp`)
  and `o` is recovered from its components (`ops_biUnion_comp`).
* `sum_prod_fTag_le`: the tagged part of the option sums, `∑_{o ≠ ∅} ∏_{components Q} f(Q) ≤ 2`
  for `f(Q) = e^κ u_a(Q)/λ + λ^{−|E(Q)|}` and `λ ≥ 2(e^κ + 2)|V|`. The family of components is
  an injective image of `o` in the sets of pairs (top, subtree), so the sum is at most
  `∏_{(t,Q)} (1 + f(Q)) − 1 ≤ exp(∑ f) − 1`, and `∑ f ≤ (e^κ + 2)|V|/λ ≤ 1/2` by (16.3) and
  `∑_{∅≠o} λ^{−|o|} = (1 + 1/λ)^{|V|−1} − 1 ≤ 2|V|/λ`.
* `sum_optW_le`: the option sum of a prime, `∑_o optW p o ≤ 1 + p⁻¹(2 + ∑ ũ)`, with the ũ-sum
  evaluated exactly: `S_C(T) − (1 − β_C)|U|` for core primes (the tops in `U ⊆ goodOrigins` carry
  weight `0`, and they have one child), and (16.4) for the other primes
  (`ops_sum_uTil_core`, `ops_sum_uTil_center`).
* `sum_pivot_weight_le`: the weights `u_C + f` of the one-component edge sets with a given top
  sum to at most `3` (by `sum_subtreeWeight_top`, the `u`-part is at most `1`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-! ### Components of edge sets -/

theorem ops_compTop_mem (T : RTree) (o : Finset ℕ) (c : ℕ) :
    compTop T o c = 0 ∨ (compTop T o c ∈ T.anc c ∧ compTop T o c ∉ o) := by
  have h := Finset.max'_mem (insert 0 ((T.anc c).filter fun w => w ∉ o))
    (Finset.insert_nonempty _ _)
  rw [Finset.mem_insert, Finset.mem_filter] at h
  exact h

/-- The top of a component is not an edge of `o` (when `0 ∉ o`). -/
theorem ops_compTop_not_mem (T : RTree) {o : Finset ℕ} (h0 : (0 : ℕ) ∉ o) (c : ℕ) :
    compTop T o c ∉ o := by
  rcases ops_compTop_mem T o c with h | h
  · rw [h]; exact h0
  · exact h.2

theorem ops_compTop_mem_V (T : RTree) (o : Finset ℕ) {c : ℕ} (hc : c ∈ T.V) :
    compTop T o c ∈ T.V := by
  rcases ops_compTop_mem T o c with h | h
  · rw [h]; exact T.zero_mem
  · exact T.mem_V_of_mem_anc hc h.1

/-- A vertex whose incoming edge is not in `o` is its own top. -/
theorem ops_compTop_of_not_mem (T : RTree) {o : Finset ℕ} {c : ℕ} (hc : c ∈ T.V)
    (hco : c ∉ o) : compTop T o c = c := by
  unfold compTop
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun w hw => ?_
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact Nat.zero_le _
    · exact T.le_of_mem_anc hc (Finset.mem_filter.1 hw).1
  · exact Finset.le_max' _ c
      (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨T.mem_anc_self c, hco⟩))

/-- If the incoming edge of `c` is in `o`, then `c` has the top of its parent. -/
theorem ops_compTop_of_mem (T : RTree) {o : Finset ℕ} {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0)
    (hco : c ∈ o) : compTop T o c = compTop T o (T.par c) := by
  have hs : (T.anc c).filter (fun w => w ∉ o) = (T.anc (T.par c)).filter (fun w => w ∉ o) := by
    rw [T.anc_eq_insert hc hc0, Finset.filter_insert]
    simp [hco]
  unfold compTop
  congr 1
  rw [hs]

theorem ops_compTop_eq_par (T : RTree) {o : Finset ℕ} {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0)
    (hco : c ∈ o) (hpo : T.par c ∉ o) : compTop T o c = T.par c := by
  rw [ops_compTop_of_mem T hc hc0 hco, ops_compTop_of_not_mem T (T.par_mem c hc hc0) hpo]

theorem ops_tops_subset_V (T : RTree) {o : Finset ℕ} (ho : o ⊆ T.V) : tops T o ⊆ T.V := by
  intro t ht
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht
  exact ops_compTop_mem_V T o (ho hc)

theorem ops_tops_not_mem (T : RTree) {o : Finset ℕ} (h0 : (0 : ℕ) ∉ o) {t : ℕ}
    (ht : t ∈ tops T o) : t ∉ o := by
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ht
  exact ops_compTop_not_mem T h0 c

theorem ops_tops_empty (T : RTree) : tops T ∅ = ∅ := by simp [tops]

theorem ops_zero_not_mem {T : RTree} {o : Finset ℕ} (ho : o ⊆ T.V.erase 0) : (0 : ℕ) ∉ o :=
  fun h => (Finset.mem_erase.1 (ho h)).1 rfl

/-- Each component of `o` is a subtree with top its top. -/
theorem ops_isSubtree_comp (T : RTree) {o : Finset ℕ} (ho : o ⊆ T.V.erase 0) {t : ℕ}
    (ht : t ∈ tops T o) : T.IsSubtree (comp T o t) t := by
  have hoV : o ⊆ T.V := ho.trans (Finset.erase_subset _ _)
  refine ⟨Finset.mem_insert_self _ _, Finset.insert_subset (ops_tops_subset_V T hoV ht)
    ((Finset.filter_subset _ _).trans hoV), ?_⟩
  intro v hv hvt
  rcases Finset.mem_insert.1 hv with h | hv
  · exact absurd h hvt
  obtain ⟨hvo, hvt'⟩ := Finset.mem_filter.1 hv
  obtain ⟨hv0, hvV⟩ := Finset.mem_erase.1 (ho hvo)
  refine ⟨hv0, ?_⟩
  by_cases hpo : T.par v ∈ o
  · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hpo, ?_⟩)
    rw [← ops_compTop_of_mem T hvV hv0 hvo]
    exact hvt'
  · rw [← ops_compTop_eq_par T hvV hv0 hvo hpo, hvt']
    exact Finset.mem_insert_self _ _

/-- Each component of `o` has at least one edge. -/
theorem ops_two_le_card_comp (T : RTree) {o : Finset ℕ} (ho : o ⊆ T.V.erase 0) {t : ℕ}
    (ht : t ∈ tops T o) : 2 ≤ (comp T o t).card := by
  obtain ⟨c, hco, hct⟩ := Finset.mem_image.1 ht
  have hto : t ∉ o := ops_tops_not_mem T (ops_zero_not_mem ho) ht
  have htf : t ∉ o.filter (fun c => compTop T o c = t) := fun h => hto (Finset.mem_filter.1 h).1
  unfold comp
  rw [Finset.card_insert_of_notMem htf]
  have : 0 < (o.filter (fun c => compTop T o c = t)).card :=
    Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hco, hct⟩⟩
  omega

/-- A one-component edge set with top `t` has component `insert t o`. -/
theorem ops_comp_eq_insert (T : RTree) {o : Finset ℕ} {t : ℕ} (h : tops T o = {t}) :
    comp T o t = insert t o := by
  unfold comp
  congr 1
  refine Finset.filter_true_of_mem fun c hc => ?_
  have : compTop T o c ∈ tops T o := Finset.mem_image_of_mem _ hc
  rw [h] at this
  exact Finset.mem_singleton.1 this

/-- `o` is the disjoint union of its components minus their tops. -/
theorem ops_biUnion_comp (T : RTree) {o : Finset ℕ} (h0 : (0 : ℕ) ∉ o) :
    (tops T o).biUnion (fun t => (comp T o t).erase t) = o := by
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_erase, comp, Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro ⟨t, -, hct, (h | ⟨h, -⟩)⟩
    · exact absurd h hct
    · exact h
  · intro hc
    refine ⟨compTop T o c, Finset.mem_image_of_mem _ hc, fun h => ?_, Or.inr ⟨hc, rfl⟩⟩
    exact ops_compTop_not_mem T h0 c (by rw [← h]; exact hc)

/-- In `Q.erase t`, every vertex of a subtree `Q` with top `t` has top `t`. -/
theorem ops_compTop_erase_eq (T : RTree) {Q : Finset ℕ} {t : ℕ} (hQ : T.IsSubtree Q t) :
    ∀ v ∈ Q, compTop T (Q.erase t) v = t := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hvt : v = t
    · rw [hvt]
      exact ops_compTop_of_not_mem T (hQ.2.1 hQ.1) (Finset.notMem_erase t Q)
    · obtain ⟨hv0, hpv⟩ := hQ.2.2 v hv hvt
      have hvV := hQ.2.1 hv
      rw [ops_compTop_of_mem T hvV hv0 (Finset.mem_erase.2 ⟨hvt, hv⟩)]
      exact ih _ (T.par_lt v hvV hv0) hpv

/-- A subtree `Q` with top `t` and at least one edge gives the one-component edge set
`Q.erase t` with top `t`. -/
theorem ops_tops_erase (T : RTree) {Q : Finset ℕ} {t : ℕ} (hQ : T.IsSubtree Q t)
    (h2 : 2 ≤ Q.card) : tops T (Q.erase t) = {t} := by
  have hne : (Q.erase t).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hQ.1]; omega
  rw [Finset.eq_singleton_iff_unique_mem]
  constructor
  · obtain ⟨c, hc⟩ := hne
    exact Finset.mem_image.2 ⟨c, hc, ops_compTop_erase_eq T hQ c (Finset.mem_of_mem_erase hc)⟩
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact ops_compTop_erase_eq T hQ c (Finset.mem_of_mem_erase hc)

/-- The fibre of the top map over `t`: edge sets with the single top `t` correspond to subtrees
with top `t` and at least one edge (`o ↦ insert t o`, `Q ↦ Q.erase t`). -/
theorem ops_sum_fiber (T : RTree) (t : ℕ) (G : Finset ℕ → ℝ) :
    ∑ o ∈ (T.V.erase 0).powerset.filter (fun o => tops T o = {t}), G o =
      ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card), G (Q.erase t) := by
  have hto : ∀ o ∈ (T.V.erase 0).powerset.filter (fun o => tops T o = {t}), t ∉ o := by
    intro o ho
    rw [Finset.mem_filter, Finset.mem_powerset] at ho
    exact ops_tops_not_mem T (ops_zero_not_mem ho.1)
      (by rw [ho.2]; exact Finset.mem_singleton_self t)
  refine Finset.sum_nbij' (fun o => insert t o) (fun Q => Q.erase t) ?_ ?_ ?_ ?_ ?_
  · intro o ho
    have hto' := hto o ho
    rw [Finset.mem_filter, Finset.mem_powerset] at ho
    have htt : t ∈ tops T o := by rw [ho.2]; exact Finset.mem_singleton_self t
    have hsub := ops_isSubtree_comp T ho.1 htt
    have hcard := ops_two_le_card_comp T ho.1 htt
    rw [ops_comp_eq_insert T ho.2] at hsub hcard
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub.2.1, hsub, hcard⟩
  · intro Q hQ
    rw [Finset.mem_filter] at hQ
    refine Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 fun v hv => ?_, ops_tops_erase T hQ.2.1 hQ.2.2⟩
    obtain ⟨hvt, hvQ⟩ := Finset.mem_erase.1 hv
    exact Finset.mem_erase.2 ⟨(hQ.2.1.2.2 v hvQ hvt).1, hQ.2.1.2.1 hvQ⟩
  · intro o ho
    exact Finset.erase_insert (hto o ho)
  · intro Q hQ
    exact Finset.insert_erase (Finset.mem_filter.1 hQ).2.1.1
  · intro o ho
    rw [Finset.erase_insert (hto o ho)]

/-- One-component occurrence sets are subtrees: the map `o ↦ (t, insert t o)` is a bijection from
`{o ⊆ V∖{0} : tops T o = {t}}` onto `{Q ⊆ V : IsSubtree Q t, 2 ≤ |Q|}`. -/
theorem sum_tops_singleton_eq (T : RTree) (g : Finset ℕ → ℕ → ℝ) :
    ∑ o ∈ (T.V.erase 0).powerset, (if (tops T o).card = 1 then ∑ t ∈ tops T o, g o t else 0) =
      ∑ t ∈ T.V, ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card),
        g (Q.erase t) t := by
  have hterm : ∀ o ∈ (T.V.erase 0).powerset,
      (if (tops T o).card = 1 then ∑ t ∈ tops T o, g o t else 0) =
        ∑ t ∈ T.V, if tops T o = {t} then g o t else 0 := by
    intro o ho
    have hoV : o ⊆ T.V := (Finset.mem_powerset.1 ho).trans (Finset.erase_subset _ _)
    by_cases h1 : (tops T o).card = 1
    · obtain ⟨t0, ht0⟩ := Finset.card_eq_one.1 h1
      have ht0V : t0 ∈ T.V :=
        ops_tops_subset_V T hoV (by rw [ht0]; exact Finset.mem_singleton_self _)
      simp only [ht0, Finset.sum_singleton, Finset.singleton_inj]
      rw [Finset.sum_ite_eq]
      simp [ht0V]
    · simp only [h1, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      have h : tops T o ≠ {t} := fun h => h1 (by rw [h, Finset.card_singleton])
      simp only [h, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_filter]
  exact ops_sum_fiber T t (fun o => g o t)

/-! ### Weights of subtrees with a given top -/

/-- Per top: `∑_{Q top t, |Q| ≥ 2} u(Q) = 1 − β^{s(t)}`. -/
theorem ops_sum_subtreeWeight_two (T : RTree) {A : ℝ} (hA : 0 < A) {t : ℕ} (ht : t ∈ T.V) :
    ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card),
        T.subtreeWeight A (1 + A)⁻¹ Q = 1 - ((1 + A)⁻¹) ^ T.nChild t := by
  have hset : T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card) =
      (T.V.powerset.filter (fun Q => T.IsSubtree Q t)).erase {t} := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
    constructor
    · rintro ⟨hQV, hQ, hc⟩
      refine ⟨?_, hQV, hQ⟩
      rintro rfl
      simp at hc
    · rintro ⟨hne, hQV, hQ⟩
      refine ⟨hQV, hQ, ?_⟩
      by_contra hc
      apply hne
      rw [Finset.eq_singleton_iff_unique_mem]
      exact ⟨hQ.1, fun v hv => Finset.card_le_one.1 (by omega) v hv t hQ.1⟩
  have hmem : {t} ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t) :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 ht),
      T.isSubtree_singleton ht⟩
  rw [hset, Finset.sum_erase_eq_sub hmem, T.sum_subtreeWeight_top hA ht,
    RTree.subtreeWeight_singleton]

theorem ops_uW_eq (T : RTree) (B : ℝ) (p : ℕ) (Q : Finset ℕ) :
    uW T B p Q = T.subtreeWeight (oaiAa B p) (1 + oaiAa B p)⁻¹ Q := by
  unfold uW; rw [oaiBeta_eq]

theorem ops_uW_nonneg (T : RTree) (B : ℝ) (p : ℕ) (Q : Finset ℕ) : 0 ≤ uW T B p Q := by
  unfold uW RTree.subtreeWeight
  exact mul_nonneg (pow_nonneg (oaiAa_pos B p).le _)
    (Finset.prod_nonneg fun _ _ => pow_nonneg (oaiBeta_pos B p).le _)

/-- Per top, for the band weights: `∑_{Q top t, |Q| ≥ 2} u_a(Q) = 1 − β_a^{s(t)}`. -/
theorem ops_sum_uW_top (T : RTree) (B : ℝ) (p : ℕ) {t : ℕ} (ht : t ∈ T.V) :
    ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card), uW T B p Q =
      1 - oaiBeta B p ^ T.nChild t := by
  simp only [ops_uW_eq]
  rw [oaiBeta_eq]
  exact ops_sum_subtreeWeight_two T (oaiAa_pos B p) ht

/-- OAI (16.3) for the band weights: `∑_t ∑_{Q top t, |Q| ≥ 2} u_a(Q) = S_a(T)`. -/
theorem ops_sum_uW_eq_sBand (T : RTree) (B : ℝ) (p : ℕ) :
    ∑ t ∈ T.V, ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card),
      uW T B p Q = sBand T B p :=
  Finset.sum_congr rfl fun _ ht => ops_sum_uW_top T B p ht

theorem ops_sBand_le (T : RTree) (B : ℝ) (p : ℕ) : sBand T B p ≤ T.V.card := by
  unfold sBand
  calc ∑ v ∈ T.V, (1 - oaiBeta B p ^ T.nChild v) ≤ ∑ v ∈ T.V, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ => by
          have := pow_nonneg (oaiBeta_pos B p).le (T.nChild v); linarith
    _ = T.V.card := by simp

/-! ### Counting edge sets -/

/-- `(1 + x)^N ≤ 1 + 2 N x` for `0 ≤ x` and `N x ≤ 1/2`. -/
theorem ops_one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (hN : (N : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ N ≤ 1 + 2 * N * x := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast at hN ⊢
    have hN' : (N : ℝ) * x ≤ 1 / 2 := by nlinarith
    have h := ih hN'
    rw [pow_succ]
    have h1x : 0 ≤ 1 + x := by linarith
    calc (1 + x) ^ N * (1 + x) ≤ (1 + 2 * N * x) * (1 + x) :=
          mul_le_mul_of_nonneg_right h h1x
      _ ≤ 1 + 2 * (N + 1) * x := by
          nlinarith [mul_nonneg hx (by linarith : (0 : ℝ) ≤ 1 / 2 - N * x)]

/-- `∑_{∅ ≠ o ⊆ V∖{0}} x^{|o|} ≤ 2 |V| x` for `0 ≤ x`, `|V| x ≤ 1/2`. -/
theorem ops_sum_pow_card_le (T : RTree) {x : ℝ} (hx : 0 ≤ x)
    (hV : (T.V.card : ℝ) * x ≤ 1 / 2) :
    ∑ o ∈ (T.V.erase 0).powerset.filter (fun o => o ≠ ∅), x ^ o.card ≤
      2 * T.V.card * x := by
  have hsum : ∑ o ∈ (T.V.erase 0).powerset, x ^ o.card = (1 + x) ^ (T.V.erase 0).card := by
    rw [add_comm, ← Finset.sum_pow_mul_eq_add_pow]
    simp
  have hN : ((T.V.erase 0).card : ℝ) ≤ T.V.card := by exact_mod_cast Finset.card_erase_le
  have h := ops_one_add_pow_le hx (T.V.erase 0).card (by nlinarith)
  have hsplit := Finset.sum_erase_add ((T.V.erase 0).powerset) (fun o => x ^ o.card)
    (Finset.empty_mem_powerset _)
  rw [hsum, ← Finset.filter_ne'] at hsplit
  simp only [Finset.card_empty, pow_zero] at hsplit
  nlinarith

/-- The edge-count weights of the pairs (top, subtree with at least one edge) are at most the
sum over nonempty edge sets (each pair gives the edge set `Q.erase t`, injectively). -/
theorem ops_sum_pairs_pow_le (T : RTree) {x : ℝ} (hx : 0 ≤ x) :
    ∑ t ∈ T.V, ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card),
        x ^ (Q.card - 1) ≤
      ∑ o ∈ (T.V.erase 0).powerset.filter (fun o => o ≠ ∅), x ^ o.card := by
  have h := sum_tops_singleton_eq T (fun o _ => x ^ o.card)
  have h' : ∀ t ∈ T.V, ∀ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card),
      x ^ (Q.erase t).card = x ^ (Q.card - 1) := by
    intro t _ Q hQ
    rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hQ).2.1.1]
  rw [Finset.sum_congr rfl (fun t ht => Finset.sum_congr rfl (h' t ht))] at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_le_sum fun o _ => ?_
  by_cases h1 : (tops T o).card = 1
  · have h2 : o ≠ ∅ := by
      rintro rfl
      rw [ops_tops_empty] at h1
      simp at h1
    simp only [h1, h2, ↓reduceIte, Finset.sum_const, one_smul, ne_eq, not_false_eq_true]
    exact le_rfl
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact pow_nonneg hx _
    · exact le_rfl

theorem ops_fTag_nonneg (T : RTree) (B : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (p : ℕ)
    (Q : Finset ℕ) : 0 ≤ fTag T B lam p Q := by
  unfold fTag
  have := ops_uW_nonneg T B p Q
  have := Real.exp_pos oaiKappa
  positivity

/-- The total tagged weight of all pairs (top, subtree with at least one edge) is at most `1/2`:
`∑ (e^κ u_a(Q)/λ + λ^{−|E(Q)|}) ≤ (e^κ + 2)|V|/λ ≤ 1/2`. -/
theorem ops_sum_fTag_pairs_le (T : RTree) (B lam : ℝ) (p : ℕ)
    (hlam : 2 * (Real.exp oaiKappa + 2) * (T.V.card : ℝ) ≤ lam) :
    ∑ t ∈ T.V, ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card),
      fTag T B lam p Q ≤ 1 / 2 := by
  have hV1 : (1 : ℝ) ≤ T.V.card := by exact_mod_cast Finset.card_pos.2 ⟨0, T.zero_mem⟩
  have hk : 0 < Real.exp oaiKappa := Real.exp_pos _
  have hlam0 : 0 < lam := by nlinarith
  have hx : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam0.le
  have hVx : (T.V.card : ℝ) * lam⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hlam0]; nlinarith
  have h1 : ∑ t ∈ T.V, ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card),
      uW T B p Q ≤ T.V.card := by
    rw [ops_sum_uW_eq_sBand]; exact ops_sBand_le T B p
  have h2 := (ops_sum_pairs_pow_le T hx).trans (ops_sum_pow_card_le T hx hVx)
  unfold fTag
  simp only [Finset.sum_add_distrib]
  have h3 : ∑ t ∈ T.V, ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card),
      Real.exp oaiKappa * uW T B p Q / lam = Real.exp oaiKappa / lam *
        ∑ t ∈ T.V, ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card),
          uW T B p Q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    ring
  rw [h3]
  have h4 : Real.exp oaiKappa / lam * ∑ t ∈ T.V, ∑ Q ∈ T.V.powerset.filter
      (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card), uW T B p Q ≤
        Real.exp oaiKappa / lam * T.V.card :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : Real.exp oaiKappa / lam * T.V.card + 2 * T.V.card * lam⁻¹ =
      (Real.exp oaiKappa + 2) * T.V.card / lam := by
    field_simp
  have h6 : (Real.exp oaiKappa + 2) * T.V.card / lam ≤ 1 / 2 := by
    rw [div_le_iff₀ hlam0]; linarith
  linarith

/-! ### The tagged sum -/

/-- The pairs (top `t`, subtree `Q` with top `t` and at least one edge). -/
def opsPairs (T : RTree) : Finset (Σ _ : ℕ, Finset ℕ) :=
  T.V.sigma fun t => T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card)

/-- The family of components of an edge set, as pairs (top, component). -/
def opsPhi (T : RTree) (o : Finset ℕ) : Finset (Σ _ : ℕ, Finset ℕ) :=
  (tops T o).image fun t => ⟨t, comp T o t⟩

theorem ops_phi_subset (T : RTree) {o : Finset ℕ} (ho : o ⊆ T.V.erase 0) :
    opsPhi T o ⊆ opsPairs T := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
  have hsub := ops_isSubtree_comp T ho ht
  refine Finset.mem_sigma.2 ⟨ops_tops_subset_V T (ho.trans (Finset.erase_subset _ _)) ht, ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub.2.1, hsub, ops_two_le_card_comp T ho ht⟩

theorem ops_phi_biUnion (T : RTree) {o : Finset ℕ} (h0 : (0 : ℕ) ∉ o) :
    (opsPhi T o).biUnion (fun x => x.2.erase x.1) = o := by
  rw [opsPhi, Finset.image_biUnion]
  exact ops_biUnion_comp T h0

theorem ops_prod_phi (T : RTree) (o : Finset ℕ) (f : Finset ℕ → ℝ) :
    ∏ t ∈ tops T o, f (comp T o t) = ∏ x ∈ opsPhi T o, f x.2 := by
  rw [opsPhi, Finset.prod_image]
  intro a _ b _ h
  exact congrArg Sigma.fst h

/-- The tagged part of the option sums: `∑_{o ≠ ∅} ∏_{components Q of o} f(Q) ≤ 2` for
`f(Q) = e^κ u_a(Q)/λ + λ^{−|E(Q)|}` and `λ ≥ 2(e^κ + 2)|V|`. -/
theorem sum_prod_fTag_le (T : RTree) (B lam : ℝ) (p : ℕ)
    (hlam : 2 * (Real.exp oaiKappa + 2) * (T.V.card : ℝ) ≤ lam) :
    ∑ o ∈ (T.V.erase 0).powerset.filter (fun o => o ≠ ∅),
      ∏ t ∈ tops T o, fTag T B lam p (comp T o t) ≤ 2 := by
  have hV1 : (1 : ℝ) ≤ T.V.card := by exact_mod_cast Finset.card_pos.2 ⟨0, T.zero_mem⟩
  have hk : 0 < Real.exp oaiKappa := Real.exp_pos _
  have hlam0 : 0 ≤ lam := by nlinarith
  set f : (Σ _ : ℕ, Finset ℕ) → ℝ := fun x => fTag T B lam p x.2 with hf_def
  have hf : ∀ x, 0 ≤ f x := fun x => ops_fTag_nonneg T B hlam0 p x.2
  have hinj : Set.InjOn (opsPhi T)
      ((T.V.erase 0).powerset.filter (fun o => o ≠ ∅) : Set (Finset ℕ)) := by
    intro o ho o' ho' h
    have h0 := ops_zero_not_mem (Finset.mem_powerset.1 (Finset.mem_filter.1 ho).1)
    have h0' := ops_zero_not_mem (Finset.mem_powerset.1 (Finset.mem_filter.1 ho').1)
    rw [← ops_phi_biUnion T h0, ← ops_phi_biUnion T h0', h]
  have hsub : ((T.V.erase 0).powerset.filter (fun o => o ≠ ∅)).image (opsPhi T) ⊆
      (opsPairs T).powerset.erase ∅ := by
    intro S hS
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨ho1, ho2⟩ := Finset.mem_filter.1 ho
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_powerset.2
      (ops_phi_subset T (Finset.mem_powerset.1 ho1))⟩
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 ho2
    exact Finset.nonempty_iff_ne_empty.1
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem (compTop T o) hc)⟩
  have hpairs := ops_sum_fTag_pairs_le T B lam p hlam
  have hsig : ∑ x ∈ opsPairs T, f x =
      ∑ t ∈ T.V, ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card),
        fTag T B lam p Q := by
    rw [opsPairs, Finset.sum_sigma]
  calc ∑ o ∈ (T.V.erase 0).powerset.filter (fun o => o ≠ ∅),
        ∏ t ∈ tops T o, fTag T B lam p (comp T o t)
      = ∑ o ∈ (T.V.erase 0).powerset.filter (fun o => o ≠ ∅), ∏ x ∈ opsPhi T o, f x :=
        Finset.sum_congr rfl fun o _ => ops_prod_phi T o _
    _ = ∑ S ∈ ((T.V.erase 0).powerset.filter (fun o => o ≠ ∅)).image (opsPhi T),
          ∏ x ∈ S, f x := (Finset.sum_image (f := fun S => ∏ x ∈ S, f x) hinj).symm
    _ ≤ ∑ S ∈ (opsPairs T).powerset.erase ∅, ∏ x ∈ S, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ =>
          Finset.prod_nonneg fun x _ => hf x
    _ = ∏ x ∈ opsPairs T, (1 + f x) - 1 := by
        rw [Finset.prod_one_add, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _),
          Finset.prod_empty]
        ring
    _ ≤ Real.exp (∑ x ∈ opsPairs T, f x) - 1 := by
        linarith [Real.prod_one_add_le_exp_sum (opsPairs T) hf]
    _ ≤ 2 := by
        have he : Real.exp (∑ x ∈ opsPairs T, f x) ≤ Real.exp 1 :=
          Real.exp_le_exp.2 (by rw [hsig]; linarith)
        linarith [Real.exp_one_lt_d9]

/-! ### The ũ-part of the option sums -/

/-- A good origin is a vertex with exactly one child. -/
theorem ops_goodOrigins {n : ℕ} {b : ℕ → ℤ} {t : ℕ} (ht : t ∈ goodOrigins n b) :
    t ∈ (lineTree n b).V ∧ (lineTree n b).nChild t = 1 := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨hcE, hg⟩ := Finset.mem_filter.1 hc
  obtain ⟨hc0, hcV⟩ := Finset.mem_erase.1 hcE
  exact ⟨(lineTree n b).par_mem c hcV hc0, hg.1⟩

/-- A single good edge has center weight `β_Z² = θ`. -/
theorem ops_uW_good_edge {n : ℕ} {b : ℕ → ℤ} {B : ℝ} {p : ℕ} (hp : p ∉ coreBand B) {c : ℕ}
    (hc : c ∈ (lineTree n b).V) (hc0 : c ≠ 0) (hg : IsGoodEdge n b c) :
    uW (lineTree n b) B p {(lineTree n b).par c, c} = oaiTheta := by
  have hne : (lineTree n b).par c ≠ c := ((lineTree n b).par_lt c hc hc0).ne
  unfold uW RTree.subtreeWeight
  rw [Finset.card_pair hne, Finset.prod_pair hne, hg.1, hg.2.1]
  norm_num [oaiAa, oaiBeta, oaiTheta, hp]

/-- The ũ-part, core band: `∑ ũ_C = S_C(T) − (1 − β_C)|U|`. -/
theorem ops_sum_uTil_core {n : ℕ} {b : ℕ → ℤ} {B : ℝ} {U : Finset ℕ}
    (hU : U ⊆ goodOrigins n b) {p : ℕ} (hp : p ∈ coreBand B) :
    ∑ o ∈ ((lineTree n b).V.erase 0).powerset,
      (if (tops (lineTree n b) o).card = 1 then
        ∑ t ∈ tops (lineTree n b) o, uTil n b B U p o t else 0) =
      sBand (lineTree n b) B p - (1 - (1 + oaiA)⁻¹) * (U.card : ℝ) := by
  have hUV : U ⊆ (lineTree n b).V := fun t ht => (ops_goodOrigins (hU ht)).1
  rw [sum_tops_singleton_eq]
  have hterm : ∀ t ∈ (lineTree n b).V,
      ∑ Q ∈ (lineTree n b).V.powerset.filter
        (fun Q => (lineTree n b).IsSubtree Q t ∧ 2 ≤ Q.card), uTil n b B U p (Q.erase t) t =
      (1 - oaiBeta B p ^ (lineTree n b).nChild t) -
        (if t ∈ U then (1 - (1 + oaiA)⁻¹) else 0) := by
    intro t ht
    by_cases htU : t ∈ U
    · simp only [uTil, hp, htU, ↓reduceIte, Finset.sum_const_zero]
      rw [(ops_goodOrigins (hU htU)).2, pow_one]
      simp [oaiBeta, hp]
    · have h : ∀ Q ∈ (lineTree n b).V.powerset.filter
          (fun Q => (lineTree n b).IsSubtree Q t ∧ 2 ≤ Q.card),
          uTil n b B U p (Q.erase t) t = uW (lineTree n b) B p Q := by
        intro Q hQ
        simp only [uTil, hp, htU, ↓reduceIte]
        rw [Finset.insert_erase (Finset.mem_filter.1 hQ).2.1.1]
      rw [Finset.sum_congr rfl h, ops_sum_uW_top _ B p ht]
      simp [htU]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hUV, Finset.sum_const, nsmul_eq_mul]
  unfold sBand
  ring

/-- The ũ-part, center band, OAI (16.4): `∑ ũ_Z = S_Z(T) − (θ/2)|G| + θ|E(T) ∖ G|`. -/
theorem ops_sum_uTil_center {n : ℕ} {b : ℕ → ℤ} {B : ℝ} (U : Finset ℕ) {p : ℕ}
    (hp : p ∉ coreBand B) :
    ∑ o ∈ ((lineTree n b).V.erase 0).powerset,
      (if (tops (lineTree n b) o).card = 1 then
        ∑ t ∈ tops (lineTree n b) o, uTil n b B U p o t else 0) =
      sBand (lineTree n b) B p
        - oaiTheta / 2 * ((((lineTree n b).V.erase 0).filter (IsGoodEdge n b)).card : ℝ)
        + oaiTheta *
          ((((lineTree n b).V.erase 0).filter (fun c => ¬ IsGoodEdge n b c)).card : ℝ) := by
  have hterm : ∀ o ∈ ((lineTree n b).V.erase 0).powerset,
      (if (tops (lineTree n b) o).card = 1 then
        ∑ t ∈ tops (lineTree n b) o, uTil n b B U p o t else 0) =
      (if (tops (lineTree n b) o).card = 1 then
        ∑ t ∈ tops (lineTree n b) o, uW (lineTree n b) B p (insert t o) else 0) +
      (if o.card = 1 then
        (if ∀ c ∈ o, IsGoodEdge n b c then -(oaiTheta / 2) else oaiTheta) else 0) := by
    intro o ho
    have hoE := Finset.mem_powerset.1 ho
    by_cases h1 : (tops (lineTree n b) o).card = 1
    · obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h1
      simp only [ht, Finset.card_singleton, ↓reduceIte, Finset.sum_singleton]
      by_cases h2 : o.card = 1
      · obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 h2
        obtain ⟨hc0, hcV⟩ := Finset.mem_erase.1 (hoE (Finset.mem_singleton_self c))
        have hpc : (lineTree n b).par c ≠ c := ((lineTree n b).par_lt c hcV hc0).ne
        have htc : t = (lineTree n b).par c := by
          have h3 : tops (lineTree n b) {c} = {compTop (lineTree n b) {c} c} := by
            simp [tops]
          rw [h3, Finset.singleton_inj] at ht
          rw [← ht]
          exact ops_compTop_eq_par _ hcV hc0 (Finset.mem_singleton_self c)
            (by simpa using hpc)
        subst htc
        by_cases hg : IsGoodEdge n b c
        · simp only [uTil, hp, ↓reduceIte, Finset.card_singleton, Finset.mem_singleton,
            forall_eq, hg]
          rw [ops_uW_good_edge hp hcV hc0 hg]
          ring
        · simp only [uTil, hp, ↓reduceIte, Finset.card_singleton, Finset.mem_singleton,
            forall_eq, hg]
      · simp only [uTil, hp, h2, ↓reduceIte, add_zero]
    · have h2 : o.card ≠ 1 := by
        intro h2
        obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 h2
        apply h1
        simp [tops]
      simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, sum_tops_singleton_eq]
  have hu : ∑ t ∈ (lineTree n b).V, ∑ Q ∈ (lineTree n b).V.powerset.filter
      (fun Q => (lineTree n b).IsSubtree Q t ∧ 2 ≤ Q.card),
        uW (lineTree n b) B p (insert t (Q.erase t)) = sBand (lineTree n b) B p := by
    rw [← ops_sum_uW_eq_sBand]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun Q hQ => ?_
    rw [Finset.insert_erase (Finset.mem_filter.1 hQ).2.1.1]
  have hc : ∑ o ∈ ((lineTree n b).V.erase 0).powerset, (if o.card = 1 then
      (if ∀ c ∈ o, IsGoodEdge n b c then -(oaiTheta / 2) else oaiTheta) else 0) =
      ∑ c ∈ (lineTree n b).V.erase 0,
        (if IsGoodEdge n b c then -(oaiTheta / 2) else oaiTheta) := by
    rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.powersetCard_one,
      Finset.sum_map]
    simp
  rw [hu, hc, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-! ### The option sums -/

/-- The option sum of one prime (Lemma 16.4 summed over occurrence sets, with (16.3), (16.4)):
`∑_o optW p o ≤ 1 + p⁻¹(2 + ∑ ũ_a)`, the ũ-sum being `S_C − (1 − β_C)|U|` for core primes and
`S_Z − (θ/2)|G| + θ|E(T) ∖ G|` otherwise. -/
theorem sum_optW_le (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (U : Finset ℕ)
    (hU : U ⊆ goodOrigins n b) (lam : ℝ)
    (hlam : 2 * (Real.exp oaiKappa + 2) * ((lineTree n b).V.card : ℝ) ≤ lam)
    {p : ℕ} (hp : 0 < p) :
    ∑ o ∈ ((lineTree n b).V.erase 0).powerset, optW n b B U lam p o ≤
      1 + (p : ℝ)⁻¹ * (2 +
        if p ∈ coreBand B then
          sBand (lineTree n b) B p - (1 - (1 + oaiA)⁻¹) * (U.card : ℝ)
        else
          sBand (lineTree n b) B p
            - oaiTheta / 2 * ((((lineTree n b).V.erase 0).filter (IsGoodEdge n b)).card : ℝ)
            + oaiTheta *
              ((((lineTree n b).V.erase 0).filter (fun c => ¬ IsGoodEdge n b c)).card : ℝ)) := by
  have hterm : ∀ o ∈ ((lineTree n b).V.erase 0).powerset, optW n b B U lam p o =
      (if o = ∅ then 1 else 0) + (p : ℝ)⁻¹ *
        ((if (tops (lineTree n b) o).card = 1 then
          ∑ t ∈ tops (lineTree n b) o, uTil n b B U p o t else 0) +
        (if o ≠ ∅ then
          ∏ t ∈ tops (lineTree n b) o, fTag (lineTree n b) B lam p (comp (lineTree n b) o t)
          else 0)) := by
    intro o _
    by_cases ho : o = ∅
    · subst ho
      simp [optW, ops_tops_empty]
    · simp [optW, ho]
  have hsplit : ∑ o ∈ ((lineTree n b).V.erase 0).powerset, optW n b B U lam p o =
      1 + (p : ℝ)⁻¹ *
        (∑ o ∈ ((lineTree n b).V.erase 0).powerset,
          (if (tops (lineTree n b) o).card = 1 then
            ∑ t ∈ tops (lineTree n b) o, uTil n b B U p o t else 0) +
        ∑ o ∈ ((lineTree n b).V.erase 0).powerset.filter (fun o => o ≠ ∅),
          ∏ t ∈ tops (lineTree n b) o, fTag (lineTree n b) B lam p (comp (lineTree n b) o t)) := by
    rw [Finset.sum_filter, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib]
    congr 1
    simp
  have hF := sum_prod_fTag_le (lineTree n b) B lam p hlam
  have hp' : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  rw [hsplit]
  split_ifs with hpc
  · rw [ops_sum_uTil_core hU hpc]
    nlinarith
  · rw [ops_sum_uTil_center U hpc]
    nlinarith

/-- The pivot weights: the one-component occurrence sets with a given top `u` have total weight
`∑ (u_a + f) ≤ 3`. -/
theorem sum_pivot_weight_le (T : RTree) (B lam : ℝ) {p : ℕ} (hp : p ∈ coreBand B) {u : ℕ}
    (hu : u ∈ T.V) (hlam : 2 * (Real.exp oaiKappa + 2) * (T.V.card : ℝ) ≤ lam) :
    ∑ o ∈ (T.V.erase 0).powerset.filter (fun o => tops T o = {u}),
      (uW T B p (insert u o) + fTag T B lam p (insert u o)) ≤ 3 := by
  refine (ops_sum_fiber T u _).trans_le ?_
  have hins : ∀ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q u ∧ 2 ≤ Q.card),
      uW T B p (insert u (Q.erase u)) + fTag T B lam p (insert u (Q.erase u)) =
        uW T B p Q + fTag T B lam p Q := by
    intro Q hQ
    rw [Finset.insert_erase (Finset.mem_filter.1 hQ).2.1.1]
  rw [Finset.sum_congr rfl hins, Finset.sum_add_distrib, ops_sum_uW_top T B p hu]
  have hV1 : (1 : ℝ) ≤ T.V.card := by exact_mod_cast Finset.card_pos.2 ⟨0, T.zero_mem⟩
  have hlam0 : 0 ≤ lam := by nlinarith [Real.exp_pos oaiKappa]
  have hsingle := Finset.single_le_sum (f := fun t => ∑ Q ∈ T.V.powerset.filter
      (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card), fTag T B lam p Q)
    (fun t _ => Finset.sum_nonneg fun Q _ => ops_fTag_nonneg T B hlam0 p Q) hu
  have hpairs := ops_sum_fTag_pairs_le T B lam p hlam
  have hb := pow_nonneg (oaiBeta_pos B p).le (T.nChild u)
  linarith

end

end GelfondSarnak.Morphic
