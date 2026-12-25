import GelfondSarnak.Morphic.OAITree

/-!
# Subtree weights in a finite rooted tree

OAI Lemma 16.2: "For every finite rooted tree and every `A_a > 0` with `β_a = (1 + A_a)^{−1}`,
`Σ_{Q: |E(Q)|≥1} u_a(Q) = S_a(T) ≤ |V(T)|`", where `u_a(Q) = A^{|E(Q)|} ∏_{v∈V(Q)} β^{s(v)}`,
`S_a(T) = Σ_v (1 − β^{s(v)})`, `s(v)` is the number of children of `v` in the full tree, and a
subtree is a connected subgraph (its top is its vertex nearest the root).

Lean representation. For a rooted tree `T` (`RTree`, root `0`, parents of smaller index) the
number of children of `v` is `nChild v`; a subtree with top `t` is a vertex set `Q` with
`t ∈ Q ⊆ V` such that every vertex of `Q` other than `t` is not the root and has its parent in
`Q` (`IsSubtree`); its weight is `subtreeWeight A β Q = A^{|Q| − 1} ∏_{v∈Q} β^{s(v)}`.

Main results.
* `sum_subtreeWeight_top`: for `A > 0`, `β = (1 + A)⁻¹` and every vertex `t`, the weights of
  the subtrees with top `t` sum to `1`.
* `sum_subtreeWeight`: identity (16.3), `Σ_t Σ_{Q top t, |Q| ≥ 2} u(Q) = Σ_t (1 − β^{s(t)})`.

Proof of the first identity: induction on `|V|`. If `t` is the largest vertex, the only subtree
with top `t` is `{t}`, of weight `1` (the largest vertex has no children). Otherwise remove the
largest vertex `m` (a leaf, `m ≠ t`). A subtree of the smaller tree `T'` with top `t` is either
a subtree of `T` (its weight gains a factor `β` iff it contains the parent of `m`), or, when it
contains the parent of `m`, it extends to a subtree `Q ∪ {m}` of `T`, of weight `A β` times its
weight in `T'`. Since `β + A β = 1`, the total is unchanged.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Classical

namespace RTree

/-- The number of children `s(v)`. -/
def nChild (T : RTree) (v : ℕ) : ℕ := (T.V.filter fun c => c ≠ 0 ∧ T.par c = v).card

/-- `Q` is a subtree with top `t`: `t ∈ Q ⊆ V`, and every other vertex of `Q` is not the root
and has its parent in `Q`. -/
def IsSubtree (T : RTree) (Q : Finset ℕ) (t : ℕ) : Prop :=
  t ∈ Q ∧ Q ⊆ T.V ∧ ∀ v ∈ Q, v ≠ t → v ≠ 0 ∧ T.par v ∈ Q

/-- The weight `u(Q) = A^{|E(Q)|} ∏_{v∈Q} β^{s(v)}`, with `|E(Q)| = |Q| − 1`. -/
def subtreeWeight (T : RTree) (A β : ℝ) (Q : Finset ℕ) : ℝ :=
  A ^ (Q.card - 1) * ∏ v ∈ Q, β ^ T.nChild v

/-! ### Removing the largest vertex -/

/-- Removing a largest vertex `m ≠ 0` (necessarily a leaf) gives a rooted tree. -/
def eraseMax (T : RTree) (m : ℕ) (hm0 : m ≠ 0) (hmax : ∀ v ∈ T.V, v ≤ m) : RTree where
  V := T.V.erase m
  par := T.par
  zero_mem := Finset.mem_erase.2 ⟨fun h => hm0 h.symm, T.zero_mem⟩
  par_mem := by
    intro v hv hv0
    have hvV := Finset.mem_of_mem_erase hv
    refine Finset.mem_erase.2 ⟨?_, T.par_mem v hvV hv0⟩
    have h1 := T.par_lt v hvV hv0
    have h2 := hmax v hvV
    omega
  par_lt := fun v hv hv0 => T.par_lt v (Finset.mem_of_mem_erase hv) hv0

/-- A largest vertex has no children. -/
theorem nChild_eq_zero_of_max (T : RTree) {m : ℕ} (hmax : ∀ v ∈ T.V, v ≤ m) :
    T.nChild m = 0 := by
  unfold nChild
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro c hc ⟨hc0, hpc⟩
  have h1 := T.par_lt c hc hc0
  have h2 := hmax c hc
  omega

/-- Removing the largest vertex `m` removes one child of `par m`. -/
theorem nChild_eraseMax (T : RTree) {m : ℕ} (hm : m ∈ T.V) (hm0 : m ≠ 0)
    (hmax : ∀ v ∈ T.V, v ≤ m) (v : ℕ) :
    T.nChild v = (T.eraseMax m hm0 hmax).nChild v + if T.par m = v then 1 else 0 := by
  unfold nChild
  change (T.V.filter fun c => c ≠ 0 ∧ T.par c = v).card =
    ((T.V.erase m).filter fun c => c ≠ 0 ∧ T.par c = v).card + if T.par m = v then 1 else 0
  conv_lhs => rw [← Finset.insert_erase hm]
  rw [Finset.filter_insert]
  by_cases h : T.par m = v
  · rw [if_pos ⟨hm0, h⟩, if_pos h, Finset.card_insert_of_notMem]
    intro hmem
    exact Finset.notMem_erase m T.V (Finset.mem_of_mem_filter m hmem)
  · rw [if_neg (fun h' => h h'.2), if_neg h, add_zero]

theorem isSubtree_eraseMax_iff (T : RTree) {m : ℕ} (hm0 : m ≠ 0) (hmax : ∀ v ∈ T.V, v ≤ m)
    {Q : Finset ℕ} {t : ℕ} (hQ : Q ⊆ T.V.erase m) :
    T.IsSubtree Q t ↔ (T.eraseMax m hm0 hmax).IsSubtree Q t := by
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, hQ, h3⟩
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, hQ.trans (Finset.erase_subset _ _), h3⟩

theorem isSubtree_insert_max_iff (T : RTree) {m : ℕ} (hm : m ∈ T.V) (hm0 : m ≠ 0)
    (hmax : ∀ v ∈ T.V, v ≤ m) {Q : Finset ℕ} {t : ℕ} (ht : t ≠ m) (hQ : Q ⊆ T.V.erase m) :
    T.IsSubtree (insert m Q) t ↔ (T.eraseMax m hm0 hmax).IsSubtree Q t ∧ T.par m ∈ Q := by
  constructor
  · rintro ⟨h1, -, h3⟩
    have htQ : t ∈ Q := (Finset.mem_insert.1 h1).resolve_left ht
    refine ⟨⟨htQ, hQ, ?_⟩, ?_⟩
    · intro v hv hvt
      obtain ⟨hv0, hpv⟩ := h3 v (Finset.mem_insert_of_mem hv) hvt
      refine ⟨hv0, (Finset.mem_insert.1 hpv).resolve_left ?_⟩
      have hvV := Finset.mem_of_mem_erase (hQ hv)
      have h1 := T.par_lt v hvV hv0
      have h2 := hmax v hvV
      omega
    · obtain ⟨-, hpm⟩ := h3 m (Finset.mem_insert_self _ _) (Ne.symm ht)
      refine (Finset.mem_insert.1 hpm).resolve_left ?_
      have := T.par_lt m hm hm0
      omega
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨Finset.mem_insert_of_mem h1,
      Finset.insert_subset hm (h2.trans (Finset.erase_subset _ _)), ?_⟩
    intro v hv hvt
    rcases Finset.mem_insert.1 hv with hvm | hv
    · rw [hvm]
      exact ⟨hm0, Finset.mem_insert_of_mem h4⟩
    · obtain ⟨a, b⟩ := h3 v hv hvt
      exact ⟨a, Finset.mem_insert_of_mem b⟩

theorem subtreeWeight_eraseMax (T : RTree) {m : ℕ} (hm : m ∈ T.V) (hm0 : m ≠ 0)
    (hmax : ∀ v ∈ T.V, v ≤ m) (A β : ℝ) (Q : Finset ℕ) :
    T.subtreeWeight A β Q =
      (T.eraseMax m hm0 hmax).subtreeWeight A β Q * (if T.par m ∈ Q then β else 1) := by
  unfold subtreeWeight
  have h : ∀ v, β ^ T.nChild v =
      β ^ (T.eraseMax m hm0 hmax).nChild v * (if T.par m = v then β else 1) := by
    intro v
    rw [T.nChild_eraseMax hm hm0 hmax v, pow_add]
    split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun v _ => h v), Finset.prod_mul_distrib,
    Finset.prod_ite_eq Q (T.par m) (fun _ => β)]
  ring

theorem subtreeWeight_insert_max (T : RTree) {m : ℕ} (hm : m ∈ T.V) (hm0 : m ≠ 0)
    (hmax : ∀ v ∈ T.V, v ≤ m) (A β : ℝ) {Q : Finset ℕ} (hQ : Q ⊆ T.V.erase m)
    (hne : Q.Nonempty) (hpm : T.par m ∈ Q) :
    T.subtreeWeight A β (insert m Q) =
      A * β * (T.eraseMax m hm0 hmax).subtreeWeight A β Q := by
  have hmQ : m ∉ Q := fun h => (Finset.mem_erase.1 (hQ h)).1 rfl
  have h := T.subtreeWeight_eraseMax hm hm0 hmax A β Q
  rw [if_pos hpm] at h
  obtain ⟨k, hk⟩ : ∃ k, Q.card = k + 1 := ⟨Q.card - 1, by have := hne.card_pos; omega⟩
  unfold subtreeWeight at h ⊢
  rw [Finset.card_insert_of_notMem hmQ, Finset.prod_insert hmQ, T.nChild_eq_zero_of_max hmax,
    pow_zero, one_mul, hk]
  rw [hk, Nat.add_sub_cancel] at h
  rw [Nat.add_sub_cancel]
  calc A ^ (k + 1) * ∏ v ∈ Q, β ^ T.nChild v = A * (A ^ k * ∏ v ∈ Q, β ^ T.nChild v) := by ring
    _ = A * ((A ^ k * ∏ v ∈ Q, β ^ (T.eraseMax m hm0 hmax).nChild v) * β) := by rw [h]
    _ = A * β * (A ^ k * ∏ v ∈ Q, β ^ (T.eraseMax m hm0 hmax).nChild v) := by ring

/-- The singleton `{t}` is a subtree with top `t`. -/
theorem isSubtree_singleton (T : RTree) {t : ℕ} (ht : t ∈ T.V) : T.IsSubtree {t} t :=
  ⟨Finset.mem_singleton_self t, Finset.singleton_subset_iff.2 ht,
    fun _ hv hvt => absurd (Finset.mem_singleton.1 hv) hvt⟩

theorem subtreeWeight_singleton (T : RTree) (A β : ℝ) (t : ℕ) :
    T.subtreeWeight A β {t} = β ^ T.nChild t := by
  simp [subtreeWeight]

/-! ### The identities -/

theorem sum_subtreeWeight_top_aux {A : ℝ} (hA : 0 < A) (n : ℕ) :
    ∀ T : RTree, T.V.card = n → ∀ t ∈ T.V,
      ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t), T.subtreeWeight A (1 + A)⁻¹ Q = 1 := by
  induction n with
  | zero =>
    intro T hT t ht
    rw [Finset.card_eq_zero] at hT
    rw [hT] at ht
    simp at ht
  | succ n ih =>
    intro T hT t ht
    obtain ⟨m, hmV, hmax⟩ : ∃ m ∈ T.V, ∀ v ∈ T.V, v ≤ m :=
      ⟨T.V.max' ⟨t, ht⟩, Finset.max'_mem _ _, fun v hv => Finset.le_max' _ v hv⟩
    by_cases htm : t = m
    · -- `t` is the largest vertex: the only subtree with top `t` is `{t}`
      have hfilt : T.V.powerset.filter (fun Q => T.IsSubtree Q t) = {{t}} := by
        ext Q
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨hQV, h1, -, h3⟩
          rw [Finset.eq_singleton_iff_unique_mem]
          refine ⟨h1, fun v hv => ?_⟩
          by_contra hvt
          have hne : (Q.erase t).Nonempty := ⟨v, Finset.mem_erase.2 ⟨hvt, hv⟩⟩
          have hw : (Q.erase t).min' hne ∈ Q.erase t := Finset.min'_mem _ _
          obtain ⟨hwt, hwQ⟩ := Finset.mem_erase.1 hw
          obtain ⟨hw0, hpw⟩ := h3 _ hwQ hwt
          have hwV := hQV hwQ
          have hlt := T.par_lt _ hwV hw0
          by_cases hpt : T.par ((Q.erase t).min' hne) = t
          · have := hmax _ hwV
            omega
          · have := Finset.min'_le (Q.erase t) _ (Finset.mem_erase.2 ⟨hpt, hpw⟩)
            omega
        · rintro rfl
          exact ⟨Finset.singleton_subset_iff.2 ht, T.isSubtree_singleton ht⟩
      rw [hfilt, Finset.sum_singleton, subtreeWeight_singleton, htm,
        T.nChild_eq_zero_of_max hmax, pow_zero]
    · -- remove the largest vertex `m`
      have hm0 : m ≠ 0 := by
        have := hmax t ht
        omega
      have hT'card : (T.eraseMax m hm0 hmax).V.card = n := by
        change (T.V.erase m).card = n
        rw [Finset.card_erase_of_mem hmV, hT, Nat.add_sub_cancel]
      have htT' : t ∈ (T.eraseMax m hm0 hmax).V := Finset.mem_erase.2 ⟨htm, ht⟩
      have IH := ih _ hT'card t htT'
      rw [Finset.sum_filter] at IH ⊢
      rw [← Finset.insert_erase hmV, Finset.sum_powerset_insert (Finset.notMem_erase m T.V),
        ← Finset.sum_add_distrib]
      refine Eq.trans ?_ IH
      refine Finset.sum_congr rfl (fun Q hQ' => ?_)
      have hQ : Q ⊆ T.V.erase m := Finset.mem_powerset.1 hQ'
      have hβ : (1 + A)⁻¹ * (1 + A) = 1 := inv_mul_cancel₀ (by positivity)
      by_cases h' : (T.eraseMax m hm0 hmax).IsSubtree Q t
      · have hne : Q.Nonempty := ⟨t, h'.1⟩
        rw [if_pos ((T.isSubtree_eraseMax_iff hm0 hmax hQ).2 h'), if_pos h',
          T.subtreeWeight_eraseMax hmV hm0 hmax]
        by_cases hp : T.par m ∈ Q
        · rw [if_pos ((T.isSubtree_insert_max_iff hmV hm0 hmax htm hQ).2 ⟨h', hp⟩), if_pos hp,
            T.subtreeWeight_insert_max hmV hm0 hmax _ _ hQ hne hp]
          linear_combination ((T.eraseMax m hm0 hmax).subtreeWeight A (1 + A)⁻¹ Q) * hβ
        · rw [if_neg (fun h => hp ((T.isSubtree_insert_max_iff hmV hm0 hmax htm hQ).1 h).2),
            if_neg hp]
          ring
      · rw [if_neg (fun h => h' ((T.isSubtree_eraseMax_iff hm0 hmax hQ).1 h)),
          if_neg (fun h => h' ((T.isSubtree_insert_max_iff hmV hm0 hmax htm hQ).1 h).1),
          if_neg h']
        ring

theorem sum_subtreeWeight_top (T : RTree) {A : ℝ} (hA : 0 < A) {t : ℕ} (ht : t ∈ T.V) :
    ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t), T.subtreeWeight A (1 + A)⁻¹ Q = 1 :=
  sum_subtreeWeight_top_aux hA _ T rfl t ht

/-- OAI Lemma 16.2, identity (16.3). -/
theorem sum_subtreeWeight (T : RTree) {A : ℝ} (hA : 0 < A) :
    ∑ t ∈ T.V, ∑ Q ∈ T.V.powerset.filter (fun Q => T.IsSubtree Q t ∧ 2 ≤ Q.card),
        T.subtreeWeight A (1 + A)⁻¹ Q =
      ∑ t ∈ T.V, (1 - ((1 + A)⁻¹) ^ T.nChild t) := by
  refine Finset.sum_congr rfl (fun t ht => ?_)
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
    subtreeWeight_singleton]

end RTree

end

end GelfondSarnak.Morphic
