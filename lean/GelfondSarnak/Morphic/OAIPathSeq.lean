import GelfondSarnak.Morphic.OAITreePaths

/-!
# Tree paths as vertex sequences

OAI, proof of Lemma 14.3: "Every gap contains a nonfixed prime label. Otherwise all its edge
labels are fixed and lit, so the path is fully divisible. ... Taking extra prime `p` and the whole
path as suffix gives a qualifying specification."

To turn a tree path into a path specification we list its vertices: from `u` up to `lca u v`
and down to `v` (`RTree.pathSeq`). With `a = d(u) − d(lca)` and `m = |pathE u v|`:

* `pathSeq 0 = u`, `pathSeq m = v`, all `pathSeq i` lie on the path and are distinct;
* step `i < m` goes up (`i < a`, `pathSeq (i+1) = par (pathSeq i)`) or down
  (`pathSeq i = par (pathSeq (i+1))`); its lower endpoint `pathChild i` is an edge of the path,
  and `i ↦ pathChild i` is injective;
* `pos δ (pathSeq (i+1)) − pos δ (pathSeq i) = ∓ δ (pathChild i)` (`pos_pathSeq_succ`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

namespace RTree

variable (T : RTree)

/-- The `i`-th iterated parent `par^[i] u`. -/
def up (i u : ℕ) : ℕ := T.par^[i] u

theorem up_zero (u : ℕ) : T.up 0 u = u := rfl

theorem up_succ (i u : ℕ) : T.up (i + 1) u = T.par (T.up i u) :=
  Function.iterate_succ_apply' _ _ _

theorem up_spec {u : ℕ} (hu : u ∈ T.V) :
    ∀ i ≤ T.depth u, T.up i u ∈ T.anc u ∧ T.depth (T.up i u) + i = T.depth u := by
  intro i
  induction i with
  | zero => intro _; exact ⟨T.mem_anc_self u, by rw [up_zero]; omega⟩
  | succ i ih =>
    intro hi
    obtain ⟨hw, hwd⟩ := ih (by omega)
    have hwV := T.mem_V_of_mem_anc hu hw
    have hw0 : T.up i u ≠ 0 := by
      intro h0
      rw [h0, depth_zero] at hwd
      omega
    rw [up_succ]
    refine ⟨T.mem_anc_of_mem_anc hu hw (T.par_mem_anc hwV hw0), ?_⟩
    have := T.depth_par hwV hw0
    omega

/-- Two ancestors of `u` of equal depth coincide. -/
theorem eq_of_mem_anc_of_depth_eq {u w w' : ℕ} (hu : u ∈ T.V) (hw : w ∈ T.anc u)
    (hw' : w' ∈ T.anc u) (hd : T.depth w = T.depth w') : w = w' := by
  have hwV := T.mem_V_of_mem_anc hu hw
  have hw'V := T.mem_V_of_mem_anc hu hw'
  rcases T.anc_total hu hw hw' with h | h
  · by_contra hne
    have := T.depth_lt_of_mem_anc hw'V h hne
    omega
  · by_contra hne
    have := T.depth_lt_of_mem_anc hwV h (Ne.symm hne)
    omega

theorem depth_lca_le_left {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    T.depth (T.lca u v) ≤ T.depth u :=
  T.depth_le_of_mem_anc hu (Finset.mem_inter.1 (T.lca_mem_anc hu hv)).1

theorem depth_lca_le_right {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    T.depth (T.lca u v) ≤ T.depth v :=
  T.depth_le_of_mem_anc hv (Finset.mem_inter.1 (T.lca_mem_anc hu hv)).2

/-- `par^[d(u) − d(lca)] u = lca u v`. -/
theorem up_eq_lca_left {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    T.up (T.depth u - T.depth (T.lca u v)) u = T.lca u v := by
  have hl := T.depth_lca_le_left hu hv
  obtain ⟨h1, h2⟩ := T.up_spec hu (T.depth u - T.depth (T.lca u v)) (by omega)
  exact T.eq_of_mem_anc_of_depth_eq hu h1 (Finset.mem_inter.1 (T.lca_mem_anc hu hv)).1
    (by omega)

theorem up_eq_lca_right {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    T.up (T.depth v - T.depth (T.lca u v)) v = T.lca u v := by
  rw [T.lca_comm]
  exact T.up_eq_lca_left hv hu

/-- An ancestor of `u` deeper than `lca u v` is not an ancestor of `v`. -/
theorem not_mem_anc_of_deep {u v w : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) (hw : w ∈ T.anc u)
    (hd : T.depth (T.lca u v) < T.depth w) : w ∉ T.anc v := by
  intro hwv
  have hwl := T.mem_anc_lca hu hv hw hwv
  have hlV := T.mem_V_of_mem_anc hu (Finset.mem_inter.1 (T.lca_mem_anc hu hv)).1
  have := T.depth_le_of_mem_anc hlV hwl
  omega

/-- The vertex sequence of the path from `u` to `v`: up from `u` to `lca u v`, then down. -/
def pathSeq (u v i : ℕ) : ℕ :=
  if i ≤ T.depth u - T.depth (T.lca u v) then T.up i u
  else T.up (T.depth u + T.depth v - 2 * T.depth (T.lca u v) - i) v

/-- The lower endpoint of step `i` of `pathSeq`. -/
def pathChild (u v i : ℕ) : ℕ :=
  if i < T.depth u - T.depth (T.lca u v) then T.pathSeq u v i else T.pathSeq u v (i + 1)

theorem card_pathE_eq {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    (T.pathE u v).card = (T.depth u - T.depth (T.lca u v)) +
      (T.depth v - T.depth (T.lca u v)) := by
  have := T.card_pathE hu hv
  have h1 := T.depth_lca_le_left hu hv
  have h2 := T.depth_lca_le_right hu hv
  omega

theorem pathSeq_zero (u v : ℕ) : T.pathSeq u v 0 = u := by
  unfold pathSeq
  rw [if_pos (Nat.zero_le _)]
  rfl

theorem pathSeq_card {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) :
    T.pathSeq u v (T.pathE u v).card = v := by
  rw [T.card_pathE_eq hu hv]
  have h1 := T.depth_lca_le_left hu hv
  have h2 := T.depth_lca_le_right hu hv
  unfold pathSeq
  by_cases hb : T.depth v - T.depth (T.lca u v) = 0
  · rw [if_pos (by omega), hb, Nat.add_zero, T.up_eq_lca_left hu hv]
    have hl := (Finset.mem_inter.1 (T.lca_mem_anc hu hv)).2
    exact T.eq_of_mem_anc_of_depth_eq hv hl (T.mem_anc_self v) (by omega)
  · rw [if_neg (by omega)]
    rw [show T.depth u + T.depth v - 2 * T.depth (T.lca u v) -
      (T.depth u - T.depth (T.lca u v) + (T.depth v - T.depth (T.lca u v))) = 0 by omega]
    rfl

/-- Membership facts for the vertices of the sequence: the first part lies in `anc u`, the second
in `anc v`, with the corresponding depths. -/
theorem pathSeq_up {u v i : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V)
    (hi : i ≤ T.depth u - T.depth (T.lca u v)) :
    T.pathSeq u v i ∈ T.anc u ∧ T.depth (T.pathSeq u v i) + i = T.depth u := by
  unfold pathSeq
  rw [if_pos hi]
  exact T.up_spec hu i (by have := T.depth_lca_le_left hu hv; omega)

theorem pathSeq_down {u v i : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V)
    (hi : T.depth u - T.depth (T.lca u v) < i)
    (_hm : i ≤ (T.depth u - T.depth (T.lca u v)) + (T.depth v - T.depth (T.lca u v))) :
    T.pathSeq u v i ∈ T.anc v ∧ T.depth (T.pathSeq u v i) + (T.depth u + T.depth v -
      2 * T.depth (T.lca u v) - i) = T.depth v := by
  have h1 := T.depth_lca_le_left hu hv
  have h2 := T.depth_lca_le_right hu hv
  unfold pathSeq
  rw [if_neg (by omega)]
  exact T.up_spec hv _ (by omega)

theorem pathSeq_mem_pathV {u v i : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V)
    (hi : i ≤ (T.pathE u v).card) : T.pathSeq u v i ∈ T.pathV u v := by
  rw [T.card_pathE_eq hu hv] at hi
  have h1 := T.depth_lca_le_left hu hv
  have h2 := T.depth_lca_le_right hu hv
  have hl := T.lca_mem_anc hu hv
  by_cases hia : i ≤ T.depth u - T.depth (T.lca u v)
  · obtain ⟨hw, hwd⟩ := T.pathSeq_up hu hv hia
    by_cases hdeep : T.depth (T.lca u v) < T.depth (T.pathSeq u v i)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_sdiff.2
        ⟨hw, T.not_mem_anc_of_deep hu hv hw hdeep⟩))
    · have : T.pathSeq u v i = T.lca u v :=
        T.eq_of_mem_anc_of_depth_eq hu hw (Finset.mem_inter.1 hl).1 (by omega)
      rw [this]; exact Finset.mem_insert_self _ _
  · obtain ⟨hw, hwd⟩ := T.pathSeq_down hu hv (by omega) hi
    have hdeep : T.depth (T.lca u v) < T.depth (T.pathSeq u v i) := by omega
    have hl' : T.depth (T.lca v u) < T.depth (T.pathSeq u v i) := by rwa [T.lca_comm]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.2
      ⟨hw, T.not_mem_anc_of_deep hv hu hw hl'⟩))

theorem pathSeq_mem_V {u v i : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V)
    (hi : i ≤ (T.pathE u v).card) : T.pathSeq u v i ∈ T.V :=
  T.pathV_subset_V hu hv (T.pathSeq_mem_pathV hu hv hi)

/-- The steps of `pathSeq`: up before the top, down after it. -/
theorem pathSeq_step {u v i : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V)
    (hi : i < (T.pathE u v).card) :
    (i < T.depth u - T.depth (T.lca u v) ∧ T.pathSeq u v i ≠ 0 ∧
        T.pathSeq u v (i + 1) = T.par (T.pathSeq u v i)) ∨
      (T.depth u - T.depth (T.lca u v) ≤ i ∧ T.pathSeq u v (i + 1) ≠ 0 ∧
        T.pathSeq u v i = T.par (T.pathSeq u v (i + 1))) := by
  rw [T.card_pathE_eq hu hv] at hi
  have h1 := T.depth_lca_le_left hu hv
  have h2 := T.depth_lca_le_right hu hv
  by_cases hia : i < T.depth u - T.depth (T.lca u v)
  · left
    refine ⟨hia, ?_, ?_⟩
    · obtain ⟨-, hwd⟩ := T.pathSeq_up hu hv hia.le
      intro h0; rw [h0, depth_zero] at hwd; omega
    · unfold pathSeq
      rw [if_pos (by omega), if_pos hia.le, up_succ]
  · right
    push Not at hia
    have hdn := T.pathSeq_down hu hv (i := i + 1) (by omega) (by omega)
    refine ⟨hia, ?_, ?_⟩
    · intro h0; rw [h0, depth_zero] at hdn; omega
    · by_cases hia' : i = T.depth u - T.depth (T.lca u v)
      · have e1 : T.pathSeq u v i = T.lca u v := by
          unfold pathSeq; rw [if_pos hia'.le, hia', T.up_eq_lca_left hu hv]
        have e2 : T.pathSeq u v (i + 1) = T.up (T.depth v - T.depth (T.lca u v) - 1) v := by
          unfold pathSeq; rw [if_neg (by omega)]; congr 1; omega
        rw [e1, e2, ← up_succ, show T.depth v - T.depth (T.lca u v) - 1 + 1 =
          T.depth v - T.depth (T.lca u v) by omega, T.up_eq_lca_right hu hv]
      · have e1 : T.pathSeq u v i =
            T.up (T.depth u + T.depth v - 2 * T.depth (T.lca u v) - i) v := by
          unfold pathSeq; rw [if_neg (by omega)]
        have e2 : T.pathSeq u v (i + 1) =
            T.up (T.depth u + T.depth v - 2 * T.depth (T.lca u v) - (i + 1)) v := by
          unfold pathSeq; rw [if_neg (by omega)]
        rw [e1, e2, ← up_succ]
        congr 1
        omega

theorem pathChild_mem_pathE {u v i : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V)
    (hi : i < (T.pathE u v).card) : T.pathChild u v i ∈ T.pathE u v := by
  have hm := T.card_pathE_eq hu hv
  have h1 := T.depth_lca_le_left hu hv
  have h2 := T.depth_lca_le_right hu hv
  unfold pathChild
  by_cases hia : i < T.depth u - T.depth (T.lca u v)
  · rw [if_pos hia]
    obtain ⟨hw, hwd⟩ := T.pathSeq_up hu hv hia.le
    exact Finset.mem_union_left _ (Finset.mem_sdiff.2
      ⟨hw, T.not_mem_anc_of_deep hu hv hw (by omega)⟩)
  · rw [if_neg hia]
    obtain ⟨hw, hwd⟩ := T.pathSeq_down hu hv (i := i + 1) (by omega) (by omega)
    have hl' : T.depth (T.lca v u) < T.depth (T.pathSeq u v (i + 1)) := by
      rw [T.lca_comm]; omega
    exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hw, T.not_mem_anc_of_deep hv hu hw hl'⟩)

/-- Distinct steps have distinct lower endpoints. -/
theorem pathChild_injOn {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) {i j : ℕ}
    (hi : i < (T.pathE u v).card) (hj : j < (T.pathE u v).card)
    (h : T.pathChild u v i = T.pathChild u v j) : i = j := by
  have hm := T.card_pathE_eq hu hv
  have h1 := T.depth_lca_le_left hu hv
  have h2 := T.depth_lca_le_right hu hv
  have key : ∀ k < (T.pathE u v).card,
      (k < T.depth u - T.depth (T.lca u v) ∧ T.pathChild u v k ∈ T.anc u ∧
        T.depth (T.pathChild u v k) + k = T.depth u) ∨
      (T.depth u - T.depth (T.lca u v) ≤ k ∧ T.pathChild u v k ∈ T.anc v ∧
        T.pathChild u v k ∉ T.anc u ∧ T.depth (T.pathChild u v k) +
          (T.depth u + T.depth v - 2 * T.depth (T.lca u v) - (k + 1)) = T.depth v) := by
    intro k hk
    unfold pathChild
    by_cases hka : k < T.depth u - T.depth (T.lca u v)
    · left; rw [if_pos hka]; exact ⟨hka, T.pathSeq_up hu hv hka.le⟩
    · right
      rw [if_neg hka]
      obtain ⟨hw, hwd⟩ := T.pathSeq_down hu hv (i := k + 1) (by omega) (by omega)
      have hl' : T.depth (T.lca v u) < T.depth (T.pathSeq u v (k + 1)) := by
        rw [T.lca_comm]; omega
      exact ⟨by omega, hw, T.not_mem_anc_of_deep hv hu hw hl', hwd⟩
  rcases key i hi with ⟨hia, hiu, hid⟩ | ⟨hia, hiv, hiu, hid⟩ <;>
    rcases key j hj with ⟨hja, hju, hjd⟩ | ⟨hja, hjv, hju, hjd⟩
  · rw [h] at hid; omega
  · rw [h] at hiu; exact absurd hiu hju
  · rw [h] at hiu; exact absurd hju hiu
  · rw [h] at hid; omega

/-- Offsets along the sequence: `pos δ (pathSeq (i+1)) − pos δ (pathSeq i) = ∓ δ(pathChild i)`,
with `−` on the way up. -/
theorem pos_pathSeq_succ (δ : ℕ → ℤ) {u v i : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V)
    (hi : i < (T.pathE u v).card) :
    T.pos δ (T.pathSeq u v (i + 1)) - T.pos δ (T.pathSeq u v i) =
      if i < T.depth u - T.depth (T.lca u v) then -δ (T.pathChild u v i)
      else δ (T.pathChild u v i) := by
  rcases T.pathSeq_step hu hv hi with ⟨hia, h0, hpar⟩ | ⟨hia, h0, hpar⟩
  · have hV := T.pathSeq_mem_V hu hv (i := i) (by omega)
    rw [if_pos hia, hpar, T.pos_par δ hV h0]
    unfold pathChild
    rw [if_pos hia]
    ring
  · have hV := T.pathSeq_mem_V hu hv (i := i + 1) (by omega)
    rw [if_neg (by omega), hpar, T.pos_par δ hV h0]
    unfold pathChild
    rw [if_neg (by omega)]
    ring

/-- The vertices of the sequence are distinct. -/
theorem pathSeq_injOn {u v : ℕ} (hu : u ∈ T.V) (hv : v ∈ T.V) {i j : ℕ}
    (hi : i ≤ (T.pathE u v).card) (hj : j ≤ (T.pathE u v).card)
    (h : T.pathSeq u v i = T.pathSeq u v j) : i = j := by
  have hm := T.card_pathE_eq hu hv
  have h1 := T.depth_lca_le_left hu hv
  have h2 := T.depth_lca_le_right hu hv
  have key : ∀ k ≤ (T.pathE u v).card,
      (k ≤ T.depth u - T.depth (T.lca u v) ∧ T.pathSeq u v k ∈ T.anc u ∧
        T.depth (T.pathSeq u v k) + k = T.depth u) ∨
      (T.depth u - T.depth (T.lca u v) < k ∧ T.pathSeq u v k ∉ T.anc u ∧
        T.depth (T.pathSeq u v k) + (T.depth u + T.depth v - 2 * T.depth (T.lca u v) - k) =
          T.depth v) := by
    intro k hk
    by_cases hka : k ≤ T.depth u - T.depth (T.lca u v)
    · left; exact ⟨hka, T.pathSeq_up hu hv hka⟩
    · right
      obtain ⟨hw, hwd⟩ := T.pathSeq_down hu hv (i := k) (by omega) (by omega)
      have hl' : T.depth (T.lca v u) < T.depth (T.pathSeq u v k) := by
        rw [T.lca_comm]; omega
      exact ⟨by omega, T.not_mem_anc_of_deep hv hu hw hl', hwd⟩
  rcases key i hi with ⟨hia, hiu, hid⟩ | ⟨hia, hiu, hid⟩ <;>
    rcases key j hj with ⟨hja, hju, hjd⟩ | ⟨hja, hju, hjd⟩
  · rw [h] at hid; omega
  · rw [h] at hiu; exact absurd hiu hju
  · rw [h] at hiu; exact absurd hju hiu
  · rw [h] at hid; omega

end RTree

end

end GelfondSarnak.Morphic
