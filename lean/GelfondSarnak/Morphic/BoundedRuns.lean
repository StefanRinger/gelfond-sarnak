import GelfondSarnak.Morphic.CopyCount

/-!
# Runs of bounded letters

Paper, proof of d:bounded-components, second paragraph: "Every growing letter has a growing
child. Write `σ(a) = v_a b_a w_a` with `b_a` its first growing child and `v_a` bounded. The
leading bounded run of `σ^n(a)` is `σ^{n−1}(v_a) σ^{n−2}(v_{b_a}) ⋯ v_{b^{n−1}(a)}`. The finite
orbit of `b` is eventually periodic. Except for boundedly many initial and final factors,
this is a periodic list of fixed words. … For a bounded-letter factor of an arbitrary
iterate, descend to a child containing it as long as possible. At its first split there are
two partial runs and only boundedly many complete intermediate children. A complete growing
child is impossible because its iterate contains a growing letter."

The statements here are generic: a substitution `σ`, an output map `out`, and a set `gr` of
marked letters such that every marked letter has a marked child and the tiles of unmarked
letters stabilize. The tiles are `gtile n a = π σ^n(a)`. The result (`infix_pieces`): every
factor of a tile without marked slots is a concatenation of at most seven pieces, each of
bounded length or a factor of a power of a word from a fixed finite list. Trailing runs are
leading runs of the reversed substitution (`gtile_reverse`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

namespace Runs

section Lists

variable {β γ : Type*}

/-- A suffix of a concatenation of blocks is a suffix of one block followed by complete
blocks. -/
theorem drop_flatMap_cases (g : β → List γ) (L : List β) (n : ℕ) :
    (L.flatMap g).drop n = [] ∨
      ∃ c ∈ L, ∃ k, ∃ rest : List β, rest.length ≤ L.length ∧ (∀ d ∈ rest, d ∈ L) ∧
        (L.flatMap g).drop n = (g c).drop k ++ rest.flatMap g := by
  induction L generalizing n with
  | nil => left; simp
  | cons c L ih =>
    rw [List.flatMap_cons]
    by_cases hn : (g c).length ≤ n
    · rw [List.drop_append, List.drop_eq_nil_of_le hn, List.nil_append]
      rcases ih (n - (g c).length) with h | ⟨c', hc', k, rest, hlen, hrest, h⟩
      · left; exact h
      · right
        refine ⟨c', List.mem_cons_of_mem c hc', k, rest, ?_,
          fun d hd => List.mem_cons_of_mem c (hrest d hd), h⟩
        simp only [List.length_cons]; omega
    · right
      refine ⟨c, List.mem_cons_self, n, L, by simp, fun d hd => List.mem_cons_of_mem c hd, ?_⟩
      rw [List.drop_append_of_le_length (by omega)]

/-- A prefix of a concatenation of blocks is a run of complete blocks followed by a prefix of
one block. -/
theorem take_flatMap_cases (g : β → List γ) (L : List β) (H : ℕ) :
    ∃ (mid : List β) (pre : List γ), (L.flatMap g).take H = mid.flatMap g ++ pre ∧
      mid.length ≤ L.length ∧
      (∀ d ∈ mid, d ∈ L) ∧ (pre = [] ∨ ∃ c ∈ L, ∃ k, pre = (g c).take k) := by
  induction L generalizing H with
  | nil => exact ⟨[], [], by simp, by simp, by simp, Or.inl rfl⟩
  | cons c L ih =>
    rw [List.flatMap_cons]
    by_cases hH : H ≤ (g c).length
    · refine ⟨[], (g c).take H, ?_, by simp, by simp, Or.inr ⟨c, List.mem_cons_self, H, rfl⟩⟩
      rw [List.take_append_of_le_length hH]
      simp
    · obtain ⟨mid, pre, h, hlen, hmid, hpre⟩ := ih (H - (g c).length)
      refine ⟨c :: mid, pre, ?_, ?_, ?_, ?_⟩
      · rw [List.take_append, List.take_of_length_le (by omega), h, List.flatMap_cons,
          List.append_assoc]
      · simp only [List.length_cons]; omega
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem c (hmid d hd)
      · rcases hpre with h | ⟨c', hc', k, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨c', List.mem_cons_of_mem c hc', k, h⟩

/-- A factor of a concatenation of blocks lies in one block or consists of a suffix of a
block, complete blocks and a prefix of a block. -/
theorem drop_take_flatMap_cases (g : β → List γ) (L : List β) (n H : ℕ) :
    ((L.flatMap g).drop n).take H = [] ∨
      (∃ c ∈ L, ∃ k, ((L.flatMap g).drop n).take H = ((g c).drop k).take H) ∨
      ∃ c ∈ L, ∃ k, ∃ mid : List β, ∃ pre : List γ, mid.length ≤ L.length ∧
        (∀ d ∈ mid, d ∈ L) ∧ (pre = [] ∨ ∃ c' ∈ L, ∃ k', pre = (g c').take k') ∧
        ((L.flatMap g).drop n).take H = (g c).drop k ++ mid.flatMap g ++ pre := by
  rcases drop_flatMap_cases g L n with h | ⟨c, hc, k, rest, hlen, hrest, h⟩
  · left; rw [h]; simp
  · right
    rw [h]
    by_cases hH : H ≤ ((g c).drop k).length
    · left
      exact ⟨c, hc, k, List.take_append_of_le_length hH⟩
    · right
      obtain ⟨mid, pre, h', hlen', hmid, hpre⟩ :=
        take_flatMap_cases g rest (H - ((g c).drop k).length)
      refine ⟨c, hc, k, mid, pre, by omega, fun d hd => hrest d (hmid d hd), ?_, ?_⟩
      · rcases hpre with hp | ⟨c', hc', k', hp⟩
        · exact Or.inl hp
        · exact Or.inr ⟨c', hrest c' hc', k', hp⟩
      · rw [List.take_append, List.take_of_length_le (by omega), h', List.append_assoc]

end Lists

/-! ### Pieces -/

/-- `s` is a concatenation of at most `C` pieces, each of length at most `B` or a factor of a
power of a word from `𝒲`. -/
def Pieces (𝒲 : Finset (List ℂ)) (B C : ℕ) (s : List ℂ) : Prop :=
  ∃ ps : List (List ℂ), s = ps.flatten ∧ ps.length ≤ C ∧
    ∀ p ∈ ps, p.length ≤ B ∨ ∃ W ∈ 𝒲, ∃ q, p <:+: (List.replicate q W).flatten

theorem Pieces.nil (𝒲 : Finset (List ℂ)) (B C : ℕ) : Pieces 𝒲 B C [] :=
  ⟨[], rfl, Nat.zero_le _, by simp⟩

theorem Pieces.short (𝒲 : Finset (List ℂ)) {B : ℕ} {s : List ℂ} (h : s.length ≤ B) :
    Pieces 𝒲 B 1 s :=
  ⟨[s], by simp, le_rfl, by simp [h]⟩

theorem Pieces.append {𝒲 : Finset (List ℂ)} {B C₁ C₂ : ℕ} {s t : List ℂ}
    (hs : Pieces 𝒲 B C₁ s) (ht : Pieces 𝒲 B C₂ t) : Pieces 𝒲 B (C₁ + C₂) (s ++ t) := by
  obtain ⟨ps, rfl, hps, hp⟩ := hs
  obtain ⟨qs, rfl, hqs, hq⟩ := ht
  refine ⟨ps ++ qs, by simp, by simp; omega, fun p hp' => ?_⟩
  rcases List.mem_append.mp hp' with h | h
  · exact hp p h
  · exact hq p h

theorem Pieces.mono {𝒲 𝒲' : Finset (List ℂ)} {B B' C C' : ℕ} {s : List ℂ}
    (h : Pieces 𝒲 B C s) (h𝒲 : 𝒲 ⊆ 𝒲') (hB : B ≤ B') (hC : C ≤ C') : Pieces 𝒲' B' C' s := by
  obtain ⟨ps, rfl, hps, hp⟩ := h
  refine ⟨ps, rfl, hps.trans hC, fun p hp' => ?_⟩
  rcases hp p hp' with h | ⟨W, hW, q, hq⟩
  · exact Or.inl (h.trans hB)
  · exact Or.inr ⟨W, h𝒲 hW, q, hq⟩

theorem Pieces.reverse {𝒲 : Finset (List ℂ)} {B C : ℕ} {s : List ℂ} (h : Pieces 𝒲 B C s) :
    Pieces (𝒲.image List.reverse) B C s.reverse := by
  obtain ⟨ps, rfl, hps, hp⟩ := h
  refine ⟨(ps.map List.reverse).reverse, List.reverse_flatten, by simpa using hps, ?_⟩
  intro p' hp'
  simp only [List.mem_reverse, List.mem_map] at hp'
  obtain ⟨p, hp1, rfl⟩ := hp'
  rcases hp p hp1 with h | ⟨W, hW, q, hq⟩
  · exact Or.inl (by simpa using h)
  · refine Or.inr ⟨W.reverse, Finset.mem_image_of_mem _ hW, q, ?_⟩
    have : ((List.replicate q W).flatten).reverse = (List.replicate q W.reverse).flatten := by
      rw [List.reverse_flatten, List.map_replicate, List.reverse_replicate]
    rw [← this]
    exact List.reverse_infix.mpr hq

/-! ### Generic tiles -/

variable {α : Type*} (σ : α → List α) (out : α → List ℂ)

/-- The tile `π σ^n(a)` of a substitution with output map. -/
def gtile : ℕ → α → List ℂ
  | 0, a => out a
  | n + 1, a => (σ a).flatMap (gtile n)

@[simp] theorem gtile_zero (a : α) : gtile σ out 0 a = out a := rfl

theorem gtile_succ (n : ℕ) (a : α) : gtile σ out (n + 1) a = (σ a).flatMap (gtile σ out n) :=
  rfl

/-- The tiles of the reversed substitution are the reversed tiles. -/
theorem gtile_reverse (n : ℕ) (a : α) :
    gtile (fun a => (σ a).reverse) (fun a => (out a).reverse) n a =
      (gtile σ out n a).reverse := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    show ((σ a).reverse).flatMap _ = ((σ a).flatMap (gtile σ out n)).reverse
    rw [List.reverse_flatMap]
    congr 1
    funext c
    exact ih c

variable (gr : α → Prop)

/-- The slots of the marked letters. -/
def grSlots : Set ℂ := {v | ∃ g, gr g ∧ v ∈ out g}

theorem grSlots_reverse : grSlots (fun a => (out a).reverse) gr = grSlots out gr := by
  ext v
  simp [grSlots]

/-- Every tile of a marked letter carries a marked slot. -/
theorem exists_grSlot (hgr : ∀ g, gr g → ∃ c ∈ σ g, gr c) (hout : ∀ g, gr g → out g ≠ [])
    (n : ℕ) : ∀ g, gr g → ∃ v ∈ gtile σ out n g, v ∈ grSlots out gr := by
  induction n with
  | zero =>
    intro g hg
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hout g hg)
    exact ⟨v, hv, g, hg, hv⟩
  | succ n ih =>
    intro g hg
    obtain ⟨c, hc, hcg⟩ := hgr g hg
    obtain ⟨v, hv, hvS⟩ := ih c hcg
    exact ⟨v, List.mem_flatMap.mpr ⟨c, hc, hv⟩, hvS⟩

open Classical in
/-- The position of the first marked child. -/
noncomputable def fidx (g : α) : ℕ := (σ g).findIdx fun c => decide (gr c)

/-- The unmarked letters before the first marked child. -/
noncomputable def vpre (g : α) : List α := (σ g).take (fidx σ gr g)

/-- The first marked child. -/
noncomputable def bch (g : α) : α := (σ g).getD (fidx σ gr g) g

/-- The letters after the first marked child. -/
noncomputable def wpost (g : α) : List α := (σ g).drop (fidx σ gr g + 1)

theorem split_first (hgr : ∀ g, gr g → ∃ c ∈ σ g, gr c) {g : α} (hg : gr g) :
    σ g = vpre σ gr g ++ bch σ gr g :: wpost σ gr g ∧ gr (bch σ gr g) ∧
      ∀ c ∈ vpre σ gr g, ¬ gr c := by
  classical
  have hlt : fidx σ gr g < (σ g).length := by
    unfold fidx
    obtain ⟨c, hc, hcg⟩ := hgr g hg
    exact List.findIdx_lt_length_of_exists ⟨c, hc, by simpa using hcg⟩
  have hb : bch σ gr g = (σ g)[fidx σ gr g] := by
    unfold bch
    rw [List.getD_eq_getElem _ _ hlt]
  refine ⟨?_, ?_, ?_⟩
  · rw [vpre, wpost, hb, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  · rw [hb]
    have h := List.findIdx_getElem (p := fun c => decide (gr c)) (xs := σ g) (w := hlt)
    exact of_decide_eq_true h
  · intro c hc hcg
    rw [vpre] at hc
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hc
    rw [List.length_take] at hj
    have hj' : j < fidx σ gr g := by omega
    have h := List.not_of_lt_findIdx (p := fun c => decide (gr c)) (xs := σ g) hj'
    rw [List.getElem_take] at hje
    rw [hje] at h
    simp [hcg] at h

/-- The leading run of unmarked slots of the tile of a marked letter. -/
noncomputable def lrun : ℕ → α → List ℂ
  | 0, _ => []
  | n + 1, g => (vpre σ gr g).flatMap (gtile σ out n) ++ lrun n (bch σ gr g)

theorem tile_eq_lrun (hgr : ∀ g, gr g → ∃ c ∈ σ g, gr c) (hout : ∀ g, gr g → out g ≠ [])
    (n : ℕ) : ∀ g, gr g → ∃ v Gt, gtile σ out n g = lrun σ out gr n g ++ v :: Gt ∧
      v ∈ grSlots out gr := by
  induction n with
  | zero =>
    intro g hg
    obtain ⟨v, Gt, h⟩ := List.exists_cons_of_ne_nil (hout g hg)
    exact ⟨v, Gt, by simp [lrun, h], g, hg, by simp [h]⟩
  | succ n ih =>
    intro g hg
    obtain ⟨hsplit, hbg, -⟩ := split_first σ gr hgr hg
    obtain ⟨v, Gt, hdec, hv⟩ := ih (bch σ gr g) hbg
    refine ⟨v, Gt ++ (wpost σ gr g).flatMap (gtile σ out n), ?_, hv⟩
    rw [gtile_succ, hsplit, List.flatMap_append, List.flatMap_cons, hdec, lrun]
    simp only [List.append_assoc, List.cons_append]

/-- A prefix of the tile of a marked letter without marked slots is a prefix of its leading
run. -/
theorem take_eq_take_lrun (hgr : ∀ g, gr g → ∃ c ∈ σ g, gr c)
    (hout : ∀ g, gr g → out g ≠ []) {n : ℕ} {g : α} (hg : gr g) (k : ℕ)
    (hp : ∀ v ∈ (gtile σ out n g).take k, v ∉ grSlots out gr) :
    (gtile σ out n g).take k = (lrun σ out gr n g).take k := by
  obtain ⟨v, Gt, hdec, hv⟩ := tile_eq_lrun σ out gr hgr hout n g hg
  rw [hdec] at hp ⊢
  by_cases hk : k ≤ (lrun σ out gr n g).length
  · rw [List.take_append_of_le_length hk]
  · exfalso
    apply hp v _ hv
    rw [List.take_append, List.take_of_length_le (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, k - (lrun σ out gr n g).length = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
      (by omega)).symm⟩
    rw [hj, List.take_succ_cons]
    simp

/-! ### Eventual periodicity -/

/-- Iterates of a self-map of a finite type are periodic from `card` on, with period
`card!`. -/
theorem iterate_period {β : Type*} [Fintype β] (f : β → β) (x : β) :
    f^[Fintype.card β + (Fintype.card β).factorial] x = f^[Fintype.card β] x := by
  set d := Fintype.card β with hd
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (d + 1) => f^[i] x) (by simp [hd])
  wlog hlt : (i : ℕ) < j generalizing i j
  · exact this j i hij.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hlt)
      (fun h => hij (Fin.ext h).symm))
  set q := (j : ℕ) - i with hq
  have hq0 : 0 < q := by omega
  have hqd : q ≤ d := by have := j.2; omega
  have hstep : ∀ m, (i : ℕ) ≤ m → f^[m + q] x = f^[m] x := by
    intro m hm
    have h1 : m + q = (m - i) + j := by omega
    have h2 : m = (m - i) + i := by omega
    rw [h1, Function.iterate_add_apply]
    conv_rhs => rw [h2, Function.iterate_add_apply]
    rw [show f^[(j : ℕ)] x = f^[(i : ℕ)] x from hfij.symm]
  have hmul : ∀ t m, (i : ℕ) ≤ m → f^[m + t * q] x = f^[m] x := by
    intro t
    induction t with
    | zero => intro m _; simp
    | succ t ih =>
      intro m hm
      rw [show m + (t + 1) * q = (m + t * q) + q by ring, hstep _ (by omega), ih m hm]
  obtain ⟨t, ht⟩ := Nat.dvd_factorial hq0 hqd
  rw [ht, mul_comm]
  exact hmul t d (by have := i.2; omega)

/-- A periodic sequence of blocks: every initial concatenation is a prefix of a power of one
period. -/
theorem flatMap_range_prefix_pow {β : Type*} (F : ℕ → List β) (P : ℕ) (hP : 0 < P)
    (hF : ∀ i, F (i + P) = F i) (m : ℕ) :
    ∃ q, (List.range m).flatMap F <+: (List.replicate q ((List.range P).flatMap F)).flatten := by
  have hFq : ∀ q i, F (q * P + i) = F i := by
    intro q
    induction q with
    | zero => intro i; simp
    | succ q ih =>
      intro i
      rw [show (q + 1) * P + i = (q * P + i) + P by ring, hF, ih]
  have hpow : ∀ q, (List.range (q * P)).flatMap F =
      (List.replicate q ((List.range P).flatMap F)).flatten := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * P = q * P + P by ring, List.range_add, List.flatMap_append, ih,
        List.flatMap_map, List.replicate_succ', List.flatten_append, List.flatten_singleton]
      congr 1
      congr 1
      funext i
      exact hFq q i
  refine ⟨m + 1, ?_⟩
  rw [← hpow]
  have hle : m ≤ (m + 1) * P := by nlinarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  rw [hj, List.range_add, List.flatMap_append]
  exact List.prefix_append _ _

variable [Fintype α]

/-- The block of the first-child chain once the unmarked tiles have stabilized. -/
noncomputable def blockV (n1 : ℕ) (c : α) : List ℂ := (vpre σ gr c).flatMap (gtile σ out n1)

theorem iterate_bch_gr (hgr : ∀ g, gr g → ∃ c ∈ σ g, gr c) {g : α} (hg : gr g) (i : ℕ) :
    gr ((bch σ gr)^[i] g) := by
  induction i with
  | zero => exact hg
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (split_first σ gr hgr ih).2.1

theorem lrun_shift (hgr : ∀ g, gr g → ∃ c ∈ σ g, gr c) (n1 : ℕ)
    (hst : ∀ b, ¬ gr b → ∀ n, n1 ≤ n → gtile σ out n b = gtile σ out n1 b) (k : ℕ) :
    ∀ g, gr g → lrun σ out gr (n1 + k) g =
      (List.range k).flatMap (fun i => blockV σ out gr n1 ((bch σ gr)^[i] g)) ++
        lrun σ out gr n1 ((bch σ gr)^[k] g) := by
  induction k with
  | zero => intro g _; simp
  | succ k ih =>
    intro g hg
    obtain ⟨-, hbg, hv⟩ := split_first σ gr hgr hg
    rw [show n1 + (k + 1) = (n1 + k) + 1 by ring, lrun, ih (bch σ gr g) hbg,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Function.iterate_succ_apply,
      ← List.append_assoc]
    congr 2
    · show (vpre σ gr g).flatMap (gtile σ out (n1 + k)) = blockV σ out gr n1 g
      unfold blockV
      refine List.flatMap_congr fun c hc => hst c (hv c hc) _ (by omega)
    all_goals (try (congr 1; funext i; rw [Function.iterate_succ_apply]))

/-- A uniform bound for the tiles up to level `n1`. -/
def smallBound (n1 : ℕ) : ℕ := ∑ m ∈ Finset.range (n1 + 1), ∑ c, (gtile σ out m c).length

theorem length_gtile_le_smallBound {n1 m : ℕ} (hm : m ≤ n1) (c : α) :
    (gtile σ out m c).length ≤ smallBound σ out n1 := by
  unfold smallBound
  calc (gtile σ out m c).length ≤ ∑ c, (gtile σ out m c).length :=
        Finset.single_le_sum (f := fun c => (gtile σ out m c).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ c)
    _ ≤ _ := Finset.single_le_sum (f := fun m => ∑ c, (gtile σ out m c).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

theorem length_unmarked_le (n1 : ℕ)
    (hst : ∀ b, ¬ gr b → ∀ n, n1 ≤ n → gtile σ out n b = gtile σ out n1 b) {b : α}
    (hb : ¬ gr b) (n : ℕ) : (gtile σ out n b).length ≤ smallBound σ out n1 := by
  rcases le_total n n1 with h | h
  · exact length_gtile_le_smallBound σ out h b
  · rw [hst b hb n h]
    exact length_gtile_le_smallBound σ out le_rfl b

theorem length_lrun_le (hgr : ∀ g, gr g → ∃ c ∈ σ g, gr c) (hout : ∀ g, gr g → out g ≠ [])
    (n : ℕ) {g : α} (hg : gr g) : (lrun σ out gr n g).length ≤ (gtile σ out n g).length := by
  obtain ⟨v, Gt, hdec, -⟩ := tile_eq_lrun σ out gr hgr hout n g hg
  rw [hdec, List.length_append]
  omega

/-- Paper, proof of d:bounded-components: the leading run of a marked tile is a bounded
initial part, a prefix of a power of a word from a finite list, and a bounded final part. -/
theorem lrun_pieces (hgr : ∀ g, gr g → ∃ c ∈ σ g, gr c) (hout : ∀ g, gr g → out g ≠ [])
    (n1 : ℕ) (hst : ∀ b, ¬ gr b → ∀ n, n1 ≤ n → gtile σ out n b = gtile σ out n1 b) :
    ∃ (B : ℕ) (𝒲 : Finset (List ℂ)), ∀ n g, gr g → ∃ A X E : List ℂ,
      lrun σ out gr n g = A ++ X ++ E ∧ A.length ≤ B ∧ E.length ≤ B ∧
        ∃ W ∈ 𝒲, ∃ q, X <+: (List.replicate q W).flatten := by
  classical
  set d := Fintype.card α with hd
  set P := d.factorial with hP
  have hP0 : 0 < P := Nat.factorial_pos d
  set Vmax := ∑ c, (blockV σ out gr n1 c).length with hVmax
  set Bs := smallBound σ out n1 with hBs
  set W : α → List ℂ := fun g =>
    (List.range P).flatMap (fun i => blockV σ out gr n1 ((bch σ gr)^[d + i] g)) with hW
  have hVle : ∀ c, (blockV σ out gr n1 c).length ≤ Vmax := fun c =>
    Finset.single_le_sum (f := fun c => (blockV σ out gr n1 c).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  have hrange : ∀ (k : ℕ) (g : α),
      ((List.range k).flatMap (fun i => blockV σ out gr n1 ((bch σ gr)^[i] g))).length ≤ k * Vmax := by
    intro k g
    have := length_flatMap_le (List.range k) (fun i => blockV σ out gr n1 ((bch σ gr)^[i] g)) Vmax
      (fun i _ => hVle _)
    simpa using this
  refine ⟨d * Vmax + Bs, Finset.univ.image W, ?_⟩
  intro n g hg
  have hlrun_small : ∀ m (h : gr (((bch σ gr)^[m]) g)),
      (lrun σ out gr n1 ((bch σ gr)^[m] g)).length ≤ Bs := fun m h =>
    (length_lrun_le σ out gr hgr hout n1 h).trans (length_gtile_le_smallBound σ out le_rfl _)
  rcases le_or_gt n (n1 + d) with hn | hn
  · -- short leading run
    refine ⟨lrun σ out gr n g, [], [], by simp, ?_, by simp,
      W g, Finset.mem_image_of_mem _ (Finset.mem_univ g), 0, by simp⟩
    rcases le_or_gt n n1 with hn1 | hn1
    · exact (length_lrun_le σ out gr hgr hout n hg).trans
        ((length_gtile_le_smallBound σ out hn1 g).trans (Nat.le_add_left _ _))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn1
      rw [show n1 + k + 1 = n1 + (k + 1) by ring, lrun_shift σ out gr hgr n1 hst (k + 1) g hg,
        List.length_append]
      have h1 := hrange (k + 1) g
      have h2 := hlrun_small (k + 1) (iterate_bch_gr σ gr hgr hg _)
      have h3 : (k + 1) * Vmax ≤ d * Vmax := Nat.mul_le_mul_right _ (by omega)
      omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hn
    have hn' : n = n1 + (d + (k + 1)) := by omega
    refine ⟨(List.range d).flatMap (fun i => blockV σ out gr n1 ((bch σ gr)^[i] g)),
      (List.range (k + 1)).flatMap (fun i => blockV σ out gr n1 ((bch σ gr)^[d + i] g)),
      lrun σ out gr n1 ((bch σ gr)^[d + (k + 1)] g), ?_, ?_, ?_, W g,
      Finset.mem_image_of_mem _ (Finset.mem_univ g), ?_⟩
    · rw [hn', lrun_shift σ out gr hgr n1 hst _ g hg, List.range_add, List.flatMap_append,
        List.flatMap_map]
    · exact (hrange d g).trans (Nat.le_add_right _ _)
    · exact (hlrun_small _ (iterate_bch_gr σ gr hgr hg _)).trans (Nat.le_add_left _ _)
    · refine flatMap_range_prefix_pow _ P hP0 (fun i => ?_) (k + 1)
      show blockV σ out gr n1 ((bch σ gr)^[d + (i + P)] g) = blockV σ out gr n1 ((bch σ gr)^[d + i] g)
      congr 1
      have h := iterate_period (bch σ gr) ((bch σ gr)^[i] g)
      rw [← hd, ← hP, ← Function.iterate_add_apply, ← Function.iterate_add_apply] at h
      rw [show d + (i + P) = d + P + i by ring, show d + i = d + i by rfl]
      rw [show d + P + i = d + P + i by rfl] at h
      exact h

/-- Paper, proof of d:bounded-components: an initial factor of a marked tile without marked
slots consists of at most three pieces. -/
theorem take_pieces (hgr : ∀ g, gr g → ∃ c ∈ σ g, gr c) (hout : ∀ g, gr g → out g ≠ [])
    (n1 : ℕ) (hst : ∀ b, ¬ gr b → ∀ n, n1 ≤ n → gtile σ out n b = gtile σ out n1 b) :
    ∃ (B : ℕ) (𝒲 : Finset (List ℂ)), ∀ n g k, gr g →
      (∀ v ∈ (gtile σ out n g).take k, v ∉ grSlots out gr) →
        Pieces 𝒲 B 3 ((gtile σ out n g).take k) := by
  obtain ⟨B, 𝒲, h⟩ := lrun_pieces σ out gr hgr hout n1 hst
  refine ⟨B, 𝒲, fun n g k hg hk => ?_⟩
  rw [take_eq_take_lrun σ out gr hgr hout hg k hk]
  obtain ⟨A, X, E, hdec, hA, hE, W, hW, q, hX⟩ := h n g hg
  rw [hdec, List.take_append, List.take_append]
  refine ⟨[A.take k, X.take (k - A.length), E.take (k - A.length - X.length)], ?_, by simp, ?_⟩
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
      List.length_append, Nat.sub_sub]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl ((List.length_take_le' _ _).trans hA)
    · exact Or.inr ⟨W, hW, q, ((List.take_prefix _ _).trans hX).isInfix⟩
    · exact Or.inl ((List.length_take_le' _ _).trans hE)

/-- Paper, proof of d:bounded-components: every factor of a tile without marked slots is a
concatenation of at most seven pieces, of bounded length or factors of powers of words from a
fixed finite list ("descend to a child containing it as long as possible; at its first split
there are two partial runs and only boundedly many complete intermediate children"). -/
theorem infix_pieces (hgr : ∀ g, gr g → ∃ c ∈ σ g, gr c) (hout : ∀ g, gr g → out g ≠ [])
    (n1 : ℕ) (hst : ∀ b, ¬ gr b → ∀ n, n1 ≤ n → gtile σ out n b = gtile σ out n1 b) :
    ∃ (B : ℕ) (𝒲 : Finset (List ℂ)), ∀ N a n H,
      (∀ v ∈ ((gtile σ out N a).drop n).take H, v ∉ grSlots out gr) →
        Pieces 𝒲 B 7 (((gtile σ out N a).drop n).take H) := by
  classical
  set σ' : α → List α := fun a => (σ a).reverse with hσ'
  set out' : α → List ℂ := fun a => (out a).reverse with hout'
  have hgr' : ∀ g, gr g → ∃ c ∈ σ' g, gr c := fun g hg => by
    obtain ⟨c, hc, hcg⟩ := hgr g hg
    exact ⟨c, List.mem_reverse.mpr hc, hcg⟩
  have hout'' : ∀ g, gr g → out' g ≠ [] := fun g hg => by simpa [hout'] using hout g hg
  have hst' : ∀ b, ¬ gr b → ∀ n, n1 ≤ n → gtile σ' out' n b = gtile σ' out' n1 b := by
    intro b hb n hn
    rw [hσ', hout', gtile_reverse, gtile_reverse, hst b hb n hn]
  obtain ⟨B₁, 𝒲₁, h₁⟩ := take_pieces σ out gr hgr hout n1 hst
  obtain ⟨B₂, 𝒲₂, h₂⟩ := take_pieces σ' out' gr hgr' hout'' n1 hst'
  set Bb := smallBound σ out n1 with hBb
  set Sm := ∑ c, (σ c).length with hSm
  set B := B₁ + B₂ + Bb * Sm + Bb with hB
  set 𝒲 := 𝒲₁ ∪ 𝒲₂.image List.reverse with h𝒲
  have hsuf : ∀ N c k, gr c → (∀ v ∈ (gtile σ out N c).drop k, v ∉ grSlots out gr) →
      Pieces 𝒲 B 3 ((gtile σ out N c).drop k) := by
    intro N c k hc hk
    have hrev : ((gtile σ out N c).drop k).reverse =
        (gtile σ' out' N c).take ((gtile σ out N c).length - k) := by
      rw [List.reverse_drop, hσ', hout', gtile_reverse]
    have hk' : ∀ v ∈ (gtile σ' out' N c).take ((gtile σ out N c).length - k),
        v ∉ grSlots out' gr := by
      rw [← hrev, hout', grSlots_reverse]
      intro v hv
      exact hk v (List.mem_reverse.mp hv)
    have := (h₂ N c _ hc hk').reverse
    rw [← hrev, List.reverse_reverse] at this
    exact this.mono Finset.subset_union_right (by omega) le_rfl
  have hpre : ∀ N c k, gr c → (∀ v ∈ (gtile σ out N c).take k, v ∉ grSlots out gr) →
      Pieces 𝒲 B 3 ((gtile σ out N c).take k) := fun N c k hc hk =>
    (h₁ N c k hc hk).mono Finset.subset_union_left (by omega) le_rfl
  have hunm : ∀ N b, ¬ gr b → (gtile σ out N b).length ≤ Bb := fun N b hb =>
    length_unmarked_le σ out gr n1 hst hb N
  have hdt : ∀ (l : List ℂ) (n H : ℕ), ((l.drop n).take H).length ≤ l.length := fun l n H =>
    (List.length_take_le' _ _).trans (by simp)
  refine ⟨B, 𝒲, fun N => ?_⟩
  induction N with
  | zero =>
    intro a n H hu
    by_cases ha : gr a
    · by_cases hne : ((gtile σ out 0 a).drop n).take H = []
      · rw [hne]; exact Pieces.nil _ _ _
      · exfalso
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
        exact hu v hv ⟨a, ha, List.mem_of_mem_drop (List.mem_of_mem_take hv)⟩
    · exact (Pieces.short 𝒲 ((hdt _ n H).trans ((hunm 0 a ha).trans (by omega)))).mono
        le_rfl le_rfl (by omega)
  | succ N ih =>
    intro a n H hu
    by_cases ha : gr a
    · rw [gtile_succ] at hu ⊢
      rcases drop_take_flatMap_cases (gtile σ out N) (σ a) n H with
        h | ⟨c, hc, k, h⟩ | ⟨c, hc, k, mid, pre, hmidlen, hmid, hpre', h⟩
      · rw [h]; exact Pieces.nil _ _ _
      · rw [h] at hu ⊢; exact ih c k H hu
      · rw [h] at hu ⊢
        have hu1 : ∀ v ∈ (gtile σ out N c).drop k, v ∉ grSlots out gr := fun v hv =>
          hu v (by simp [hv])
        have hu2 : ∀ v ∈ mid.flatMap (gtile σ out N), v ∉ grSlots out gr := fun v hv =>
          hu v (by simp only [List.mem_append]; exact Or.inl (Or.inr hv))
        have hu3 : ∀ v ∈ pre, v ∉ grSlots out gr := fun v hv => hu v (by simp [hv])
        have hA : Pieces 𝒲 B 3 ((gtile σ out N c).drop k) := by
          by_cases hc' : gr c
          · exact hsuf N c k hc' hu1
          · refine (Pieces.short 𝒲 ?_).mono le_rfl le_rfl (by omega)
            exact (by simp : ((gtile σ out N c).drop k).length ≤ (gtile σ out N c).length).trans ((hunm N c hc').trans (by omega))
        have hM : Pieces 𝒲 B 1 (mid.flatMap (gtile σ out N)) := by
          have hmidu : ∀ d ∈ mid, ¬ gr d := by
            intro d hd hdg
            obtain ⟨v, hv, hvS⟩ := exists_grSlot σ out gr hgr hout N d hdg
            exact hu2 v (List.mem_flatMap.mpr ⟨d, hd, hv⟩) hvS
          refine Pieces.short 𝒲 ?_
          have h1 := length_flatMap_le mid (gtile σ out N) Bb fun d hd => hunm N d (hmidu d hd)
          have h2 : (σ a).length ≤ Sm := Finset.single_le_sum
            (f := fun c => (σ c).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          have h3 : mid.length * Bb ≤ Bb * Sm := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ (hmidlen.trans h2)
          omega
        have hP : Pieces 𝒲 B 3 pre := by
          rcases hpre' with rfl | ⟨c', hc', k', rfl⟩
          · exact Pieces.nil _ _ _
          · by_cases hc'' : gr c'
            · exact hpre N c' k' hc'' hu3
            · refine (Pieces.short 𝒲 ?_).mono le_rfl le_rfl (by omega)
              exact (List.length_take_le' _ _).trans ((hunm N c' hc'').trans (by omega))
        exact (hA.append hM).append hP
    · exact (Pieces.short 𝒲 ((hdt _ n H).trans ((hunm (N + 1) a ha).trans (by omega)))).mono
        le_rfl le_rfl (by omega)

end Runs

end GelfondSarnak.Morphic
