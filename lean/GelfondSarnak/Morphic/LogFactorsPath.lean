import GelfondSarnak.Morphic.LogFactorsGood

/-!
# Boundary paths for `d:log-factors`

Paper, Appendix E, proof of Proposition `d:log-factors`, deterministic part. Fix the phase
parameter `t`, the scale `N`, `δ` and a threshold `ε`. For a normalized presentation
(`LogGood`):

* below a level `k₀` (paper: "Below level `k₀`") a prefix or suffix of a tile is bounded by the
  shed complete siblings: polynomial ones and exponential ones of length `< εN` by their length
  (`cost`), the other exponential ones by `ε` times their length
  (`phaseBound_take_tile_low`, `phaseBound_drop_tile_low`);
* above `k₀`, where every exponential tile is longer than `N`, the path follows the first
  (last) exponential child; after one step its letter is fixed by idempotence and the shed
  siblings form a decreasing (increasing) ordered list `U_i(v)`
  (`tile_add_eq_ordered`, `phaseBound_take_tile_high`, `phaseBound_drop_tile_high`);
* every factor of a tile is a factor of one child or a suffix, complete children and a prefix
  (`phaseBound_factor_tile`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology

namespace MorphicPresentation

variable (Q : MorphicPresentation)

/-- The maximal length of `σ(c)`. -/
def maxCh : ℕ := Finset.univ.sup fun c => (Q.subst c).length

theorem length_subst_le_maxCh (c : Q.Letter) : (Q.subst c).length ≤ Q.maxCh :=
  Finset.le_sup (f := fun c => (Q.subst c).length) (Finset.mem_univ c)

open Classical in
/-- The cost of the complete siblings at level `l` that are bounded trivially: polynomial ones
and exponential ones of length `< εN`. -/
def cost (ε N : ℝ) (l : ℕ) : ℝ :=
  ∑ c, if Q.IsPolyLetter c ∨ (Q.tileLength l c : ℝ) < ε * N then (Q.tileLength l c : ℝ) else 0

/-- The accumulated cost below level `l`. -/
def costSum (ε N : ℝ) (l : ℕ) : ℝ := ∑ l' ∈ Finset.range l, Q.cost ε N l'

theorem cost_nonneg (ε N : ℝ) (l : ℕ) : 0 ≤ Q.cost ε N l :=
  Finset.sum_nonneg fun c _ => by split_ifs <;> positivity

theorem costSum_nonneg (ε N : ℝ) (l : ℕ) : 0 ≤ Q.costSum ε N l :=
  Finset.sum_nonneg fun _ _ => Q.cost_nonneg ε N _

theorem costSum_mono (ε N : ℝ) {l l' : ℕ} (h : l ≤ l') : Q.costSum ε N l ≤ Q.costSum ε N l' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => Q.cost_nonneg ε N _

theorem costSum_succ (ε N : ℝ) (l : ℕ) :
    Q.costSum ε N (l + 1) = Q.costSum ε N l + Q.cost ε N l := Finset.sum_range_succ _ _

variable {Q}

theorem tileLength_le_cost {ε N : ℝ} {l : ℕ} {c : Q.Letter}
    (h : Q.IsPolyLetter c ∨ (Q.tileLength l c : ℝ) < ε * N) :
    (Q.tileLength l c : ℝ) ≤ Q.cost ε N l := by
  classical
  unfold cost
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun c =>
    if Q.IsPolyLetter c ∨ (Q.tileLength l c : ℝ) < ε * N then (Q.tileLength l c : ℝ) else 0)
    (fun c _ => by split_ifs <;> positivity) (Finset.mem_univ c))
  simp only [h, ↓reduceIte]

theorem length_take_out_le (c : Q.Letter) (h : ℕ) :
    ((Q.out c).take h).length ≤ Q.maxOut :=
  by rw [List.length_take]; exact (min_le_right _ _).trans (length_out_le_maxOut c)

section Path

variable {t δ N ε : ℝ}

/-- The exponential phase bound at a fixed scale: complete exponential tiles of length at least
`εN` have phase sum at most `ε` times their length. -/
def ExpBound (Q : MorphicPresentation) (t δ N ε : ℝ) : Prop :=
  ∀ c : Q.Letter, ¬ Q.IsPolyLetter c → ∀ k : ℕ, ε * N ≤ Q.tileLength k c →
    PhaseBound t δ N (ε * Q.tileLength k c) (Q.tile k c)

/-- A complete sibling costs `ε L + cost`. -/
theorem phaseBound_tile_sibling (hob : Q.OneBounded) (hE : ExpBound Q t δ N ε) (hε : 0 ≤ ε)
    (l : ℕ) (c : Q.Letter) :
    PhaseBound t δ N (ε * Q.tileLength l c + Q.cost ε N l) (Q.tile l c) := by
  by_cases h : Q.IsPolyLetter c ∨ (Q.tileLength l c : ℝ) < ε * N
  · refine phaseBound_of_length_le (Q.mem_tile_norm_le hob l c) ?_
    have := tileLength_le_cost h
    have h0 : 0 ≤ ε * (Q.tileLength l c : ℝ) := by positivity
    show (Q.tileLength l c : ℝ) ≤ _
    linarith
  · push Not at h
    exact (hE c h.1 l h.2).mono (by linarith [Q.cost_nonneg ε N l])

/-- Prefixes below a level: the shed complete siblings cost `ε` times their length plus
`cost` per sibling. -/
theorem phaseBound_take_tile_low (hob : Q.OneBounded) (hE : ExpBound Q t δ N ε) (hε : 0 ≤ ε)
    (l : ℕ) (b : Q.Letter) (h : ℕ) :
    PhaseBound t δ N (ε * ((Q.tile l b).take h).length + Q.maxCh * Q.costSum ε N l + Q.maxOut)
      ((Q.tile l b).take h) := by
  induction l generalizing b h with
  | zero =>
    rw [tile_zero]
    refine phaseBound_of_length_le (fun z hz => hob b z (List.mem_of_mem_take hz)) ?_
    have := length_take_out_le b h
    have h1 : (0 : ℝ) ≤ ε * ((Q.out b).take h).length := by positivity
    simp only [costSum, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have : (((Q.out b).take h).length : ℝ) ≤ Q.maxOut := by exact_mod_cast this
    linarith
  | succ l ih =>
    rw [tile_succ]
    -- inner induction over the children
    have key : ∀ (cs : List Q.Letter) (h : ℕ),
        PhaseBound t δ N (ε * ((cs.flatMap (Q.tile l)).take h).length +
          cs.length * Q.cost ε N l + (Q.maxCh * Q.costSum ε N l + Q.maxOut))
          ((cs.flatMap (Q.tile l)).take h) := by
      intro cs
      induction cs with
      | nil =>
        intro h
        simpa using (phaseBound_nil : PhaseBound t δ N 0 []).mono (by
          have := Q.costSum_nonneg ε N l; positivity)
      | cons c cs ihc =>
        intro h
        rw [List.flatMap_cons, List.take_append]
        by_cases hh : h ≤ (Q.tile l c).length
        · rw [Nat.sub_eq_zero_of_le hh, List.take_zero, List.append_nil]
          refine (ih c h).mono ?_
          have := Q.cost_nonneg ε N l
          have : (0 : ℝ) ≤ (cs.length + 1 : ℕ) * Q.cost ε N l := by positivity
          simp only [List.length_cons]
          linarith
        · push Not at hh
          rw [List.take_of_length_le hh.le]
          refine ((phaseBound_tile_sibling hob hE hε l c).append
            (ihc (h - (Q.tile l c).length))).mono (le_of_eq ?_)
          simp only [List.length_append, List.length_cons, tileLength]
          push_cast
          ring
    refine (key (Q.subst b) h).mono ?_
    rw [costSum_succ]
    have h1 : ((Q.subst b).length : ℝ) ≤ Q.maxCh := by exact_mod_cast length_subst_le_maxCh Q b
    have h2 := Q.cost_nonneg ε N l
    nlinarith

/-- Suffixes below a level. -/
theorem phaseBound_drop_tile_low (hob : Q.OneBounded) (hE : ExpBound Q t δ N ε) (hε : 0 ≤ ε)
    (l : ℕ) (b : Q.Letter) (p : ℕ) :
    PhaseBound t δ N (ε * ((Q.tile l b).drop p).length + Q.maxCh * Q.costSum ε N l + Q.maxOut)
      ((Q.tile l b).drop p) := by
  induction l generalizing b p with
  | zero =>
    rw [tile_zero]
    refine phaseBound_of_length_le (fun z hz => hob b z (List.mem_of_mem_drop hz)) ?_
    have := (show ((Q.out b).drop p).length ≤ (Q.out b).length by
      rw [List.length_drop]; omega).trans (length_out_le_maxOut b)
    have h1 : (0 : ℝ) ≤ ε * ((Q.out b).drop p).length := by positivity
    simp only [costSum, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have : (((Q.out b).drop p).length : ℝ) ≤ Q.maxOut := by exact_mod_cast this
    linarith
  | succ l ih =>
    rw [tile_succ]
    have key : ∀ (cs : List Q.Letter) (p : ℕ),
        PhaseBound t δ N (ε * ((cs.flatMap (Q.tile l)).drop p).length +
          cs.length * Q.cost ε N l + (Q.maxCh * Q.costSum ε N l + Q.maxOut))
          ((cs.flatMap (Q.tile l)).drop p) := by
      intro cs
      induction cs with
      | nil =>
        intro p
        simpa using (phaseBound_nil : PhaseBound t δ N 0 []).mono (by
          have := Q.costSum_nonneg ε N l; positivity)
      | cons c cs ihc =>
        intro p
        rw [List.flatMap_cons, List.drop_append]
        by_cases hp : (Q.tile l c).length ≤ p
        · rw [List.drop_eq_nil_of_le hp, List.nil_append]
          refine (ihc _).mono ?_
          have := Q.cost_nonneg ε N l
          simp only [List.length_cons]
          push_cast
          linarith
        · push Not at hp
          rw [Nat.sub_eq_zero_of_le hp.le, List.drop_zero]
          -- a suffix of the first child followed by complete children
          have hcomp : ∀ (ds : List Q.Letter),
              PhaseBound t δ N (ε * (ds.flatMap (Q.tile l)).length + ds.length * Q.cost ε N l)
                (ds.flatMap (Q.tile l)) := by
            intro ds
            induction ds with
            | nil => simpa using (phaseBound_nil : PhaseBound t δ N 0 [])
            | cons d ds ihd =>
              rw [List.flatMap_cons]
              refine ((phaseBound_tile_sibling hob hE hε l d).append ihd).mono (le_of_eq ?_)
              simp only [List.length_append, List.length_cons, tileLength]
              push_cast
              ring
          refine ((ih c p).append (hcomp cs)).mono ?_
          simp only [List.length_append, List.length_cons]
          push_cast
          have := Q.cost_nonneg ε N l
          linarith
    refine (key (Q.subst b) p).mono ?_
    rw [costSum_succ]
    have h1 : ((Q.subst b).length : ℝ) ≤ Q.maxCh := by exact_mod_cast length_subst_le_maxCh Q b
    have h2 := Q.cost_nonneg ε N l
    nlinarith

end Path

/-! ### Above level `k₀`: ordered lists along the boundary paths -/

theorem tile_succ_split {a x : Q.Letter} {u u' : List Q.Letter} (hs : Q.subst a = u ++ x :: u')
    (m : ℕ) : Q.tile (m + 1) a = Q.tileW m u ++ Q.tile m x ++ Q.tileW m u' := by
  rw [tile_succ, hs, List.flatMap_append, List.flatMap_cons, tileW, tileW, List.append_assoc]

/-- Paper: "the full siblings shed along this arbitrarily long path are `U_i(v)` for
consecutive levels `i`, with one fixed polynomial word `v`, in their increasing or decreasing
order". -/
theorem tile_add_eq_ordered {a : Q.Letter} {v w : List Q.Letter} (hs : Q.subst a = v ++ a :: w)
    (k0 n : ℕ) : Q.tile (k0 + n) a = Q.decList v k0 n ++ Q.tile k0 a ++ Q.incList w k0 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, tile_succ_split hs, ih, decList_succ, incList_succ']
    simp only [List.append_assoc]

theorem take_decList (v : List Q.Letter) (b n h : ℕ) : ∃ m ≤ n, ∃ X : List ℂ,
    (Q.decList v b n).take h = Q.decList v (b + m) (n - m) ++ X ∧
      (X = [] ∨ ∃ i h', X = (Q.tileW i v).take h') := by
  induction n generalizing h with
  | zero => exact ⟨0, le_rfl, [], by simp, Or.inl rfl⟩
  | succ n ih =>
    rw [decList_succ, List.take_append]
    by_cases hh : h ≤ (Q.tileW (b + n) v).length
    · refine ⟨n + 1, le_rfl, (Q.tileW (b + n) v).take h, ?_, Or.inr ⟨b + n, h, rfl⟩⟩
      rw [Nat.sub_eq_zero_of_le hh, List.take_zero, List.append_nil, Nat.sub_self, decList_zero,
        List.nil_append]
    · push Not at hh
      obtain ⟨m, hm, X, hX, hX'⟩ := ih (h - (Q.tileW (b + n) v).length)
      refine ⟨m, by omega, X, ?_, hX'⟩
      rw [List.take_of_length_le hh.le, hX, show n + 1 - m = (n - m) + 1 by omega, decList_succ,
        show b + m + (n - m) = b + n by omega, List.append_assoc]

theorem drop_incList (v : List Q.Letter) (b n p : ℕ) : ∃ m ≤ n, ∃ X : List ℂ,
    (Q.incList v b n).drop p = X ++ Q.incList v (b + m) (n - m) ∧
      (X = [] ∨ ∃ i p', X = (Q.tileW i v).drop p') := by
  induction n generalizing b p with
  | zero => exact ⟨0, le_rfl, [], by simp, Or.inl rfl⟩
  | succ n ih =>
    rw [incList_succ, List.drop_append]
    by_cases hp : p < (Q.tileW b v).length
    · refine ⟨1, by omega, (Q.tileW b v).drop p, ?_, Or.inr ⟨b, p, rfl⟩⟩
      rw [Nat.sub_eq_zero_of_le hp.le, List.drop_zero, Nat.add_sub_cancel]
    · push Not at hp
      obtain ⟨m, hm, X, hX, hX'⟩ := ih (b + 1) (p - (Q.tileW b v).length)
      refine ⟨m + 1, by omega, X, ?_, hX'⟩
      rw [List.drop_eq_nil_of_le hp, List.nil_append, hX, show b + 1 + m = b + (m + 1) by omega,
        show n - m = n + 1 - (m + 1) by omega]

theorem take_append3_of_lt {U T W : List ℂ} {h : ℕ}
    (hlt : ((U ++ T ++ W).take h).length < T.length) :
    (U ++ T ++ W).take h = U.take h ++ T.take (h - U.length) := by
  have hle : h ≤ U.length + T.length := by
    by_contra hc
    push Not at hc
    rw [List.length_take] at hlt
    simp only [List.length_append] at hlt
    omega
  rw [List.append_assoc, List.take_append, List.take_append, Nat.sub_sub,
    Nat.sub_eq_zero_of_le hle, List.take_zero, List.append_nil]

theorem drop_append3_of_lt {U T W : List ℂ} {p : ℕ}
    (hlt : ((U ++ T ++ W).drop p).length < T.length) :
    (U ++ T ++ W).drop p = T.drop (p - U.length) ++ W.drop (p - U.length - T.length) := by
  have hle : U.length ≤ p := by
    rw [List.length_drop] at hlt
    simp only [List.length_append] at hlt
    omega
  rw [List.append_assoc, List.drop_append, List.drop_append, List.drop_eq_nil_of_le hle,
    List.nil_append, Nat.sub_sub]

section High

variable {t δ N ε : ℝ}

/-- The polynomial factor bound at a fixed scale. -/
def PolyBound (Q : MorphicPresentation) (t δ N ε : ℝ) : Prop :=
  ∀ c : Q.Letter, Q.IsPolyLetter c → ∀ k p h : ℕ,
    PhaseBound t δ N (ε * N) (((Q.tile k c).drop p).take h)

/-- The decreasing ordered list bound at a fixed scale for a word `v`. -/
def DecBound (Q : MorphicPresentation) (t δ N ε : ℝ) (v : List Q.Letter) : Prop :=
  ∀ b m : ℕ, ε * N ≤ (Q.decList v b m).length →
    PhaseBound t δ N (ε * (Q.decList v b m).length) (Q.decList v b m)

/-- The increasing ordered list bound at a fixed scale for a word `v`. -/
def IncBound (Q : MorphicPresentation) (t δ N ε : ℝ) (v : List Q.Letter) : Prop :=
  ∀ b m : ℕ, ε * N ≤ (Q.incList v b m).length →
    PhaseBound t δ N (ε * (Q.incList v b m).length) (Q.incList v b m)

theorem phaseBound_length_le {C C' : ℝ} {w : List ℂ}
    (h : PhaseBound t δ N (ε * w.length + C + C') w)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hN : 0 ≤ N) : PhaseBound t δ N (ε * (N + 1) + C + C') w := by
  intro A h1 h2
  refine (h A h1 h2).trans ?_
  have hA : 0 ≤ A := le_trans (mul_nonneg hδ hN) h1
  have : (w.length : ℝ) ≤ N + 1 := by linarith
  nlinarith

theorem phaseBound_poly_take_tileW (hP : PolyBound Q t δ N ε) (hε : 0 ≤ ε) (hN : 0 ≤ N)
    {v : List Q.Letter} (hv : ∀ c ∈ v, Q.IsPolyLetter c) (i h : ℕ) :
    PhaseBound t δ N (v.length * (ε * N)) ((Q.tileW i v).take h) := by
  unfold tileW
  rw [List.flatMap_def]
  have := phaseBound_take_flatten (t := t) (δ := δ) (N := N) (B := ε * N) (by positivity)
    (v.map (Q.tile i)) (fun x hx n => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      simpa using hP c (hv c hc) i 0 n) h
  simpa using this

theorem phaseBound_poly_drop_tileW (hP : PolyBound Q t δ N ε) (hε : 0 ≤ ε) (hN : 0 ≤ N)
    {v : List Q.Letter} (hv : ∀ c ∈ v, Q.IsPolyLetter c) (i p : ℕ) :
    PhaseBound t δ N (v.length * (ε * N)) ((Q.tileW i v).drop p) := by
  unfold tileW
  rw [List.flatMap_def]
  have := phaseBound_drop_flatten (t := t) (δ := δ) (N := N) (B := ε * N) (by positivity)
    (v.map (Q.tile i)) (fun x hx n => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      have h1 := hP c (hv c hc) i n ((Q.tile i c).drop n).length
      rwa [List.take_of_length_le le_rfl] at h1) p
  simpa using this

/-- Prefixes above level `k₀` of a letter fixed by the first exponential child map. -/
theorem phaseBound_take_tile_high (hob : Q.OneBounded) (hE : ExpBound Q t δ N ε)
    (hP : PolyBound Q t δ N ε) (hδ : 0 < δ) (hN : 0 < N) (hε : 0 ≤ ε) {a : Q.Letter}
    {v w : List Q.Letter} (hs : Q.subst a = v ++ a :: w) (hv : ∀ c ∈ v, Q.IsPolyLetter c)
    (hO : DecBound Q t δ N ε v) {k0 : ℕ} (hk0 : N + 1 ≤ Q.tileLength k0 a) (n h : ℕ) :
    PhaseBound t δ N ((ε * N + ε * (N + 1)) + v.length * (ε * N) +
      (ε * (N + 1) + Q.maxCh * Q.costSum ε N k0 + Q.maxOut)) ((Q.tile (k0 + n) a).take h) := by
  intro A h1 h2
  rw [tile_add_eq_ordered hs k0 n] at h2 ⊢
  have hA : 0 < A := lt_of_lt_of_le (mul_pos hδ hN) h1
  have hlt : ((Q.decList v k0 n ++ Q.tile k0 a ++ Q.incList w k0 n).take h).length <
      (Q.tile k0 a).length := by
    have : (((Q.decList v k0 n ++ Q.tile k0 a ++ Q.incList w k0 n).take h).length : ℝ) <
        (Q.tile k0 a).length := by
      have : ((Q.tile k0 a).length : ℝ) = Q.tileLength k0 a := rfl
      linarith
    exact_mod_cast this
  rw [take_append3_of_lt hlt] at h2 ⊢
  obtain ⟨m, -, X, hX, hX'⟩ := Q.take_decList v k0 n h
  rw [hX] at h2 ⊢
  have hB1 : PhaseBound t δ N (ε * N + ε * (N + 1)) (Q.decList v (k0 + m) (n - m)) :=
    phaseBound_of_large (Q.mem_decList_norm_le hob _ _ _) hδ.le hN.le hε hε (hO _ _)
  have hB2 : PhaseBound t δ N (v.length * (ε * N)) X := by
    rcases hX' with rfl | ⟨i, h', rfl⟩
    · exact (phaseBound_nil).mono (by positivity)
    · exact phaseBound_poly_take_tileW hP hε hN.le hv i h'
  have hB3 := phaseBound_length_le (phaseBound_take_tile_low hob hE hε k0 a
    (h - (Q.decList v k0 n).length)) hε hδ.le hN.le
  exact ((hB1.append hB2).append hB3) A h1 h2

/-- Suffixes above level `k₀` of a letter fixed by the last exponential child map. -/
theorem phaseBound_drop_tile_high (hob : Q.OneBounded) (hE : ExpBound Q t δ N ε)
    (hP : PolyBound Q t δ N ε) (hδ : 0 < δ) (hN : 0 < N) (hε : 0 ≤ ε) {a : Q.Letter}
    {v w : List Q.Letter} (hs : Q.subst a = v ++ a :: w) (hw : ∀ c ∈ w, Q.IsPolyLetter c)
    (hO : IncBound Q t δ N ε w) {k0 : ℕ} (hk0 : N + 1 ≤ Q.tileLength k0 a) (n p : ℕ) :
    PhaseBound t δ N ((ε * (N + 1) + Q.maxCh * Q.costSum ε N k0 + Q.maxOut) +
      w.length * (ε * N) + (ε * N + ε * (N + 1))) ((Q.tile (k0 + n) a).drop p) := by
  intro A h1 h2
  rw [tile_add_eq_ordered hs k0 n] at h2 ⊢
  have hA : 0 < A := lt_of_lt_of_le (mul_pos hδ hN) h1
  have hlt : ((Q.decList v k0 n ++ Q.tile k0 a ++ Q.incList w k0 n).drop p).length <
      (Q.tile k0 a).length := by
    have : (((Q.decList v k0 n ++ Q.tile k0 a ++ Q.incList w k0 n).drop p).length : ℝ) <
        (Q.tile k0 a).length := by
      have : ((Q.tile k0 a).length : ℝ) = Q.tileLength k0 a := rfl
      linarith
    exact_mod_cast this
  rw [drop_append3_of_lt hlt] at h2 ⊢
  obtain ⟨m, -, X, hX, hX'⟩ := Q.drop_incList w k0 n
    (p - (Q.decList v k0 n).length - (Q.tile k0 a).length)
  rw [hX, ← List.append_assoc] at h2 ⊢
  have hB1 := phaseBound_length_le (phaseBound_drop_tile_low hob hE hε k0 a
    (p - (Q.decList v k0 n).length)) hε hδ.le hN.le
  have hB2 : PhaseBound t δ N (w.length * (ε * N)) X := by
    rcases hX' with rfl | ⟨i, p', rfl⟩
    · exact (phaseBound_nil).mono (by positivity)
    · exact phaseBound_poly_drop_tileW hP hε hN.le hw i p'
  have hB3 : PhaseBound t δ N (ε * N + ε * (N + 1)) (Q.incList w (k0 + m) (n - m)) :=
    phaseBound_of_large (Q.mem_incList_norm_le hob _ _ _) hδ.le hN.le hε hε (hO _ _)
  exact ((hB1.append hB2).append hB3) A h1 h2

end High

/-! ### All prefixes, suffixes and factors -/

/-- Chosen decompositions at the first and last exponential children. -/
structure ChildSplit (Q : MorphicPresentation) where
  pre : Q.Letter → List Q.Letter
  post : Q.Letter → List Q.Letter
  pre' : Q.Letter → List Q.Letter
  post' : Q.Letter → List Q.Letter
  first : ∀ c, ¬ Q.IsPolyLetter c →
    Q.subst c = pre c ++ Q.firstExp c :: post c ∧ ∀ y ∈ pre c, Q.IsPolyLetter y
  last : ∀ c, ¬ Q.IsPolyLetter c →
    Q.subst c = pre' c ++ Q.lastExp c :: post' c ∧ ∀ y ∈ post' c, Q.IsPolyLetter y

theorem exists_childSplit : Nonempty (ChildSplit Q) := by
  classical
  have h1 : ∀ c : Q.Letter, ∃ u u' : List Q.Letter, ¬ Q.IsPolyLetter c →
      Q.subst c = u ++ Q.firstExp c :: u' ∧ ∀ y ∈ u, Q.IsPolyLetter y := by
    intro c
    by_cases hc : Q.IsPolyLetter c
    · exact ⟨[], [], fun h => absurd hc h⟩
    · obtain ⟨-, u, u', h, hu⟩ := firstExp_spec hc
      exact ⟨u, u', fun _ => ⟨h, hu⟩⟩
  have h2 : ∀ c : Q.Letter, ∃ u u' : List Q.Letter, ¬ Q.IsPolyLetter c →
      Q.subst c = u ++ Q.lastExp c :: u' ∧ ∀ y ∈ u', Q.IsPolyLetter y := by
    intro c
    by_cases hc : Q.IsPolyLetter c
    · exact ⟨[], [], fun h => absurd hc h⟩
    · obtain ⟨-, u, u', h, hu⟩ := lastExp_spec hc
      exact ⟨u, u', fun _ => ⟨h, hu⟩⟩
  choose pre post hpp using h1
  choose pre' post' hpp' using h2
  exact ⟨⟨pre, post, pre', post', hpp, hpp'⟩⟩

theorem length_split_le {c x : Q.Letter} {u u' : List Q.Letter} (hs : Q.subst c = u ++ x :: u') :
    u.length ≤ Q.maxCh ∧ u'.length ≤ Q.maxCh := by
  have := length_subst_le_maxCh Q c
  rw [hs, List.length_append, List.length_cons] at this
  omega

section Uniform

variable {t δ N ε : ℝ}

/-- The common bound for prefixes and suffixes of exponential tiles. -/
def expBoundConst (Q : MorphicPresentation) (N ε : ℝ) (k0 : ℕ) : ℝ :=
  2 * (ε * N) + 2 * (ε * (N + 1)) + 2 * (Q.maxCh * (ε * N)) + Q.maxCh * Q.costSum ε N k0 + Q.maxOut

theorem phaseBound_take_tile_exp (hG : LogGood Q) (cs : ChildSplit Q) (hE : ExpBound Q t δ N ε)
    (hP : PolyBound Q t δ N ε) (hO : ∀ c, ¬ Q.IsPolyLetter c → DecBound Q t δ N ε (cs.pre c))
    (hδ : 0 < δ) (hN : 0 < N)
    (hε : 0 ≤ ε) {k0 : ℕ}
    (hk0 : ∀ c, ¬ Q.IsPolyLetter c → ∀ l, k0 ≤ l → N + 1 ≤ Q.tileLength l c)
    {c : Q.Letter} (hc : ¬ Q.IsPolyLetter c) (K h : ℕ) :
    PhaseBound t δ N (Q.expBoundConst N ε k0) ((Q.tile K c).take h) := by
  have hob := hG.oneBounded
  have hS0 := Q.costSum_nonneg ε N k0
  have hεN : 0 ≤ ε * N := by positivity
  have hmc : (0 : ℝ) ≤ Q.maxCh := Nat.cast_nonneg _
  have hmo : (0 : ℝ) ≤ Q.maxOut := Nat.cast_nonneg _
  have hmcε : 0 ≤ (Q.maxCh : ℝ) * (ε * N) := by positivity
  have hεN1 : 0 ≤ ε * (N + 1) := by positivity
  by_cases hK : K ≤ k0
  · refine (phaseBound_length_le (phaseBound_take_tile_low hob hE hε K c h) hε hδ.le
      hN.le).mono ?_
    have := Q.costSum_mono ε N hK
    have : (Q.maxCh : ℝ) * Q.costSum ε N K ≤ Q.maxCh * Q.costSum ε N k0 :=
      mul_le_mul_of_nonneg_left this hmc
    unfold expBoundConst
    linarith
  · obtain ⟨n, rfl⟩ : ∃ n, K = k0 + n + 1 := ⟨K - k0 - 1, by omega⟩
    obtain ⟨hs, hpre⟩ := cs.first c hc
    have hf : ¬ Q.IsPolyLetter (Q.firstExp c) := (firstExp_spec hc).1
    obtain ⟨hsf, hpref⟩ := cs.first _ hf
    rw [hG.first_idem c hc] at hsf
    have hl1 := (length_split_le hs).1
    have hl2 := (length_split_le hsf).1
    intro A h1 h2
    rw [tile_succ_split hs] at h2 ⊢
    have hA : 0 < A := lt_of_lt_of_le (mul_pos hδ hN) h1
    have hT : N + 1 ≤ Q.tileLength (k0 + n) (Q.firstExp c) := hk0 _ hf _ (by omega)
    have hlt : ((Q.tileW (k0 + n) (cs.pre c) ++ Q.tile (k0 + n) (Q.firstExp c) ++
        Q.tileW (k0 + n) (cs.post c)).take h).length < (Q.tile (k0 + n) (Q.firstExp c)).length := by
      have : (((Q.tileW (k0 + n) (cs.pre c) ++ Q.tile (k0 + n) (Q.firstExp c) ++
          Q.tileW (k0 + n) (cs.post c)).take h).length : ℝ) <
          (Q.tile (k0 + n) (Q.firstExp c)).length := by
        have : ((Q.tile (k0 + n) (Q.firstExp c)).length : ℝ) =
          Q.tileLength (k0 + n) (Q.firstExp c) := rfl
        linarith
      exact_mod_cast this
    rw [take_append3_of_lt hlt] at h2 ⊢
    have hB1 := phaseBound_poly_take_tileW hP hε hN.le hpre (k0 + n) h
    have hB2 := phaseBound_take_tile_high hob hE hP hδ hN hε hsf hpref (hO _ hf)
      (hk0 _ hf k0 le_rfl) n (h - (Q.tileW (k0 + n) (cs.pre c)).length)
    refine ((hB1.append hB2) A h1 h2).trans ?_
    have e1 : ((cs.pre c).length : ℝ) * (ε * N) ≤ Q.maxCh * (ε * N) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl1) hεN
    have e2 : ((cs.pre (Q.firstExp c)).length : ℝ) * (ε * N) ≤ Q.maxCh * (ε * N) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl2) hεN
    unfold expBoundConst
    linarith

theorem phaseBound_drop_tile_exp (hG : LogGood Q) (cs : ChildSplit Q) (hE : ExpBound Q t δ N ε)
    (hP : PolyBound Q t δ N ε)
    (hO : ∀ c, ¬ Q.IsPolyLetter c → IncBound Q t δ N ε (cs.post' c)) (hδ : 0 < δ)
    (hN : 0 < N) (hε : 0 ≤ ε) {k0 : ℕ}
    (hk0 : ∀ c, ¬ Q.IsPolyLetter c → ∀ l, k0 ≤ l → N + 1 ≤ Q.tileLength l c)
    {c : Q.Letter} (hc : ¬ Q.IsPolyLetter c) (K p : ℕ) :
    PhaseBound t δ N (Q.expBoundConst N ε k0) ((Q.tile K c).drop p) := by
  have hob := hG.oneBounded
  have hS0 := Q.costSum_nonneg ε N k0
  have hεN : 0 ≤ ε * N := by positivity
  have hmc : (0 : ℝ) ≤ Q.maxCh := Nat.cast_nonneg _
  have hmo : (0 : ℝ) ≤ Q.maxOut := Nat.cast_nonneg _
  have hmcε : 0 ≤ (Q.maxCh : ℝ) * (ε * N) := by positivity
  have hεN1 : 0 ≤ ε * (N + 1) := by positivity
  by_cases hK : K ≤ k0
  · refine (phaseBound_length_le (phaseBound_drop_tile_low hob hE hε K c p) hε hδ.le
      hN.le).mono ?_
    have := Q.costSum_mono ε N hK
    have : (Q.maxCh : ℝ) * Q.costSum ε N K ≤ Q.maxCh * Q.costSum ε N k0 :=
      mul_le_mul_of_nonneg_left this hmc
    unfold expBoundConst
    linarith
  · obtain ⟨n, rfl⟩ : ∃ n, K = k0 + n + 1 := ⟨K - k0 - 1, by omega⟩
    obtain ⟨hs, hpost⟩ := cs.last c hc
    have hg : ¬ Q.IsPolyLetter (Q.lastExp c) := (lastExp_spec hc).1
    obtain ⟨hsg, hpostg⟩ := cs.last _ hg
    rw [hG.last_idem c hc] at hsg
    have hl1 := (length_split_le hs).2
    have hl2 := (length_split_le hsg).2
    intro A h1 h2
    rw [tile_succ_split hs] at h2 ⊢
    have hA : 0 < A := lt_of_lt_of_le (mul_pos hδ hN) h1
    have hT : N + 1 ≤ Q.tileLength (k0 + n) (Q.lastExp c) := hk0 _ hg _ (by omega)
    have hlt : ((Q.tileW (k0 + n) (cs.pre' c) ++ Q.tile (k0 + n) (Q.lastExp c) ++
        Q.tileW (k0 + n) (cs.post' c)).drop p).length < (Q.tile (k0 + n) (Q.lastExp c)).length := by
      have : (((Q.tileW (k0 + n) (cs.pre' c) ++ Q.tile (k0 + n) (Q.lastExp c) ++
          Q.tileW (k0 + n) (cs.post' c)).drop p).length : ℝ) <
          (Q.tile (k0 + n) (Q.lastExp c)).length := by
        have : ((Q.tile (k0 + n) (Q.lastExp c)).length : ℝ) =
          Q.tileLength (k0 + n) (Q.lastExp c) := rfl
        linarith
      exact_mod_cast this
    rw [drop_append3_of_lt hlt] at h2 ⊢
    have hB1 := phaseBound_drop_tile_high hob hE hP hδ hN hε hsg hpostg (hO _ hg)
      (hk0 _ hg k0 le_rfl) n (p - (Q.tileW (k0 + n) (cs.pre' c)).length)
    have hB2 := phaseBound_poly_drop_tileW hP hε hN.le hpost (k0 + n)
      (p - (Q.tileW (k0 + n) (cs.pre' c)).length - (Q.tile (k0 + n) (Q.lastExp c)).length)
    refine ((hB1.append hB2) A h1 h2).trans ?_
    have e1 : ((cs.post' c).length : ℝ) * (ε * N) ≤ Q.maxCh * (ε * N) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl1) hεN
    have e2 : ((cs.post' (Q.lastExp c)).length : ℝ) * (ε * N) ≤ Q.maxCh * (ε * N) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl2) hεN
    unfold expBoundConst
    linarith

/-- Factors of tiles: a factor of one child, or a suffix, complete children and a prefix
(paper: "At the first split there are boundedly many complete children and at most a prefix
and suffix"). -/
theorem phaseBound_factor_tile (hob : Q.OneBounded) {Bs Bp : ℝ} (hBs : 0 ≤ Bs) (hBp : 0 ≤ Bp)
    (hs : ∀ k c p, PhaseBound t δ N Bs ((Q.tile k c).drop p))
    (hp : ∀ k c h, PhaseBound t δ N Bp ((Q.tile k c).take h)) (k : ℕ) (b : Q.Letter) (p h : ℕ) :
    PhaseBound t δ N (max (Q.maxOut : ℝ) (Bs + Q.maxCh * Bp)) (((Q.tile k b).drop p).take h) := by
  induction k generalizing b p h with
  | zero =>
    rw [tile_zero]
    refine phaseBound_of_length_le (fun z hz => hob b z
      (List.mem_of_mem_drop (List.mem_of_mem_take hz))) ?_
    have : (((Q.out b).drop p).take h).length ≤ Q.maxOut := by
      rw [List.length_take, List.length_drop]
      exact (min_le_right _ _).trans ((Nat.sub_le _ _).trans (length_out_le_maxOut b))
    exact (show ((((Q.out b).drop p).take h).length : ℝ) ≤ Q.maxOut by exact_mod_cast this).trans
      (le_max_left _ _)
  | succ k ih =>
    rw [tile_succ, List.flatMap_def]
    have hmax : (0 : ℝ) ≤ max (Q.maxOut : ℝ) (Bs + Q.maxCh * Bp) :=
      le_max_of_le_left (Nat.cast_nonneg _)
    refine (phaseBound_factor_flatten hmax hBs hBp ((Q.subst b).map (Q.tile k))
      (fun x hx p h => by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx; exact ih c p h)
      (fun x hx p => by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx; exact hs k c p)
      (fun x hx h => by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx; exact hp k c h) p h).mono ?_
    refine max_le le_rfl (le_trans ?_ (le_max_right _ _))
    rw [List.length_map]
    have : ((Q.subst b).length : ℝ) ≤ Q.maxCh := by exact_mod_cast length_subst_le_maxCh Q b
    nlinarith

/-- Paper, proof of Proposition `d:log-factors`, at a fixed scale: every factor of every tile
of a normalized presentation has phase sum bounded by the costs of the boundary paths. -/
theorem phaseBound_factor_good (hG : LogGood Q) (cs : ChildSplit Q) (hE : ExpBound Q t δ N ε)
    (hP : PolyBound Q t δ N ε) (hOd : ∀ c, ¬ Q.IsPolyLetter c → DecBound Q t δ N ε (cs.pre c))
    (hOi : ∀ c, ¬ Q.IsPolyLetter c → IncBound Q t δ N ε (cs.post' c)) (hδ : 0 < δ) (hN : 0 < N) (hε : 0 ≤ ε)
    {k0 : ℕ} (hk0 : ∀ c, ¬ Q.IsPolyLetter c → ∀ l, k0 ≤ l → N + 1 ≤ Q.tileLength l c)
    (k : ℕ) (b : Q.Letter) (p h : ℕ) :
    PhaseBound t δ N (Q.maxOut + (1 + Q.maxCh) * (ε * N + Q.expBoundConst N ε k0))
      (((Q.tile k b).drop p).take h) := by
  have hob := hG.oneBounded
  have hεN : 0 ≤ ε * N := by positivity
  have hB0 : 0 ≤ Q.expBoundConst N ε k0 := by
    unfold expBoundConst
    have := Q.costSum_nonneg ε N k0
    have hmc : (0 : ℝ) ≤ Q.maxCh := Nat.cast_nonneg _
    have hmo : (0 : ℝ) ≤ Q.maxOut := Nat.cast_nonneg _
    have : 0 ≤ ε * (N + 1) := by positivity
    positivity
  have hs : ∀ k c p, PhaseBound t δ N (ε * N + Q.expBoundConst N ε k0) ((Q.tile k c).drop p) := by
    intro k c p
    by_cases hc : Q.IsPolyLetter c
    · have := hP c hc k p ((Q.tile k c).drop p).length
      rw [List.take_of_length_le le_rfl] at this
      exact this.mono (by linarith)
    · exact (phaseBound_drop_tile_exp hG cs hE hP hOi hδ hN hε hk0 hc k p).mono (by linarith)
  have hp : ∀ k c h, PhaseBound t δ N (ε * N + Q.expBoundConst N ε k0) ((Q.tile k c).take h) := by
    intro k c h
    by_cases hc : Q.IsPolyLetter c
    · have := hP c hc k 0 h
      rw [List.drop_zero] at this
      exact this.mono (by linarith)
    · exact (phaseBound_take_tile_exp hG cs hE hP hOd hδ hN hε hk0 hc k h).mono (by linarith)
  refine (phaseBound_factor_tile hob (by linarith) (by linarith) hs hp k b p h).mono ?_
  refine max_le ?_ ?_
  · have : (0 : ℝ) ≤ (1 + Q.maxCh) * (ε * N + Q.expBoundConst N ε k0) := by positivity
    linarith
  · have : (0 : ℝ) ≤ Q.maxOut := Nat.cast_nonneg _
    linarith

end Uniform

end MorphicPresentation

end

end GelfondSarnak.Morphic
