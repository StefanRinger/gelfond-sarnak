import GelfondSarnak.LocalLaws.BergmanTwoTrackDefs
import GelfondSarnak.LocalLaws.BergmanAccept
import GelfondSarnak.LocalLaws.BergmanTrim
import GelfondSarnak.LocalLaws.BergmanMainC
import GelfondSarnak.PisotResidues.Zeckendorf

/-!
# Reading B, synchronous two-track readings (`BgTwoTrackStatement`)

Paper, `cllt:bgtrans`: "Any finite-state test on the pair of padded halves may now be included
in the graph, by storing its states or transition maps, including the effects of deleting
initial zeros separately. [...] Project to the input by taking subsets of possible states and
append `z₁ = 0` at the end. At the start use six or seven extra high zeros to achieve even length,
running both possible machines in parallel and selecting by the eventual input length. A valid
unpadded input then has exactly one output. [...] Theorem `c:finite-state-orbit` applies to the
resulting finite Zeckendorf machine."

Proof of `bgTwoTrack_holds`:

* the reader of the two-track word is kept as a transition map `S → S` with a flag for the
  suppressed high zero pairs (`ttFlag`, `ttMap`, `tt_read_map`, `tt_flag_drop`);
* the product of the transducer (states in `D`) and the reader is projected to the input by sets
  of possible states (`ttSetStep`, `tt_set_sound`, `tt_set_complete`); the start set is the union
  of the sets after six and after seven high zeros (`ttX0`); the terminal condition `t = 0` selects
  the even length (`tt_run_parity`);
* the unpadded Zeckendorf word with `z₁ = 0` appended is the transducer input (`tt_zeck_pad`);
  by `bgTransAccept_holds` the terminal elements of the final set carry the Bergman digits of `v`
  (`tt_main_sound`), and one exists by `bgTransTrim_holds` (`tt_out_eq`);
* the reading is therefore Zeckendorf-automatic, hence an eventually periodic Ostrowski system
  (`PisotResidues.zk_isOst`), and Main Theorem C (ii) (`MainTheorems.masterC`) applies.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotResidues

/-! ## Generic folds -/

section Generic

variable {E G : Type}

/-- Reading with high zeros suppressed: the flag records whether a nonzero letter was seen. -/
def ttFlag (zero : E → Bool) (u : E → G → G) (x : Bool × G) (e : E) : Bool × G :=
  if (x.1 || !zero e) = true then (true, u e x.2) else x

theorem tt_flag_true (zero : E → Bool) (u : E → G → G) : ∀ (l : List E) (g : G),
    l.foldl (ttFlag zero u) (true, g) = (true, l.foldl (fun g e => u e g) g)
  | [], _ => rfl
  | e :: l, g => by
    simp only [List.foldl_cons, ttFlag, Bool.true_or, ↓reduceIte]
    exact tt_flag_true zero u l (u e g)

theorem tt_flag_drop (zero : E → Bool) (u : E → G → G) : ∀ (l : List E) (g : G),
    (l.foldl (ttFlag zero u) (false, g)).2 = (l.dropWhile zero).foldl (fun g e => u e g) g
  | [], _ => rfl
  | e :: l, g => by
    by_cases he : zero e = true
    · have h1 : ttFlag zero u (false, g) e = (false, g) := by simp [ttFlag, he]
      rw [List.foldl_cons, h1, List.dropWhile_cons_of_pos he]
      exact tt_flag_drop zero u l g
    · have h1 : ttFlag zero u (false, g) e = (true, u e g) := by simp [ttFlag, he]
      rw [List.foldl_cons, h1, tt_flag_true, List.dropWhile_cons_of_neg he, List.foldl_cons]

/-- Letters fixing the start state can be dropped at the front. -/
theorem tt_fold_dropWhile {X : Type} (zero : E → Bool) (f : X → E → X) (x₀ : X)
    (hf : ∀ e, zero e = true → f x₀ e = x₀) :
    ∀ l : List E, (l.dropWhile zero).foldl f x₀ = l.foldl f x₀
  | [] => rfl
  | e :: l => by
    by_cases he : zero e = true
    · rw [List.dropWhile_cons_of_pos he, List.foldl_cons, hf e he]
      exact tt_fold_dropWhile zero f x₀ hf l
    · rw [List.dropWhile_cons_of_neg he]

/-- A fold over a zipped list with a product step is the pair of the folds. -/
theorem tt_fold_zip {A B X Y : Type} (f : X → A → X) (g : Y → B → Y) :
    ∀ (as : List A) (bs : List B) (x : X) (y : Y), as.length = bs.length →
      (List.zip as bs).foldl (fun xy ab => (f xy.1 ab.1, g xy.2 ab.2)) (x, y) =
        (as.foldl f x, bs.foldl g y)
  | [], [], _, _, _ => rfl
  | a :: as, b :: bs, x, y, h => by
    simp only [List.zip_cons_cons, List.foldl_cons]
    exact tt_fold_zip f g as bs _ _ (by simpa using h)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

end Generic

/-! ## Readers as transition maps -/

section Maps

variable {S E : Type}

/-- The transition map after one more letter, for a reading in direction `dir`. -/
def ttMap (δ : E → S → S) : CReadDir → E → (S → S) → (S → S)
  | .highFirst, e, g => δ e ∘ g
  | .lowFirst, e, g => g ∘ δ e

theorem tt_read_high (δ : E → S → S) : ∀ (w : List E) (g : S → S) (s : S),
    w.foldl (fun s e => δ e s) (g s) = (w.foldl (fun g e => δ e ∘ g) g) s
  | [], _, _ => rfl
  | e :: w, g, s => tt_read_high δ w (δ e ∘ g) s

theorem tt_read_low (δ : E → S → S) : ∀ (w : List E) (g : S → S) (s : S),
    g (w.foldr δ s) = (w.foldl (fun g e => g ∘ δ e) g) s
  | [], _, _ => rfl
  | e :: w, g, s => tt_read_low δ w (g ∘ δ e) s

/-- A reading in either direction is the composite transition map applied to the start. -/
theorem tt_read_map (δ : E → S → S) (s : S) (dir : CReadDir) (w : List E) :
    cxstmtRead δ s dir w = (w.foldl (fun g e => ttMap δ dir e g) id) s := by
  cases dir
  · exact tt_read_high δ w id s
  · exact tt_read_low δ w id s

end Maps

/-! ## Words of `v` and padding -/

theorem tt_range_succ {α : Type} (f : ℕ → α) (H : ℕ) :
    (List.range (H + 1)).map (fun j => f (H + 1 - j)) =
      f (H + 1) :: (List.range H).map (fun j => f (H - j)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp [Function.comp, Nat.add_sub_add_right]

/-- The zero pair. -/
def ttZero (c : Bool × Bool) : Bool := decide (c = (false, false))

theorem tt_pair_succ (v H : ℕ) : bgPairWordH v (H + 1) =
    (decide (bgDigit v ((H + 1 : ℕ) : ℤ) = 1), decide (bgDigit v (-((H + 1 : ℕ) : ℤ)) = 1)) ::
      bgPairWordH v H := by
  unfold bgPairWordH bgPWord bgRWord
  rw [tt_range_succ (fun i : ℕ => decide (bgDigit v (i : ℤ) = 1)),
    tt_range_succ (fun i : ℕ => decide (bgDigit v (-(i : ℤ)) = 1)), List.zip_cons_cons]

theorem tt_pair_pad {v H : ℕ} (hvan : ∀ i : ℤ, (H : ℤ) < |i| → bgDigit v i = 0) :
    ∀ k : ℕ, (bgPairWordH v (H + k)).dropWhile ttZero = (bgPairWordH v H).dropWhile ttZero
  | 0 => rfl
  | k + 1 => by
    have h1 : bgDigit v ((H + k + 1 : ℕ) : ℤ) = 0 := hvan _ (by
      rw [abs_of_nonneg (by positivity)]; push_cast; omega)
    have h2 : bgDigit v (-((H + k + 1 : ℕ) : ℤ)) = 0 := hvan _ (by
      rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; omega)
    rw [← Nat.add_assoc, tt_pair_succ, h1, h2]
    rw [List.dropWhile_cons_of_pos (by decide)]
    exact tt_pair_pad hvan k

theorem tt_zeck_top {v i : ℕ} (hi : bgZeck v i = true) : i ≤ v + 1 := by
  unfold bgZeck at hi
  exact zk_le (of_decide_eq_true hi)

/-- The two-track word can be computed at every admissible height. -/
theorem tt_word_eq {v H : ℕ} (hH : Even H) (hz : ∀ i : ℕ, H < i + 6 → bgZeck v i = false) :
    bgTwoTrackWord v = (bgPairWordH v H).dropWhile ttZero := by
  have hz0 : ∀ i : ℕ, 2 * v + 8 < i + 6 → bgZeck v i = false := by
    intro i hi
    by_contra h
    have := tt_zeck_top (Bool.not_eq_false _ ▸ h)
    omega
  have hE0 : Even (2 * v + 8) := ⟨v + 4, by ring⟩
  unfold bgTwoTrackWord
  change (bgPairWordH v (2 * v + 8)).dropWhile ttZero = _
  rcases le_total H (2 * v + 8) with h | h
  · have hvan := (bgTransAccept_holds v H hH hz).1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, tt_pair_pad hvan]
  · have hvan := (bgTransAccept_holds v (2 * v + 8) hE0 hz0).1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, tt_pair_pad hvan]

theorem tt_zeckWord_succ (v H : ℕ) : bgZeckWord v (H + 1) = bgZeck v (H + 1) :: bgZeckWord v H := by
  unfold bgZeckWord
  exact tt_range_succ (bgZeck v) H

theorem tt_rev_range (f : ℕ → Bool) : ∀ n : ℕ,
    (List.range n).reverse.map (fun k => f (k + 2)) ++ [f 1] =
      (List.range (n + 1)).map (fun j => f (n + 1 - j))
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.cons_append, tt_rev_range f n, tt_range_succ f (n + 1)]

/-- Paper, `cllt:bgtrans` ("append `z₁ = 0` at the end", "an extra bounded number of high
zeros"): the padded transducer input is the Zeckendorf word with high zeros and `z₁ = 0`. -/
theorem tt_zeck_pad {v : ℕ} (hv : 0 < v) :
    ∃ g : ℕ, (∀ i : ℕ, g < i → bgZeck v i = false) ∧
      ∀ k : ℕ, bgZeckWord v (g + k) =
        List.replicate k false ++ ((zeckWord v).map (fun c => decide (c = 1)) ++ [false]) := by
  classical
  set Z := Nat.zeckendorf v with hZ
  set g := Nat.greatestFib v with hg
  have hZi : Z = g :: Nat.zeckendorf (v - Nat.fib g) := Nat.zeckendorf_of_pos hv
  have hgZ : g ∈ Nat.zeckendorf v := by rw [← hZ, hZi]; exact List.mem_cons_self
  have hg2 : 2 ≤ g := zk_ge_two hgZ
  have hmax : ∀ x ∈ Z, x ≤ g := by
    intro x hx
    have h := (List.pairwise_append.1 (zk_rep_pairwise v)).1
    rw [← hZ, hZi, List.pairwise_cons] at h
    rw [hZi, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · have := h.1 x hx; omega
  have hvan : ∀ i : ℕ, g < i → bgZeck v i = false := by
    intro i hi
    unfold bgZeck
    rw [decide_eq_false_iff_not]
    intro h
    have := hmax i h
    omega
  have h1 : bgZeck v 1 = false := by
    unfold bgZeck
    rw [decide_eq_false_iff_not]
    intro h
    have := zk_ge_two h
    omega
  have hw : (zeckWord v).map (fun c => decide (c = 1)) =
      (List.range (g - 1)).reverse.map fun k => bgZeck v (k + 2) := by
    have hzw : zeckWord v = (List.range (g - 1)).reverse.map
        fun k => if k + 2 ∈ Nat.zeckendorf v then (1 : Fin 2) else 0 := by
      unfold zeckWord
      rw [← hZ]
      rw [hZi]
    rw [hzw, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp, bgZeck]
    split_ifs with h <;> simp [h]
  have hbase : (zeckWord v).map (fun c => decide (c = 1)) ++ [false] = bgZeckWord v g := by
    rw [hw, ← h1, tt_rev_range (bgZeck v) (g - 1)]
    unfold bgZeckWord
    rw [show g - 1 + 1 = g by omega]
  refine ⟨g, hvan, fun k => ?_⟩
  induction k with
  | zero => rw [hbase]; rfl
  | succ k ih =>
    rw [← Nat.add_assoc, tt_zeckWord_succ, ih, hvan _ (by omega), List.replicate_succ,
      List.cons_append]

/-! ## The transducer -/

theorem tt_step_t {s m : BgState} {z p r : Bool} (h : bgStep s z p r = some m) : m.t = !s.t := by
  unfold bgStep at h
  simp only at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> (subst h; rfl)

theorem tt_run_parity : ∀ (w : List (Bool × Bool × Bool)) (s s' : BgState),
    bgRun s w = some s' → s'.t = if Even w.length then s.t else !s.t
  | [], s, s', h => by
    simp only [bgRun, Option.some.injEq] at h
    subst h
    simp
  | (z, p, r) :: w, s, s', h => by
    simp only [bgRun] at h
    cases hm : bgStep s z p r with
    | none => rw [hm] at h; simp at h
    | some m =>
      rw [hm, Option.bind_some] at h
      rw [tt_run_parity w m s' h, tt_step_t hm, List.length_cons]
      by_cases he : Even w.length <;> simp [he, Nat.even_add_one]

theorem tt_run_append : ∀ (l₁ l₂ : List (Bool × Bool × Bool)) (s : BgState),
    bgRun s (l₁ ++ l₂) = (bgRun s l₁).bind fun m => bgRun m l₂
  | [], _, _ => rfl
  | (z, p, r) :: l₁, l₂, s => by
    simp only [List.cons_append, bgRun, Option.bind_assoc]
    congr 1
    funext m
    exact tt_run_append l₁ l₂ m

theorem tt_terminal_t {s : BgState} {d0 : Bool} (h : bgTerminal s d0 = true) : s.t = false := by
  unfold bgTerminal at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.1.1

theorem bg_zero_mem : bgZero ∈ bgDList := by decide

/-! ## Sets of possible states -/

/-- The states of the trimmed transducer. -/
abbrev BgDSt : Type := {s : BgState // s ∈ bgDList}

section Sets

variable {T : Type} (u : Bool × Bool → T → T)

/-- Paper, `cllt:bgtrans` ("project to the input by taking subsets of possible states"): one
input letter `z`, all outputs `(p, r)`, states kept in `D`, the reader updated by `u`. -/
def ttSetStep (z : Bool) (X : Set (BgDSt × T)) : Set (BgDSt × T) :=
  {y | ∃ x ∈ X, ∃ p r : Bool, bgStep x.1.1 z p r = some y.1.1 ∧ y.2 = u (p, r) x.2}

/-- Running the set automaton on an input word. -/
def ttSetRun (X : Set (BgDSt × T)) (zs : List Bool) : Set (BgDSt × T) :=
  zs.foldl (fun X z => ttSetStep u z X) X

theorem tt_set_sound : ∀ (zs : List Bool) (X : Set (BgDSt × T)) (y : BgDSt × T),
    y ∈ ttSetRun u X zs → ∃ x ∈ X, ∃ pr : List (Bool × Bool), pr.length = zs.length ∧
      bgRun x.1.1 (List.zip zs pr) = some y.1.1 ∧ y.2 = pr.foldl (fun t c => u c t) x.2
  | [], _, y, hy => ⟨y, hy, [], rfl, rfl, rfl⟩
  | z :: zs, X, y, hy => by
    obtain ⟨x', hx', pr, hlen, hrun, hy2⟩ := tt_set_sound zs (ttSetStep u z X) y hy
    obtain ⟨x, hx, p, r, hstep, hx2⟩ := hx'
    refine ⟨x, hx, (p, r) :: pr, by simp [hlen], ?_, ?_⟩
    · simp only [List.zip_cons_cons, bgRun, hstep, Option.bind_some]
      exact hrun
    · rw [List.foldl_cons, ← hx2]
      exact hy2

theorem tt_set_complete : ∀ (zs : List Bool) (pr : List (Bool × Bool)) (X : Set (BgDSt × T))
    (x : BgDSt × T), x ∈ X → pr.length = zs.length →
    (∀ k ≤ zs.length, ∃ s ∈ bgDList, bgRun x.1.1 ((List.zip zs pr).take k) = some s) →
    ∃ y ∈ ttSetRun u X zs, bgRun x.1.1 (List.zip zs pr) = some y.1.1 ∧
      y.2 = pr.foldl (fun t c => u c t) x.2
  | [], [], _, x, hx, _, _ => ⟨x, hx, rfl, rfl⟩
  | [], _ :: _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | z :: zs, (p, r) :: pr, X, x, hx, hlen, hD => by
    obtain ⟨s, hs, hrun1⟩ := hD 1 (by simp)
    have hstep : bgStep x.1.1 z p r = some s := by
      simp only [List.zip_cons_cons, List.take_succ_cons, List.take_zero, bgRun] at hrun1
      cases h : bgStep x.1.1 z p r with
      | none => rw [h] at hrun1; simp at hrun1
      | some m => rw [h] at hrun1; simpa using hrun1
    have hx' : ((⟨s, hs⟩, u (p, r) x.2) : BgDSt × T) ∈ ttSetStep u z X :=
      ⟨x, hx, p, r, hstep, rfl⟩
    obtain ⟨y, hy, hrun, hy2⟩ := tt_set_complete zs pr (ttSetStep u z X) _ hx'
      (by simpa using hlen) (fun k hk => by
        obtain ⟨s', hs', h'⟩ := hD (k + 1) (by simp; omega)
        refine ⟨s', hs', ?_⟩
        simpa [List.zip_cons_cons, List.take_succ_cons, bgRun, hstep] using h')
    refine ⟨y, hy, ?_, hy2⟩
    simp only [List.zip_cons_cons, bgRun, hstep, Option.bind_some]
    exact hrun

theorem tt_set_mono : ∀ (zs : List Bool) (X Y : Set (BgDSt × T)), X ⊆ Y →
    ttSetRun u X zs ⊆ ttSetRun u Y zs
  | [], _, _, h => h
  | _ :: zs, _, _, h => tt_set_mono zs _ _ fun _ ⟨x, hx, p, r, h1, h2⟩ => ⟨x, h hx, p, r, h1, h2⟩

theorem tt_set_union : ∀ (zs : List Bool) (X Y : Set (BgDSt × T)),
    ttSetRun u (X ∪ Y) zs = ttSetRun u X zs ∪ ttSetRun u Y zs
  | [], _, _ => rfl
  | z :: zs, X, Y => by
    have h : ttSetStep u z (X ∪ Y) = ttSetStep u z X ∪ ttSetStep u z Y := by
      ext y
      constructor
      · rintro ⟨x, hx | hx, p, r, h1, h2⟩
        · exact Or.inl ⟨x, hx, p, r, h1, h2⟩
        · exact Or.inr ⟨x, hx, p, r, h1, h2⟩
      · rintro (⟨x, hx, p, r, h1, h2⟩ | ⟨x, hx, p, r, h1, h2⟩)
        · exact ⟨x, Or.inl hx, p, r, h1, h2⟩
        · exact ⟨x, Or.inr hx, p, r, h1, h2⟩
    change ttSetRun u (ttSetStep u z (X ∪ Y)) zs = _
    rw [h]
    exact tt_set_union zs _ _

theorem tt_set_append (X : Set (BgDSt × T)) (l₁ l₂ : List Bool) :
    ttSetRun u X (l₁ ++ l₂) = ttSetRun u (ttSetRun u X l₁) l₂ := List.foldl_append

end Sets

/-! ## The Zeckendorf machine -/

section Machine

variable {S : Type} (δ : Bool × Bool → S → S) (s₀ : Bool → S) (dir : CReadDir)
  (o : S → Bool → ℂ)

/-- The reader of the two-track word: flag for the suppressed high zero pairs and transition
map. -/
def ttU (c : Bool × Bool) (x : Bool × (S → S)) : Bool × (S → S) := ttFlag ttZero (ttMap δ dir) x c

/-- The start of the reader at the zero state of the transducer. -/
def ttInit : BgDSt × (Bool × (S → S)) := (⟨bgZero, bg_zero_mem⟩, (false, id))

/-- Paper, `cllt:bgtrans` ("at the start use six or seven extra high zeros [...], running both
possible machines in parallel"). -/
def ttX0 : Set (BgDSt × (Bool × (S → S))) :=
  ttSetRun (ttU δ dir) {ttInit} (List.replicate 6 false) ∪
    ttSetRun (ttU δ dir) {ttInit} (List.replicate 7 false)

/-- The output on a final set: the reader output at a terminal element (it is unique by
`tt_main_sound`). -/
def ttOut (Y : Set (BgDSt × (Bool × (S → S)))) : ℂ := by
  classical
  exact if h : ∃ yd : (BgDSt × (Bool × (S → S))) × Bool,
      yd.1 ∈ Y ∧ bgTerminal yd.1.1.1 yd.2 = true then
    o ((Classical.choose h).1.2.2 (s₀ (Classical.choose h).2)) (Classical.choose h).2
  else 0

/-- Every terminal element of a final set carries the Bergman digits of `v`. -/
theorem tt_main_sound {v g : ℕ} (hg : ∀ i : ℕ, g < i → bgZeck v i = false) {k : ℕ}
    (hk6 : 6 ≤ k) (y : BgDSt × (Bool × (S → S))) (d0 : Bool)
    (hy : y ∈ ttSetRun (ttU δ dir) {ttInit} (bgZeckWord v (g + k)))
    (hterm : bgTerminal y.1.1 d0 = true) :
    d0 = bgCentral v ∧ y.2 = (bgPairWordH v (g + k)).foldl (fun t c => ttU δ dir c t) (false, id) := by
  obtain ⟨x, hx, pr, hlen, hrun, hy2⟩ := tt_set_sound (ttU δ dir) _ _ y hy
  rw [Set.mem_singleton_iff] at hx
  subst hx
  have hlenZ : (bgZeckWord v (g + k)).length = g + k := by simp [bgZeckWord]
  have hpar := tt_run_parity _ _ _ hrun
  rw [tt_terminal_t hterm, List.length_zip, hlen, min_self, hlenZ] at hpar
  have hE : Even (g + k) := by
    by_contra h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hpar
    simp [ttInit, bgZero] at hpar
  have hz : ∀ i : ℕ, g + k < i + 6 → bgZeck v i = false := fun i hi => hg i (by omega)
  obtain ⟨_, _, _, huniq⟩ := bgTransAccept_holds v (g + k) hE hz
  have hacc : BgAccepts (bgZeckWord v (g + k)) pr.unzip.1 pr.unzip.2 d0 := by
    refine ⟨by simp [hlen], by simp [hlen], y.1.1, ?_, hterm⟩
    unfold bgTriples
    rw [List.zip_unzip]
    exact hrun
  obtain ⟨hp, hr, hd⟩ := huniq _ _ _ hacc
  refine ⟨hd, ?_⟩
  rw [hy2]
  congr 1
  rw [← List.zip_unzip pr, hp, hr]
  rfl

theorem tt_out_eq {v : ℕ} (hv : 0 < v) :
    ttOut s₀ o (ttSetRun (ttU δ dir) (ttX0 δ dir)
      ((zeckWord v).map (fun c => decide (c = 1)) ++ [false])) = bgTwoTrackSeq δ s₀ dir o v := by
  classical
  obtain ⟨g, hg, hpad⟩ := tt_zeck_pad hv
  set w := (zeckWord v).map (fun c => decide (c = 1)) ++ [false] with hw
  -- membership in the final set through `k` high zeros
  have hmem : ∀ k, (k = 6 ∨ k = 7) → ∀ y, y ∈ ttSetRun (ttU δ dir) {ttInit} (bgZeckWord v (g + k)) →
      y ∈ ttSetRun (ttU δ dir) (ttX0 δ dir) w := by
    intro k hk y hy
    rw [hpad k, tt_set_append] at hy
    unfold ttX0
    rw [tt_set_union]
    rcases hk with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr hy
  have hback : ∀ y, y ∈ ttSetRun (ttU δ dir) (ttX0 δ dir) w → ∃ k, (k = 6 ∨ k = 7) ∧
      y ∈ ttSetRun (ttU δ dir) {ttInit} (bgZeckWord v (g + k)) := by
    intro y hy
    unfold ttX0 at hy
    rw [tt_set_union] at hy
    rcases hy with hy | hy
    · exact ⟨6, Or.inl rfl, by rw [hpad, tt_set_append]; exact hy⟩
    · exact ⟨7, Or.inr rfl, by rw [hpad, tt_set_append]; exact hy⟩
  -- existence of a terminal element
  have hex : ∃ yd : (BgDSt × (Bool × (S → S))) × Bool,
      yd.1 ∈ ttSetRun (ttU δ dir) (ttX0 δ dir) w ∧ bgTerminal yd.1.1.1 yd.2 = true := by
    set k := if Even g then 6 else 7 with hkdef
    have hk : k = 6 ∨ k = 7 := by rw [hkdef]; split_ifs <;> simp
    have hE : Even (g + k) := by
      rw [hkdef]
      split_ifs with h
      · exact h.add ⟨3, rfl⟩
      · rw [Nat.not_even_iff_odd] at h
        exact h.add_odd ⟨3, rfl⟩
    have hz : ∀ i : ℕ, g + k < i + 6 → bgZeck v i = false := fun i hi =>
      hg i (by rcases hk with h | h <;> omega)
    obtain ⟨_, hacc, _, _⟩ := bgTransAccept_holds v (g + k) hE hz
    have hD := bgTransTrim_holds.2.2.2.2.2 _ _ _ _ hacc
    obtain ⟨hl1, hl2, s, hrun, hterm⟩ := hacc
    obtain ⟨y, hy, hrun', _⟩ := tt_set_complete (ttU δ dir) (bgZeckWord v (g + k))
      (List.zip (bgPWord v (g + k)) (bgRWord v (g + k))) {ttInit} ttInit rfl
      (by simp [hl1, hl2]) (fun j hj => hD j hj)
    have hys : y.1.1 = s := by
      unfold bgTriples at hrun
      change bgRun bgZero _ = some _ at hrun'
      rw [hrun] at hrun'
      exact (Option.some.inj hrun').symm
    exact ⟨(y, decide (bgDigit v 0 = 1)), hmem k hk y hy, by rw [hys]; exact hterm⟩
  unfold ttOut
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hyd1, hyd2⟩ := Classical.choose_spec hex
  set yd := Classical.choose hex
  obtain ⟨k, hk, hyk⟩ := hback _ hyd1
  have hk6 : 6 ≤ k := by rcases hk with h | h <;> omega
  obtain ⟨hd, hy2⟩ := tt_main_sound δ dir hg hk6 yd.1 yd.2 hyk hyd2
  have hE : Even (g + k) := by
    obtain ⟨x, hx, pr, hlen, hrun, _⟩ := tt_set_sound (ttU δ dir) _ _ yd.1 hyk
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hpar := tt_run_parity _ _ _ hrun
    have hlenZ : (bgZeckWord v (g + k)).length = g + k := by simp [bgZeckWord]
    rw [tt_terminal_t hyd2, List.length_zip, hlen, min_self, hlenZ] at hpar
    by_contra h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hpar
    simp [ttInit, bgZero] at hpar
  have hz : ∀ i : ℕ, g + k < i + 6 → bgZeck v i = false := fun i hi => hg i (by omega)
  have hmap : yd.1.2.2 = (bgTwoTrackWord v).foldl (fun g e => ttMap δ dir e g) id := by
    rw [hy2, tt_word_eq hE hz]
    exact tt_flag_drop ttZero (ttMap δ dir) _ id
  unfold bgTwoTrackSeq
  rw [hmap, hd, tt_read_map]

end Machine

/-! ## Reading B -/

theorem tt_ost_of_eq {a b : ℕ → ℂ} (hb : CXStmtIsOst b) (hab : ∀ v, v ≠ 0 → a v = b v) :
    CXStmtIsOst a := by
  obtain ⟨aq, A, hB, hP, S, hF, hD, δ, s₀, dir, o, z, hbz⟩ := hb
  refine ⟨aq, A, hB, hP, S, hF, hD, δ, s₀, dir, o, some (a 0), funext fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv
    simp [cxstmtPrescribe]
  · rw [hab v hv, hbz]
    simp [cxstmtPrescribe, hv]

/-- Paper, `cllt:bgtrans` ("Theorem `c:finite-state-orbit` applies to the resulting finite
Zeckendorf machine"): a two-track reading is an output on the golden-ratio Ostrowski system. -/
theorem bg_twoTrack_ost {a : ℕ → ℂ} (ha : BgTwoTrackReading a) : CXStmtIsOst a := by
  classical
  obtain ⟨S, hF, hD, δ, s₀, dir, o, z, ha⟩ := ha
  let o' : Set (BgDSt × (Bool × (S → S))) → ℂ := fun X =>
    ttOut s₀ o (ttSetStep (ttU δ dir) false X)
  let δ' : Fin 2 → Set (BgDSt × (Bool × (S → S))) → Set (BgDSt × (Bool × (S → S))) :=
    fun c X => ttSetStep (ttU δ dir) (decide (c = 1)) X
  let b : ℕ → ℂ := fun v => o' (cxstmtRead δ' (ttX0 δ dir) .highFirst (zeckWord v))
  have hb : IsZeckendorfAutomatic b :=
    ⟨Set (BgDSt × (Bool × (S → S))), inferInstance, Classical.decEq _, δ', ttX0 δ dir,
      .highFirst, o', fun _ => rfl⟩
  refine tt_ost_of_eq (zk_isOst hb) fun v hv => ?_
  rw [ha]
  unfold cxstmtPrescribe
  rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
  have hread : cxstmtRead δ' (ttX0 δ dir) .highFirst (zeckWord v) =
      ttSetRun (ttU δ dir) (ttX0 δ dir) ((zeckWord v).map fun c => decide (c = 1)) := by
    simp only [cxstmtRead, ttSetRun, List.foldl_map]
    rfl
  show _ = o' _
  rw [hread]
  show _ = ttOut s₀ o (ttSetStep (ttU δ dir) false
    (ttSetRun (ttU δ dir) (ttX0 δ dir) ((zeckWord v).map fun c => decide (c = 1))))
  rw [← tt_out_eq δ s₀ dir o (Nat.pos_of_ne_zero hv), tt_set_append]
  rfl

/-- Paper: `cllt:bg`, last paragraph, reading B: every synchronous two-track reading of the
two finite halves (high zero padding suppressed) has the conclusions of `c:finite-state-orbit`
on the one-sided and the two-sided systems (from Main Theorem C (ii)). -/
theorem bgTwoTrack_holds : BgTwoTrackStatement := by
  intro a ha
  have hq := bg_twoTrack_ost ha
  obtain ⟨_, ⟨_, _, _, hOst, _, _, _, hTwo, _⟩, _, _⟩ := MainTheorems.masterC
  exact ⟨hOst a hq, hTwo a (Or.inr (Or.inr (Or.inr (Or.inl hq))))⟩

end GelfondSarnak.LocalLaws
