import GelfondSarnak.Morphic.LogFactorsSplit

/-!
# Normalizing the presentation for `d:log-factors`

Paper, Appendix E, proof of Proposition `d:log-factors`, first sentences: "Take one more
power so the maps to first and last exponential children are idempotent. Every exponential
letter has such a child; polynomial letters have none, so the maps for a power are their powers.
Finite self-maps have a common idempotent power."

* `firstE`, `lastE`: the first and last child with a property `E` that is inherited backwards
  (`E`-letters have an `E`-child, other letters have no `E`-child); for the `n`-th power these
  maps are the `n`-th iterates (`firstE_iterate`, `lastE_iterate`).
* `exists_iterate_idempotent`: finite self-maps have an idempotent iterate.
* Polynomial letters are the same for a presentation and its powers
  (`MorphicPresentation.isPolyLetter_pow_iff`).
* Clipping the output values to the unit disc does not change a one-bounded word
  (`MorphicPresentation.clip_word`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology

/-! ### First and last children with an inherited property -/

section FirstE

variable {A : Type} (σ : A → List A) (E : A → Prop)

open Classical in
/-- The first letter of `σ(a)` with property `E` (`a` itself if there is none). -/
def firstE (a : A) : A := ((σ a).find? fun x => decide (E x)).getD a

/-- The last letter of `σ(a)` with property `E` (`a` itself if there is none). -/
def lastE (a : A) : A := firstE (fun x => (σ x).reverse) E a

variable {σ E}

theorem find?_split {l : List A} {b : A} {u u' : List A} (hl : l = u ++ b :: u')
    (hu : ∀ y ∈ u, ¬ E y) (hb : E b) :
    (open Classical in l.find? fun x => decide (E x)) = some b := by
  classical
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simpa using hb, u, u', hl, fun y hy => by simpa using hu y hy⟩

theorem firstE_spec (hE : ∀ a, E a → ∃ c ∈ σ a, E c) {a : A} (ha : E a) :
    E (firstE σ E a) ∧ ∃ u u', σ a = u ++ firstE σ E a :: u' ∧ ∀ y ∈ u, ¬ E y := by
  classical
  obtain ⟨c, hc, hEc⟩ := hE a ha
  have hsome : ((σ a).find? fun x => decide (E x)).isSome := by
    rw [List.find?_isSome]; exact ⟨c, hc, by simpa using hEc⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
  have hfb : firstE σ E a = b := by
    unfold firstE
    convert congrArg (fun o => Option.getD o a) hb <;> rfl
  rw [hfb]
  rw [List.find?_eq_some_iff_append] at hb
  obtain ⟨hpb, u, u', hsplit, hu⟩ := hb
  exact ⟨by simpa using hpb, u, u', hsplit, fun y hy => by simpa using hu y hy⟩

theorem lastE_spec (hE : ∀ a, E a → ∃ c ∈ σ a, E c) {a : A} (ha : E a) :
    E (lastE σ E a) ∧ ∃ u u', σ a = u ++ lastE σ E a :: u' ∧ ∀ y ∈ u', ¬ E y := by
  have hE' : ∀ a, E a → ∃ c ∈ (σ a).reverse, E c := fun a ha => by
    obtain ⟨c, hc, h⟩ := hE a ha; exact ⟨c, List.mem_reverse.mpr hc, h⟩
  obtain ⟨h1, u, u', hs, hu⟩ := firstE_spec (σ := fun x => (σ x).reverse) hE' ha
  refine ⟨h1, u'.reverse, u.reverse, ?_, fun y hy => hu y (List.mem_reverse.mp hy)⟩
  have := congrArg List.reverse hs
  simp only [List.reverse_reverse] at this
  rw [this]
  simp [lastE]

/-- The `n`-th iterate of `σ` on a single letter. -/
def iterS (σ : A → List A) (n : ℕ) (a : A) : List A := (substWord σ)^[n] [a]

theorem iterS_succ (n : ℕ) (a : A) : iterS σ (n + 1) a = (σ a).flatMap (iterS σ n) := by
  unfold iterS
  rw [iterate_substWord_add_single]
  simp [substWord]

theorem not_mem_iterS (hN : ∀ a, ¬ E a → ∀ c ∈ σ a, ¬ E c) {a : A} (ha : ¬ E a) (n : ℕ) :
    ∀ c ∈ iterS σ n a, ¬ E c := by
  induction n generalizing a with
  | zero => intro c hc; simp [iterS] at hc; exact hc ▸ ha
  | succ n ih =>
    intro c hc
    rw [iterS_succ, List.mem_flatMap] at hc
    obtain ⟨x, hx, hcx⟩ := hc
    exact ih (hN a ha x hx) c hcx

theorem iterS_split (hE : ∀ a, E a → ∃ c ∈ σ a, E c) (hN : ∀ a, ¬ E a → ∀ c ∈ σ a, ¬ E c)
    (n : ℕ) {a : A} (ha : E a) :
    E ((firstE σ E)^[n] a) ∧ ∃ w w', iterS σ n a = w ++ (firstE σ E)^[n] a :: w' ∧
      ∀ y ∈ w, ¬ E y := by
  induction n generalizing a with
  | zero => exact ⟨ha, [], [], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨hf, u, u', hs, hu⟩ := firstE_spec hE ha
    obtain ⟨hE', w, w', hw, hwE⟩ := ih hf
    rw [Function.iterate_succ_apply]
    refine ⟨hE', u.flatMap (iterS σ n) ++ w, w' ++ u'.flatMap (iterS σ n), ?_, ?_⟩
    · rw [iterS_succ, hs, List.flatMap_append, List.flatMap_cons, hw]
      simp
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.mp hy
        exact not_mem_iterS hN (hu x hx) n y hyx
      · exact hwE y hy

/-- The first `E`-child map of the `n`-th power is the `n`-th iterate. -/
theorem firstE_iterate (hE : ∀ a, E a → ∃ c ∈ σ a, E c) (hN : ∀ a, ¬ E a → ∀ c ∈ σ a, ¬ E c)
    (n : ℕ) {a : A} (ha : E a) : firstE (iterS σ n) E a = (firstE σ E)^[n] a := by
  classical
  obtain ⟨h1, w, w', hw, hwE⟩ := iterS_split hE hN n ha
  unfold firstE
  rw [find?_split hw hwE h1]
  rfl

theorem iterS_reverse (n : ℕ) (a : A) :
    iterS (fun x => (σ x).reverse) n a = (iterS σ n a).reverse := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [iterS_succ, iterS_succ, List.reverse_flatMap]
    congr 1
    funext x
    exact ih x

/-- The last `E`-child map of the `n`-th power is the `n`-th iterate. -/
theorem lastE_iterate (hE : ∀ a, E a → ∃ c ∈ σ a, E c) (hN : ∀ a, ¬ E a → ∀ c ∈ σ a, ¬ E c)
    (n : ℕ) {a : A} (ha : E a) : lastE (iterS σ n) E a = (lastE σ E)^[n] a := by
  have hE' : ∀ a, E a → ∃ c ∈ (σ a).reverse, E c := fun a ha => by
    obtain ⟨c, hc, h⟩ := hE a ha; exact ⟨c, List.mem_reverse.mpr hc, h⟩
  have hN' : ∀ a, ¬ E a → ∀ c ∈ (σ a).reverse, ¬ E c := fun a ha c hc =>
    hN a ha c (List.mem_reverse.mp hc)
  unfold lastE
  rw [← firstE_iterate hE' hN' n ha]
  congr 1
  funext x
  rw [iterS_reverse]

end FirstE

/-- A finite self-map has an idempotent positive iterate. -/
theorem exists_iterate_idempotent {α : Type} [Fintype α] (f : α → α) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ x, f^[n] (f^[n] x) = f^[n] x := by
  choose k hk hst using exists_iterate_mul_stable f
  refine ⟨∏ x, k x, Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun x _ => by have := hk x; omega), fun x => ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ x)
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exfalso
      have : ∏ y, k y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ => by have := hk y; omega
      rw [hq, h, mul_zero] at this; exact this rfl
    · exact h
  rw [← Function.iterate_add_apply, hq, show k x * q + k x * q = (2 * q) * k x by ring,
    show k x * q = q * k x by ring, hst x _ (by omega), hst x _ hq1]

/-- An idempotent map is equal to its positive iterates. -/
theorem iterate_of_idempotent {α : Type} {h : α → α} (hh : ∀ x, h (h x) = h x) :
    ∀ m : ℕ, 1 ≤ m → ∀ x, h^[m] x = h x := by
  intro m hm x
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; rfl
    · rw [Function.iterate_succ_apply', ih h0, hh]

/-- A map idempotent on an invariant set agrees there with its positive iterates. -/
theorem iterate_of_idempotent_on {α : Type} (h : α → α) (p : α → Prop)
    (hp : ∀ x, p x → p (h x)) (hidem : ∀ x, p x → h (h x) = h x) :
    ∀ m : ℕ, 1 ≤ m → ∀ x, p x → h^[m] x = h x := by
  intro m hm x hx
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; rfl
    · rw [Function.iterate_succ_apply', ih h0, hidem x hx]

namespace MorphicPresentation

variable (P : MorphicPresentation)

/-! ### Polynomial letters of a power -/

theorem letterIter_eq_iterS (k : ℕ) (a : P.Letter) : P.letterIter k a = iterS P.subst k a := rfl

theorem pow_tileLength (e : ℕ) (he : 1 ≤ e) (k : ℕ) (a : P.Letter) :
    (P.pow e he).tileLength k a = P.tileLength (e * k) a := by
  unfold tileLength; rw [pow_tile]

variable {P}

theorem length_letterIter_mono (h : P.Nonerasing) (a : P.Letter) {l l' : ℕ} (hl : l ≤ l') :
    (P.letterIter l a).length ≤ (P.letterIter l' a).length := by
  induction l' with
  | zero => rw [Nat.le_zero.mp hl]
  | succ l' ih =>
    rcases Nat.lt_or_ge l (l' + 1) with h1 | h1
    · refine (ih (by omega)).trans ?_
      rw [letterIter_succ', List.length_flatMap]
      calc (P.letterIter l' a).length = ((P.letterIter l' a).map fun _ => 1).sum := by simp
        _ ≤ ((P.letterIter l' a).map fun c => (P.subst c).length).sum := by
          refine List.sum_le_sum fun c _ => ?_
          exact List.length_pos_iff.mpr (h.1 c)
    · rw [show l = l' + 1 by omega]

/-- The maximal output length. -/
def maxOut (P : MorphicPresentation) : ℕ := Finset.univ.sup fun c => (P.out c).length

theorem length_out_le_maxOut (c : P.Letter) : (P.out c).length ≤ P.maxOut :=
  Finset.le_sup (f := fun c => (P.out c).length) (Finset.mem_univ c)

theorem tileLength_le_maxOut (k : ℕ) (a : P.Letter) :
    P.tileLength k a ≤ P.maxOut * (P.letterIter k a).length := by
  unfold tileLength tile
  rw [List.length_flatMap]
  calc ((P.letterIter k a).map fun c => (P.out c).length).sum
      ≤ ((P.letterIter k a).map fun _ => P.maxOut).sum :=
        List.sum_le_sum fun c _ => length_out_le_maxOut c
    _ = P.maxOut * (P.letterIter k a).length := by simp [mul_comm]

theorem length_letterIter_le_tileLength (h : P.Nonerasing) (k : ℕ) (a : P.Letter) :
    (P.letterIter k a).length ≤ P.tileLength k a := by
  unfold tileLength tile
  rw [List.length_flatMap]
  calc (P.letterIter k a).length = ((P.letterIter k a).map fun _ => 1).sum := by simp
    _ ≤ _ := List.sum_le_sum fun c _ => List.length_pos_iff.mpr (h.2 c)

/-- Tile lengths are monotone up to the factor `max |π(c)|`. -/
theorem tileLength_le_of_le (h : P.Nonerasing) (a : P.Letter) {l l' : ℕ} (hl : l ≤ l') :
    P.tileLength l a ≤ P.maxOut * P.tileLength l' a :=
  (tileLength_le_maxOut l a).trans (Nat.mul_le_mul_left _
    ((length_letterIter_mono h a hl).trans (length_letterIter_le_tileLength h l' a)))

theorem IsPolyLetter.nonneg_const {a : P.Letter} {C : ℝ} {d : ℕ}
    (hC : ∀ k, (P.tileLength k a : ℝ) ≤ C * ((k : ℝ) + 1) ^ d) : 0 ≤ C := by
  have := hC 0
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at this
  exact le_trans (Nat.cast_nonneg _) this

/-- Polynomial letters are the same for a nonerasing presentation and its powers. -/
theorem isPolyLetter_pow_iff (h : P.Nonerasing) (e : ℕ) (he : 1 ≤ e) (a : P.Letter) :
    (P.pow e he).IsPolyLetter a ↔ P.IsPolyLetter a := by
  constructor
  · rintro ⟨C, d, hC⟩
    have hC0 := IsPolyLetter.nonneg_const hC
    refine ⟨P.maxOut * C, d, fun k => ?_⟩
    have h1 := tileLength_le_of_le h a (show k ≤ e * k by nlinarith)
    have h2 := hC k
    rw [pow_tileLength] at h2
    calc (P.tileLength k a : ℝ) ≤ P.maxOut * (P.tileLength (e * k) a : ℝ) := by
          exact_mod_cast h1
      _ ≤ P.maxOut * (C * ((k : ℝ) + 1) ^ d) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = P.maxOut * C * ((k : ℝ) + 1) ^ d := by ring
  · rintro ⟨C, d, hC⟩
    have hC0 := IsPolyLetter.nonneg_const hC
    refine ⟨C * (e : ℝ) ^ d, d, fun k => ?_⟩
    rw [pow_tileLength]
    have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
    calc (P.tileLength (e * k) a : ℝ) ≤ C * (((e * k : ℕ) : ℝ) + 1) ^ d := hC _
      _ ≤ C * ((e : ℝ) * ((k : ℝ) + 1)) ^ d := by
          gcongr
          push_cast
          nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      _ = C * (e : ℝ) ^ d * ((k : ℝ) + 1) ^ d := by rw [mul_pow]; ring

theorem pow_isPolyLetter_eq (h : P.Nonerasing) (e : ℕ) (he : 1 ≤ e) :
    (fun a => ¬ (P.pow e he).IsPolyLetter a) = fun a => ¬ P.IsPolyLetter a := by
  funext a
  rw [isPolyLetter_pow_iff h e he a]

/-! ### Clipping the output values -/

/-- Clipping to the closed unit disc: the identity there, `0` outside. -/
def clipUnit (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then z else 0

theorem norm_clipUnit_le (z : ℂ) : ‖clipUnit z‖ ≤ 1 := by
  unfold clipUnit; split_ifs with h
  · exact h
  · simp

variable (P)

/-- The presentation with output values clipped to the unit disc. -/
def clip : MorphicPresentation where
  Letter := P.Letter
  subst := P.subst
  out := fun a => (P.out a).map clipUnit
  start := P.start
  tail := P.tail
  subst_start := P.subst_start
  unbounded := by
    have : ∀ k : ℕ, (((substWord P.subst)^[k] [P.start]).flatMap
        fun a => (P.out a).map clipUnit).length =
        (((substWord P.subst)^[k] [P.start]).flatMap P.out).length := by
      intro k; simp [List.length_flatMap]
    simp_rw [this]
    exact P.unbounded

theorem clip_outWord (k : ℕ) : P.clip.outWord k = (P.outWord k).map clipUnit := by
  show ((substWord P.subst)^[k] [P.start]).flatMap (fun a => (P.out a).map clipUnit) = _
  rw [outWord, iter, List.map_flatMap]

theorem clip_word (hw : ∀ n, ‖P.word n‖ ≤ 1) : P.clip.word = P.word := by
  funext n
  obtain ⟨k, hk⟩ := P.exists_outWord_length_gt n
  have hk' : n < (P.clip.outWord k).length := by rw [clip_outWord, List.length_map]; exact hk
  rw [P.clip.word_eq_getD hk', P.word_eq_getD hk, clip_outWord,
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk),
    List.getD_eq_getElem _ _ hk, List.getElem_map]
  have := hw n
  rw [P.word_eq_getD hk, List.getD_eq_getElem _ _ hk] at this
  unfold clipUnit
  simp [this]

variable {P}

theorem clip_nonerasing (h : P.Nonerasing) : P.clip.Nonerasing :=
  ⟨h.1, fun a => by
    show (P.out a).map clipUnit ≠ []
    simpa using h.2 a⟩

theorem clip_oneBounded : P.clip.OneBounded := fun a z hz => by
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz
  exact norm_clipUnit_le w

/-! ### First and last exponential children -/

variable (P)

/-- The first exponential child of `a`. -/
def firstExp (a : P.Letter) : P.Letter := firstE P.subst (fun x => ¬ P.IsPolyLetter x) a

/-- The last exponential child of `a`. -/
def lastExp (a : P.Letter) : P.Letter := lastE P.subst (fun x => ¬ P.IsPolyLetter x) a

variable {P}

theorem exp_hE : ∀ a, ¬ P.IsPolyLetter a → ∃ c ∈ P.subst a, ¬ P.IsPolyLetter c :=
  fun _ ha => exists_exp_child ha

theorem exp_hN : ∀ a, ¬ ¬ P.IsPolyLetter a → ∀ c ∈ P.subst a, ¬ ¬ P.IsPolyLetter c :=
  fun _ ha c hc => not_not.mpr ((not_not.mp ha).of_mem hc)

theorem firstExp_spec {a : P.Letter} (ha : ¬ P.IsPolyLetter a) :
    ¬ P.IsPolyLetter (P.firstExp a) ∧ ∃ u u', P.subst a = u ++ P.firstExp a :: u' ∧
      ∀ y ∈ u, P.IsPolyLetter y := by
  obtain ⟨h1, u, u', h2, h3⟩ := firstE_spec exp_hE ha
  exact ⟨h1, u, u', h2, fun y hy => not_not.mp (h3 y hy)⟩

theorem lastExp_spec {a : P.Letter} (ha : ¬ P.IsPolyLetter a) :
    ¬ P.IsPolyLetter (P.lastExp a) ∧ ∃ u u', P.subst a = u ++ P.lastExp a :: u' ∧
      ∀ y ∈ u', P.IsPolyLetter y := by
  obtain ⟨h1, u, u', h2, h3⟩ := lastE_spec exp_hE ha
  exact ⟨h1, u, u', h2, fun y hy => not_not.mp (h3 y hy)⟩

theorem pow_firstExp (h : P.Nonerasing) (e : ℕ) (he : 1 ≤ e) {a : P.Letter}
    (ha : ¬ P.IsPolyLetter a) : (P.pow e he).firstExp a = P.firstExp^[e] a := by
  unfold firstExp
  rw [pow_isPolyLetter_eq h e he]
  exact firstE_iterate exp_hE exp_hN e ha

theorem pow_lastExp (h : P.Nonerasing) (e : ℕ) (he : 1 ≤ e) {a : P.Letter}
    (ha : ¬ P.IsPolyLetter a) : (P.pow e he).lastExp a = P.lastExp^[e] a := by
  unfold lastExp
  rw [pow_isPolyLetter_eq h e he]
  exact lastE_iterate exp_hE exp_hN e ha

end MorphicPresentation

/-! ### Growth ratios from the growth types -/

theorem ratio_of_growth {L : ℕ → ℝ} (hL : ∀ j, 0 < L j) {lam c : ℝ} {d : ℕ} (hlam : 1 < lam)
    (hc : 0 < c) (h : Tendsto (fun j : ℕ => L j / (c * (j : ℝ) ^ d * lam ^ j)) atTop (𝓝 1)) :
    ∃ ρ : ℝ, 1 < ρ ∧ ∃ l0 : ℕ, ∀ l, l0 ≤ l → ρ * L l ≤ L (l + 1) := by
  set x : ℕ → ℝ := fun j => L j / (c * (j : ℝ) ^ d * lam ^ j) with hx
  have h1 : Tendsto (fun j => x (j + 1)) atTop (𝓝 1) := h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun j : ℕ => (1 + 1 / (j : ℝ)) ^ d) atTop (𝓝 1) := by
    have : Tendsto (fun j : ℕ => 1 + 1 / (j : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    simpa using this.pow d
  have h3 : Tendsto (fun j => x (j + 1) / x j * (1 + 1 / (j : ℝ)) ^ d * lam) atTop
      (𝓝 (1 / 1 * 1 * lam)) := ((h1.div h one_ne_zero).mul h2).mul tendsto_const_nhds
  rw [div_one, one_mul, one_mul] at h3
  have hρ : (1 + lam) / 2 < lam := by linarith
  obtain ⟨l0, hl0⟩ := eventually_atTop.mp (h3.eventually (lt_mem_nhds hρ))
  refine ⟨(1 + lam) / 2, by linarith, l0 + 1, fun l hl => ?_⟩
  have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have key := hl0 l (by omega)
  have hlam0 : 0 < lam := by linarith
  have hid : x (l + 1) / x l * (1 + 1 / (l : ℝ)) ^ d * lam = L (l + 1) / L l := by
    simp only [hx]
    have hL0 := (hL l).ne'
    have hL1 := (hL (l + 1)).ne'
    have hl' : (l : ℝ) ≠ 0 := hlpos.ne'
    have hl1' : (l : ℝ) + 1 ≠ 0 := by positivity
    have hlam' : lam ≠ 0 := hlam0.ne'
    have hc' : c ≠ 0 := hc.ne'
    have e1 : (1 + 1 / (l : ℝ)) = ((l : ℝ) + 1) / l := by field_simp
    rw [e1]
    push_cast
    rw [div_pow, pow_succ]
    field_simp
  rw [hid, lt_div_iff₀ (hL l)] at key
  exact key.le

theorem poly_of_growth {L : ℕ → ℝ} {c : ℝ} {d : ℕ} (hc : 0 < c)
    (h : Tendsto (fun j : ℕ => L j / (c * (j : ℝ) ^ d * (1 : ℝ) ^ j)) atTop (𝓝 1)) :
    ∃ C : ℝ, ∀ k : ℕ, L k ≤ C * ((k : ℝ) + 1) ^ d := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)))
  set M : ℝ := ∑ j ∈ Finset.range (J + 1), |L j| with hM
  refine ⟨2 * c + M, fun k => ?_⟩
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  rcases Nat.lt_or_ge J (k + 1) with hk | hk
  · have hkJ : J ≤ k := by omega
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      have : J = 0 := by omega
      subst this
      have hle : L 0 ≤ M := by
        rw [hM]; simp only [zero_add, Finset.range_one, Finset.sum_singleton]; exact le_abs_self _
      nlinarith
    · have hpos : 0 < c * (k : ℝ) ^ d * (1 : ℝ) ^ k := by
        have : (0 : ℝ) < k := by exact_mod_cast hk0
        positivity
      have := hJ k hkJ
      rw [div_lt_iff₀ hpos, one_pow, mul_one] at this
      have hkd : (k : ℝ) ^ d ≤ ((k : ℝ) + 1) ^ d := by
        gcongr; linarith
      nlinarith [mul_le_mul_of_nonneg_left hkd hc.le]
  · have hle : L k ≤ M := by
      rw [hM]
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |L j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega)))
    have : 0 ≤ 2 * c * ((k : ℝ) + 1) ^ d := by positivity
    nlinarith

namespace MorphicPresentation

variable {P : MorphicPresentation}

/-- Uniform growth ratio of the exponential letters, from the growth types. -/
theorem exists_uniform_ratio (hG : WordGrowthType) (h : P.Nonerasing) (hcl : P.OccurrenceClosed) :
    ∃ ρ : ℝ, 1 < ρ ∧ ∃ l0 : ℕ, ∀ a, ¬ P.IsPolyLetter a → ∀ l, l0 ≤ l →
      ρ * P.tileLength l a ≤ P.tileLength (l + 1) a := by
  have hpos : ∀ a j, (0 : ℝ) < P.tileLength j a := fun a j => by
    have := length_letterIter_le_tileLength h j a
    have h1 : 0 < (P.letterIter j a).length :=
      List.length_pos_iff.mpr (P.iterate_substWord_ne_nil h.1 j (List.cons_ne_nil a []))
    exact_mod_cast (show 0 < P.tileLength j a by omega)
  have h' : ∀ a, ∃ ρ : ℝ, 1 < ρ ∧ ∃ l0 : ℕ, ¬ P.IsPolyLetter a → ∀ l, l0 ≤ l →
      ρ * P.tileLength l a ≤ P.tileLength (l + 1) a := by
    intro a
    by_cases ha : P.IsPolyLetter a
    · exact ⟨2, by norm_num, 0, fun h => absurd ha h⟩
    obtain ⟨lam, hlam, d, c, hc, hlim⟩ := hG P h hcl a
    rcases eq_or_lt_of_le hlam with hl1 | hl1
    · exfalso; apply ha
      subst hl1
      obtain ⟨C, hC⟩ := poly_of_growth (L := fun j => (P.tileLength j a : ℝ)) hc hlim
      exact ⟨C, d, hC⟩
    · obtain ⟨ρ, hρ, l0, hl0⟩ := ratio_of_growth (L := fun j => (P.tileLength j a : ℝ))
        (hpos a) hl1 hc hlim
      exact ⟨ρ, hρ, l0, fun _ => hl0⟩
  choose ρ hρ l0 hl0 using h'
  refine ⟨Finset.univ.inf' ⟨P.start, Finset.mem_univ _⟩ ρ,
    (Finset.lt_inf'_iff _).mpr fun a _ => hρ a, Finset.univ.sup l0, fun a ha l hl => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ a))
    (Nat.cast_nonneg _)) (hl0 a ha l (le_trans (Finset.le_sup (Finset.mem_univ a)) hl))

end MorphicPresentation

/-! ### The normalized presentation -/

/-- A presentation normalized for `d:log-factors`: nonerasing, occurrence-closed (positive
recurrent diagonal blocks), one-bounded, with a uniform growth ratio `ρ > 1` of the exponential
letters from level `l0` on, and idempotent first and last exponential child maps. -/
structure LogGood (Q : MorphicPresentation) : Type where
  nonerasing : Q.Nonerasing
  closed : Q.OccurrenceClosed
  oneBounded : Q.OneBounded
  ρ : ℝ
  one_lt : 1 < ρ
  l0 : ℕ
  ratio : ∀ a, ¬ Q.IsPolyLetter a → ∀ l, l0 ≤ l →
    ρ * Q.tileLength l a ≤ Q.tileLength (l + 1) a
  first_idem : ∀ a, ¬ Q.IsPolyLetter a → Q.firstExp (Q.firstExp a) = Q.firstExp a
  last_idem : ∀ a, ¬ Q.IsPolyLetter a → Q.lastExp (Q.lastExp a) = Q.lastExp a

/-- Paper, proof of `d:log-factors`, first sentences: every one-bounded morphic word has a
normalized presentation. -/
theorem exists_logGood (hG : WordGrowthType) (P : MorphicPresentation)
    (hw : ∀ n, ‖P.word n‖ ≤ 1) : ∃ Q : MorphicPresentation, Q.word = P.word ∧ Nonempty (LogGood Q) := by
  obtain ⟨P1, hne1, hw1⟩ := P.exists_nonerasing
  set P2 := P1.clip with hP2
  have hne2 : P2.Nonerasing := MorphicPresentation.clip_nonerasing hne1
  have hw2 : P2.word = P.word := by
    rw [hP2, MorphicPresentation.clip_word P1 (fun n => by rw [hw1]; exact hw n), hw1]
  obtain ⟨n1, hn1, hf1⟩ := exists_iterate_idempotent P2.firstExp
  obtain ⟨n2, hn2, hg1⟩ := exists_iterate_idempotent P2.lastExp
  have hn : 1 ≤ n1 * n2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set S := P2.pow (n1 * n2) hn with hS
  have hneS : S.Nonerasing := P2.pow_nonerasing hne2 _ hn
  obtain ⟨k, hk, hcl⟩ := S.exists_pow_occurrenceClosed
  set Q := S.pow k hk with hQ
  have hneQ : Q.Nonerasing := S.pow_nonerasing hneS k hk
  obtain ⟨ρ, hρ, l0, hl0⟩ := MorphicPresentation.exists_uniform_ratio hG hneQ hcl
  -- idempotent maps
  set F := P2.firstExp^[n1] with hF
  set G := P2.lastExp^[n2] with hG'
  have hFi : ∀ x, F (F x) = F x := hf1
  have hGi : ∀ x, G (G x) = G x := hg1
  have hpolyQ : ∀ a, Q.IsPolyLetter a ↔ P2.IsPolyLetter a := fun a =>
    (MorphicPresentation.isPolyLetter_pow_iff hneS k hk a).trans
      (MorphicPresentation.isPolyLetter_pow_iff hne2 _ hn a)
  have hSpoly : ∀ a, S.IsPolyLetter a ↔ P2.IsPolyLetter a := fun a =>
    MorphicPresentation.isPolyLetter_pow_iff hne2 _ hn a
  have hfQ : ∀ a : P2.Letter, ¬ P2.IsPolyLetter a → Q.firstExp a = F a := by
    intro a ha2
    have haS : ¬ S.IsPolyLetter a := fun h => ha2 ((hSpoly a).mp h)
    have e1 : Q.firstExp a = S.firstExp^[k] a := MorphicPresentation.pow_firstExp hneS k hk haS
    rw [e1]
    have hSF : ∀ x, ¬ P2.IsPolyLetter x → S.firstExp x = F x := by
      intro x hx
      have e2 : S.firstExp x = P2.firstExp^[n1 * n2] x :=
        MorphicPresentation.pow_firstExp hne2 _ hn hx
      rw [e2, Function.iterate_mul]
      exact iterate_of_idempotent hFi n2 hn2 x
    have hSexp : ∀ x, ¬ S.IsPolyLetter x → ¬ S.IsPolyLetter (S.firstExp x) := fun x hx =>
      (MorphicPresentation.firstExp_spec hx).1
    have this := iterate_of_idempotent_on S.firstExp (fun x => ¬ S.IsPolyLetter x) hSexp
      (fun x hx => by
        have hx2 : ¬ P2.IsPolyLetter x := fun h => hx ((hSpoly x).mpr h)
        have hy := hSexp x hx
        rw [hSF _ (fun h => hy ((hSpoly _).mpr h)), hSF x hx2]
        exact hFi x)
    rw [this k hk a haS, hSF a ha2]
  have hgQ : ∀ a : P2.Letter, ¬ P2.IsPolyLetter a → Q.lastExp a = G a := by
    intro a ha2
    have haS : ¬ S.IsPolyLetter a := fun h => ha2 ((hSpoly a).mp h)
    have e1 : Q.lastExp a = S.lastExp^[k] a := MorphicPresentation.pow_lastExp hneS k hk haS
    rw [e1]
    have hSG : ∀ x, ¬ P2.IsPolyLetter x → S.lastExp x = G x := by
      intro x hx
      have e2 : S.lastExp x = P2.lastExp^[n1 * n2] x :=
        MorphicPresentation.pow_lastExp hne2 _ hn hx
      rw [e2, mul_comm, Function.iterate_mul]
      exact iterate_of_idempotent hGi n1 hn1 x
    have hSexp : ∀ x, ¬ S.IsPolyLetter x → ¬ S.IsPolyLetter (S.lastExp x) := fun x hx =>
      (MorphicPresentation.lastExp_spec hx).1
    have this := iterate_of_idempotent_on S.lastExp (fun x => ¬ S.IsPolyLetter x) hSexp
      (fun x hx => by
        have hx2 : ¬ P2.IsPolyLetter x := fun h => hx ((hSpoly x).mpr h)
        have hy := hSexp x hx
        rw [hSG _ (fun h => hy ((hSpoly _).mpr h)), hSG x hx2]
        exact hGi x)
    rw [this k hk a haS, hSG a ha2]
  refine ⟨Q, ?_, ⟨{
    nonerasing := hneQ
    closed := hcl
    oneBounded := fun a z hz => MorphicPresentation.clip_oneBounded (P := P1) a z hz
    ρ := ρ
    one_lt := hρ
    l0 := l0
    ratio := hl0
    first_idem := fun a ha => by
      have h1 := (MorphicPresentation.firstExp_spec ha).1
      have ha' : ¬ P2.IsPolyLetter a := fun h => ha ((hpolyQ a).mpr h)
      have h1' : ¬ P2.IsPolyLetter (Q.firstExp a) := fun h => h1 ((hpolyQ _).mpr h)
      rw [hfQ _ h1', hfQ a ha']
      exact hFi a
    last_idem := fun a ha => by
      have h1 := (MorphicPresentation.lastExp_spec ha).1
      have ha' : ¬ P2.IsPolyLetter a := fun h => ha ((hpolyQ a).mpr h)
      have h1' : ¬ P2.IsPolyLetter (Q.lastExp a) := fun h => h1 ((hpolyQ _).mpr h)
      rw [hgQ _ h1', hgQ a ha']
      exact hGi a }⟩⟩
  exact ((S.pow_word k hk).trans (P2.pow_word _ hn)).trans hw2


end

end GelfondSarnak.Morphic
