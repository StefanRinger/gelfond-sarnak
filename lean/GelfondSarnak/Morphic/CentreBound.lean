import GelfondSarnak.Morphic.TileFrequenciesProof
import GelfondSarnak.Morphic.ReturnSpace

/-!
# Interior occurrences of active tiles (d:centre-bound)

Paper, Lemma d:tile-centres, first assertion: "Let `E_{m,γ}` be the event that the origin
lies in an occurrence of a complete active `m`-tile with at least `⌊γΛ^m⌋` slots on either
side. Then `limsup_m ν(X \ E_{m,γ}) ≤ 2γ/c₋`. The covering argument just given loses at most
`2⌊γΛ^m⌋` extra positions per tile. The event is a finite union of cylinder events and asks
only for an occurrence of a tile."

On the one-sided system the origin is replaced by a reference position `N` at least the
length of every active `m`-tile (`centreEvent`, with `N = ∑_{a active} L_m(a)`, `tileMax`): the
event asks for an occurrence of an active `m`-tile inside the window `[0, 2N]` around the position
`N` with at least `g` positions of the tile on either side of `N`. For an invariant measure this
does not depend on the choice of `N ≥ L_m` (the two-sided event pulled back by `T^N`).

* `exists_tile_lower`: (d:tile-growth), lower bound `c₋ Λ^m ≤ L_m(a)` for active `a`, from the
  Perron vector of the component;
* `card_not_goodPos_flatMap`, `windowCount_not_centre_le`: the counting part (each active tile
  loses at most `2g` positions, passive tiles and the two ends lose their length);
* `measure_not_centre_le`: the covering bound
  `ν(X \ E) ≤ (2g + 2l)/L_min + ν(A_l)`;
* `centre_bound`: (d:centre-bound).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-! ### Growth of active tiles -/

/-- (d:tile-growth), lower bound with the Perron vector: `Λ^m r_b / R ≤ L_m(b)` for every letter
`b`, where `R = 1 + ∑ |r|`. -/
theorem perron_tile_lower (hne : D.Nonerasing) {a₀ : D.Letter} {Λ : ℝ}
    (r : D.Letter → ℝ) (hrN : ∀ c, ¬ D.Active a₀ c → r c = 0)
    (heig : ∀ b, D.Active a₀ b → ∑ c, (D.incidence b c : ℝ) * r c = Λ * r b) (m : ℕ)
    (b : D.Letter) : Λ ^ m * r b / (1 + ∑ c, |r c|) ≤ (D.tile m b).length := by
  set R := 1 + ∑ c, |r c| with hR
  have hRpos : 0 < R := by positivity
  have hrR : ∀ c, r c ≤ R := fun c => by
    have h1 : |r c| ≤ ∑ c, |r c| := Finset.single_le_sum (f := fun c => |r c|)
      (fun c _ => abs_nonneg (r c)) (Finset.mem_univ c)
    have h2 := le_abs_self (r c)
    linarith
  induction m generalizing b with
  | zero =>
    rw [pow_zero, one_mul, div_le_iff₀ hRpos]
    have h1 : (1 : ℝ) ≤ (D.tile 0 b).length := by
      rw [tile_zero]
      exact_mod_cast List.length_pos_of_ne_nil (hne.2 b)
    nlinarith [hrR b]
  | succ m ih =>
    by_cases hb : D.Active a₀ b
    · have hlen : ((D.tile (m + 1) b).length : ℝ) =
          ∑ c, (D.incidence b c : ℝ) * (D.tile m c).length := by
        have h := congrFun (D.tileLen_succ m) b
        simp only [tileLen, Matrix.mulVec, dotProduct] at h
        have h' : (((D.tile (m + 1) b).length : ℤ) : ℝ) =
            ((∑ c, D.incidence b c * ((D.tile m c).length : ℤ) : ℤ) : ℝ) := by rw [h]
        push_cast at h'
        exact h'
      have hinc : ∀ c, (0 : ℝ) ≤ (D.incidence b c : ℝ) := fun c => by
        simp only [incidence]
        push_cast
        positivity
      rw [hlen, show Λ ^ (m + 1) * r b / R = Λ ^ m / R * (Λ * r b) by ring, ← heig b hb,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      calc Λ ^ m / R * ((D.incidence b c : ℝ) * r c)
          = (D.incidence b c : ℝ) * (Λ ^ m * r c / R) := by ring
        _ ≤ (D.incidence b c : ℝ) * (D.tile m c).length :=
            mul_le_mul_of_nonneg_left (ih c) (hinc c)
    · rw [hrN b hb, mul_zero, zero_div]
      positivity

/-- Paper, (d:tile-growth), lower bound: `c₋ Λ^m ≤ L_m(a)` for every active `a`. -/
theorem exists_tile_lower (hne : D.Nonerasing) {a₀ : D.Letter} {Λ : ℝ}
    (hΛ : D.ComponentPerron a₀ Λ) :
    ∃ cm : ℝ, 0 < cm ∧ ∀ m c, D.Active a₀ c → cm * Λ ^ m ≤ (D.tile m c).length := by
  classical
  obtain ⟨hΛ1, r, hrA, hrN, heig⟩ := hΛ
  set R := 1 + ∑ c, |r c| with hR
  have hRpos : 0 < R := by positivity
  let f : D.Letter → ℝ := fun c => if D.Active a₀ c then r c / R else 1
  have hf : ∀ c, 0 < f c := fun c => by
    simp only [f]
    split_ifs with h
    · exact div_pos (hrA c h) hRpos
    · exact one_pos
  obtain ⟨c₀, -, hc₀⟩ := Finset.exists_min_image Finset.univ f ⟨a₀, Finset.mem_univ a₀⟩
  refine ⟨f c₀, hf c₀, fun m c hc => ?_⟩
  have h1 : f c₀ ≤ r c / R := by
    have := hc₀ c (Finset.mem_univ c)
    simpa [f, hc] using this
  have hΛm : 0 ≤ Λ ^ m := pow_nonneg (by linarith) m
  calc f c₀ * Λ ^ m ≤ r c / R * Λ ^ m := mul_le_mul_of_nonneg_right h1 hΛm
    _ = Λ ^ m * r c / R := by ring
    _ ≤ _ := D.perron_tile_lower hne r hrN heig m c

/-! ### Centred positions -/

open Classical in
/-- A bound for the lengths of the active `m`-tiles (of order `Λ^m`). -/
def tileMax (a₀ : D.Letter) (m : ℕ) : ℕ :=
  ∑ c ∈ Finset.univ.filter (D.Active a₀), (D.tile m c).length

theorem length_tile_le_tileMax (a₀ : D.Letter) (m : ℕ) (c : D.Letter) (hc : D.Active a₀ c) :
    (D.tile m c).length ≤ D.tileMax a₀ m := by
  classical
  exact Finset.single_le_sum (f := fun c => (D.tile m c).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)

/-- The position `p` of the list `s` lies in an occurrence of an active `m`-tile with at least
`g` positions of the tile on either side. -/
def GoodPos (a₀ : D.Letter) (m g : ℕ) (s : List ℂ) (p : ℕ) : Prop :=
  ∃ c, D.Active a₀ c ∧ ∃ t, t + g ≤ p ∧ p + g < t + (D.tile m c).length ∧
    ∀ i < (D.tile m c).length, s.getD (t + i) 0 = (D.tile m c).getD i 0

/-- The value of a window at a natural index (zero outside the window). -/
def winAt {K : ℕ} (v : Fin K → ℂ) (j : ℕ) : ℂ := if h : j < K then v ⟨j, h⟩ else 0

/-- The window `[0, 2N]` contains an occurrence of an active `m`-tile with at least `g`
positions of the tile on either side of the position `N`. -/
def centrePred (a₀ : D.Letter) (m g N : ℕ) (v : Fin (2 * N + 1) → ℂ) : Prop :=
  ∃ c, D.Active a₀ c ∧ ∃ s, s + g ≤ N ∧ N + g < s + (D.tile m c).length ∧
    s + (D.tile m c).length ≤ 2 * N + 1 ∧
    ∀ i < (D.tile m c).length, winAt v (s + i) = (D.tile m c).getD i 0

/-- Paper, Lemma d:tile-centres: the event `E_{m,γ}` with margin `g = ⌊γΛ^m⌋`, at the
reference position `N` (one-sided form of "the origin lies in an occurrence of a complete
active `m`-tile with at least `g` slots on either side"). -/
def centreEvent (a₀ : D.Letter) (m g N : ℕ) : Set D.OrbitClosure :=
  D.windowEvent (2 * N + 1) (D.centrePred a₀ m g N)

theorem mem_centreEvent {a₀ : D.Letter} {m g N : ℕ} {x : D.OrbitClosure} :
    x ∈ D.centreEvent a₀ m g N ↔ ∃ c, D.Active a₀ c ∧ ∃ s, s + g ≤ N ∧
      N + g < s + (D.tile m c).length ∧ s + (D.tile m c).length ≤ 2 * N + 1 ∧
      ∀ i < (D.tile m c).length, x.1 (s + i) = (D.tile m c).getD i 0 := by
  simp only [centreEvent, windowEvent, Set.mem_ofPred_eq, centrePred]
  refine exists_congr fun c => and_congr_right fun _ => exists_congr fun s => ?_
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hsL, h⟩
    refine ⟨hsL, fun i hi => ?_⟩
    have := h i hi
    simp only [winAt, show s + i < 2 * N + 1 by omega, ↓reduceDIte] at this
    exact this
  · rintro ⟨hsL, h⟩
    refine ⟨hsL, fun i hi => ?_⟩
    simp only [winAt, show s + i < 2 * N + 1 by omega, ↓reduceDIte]
    exact h i hi

theorem compl_centreEvent (a₀ : D.Letter) (m g N : ℕ) :
    (D.centreEvent a₀ m g N)ᶜ =
      D.windowEvent (2 * N + 1) fun v => ¬ D.centrePred a₀ m g N v := by
  ext x
  simp [centreEvent, windowEvent]

/-- A centred position at the middle of a window makes the window centred. -/
theorem centrePred_window (a₀ : D.Letter) (m g N : ℕ)
    (hN : ∀ c, D.Active a₀ c → (D.tile m c).length ≤ N)
    (s : List ℂ) (i₀ : ℕ) (h : D.GoodPos a₀ m g s (i₀ + N)) :
    D.centrePred a₀ m g N (window (2 * N + 1) s i₀) := by
  obtain ⟨c, hc, t, ht1, ht2, ht3⟩ := h
  have hL := hN c hc
  refine ⟨c, hc, t - i₀, by omega, by omega, by omega, fun i hi => ?_⟩
  simp only [winAt, show t - i₀ + i < 2 * N + 1 by omega, ↓reduceDIte, window]
  rw [show i₀ + (t - i₀ + i) = t + i by omega]
  exact ht3 i hi

open Classical in
/-- The windows that are not centred are at most the positions that are not centred. -/
theorem windowCount_not_centre_le (a₀ : D.Letter) (m g N : ℕ)
    (hN : ∀ c, D.Active a₀ c → (D.tile m c).length ≤ N) (s : List ℂ) :
    windowCount (2 * N + 1) (fun v => ¬ D.centrePred a₀ m g N v) s ≤
      ((Finset.range s.length).filter fun p => ¬ D.GoodPos a₀ m g s p).card := by
  unfold windowCount
  refine Finset.card_le_card_of_injOn (fun i => i + N) ?_ ?_
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi ⊢
    refine ⟨by omega, fun hg => hi.2 (D.centrePred_window a₀ m g N hN s i hg)⟩
  · intro i _ j _ hij
    simp only at hij
    omega

theorem getD_append_middle (pre T post : List ℂ) {i : ℕ} (hi : i < T.length) :
    (pre ++ T ++ post).getD (pre.length + i) 0 = T.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

open Classical in
/-- Paper, proof of d:tile-centres, counting part: in a concatenation of `m`-tiles every
active tile loses at most `2g` positions, every other tile its length. -/
theorem card_not_goodPos_flatMap (a₀ : D.Letter) (m g : ℕ) (post : List ℂ) :
    ∀ (M : List D.Letter) (pre : List ℂ),
      ((Finset.Ico pre.length (pre.length + (M.flatMap (D.tile m)).length)).filter
        fun p => ¬ D.GoodPos a₀ m g (pre ++ M.flatMap (D.tile m) ++ post) p).card ≤
      (M.map fun c => if D.Active a₀ c then 2 * g else (D.tile m c).length).sum
  | [], pre => by simp
  | c :: M, pre => by
    set T := D.tile m c with hT
    have ih := card_not_goodPos_flatMap a₀ m g post M (pre ++ T)
    have hs : pre ++ (c :: M).flatMap (D.tile m) ++ post =
        (pre ++ T) ++ M.flatMap (D.tile m) ++ post := by
      simp [hT, List.append_assoc]
    have hlen : ((c :: M).flatMap (D.tile m)).length = T.length + (M.flatMap (D.tile m)).length := by
      simp [hT]
    rw [hs, hlen, List.map_cons, List.sum_cons]
    have hsplit : Finset.Ico pre.length (pre.length + (T.length + (M.flatMap (D.tile m)).length)) =
        Finset.Ico pre.length (pre.length + T.length) ∪
          Finset.Ico (pre ++ T).length ((pre ++ T).length + (M.flatMap (D.tile m)).length) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_Ico, List.length_append]
      omega
    rw [hsplit, Finset.filter_union]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ih)
    split_ifs with hc
    · -- the interior positions of an active tile are centred
      have hsub : (Finset.Ico pre.length (pre.length + T.length)).filter
          (fun p => ¬ D.GoodPos a₀ m g ((pre ++ T) ++ M.flatMap (D.tile m) ++ post) p) ⊆
          Finset.Ico pre.length (pre.length + g) ∪
            Finset.Ico (pre.length + T.length - g) (pre.length + T.length) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ico] at hp
        simp only [Finset.mem_union, Finset.mem_Ico]
        by_contra hno
        refine hp.2 ⟨c, hc, pre.length, by omega, by rw [← hT]; omega, fun i hi => ?_⟩
        rw [← hT] at hi ⊢
        have := getD_append_middle pre T (M.flatMap (D.tile m) ++ post) hi
        simpa [List.append_assoc] using this
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      simp only [Nat.card_Ico]
      omega
    · refine (Finset.card_filter_le _ _).trans ?_
      simp [← hT]

open Classical in
/-- The positions of a covered segment that are not centred. -/
theorem card_not_goodPos_le (a₀ : D.Letter) (m g : ℕ) (suf : List ℂ) (M : List D.Letter)
    (pre : List ℂ) :
    ((Finset.range (suf ++ M.flatMap (D.tile m) ++ pre).length).filter
        fun p => ¬ D.GoodPos a₀ m g (suf ++ M.flatMap (D.tile m) ++ pre) p).card ≤
      suf.length + pre.length +
        (M.map fun c => if D.Active a₀ c then 2 * g else (D.tile m c).length).sum := by
  set s := suf ++ M.flatMap (D.tile m) ++ pre with hs
  have hslen : s.length = suf.length + (M.flatMap (D.tile m)).length + pre.length := by
    simp only [hs, List.length_append]
  have hsplit : Finset.range s.length = (Finset.range suf.length ∪
      Finset.Ico suf.length (suf.length + (M.flatMap (D.tile m)).length)) ∪
        Finset.Ico (suf.length + (M.flatMap (D.tile m)).length) s.length := by
    ext p
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.filter_union, Finset.filter_union]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := (Finset.card_union_le
    ((Finset.range suf.length).filter fun p => ¬ D.GoodPos a₀ m g s p)
    ((Finset.Ico suf.length (suf.length + (M.flatMap (D.tile m)).length)).filter
      fun p => ¬ D.GoodPos a₀ m g s p))
  have h2 : ((Finset.range suf.length).filter fun p => ¬ D.GoodPos a₀ m g s p).card ≤
      suf.length := (Finset.card_filter_le _ _).trans (by simp)
  have h3 : ((Finset.Ico suf.length (suf.length + (M.flatMap (D.tile m)).length)).filter
      fun p => ¬ D.GoodPos a₀ m g s p).card ≤
      (M.map fun c => if D.Active a₀ c then 2 * g else (D.tile m c).length).sum :=
    D.card_not_goodPos_flatMap a₀ m g pre M suf
  have h4 : ((Finset.Ico (suf.length + (M.flatMap (D.tile m)).length) s.length).filter
      fun p => ¬ D.GoodPos a₀ m g s p).card ≤ pre.length :=
    (Finset.card_filter_le _ _).trans (by simp only [Nat.card_Ico]; omega)
  omega

theorem sum_ite_two (a₀ : D.Letter) (m g : ℕ) (M : List D.Letter) [DecidablePred (D.Active a₀)] :
    (M.map fun c => if D.Active a₀ c then 2 * g else (D.tile m c).length).sum =
      2 * g * M.countP (fun c => decide (D.Active a₀ c)) +
        (M.map fun c => if D.Active a₀ c then 0 else (D.tile m c).length).sum := by
  induction M with
  | nil => simp
  | cons c M ih =>
    by_cases h : D.Active a₀ c
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, h, decide_true, ite_true, ih]
      ring
    · simp only [List.map_cons, List.sum_cons, List.countP_cons, h, decide_false,
        Bool.false_eq_true, ite_false, ih]
      ring

open Classical in
/-- Paper, proof of d:tile-centres: the covering bound
`ν(X \ E) ≤ (2g + 2l)/L_min + ν(A_l)`. -/
theorem measure_not_centre_le (hD : D.Decorated) (μ : Measure D.OrbitClosure)
    [IsProbabilityMeasure μ] (hT : MeasurePreserving D.orbitShift μ μ) {a₀ : D.Letter}
    (hG : ∀ᵐ x ∂μ, ∀ i, x.1 i ∉ D.predSyms a₀) (m g l N : ℕ)
    (hN : ∀ c, D.Active a₀ c → (D.tile m c).length ≤ N) (Lmin : ℝ) (hLmin : 0 < Lmin)
    (hLc : ∀ c, D.Active a₀ c → Lmin ≤ (D.tile m c).length) :
    μ.real (D.centreEvent a₀ m g N)ᶜ ≤ (2 * g + 2 * l) / Lmin + μ.real (D.noActive a₀ l) := by
  rw [compl_centreEvent]
  set K := 2 * N + 1
  set Q : (Fin K → ℂ) → Prop := fun v => ¬ D.centrePred a₀ m g N v
  set b := (2 * g + 2 * l : ℝ) / Lmin
  set B := D.coverBound m
  set c : ℝ := 2 * B + 2 * l
  set S := fun v : Fin (2 * l + 1) → ℂ => ∀ i, v i ∉ D.activeSyms a₀
  refine le_of_linear_bound (c := c) K fun H hH => ?_
  have hpt : ∀ᵐ x ∂μ, (windowCount K Q (seg x.1 H) : ℝ) ≤
      b * H + windowCount (2 * l + 1) S (seg x.1 H) + c := by
    filter_upwards [hG] with x hx
    obtain ⟨suf, M, pre, hdec, hsuf, hpre, hM, -⟩ :=
      D.covering_decomp hD a₀ x.1 x.2 hx m H
    obtain ⟨-, -, h3, h4, -⟩ := D.covering_facts hD 1 le_rfl (fun _ => True) m l B suf M pre
      hsuf hpre hM
    have hw := D.windowCount_not_centre_le a₀ m g N hN (seg x.1 H)
    have hp := D.card_not_goodPos_le a₀ m g suf M pre
    rw [D.sum_ite_two a₀ m g M] at hp
    rw [← hdec] at hp h3 h4
    rw [seg_length] at h4
    set AL := (M.map fun c => if D.Active a₀ c then (D.tile m c).length else 0).sum
    set NL := (M.map fun c => if D.Active a₀ c then 0 else (D.tile m c).length).sum
    set nA := M.countP fun c => decide (D.Active a₀ c)
    set W := windowCount (2 * l + 1) S (seg x.1 H)
    have hnA : (nA : ℝ) * Lmin ≤ AL := by
      have key : ∀ (M' : List D.Letter), ((M'.countP fun c => decide (D.Active a₀ c) : ℕ) : ℝ) *
          Lmin ≤ ((M'.map fun c => if D.Active a₀ c then (D.tile m c).length else 0).sum : ℕ) := by
        intro M'
        induction M' with
        | nil => simp
        | cons c M' ih =>
          by_cases h : D.Active a₀ c
          · simp only [List.map_cons, List.sum_cons, List.countP_cons, h, decide_true, ite_true]
            push_cast
            have := hLc c h
            push_cast at ih
            linarith
          · simp only [List.map_cons, List.sum_cons, List.countP_cons, h, decide_false,
              Bool.false_eq_true, ite_false, add_zero, zero_add]
            exact ih
      exact key M
    have hAL : (AL : ℝ) ≤ H := by
      have : (AL : ℝ) + NL ≤ H := by exact_mod_cast h4
      have : (0 : ℝ) ≤ NL := Nat.cast_nonneg _
      linarith
    have hnA' : (2 * g + 2 * l : ℝ) * nA ≤ b * H := by
      simp only [b]
      rw [div_mul_eq_mul_div, le_div_iff₀ hLmin]
      have : (0 : ℝ) ≤ 2 * g + 2 * l := by positivity
      nlinarith
    have hw' : (windowCount K Q (seg x.1 H) : ℝ) ≤ suf.length + pre.length + 2 * g * nA + NL := by
      have := hw.trans hp
      have h' : ((windowCount K Q (seg x.1 H) : ℕ) : ℝ) ≤
          ((suf.length + pre.length + (2 * g * nA + NL) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      linarith
    have h3' : (NL : ℝ) ≤ W + 2 * l * nA + 2 * l := by exact_mod_cast h3
    have hsuf' : (suf.length : ℝ) ≤ B := by exact_mod_cast hsuf
    have hpre' : (pre.length : ℝ) ≤ B := by exact_mod_cast hpre
    simp only [c]
    nlinarith
  have hN' := D.integrable_windowCount_seg μ (2 * l + 1) S H
  have hg1 : Integrable (fun x : D.OrbitClosure =>
      b * H + (windowCount (2 * l + 1) S (seg x.1 H) : ℝ)) μ := (integrable_const _).add hN'
  have hg : Integrable (fun x : D.OrbitClosure =>
      b * H + (windowCount (2 * l + 1) S (seg x.1 H) : ℝ) + c) μ := hg1.add (integrable_const c)
  have hint := integral_mono_ae (D.integrable_windowCount_seg μ K Q H) hg hpt
  rw [D.integral_windowCount_seg μ hT, integral_add hg1 (integrable_const c),
    integral_add (integrable_const _) hN', D.integral_windowCount_seg μ hT] at hint
  simp only [integral_const, probReal_univ, one_smul] at hint
  have hA0 : 0 ≤ μ.real (D.windowEvent (2 * l + 1) S) := measureReal_nonneg
  have hcast : ((H + 1 - (2 * l + 1) : ℕ) : ℝ) ≤ H := by
    exact_mod_cast Nat.sub_le_of_le_add (by omega)
  have : ((H + 1 - (2 * l + 1) : ℕ) : ℝ) * μ.real (D.windowEvent (2 * l + 1) S) ≤
      H * μ.real (D.noActive a₀ l) := mul_le_mul_of_nonneg_right hcast hA0
  calc ((H + 1 - K : ℕ) : ℝ) * μ.real (D.windowEvent K Q)
      ≤ b * H + ((H + 1 - (2 * l + 1) : ℕ) : ℝ) * μ.real (D.windowEvent (2 * l + 1) S) + c := hint
    _ ≤ (b + μ.real (D.noActive a₀ l)) * H + c := by nlinarith

end MorphicPresentation

/-- Paper, Lemma d:tile-centres, (d:centre-bound): for an ergodic `ν` on the decorated
system and its dominant component (growing letter `a₀` of positive mass without strict
predecessors of positive mass, Perron value `Λ`), with `c₋` from (d:tile-growth),
`limsup_m ν(X \ E_{m,γ}) ≤ 2γ/c₋`, where `E_{m,γ}` asks for an occurrence of an active `m`-tile
with at least `⌊γΛ^m⌋` slots on either side of the reference position `∑_{a active} L_m(a)`. -/
theorem centre_bound (D : MorphicPresentation) (hD : D.Decorated) (ν : Measure D.OrbitClosure)
    [IsProbabilityMeasure ν] (hν : Ergodic D.orbitShift ν) (a₀ : D.Letter)
    (hmass : 0 < D.letterMass ν a₀) (hpred : ∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0)
    (Λ : ℝ) (hΛ : D.ComponentPerron a₀ Λ) :
    ∃ cm : ℝ, 0 < cm ∧ (∀ m c, D.Active a₀ c → cm * Λ ^ m ≤ (D.tile m c).length) ∧
      ∀ γ : ℝ, 0 < γ → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
        ν.real (D.centreEvent a₀ m ⌊γ * Λ ^ m⌋₊ (D.tileMax a₀ m))ᶜ ≤ 2 * γ / cm + ε := by
  obtain ⟨cm, hcm, hlow⟩ := D.exists_tile_lower hD.1 hΛ
  refine ⟨cm, hcm, hlow, fun γ hγ ε hε => ?_⟩
  have hT := hν.toMeasurePreserving
  have hG := D.ae_noPred ν hT a₀ hpred
  have ha₀ : D.Active a₀ a₀ := D.active_self_of_mass hD ν hT hG hmass
  have hΛ1 : 1 < Λ := hΛ.1
  -- choose `l` with `ν(A_l) < ε/2`
  obtain ⟨l, hl⟩ := ((D.tendsto_measure_noActive ν hν ha₀ hmass).eventually
    (gt_mem_nhds (half_pos hε))).exists
  -- then `m` with `2l/(c₋Λ^m) < ε/2`
  have hpow : Tendsto (fun m : ℕ => Λ ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hΛ1
  have hsmall : ∀ᶠ m : ℕ in atTop, 2 * l / (cm * Λ ^ m) < ε / 2 := by
    have : Tendsto (fun m : ℕ => 2 * (l : ℝ) / (cm * Λ ^ m)) atTop (𝓝 0) := by
      refine Tendsto.div_atTop tendsto_const_nhds ?_
      exact Tendsto.const_mul_atTop hcm hpow
    exact this.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hsmall] with m hm
  have hΛm : 0 < Λ ^ m := pow_pos (by linarith) m
  have hLmin : 0 < cm * Λ ^ m := mul_pos hcm hΛm
  have hb := D.measure_not_centre_le hD ν hT hG m ⌊γ * Λ ^ m⌋₊ l (D.tileMax a₀ m)
    (D.length_tile_le_tileMax a₀ m) (cm * Λ ^ m) hLmin (hlow m)
  have hfl : (⌊γ * Λ ^ m⌋₊ : ℝ) ≤ γ * Λ ^ m := Nat.floor_le (by positivity)
  have h1 : (2 * (⌊γ * Λ ^ m⌋₊ : ℝ) + 2 * (l : ℝ)) / (cm * Λ ^ m) ≤
      2 * γ / cm + 2 * l / (cm * Λ ^ m) := by
    rw [add_div]
    have : 2 * (⌊γ * Λ ^ m⌋₊ : ℝ) / (cm * Λ ^ m) ≤ 2 * γ / cm := by
      rw [div_le_div_iff₀ hLmin hcm]
      nlinarith
    linarith
  linarith

end

end GelfondSarnak.Morphic
