import GelfondSarnak.Morphic.OrdUniform

/-!
# Complete words of polynomial letters, and Lemma `d:ordered-lists`

Paper, Appendix E, Proposition `d:polynomial-phase`, first clause: "For every polynomial word
`v`, its complete `U_i(v)` has phase sum `o(L_i(v))` when `L_i(v)/s → ∞`." Proof of the paper:
"Induct on degree. Bounded words are immediate. For a recurrent letter of degree `d > 0`, each
side of full order `i^d` in (`d:polynomial-word-shape`) is an initial ordered list of lower-degree
words. Lemma `d:ordered-lists`, by induction, gives `o(i^d)` if `i^d/s → ∞`; smaller sides and the
central word cost `o(i^d)`. Transient letters and fixed words are finite concatenations and follow
by retaining their maximal-order pieces."

Here the induction runs over the reachable letters (`MorphicPresentation.reach`), as in
`polynomialFactorPhase_of`; the sides of a recurrent letter `σ(a) = u a w` are the initial ordered
lists `U_{i-1}(u) ⋯ U_0(u)` and `U_0(w) ⋯ U_{i-1}(w)` (`tile_add_eq_ordered`).

The assembly `orderedListPhase_of` proves `OrderedListPhase` (Lemma `d:ordered-lists`, third
alternative, with its hypothesis discharged).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

namespace MorphicPresentation

variable {Q : MorphicPresentation}

theorem tileW_singleton (i : ℕ) (c : Q.Letter) : Q.tileW i [c] = Q.tile i c := by
  simp [tileW]

theorem tileW_nil (i : ℕ) : Q.tileW i ([] : List Q.Letter) = [] := by simp [tileW]

theorem ordList_nil (dec : Bool) (b K : ℕ) : Q.ordList dec ([] : List Q.Letter) b K = [] := by
  simp [ordList, tileW_nil]

/-- Complete words of words: from the letters, retaining the long pieces. -/
theorem cwBound_word {δ : ℝ} (hob : Q.OneBounded) {v : List Q.Letter}
    (hv : ∀ c ∈ v, CWBound Q [c] δ) : CWBound Q v δ := by
  intro N t hNt η hη
  have hex : ∀ c : Q.Letter, ∃ R : ℝ, c ∈ v → ∀ᶠ j in atTop, ∀ i : ℕ,
      R * ((N j : ℝ) / |t j|) ≤ (Q.tile i c).length →
        PhaseBound (t j) δ (N j) (η / 2 * (Q.tile i c).length) (Q.tile i c) := by
    intro c
    by_cases hc : c ∈ v
    · obtain ⟨R, hR⟩ := hv c hc N t hNt (η / 2) (half_pos hη)
      refine ⟨R, fun _ => hR.mono fun j hj i hi => ?_⟩
      have := hj i (by rw [tileW_singleton]; exact hi)
      rwa [tileW_singleton] at this
    · exact ⟨0, fun h => absurd h hc⟩
  choose R hR using hex
  set Rs : ℝ := (v.map fun c => max (R c) 0).sum with hRs
  have hRs0 : 0 ≤ Rs := List.sum_nonneg fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx; exact le_max_right _ _
  refine ⟨2 * Rs / η, ?_⟩
  have hall : ∀ᶠ j in atTop, ∀ c ∈ v, ∀ i : ℕ,
      R c * ((N j : ℝ) / |t j|) ≤ (Q.tile i c).length →
        PhaseBound (t j) δ (N j) (η / 2 * (Q.tile i c).length) (Q.tile i c) := by
    have : ∀ c : Q.Letter, ∀ᶠ j in atTop, c ∈ v → ∀ i : ℕ,
        R c * ((N j : ℝ) / |t j|) ≤ (Q.tile i c).length →
          PhaseBound (t j) δ (N j) (η / 2 * (Q.tile i c).length) (Q.tile i c) := by
      intro c
      by_cases hc : c ∈ v
      · exact (hR c hc).mono fun j hj _ => hj
      · exact Eventually.of_forall fun j h => absurd h hc
    exact (eventually_all.mpr this).mono fun j hj c hc => hj c hc
  filter_upwards [hall, hNt.tendsto_s.eventually_gt_atTop 0] with j hj hs i hi
  set s : ℝ := (N j : ℝ) / |t j| with hsdef
  have hletter : ∀ c ∈ v, PhaseBound (t j) δ (N j)
      (η / 2 * (Q.tile i c).length + max (R c) 0 * s) (Q.tile i c) := by
    intro c hc
    by_cases hlong : R c * s ≤ (Q.tile i c).length
    · exact (hj c hc i hlong).mono (le_add_of_nonneg_right (by positivity))
    · push Not at hlong
      refine phaseBound_of_length_le (Q.mem_tile_norm_le hob i c) ?_
      have h1 : R c * s ≤ max (R c) 0 * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
      have h2 : 0 ≤ η / 2 * ((Q.tile i c).length : ℝ) := by positivity
      linarith
  have hfl := phaseBound_flatMap v (Q.tile i) _ hletter
  have hlen : ((Q.tileW i v).length : ℝ) = (v.map fun c => ((Q.tile i c).length : ℝ)).sum := by
    rw [tileW, List.length_flatMap]; push_cast; rw [List.map_map]; rfl
  have hsum : (v.map fun c => η / 2 * ((Q.tile i c).length : ℝ) + max (R c) 0 * s).sum =
      η / 2 * (Q.tileW i v).length + Rs * s := by
    rw [List.sum_map_add, hlen, List.sum_map_mul_left, hRs, List.sum_map_mul_right]
  rw [hsum] at hfl
  refine hfl.mono ?_
  have h1 : 2 * Rs / η * s ≤ (Q.tileW i v).length := hi
  have h2 : Rs * s ≤ η / 2 * (Q.tileW i v).length := by
    have : 2 * Rs / η * s = 2 / η * (Rs * s) := by ring
    rw [this] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hη] at h1
    linarith
  linarith

/-- Transient letters: `U_{i+1}(a) = U_i(σ(a))`, and `U_0(a)` is bounded. -/
theorem cwBound_transient {δ : ℝ} {c : Q.Letter} (h : CWBound Q (Q.subst c) δ) :
    CWBound Q [c] δ := by
  intro N t hNt η hη
  obtain ⟨R, hR⟩ := h N t hNt η hη
  refine ⟨max R 1, ?_⟩
  filter_upwards [hR, hNt.tendsto_s.eventually_gt_atTop ((Q.tile 0 c).length : ℝ),
    hNt.tendsto_s.eventually_gt_atTop 0] with j hj hs hs0 i hi
  rw [tileW_singleton] at hi ⊢
  rcases i with _ | i
  · have : (N j : ℝ) / |t j| ≤ max R 1 * ((N j : ℝ) / |t j|) :=
      le_mul_of_one_le_left hs0.le (le_max_right _ _)
    linarith
  · have e : Q.tile (i + 1) c = Q.tileW i (Q.subst c) := by rw [tile_succ]; rfl
    rw [e] at hi ⊢
    refine hj i (le_trans ?_ hi)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le

/-- Initial ordered lists of a word with its data, or of the empty word. -/
theorem initial_bound {δ : ℝ} (hδ : 0 < δ) (hob : Q.OneBounded) {u : List Q.Letter}
    (hu : u = [] ∨ WordData Q u δ) (dec : Bool) {N : ℕ → ℕ} {t : ℕ → ℝ} (hNt : ScaleSeq N t)
    {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ᶠ j in atTop, ∀ m : ℕ, R * ((N j : ℝ) / |t j|) ≤ (Q.ordList dec u 0 m).length →
      PhaseBound (t j) δ (N j) (η * (Q.ordList dec u 0 m).length) (Q.ordList dec u 0 m) := by
  rcases hu with rfl | hW
  · refine ⟨0, Eventually.of_forall fun j m _ => ?_⟩
    rw [ordList_nil]
    simpa using (phaseBound_nil : PhaseBound (t j) δ (N j) 0 [])
  · exact ordList_initial hδ hob hW dec hNt hη

/-- Recurrent polynomial letters `σ(a) = u a w`: the sides are initial ordered lists. -/
theorem cwBound_recurrent {δ : ℝ} (hδ : 0 < δ) (hob : Q.OneBounded) {c : Q.Letter}
    {u w : List Q.Letter} (hs : Q.subst c = u ++ c :: w) (hu : u = [] ∨ WordData Q u δ)
    (hw : w = [] ∨ WordData Q w δ) : CWBound Q [c] δ := by
  intro N t hNt η hη
  obtain ⟨Ru, hRu⟩ := initial_bound hδ hob hu true hNt (show 0 < η / 4 by positivity)
  obtain ⟨Rw, hRw⟩ := initial_bound hδ hob hw false hNt (show 0 < η / 4 by positivity)
  refine ⟨max (max (4 * Ru / η) (4 * Rw / η)) 1, ?_⟩
  filter_upwards [hRu, hRw, hNt.tendsto_s.eventually_gt_atTop (4 * (Q.out c).length / η),
    hNt.tendsto_s.eventually_gt_atTop 0] with j hju hjw hsbig hs0 i hi
  set s : ℝ := (N j : ℝ) / |t j| with hsdef
  set R := max (max (4 * Ru / η) (4 * Rw / η)) 1 with hR
  rw [tileW_singleton] at hi ⊢
  have htile : Q.tile i c = Q.decList u 0 i ++ Q.tile 0 c ++ Q.incList w 0 i := by
    have := tile_add_eq_ordered hs 0 i
    rwa [Nat.zero_add] at this
  set L : ℝ := ((Q.tile i c).length : ℝ) with hL
  have hLlen : L = (Q.decList u 0 i).length + (Q.tile 0 c).length + (Q.incList w 0 i).length := by
    rw [hL, htile]; simp only [List.length_append]; push_cast; ring
  have hRs : R * s ≤ L := hi
  have hR1 : 1 ≤ R := le_max_right _ _
  have hRu' : 4 * Ru / η ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRw' : 4 * Rw / η ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hsL : s ≤ L := le_trans (le_mul_of_one_le_left hs0.le hR1) hRs
  -- a side bound
  have side : ∀ (W : List ℂ) (Rx : ℝ), 4 * Rx / η ≤ R → (W.length : ℝ) ≤ L → (∀ z ∈ W, ‖z‖ ≤ 1) →
      (Rx * s ≤ W.length → PhaseBound (t j) δ (N j) (η / 4 * W.length) W) →
      PhaseBound (t j) δ (N j) (η / 4 * L) W := by
    intro W Rx hRx hWL hW1 hlong
    by_cases hl : Rx * s ≤ W.length
    · exact (hlong hl).mono (mul_le_mul_of_nonneg_left hWL (by positivity))
    · push Not at hl
      refine phaseBound_of_length_le hW1 ?_
      have h1 : Rx ≤ η / 4 * R := by
        rw [div_le_iff₀ hη] at hRx; linarith
      have h2 : Rx * s ≤ η / 4 * R * s := mul_le_mul_of_nonneg_right h1 hs0.le
      have h3 : η / 4 * R * s ≤ η / 4 * L := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRs (by positivity)
      linarith
  have hlen0 : ∀ W : List ℂ, (0 : ℝ) ≤ W.length := fun _ => Nat.cast_nonneg _
  have hD := side (Q.decList u 0 i) Ru hRu' (by
      have := hlen0 (Q.tile 0 c); have := hlen0 (Q.incList w 0 i); linarith)
    (by rw [← ordList_true]; exact mem_ordList_norm_le hob true u 0 i)
    (by rw [← ordList_true]; exact hju i)
  have hI := side (Q.incList w 0 i) Rw hRw' (by
      have := hlen0 (Q.tile 0 c); have := hlen0 (Q.decList u 0 i); linarith)
    (by rw [← ordList_false]; exact mem_ordList_norm_le hob false w 0 i)
    (by rw [← ordList_false]; exact hjw i)
  have hM : PhaseBound (t j) δ (N j) (η / 4 * L) (Q.tile 0 c) := by
    refine phaseBound_of_length_le (Q.mem_tile_norm_le hob 0 c) ?_
    rw [tile_zero]
    have h1 : 4 * ((Q.out c).length : ℝ) / η < s := hsbig
    rw [div_lt_iff₀ hη] at h1
    have h2 : η / 4 * s ≤ η / 4 * L := mul_le_mul_of_nonneg_left hsL (by positivity)
    linarith
  rw [htile]
  refine ((hD.append hM).append hI).mono ?_
  have : 0 ≤ L := hlen0 _
  have := mul_nonneg hη.le this
  linarith

/-- Paper, Appendix E, Proposition `d:polynomial-phase`, first clause, for single polynomial
letters: by induction over the reachable letters. -/
theorem cwBound_letter (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) (hob : Q.OneBounded) {δ : ℝ} (hδ : 0 < δ) :
    ∀ c : Q.Letter, Q.IsPolyLetter c → CWBound Q [c] δ := by
  have key : ∀ n, ∀ c : Q.Letter, (Q.reach c).card = n → Q.IsPolyLetter c → CWBound Q [c] δ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro c hn hc
    -- words of letters of smaller reach
    have hword : ∀ u : List Q.Letter, (∀ c' ∈ u, c' ∈ Q.subst c ∧ c' ≠ c ∧ c ∉ Q.subst c') →
        u = [] ∨ WordData Q u δ := by
      intro u hu
      by_cases hune : u = []
      · exact Or.inl hune
      right
      have hup : ∀ c' ∈ u, Q.IsPolyLetter c' := fun c' hc' => hc.of_mem (hu c' hc').1
      have hcw : CWBound Q u δ := cwBound_word hob fun c' hc' => by
        obtain ⟨h1, h2, h3⟩ := hu c' hc'
        exact ih _ (hn ▸ card_reach_lt hcl h1 h2 h3) c' rfl (hup c' hc')
      exact ⟨exists_wordType hPF hne hcl hup hune, exists_wordMean hPF hne hcl hob hup hune,
        fourierCS_tileW hPF hne hcl hob hup hune, hcw⟩
    by_cases hcc : c ∈ Q.subst c
    · obtain ⟨u, w, hs⟩ := List.append_of_mem hcc
      have hcnt := count_self_le_one hne hc
      rw [hs, List.count_append, List.count_cons_self] at hcnt
      have hcu : c ∉ u := fun h => by have := List.count_pos_iff.mpr h; omega
      have hcw : c ∉ w := fun h => by have := List.count_pos_iff.mpr h; omega
      have hside : ∀ c' ∈ u ++ w, c' ∈ Q.subst c ∧ c' ≠ c ∧ c ∉ Q.subst c' := by
        intro c' hc'
        have hc'' : c' ∈ Q.subst c := by
          rw [hs]; rcases List.mem_append.mp hc' with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
        have hca : c' ≠ c := by
          rintro rfl; rcases List.mem_append.mp hc' with h | h
          · exact hcu h
          · exact hcw h
        exact ⟨hc'', hca, not_mem_subst_child hne hc hcc hc'' hca⟩
      exact cwBound_recurrent hδ hob hs
        (hword u fun c' h => hside c' (List.mem_append_left _ h))
        (hword w fun c' h => hside c' (List.mem_append_right _ h))
    · refine cwBound_transient ?_
      refine cwBound_word hob fun c' hc' => ?_
      have hca : c' ≠ c := fun h => hcc (h ▸ hc')
      have hac : c ∉ Q.subst c' := by
        intro h
        exact hcc (mem_subst_of_mem_two hcl (by
          rw [letterIter_two]; exact List.mem_flatMap.mpr ⟨c', hc', h⟩))
      exact ih _ (hn ▸ card_reach_lt hcl hc' hca hac) c' rfl (hc.of_mem hc')
  exact fun c hc => key _ c rfl hc

end MorphicPresentation

open MorphicPresentation in
/-- Statement, proved. Paper, Appendix E, Lemma `d:ordered-lists`, third alternative, with
its hypothesis discharged by the first clause of Proposition `d:polynomial-phase`
(`cwBound_letter`, by induction over the reachable letters, using the first alternative of the
ordered-list lemma for the sides of recurrent letters). The proof of the lemma follows the paper's
cases `L = 0`, `L = ∞`, `0 < L < ∞` (`OrdSeq.tendsto_short`, `OrdSeq.tendsto_long`,
`OrdSeq.tendsto_middle`); in the last case the limiting profile measure is replaced by the closeness
of consecutive normalized Fourier sums of complete words (`fourierCS_tileW`). -/
theorem orderedListPhase_of (hPF : MorphicInputs.PerronPositive) : OrderedListPhase := by
  intro P hne hcl hob v hv δ hδ _ N t hNt ε η hε hη
  by_cases hvne : v = []
  · subst hvne
    refine Eventually.of_forall fun j b m => ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [← ordList_false, ordList_nil]
      simpa using (phaseBound_nil : PhaseBound (t j) δ (N j) 0 [])
    · rw [← ordList_true, ordList_nil]
      simpa using (phaseBound_nil : PhaseBound (t j) δ (N j) 0 [])
  have hW : WordData P v δ :=
    ⟨exists_wordType hPF hne hcl hv hvne, exists_wordMean hPF hne hcl hob hv hvne,
      fourierCS_tileW hPF hne hcl hob hv hvne,
      cwBound_word hob fun c hc => cwBound_letter hPF hne hcl hob hδ c (hv c hc)⟩
  filter_upwards [ordList_eps hδ hob hW false hNt hε hη, ordList_eps hδ hob hW true hNt hε hη]
    with j h1 h2 b m
  rw [← ordList_false, ← ordList_true]
  exact ⟨h1 b m, h2 b m⟩

end

end GelfondSarnak.Morphic
