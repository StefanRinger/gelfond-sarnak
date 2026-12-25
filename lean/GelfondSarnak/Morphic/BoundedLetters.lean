import GelfondSarnak.Morphic.BoundedRuns
import GelfondSarnak.Morphic.TileFrequenciesProof

/-!
# Bounded letters of a decorated presentation

Paper, proof of d:bounded-components, first lines: "Call a letter bounded when the lengths of
its iterates before output are bounded. … The words `σ^n(b)`, `b ∈ 𝓑`, range over a finite
set of tuples. Iteration is deterministic, so after another power the tuple is constant from a
fixed level on. Every growing letter has a growing child."

For a decorated presentation (transitively closed occurrences) no further power is needed:
once `|σ^{n+1}(b)| = |σ^n(b)|`, every letter of `σ^n(b)` has a single child `d'`, and
`σ(d') = d'` because every letter of `σ(d')` is reachable from `d` and `d'` is bounded
(`exists_stable`). Together with `Runs.infix_pieces` this gives the description of the
bounded-letter factors of the slot word (`bounded_infix_pieces`).
-/

set_option autoImplicit false

open Filter Topology

namespace GelfondSarnak.Morphic

namespace MorphicPresentation

variable (D : MorphicPresentation)

theorem tile_eq_gtile (n : ℕ) (a : D.Letter) : D.tile n a = Runs.gtile D.subst D.out n a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [D.tile_succ n a, Runs.gtile_succ]
    congr 1
    funext c
    exact ih c

/-- Every growing letter has a growing child. -/
theorem exists_growing_child {g : D.Letter} (hg : D.Growing g) : ∃ c ∈ D.subst g, D.Growing c := by
  by_contra hno
  push Not at hno
  apply hg
  have hb : ∀ c ∈ D.subst g, ∃ M, ∀ m, (D.tile m c).length ≤ M := by
    intro c hc
    have := hno c hc
    rw [Growing, not_not] at this
    obtain ⟨M, hM⟩ := this
    exact ⟨M, fun m => hM ⟨m, rfl⟩⟩
  choose M hM using hb
  refine ⟨(D.tile 0 g).length + ∑ c ∈ (D.subst g).toFinset.attach, M c.1 (List.mem_toFinset.mp c.2) *
    (D.subst g).length, ?_⟩
  rintro _ ⟨m, rfl⟩
  rcases m with _ | m
  · exact Nat.le_add_right _ _
  · show (D.tile (m + 1) g).length ≤ _
    rw [D.tile_succ m g]
    refine le_trans ?_ (Nat.le_add_left _ _)
    rw [List.length_flatMap]
    have h1 : ∀ c ∈ D.subst g, (D.tile m c).length ≤
        ∑ c ∈ (D.subst g).toFinset.attach, M c.1 (List.mem_toFinset.mp c.2) := by
      intro c hc
      refine le_trans (hM c hc m) ?_
      exact Finset.single_le_sum (f := fun c : (D.subst g).toFinset => M c.1
        (List.mem_toFinset.mp c.2)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_attach _ ⟨c, List.mem_toFinset.mpr hc⟩)
    calc ((D.subst g).map fun c => (D.tile m c).length).sum
        ≤ ((D.subst g).map fun _ => ∑ c ∈ (D.subst g).toFinset.attach,
            M c.1 (List.mem_toFinset.mp c.2)).sum := List.sum_le_sum fun c hc => h1 c hc
      _ = _ := by rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm, Finset.sum_mul]

theorem bounded_of_reaches {b d : D.Letter} (hb : ¬ D.Growing b) (k : ℕ)
    (hd : d ∈ D.letterIter k b) : ∃ M, ∀ m, (D.tile m d).length ≤ M := by
  rw [Growing, not_not] at hb
  obtain ⟨M, hM⟩ := hb
  refine ⟨M, fun m => ?_⟩
  refine le_trans ?_ (hM ⟨m + k, rfl⟩)
  show (D.tile m d).length ≤ (D.tile (m + k) b).length
  rw [D.tile_add m k b]
  exact length_le_of_mem_flatMap _ _ hd

theorem length_le_flatMap_of_mem {β γ : Type*} (f : β → List γ) (L : List β)
    (h1 : ∀ d ∈ L, 1 ≤ (f d).length) : L.length ≤ (L.flatMap f).length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := ih (fun x hx => h1 x (List.mem_cons_of_mem c hx))
    have := h1 c List.mem_cons_self
    omega

theorem length_flatMap_ge_succ {β γ : Type*} (f : β → List γ) (L : List β)
    (h1 : ∀ d ∈ L, 1 ≤ (f d).length) (h2 : ∃ d ∈ L, 2 ≤ (f d).length) :
    L.length + 1 ≤ (L.flatMap f).length := by
  induction L with
  | nil => simp at h2
  | cons c L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    obtain ⟨d, hd, hd2⟩ := h2
    rcases List.mem_cons.mp hd with rfl | hd
    · have := length_le_flatMap_of_mem f L (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      omega
    · have := ih (fun x hx => h1 x (List.mem_cons_of_mem c hx)) ⟨d, hd, hd2⟩
      have := h1 c List.mem_cons_self
      omega

/-- Paper, proof of d:bounded-components: the iterates of a bounded letter of a decorated
presentation are constant from some level on. -/
theorem exists_stable (hD : D.Decorated) {b : D.Letter} (hb : ¬ D.Growing b) :
    ∃ nb, ∀ n, nb ≤ n → D.letterIter n b = D.letterIter nb b := by
  obtain ⟨hne, hocc, -⟩ := hD
  obtain ⟨M, hM⟩ := D.bounded_of_reaches (d := b) hb 0 (by simp [letterIter])
  have hlen : ∀ n, (D.letterIter n b).length ≤ M := fun n =>
    (D.length_letterIter_le_tile hne n b).trans (hM n)
  have hmono : ∀ n, (D.letterIter n b).length ≤ (D.letterIter (n + 1) b).length := fun n => by
    rw [letterIter_succ']
    exact length_le_length_flatMap _ _ hne.1
  obtain ⟨n0, hn0⟩ : ∃ n0, (D.letterIter (n0 + 1) b).length = (D.letterIter n0 b).length := by
    by_contra h
    push Not at h
    have hgrow : ∀ n, n ≤ (D.letterIter n b).length := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have h1 := hmono n
        have h2 := h n
        omega
    have := hgrow (M + 1)
    have := hlen (M + 1)
    omega
  have hone : ∀ d ∈ D.letterIter n0 b, (D.subst d).length = 1 := by
    by_contra h
    push Not at h
    obtain ⟨d, hd, hd1⟩ := h
    have hpos : ∀ d, 1 ≤ (D.subst d).length := fun d =>
      List.length_pos_of_ne_nil (hne.1 d)
    have := length_flatMap_ge_succ D.subst (D.letterIter n0 b) (fun d _ => hpos d)
      ⟨d, hd, by have := hpos d; omega⟩
    rw [← letterIter_succ'] at this
    omega
  have hfix : ∀ d ∈ D.letterIter n0 b, (D.subst d).flatMap D.subst = D.subst d := by
    intro d hd
    obtain ⟨d', hd'⟩ := List.length_eq_one_iff.mp (hone d hd)
    have hall : ∀ e ∈ D.subst d', e = d' := by
      intro e he
      have hre : D.Reaches d e := D.reaches_trans (D.reaches_of_mem_subst (by rw [hd']; simp))
        (D.reaches_of_mem_subst he)
      have := (D.reaches_iff_mem_subst hocc).mp hre
      rw [hd'] at this
      simpa using this
    have hrep : D.subst d' = List.replicate (D.subst d').length d' :=
      List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hk : (D.subst d').length = 1 := by
      by_contra hk
      have hk2 : 2 ≤ (D.subst d').length := by
        have := List.length_pos_of_ne_nil (hne.1 d'); omega
      have hd'mem : d' ∈ D.letterIter (n0 + 1) b := by
        rw [letterIter_succ', List.mem_flatMap]
        exact ⟨d, hd, by rw [hd']; simp⟩
      obtain ⟨M', hM'⟩ := D.bounded_of_reaches hb (n0 + 1) hd'mem
      have hpow : ∀ m, 2 ^ m ≤ (D.tile m d').length := by
        intro m
        induction m with
        | zero =>
          rw [pow_zero, tile_zero]
          exact List.length_pos_of_ne_nil (hne.2 d')
        | succ m ih =>
          rw [D.tile_succ m d', hrep, List.length_flatMap, List.map_replicate,
            List.sum_replicate, smul_eq_mul, pow_succ]
          nlinarith
      have := hpow M'
      have := hM' M'
      have := Nat.lt_two_pow_self (n := M')
      omega
    rw [hd', List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hk] at hrep
    simpa using hrep
  have hstep : D.letterIter (n0 + 2) b = D.letterIter (n0 + 1) b := by
    rw [show n0 + 2 = (n0 + 1) + 1 by ring, letterIter_succ', letterIter_succ',
      List.flatMap_assoc]
    exact List.flatMap_congr hfix
  refine ⟨n0 + 1, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show n0 + 1 + (j + 1) = (n0 + 1 + j) + 1 by ring, letterIter_succ', ih (by omega),
      ← letterIter_succ', hstep]

/-- A uniform level from which all bounded tiles are constant. -/
theorem exists_uniform_stable (hD : D.Decorated) :
    ∃ n1, ∀ b, ¬ D.Growing b → ∀ n, n1 ≤ n → D.tile n b = D.tile n1 b := by
  classical
  have : ∀ b, ∃ nb, ¬ D.Growing b → ∀ n, nb ≤ n → D.letterIter n b = D.letterIter nb b := by
    intro b
    by_cases hb : D.Growing b
    · exact ⟨0, fun h => absurd hb h⟩
    · obtain ⟨nb, h⟩ := D.exists_stable hD hb
      exact ⟨nb, fun _ => h⟩
  choose f hf using this
  refine ⟨Finset.univ.sup f, fun b hb n hn => ?_⟩
  have hle : f b ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ b)
  unfold tile
  rw [hf b hb n (hle.trans hn), hf b hb _ hle]

/-- Paper, proof of d:bounded-components: every factor of the output word without slots of
growing letters is a concatenation of at most seven pieces, each of bounded length or a factor
of a power of a word from a fixed finite list. -/
theorem bounded_infix_pieces (hD : D.Decorated) :
    ∃ (B : ℕ) (𝒲 : Finset (List ℂ)), ∀ N n H,
      (∀ v ∈ ((D.outWord N).drop n).take H, ∀ g, D.Growing g → v ∉ D.out g) →
        Runs.Pieces 𝒲 B 7 (((D.outWord N).drop n).take H) := by
  obtain ⟨n1, hn1⟩ := D.exists_uniform_stable hD
  have hst : ∀ b, ¬ D.Growing b → ∀ n, n1 ≤ n →
      Runs.gtile D.subst D.out n b = Runs.gtile D.subst D.out n1 b := by
    intro b hb n hn
    rw [← D.tile_eq_gtile, ← D.tile_eq_gtile]
    exact hn1 b hb n hn
  obtain ⟨B, 𝒲, h⟩ := Runs.infix_pieces D.subst D.out D.Growing
    (fun g hg => D.exists_growing_child hg) (fun g _ => hD.1.2 g) n1 hst
  refine ⟨B, 𝒲, fun N n H hu => ?_⟩
  rw [outWord_eq_tile, D.tile_eq_gtile] at hu ⊢
  refine h N D.start n H fun v hv hvS => ?_
  obtain ⟨g, hg, hvg⟩ := hvS
  exact hu v hv g hg hvg

end MorphicPresentation

end GelfondSarnak.Morphic
