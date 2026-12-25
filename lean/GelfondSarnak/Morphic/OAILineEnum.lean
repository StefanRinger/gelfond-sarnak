import GelfondSarnak.Morphic.OAIPrimewise

/-!
# Topology of first visits and returns; enumeration of lines (OAI Lemma 16.1)

OAI, Lemma 16.1: "For a closed line of length `ℓ` with `r∗` returns, the topology of first
visits and returns, together with all step signs, has at most `4^ℓ (ℓ + 1)^{r∗}` possibilities.
Its tree satisfies `|E(T) ∖ G| ≤ 10(r∗ + 1)`, `ℓ = |E(T)| + r∗`. (16.1) Once the labels of the
tree edges and this topology are specified, every return label is determined."

Proof (OAI): "At each step record whether its destination is new and record its sign. At each
return record one of at most `ℓ + 1` previously visited vertices. These data give the stated
bound. A tree-edge label and its sign specify the difference of its endpoint offsets; all offsets
are consequently determined, and a return label must be the absolute endpoint difference divided
by `h`. We retain only assignments for which the abstract vertices have distinct offsets and all
these return labels belong to `D`. There is no independent choice of a return label."

## Lean form

A line of length `n` has signs `ε : Fin n → Bool`, labels `e : Fin n → D` and offsets
`b = pathOff h (extSgn ε) (extLab e)`. Its topology (`lineCode`) records, for each step `i < n`,
`none` if the destination `i + 1` is a first visit and `some v` if the step returns to the
first-visit time `v`. The tree labels are recorded through the tree occurrence sets of the band
primes (`lineOcc`, the sets `treeOcc` of OAI §16.3).

* `firstVisit_eq_of_lineCode`: the topology determines the first-visit function on `[0, n]`.
* `lineCode_congr`: hence it determines the vertex set of the first-visit tree, the parents of
  its non-root vertices, the return steps, the good edges and good origins, and all the
  primewise weights (`sBg`, `optW`, `tops`) of occurrence sets.
* `lineOcc_injective`: for fixed signs, the topology and the tree occurrence sets determine the
  labels (the tree labels are products of their primes, `lab_eq_prod_lineOcc`; the return labels
  are forced by the offsets).
* `card_returnSteps_eq`, `sum_codes_pow`: the number of returns is read off from the topology,
  and `∑_c x^{#returns(c)} = (1 + (n + 1) x)^n`.
* `treeOcc_subset`, `pivots_eq`: bookkeeping for the primewise integration.

The congruence lemmas are proved for an abstract relation `lneSim T T'` between rooted trees
(same vertices, same parents of the non-root vertices): the two first-visit trees of lines with
the same topology need not be equal as structures, since their parent maps may differ outside
the vertex set.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-- The topology of a line (OAI Lemma 16.1): for each step `i < n`, `none` if its destination is
new and `some v` if it returns to the first-visit time `v`. -/
def lineCode (h : ℕ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D) :
    Fin n → Option (Fin (n + 1)) :=
  fun i => if firstVisit (pathOff h (extSgn ε) (extLab e)) ((i : ℕ) + 1) = (i : ℕ) + 1 then none
    else some ⟨firstVisit (pathOff h (extSgn ε) (extLab e)) ((i : ℕ) + 1),
      Nat.lt_succ_of_le ((firstVisit_le _ _).trans (by omega))⟩

/-- The tree occurrence sets of a line, indexed by the primes of `S`. -/
def lineOcc (h : ℕ) (B : ℝ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D) :
    bandSet B → Finset ℕ :=
  fun p => treeOcc (lineTree n (pathOff h (extSgn ε) (extLab e))) (extLab e) p

/-! ### Rooted trees with the same vertices and the same parents -/

/-- Two rooted trees with the same vertices and the same parents of the non-root vertices. -/
def lneSim (T T' : RTree) : Prop := T.V = T'.V ∧ ∀ v ∈ T.V, v ≠ 0 → T.par v = T'.par v

theorem lneSim_anc {T T' : RTree} (hs : lneSim T T') : ∀ v ∈ T.V, T.anc v = T'.anc v := by
  refine T.induction_V (P := fun v => T.anc v = T'.anc v) ?_ ?_
  · rw [RTree.anc_zero, RTree.anc_zero]
  · intro v hv hv0 ih
    have hv' : v ∈ T'.V := hs.1 ▸ hv
    rw [T.anc_eq_insert hv hv0, T'.anc_eq_insert hv' hv0, ih, hs.2 v hv hv0]

theorem lneSim_nChild {T T' : RTree} (hs : lneSim T T') (v : ℕ) :
    T.nChild v = T'.nChild v := by
  unfold RTree.nChild
  rw [← hs.1]
  congr 1
  refine Finset.filter_congr fun c hc => ?_
  constructor
  · rintro ⟨hc0, hpc⟩; exact ⟨hc0, (hs.2 c hc hc0) ▸ hpc⟩
  · rintro ⟨hc0, hpc⟩; exact ⟨hc0, (hs.2 c hc hc0).symm ▸ hpc⟩

theorem lneSim_compTop {T T' : RTree} (hs : lneSim T T') (o : Finset ℕ) {c : ℕ}
    (hc : c ∈ T.V) :
    compTop T o c = compTop T' o c := by
  unfold compTop
  simp only [lneSim_anc hs c hc]

theorem lneSim_tops {T T' : RTree} (hs : lneSim T T') {o : Finset ℕ} (ho : o ⊆ T.V) :
    tops T o = tops T' o := by
  unfold tops
  exact Finset.image_congr fun c hc => lneSim_compTop hs o (ho hc)

theorem lneSim_comp {T T' : RTree} (hs : lneSim T T') {o : Finset ℕ} (ho : o ⊆ T.V) (t : ℕ) :
    comp T o t = comp T' o t := by
  unfold comp
  congr 1
  exact Finset.filter_congr fun c hc => by rw [lneSim_compTop hs o (ho hc)]

theorem lneSim_subtreeWeight {T T' : RTree} (hs : lneSim T T') (A β : ℝ) (Q : Finset ℕ) :
    T.subtreeWeight A β Q = T'.subtreeWeight A β Q := by
  unfold RTree.subtreeWeight
  simp only [lneSim_nChild hs]

theorem lneSim_uW {T T' : RTree} (hs : lneSim T T') (B : ℝ) (p : ℕ) (Q : Finset ℕ) :
    uW T B p Q = uW T' B p Q := lneSim_subtreeWeight hs _ _ _

theorem lneSim_fTag {T T' : RTree} (hs : lneSim T T') (B lam : ℝ) (p : ℕ) (Q : Finset ℕ) :
    fTag T B lam p Q = fTag T' B lam p Q := by
  unfold fTag; rw [lneSim_uW hs]

theorem lneSim_sBand {T T' : RTree} (hs : lneSim T T') (B : ℝ) (p : ℕ) :
    sBand T B p = sBand T' B p := by
  unfold sBand; rw [← hs.1]; simp only [lneSim_nChild hs]

theorem lneSim_sBg {T T' : RTree} (hs : lneSim T T') (B : ℝ) (U : Finset ℕ) (p : ℕ) :
    sBg T B U p = sBg T' B U p := by
  unfold sBg; rw [lneSim_sBand hs]

/-! ### Lines with the same first-visit function -/

section SameFirstVisit

variable {n : ℕ} {b b' : ℕ → ℤ}

/-- A vertex `c > n` of the first-visit tree has no children. -/
theorem lne_nChild_eq_zero {c : ℕ} (hc : n < c) : (lineTree n b).nChild c = 0 := by
  unfold RTree.nChild
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro c' hc' ⟨hc0, hpc⟩
  have h1 := (lineTree n b).par_lt c' hc' hc0
  have h2 := (mem_lineTree_V.1 hc').1
  omega

theorem lne_sim (hfv : ∀ j ≤ n, firstVisit b j = firstVisit b' j) :
    lneSim (lineTree n b) (lineTree n b') := by
  refine ⟨?_, fun v hv hv0 => ?_⟩
  · ext t
    rw [mem_lineTree_V, mem_lineTree_V]
    constructor
    · rintro ⟨ht, hft⟩; exact ⟨ht, (hfv t ht) ▸ hft⟩
    · rintro ⟨ht, hft⟩; exact ⟨ht, (hfv t ht).symm ▸ hft⟩
  · rw [lineTree_par, lineTree_par]
    exact hfv _ (by have := (mem_lineTree_V.1 hv).1; omega)

theorem lne_returnSteps (hfv : ∀ j ≤ n, firstVisit b j = firstVisit b' j) :
    returnSteps n b = returnSteps n b' := by
  unfold returnSteps
  exact Finset.filter_congr fun i hi => by
    rw [hfv (i + 1) (by have := Finset.mem_range.1 hi; omega)]

theorem lne_returnVerts (hfv : ∀ j ≤ n, firstVisit b j = firstVisit b' j) :
    returnVerts n b = returnVerts n b' := by
  unfold returnVerts
  rw [← lne_returnSteps hfv]
  refine Finset.biUnion_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  rw [hfv i (by omega), hfv (i + 1) (by omega)]

theorem lne_isGoodEdge (hfv : ∀ j ≤ n, firstVisit b j = firstVisit b' j) (c : ℕ) :
    IsGoodEdge n b c ↔ IsGoodEdge n b' c := by
  have hs := lne_sim hfv
  by_cases hc : c ≤ n
  · have hp : (lineTree n b).par c = (lineTree n b').par c := by
      rw [lineTree_par, lineTree_par]; exact hfv _ (by omega)
    unfold IsGoodEdge
    rw [hp, lneSim_nChild hs, lneSim_nChild hs c, lne_returnVerts hfv]
  · unfold IsGoodEdge
    rw [lne_nChild_eq_zero (b := b) (c := c) (by omega),
      lne_nChild_eq_zero (b := b') (c := c) (by omega)]
    simp

theorem lne_goodOrigins (hfv : ∀ j ≤ n, firstVisit b j = firstVisit b' j) :
    goodOrigins n b = goodOrigins n b' := by
  have hs := lne_sim hfv
  unfold goodOrigins
  rw [← hs.1]
  have hf : ((lineTree n b).V.erase 0).filter (fun c => IsGoodEdge n b c) =
      ((lineTree n b).V.erase 0).filter (fun c => IsGoodEdge n b' c) :=
    Finset.filter_congr fun c _ => lne_isGoodEdge hfv c
  rw [hf]
  refine Finset.image_congr fun c hc => ?_
  have hc' := Finset.mem_erase.1 (Finset.mem_filter.1 hc).1
  exact hs.2 c hc'.2 hc'.1

theorem lne_uTil (hfv : ∀ j ≤ n, firstVisit b j = firstVisit b' j) (B : ℝ) (U : Finset ℕ)
    (p : ℕ) (o : Finset ℕ) (t : ℕ) : uTil n b B U p o t = uTil n b' B U p o t := by
  have hs := lne_sim hfv
  unfold uTil
  simp only [lneSim_uW hs, lne_isGoodEdge hfv]

theorem lne_optW (hfv : ∀ j ≤ n, firstVisit b j = firstVisit b' j) (B : ℝ) (U : Finset ℕ)
    (lam : ℝ) (p : ℕ) {o : Finset ℕ} (ho : o ⊆ (lineTree n b).V) :
    optW n b B U lam p o = optW n b' B U lam p o := by
  have hs := lne_sim hfv
  unfold optW
  rw [lneSim_tops hs ho]
  simp only [lne_uTil hfv, lneSim_fTag hs, lneSim_comp hs ho]

end SameFirstVisit

/-! ### The topology determines the first visits -/

/-- The first visit of the destination of step `i` is read off from the topology. -/
theorem lne_firstVisit_succ (h : ℕ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D)
    (i : Fin n) :
    firstVisit (pathOff h (extSgn ε) (extLab e)) ((i : ℕ) + 1) =
      ((lineCode h ε e i).map Fin.val).getD ((i : ℕ) + 1) := by
  unfold lineCode
  split_ifs with H
  · simpa using H
  · simp

/-- The first-visit function on `[0, n]` is determined by the topology. -/
theorem firstVisit_eq_of_lineCode {h : ℕ} {n : ℕ} {D : Finset ℕ} {ε ε' : Fin n → Bool}
    {e e' : Fin n → D} (hc : lineCode h ε e = lineCode h ε' e') {j : ℕ} (hj : j ≤ n) :
    firstVisit (pathOff h (extSgn ε) (extLab e)) j =
      firstVisit (pathOff h (extSgn ε') (extLab e')) j := by
  rcases j with _ | i
  · rw [Nat.le_zero.1 (firstVisit_le _ 0), Nat.le_zero.1 (firstVisit_le _ 0)]
  · have := lne_firstVisit_succ h ε e ⟨i, by omega⟩
    have := lne_firstVisit_succ h ε' e' ⟨i, by omega⟩
    simp_all

/-- Everything the primewise weights see of a line depends only on its topology. -/
theorem lineCode_congr {h : ℕ} {n : ℕ} {D : Finset ℕ} {ε ε' : Fin n → Bool}
    {e e' : Fin n → D} (hc : lineCode h ε e = lineCode h ε' e') (B : ℝ) :
    (lineTree n (pathOff h (extSgn ε) (extLab e))).V =
        (lineTree n (pathOff h (extSgn ε') (extLab e'))).V ∧
      returnSteps n (pathOff h (extSgn ε) (extLab e)) =
        returnSteps n (pathOff h (extSgn ε') (extLab e')) ∧
      goodOrigins n (pathOff h (extSgn ε) (extLab e)) =
        goodOrigins n (pathOff h (extSgn ε') (extLab e')) ∧
      (∀ c, IsGoodEdge n (pathOff h (extSgn ε) (extLab e)) c ↔
        IsGoodEdge n (pathOff h (extSgn ε') (extLab e')) c) ∧
      (∀ U p, sBg (lineTree n (pathOff h (extSgn ε) (extLab e))) B U p =
        sBg (lineTree n (pathOff h (extSgn ε') (extLab e'))) B U p) ∧
      (∀ U lam p o, o ⊆ (lineTree n (pathOff h (extSgn ε) (extLab e))).V.erase 0 →
        optW n (pathOff h (extSgn ε) (extLab e)) B U lam p o =
          optW n (pathOff h (extSgn ε') (extLab e')) B U lam p o) ∧
      (∀ o, o ⊆ (lineTree n (pathOff h (extSgn ε) (extLab e))).V.erase 0 →
        tops (lineTree n (pathOff h (extSgn ε) (extLab e))) o =
          tops (lineTree n (pathOff h (extSgn ε') (extLab e'))) o) := by
  have hfv : ∀ j ≤ n, firstVisit (pathOff h (extSgn ε) (extLab e)) j =
      firstVisit (pathOff h (extSgn ε') (extLab e')) j := fun j hj =>
    firstVisit_eq_of_lineCode hc hj
  have hs := lne_sim hfv
  exact ⟨hs.1, lne_returnSteps hfv, lne_goodOrigins hfv, lne_isGoodEdge hfv,
    fun U p => lneSim_sBg hs B U p,
    fun U lam p o ho => lne_optW hfv B U lam p (ho.trans (Finset.erase_subset _ _)),
    fun o ho => lneSim_tops hs (ho.trans (Finset.erase_subset _ _))⟩

theorem card_returnSteps_eq {h : ℕ} {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D) :
    (returnSteps n (pathOff h (extSgn ε) (extLab e))).card =
      (Finset.univ.filter fun i : Fin n => lineCode h ε e i ≠ none).card := by
  set b := pathOff h (extSgn ε) (extLab e)
  have hf : ∀ i : Fin n, (if lineCode h ε e i ≠ none then 1 else 0) =
      (fun k : ℕ => if firstVisit b (k + 1) ≠ k + 1 then 1 else 0) (i : ℕ) := by
    intro i
    simp only [lineCode, b]
    split_ifs <;> simp_all
  unfold returnSteps
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_congr rfl fun i _ => hf i,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => if firstVisit b (k + 1) ≠ k + 1 then 1 else 0) n]

/-- Counting topologies: `∑_c x^{#returns(c)} = (1 + (n+1) x)^n`. -/
theorem sum_codes_pow (n : ℕ) (x : ℝ) :
    ∑ c : Fin n → Option (Fin (n + 1)),
      x ^ (Finset.univ.filter fun i : Fin n => c i ≠ none).card = (1 + ((n : ℝ) + 1) * x) ^ n := by
  have hpt : ∀ c : Fin n → Option (Fin (n + 1)),
      x ^ (Finset.univ.filter fun i : Fin n => c i ≠ none).card =
        ∏ i, (fun (_ : Fin n) (a : Option (Fin (n + 1))) => if a ≠ none then x else 1) i (c i) := by
    intro c
    rw [← Finset.prod_const, Finset.prod_filter]
  rw [Finset.sum_congr rfl fun c _ => hpt c,
    ← Fintype.prod_sum (κ := fun _ : Fin n => Option (Fin (n + 1)))
      (fun (_ : Fin n) (a : Option (Fin (n + 1))) => if a ≠ none then x else 1)]
  rw [Finset.prod_congr rfl fun i _ => (show (∑ a : Option (Fin (n + 1)),
      (if a ≠ none then x else 1)) = 1 + ((n : ℝ) + 1) * x by
    rw [Fintype.sum_option]
    simp [Finset.card_univ, Fintype.card_fin])]
  simp

theorem treeOcc_subset {h : ℕ} {B : ℝ} {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool)
    (e : Fin n → D) (p : bandSet B) :
    lineOcc h B ε e p ⊆ (lineTree n (pathOff h (extSgn ε) (extLab e))).V.erase 0 :=
  Finset.filter_subset _ _

/-- The label of a tree step is the product of the primes occurring on it. -/
theorem lab_eq_prod_lineOcc {h : ℕ} {B : ℝ} {D : Finset ℕ}
    (hsq : ∀ d ∈ D, Squarefree d) (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (hD0 : ∀ d ∈ D, d ≠ 0) {n : ℕ} (ε : Fin n → Bool) (e : Fin n → D) {c : ℕ}
    (hc : c ∈ (lineTree n (pathOff h (extSgn ε) (extLab e))).V.erase 0) :
    ((extLab e (c - 1) : ℕ) : ℝ) =
      ∏ p : bandSet B, (if c ∈ lineOcc h B ε e p then ((p : ℕ) : ℝ) else 1) := by
  obtain ⟨hc0, hcV⟩ := Finset.mem_erase.1 hc
  have hcn := (mem_lineTree_V.1 hcV).1
  set d := extLab e (c - 1) with hd
  have hdD : d ∈ D := extLab_mem e (by omega)
  have hmem : ∀ p : ℕ, p ∈ bandSet B → (c ∈ treeOcc (lineTree n (pathOff h (extSgn ε)
      (extLab e))) (extLab e) p ↔ p ∈ d.primeFactors) := by
    intro p hp
    unfold treeOcc
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨fun h1 => ⟨bandSet_prime hp, h1.2, hD0 d hdD⟩, fun h1 => ⟨hc, h1.2.1⟩⟩
  unfold lineOcc
  rw [Finset.prod_coe_sort (bandSet B) (fun p => if c ∈ treeOcc (lineTree n (pathOff h
    (extSgn ε) (extLab e))) (extLab e) p then ((p : ℕ) : ℝ) else 1)]
  rw [Finset.prod_congr rfl fun p hp => by rw [if_congr (hmem p hp) rfl rfl],
    ← Finset.prod_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 (hband d hdD), ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree (hsq d hdD)]

theorem pivots_eq {h : ℕ} {B : ℝ} {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D) :
    pivots B n (extLab e) (pathOff h (extSgn ε) (extLab e)) =
      (goodOrigins n (pathOff h (extSgn ε) (extLab e))).filter fun u =>
        ∃ p : bandSet B, (p : ℕ) ∈ coreBand B ∧
          tops (lineTree n (pathOff h (extSgn ε) (extLab e))) (lineOcc h B ε e p) = {u} := by
  unfold pivots
  refine Finset.filter_congr fun u _ => ?_
  constructor
  · rintro ⟨p, hp, hpu⟩
    exact ⟨⟨p, Finset.mem_union_left _ hp⟩, hp, hpu⟩
  · rintro ⟨p, hp, hpu⟩
    exact ⟨p, hp, hpu⟩

/-! ### Injectivity: the topology and the tree occurrence sets determine the labels -/

/-- OAI Lemma 16.1: "Once the labels of the tree edges and this topology are specified, every
return label is determined." -/
theorem lineOcc_injective {h : ℕ} (hh : 1 ≤ h) {B : ℝ} {D : Finset ℕ}
    (hsq : ∀ d ∈ D, Squarefree d) (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (hD0 : ∀ d ∈ D, d ≠ 0) {n : ℕ} (ε : Fin n → Bool) {e e' : Fin n → D}
    (hc : lineCode h ε e = lineCode h ε e') (ho : lineOcc h B ε e = lineOcc h B ε e') :
    e = e' := by
  have hfv : ∀ j ≤ n, firstVisit (pathOff h (extSgn ε) (extLab e)) j =
      firstVisit (pathOff h (extSgn ε) (extLab e')) j := fun j hj =>
    firstVisit_eq_of_lineCode hc hj
  have hs := lne_sim hfv
  -- by induction on `j ≤ n`, the labels of the steps `i < j` agree
  have key : ∀ j ≤ n, ∀ i < j, extLab e i = extLab e' i := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj i hi
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ih' i hi
      have hbk : ∀ k ≤ i, pathOff h (extSgn ε) (extLab e) k =
          pathOff h (extSgn ε) (extLab e') k := fun k hk =>
        pathOff_congr h _ _ k (fun _ _ => rfl) fun m hm => ih' m (by omega)
      by_cases ht : firstVisit (pathOff h (extSgn ε) (extLab e)) (i + 1) = i + 1
      · -- a tree step: its label is the product of the primes occurring on it
        have hmem : i + 1 ∈ (lineTree n (pathOff h (extSgn ε) (extLab e))).V.erase 0 :=
          Finset.mem_erase.2 ⟨by omega, mem_lineTree_V.2 ⟨hj, ht⟩⟩
        have hmem' : i + 1 ∈ (lineTree n (pathOff h (extSgn ε) (extLab e'))).V.erase 0 := by
          rw [← hs.1]; exact hmem
        have h1 := lab_eq_prod_lineOcc hsq hband hD0 ε e hmem
        have h2 := lab_eq_prod_lineOcc hsq hband hD0 ε e' hmem'
        rw [ho] at h1
        simp only [Nat.add_sub_cancel] at h1 h2
        exact_mod_cast h1.trans h2.symm
      · -- a return step: both endpoints are earlier offsets, so the step is determined
        have hv : firstVisit (pathOff h (extSgn ε) (extLab e)) (i + 1) ≤ i := by
          have := firstVisit_le (pathOff h (extSgn ε) (extLab e)) (i + 1); omega
        have e1 : pathOff h (extSgn ε) (extLab e) (i + 1) =
            pathOff h (extSgn ε) (extLab e') (i + 1) := by
          rw [← firstVisit_spec (pathOff h (extSgn ε) (extLab e)) (i + 1),
            ← firstVisit_spec (pathOff h (extSgn ε) (extLab e')) (i + 1), ← hfv (i + 1) hj]
          exact hbk _ hv
        rw [pathOff_succ, pathOff_succ, hbk i le_rfl, add_right_inj] at e1
        have hsg : oaiSgn (extSgn ε i) * (h : ℤ) ≠ 0 :=
          mul_ne_zero (by cases extSgn ε i <;> simp [oaiSgn]) (by omega)
        exact_mod_cast mul_left_cancel₀ hsg e1
  funext i
  apply Subtype.ext
  have := key n le_rfl i i.2
  rwa [extLab_of_lt e i.2, extLab_of_lt e' i.2] at this

end

end GelfondSarnak.Morphic
