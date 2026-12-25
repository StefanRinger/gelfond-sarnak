import GelfondSarnak.Morphic.OAIRetainedBlocks
import GelfondSarnak.Morphic.OAIReroot
import Mathlib.Combinatorics.Pigeonhole

/-!
# Few disconnected fixed labels (OAI Lemma 14.5)

OAI, Lemma 14.5: "Among the configurations retained by Lemma 14.3, those with at least `B^{1−2ρ}`
fixed tree primes having multiple active components have total absolute contribution
`O(exp(−B^{1+ε/2}))`."

OAI, proof of Lemma 14.5: "For every such prime choose two blocks meeting distinct whole-tree
active components. There are `O(B^{2ρ})` ordered block pairs, so one pair serves `m ≫ B^{1−4ρ}`
primes. Inside each block, the active set is nonempty and connected. Every edge carrying a fixed
prime has active endpoints after the earlier cuts, and the converse follows from `p ∤ h`. Apply
Lemma 14.4 and then specify the common integer `K = b(c₂) − b(c₁)`, `|K| = O(ℓH)`. Each retained
prime gives the test (14.3). The expression is independent of `p`, since both local paths avoid
it. It involves only earlier retained variables by the lemma. Its nonvanishing follows from
distinctness of the two representatives and the distinct integer offsets of tree vertices. ...
Choose `K` only after the rerooting; its `O(ℓH + 1)` possibilities cost `exp(O(B))`. Although its
original value depends on the labels, fixing it and dropping that defining equation enlarges a
positive sum. The local path expressions then have the required triangular dependence. Retain
their nonzero tests under this enlargement and apply Lemma 13.7."

Test (14.3): `p ∣ K + b(x₂p) − b(c₂) − (b(x₁p) − b(c₁)) ≠ 0`, `K = b(c₂) − b(c₁)`.

For a line with signs `ε`, labels `e`, offsets `b = pathOff h (extSgn ε) (extLab e)`, first-visit
tree `T = lineTree n b` and fixed primes `F = fixedSet`:

* `multiCompSet`: the fixed primes of `S` whose active set has at least two components;
  `DisconnClass`: lines retained by Lemma 14.3 at some residue point `x` (no `oaiK B` edge-disjoint
  gaps, at most `B^ρ` cuts) with at least `B^{1−2ρ}` such primes.
* `disc_two_blocks`, `disc_edge`: a prime with two components has active vertices in two different
  blocks; inside a block an edge carries `p` iff both of its endpoints are active.
* `disc_reroot`: the blocks of Lemma 14.3 (roots `R = {0} ∪ anchors ∪ cuts ∪ H`, anchor spacing
  `Mb = ⌊L/2⌋`, `H` the hitting set of Lemma 14.2) number `|R| ≤ 1 + (n+1)/Mb + #cuts + 2K`; the
  pigeonhole principle over the `|R|²` ordered pairs of blocks and Lemma 14.4
  (`RTree.reroot_two_blocks`) give roots `c₁, c₂`, a family `I` with `(2J + 1)|I| ≥ k + 1`,
  representatives `x₁ p, x₂ p` in disjoint blocks and an order.
* `disc_tests_core`, `disc_tests_exist`: the type 1 step tests (`dvdTest`, via `discTests`) with
  the common offset `K₀ = b(c₂) − b(c₁)` and the oriented steps (`discSteps`) of the paths
  `x₁ p → c₁` and `c₂ → x₂ p`; the displacement telescopes to `b(x₂ p) − b(x₁ p) ≠ 0`, divisible
  by `p`; sorting `I` by the order (`disc_sorted_enum`) makes the first `K` tests triangular.
* `disc_numerics`: `L ≥ 2`, `K (2J + 1) ≤ k + 1` and `|R|² k⁸ < B^{1−2ρ}` for `k = ⌊B^ρ⌋`.
* `disconnClass_small`: OAI Lemma 14.5, via `exceptional_class_small`.

Deviations from the text. The common offset is bounded by `|K₀| ≤ 2 n h ⌊e^B⌋^J` (labels are
products of at most `J` primes of `S`), which costs `exp(O(B log B))` descriptions, instead of
`O(ℓH)`. We use `k = ⌊B^ρ⌋` (so `k⁸ ≤ B^{8ρ}` and `K ≤ k/(2J + 1)` for large `B`) in place of the
exponent `(1 − 4ρ)/8`. The distinctness of the two representatives comes from the disjointness of
the two blocks.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-! ### The class -/

/-- Fixed tree primes of `S` with at least two active components. -/
def multiCompSet (h : ℕ) (B : ℝ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D)
    (x : ℤ) : Finset ℕ :=
  (fixedSet B n (extLab e)).filter fun p => p ∈ bandSet B ∧
    2 ≤ (lineTree n (pathOff h (extSgn ε) (extLab e))).nComp
      (actSet h n (extSgn ε) (extLab e) p x)

/-- The class of OAI Lemma 14.5: retained by Lemma 14.3 (no `K` edge-disjoint gaps, few cuts) but
with at least `B^{1-2ρ}` fixed primes having several active components. -/
def DisconnClass (h : ℕ) (B : ℝ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D) :
    Prop :=
  ∃ x : ℤ, ¬ ManyGaps h B (oaiK B) ε e x ∧
    ((cutEdges h n (extSgn ε) (extLab e) (fixedSet B n (extLab e)) x).card : ℝ) ≤ B ^ oaiRho ∧
    B ^ (1 - 2 * oaiRho) ≤ ((multiCompSet h B ε e x).card : ℝ)

/-! ### Blocks and active vertices -/

/-- If equal values of `g` on `A` only occur on joined vertices and `A` has two components, then
`g` takes two different values on `A`. -/
theorem disc_two_blocks (T : RTree) {A : Finset ℕ} (hA : A ⊆ T.V) (g : ℕ → ℕ)
    (hjoin : ∀ u ∈ A, ∀ v ∈ A, g u = g v → T.Joined A u v) (h2 : 2 ≤ T.nComp A) :
    ∃ u₁ ∈ A, ∃ u₂ ∈ A, g u₁ ≠ g u₂ := by
  by_contra hcon
  push Not at hcon
  have h1 : T.nComp A ≤ (A.image g).card :=
    T.nComp_le hA _ g (fun u hu => Finset.mem_image_of_mem g hu) hjoin
  have h3 : (A.image g).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
    exact hcon u hu v hv
  omega

/-- OAI, proof of Lemma 14.5: inside a block, an edge carries the fixed prime `p` exactly when both
of its endpoints are active. A block edge is not cut, so every fixed prime of its label is lit at
the parent; conversely `p ∣ b(c) − b(par c) = ±h e_{c−1}` and `p > h`. -/
theorem disc_edge {h n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ} {F : Finset ℕ} {x : ℤ}
    {R : Finset ℕ} (hR : 0 ∈ R) (hcutR : cutEdges h n sg lab F x ⊆ R) {p : ℕ} (hpF : p ∈ F)
    (hp : p.Prime) (hhp : h < p) (hlab0 : ∀ i, lab i ≠ 0) {c : ℕ}
    (hc : c ∈ (lineTree n (pathOff h sg lab)).V) (hc0 : c ≠ 0)
    (hblk : (lineTree n (pathOff h sg lab)).blockRoot R ((lineTree n (pathOff h sg lab)).par c) =
      (lineTree n (pathOff h sg lab)).blockRoot R c) :
    (c ∈ actSet h n sg lab p x ∧ (lineTree n (pathOff h sg lab)).par c ∈ actSet h n sg lab p x) ↔
      p ∈ (lab (c - 1)).primeFactors := by
  set T := lineTree n (pathOff h sg lab) with hT
  have hpc := T.par_mem c hc hc0
  constructor
  · rintro ⟨hcA, hpA⟩
    have h1 : (p : ℤ) ∣ x + pathOff h sg lab c := (Finset.mem_filter.1 hcA).2
    have h2 : (p : ℤ) ∣ x + pathOff h sg lab (c - 1) := by
      have := (Finset.mem_filter.1 hpA).2
      rwa [hT, lineTree_par_off] at this
    have hst := lineTree_step (h := h) (sg := sg) (lab := lab) hc0
    rw [Nat.pred_eq_sub_one] at hst
    have h3 : (p : ℤ) ∣ oaiSgn (sg (c - 1)) * (h : ℤ) * (lab (c - 1) : ℤ) := by
      rw [← hst]
      have := dvd_sub h1 h2
      rwa [show x + pathOff h sg lab c - (x + pathOff h sg lab (c - 1)) =
        pathOff h sg lab c - pathOff h sg lab (c - 1) by ring] at this
    have h4 : (p : ℤ) ∣ ((h * lab (c - 1) : ℕ) : ℤ) := by
      push_cast
      cases hs : sg (c - 1) <;> simp only [hs, oaiSgn] at h3 <;>
        simpa [mul_assoc] using h3
    rcases (Nat.Prime.dvd_mul hp).1 (Int.natCast_dvd_natCast.1 h4) with h5 | h5
    · exfalso
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · -- `h = 0`: the offsets of `c` and its parent agree
        have h6 : pathOff h sg lab c = pathOff h sg lab (T.par c) := by
          rw [hT, lineTree_par_off]
          have := hst
          rw [h0] at this
          simp only [CharP.cast_eq_zero, mul_zero, zero_mul] at this
          rw [h0]
          linarith
        have h7 := lineTree_inj hc hpc h6
        have := T.par_lt c hc hc0
        omega
      · exact absurd (Nat.le_of_dvd h0 h5) (not_le.2 hhp)
    · exact Nat.mem_primeFactors.2 ⟨hp, h5, hlab0 _⟩
  · intro hpl
    have hpd : p ∣ lab (c - 1) := Nat.dvd_of_mem_primeFactors hpl
    have hcR : c ∉ R := fun hcR => T.blockRoot_par_ne hR hc hc0 hcR hblk
    have hlit : (p : ℤ) ∣ x + pathOff h sg lab (c - 1) := by
      by_contra hun
      exact hcR (hcutR (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hc0, hc⟩, p, hpF, hpd, hun⟩))
    refine ⟨Finset.mem_filter.2 ⟨hc, dvd_off_child hc0 hpd hlit⟩,
      Finset.mem_filter.2 ⟨hpc, ?_⟩⟩
    rw [hT, lineTree_par_off]
    exact hlit

/-! ### Steps of tree paths -/

/-- The oriented line steps of the tree path from `u` to `v`. -/
def discSteps (n : ℕ) (T : RTree) (u v : ℕ) : Finset (Fin n × Bool) :=
  gapSteps n (T.anc v \ T.anc u) (T.anc u \ T.anc v)

theorem disc_mem_steps {n : ℕ} {T : RTree} {u v : ℕ} {io : Fin n × Bool}
    (hio : io ∈ discSteps n T u v) : (io.1 : ℕ) + 1 ∈ T.pathE u v := by
  have h1 := gapSteps_mem_union hio
  show _ ∈ (T.anc u \ T.anc v) ∪ (T.anc v \ T.anc u)
  rw [Finset.union_comm]; exact h1

theorem disc_card_steps (n : ℕ) (T : RTree) (u v : ℕ) :
    (discSteps n T u v).card ≤ (T.pathE u v).card := by
  have hd : Disjoint (T.anc v \ T.anc u) (T.anc u \ T.anc v) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    exact (Finset.mem_sdiff.1 ha).2 (Finset.mem_sdiff.1 ha').1
  refine (card_gapSteps_le hd).trans ?_
  show _ ≤ ((T.anc u \ T.anc v) ∪ (T.anc v \ T.anc u)).card
  rw [Finset.union_comm]

/-- The displacement along the oriented steps of the tree path from `u` to `v` is
`b(v) − b(u)`. -/
theorem disc_stepDisp (h : ℕ) {n r : ℕ} (sg : ℕ → Bool) (lab : ℕ → ℕ) (ε : Fin n → Bool)
    (hsg : ∀ i : Fin n, sg i = ε i) (s : Fin n → Finset (Fin r)) (f : Fin r → ℕ)
    (hdec : ∀ i : Fin n, ∏ j ∈ s i, f j = lab i) {u v : ℕ}
    (hu : u ∈ (lineTree n (pathOff h sg lab)).V) (hv : v ∈ (lineTree n (pathOff h sg lab)).V) :
    stepDisp h ε s (discSteps n (lineTree n (pathOff h sg lab)) u v) f =
      pathOff h sg lab v - pathOff h sg lab u := by
  set T := lineTree n (pathOff h sg lab) with hT
  have hb0 : pathOff h sg lab 0 = 0 := pathOff_zero h sg lab
  have hpathE : ∀ c' ∈ T.pathE u v, c' ≠ 0 ∧ c' ≤ n := by
    intro c' hc'
    refine ⟨fun h0 => T.zero_not_mem_pathE hu hv (h0 ▸ hc'), ?_⟩
    exact ((mem_lineTree_V (n := n) (b := pathOff h sg lab)).1 (T.pathE_subset_V hu hv hc')).1
  have hterm : ∀ io : Fin n × Bool, stepTerm h ε s f io = (if io.2 then 1 else -1) *
      (pathOff h sg lab ((io.1 : ℕ) + 1) - pathOff h sg lab ((io.1 : ℕ) + 1 - 1)) := by
    intro io
    unfold stepTerm
    rw [Nat.add_sub_cancel, pathOff_succ, hsg io.1]
    have h1 : ∏ j ∈ s io.1, ((f j : ℕ) : ℤ) = (lab io.1 : ℤ) := by
      rw [← hdec io.1]; push_cast; rfl
    rw [h1]
    ring
  have hX : ∀ c' ∈ T.anc v \ T.anc u, c' ≠ 0 ∧ c' ≤ n := fun c' hc' =>
    hpathE c' (Finset.mem_union_right _ hc')
  have hY : ∀ c' ∈ T.anc u \ T.anc v, c' ≠ 0 ∧ c' ≤ n := fun c' hc' =>
    hpathE c' (Finset.mem_union_left _ hc')
  have h1 := gapSteps_sum hX hY (fun w => pathOff h sg lab w - pathOff h sg lab (w - 1))
  have h2 := T.pos_sub_pos (fun w => pathOff h sg lab w - pathOff h sg lab (w - 1)) hu hv
  rw [lineTree_pos hb0 hv, lineTree_pos hb0 hu] at h2
  unfold stepDisp discSteps
  rw [Finset.sum_congr rfl fun io _ => hterm io]
  beta_reduce at h1 h2 ⊢
  rw [h1, h2]

/-! ### Sizes -/

/-- Admissibility is monotone in the logarithmic size. -/
theorem disc_good_mono {r : ℕ} {t : OAITest r} {B M M' : ℝ} (ht : t.Good B M) (hMM : M ≤ M') :
    t.Good B M' where
  modc_ne := ht.modc_ne
  Z_upd := ht.Z_upd
  a_upd := ht.a_upd
  c_upd := ht.c_upd
  logZ := fun f hf hZ => (ht.logZ f hf hZ).trans hMM

theorem disc_log_le {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : 1 ≤ c) :
    Real.log a ≤ Real.log c := by
  rcases ha.lt_or_eq with ha | ha
  · exact Real.log_le_log ha hac
  · rw [← ha, Real.log_zero]; exact Real.log_nonneg hc

/-- Offsets grow at most linearly: `|b(v)| ≤ v h Λ` when all labels are at most `Λ`. -/
theorem disc_abs_pathOff_le (h : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ) {Λ : ℕ}
    (hlab : ∀ i, lab i ≤ Λ) (v : ℕ) : |pathOff h sg lab v| ≤ ((v * h * Λ : ℕ) : ℤ) := by
  induction v with
  | zero => simp [pathOff]
  | succ v ih =>
    rw [pathOff_succ]
    have h1 : |oaiSgn (sg v) * (h : ℤ) * (lab v : ℤ)| ≤ ((h * Λ : ℕ) : ℤ) := by
      rw [abs_mul, abs_mul]
      have : |oaiSgn (sg v)| = 1 := by unfold oaiSgn; split_ifs <;> simp
      rw [this, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlab v) (by positivity)
    calc |pathOff h sg lab v + oaiSgn (sg v) * h * lab v|
        ≤ |pathOff h sg lab v| + |oaiSgn (sg v) * h * lab v| := abs_add_le _ _
      _ ≤ ((v * h * Λ : ℕ) : ℤ) + ((h * Λ : ℕ) : ℤ) := add_le_add ih h1
      _ = (((v + 1) * h * Λ : ℕ) : ℤ) := by push_cast; ring

/-- Labels of an admissible family are at most `⌊e^B⌋^J`. -/
theorem disc_extLab_le {B : ℝ} (hB0 : 0 ≤ B) {D : Finset ℕ} {J : ℕ} (hDok : LabelsOK B D J)
    {n : ℕ} (e : Fin n → D) (i : ℕ) : extLab e i ≤ ⌊Real.exp B⌋₊ ^ J := by
  have hE : 1 ≤ ⌊Real.exp B⌋₊ := Nat.one_le_floor_iff _ |>.2 (Real.one_le_exp hB0)
  by_cases hi : i < n
  · rw [extLab_of_lt e hi]
    obtain ⟨hsq, hS, hcard⟩ := hDok _ (e ⟨i, hi⟩).2
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    calc ∏ p ∈ ((e ⟨i, hi⟩ : D) : ℕ).primeFactors, p
        ≤ ∏ _p ∈ ((e ⟨i, hi⟩ : D) : ℕ).primeFactors, ⌊Real.exp B⌋₊ :=
          Finset.prod_le_prod fun p hp => lt_of_mem_bandSet_exp (hS hp)
      _ = ⌊Real.exp B⌋₊ ^ ((e ⟨i, hi⟩ : D) : ℕ).primeFactors.card := Finset.prod_const _
      _ ≤ _ := Nat.pow_le_pow_right hE hcard
  · simp only [extLab, hi, ↓reduceDIte]
    exact Nat.one_le_pow _ _ hE

/-! ### The tests -/

/-- The type 1 step tests of a description `δ = (K₀, (P_k, sel_k)_k)`: test `j` is
`f(sel) ∣ K₀ + stepDisp(P) ≠ 0` with the data of `δ (j mod K)`. -/
def discTests {n r : ℕ} (h : ℕ) (ε : Fin n → Bool) (s : Fin n → Finset (Fin r)) (K : ℕ)
    (hK : 0 < K) (δ : ℤ × (Fin K → Finset (Fin n × Bool) × Fin r)) (j : ℕ) : OAITest r :=
  dvdTest h ε s (δ.2 (gapIdx K hK j)).1 δ.1 (δ.2 (gapIdx K hK j)).2

/-- `K ≤ |I|` elements of `I` enumerated with nondecreasing `ord`. -/
theorem disc_sorted_enum {I : Finset ℕ} (ord : ℕ → ℕ) {K : ℕ} (hK : K ≤ I.card) :
    ∃ pk : Fin K → ℕ, (∀ k, pk k ∈ I) ∧ Function.Injective pk ∧
      ∀ k l, k < l → ord (pk k) ≤ ord (pk l) := by
  set S : Finset (ℕ ×ₗ ℕ) := I.image fun p => toLex (ord p, p) with hS
  have hinj : Set.InjOn (fun p => toLex (ord p, p)) I := fun a _ b _ hab => by
    have := congrArg (fun z => (ofLex z).2) hab
    simpa using this
  have hcard : S.card = I.card := Finset.card_image_of_injOn hinj
  set emb := S.orderEmbOfFin rfl with hemb
  have hlt : ∀ k : Fin K, (k : ℕ) < S.card := fun k => lt_of_lt_of_le k.2 (hK.trans hcard.symm.le)
  have ht : ∀ k : Fin K, ∃ p ∈ I, toLex (ord p, p) = emb ⟨k, hlt k⟩ := fun k =>
    Finset.mem_image.1 (S.orderEmbOfFin_mem rfl _)
  choose pk hpk hpkt using ht
  refine ⟨pk, hpk, fun k l hkl => ?_, fun k l hkl => ?_⟩
  · have h1 : emb ⟨k, hlt k⟩ = emb ⟨l, hlt l⟩ := by rw [← hpkt k, ← hpkt l, hkl]
    have h2 := congrArg Fin.val (emb.injective h1)
    exact Fin.ext h2
  · have h1 : emb ⟨k, hlt k⟩ < emb ⟨l, hlt l⟩ := emb.strictMono (Fin.mk_lt_mk.2 hkl)
    rw [← hpkt k, ← hpkt l, Prod.Lex.toLex_lt_toLex] at h1
    rcases h1 with h1 | ⟨h1, -⟩
    · exact h1.le
    · exact h1.le

/-- OAI, proof of Lemma 14.5, for an abstract line with roots `c₁, c₂`, a family `I` of primes and
representatives `x₁ p`, `x₂ p` as produced by Lemma 14.4: the tests
`p ∣ K₀ + (b(c₁) − b(x₁ p)) + (b(x₂ p) − b(c₂)) = b(x₂ p) − b(x₁ p) ≠ 0`, with the common offset
`K₀ = b(c₂) − b(c₁)` and the steps of the paths `x₁ p → c₁` and `c₂ → x₂ p`, ordered by `ord`,
form a triangular family of `K` type 1 step tests. -/
theorem disc_tests_core (h : ℕ) {B : ℝ} (hB0 : 0 ≤ B) {n r K J : ℕ} (hK : 0 < K)
    (sg : ℕ → Bool) (lab : ℕ → ℕ) (ε : Fin n → Bool) (hsg : ∀ i : Fin n, sg i = ε i)
    (s : Fin n → Finset (Fin r)) (f : Fin r → ℕ)
    (hs : ∀ (i : Fin n) (j : Fin r), j ∈ s i ↔ f j ∈ (lab i).primeFactors)
    (hsJ : ∀ i, (s i).card ≤ J) (hdec : ∀ i : Fin n, ∏ j ∈ s i, f j = lab i)
    (x : ℤ) (Kmax L : ℕ) (c₁ c₂ : ℕ)
    (hc₁ : c₁ ∈ (lineTree n (pathOff h sg lab)).V) (hc₂ : c₂ ∈ (lineTree n (pathOff h sg lab)).V)
    (hK₀ : |pathOff h sg lab c₂ - pathOff h sg lab c₁| ≤ (Kmax : ℤ))
    (I : Finset ℕ) (x₁ x₂ ord : ℕ → ℕ) (hKI : K ≤ I.card) (hsurj : ∀ p ∈ I, ∃ j, f j = p)
    (hdisj : ∀ p ∈ I, ∀ q ∈ I, Disjoint ((lineTree n (pathOff h sg lab)).pathV c₁ (x₁ p))
      ((lineTree n (pathOff h sg lab)).pathV c₂ (x₂ q)))
    (hI : ∀ p ∈ I, x₁ p ∈ actSet h n sg lab p x ∧ x₂ p ∈ actSet h n sg lab p x ∧
      ((lineTree n (pathOff h sg lab)).pathE c₁ (x₁ p)).card ≤ L ∧
      ((lineTree n (pathOff h sg lab)).pathE c₂ (x₂ p)).card ≤ L ∧
      (∀ c ∈ (lineTree n (pathOff h sg lab)).pathE c₁ (x₁ p), p ∉ (lab (c - 1)).primeFactors ∧
        ∀ q ∈ I, q ∈ (lab (c - 1)).primeFactors → ord q < ord p) ∧
      (∀ c ∈ (lineTree n (pathOff h sg lab)).pathE c₂ (x₂ p), p ∉ (lab (c - 1)).primeFactors ∧
        ∀ q ∈ I, q ∈ (lab (c - 1)).primeFactors → ord q < ord p)) :
    ∃ δ : ℤ × (Fin K → Finset (Fin n × Bool) × Fin r),
      |δ.1| ≤ (Kmax : ℤ) ∧ (∀ k, (δ.2 k).1.card ≤ 2 * L) ∧
      OAITest.Triangular (discTests h ε s K hK δ) K B
        (Real.log (Kmax + 2 * L * h * Real.exp B ^ J + 1)) ∧
      ∀ j, (discTests h ε s K hK δ j).Holds f := by
  set T := lineTree n (pathOff h sg lab) with hT
  set b := pathOff h sg lab with hb
  obtain ⟨pk, hpkI, hpkinj, hpkord⟩ := disc_sorted_enum (I := I) ord hKI
  choose sel hsel using fun k : Fin K => hsurj (pk k) (hpkI k)
  obtain ⟨P, hP⟩ : ∃ P : Fin K → Finset (Fin n × Bool), P = fun k =>
      discSteps n T (x₁ (pk k)) c₁ ∪ discSteps n T c₂ (x₂ (pk k)) := ⟨_, rfl⟩
  have hx₁V : ∀ k, x₁ (pk k) ∈ T.V := fun k => actSet_subset _ x (hI _ (hpkI k)).1
  have hx₂V : ∀ k, x₂ (pk k) ∈ T.V := fun k => actSet_subset _ x (hI _ (hpkI k)).2.1
  -- the edges of the two halves
  have hmemP : ∀ k, ∀ io ∈ P k, (io.1 : ℕ) + 1 ∈ T.pathE c₁ (x₁ (pk k)) ∨
      (io.1 : ℕ) + 1 ∈ T.pathE c₂ (x₂ (pk k)) := by
    intro k io hio
    rw [hP] at hio
    rcases Finset.mem_union.1 hio with h1 | h1
    · left; rw [T.pathE_comm]; exact disc_mem_steps h1
    · right; exact disc_mem_steps h1
  have hdisjP : ∀ k, Disjoint (discSteps n T (x₁ (pk k)) c₁) (discSteps n T c₂ (x₂ (pk k))) := by
    intro k
    rw [Finset.disjoint_left]
    intro io h1 h2
    have e1 := disc_mem_steps h1
    have e2 := disc_mem_steps h2
    rw [T.pathE_comm] at e1
    exact Finset.disjoint_left.1 (hdisj _ (hpkI k) _ (hpkI k)) (Finset.mem_insert_of_mem e1)
      (Finset.mem_insert_of_mem e2)
  have hPcard : ∀ k, (P k).card ≤ 2 * L := by
    intro k
    rw [hP]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := disc_card_steps n T (x₁ (pk k)) c₁
    have h2 := disc_card_steps n T c₂ (x₂ (pk k))
    rw [T.pathE_comm] at h1
    have h3 := (hI _ (hpkI k)).2.2.1
    have h4 := (hI _ (hpkI k)).2.2.2.1
    omega
  -- the selected coordinate avoids the steps
  have hlab_io : ∀ io : Fin n × Bool, lab ((io.1 : ℕ) + 1 - 1) = lab io.1 := fun io => by
    rw [Nat.add_sub_cancel]
  have hselP : ∀ k, sel k ∉ stepCoords s (P k) := by
    intro k hmem
    obtain ⟨io, hio, hj⟩ := Finset.mem_biUnion.1 hmem
    rw [hs, hsel k] at hj
    rcases hmemP k io hio with h1 | h1
    · have := ((hI _ (hpkI k)).2.2.2.2.1 _ h1).1
      rw [hlab_io] at this
      exact this hj
    · have := ((hI _ (hpkI k)).2.2.2.2.2 _ h1).1
      rw [hlab_io] at this
      exact this hj
  -- the displacement
  have hdisp : ∀ k, stepDisp h ε s (P k) f =
      (b c₁ - b (x₁ (pk k))) + (b (x₂ (pk k)) - b c₂) := by
    intro k
    rw [hP]
    unfold stepDisp
    rw [Finset.sum_union (hdisjP k)]
    have e1 := disc_stepDisp h sg lab ε hsg s f hdec (hx₁V k) hc₁
    have e2 := disc_stepDisp h sg lab ε hsg s f hdec hc₂ (hx₂V k)
    unfold stepDisp at e1 e2
    rw [e1, e2]
  -- the tests hold
  have hholds : ∀ k, (dvdTest h ε s (P k) (b c₂ - b c₁) (sel k)).Holds f := by
    intro k
    have hZ := dvdTest_Z h ε s (P k) (b c₂ - b c₁) (sel k) (hselP k) f
    rw [hdisp k] at hZ
    have hZ' : (dvdTest h ε s (P k) (b c₂ - b c₁) (sel k)).Z f = b (x₂ (pk k)) - b (x₁ (pk k)) := by
      rw [hZ]; ring
    have hne : x₁ (pk k) ≠ x₂ (pk k) := by
      intro heq
      have h1 := T.mem_pathV_right hc₁ (hx₁V k)
      have h2 := T.mem_pathV_right hc₂ (hx₂V k)
      have h3 := Finset.disjoint_left.1 (hdisj _ (hpkI k) _ (hpkI k)) h1
      rw [heq] at h3
      exact h3 h2
    show (dvdTest h ε s (P k) (b c₂ - b c₁) (sel k)).Z f ≠ 0 ∧
      ((f (sel k) : ℕ) : ℤ) ∣ (dvdTest h ε s (P k) (b c₂ - b c₁) (sel k)).Z f
    rw [hZ', hsel k]
    refine ⟨sub_ne_zero.2 fun heq => hne (lineTree_inj (hx₁V k) (hx₂V k) heq.symm), ?_⟩
    have h1 := (Finset.mem_filter.1 (hI _ (hpkI k)).1).2
    have h2 := (Finset.mem_filter.1 (hI _ (hpkI k)).2.1).2
    have := dvd_sub h2 h1
    rwa [show x + b (x₂ (pk k)) - (x + b (x₁ (pk k))) = b (x₂ (pk k)) - b (x₁ (pk k)) by ring]
      at this
  refine ⟨(b c₂ - b c₁, fun k => (P k, sel k)), hK₀, hPcard, ?_, fun j => hholds _⟩
  refine triangular_of_coords _ K (fun j => testCoords s (P (gapIdx K hK j))
    (sel (gapIdx K hK j)) (sel (gapIdx K hK j))) ?_ ?_ ?_ ?_
  · intro j _ f₁ f₂ hfg
    exact dvdTest_congr h ε s _ _ _ hfg
  · intro l hl l' hl' hll'
    have h0 : sel (gapIdx K hK l) = sel (gapIdx K hK l') := hll'
    have h1 : pk (gapIdx K hK l) = pk (gapIdx K hK l') := by rw [← hsel, ← hsel, h0]
    have h2 := congrArg Fin.val (hpkinj h1)
    rwa [gapIdx_val_of_lt hK hl, gapIdx_val_of_lt hK hl'] at h2
  · intro j hj l hl hjl hmem
    change sel (gapIdx K hK l) ∈ _ at hmem
    have hlt : gapIdx K hK j < gapIdx K hK l := by
      rw [Fin.lt_def, gapIdx_val_of_lt hK hj, gapIdx_val_of_lt hK hl]; exact hjl
    have hord := hpkord _ _ hlt
    rcases Finset.mem_insert.1 hmem with h1 | hmem
    · have h2 : pk (gapIdx K hK l) = pk (gapIdx K hK j) := by rw [← hsel, ← hsel, h1]
      exact absurd (hpkinj h2) (ne_of_gt hlt)
    rcases Finset.mem_insert.1 hmem with h1 | hmem
    · have h2 : pk (gapIdx K hK l) = pk (gapIdx K hK j) := by rw [← hsel, ← hsel, h1]
      exact absurd (hpkinj h2) (ne_of_gt hlt)
    · obtain ⟨io, hio, hjm⟩ := Finset.mem_biUnion.1 hmem
      rw [hs, hsel] at hjm
      rw [← hlab_io io] at hjm
      rcases hmemP _ io hio with h1 | h1
      · have := ((hI _ (hpkI _)).2.2.2.2.1 _ h1).2 _ (hpkI _) hjm
        omega
      · have := ((hI _ (hpkI _)).2.2.2.2.2 _ h1).2 _ (hpkI _) hjm
        omega
  · intro j _
    refine disc_good_mono (dvdTest_good h ε s (P (gapIdx K hK j)) (b c₂ - b c₁) hB0 hsJ
      (sel (gapIdx K hK j))) (disc_log_le (by positivity) ?_ ?_)
    · have h1 : |((b c₂ - b c₁ : ℤ) : ℝ)| ≤ (Kmax : ℝ) := by
        rw [← Int.cast_abs]; exact_mod_cast hK₀
      have h2 : ((P (gapIdx K hK j)).card : ℝ) ≤ 2 * L := by
        exact_mod_cast hPcard _
      have h3 : 0 ≤ (h : ℝ) * Real.exp B ^ J := by positivity
      nlinarith
    · have : 0 ≤ (Kmax : ℝ) + 2 * L * h * Real.exp B ^ J := by positivity
      linarith

/-! ### Blocks, pigeonhole and rerooting -/

/-- OAI, proof of Lemma 14.5: for a retained line (no `K` edge-disjoint gaps) with many
disconnected fixed primes, the blocks of Lemma 14.3 and the pigeonhole principle give two blocks
shared by more than `k⁸` primes, and Lemma 14.4 supplies roots `c₁, c₂`, a subfamily `I`,
representatives and an order. Here `Mb` is the anchor spacing of the blocks. -/
theorem disc_reroot (h : ℕ) (B : ℝ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D)
    (hhS : ∀ p ∈ bandSet B, h < p) (hlab0 : ∀ i, extLab e i ≠ 0) {J : ℕ}
    (hJ : ∀ i, (extLab e i).primeFactors.card ≤ J) (K k Mb : ℕ) (hMb : 0 < Mb)
    (hML : 2 * Mb ≤ oaiSpecLen B + 2) (x : ℤ) (hng : ¬ ManyGaps h B K ε e x)
    (hnum : (1 + (n + 1) / Mb +
      (cutEdges h n (extSgn ε) (extLab e) (fixedSet B n (extLab e)) x).card + 2 * K) ^ 2 * k ^ 8 <
        (multiCompSet h B ε e x).card) :
    ∃ c₁ c₂ : ℕ, ∃ I ⊆ multiCompSet h B ε e x, ∃ x₁ x₂ ord : ℕ → ℕ,
      c₁ ∈ (lineTree n (pathOff h (extSgn ε) (extLab e))).V ∧
      c₂ ∈ (lineTree n (pathOff h (extSgn ε) (extLab e))).V ∧
      k + 1 ≤ (2 * J + 1) * I.card ∧
      (∀ p ∈ I, ∀ q ∈ I,
        Disjoint ((lineTree n (pathOff h (extSgn ε) (extLab e))).pathV c₁ (x₁ p))
          ((lineTree n (pathOff h (extSgn ε) (extLab e))).pathV c₂ (x₂ q))) ∧
      ∀ p ∈ I, x₁ p ∈ actSet h n (extSgn ε) (extLab e) p x ∧
        x₂ p ∈ actSet h n (extSgn ε) (extLab e) p x ∧
        ((lineTree n (pathOff h (extSgn ε) (extLab e))).pathE c₁ (x₁ p)).card ≤ oaiSpecLen B ∧
        ((lineTree n (pathOff h (extSgn ε) (extLab e))).pathE c₂ (x₂ p)).card ≤ oaiSpecLen B ∧
        (∀ c ∈ (lineTree n (pathOff h (extSgn ε) (extLab e))).pathE c₁ (x₁ p),
          p ∉ (extLab e (c - 1)).primeFactors ∧
          ∀ q ∈ I, q ∈ (extLab e (c - 1)).primeFactors → ord q < ord p) ∧
        (∀ c ∈ (lineTree n (pathOff h (extSgn ε) (extLab e))).pathE c₂ (x₂ p),
          p ∉ (extLab e (c - 1)).primeFactors ∧
          ∀ q ∈ I, q ∈ (extLab e (c - 1)).primeFactors → ord q < ord p) := by
  set T := lineTree n (pathOff h (extSgn ε) (extLab e)) with hT
  set F := fixedSet B n (extLab e) with hF
  set cut := cutEdges h n (extSgn ε) (extLab e) F x with hcut
  set MC := multiCompSet h B ε e x with hMC
  set act : ℕ → Finset ℕ := fun p => actSet h n (extSgn ε) (extLab e) p x with hact
  obtain ⟨H, -, hHcard, hHit⟩ := exists_hitting_of_not_manyGaps h B K ε e x hng
  obtain ⟨s, hs, hsp⟩ := T.exists_sparse_depth_class hMb
  set Anc := T.V.filter fun v => T.depth v % Mb = s with hAnc
  set R := insert 0 (Anc ∪ cut ∪ H) with hRdef
  have hR0 : 0 ∈ R := Finset.mem_insert_self _ _
  have hanch : ∀ v ∈ T.V, T.depth v % Mb = s → v ∈ R := fun v hv hvs =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨hv, hvs⟩)))
  have hcutR : cut ⊆ R := fun c hc =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
  have hHR : H ⊆ R := fun c hc => Finset.mem_insert_of_mem (Finset.mem_union_right _ hc)
  have hRcard : R.card ≤ 1 + Anc.card + cut.card + H.card := by
    calc R.card ≤ (Anc ∪ cut ∪ H).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Anc ∪ cut).card + H.card + 1 := by
          have := Finset.card_union_le (Anc ∪ cut) H; omega
      _ ≤ Anc.card + cut.card + H.card + 1 := by
          have := Finset.card_union_le Anc cut; omega
      _ = _ := by ring
  have hVcard : T.V.card ≤ n + 1 := by
    have : T.V ⊆ Finset.range (n + 1) := fun v hv =>
      Finset.mem_range.2 (by have := (mem_lineTree_V.1 hv).1; omega)
    simpa using Finset.card_le_card this
  have hAncb : Anc.card ≤ (n + 1) / Mb :=
    (Nat.le_div_iff_mul_le hMb).2 (by rw [mul_comm]; omega)
  have hRb : R.card ≤ 1 + (n + 1) / Mb + cut.card + 2 * K := by omega
  -- activity is joined inside blocks
  have hjoin : ∀ p ∈ MC, ∀ u ∈ act p, ∀ v ∈ act p,
      T.blockRoot R u = T.blockRoot R v → T.Joined (act p) u v := by
    intro p hp u hu v hv huv
    have hpF := (Finset.mem_filter.1 hp).1
    have hpS := (Finset.mem_filter.1 hp).2.1
    exact joined_of_blockRoot hR0 hMb hs hML hanch hcutR hHR (hHit p hpF hpS) _ u hu v hv rfl huv
  -- two blocks for each prime with several components
  have htwo : ∀ p ∈ MC, ∃ u₁ u₂, u₁ ∈ act p ∧ u₂ ∈ act p ∧ T.blockRoot R u₁ ≠ T.blockRoot R u₂ := by
    intro p hp
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := disc_two_blocks T (actSet_subset p x) (T.blockRoot R)
      (hjoin p hp) (Finset.mem_filter.1 hp).2.2
    exact ⟨u₁, u₂, hu₁, hu₂, hne⟩
  choose! u₁ u₂ hu₁ hu₂ hne using htwo
  -- the pigeonhole principle over pairs of blocks
  have hmaps : ∀ p ∈ MC, (T.blockRoot R (u₁ p), T.blockRoot R (u₂ p)) ∈ R ×ˢ R := fun p hp =>
    Finset.mem_product.2
      ⟨(Finset.mem_inter.1 (T.blockRoot_mem hR0 (actSet_subset p x (hu₁ p hp)))).2,
        (Finset.mem_inter.1 (T.blockRoot_mem hR0 (actSet_subset p x (hu₂ p hp)))).2⟩
  have hpig : (R ×ˢ R).card * k ^ 8 < MC.card := by
    rw [Finset.card_product]
    calc R.card * R.card * k ^ 8 ≤ (1 + (n + 1) / Mb + cut.card + 2 * K) ^ 2 * k ^ 8 := by
          rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hRb hRb)
      _ < MC.card := hnum
  obtain ⟨⟨r₁, r₂⟩, -, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hpig
  set I := MC.filter fun p => (T.blockRoot R (u₁ p), T.blockRoot R (u₂ p)) = (r₁, r₂) with hI
  have hIMC : I ⊆ MC := Finset.filter_subset _ _
  have hIr : ∀ p ∈ I, T.blockRoot R (u₁ p) = r₁ ∧ T.blockRoot R (u₂ p) = r₂ := fun p hp =>
    Prod.mk.inj (Finset.mem_filter.1 hp).2
  have hr₁₂ : r₁ ≠ r₂ := by
    obtain ⟨p, hp⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨h1, h2⟩ := hIr p hp
    rw [← h1, ← h2]; exact hne p (hIMC hp)
  -- blocks and active sets are path-convex; block edges carry `p` iff both ends are active
  have hBc : ∀ r, ∀ u ∈ T.V.filter (fun v => T.blockRoot R v = r),
      ∀ v ∈ T.V.filter (fun v => T.blockRoot R v = r),
        T.pathV u v ⊆ T.V.filter (fun v => T.blockRoot R v = r) := by
    intro r u hu v hv z hz
    have hu' := Finset.mem_filter.1 hu
    have hv' := Finset.mem_filter.1 hv
    refine Finset.mem_filter.2 ⟨T.pathV_subset_V hu'.1 hv'.1 hz, ?_⟩
    rw [T.pathV_subset_block hR0 hu'.1 hv'.1 (hu'.2.trans hv'.2.symm) hz, hu'.2]
  have hAc : ∀ r, ∀ p ∈ MC, ∀ u ∈ (act p).filter (fun v => T.blockRoot R v = r),
      ∀ v ∈ (act p).filter (fun v => T.blockRoot R v = r),
        T.pathV u v ⊆ (act p).filter (fun v => T.blockRoot R v = r) := by
    intro r p hp u hu v hv z hz
    have hu' := Finset.mem_filter.1 hu
    have hv' := Finset.mem_filter.1 hv
    have huV := actSet_subset p x hu'.1
    have hvV := actSet_subset p x hv'.1
    have hJn := hjoin p hp u hu'.1 v hv'.1 (hu'.2.trans hv'.2.symm)
    refine Finset.mem_filter.2 ⟨hJn hz, ?_⟩
    rw [T.pathV_subset_block hR0 huV hvV (hu'.2.trans hv'.2.symm) hz, hu'.2]
  have hE : ∀ r, ∀ p ∈ MC, ∀ c ∈ T.V.filter (fun v => T.blockRoot R v = r), c ≠ 0 →
      T.par c ∈ T.V.filter (fun v => T.blockRoot R v = r) →
      (c ∈ (act p).filter (fun v => T.blockRoot R v = r) ∧
        T.par c ∈ (act p).filter (fun v => T.blockRoot R v = r) ↔
          p ∈ (extLab e (c - 1)).primeFactors) := by
    intro r p hp c hc hc0 hpc
    have hc' := Finset.mem_filter.1 hc
    have hpc' := Finset.mem_filter.1 hpc
    have hpF := (Finset.mem_filter.1 hp).1
    have hpS := (Finset.mem_filter.1 hp).2.1
    have key := disc_edge (x := x) hR0 hcutR hpF (bandSet_prime hpS) (hhS p hpS) hlab0 hc'.1 hc0
      (hpc'.2.trans hc'.2.symm)
    simpa only [Finset.mem_filter, hc'.2, hpc'.2, and_true, act] using key
  obtain ⟨c₁, hc₁, c₂, hc₂, I', hI'I, x₁, x₂, ord, hk, hgood⟩ :=
    T.reroot_two_blocks J k (fun c => (extLab e (c - 1)).primeFactors) (fun c => hJ (c - 1))
      (T.V.filter fun v => T.blockRoot R v = r₁) (T.V.filter fun v => T.blockRoot R v = r₂)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hBc r₁) (hBc r₂) I
      (fun p => (act p).filter fun v => T.blockRoot R v = r₁)
      (fun p => (act p).filter fun v => T.blockRoot R v = r₂)
      (fun p _ => Finset.filter_subset_filter _ (actSet_subset p x))
      (fun p _ => Finset.filter_subset_filter _ (actSet_subset p x))
      (fun p hp => ⟨u₁ p, Finset.mem_filter.2 ⟨hu₁ p (hIMC hp), (hIr p hp).1⟩⟩)
      (fun p hp => ⟨u₂ p, Finset.mem_filter.2 ⟨hu₂ p (hIMC hp), (hIr p hp).2⟩⟩)
      (fun p hp => hAc r₁ p (hIMC hp)) (fun p hp => hAc r₂ p (hIMC hp))
      (fun p hp => hE r₁ p (hIMC hp)) (fun p hp => hE r₂ p (hIMC hp)) hfib
  have hc₁' := Finset.mem_filter.1 hc₁
  have hc₂' := Finset.mem_filter.1 hc₂
  have hx₁ : ∀ p ∈ I', x₁ p ∈ act p ∧ T.blockRoot R (x₁ p) = r₁ := fun p hp =>
    Finset.mem_filter.1 (hgood p hp).1
  have hx₂ : ∀ p ∈ I', x₂ p ∈ act p ∧ T.blockRoot R (x₂ p) = r₂ := fun p hp =>
    Finset.mem_filter.1 (hgood p hp).2.1
  refine ⟨c₁, c₂, I', hI'I.trans hIMC, x₁, x₂, ord, hc₁'.1, hc₂'.1, hk, ?_, fun p hp => ?_⟩
  · intro p hp q hq
    have hx₁B : x₁ p ∈ T.V.filter fun v => T.blockRoot R v = r₁ :=
      Finset.mem_filter.2 ⟨actSet_subset p x (hx₁ p hp).1, (hx₁ p hp).2⟩
    have hx₂B : x₂ q ∈ T.V.filter fun v => T.blockRoot R v = r₂ :=
      Finset.mem_filter.2 ⟨actSet_subset q x (hx₂ q hq).1, (hx₂ q hq).2⟩
    have hdB : Disjoint (T.V.filter fun v => T.blockRoot R v = r₁)
        (T.V.filter fun v => T.blockRoot R v = r₂) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hr₁₂ ((Finset.mem_filter.1 hv1).2.symm.trans (Finset.mem_filter.1 hv2).2)
    exact Finset.disjoint_of_subset_left (hBc r₁ c₁ hc₁ (x₁ p) hx₁B)
      (Finset.disjoint_of_subset_right (hBc r₂ c₂ hc₂ (x₂ q) hx₂B) hdB)
  · have hx₁V := actSet_subset p x (hx₁ p hp).1
    have hx₂V := actSet_subset p x (hx₂ p hp).1
    have hl₁ := T.card_pathE_block hR0 hMb hs hanch hc₁'.1 hx₁V (hc₁'.2.trans (hx₁ p hp).2.symm)
    have hl₂ := T.card_pathE_block hR0 hMb hs hanch hc₂'.1 hx₂V (hc₂'.2.trans (hx₂ p hp).2.symm)
    refine ⟨(hx₁ p hp).1, (hx₂ p hp).1, by omega, by omega, (hgood p hp).2.2.1,
      (hgood p hp).2.2.2⟩

/-- OAI, proof of Lemma 14.5: a line of the class supplies a triangular family of `K = oaiK B`
type 1 step tests with a common offset `|K₀| ≤ 2 n h ⌊e^B⌋^J` and step sets of size at most
`2L`, holding at its encoded prime values. The numerical inputs are the block count
(`hnum`) and `K (2J + 1) ≤ k + 1`. -/
theorem disc_tests_exist (h : ℕ) {B : ℝ} (hB0 : 0 ≤ B) {D : Finset ℕ} {J : ℕ}
    (hDok : LabelsOK B D J) (hhS : ∀ p ∈ bandSet B, h < p) {n : ℕ} (hK : 0 < oaiK B)
    (k Mb : ℕ) (hMb : 0 < Mb) (hML : 2 * Mb ≤ oaiSpecLen B + 2)
    (hKk : oaiK B * (2 * J + 1) ≤ k + 1)
    (hnum : ∀ c : ℕ, (c : ℝ) ≤ B ^ oaiRho →
      (((1 + (n + 1) / Mb + c + 2 * oaiK B) ^ 2 * k ^ 8 : ℕ) : ℝ) < B ^ (1 - 2 * oaiRho))
    (ε : Fin n → Bool) (e : Fin n → D) (hcl : DisconnClass h B ε e) :
    ∃ δ : ℤ × (Fin (oaiK B) → Finset (Fin n × Bool) × Fin (tupR (labTup e))),
      |δ.1| ≤ ((2 * n * h * ⌊Real.exp B⌋₊ ^ J : ℕ) : ℤ) ∧
      (∀ k, (δ.2 k).1.card ≤ 2 * oaiSpecLen B) ∧
      OAITest.Triangular (discTests h ε (tupShape (labTup e)) (oaiK B) hK δ) (oaiK B) B
        (Real.log (((2 * n * h * ⌊Real.exp B⌋₊ ^ J : ℕ) : ℝ) +
          2 * oaiSpecLen B * h * Real.exp B ^ J + 1)) ∧
      ∀ j, (discTests h ε (tupShape (labTup e)) (oaiK B) hK δ j).Holds (tupF (labTup e)) := by
  obtain ⟨x, hng, hcut, hmc⟩ := hcl
  have hsq : ∀ d ∈ D, Squarefree d := fun d hd => (hDok d hd).1
  have hlab0 : ∀ i, extLab e i ≠ 0 := by
    intro i
    by_cases hi : i < n
    · rw [extLab_of_lt e hi]; exact (hsq _ (e ⟨i, hi⟩).2).ne_zero
    · simp [extLab, hi]
  have hJ : ∀ i, (extLab e i).primeFactors.card ≤ J := by
    intro i
    by_cases hi : i < n
    · rw [extLab_of_lt e hi]; exact (hDok _ (e ⟨i, hi⟩).2).2.2
    · simp [extLab, hi]
  have hnum' : (1 + (n + 1) / Mb +
      (cutEdges h n (extSgn ε) (extLab e) (fixedSet B n (extLab e)) x).card + 2 * oaiK B) ^ 2 *
        k ^ 8 < (multiCompSet h B ε e x).card := by
    have := (hnum _ hcut).trans_le hmc
    exact_mod_cast this
  obtain ⟨c₁, c₂, I, hIMC, x₁, x₂, ord, hc₁, hc₂, hk, hdisj, hI⟩ :=
    disc_reroot h B ε e hhS hlab0 hJ (oaiK B) k Mb hMb hML x hng hnum'
  have hKI : oaiK B ≤ I.card := by
    have h1 := hKk.trans hk
    rw [mul_comm] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hsg : ∀ i : Fin n, extSgn ε i = ε i := fun i => by simp [extSgn]
  have hs : ∀ (i : Fin n) (j : Fin (tupR (labTup e))),
      j ∈ tupShape (labTup e) i ↔ tupF (labTup e) j ∈ (extLab e i).primeFactors := by
    intro i j
    rw [extLab_of_lt e i.2]
    simp only [tupShape, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hdec : ∀ i : Fin n, ∏ j ∈ tupShape (labTup e) i, tupF (labTup e) j = extLab e i := by
    intro i
    have h1 := congrFun (decode_tup (e := labTup e) fun k => hsq _ (e k).2) i
    unfold decode at h1
    rw [h1, extLab_of_lt e i.2]
    rfl
  have hsJ : ∀ i, (tupShape (labTup e) i).card ≤ J := fun i => by
    rw [card_tupShape]; exact (hDok _ (e i).2).2.2
  have hsurj : ∀ p ∈ I, ∃ j, tupF (labTup e) j = p := by
    intro p hp
    have hp' : p ∈ lineSupp n (extLab e) :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 (hIMC hp)).1).1
    rw [lineSupp_extLab] at hp'
    exact tupF_surj _ hp'
  have hc₁n : c₁ ≤ n := (mem_lineTree_V.1 hc₁).1
  have hc₂n : c₂ ≤ n := (mem_lineTree_V.1 hc₂).1
  have hb := disc_abs_pathOff_le h (extSgn ε) (extLab e) (disc_extLab_le hB0 hDok e)
  have hKmax : |pathOff h (extSgn ε) (extLab e) c₂ - pathOff h (extSgn ε) (extLab e) c₁| ≤
      ((2 * n * h * ⌊Real.exp B⌋₊ ^ J : ℕ) : ℤ) := by
    have h3 : c₁ * h * ⌊Real.exp B⌋₊ ^ J ≤ n * h * ⌊Real.exp B⌋₊ ^ J :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc₁n)
    have h4 : c₂ * h * ⌊Real.exp B⌋₊ ^ J ≤ n * h * ⌊Real.exp B⌋₊ ^ J :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc₂n)
    have h5 : ((c₁ * h * ⌊Real.exp B⌋₊ ^ J : ℕ) : ℤ) ≤ ((n * h * ⌊Real.exp B⌋₊ ^ J : ℕ) : ℤ) := by
      exact_mod_cast h3
    have h6 : ((c₂ * h * ⌊Real.exp B⌋₊ ^ J : ℕ) : ℤ) ≤ ((n * h * ⌊Real.exp B⌋₊ ^ J : ℕ) : ℤ) := by
      exact_mod_cast h4
    obtain ⟨h1a, h1b⟩ := abs_le.1 (hb c₁)
    obtain ⟨h2a, h2b⟩ := abs_le.1 (hb c₂)
    have h7 : ((2 * n * h * ⌊Real.exp B⌋₊ ^ J : ℕ) : ℤ) =
        2 * ((n * h * ⌊Real.exp B⌋₊ ^ J : ℕ) : ℤ) := by push_cast; ring
    rw [abs_le, h7]
    constructor <;> linarith
  exact disc_tests_core h hB0 hK (extSgn ε) (extLab e) ε hsg (tupShape (labTup e))
    (tupF (labTup e)) hs hsJ hdec x _ (oaiSpecLen B) c₁ c₂ hc₁ hc₂ hKmax I x₁ x₂ ord hKI hsurj
    hdisj hI

/-! ### Numerics -/

/-- The numerical inputs of OAI Lemma 14.5 for large `B`, with `Y = B^{1/100}`: `L ≥ 2`;
`K (2J + 1) ≤ k + 1` for `k = ⌊B^ρ⌋` (as `K ≤ 2Y`, `2J + 1 ≤ (200 C₀ + 3) Y`, `k + 1 ≥ Y⁵`);
and the block count: with `Mb = ⌊L/2⌋ ≥ Y⁹⁵/4`, at most `cuts ≤ B^ρ` and `K` hitting edges,
`(1 + (n+1)/Mb + cuts + 2K)² k⁸ ≤ (18 Y⁵)² Y⁴⁰ < Y⁹⁰ = B^{1−2ρ}`. -/
theorem disc_numerics (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∀ᶠ B : ℝ in atTop,
    2 ≤ oaiSpecLen B ∧ oaiK B * (2 * oaiJ C₀ B + 1) ≤ ⌊B ^ oaiRho⌋₊ + 1 ∧
    ∀ c : ℕ, (c : ℝ) ≤ B ^ oaiRho →
      (((1 + (oaiEll B + 1) / (oaiSpecLen B / 2) + c + 2 * oaiK B) ^ 2 *
        ⌊B ^ oaiRho⌋₊ ^ 8 : ℕ) : ℝ) < B ^ (1 - 2 * oaiRho) := by
  have hYt : Tendsto (fun B : ℝ => B ^ (1 / 100 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [hYt.eventually_ge_atTop (400 * C₀ + 331), eventually_ge_atTop (1 : ℝ)]
    with B hYB hB1
  set Y := B ^ (1 / 100 : ℝ) with hYdef
  have hB0 : 0 ≤ B := by linarith
  have hpow : ∀ (m : ℕ) (a : ℝ), a = m / 100 → B ^ a = Y ^ m := fun m a ha => by
    rw [hYdef, ← Real.rpow_natCast, ← Real.rpow_mul hB0, ha]; congr 1; ring
  have hY1 : 1 ≤ Y := by linarith
  have hL : B ^ (1 - oaiRho) = Y ^ 95 := hpow 95 _ (by unfold oaiRho; norm_num)
  have hX : B ^ oaiRho = Y ^ 5 := hpow 5 _ (by unfold oaiRho; norm_num)
  have hM : B ^ (1 - 2 * oaiRho) = Y ^ 90 := hpow 90 _ (by unfold oaiRho; norm_num)
  have hB : B = Y ^ 100 := by rw [← hpow 100 1 (by norm_num), Real.rpow_one]
  have hK : (oaiK B : ℝ) ≤ 2 * Y := by
    have h1 : (oaiK B : ℝ) < B ^ (2 * oaiEps) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hB0 _)
    have h2 : B ^ (2 * oaiEps) ≤ Y :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiEps; norm_num)
    linarith
  have hlog : Real.log B ≤ 100 * Y := by
    have := Real.log_le_rpow_div hB0 (show (0 : ℝ) < 1 / 100 by norm_num)
    rw [← hYdef] at this
    linarith
  have hJ : (2 * oaiJ C₀ B + 1 : ℝ) ≤ (200 * C₀ + 3) * Y := by
    have := oaiJ_le (by linarith : (0 : ℝ) ≤ C₀) hB1
    nlinarith
  have hn : (oaiEll B : ℝ) ≤ 2 * B := by
    unfold oaiEll; push_cast; have := Nat.floor_le hB0; linarith
  set k := ⌊B ^ oaiRho⌋₊ with hk
  have hk1 : (k : ℝ) ≤ Y ^ 5 := by rw [← hX]; exact Nat.floor_le (Real.rpow_nonneg hB0 _)
  have hk2 : Y ^ 5 < k + 1 := by rw [← hX]; exact Nat.lt_floor_add_one _
  set L := oaiSpecLen B with hLdef
  have hL1 : Y ^ 95 < L + 1 := by rw [← hL]; exact Nat.lt_floor_add_one _
  have hY95 : 4 ≤ Y ^ 95 := by
    calc (4 : ℝ) ≤ Y := by linarith
      _ ≤ Y ^ 95 := le_self_pow₀ hY1 (by norm_num)
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  refine ⟨hL2, ?_, ?_⟩
  · have h1 : (oaiK B : ℝ) * (2 * oaiJ C₀ B + 1) ≤ 2 * Y * ((200 * C₀ + 3) * Y) :=
      mul_le_mul hK hJ (by positivity) (by positivity)
    have h2 : 2 * (200 * C₀ + 3) * Y ^ 2 ≤ Y ^ 5 := by
      have h3 : 2 * (200 * C₀ + 3) ≤ Y ^ 3 := by
        calc 2 * (200 * C₀ + 3) ≤ Y := by linarith
          _ ≤ Y ^ 3 := le_self_pow₀ hY1 (by norm_num)
      calc 2 * (200 * C₀ + 3) * Y ^ 2 ≤ Y ^ 3 * Y ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = Y ^ 5 := by ring
    have h4 : ((oaiK B * (2 * oaiJ C₀ B + 1) : ℕ) : ℝ) ≤ k + 1 := by
      push_cast; nlinarith
    exact_mod_cast h4
  · intro c hc
    rw [hX] at hc
    set Mb := L / 2 with hMb
    have hMb1 : (L : ℝ) ≤ 2 * Mb + 1 := by
      have : L ≤ 2 * (L / 2) + 1 := by omega
      exact_mod_cast this
    have hMbY : Y ^ 95 / 4 ≤ Mb := by linarith
    have hMb0 : (0 : ℝ) < Mb := by
      have : 0 < Y ^ 95 / 4 := by positivity
      linarith
    have hdiv : (((oaiEll B + 1) / Mb : ℕ) : ℝ) ≤ 12 * Y ^ 5 := by
      refine Nat.cast_div_le.trans ?_
      rw [div_le_iff₀ hMb0]
      push_cast
      have : (oaiEll B : ℝ) + 1 ≤ 3 * Y ^ 100 := by rw [← hB]; linarith
      calc (oaiEll B : ℝ) + 1 ≤ 3 * Y ^ 100 := this
        _ = 12 * Y ^ 5 * (Y ^ 95 / 4) := by ring
        _ ≤ 12 * Y ^ 5 * Mb := mul_le_mul_of_nonneg_left hMbY (by positivity)
    have hA : ((1 + (oaiEll B + 1) / Mb + c + 2 * oaiK B : ℕ) : ℝ) ≤ 18 * Y ^ 5 := by
      push_cast
      have h1 : (1 : ℝ) ≤ Y ^ 5 := one_le_pow₀ hY1
      have h2 : Y ≤ Y ^ 5 := le_self_pow₀ hY1 (by norm_num)
      linarith
    rw [hM]
    calc (((1 + (oaiEll B + 1) / Mb + c + 2 * oaiK B) ^ 2 * k ^ 8 : ℕ) : ℝ)
        = ((1 + (oaiEll B + 1) / Mb + c + 2 * oaiK B : ℕ) : ℝ) ^ 2 * (k : ℝ) ^ 8 := by
          push_cast; ring
      _ ≤ (18 * Y ^ 5) ^ 2 * (Y ^ 5) ^ 8 := by gcongr
      _ = 324 * Y ^ 50 := by ring
      _ < Y ^ 90 := by
          have h1 : (324 : ℝ) < Y ^ 40 := by
            calc (324 : ℝ) < Y := by linarith
              _ ≤ Y ^ 40 := le_self_pow₀ hY1 (by norm_num)
          have h2 : 0 < Y ^ 50 := by positivity
          calc 324 * Y ^ 50 < Y ^ 40 * Y ^ 50 := by nlinarith
            _ = Y ^ 90 := by ring

/-! ### OAI Lemma 14.5 -/

/-- OAI Lemma 14.5. -/
theorem disconnClass_small (h : ℕ) (τ C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      ∑ ε : Fin (oaiEll B) → Bool, ∑ e : Fin (oaiEll B) → D, tInd (DisconnClass h B ε e) *
        resAvg B (kerMaj B (oaiEll B) (extLab e) (pathOff h (extSgn ε) (extLab e))) ≤
      Real.exp (-B ^ (1 + oaiEps / 2)) := by
  have hC : 1 ≤ C₀ + 8 * h + 40 := by
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    linarith
  filter_upwards [exceptional_class_small h τ C₀ (C₀ + 8 * h + 40) hC₀ hC,
    gap_eventually_lt_oaiP0 h, disc_numerics C₀ hC₀,
    eventually_ge_atTop (max (Real.exp 1) (max 5 (2 * C₀ + 3)))] with B hexc hhP hnum hB
  intro H D hD
  have hBe : Real.exp 1 ≤ B := le_trans (le_max_left _ _) hB
  have hB1 : 1 ≤ B := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hBe
  have hB0 : 0 < B := by linarith
  have hL1 : 1 ≤ Real.log B := by
    have := Real.log_le_log (Real.exp_pos 1) hBe
    rwa [Real.log_exp] at this
  have hK : 0 < oaiK B := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hB0 _)
  have hDok := labelsOK_of_admissible hD
  have hhS : ∀ p ∈ bandSet B, h < p := fun p hp => by
    have h1 := oaiP0_lt_of_mem_bandSet' hB1 hp
    exact_mod_cast hhP.trans h1
  obtain ⟨hL2, hKk, hnum3⟩ := hnum
  set n := oaiEll B with hn
  set J := oaiJ C₀ B with hJ
  set L := oaiSpecLen B with hL
  set Kmax : ℕ := 2 * n * h * ⌊Real.exp B⌋₊ ^ J with hKmax
  set Mg : ℝ := Real.log ((Kmax : ℝ) + 2 * L * h * Real.exp B ^ J + 1) with hMg
  -- the descriptions: a common offset and, per test, a step set of size `≤ 2L` and a selected
  -- coordinate
  let stepSets : Finset (Finset (Fin n × Bool)) :=
    (Finset.univ : Finset (Fin n × Bool)).powerset.filter fun A => A.card ≤ 2 * L
  let Δ : (Fin n → Bool) → (r : ℕ) → (Fin n → Finset (Fin r)) →
      Finset (ℤ × (Fin (oaiK B) → Finset (Fin n × Bool) × Fin r)) := fun ε r s =>
    if r ≤ n * J then
      ((Finset.Icc (-(Kmax : ℤ)) Kmax) ×ˢ (Fintype.piFinset fun _ : Fin (oaiK B) =>
        stepSets ×ˢ (Finset.univ : Finset (Fin r)))).filter
          fun δ => OAITest.Triangular (discTests h ε s (oaiK B) hK δ) (oaiK B) B Mg
    else ∅
  have hstep : stepSets.card ≤ (2 * n + 1) ^ (2 * L) := by
    have h1 := gap_card_powerset_le (Finset.univ : Finset (Fin n × Bool)) (2 * L)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
    rw [show 2 * n = n * 2 by ring]
    exact h1
  -- real bounds
  have hnB : (n : ℝ) ≤ 2 * B := by
    rw [hn]; unfold oaiEll; push_cast
    have := Nat.floor_le hB0.le; linarith
  have hLB : (L : ℝ) ≤ B := by
    have h1 : (L : ℝ) ≤ B ^ (1 - oaiRho) := Nat.floor_le (Real.rpow_nonneg hB0.le _)
    have h2 : B ^ (1 - oaiRho) ≤ B ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiRho; norm_num)
    rw [Real.rpow_one] at h2
    linarith
  have hJB : (J : ℝ) ≤ C₀ * Real.log B + 1 := oaiJ_le (by linarith) hB1
  have hE : ((⌊Real.exp B⌋₊ : ℕ) : ℝ) ^ J ≤ Real.exp B ^ J :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos B).le) J
  have hexpJ : 1 ≤ Real.exp B ^ J := one_le_pow₀ (Real.one_le_exp hB0.le)
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hKmaxR : (Kmax : ℝ) ≤ 4 * B * h * Real.exp B ^ J := by
    rw [hKmax]; push_cast
    calc 2 * (n : ℝ) * h * (⌊Real.exp B⌋₊ : ℝ) ^ J ≤ 2 * (2 * B) * h * Real.exp B ^ J := by
          gcongr
      _ = 4 * B * h * Real.exp B ^ J := by ring
  have hexpBJ : Real.exp B ^ J = Real.exp (J * B) := (Real.exp_nat_mul B J).symm
  refine hexc H D hD (fun ε e => DisconnClass h B ε e) (oaiK B) Mg Δ
    (fun ε r s δ => discTests h ε s (oaiK B) hK δ)
    ((2 * Kmax + 1) * (((2 * n + 1) ^ L * (n * J + 1) ^ 2) ^ oaiK B) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hMg]
    refine Real.log_nonneg ?_
    have : 0 ≤ (Kmax : ℝ) + 2 * L * h * Real.exp B ^ J := by positivity
    linarith
  · -- `Mg ≤ log((6Bh + 1) e^{BJ}) ≤ 6Bh + BJ ≤ C B log B`
    have h1 : (2 * L * h : ℝ) * Real.exp B ^ J ≤ 2 * B * h * Real.exp B ^ J := by gcongr
    have harg : (Kmax : ℝ) + 2 * L * h * Real.exp B ^ J + 1 ≤
        (6 * B * h + 1) * Real.exp B ^ J := by nlinarith
    have hpos : 0 < (Kmax : ℝ) + 2 * L * h * Real.exp B ^ J + 1 := by positivity
    have h2 : Mg ≤ Real.log (6 * B * h + 1) + J * B := by
      rw [hMg]
      refine (Real.log_le_log hpos harg).trans_eq ?_
      rw [Real.log_mul (by positivity) (by positivity), hexpBJ, Real.log_exp]
    have h3 : Real.log (6 * B * h + 1) ≤ 6 * B * h := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 * B * h + 1 by positivity)
      linarith
    have h4 : (J : ℝ) * B ≤ C₀ * B * Real.log B + B := by nlinarith
    have h5 : B * h ≤ B * h * Real.log B :=
      le_mul_of_one_le_right (by positivity) hL1
    have h6 : B ≤ B * Real.log B := le_mul_of_one_le_right hB0.le hL1
    have h7 : 0 ≤ B * h * Real.log B := by positivity
    have h8 : 0 ≤ B * Real.log B := by positivity
    nlinarith
  · exact Nat.le_ceil _
  · -- `Dmax ≤ (8Bh + 1) e^{BJ} · exp(32 B log² B) ≤ exp(C B log² B)`
    have hX := gap_Dmax_le hC₀ hB
    have h1 : ((2 * Kmax + 1 : ℕ) : ℝ) ≤ Real.exp (8 * B * h + J * B) := by
      push_cast
      have h2 : 8 * B * h + 1 ≤ Real.exp (8 * B * h) := by
        have := Real.add_one_le_exp (8 * B * h); linarith
      rw [Real.exp_add, ← hexpBJ]
      have h3 : 0 ≤ 8 * B * h := by positivity
      nlinarith
    have hsq : 0 ≤ B * Real.log B ^ 2 := by positivity
    have hll : B * Real.log B ≤ B * Real.log B ^ 2 := by
      have : Real.log B ≤ Real.log B ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hB0.le
    have h5 : B * h ≤ B * h * Real.log B ^ 2 :=
      le_mul_of_one_le_right (by positivity) (by nlinarith)
    have h6 : B ≤ B * Real.log B ^ 2 := le_mul_of_one_le_right hB0.le (by nlinarith)
    have h4 : (J : ℝ) * B ≤ C₀ * (B * Real.log B) + B := by nlinarith
    have h7 : 0 ≤ B * h * Real.log B ^ 2 := by positivity
    calc (((2 * Kmax + 1) * (((2 * n + 1) ^ L * (n * J + 1) ^ 2) ^ oaiK B) ^ 2 : ℕ) : ℝ)
        = ((2 * Kmax + 1 : ℕ) : ℝ) *
            ((((2 * n + 1) ^ L * (n * J + 1) ^ 2) ^ oaiK B : ℕ) : ℝ) ^ 2 := by push_cast; ring
      _ ≤ Real.exp (8 * B * h + J * B) * Real.exp (16 * B * Real.log B ^ 2) ^ 2 := by
          gcongr
      _ = Real.exp (8 * B * h + J * B + 32 * B * Real.log B ^ 2) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((C₀ + 8 * h + 40) * B * Real.log B ^ 2) := by
          apply Real.exp_le_exp.2
          have : C₀ * (B * Real.log B) ≤ C₀ * (B * Real.log B ^ 2) :=
            mul_le_mul_of_nonneg_left hll (by linarith)
          linarith
  · intro ε r s δ hδ
    simp only [Δ] at hδ
    split_ifs at hδ with hr
    · exact (Finset.mem_filter.1 hδ).2
    · exact absurd hδ (Finset.notMem_empty _)
  · intro ε r s
    simp only [Δ]
    split_ifs with hr
    · refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.card_product, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
      have hIcc : (Kmax + 1 - -(Kmax : ℤ)).toNat = 2 * Kmax + 1 := by omega
      rw [hIcc]
      refine Nat.mul_le_mul_left _ ?_
      rw [← pow_mul, mul_comm (oaiK B) 2, pow_mul]
      refine Nat.pow_le_pow_left ?_ _
      calc stepSets.card * r ≤ (2 * n + 1) ^ (2 * L) * (n * J + 1) ^ 4 := by
            refine Nat.mul_le_mul hstep ?_
            calc r ≤ n * J + 1 := by omega
              _ ≤ (n * J + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
        _ = ((2 * n + 1) ^ L * (n * J + 1) ^ 2) ^ 2 := by ring
    · simp
  · intro ε e hcl
    obtain ⟨δ, hδ1, hcard, htri, hholds⟩ := disc_tests_exist h hB0.le hDok hhS hK
      ⌊B ^ oaiRho⌋₊ (L / 2) (by omega) (by omega) hKk hnum3 ε e hcl
    refine ⟨δ, ?_, fun j _ => hholds j⟩
    have hr : tupR (labTup e) ≤ n * J :=
      tupR_le fun k => (hDok _ (e k).2).2.2
    simp only [Δ, hr, ↓reduceIte, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨⟨Finset.mem_Icc.2 (abs_le.1 hδ1), fun k => ?_⟩, htri⟩
    simp only [Finset.mem_univ, and_true, stepSets, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    exact hcard k

end

end GelfondSarnak.Morphic
