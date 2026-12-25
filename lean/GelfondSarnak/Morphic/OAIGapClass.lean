import GelfondSarnak.Morphic.OAIActivity
import GelfondSarnak.Morphic.OAIStepGood
import GelfondSarnak.Morphic.OAIExceptionalClass

/-!
# The gap class of OAI Lemma 14.3

OAI, proof of Lemma 14.3: "If there are `t₀` edge-disjoint gaps, choose a nonfixed prime `q` on
each. Each chosen prime occurs once on the full line, hence nowhere on the other selected gaps.
The displacement of its gap is linear in `q` modulo the corresponding fixed prime `p`, with
coefficient `±h` times the other prime factors of that edge. This coefficient is invertible
modulo `p`, since the gap is `p`-free and `p ∤ h`. The selected constraints do not involve one
another's variables. Their paths and variables have the description cost of Lemma 13.7, which
discards this class."

For a line with signs `ε`, labels `e`, offsets `b = pathOff h (extSgn ε) (extLab e)` and
first-visit tree `T = lineTree n b`:

* `fixedSet`: the fixed primes (core primes and primes occurring at least twice);
  `NoFixedQual`: no primitive specification supported on the fixed primes qualifies at a tree
  vertex; `ManyGaps`: `K` pairwise edge-disjoint gaps (`IsGap`) for fixed primes of `S`;
  `GapClass`: both, with `K = oaiK B = ⌈B^{2ε}⌉`.
* `gapSteps`: the oriented line steps of a tree path; `gapSteps_sum`: the displacement along
  them telescopes to `b(v) − b(u)`.
* `gap_tests_exist`: a line of the gap class supplies a triangular family of `K` type 2 step
  tests (`linTest`), one per gap: the selected variable is a nonfixed prime `q` on the gap, the
  modulus is the fixed prime `p` of the gap, and the steps are those of the gap path.
* `gap_Dmax_le`: the description count `((2n+1)^L (nJ+1)^2)^K ≤ exp(16 B log² B)`.
* `gapClass_small`: OAI Lemma 14.3, the gap class has total absolute contribution at most
  `exp(−B^{1+ε/2})` (via `exceptional_class_small`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-! ### The class -/

/-- The fixed primes of a line: its core primes and its primes occurring at least twice. -/
def fixedSet (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) : Finset ℕ :=
  (lineSupp n lab).filter fun p => p ∈ coreBand B ∨ 2 ≤ (occ n lab p).card

/-- No primitive specification supported on the fixed primes qualifies at a tree vertex. -/
def NoFixedQual (h : ℕ) (B : ℝ) (D : Finset ℕ) {n : ℕ} (ε : Fin n → Bool) (e : Fin n → D)
    (x : ℤ) : Prop :=
  ∀ τ : PathSpec, τ.Valid h B (oaiSpecLen B) D → τ.Primitive h B (oaiSpecLen B) D →
    τ.supp ⊆ fixedSet B n (extLab e) →
    ∀ w ∈ (lineTree n (pathOff h (extSgn ε) (extLab e))).V,
      ¬ τ.Qual h (x + pathOff h (extSgn ε) (extLab e) w)

/-- `K` pairwise edge-disjoint gaps for fixed primes of `S`. -/
def ManyGaps (h : ℕ) (B : ℝ) (K : ℕ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D)
    (x : ℤ) : Prop :=
  ∃ g : Fin K → ℕ × ℕ × ℕ,
    (∀ k, (g k).1 ∈ fixedSet B n (extLab e) ∧ (g k).1 ∈ bandSet B ∧
      IsGap h n (extSgn ε) (extLab e) (fixedSet B n (extLab e)) (oaiSpecLen B) (g k).1 x
        (g k).2.1 (g k).2.2) ∧
    ∀ k k', k ≠ k' → Disjoint
      ((lineTree n (pathOff h (extSgn ε) (extLab e))).pathE (g k).2.1 (g k).2.2)
      ((lineTree n (pathOff h (extSgn ε) (extLab e))).pathE (g k').2.1 (g k').2.2)

/-- The number of tests used: `⌈B^{2ε}⌉`. -/
def oaiK (B : ℝ) : ℕ := ⌈B ^ (2 * oaiEps)⌉₊

/-- The gap class of OAI Lemma 14.3. -/
def GapClass (h : ℕ) (B : ℝ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D) : Prop :=
  ∃ x : ℤ, NoFixedQual h B D ε e x ∧ ManyGaps h B (oaiK B) ε e x

/-! ### Counting step sets -/

/-- `#{A ⊆ U : |A| ≤ L} ≤ (|U| + 1)^L` for finsets of any type. -/
theorem gap_card_powerset_le {α : Type*} [DecidableEq α] (U : Finset α) (L : ℕ) :
    (U.powerset.filter fun A => A.card ≤ L).card ≤ (U.card + 1) ^ L := by
  have hsub : U.powerset.filter (fun A => A.card ≤ L) ⊆
      (Finset.range (L + 1)).biUnion fun k => U.powersetCard k := by
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    exact Finset.mem_biUnion.2 ⟨A.card, Finset.mem_range.2 (by omega),
      Finset.mem_powersetCard.2 ⟨hA.1, rfl⟩⟩
  calc (U.powerset.filter fun A => A.card ≤ L).card
      ≤ ((Finset.range (L + 1)).biUnion fun k => U.powersetCard k).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (L + 1), (U.powersetCard k).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (L + 1), U.card ^ k * 1 ^ (L - k) * L.choose k := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.card_powersetCard, one_pow, mul_one]
        have h1 := Nat.choose_le_pow U.card k
        have h2 : 1 ≤ L.choose k := Nat.choose_pos (by have := Finset.mem_range.1 hk; omega)
        calc U.card.choose k ≤ U.card ^ k := h1
          _ = U.card ^ k * 1 := (mul_one _).symm
          _ ≤ U.card ^ k * L.choose k := Nat.mul_le_mul_left _ h2
    _ = (U.card + 1) ^ L := (add_pow _ _ _).symm

/-! ### Oriented steps of a tree path -/

/-- The oriented line steps of a tree path: `(c − 1, forward)` for `c ∈ X` and
`(c − 1, backward)` for `c ∈ Y` (for the path `u → v`: `X = anc v ∖ anc u`,
`Y = anc u ∖ anc v`). -/
def gapSteps (n : ℕ) (X Y : Finset ℕ) : Finset (Fin n × Bool) :=
  (Finset.univ.filter fun io : Fin n × Bool => io.2 = true ∧ (io.1 : ℕ) + 1 ∈ X) ∪
    (Finset.univ.filter fun io : Fin n × Bool => io.2 = false ∧ (io.1 : ℕ) + 1 ∈ Y)

theorem mem_gapSteps {n : ℕ} {X Y : Finset ℕ} {io : Fin n × Bool} :
    io ∈ gapSteps n X Y ↔
      (io.2 = true ∧ (io.1 : ℕ) + 1 ∈ X) ∨ (io.2 = false ∧ (io.1 : ℕ) + 1 ∈ Y) := by
  simp [gapSteps]

theorem gapSteps_mem_union {n : ℕ} {X Y : Finset ℕ} {io : Fin n × Bool}
    (hio : io ∈ gapSteps n X Y) : (io.1 : ℕ) + 1 ∈ X ∪ Y := by
  rcases mem_gapSteps.1 hio with ⟨-, h⟩ | ⟨-, h⟩
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ h

theorem card_gapSteps_le {n : ℕ} {X Y : Finset ℕ} (hXY : Disjoint X Y) :
    (gapSteps n X Y).card ≤ (X ∪ Y).card := by
  refine Finset.card_le_card_of_injOn (fun io => (io.1 : ℕ) + 1)
    (fun io hio => gapSteps_mem_union (Finset.mem_coe.1 hio)) ?_
  intro a ha a' ha' haa
  simp only at haa
  have h1 : a.1 = a'.1 := Fin.ext (by omega)
  have ha1 := mem_gapSteps.1 (Finset.mem_coe.1 ha)
  have ha2 := mem_gapSteps.1 (Finset.mem_coe.1 ha')
  rw [← haa] at ha2
  refine Prod.ext h1 ?_
  rcases ha1 with ⟨h2, hX⟩ | ⟨h2, hY⟩ <;> rcases ha2 with ⟨h3, hX'⟩ | ⟨h3, hY'⟩
  · rw [h2, h3]
  · exact absurd hY' (Finset.disjoint_left.1 hXY hX)
  · exact absurd hY (Finset.disjoint_left.1 hXY hX')
  · rw [h2, h3]

/-- The signed displacement along the steps telescopes:
`∑_{(i,o)} ±φ(i + 1) = ∑_{c∈X} φ c − ∑_{c∈Y} φ c`. -/
theorem gapSteps_sum {n : ℕ} {X Y : Finset ℕ} (hX : ∀ c ∈ X, c ≠ 0 ∧ c ≤ n)
    (hY : ∀ c ∈ Y, c ≠ 0 ∧ c ≤ n) (φ : ℕ → ℤ) :
    ∑ io ∈ gapSteps n X Y, (if io.2 then 1 else -1) * φ ((io.1 : ℕ) + 1) =
      ∑ c ∈ X, φ c - ∑ c ∈ Y, φ c := by
  unfold gapSteps
  rw [Finset.sum_union]
  · have e1 : ∑ io ∈ Finset.univ.filter (fun io : Fin n × Bool => io.2 = true ∧
          (io.1 : ℕ) + 1 ∈ X), (if io.2 then 1 else -1) * φ ((io.1 : ℕ) + 1) =
        ∑ c ∈ X, φ c := by
      refine Finset.sum_bij (fun io _ => (io.1 : ℕ) + 1) ?_ ?_ ?_ ?_
      · intro io hio; exact (Finset.mem_filter.1 hio).2.2
      · intro a ha a' ha' haa
        have h2 := (Finset.mem_filter.1 ha).2.1
        have h3 := (Finset.mem_filter.1 ha').2.1
        exact Prod.ext (Fin.ext (by omega)) (by rw [h2, h3])
      · intro c hc
        obtain ⟨hc0, hcn⟩ := hX c hc
        refine ⟨(⟨c - 1, by omega⟩, true), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ?_⟩, ?_⟩
        · simp only; rw [show c - 1 + 1 = c by omega]; exact hc
        · simp only; omega
      · intro io hio
        rw [(Finset.mem_filter.1 hio).2.1]
        simp
    have e2 : ∑ io ∈ Finset.univ.filter (fun io : Fin n × Bool => io.2 = false ∧
          (io.1 : ℕ) + 1 ∈ Y), (if io.2 then 1 else -1) * φ ((io.1 : ℕ) + 1) =
        -∑ c ∈ Y, φ c := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun io _ => (io.1 : ℕ) + 1) ?_ ?_ ?_ ?_
      · intro io hio; exact (Finset.mem_filter.1 hio).2.2
      · intro a ha a' ha' haa
        have h2 := (Finset.mem_filter.1 ha).2.1
        have h3 := (Finset.mem_filter.1 ha').2.1
        exact Prod.ext (Fin.ext (by omega)) (by rw [h2, h3])
      · intro c hc
        obtain ⟨hc0, hcn⟩ := hY c hc
        refine ⟨(⟨c - 1, by omega⟩, false), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ?_⟩, ?_⟩
        · simp only; rw [show c - 1 + 1 = c by omega]; exact hc
        · simp only; omega
      · intro io hio
        rw [(Finset.mem_filter.1 hio).2.1]
        simp
    rw [e1, e2]
    ring
  · rw [Finset.disjoint_left]
    intro io h1 h2
    have a1 := (Finset.mem_filter.1 h1).2.1
    have a2 := (Finset.mem_filter.1 h2).2.1
    rw [a1] at a2
    exact Bool.noConfusion a2

/-! ### The tests -/

/-- The index `j mod K` in `Fin K`. -/
def gapIdx (K : ℕ) (hK : 0 < K) (j : ℕ) : Fin K := ⟨j % K, Nat.mod_lt j hK⟩

theorem gapIdx_val_of_lt {K : ℕ} (hK : 0 < K) {j : ℕ} (hj : j < K) :
    (gapIdx K hK j : ℕ) = j := Nat.mod_eq_of_lt hj

/-- The step tests of a description `δ`: test `j` is the type 2 test of OAI Lemma 13.7 with the
steps, selected coordinate and modulus coordinate recorded in `δ (j mod K)`. -/
def gapTests {n r : ℕ} (h : ℕ) (ε : Fin n → Bool) (s : Fin n → Finset (Fin r)) (K : ℕ)
    (hK : 0 < K) (δ : Fin K → Finset (Fin n × Bool) × Fin r × Fin r) (j : ℕ) : OAITest r :=
  linTest h ε s (δ (gapIdx K hK j)).1 0 (δ (gapIdx K hK j)).2.1 (δ (gapIdx K hK j)).2.2

/-- A type 2 step test with `K₀ = 0` holds when its modulus does not divide the coefficient and
divides the displacement. -/
theorem gap_linTest_holds {ℓ r : ℕ} (h : ℕ) (ε : Fin ℓ → Bool) (s : Fin ℓ → Finset (Fin r))
    (P : Finset (Fin ℓ × Bool)) (sel modc : Fin r) (f : Fin r → ℕ)
    (ha : ¬ ((f modc : ℕ) : ℤ) ∣ (linTest h ε s P 0 sel modc).a f)
    (hd : ((f modc : ℕ) : ℤ) ∣ stepDisp h ε s P f) :
    (linTest h ε s P 0 sel modc).Holds f := by
  have hlin := linTest_lin h ε s P 0 sel modc f
  rw [zero_add] at hlin
  show ¬ ((f modc : ℕ) : ℤ) ∣ (linTest h ε s P 0 sel modc).a f ∧
    ((f modc : ℕ) : ℤ) ∣ (linTest h ε s P 0 sel modc).a f * ((f sel : ℕ) : ℤ) +
      (linTest h ε s P 0 sel modc).c f
  rw [hlin]
  exact ⟨ha, hd⟩

/-! ### The tests supplied by a line of the gap class -/

/-- OAI, proof of Lemma 14.3, for an abstract line: `K` edge-disjoint gaps with no qualifying
fixed primitive specification supply a triangular family of `K` type 2 step tests. The line has
signs `sg`, labels `lab`, and its prime values are recorded by `f : Fin r → ℕ` with shape `s`. -/
theorem gap_tests_core (h : ℕ) {B : ℝ} {D : Finset ℕ} {L n r K : ℕ} (hK : 0 < K)
    (hhS : ∀ p ∈ bandSet B, h < p) (hsq : ∀ d ∈ D, Squarefree d)
    (sg : ℕ → Bool) (lab : ℕ → ℕ) (hDl : ∀ i < n, lab i ∈ D)
    (ε : Fin n → Bool) (hsg : ∀ i : Fin n, sg i = ε i)
    (s : Fin n → Finset (Fin r)) (f : Fin r → ℕ)
    (hs : ∀ (i : Fin n) (j : Fin r), j ∈ s i ↔ f j ∈ (lab i).primeFactors)
    (hdec : ∀ i : Fin n, ∏ j ∈ s i, f j = lab i)
    (hsurj : ∀ p ∈ lineSupp n lab, ∃ j, f j = p) (x : ℤ)
    (hZ : ∀ τ : PathSpec, τ.Valid h B L D → τ.Primitive h B L D → τ.supp ⊆ fixedSet B n lab →
      ∀ w ∈ (lineTree n (pathOff h sg lab)).V, ¬ τ.Qual h (x + pathOff h sg lab w))
    (g : Fin K → ℕ × ℕ × ℕ)
    (hg : ∀ k, (g k).1 ∈ fixedSet B n lab ∧ (g k).1 ∈ bandSet B ∧
      IsGap h n sg lab (fixedSet B n lab) L (g k).1 x (g k).2.1 (g k).2.2)
    (hdisj : ∀ k k', k ≠ k' → Disjoint
      ((lineTree n (pathOff h sg lab)).pathE (g k).2.1 (g k).2.2)
      ((lineTree n (pathOff h sg lab)).pathE (g k').2.1 (g k').2.2)) :
    ∃ δ : Fin K → Finset (Fin n × Bool) × Fin r × Fin r,
      (∀ k, (δ k).1.card ≤ L) ∧ OAITest.Triangular (gapTests h ε s K hK δ) K B 0 ∧
      ∀ j, (gapTests h ε s K hK δ j).Holds f := by
  set T := lineTree n (pathOff h sg lab) with hT
  set F := fixedSet B n lab with hF
  have hb0 : pathOff h sg lab 0 = 0 := pathOff_zero h sg lab
  -- a nonfixed prime on each gap
  have key : ∀ k : Fin K, ∃ c ∈ T.pathE (g k).2.1 (g k).2.2,
      ∃ q ∈ (lab (c - 1)).primeFactors, q ∉ F :=
    fun k => gap_has_nonfixed hDl hsq (hg k).1 (hg k).2.1 hZ (hg k).2.2
  choose c hcE q hqc hqF using key
  have hgap : ∀ k, IsGap h n sg lab F L (g k).1 x (g k).2.1 (g k).2.2 := fun k => (hg k).2.2
  have hu : ∀ k, (g k).2.1 ∈ actSet h n sg lab (g k).1 x := fun k => by
    obtain ⟨h1, -⟩ := hgap k; exact h1
  have hv : ∀ k, (g k).2.2 ∈ actSet h n sg lab (g k).1 x := fun k => by
    obtain ⟨-, h1, -⟩ := hgap k; exact h1
  have huV : ∀ k, (g k).2.1 ∈ T.V := fun k => actSet_subset _ x (hu k)
  have hvV : ∀ k, (g k).2.2 ∈ T.V := fun k => actSet_subset _ x (hv k)
  have hpathE : ∀ k, ∀ c' ∈ T.pathE (g k).2.1 (g k).2.2, c' ≠ 0 ∧ c' ≤ n := by
    intro k c' hc'
    refine ⟨fun h0 => T.zero_not_mem_pathE (huV k) (hvV k) (h0 ▸ hc'), ?_⟩
    exact ((mem_lineTree_V (n := n) (b := pathOff h sg lab)).1
      (T.pathE_subset_V (huV k) (hvV k) hc')).1
  have hcn : ∀ k, c k - 1 < n := fun k => by
    have h1 := (hpathE k _ (hcE k)).1
    have h2 := (hpathE k _ (hcE k)).2
    omega
  -- each chosen prime occurs exactly once on the line
  have hqS : ∀ k, q k ∈ lineSupp n lab := fun k =>
    Finset.mem_biUnion.2 ⟨c k - 1, Finset.mem_range.2 (hcn k), hqc k⟩
  have huniq : ∀ k, ∀ i < n, q k ∣ lab i → i = c k - 1 := by
    intro k i hi hqi
    have hocc : (occ n lab (q k)).card ≤ 1 := by
      by_contra hcon
      exact hqF k (Finset.mem_filter.2 ⟨hqS k, Or.inr (by omega)⟩)
    exact Finset.card_le_one.1 hocc i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hqi⟩)
      (c k - 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (hcn k),
        Nat.dvd_of_mem_primeFactors (hqc k)⟩)
  have hpS : ∀ k, (g k).1 ∈ lineSupp n lab := fun k => (Finset.mem_filter.1 (hg k).1).1
  choose sel hsel using fun k => hsurj _ (hqS k)
  choose modc hmodc using fun k => hsurj _ (hpS k)
  have hpprime : ∀ k, ((g k).1).Prime := fun k => bandSet_prime (hg k).2.1
  have hpu : ∀ k, ((g k).1 : ℤ) ∣ x + pathOff h sg lab (g k).2.1 := fun k =>
    (Finset.mem_filter.1 (hu k)).2
  have hpv : ∀ k, ((g k).1 : ℤ) ∣ x + pathOff h sg lab (g k).2.2 := fun k =>
    (Finset.mem_filter.1 (hv k)).2
  have hnop : ∀ k, ∀ c' ∈ T.pathE (g k).2.1 (g k).2.2, ¬ (g k).1 ∣ lab (c' - 1) := fun k =>
    gap_no_p_edge (hg k).1 (hgap k)
  have hh0 : h ≠ 0 := by
    intro h0
    have hcV := T.pathE_subset_V (huV ⟨0, hK⟩) (hvV ⟨0, hK⟩) (hcE ⟨0, hK⟩)
    have h1 := lineTree_inj hcV T.zero_mem (by subst h0; simp [pathOff])
    exact (hpathE _ _ (hcE ⟨0, hK⟩)).1 h1
  -- the steps of each gap path
  obtain ⟨P, hP⟩ : ∃ P : Fin K → Finset (Fin n × Bool), P = fun k =>
      gapSteps n (T.anc (g k).2.2 \ T.anc (g k).2.1) (T.anc (g k).2.1 \ T.anc (g k).2.2) :=
    ⟨_, rfl⟩
  have hPE : ∀ k, ∀ io ∈ P k, (io.1 : ℕ) + 1 ∈ T.pathE (g k).2.1 (g k).2.2 := by
    intro k io hio
    rw [hP] at hio
    have h1 := gapSteps_mem_union hio
    show _ ∈ (T.anc (g k).2.1 \ T.anc (g k).2.2) ∪ (T.anc (g k).2.2 \ T.anc (g k).2.1)
    rw [Finset.union_comm]; exact h1
  have hPcard : ∀ k, (P k).card ≤ L := by
    intro k
    rw [hP]
    have hd : Disjoint (T.anc (g k).2.2 \ T.anc (g k).2.1)
        (T.anc (g k).2.1 \ T.anc (g k).2.2) := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      exact (Finset.mem_sdiff.1 ha).2 (Finset.mem_sdiff.1 ha').1
    refine (card_gapSteps_le hd).trans ?_
    obtain ⟨-, -, -, -, hL, -⟩ := hgap k
    rw [Finset.union_comm]; exact hL
  -- the displacement along the steps
  have hterm : ∀ io : Fin n × Bool, stepTerm h ε s f io = (if io.2 then 1 else -1) *
      (pathOff h sg lab ((io.1 : ℕ) + 1) - pathOff h sg lab ((io.1 : ℕ) + 1 - 1)) := by
    intro io
    unfold stepTerm
    rw [Nat.add_sub_cancel, pathOff_succ, hsg io.1]
    have h1 : ∏ j ∈ s io.1, ((f j : ℕ) : ℤ) = (lab io.1 : ℤ) := by
      rw [← hdec io.1]; push_cast; rfl
    rw [h1]
    ring
  have hdisp : ∀ k, stepDisp h ε s (P k) f =
      pathOff h sg lab (g k).2.2 - pathOff h sg lab (g k).2.1 := by
    intro k
    have hX : ∀ c' ∈ T.anc (g k).2.2 \ T.anc (g k).2.1, c' ≠ 0 ∧ c' ≤ n := fun c' hc' =>
      hpathE k c' (Finset.mem_union_right _ hc')
    have hY : ∀ c' ∈ T.anc (g k).2.1 \ T.anc (g k).2.2, c' ≠ 0 ∧ c' ≤ n := fun c' hc' =>
      hpathE k c' (Finset.mem_union_left _ hc')
    have h1 := gapSteps_sum hX hY (fun w => pathOff h sg lab w - pathOff h sg lab (w - 1))
    have h2 := T.pos_sub_pos (fun w => pathOff h sg lab w - pathOff h sg lab (w - 1))
      (huV k) (hvV k)
    rw [lineTree_pos hb0 (hvV k), lineTree_pos hb0 (huV k)] at h2
    unfold stepDisp
    rw [Finset.sum_congr rfl fun io _ => hterm io, hP]
    beta_reduce at h1 h2 ⊢
    rw [h1, h2]
  -- the coefficient of the selected variable
  have hfilt : ∀ k, ∃ io₀ : Fin n × Bool, (P k).filter (fun io => sel k ∈ s io.1) = {io₀} ∧
      (io₀.1 : ℕ) = c k - 1 := by
    intro k
    have hck := hcE k
    have hc0 := (hpathE k _ hck).1
    refine ⟨(⟨c k - 1, hcn k⟩, decide (c k ∈ T.anc (g k).2.2 \ T.anc (g k).2.1)), ?_, rfl⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hP]
        beta_reduce
        rw [mem_gapSteps]
        simp only [show c k - 1 + 1 = c k by omega]
        by_cases hX : c k ∈ T.anc (g k).2.2 \ T.anc (g k).2.1
        · left; simp [hX]
        · right
          refine ⟨by simp [hX], ?_⟩
          rcases Finset.mem_union.1 hck with h1 | h1
          · exact h1
          · exact absurd h1 hX
      · rw [hs, hsel k]; exact hqc k
    · intro io hio
      rw [Finset.mem_filter] at hio
      obtain ⟨hio1, hio2⟩ := hio
      rw [hs, hsel k] at hio2
      have hi := huniq k io.1 io.1.2 (Nat.dvd_of_mem_primeFactors hio2)
      rw [hP] at hio1
      beta_reduce at hio1
      rw [mem_gapSteps] at hio1
      have hci : (io.1 : ℕ) + 1 = c k := by omega
      refine Prod.ext (Fin.ext hi) ?_
      rcases hio1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [h2]; rw [hci] at h3; simp [h3]
      · rw [h2]; rw [hci] at h3
        have h4 : c k ∉ T.anc (g k).2.2 \ T.anc (g k).2.1 := fun h4 =>
          (Finset.mem_sdiff.1 h4).2 (Finset.mem_sdiff.1 h3).1
        simp [h4]
  have hunit : ∀ (o t : Bool) (z Y W : ℤ),
      z ∣ (if o then 1 else -1) * oaiSgn t * Y * W → z ∣ Y * W := by
    intro o t z Y W hz
    cases o <;> cases t <;> simpa [oaiSgn, mul_assoc] using hz
  have ha : ∀ k, ¬ ((f (modc k) : ℕ) : ℤ) ∣ (linTest h ε s (P k) 0 (sel k) (modc k)).a f := by
    intro k hdvd
    obtain ⟨io₀, hio₀, hio₀1⟩ := hfilt k
    rw [hmodc k] at hdvd
    simp only [linTest] at hdvd
    rw [hio₀, Finset.sum_singleton] at hdvd
    have hmz : ∏ j ∈ (s io₀.1).erase (sel k), ((f j : ℕ) : ℤ) =
        ((∏ j ∈ (s io₀.1).erase (sel k), f j : ℕ) : ℤ) := by push_cast; rfl
    rw [hmz] at hdvd
    have hdvd' : ((g k).1 : ℤ) ∣ ((h * ∏ j ∈ (s io₀.1).erase (sel k), f j : ℕ) : ℤ) := by
      have := hunit _ _ _ _ _ hdvd
      exact_mod_cast this
    have hdvdN := Int.natCast_dvd_natCast.1 hdvd'
    rcases (Nat.Prime.dvd_mul (hpprime k)).1 hdvdN with h1 | h1
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hh0) h1) (not_le.2 (hhS _ (hg k).2.1))
    · have hsel_mem : sel k ∈ s io₀.1 := by rw [hs, hsel k, hio₀1]; exact hqc k
      have hml : f (sel k) * ∏ j ∈ (s io₀.1).erase (sel k), f j = lab io₀.1 := by
        rw [Finset.mul_prod_erase _ _ hsel_mem, hdec]
      have h2 : (g k).1 ∣ lab (c k - 1) := by
        rw [← hio₀1, ← hml]; exact Dvd.dvd.mul_left h1 _
      exact hnop k (c k) (hcE k) h2
  -- injectivity of the selected coordinates and triangularity
  have hselinj : ∀ k k', sel k = sel k' → k = k' := by
    intro k k' h1
    have hq : q k = q k' := by rw [← hsel k, ← hsel k', h1]
    have hi := huniq k (c k' - 1) (hcn k') (by rw [hq]; exact Nat.dvd_of_mem_primeFactors (hqc k'))
    have hcc : c k = c k' := by
      have := (hpathE k _ (hcE k)).1; have := (hpathE k' _ (hcE k')).1; omega
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj k k' hne) (hcE k) (hcc ▸ hcE k')
  have hmodc_ne : ∀ k, modc k ≠ sel k := by
    intro k h1
    apply hqF k
    rw [← hsel k, ← h1, hmodc k]; exact (hg k).1
  have hlater : ∀ k l : Fin K, k ≠ l → sel l ∉ testCoords s (P k) (sel k) (modc k) := by
    intro k l hkl hmem
    rcases Finset.mem_insert.1 hmem with h1 | hmem
    · exact hkl (hselinj _ _ h1).symm
    rcases Finset.mem_insert.1 hmem with h1 | hmem
    · apply hqF l
      rw [← hsel l, h1, hmodc k]; exact (hg k).1
    · obtain ⟨io, hio, hj⟩ := Finset.mem_biUnion.1 hmem
      rw [hs, hsel l] at hj
      have hi := huniq l io.1 io.1.2 (Nat.dvd_of_mem_primeFactors hj)
      have hc1 := hPE k io hio
      have hcl : (io.1 : ℕ) + 1 = c l := by have := (hpathE l _ (hcE l)).1; omega
      rw [hcl] at hc1
      exact Finset.disjoint_left.1 (hdisj k l hkl) hc1 (hcE l)
  refine ⟨fun k => (P k, sel k, modc k), hPcard, ?_, ?_⟩
  · refine triangular_of_coords _ K (fun j => testCoords s (P (gapIdx K hK j))
      (sel (gapIdx K hK j)) (modc (gapIdx K hK j))) ?_ ?_ ?_ ?_
    · intro j _ f₁ f₂ hfg
      exact linTest_congr h ε s _ 0 _ _ hfg
    · intro l hl l' hl' hll'
      have h0 : sel (gapIdx K hK l) = sel (gapIdx K hK l') := hll'
      have h2 := congrArg Fin.val (hselinj _ _ h0)
      rwa [gapIdx_val_of_lt hK hl, gapIdx_val_of_lt hK hl'] at h2
    · intro j hj l hl hjl hmem
      have hne : gapIdx K hK j ≠ gapIdx K hK l := by
        intro h1
        have h2 := congrArg Fin.val h1
        rw [gapIdx_val_of_lt hK hj, gapIdx_val_of_lt hK hl] at h2
        omega
      exact hlater _ _ hne hmem
    · intro j _
      exact linTest_good h ε s _ 0 _ _ (hmodc_ne _)
  · intro j
    show (linTest h ε s (P (gapIdx K hK j)) 0 (sel (gapIdx K hK j))
      (modc (gapIdx K hK j))).Holds f
    refine gap_linTest_holds h ε s _ _ _ f (ha _) ?_
    rw [hdisp, hmodc]
    simpa using dvd_sub (hpv (gapIdx K hK j)) (hpu (gapIdx K hK j))

/-- OAI, proof of Lemma 14.3: a line of the gap class (with `K` gaps) supplies `K` triangular
type 2 step tests holding at its encoded prime values, with step sets of size at most `L`. -/
theorem gap_tests_exist (h : ℕ) {B : ℝ} {D : Finset ℕ} {J : ℕ} (hDok : LabelsOK B D J)
    (hhS : ∀ p ∈ bandSet B, h < p) {n K : ℕ} (hK : 0 < K) (ε : Fin n → Bool) (e : Fin n → D)
    (x : ℤ) (hZ : NoFixedQual h B D ε e x) (hG : ManyGaps h B K ε e x) :
    ∃ δ : Fin K → Finset (Fin n × Bool) × Fin (tupR (labTup e)) × Fin (tupR (labTup e)),
      (∀ k, (δ k).1.card ≤ oaiSpecLen B) ∧
      OAITest.Triangular (gapTests h ε (tupShape (labTup e)) K hK δ) K B 0 ∧
      ∀ j, (gapTests h ε (tupShape (labTup e)) K hK δ j).Holds (tupF (labTup e)) := by
  obtain ⟨g, hg, hdisj⟩ := hG
  have hsq : ∀ d ∈ D, Squarefree d := fun d hd => (hDok d hd).1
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
  have hsurj : ∀ p ∈ lineSupp n (extLab e), ∃ j, tupF (labTup e) j = p := by
    intro p hp
    rw [lineSupp_extLab] at hp
    exact tupF_surj _ hp
  exact gap_tests_core h hK hhS hsq (extSgn ε) (extLab e) (fun i hi => extLab_mem e hi) ε hsg
    (tupShape (labTup e)) (tupF (labTup e)) hs hdec hsurj x hZ g hg hdisj

/-! ### The description count -/

/-- `h < P₀` for large `B`. -/
theorem gap_eventually_lt_oaiP0 (h : ℕ) : ∀ᶠ B : ℝ in atTop, (h : ℝ) < oaiP0 B := by
  have h1 : Tendsto (fun B : ℝ => B ^ (1 - oaiEps)) atTop atTop :=
    tendsto_rpow_atTop (by unfold oaiEps; norm_num)
  exact (Real.tendsto_exp_atTop.comp h1).eventually_gt_atTop (h : ℝ)

/-- The description count: `((2n+1)^L (nJ+1)^2)^K ≤ exp(16 B log² B)`, since
`(2L + 6) K ≤ 16 B^{1−ρ+2ε} ≤ 16 B`. -/
theorem gap_Dmax_le {C₀ B : ℝ} (hC₀ : 1 ≤ C₀)
    (hB : max (Real.exp 1) (max 5 (2 * C₀ + 3)) ≤ B) :
    ((((2 * oaiEll B + 1) ^ oaiSpecLen B * (oaiEll B * oaiJ C₀ B + 1) ^ 2) ^ oaiK B : ℕ) : ℝ) ≤
      Real.exp (16 * B * Real.log B ^ 2) := by
  have hBe : Real.exp 1 ≤ B := le_trans (le_max_left _ _) hB
  have hB5 : 5 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  have hBC : 2 * C₀ + 3 ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hL1 : 1 ≤ Real.log B := by
    have := Real.log_le_log (Real.exp_pos 1) hBe
    rwa [Real.log_exp] at this
  have hLB : Real.log B ≤ B := by linarith [Real.log_le_sub_one_of_pos hB0]
  have hn : (oaiEll B : ℝ) ≤ 2 * B := by
    unfold oaiEll; push_cast
    have := Nat.floor_le hB0.le; linarith
  have hJ : (oaiJ C₀ B : ℝ) ≤ C₀ * B + 1 := by
    have h1 := oaiJ_le (by linarith : (0 : ℝ) ≤ C₀) hB1
    have h2 : C₀ * Real.log B ≤ C₀ * B := mul_le_mul_of_nonneg_left hLB (by linarith)
    linarith
  have hL : (oaiSpecLen B : ℝ) ≤ B ^ (1 - oaiRho) := Nat.floor_le (Real.rpow_nonneg hB0.le _)
  have hK : (oaiK B : ℝ) ≤ B ^ (2 * oaiEps) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hB0.le _)).le
  have hX1 : 1 ≤ B ^ (1 - oaiRho) := Real.one_le_rpow hB1 (by unfold oaiRho; norm_num)
  have hY1 : 1 ≤ B ^ (2 * oaiEps) := Real.one_le_rpow hB1 (by unfold oaiEps; norm_num)
  have hXY : B ^ (1 - oaiRho) * B ^ (2 * oaiEps) ≤ B := by
    rw [← Real.rpow_add hB0]
    calc B ^ (1 - oaiRho + 2 * oaiEps) ≤ B ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiRho oaiEps; norm_num)
      _ = B := Real.rpow_one B
  have hm : (((2 * oaiSpecLen B + 6) * oaiK B : ℕ) : ℝ) ≤ 16 * B := by
    push_cast
    have h1 : 2 * (oaiSpecLen B : ℝ) + 6 ≤ 8 * B ^ (1 - oaiRho) := by linarith
    have h2 : (oaiK B : ℝ) ≤ 2 * B ^ (2 * oaiEps) := by linarith
    calc (2 * (oaiSpecLen B : ℝ) + 6) * oaiK B
        ≤ (8 * B ^ (1 - oaiRho)) * (2 * B ^ (2 * oaiEps)) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = 16 * (B ^ (1 - oaiRho) * B ^ (2 * oaiEps)) := by ring
      _ ≤ 16 * B := by linarith
  have hb1 : ((2 * oaiEll B + 1 : ℕ) : ℝ) ≤ B ^ 2 := by push_cast; nlinarith
  have hb2 : ((oaiEll B * oaiJ C₀ B + 1 : ℕ) : ℝ) ≤ B ^ 3 := by
    push_cast
    have hJ0 : (0 : ℝ) ≤ oaiJ C₀ B := Nat.cast_nonneg _
    have h1 : (oaiEll B : ℝ) * oaiJ C₀ B ≤ 2 * B * (C₀ * B + 1) :=
      mul_le_mul hn hJ hJ0 (by linarith)
    have h2 : (2 * C₀ + 3) * B ^ 2 ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right hBC (sq_nonneg B)
    nlinarith
  have hcast : ((((2 * oaiEll B + 1) ^ oaiSpecLen B * (oaiEll B * oaiJ C₀ B + 1) ^ 2) ^
      oaiK B : ℕ) : ℝ) = (((2 * oaiEll B + 1 : ℕ) : ℝ) ^ oaiSpecLen B *
        ((oaiEll B * oaiJ C₀ B + 1 : ℕ) : ℝ) ^ 2) ^ oaiK B := by
    simp only [Nat.cast_pow, Nat.cast_mul]
  rw [hcast]
  calc (((2 * oaiEll B + 1 : ℕ) : ℝ) ^ oaiSpecLen B *
        ((oaiEll B * oaiJ C₀ B + 1 : ℕ) : ℝ) ^ 2) ^ oaiK B
      ≤ ((B ^ 2) ^ oaiSpecLen B * (B ^ 3) ^ 2) ^ oaiK B := by gcongr
    _ = B ^ ((2 * oaiSpecLen B + 6) * oaiK B) := by ring
    _ = Real.exp ((((2 * oaiSpecLen B + 6) * oaiK B : ℕ) : ℝ) * Real.log B) :=
        classNum_pow_eq_exp_mul_log hB0 _
    _ ≤ Real.exp (16 * B * Real.log B ^ 2) := by
        apply Real.exp_le_exp.2
        have hL0 : 0 ≤ Real.log B := by linarith
        calc (((2 * oaiSpecLen B + 6) * oaiK B : ℕ) : ℝ) * Real.log B
            ≤ 16 * B * Real.log B := mul_le_mul_of_nonneg_right hm hL0
          _ ≤ 16 * B * Real.log B ^ 2 := by
              have h1 : Real.log B ≤ Real.log B ^ 2 := by nlinarith
              have h2 : 0 ≤ 16 * B := by linarith
              nlinarith

/-! ### OAI Lemma 14.3 -/

/-- OAI, proof of Lemma 14.3: lines with `⌈B^{2ε}⌉` edge-disjoint gaps (and no qualifying fixed
primitive specification) have total absolute contribution at most `exp(−B^{1+ε/2})`. -/
theorem gapClass_small (h : ℕ) (τ C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      ∑ ε : Fin (oaiEll B) → Bool, ∑ e : Fin (oaiEll B) → D, tInd (GapClass h B ε e) *
        resAvg B (kerMaj B (oaiEll B) (extLab e) (pathOff h (extSgn ε) (extLab e))) ≤
      Real.exp (-B ^ (1 + oaiEps / 2)) := by
  filter_upwards [exceptional_class_small h τ C₀ 16 hC₀ (by norm_num),
    gap_eventually_lt_oaiP0 h,
    eventually_ge_atTop (max (Real.exp 1) (max 5 (2 * C₀ + 3)))] with B hexc hhP hB
  intro H D hD
  have hBe : Real.exp 1 ≤ B := le_trans (le_max_left _ _) hB
  have hB1 : 1 ≤ B := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hBe
  have hB0 : 0 < B := by linarith
  have hK : 0 < oaiK B := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hB0 _)
  have hDok := labelsOK_of_admissible hD
  have hhS : ∀ p ∈ bandSet B, h < p := fun p hp => by
    have h1 := oaiP0_lt_of_mem_bandSet' hB1 hp
    exact_mod_cast hhP.trans h1
  -- the descriptions: per test a step set of size `≤ L`, a selected and a modulus coordinate
  let n := oaiEll B
  let stepSets : Finset (Finset (Fin n × Bool)) :=
    (Finset.univ : Finset (Fin n × Bool)).powerset.filter fun A => A.card ≤ oaiSpecLen B
  let Δ : (Fin n → Bool) → (r : ℕ) → (Fin n → Finset (Fin r)) →
      Finset (Fin (oaiK B) → Finset (Fin n × Bool) × Fin r × Fin r) := fun ε r s =>
    if r ≤ n * oaiJ C₀ B then
      (Fintype.piFinset fun _ : Fin (oaiK B) =>
        stepSets ×ˢ ((Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin r)))).filter
          fun δ => OAITest.Triangular (gapTests h ε s (oaiK B) hK δ) (oaiK B) B 0
    else ∅
  have hstep : stepSets.card ≤ (2 * n + 1) ^ oaiSpecLen B := by
    have h1 := gap_card_powerset_le (Finset.univ : Finset (Fin n × Bool)) (oaiSpecLen B)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
    rw [show 2 * n = n * 2 by ring]
    exact h1
  refine hexc H D hD (fun ε e => GapClass h B ε e) (oaiK B) 0 Δ
    (fun ε r s δ => gapTests h ε s (oaiK B) hK δ)
    (((2 * n + 1) ^ oaiSpecLen B * (n * oaiJ C₀ B + 1) ^ 2) ^ oaiK B) le_rfl ?_ ?_ ?_ ?_ ?_ ?_
  · exact mul_nonneg (by linarith) (Real.log_nonneg hB1)
  · exact Nat.le_ceil _
  · exact gap_Dmax_le hC₀ hB
  · intro ε r s δ hδ
    simp only [Δ] at hδ
    split_ifs at hδ with hr
    · exact (Finset.mem_filter.1 hδ).2
    · exact absurd hδ (Finset.notMem_empty _)
  · intro ε r s
    simp only [Δ]
    split_ifs with hr
    · refine (Finset.card_filter_le _ _).trans ?_
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine Nat.pow_le_pow_left ?_ _
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      refine Nat.mul_le_mul hstep ?_
      have h1 : r ≤ n * oaiJ C₀ B + 1 := by omega
      calc r * r ≤ (n * oaiJ C₀ B + 1) * (n * oaiJ C₀ B + 1) := Nat.mul_le_mul h1 h1
        _ = (n * oaiJ C₀ B + 1) ^ 2 := (sq _).symm
    · simp
  · intro ε e hcl
    obtain ⟨x, hZ, hG⟩ := hcl
    obtain ⟨δ, hcard, htri, hholds⟩ := gap_tests_exist h hDok hhS hK ε e x hZ hG
    refine ⟨δ, ?_, fun j _ => hholds j⟩
    have hr : tupR (labTup e) ≤ n * oaiJ C₀ B :=
      tupR_le fun k => (hDok _ (e k).2).2.2
    simp only [Δ, hr, ↓reduceIte, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun k => ?_, htri⟩
    simp only [Finset.mem_product, Finset.mem_univ, and_true, stepSets, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_univ, true_and]
    exact hcard k

end

end GelfondSarnak.Morphic
