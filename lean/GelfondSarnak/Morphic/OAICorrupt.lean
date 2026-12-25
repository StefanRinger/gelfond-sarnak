import GelfondSarnak.Morphic.OAIGapClass
import GelfondSarnak.Morphic.OAICorruptTree
import GelfondSarnak.Morphic.OAIIndepSet

/-!
# Few corrupted singleton labels: OAI Lemma 14.6

OAI, Section 14.1: "A tree prime `p ∉ F` is a center prime occurring on exactly one step of the
entire line. Let `e_p` denote its tree edge. Call it corrupted if a tree vertex other than the
endpoints of `e_p` has an offset congruent to those endpoints modulo `p`."

OAI, Lemma 14.6: "Lines having at least `B^{1−2ρ}` corrupted nonfixed tree primes have total
absolute contribution `O(exp(−B^{1+ε/2}))`."

OAI, proof of Lemma 14.6: "For every corrupted prime choose a witnessing vertex outside its edge
endpoints, and put `D = ⌊B^{1−3ρ}⌋`. ... Suppose first that at least half the selected witnesses
have distance at most `D` from their prime edge. Use the path from the nearer edge endpoint to its
witness. This path avoids the prime's sole edge, so its nonzero displacement is independent of
that prime and is divisible by it. ... The resulting independent set has size at least a
constant times `B^{1−2ρ}/(JD + 1) ≫ B^ρ/J > B^{2ε}`. Its tests have no selected-variable
dependencies. ... Otherwise at least half the witnesses have distance greater than `D`. Cover the
full tree by `O(ℓ/D + 1) = O(B^{3ρ})` connected traversal blocks of diameter at most `D` ...
One ordered pair serves `≫ B^{1−8ρ}` primes. ... Root the two blocks at `c₁, c₂`. In block 1 let
`x₁ₚ` be the nearer endpoint of the prime edge; in block 2 let `x₂ₚ` be its witness. The first
local path avoids `p`. If it contains a selected prime `q`, the nearer endpoint of the `q`-edge is
a strict ancestor of `x₁ₚ`. Thus the tests (14.3), after specifying the common root offset, are
triangular in the depths of the first-block endpoints. The second local paths introduce no
selected variables. Each tested displacement is nonzero because its witness differs from the
chosen edge endpoint. ... All choices of witnesses, blocks, roots, and paths fit its description
bound."

For a line with signs `ε`, labels `e`, offsets `b = pathOff h (extSgn ε) (extLab e)` and
first-visit tree `T = lineTree n b`:

* `CorruptPrime`, `corruptSet`, `CorruptClass`: the corrupted nonfixed tree primes (the prime
  lies outside `fixedSet`, so it is not a core prime and occurs on exactly one step `i`, whose
  tree edge is `i + 1`), and the lines with at least `B^{1−2ρ}` of them.
* `corrupt_prime_facts`: the witness has nonzero displacement divisible by `p` from both
  endpoints of the edge. `CorData` collects the facts on a line used by the tests.
* `CorData.near_tests` (near case): the tests are type 1 step tests (`dvdTest`, `K₀ = 0`) along
  the path from `nearEnd` to the witness; an independent set (`exists_indep_subset`) removes the
  selected-variable dependencies.
* `CorData.far_tests` (far case). Lean replacement of traversal blocks: the tree is cut at the
  vertices of a sparse depth class modulo `M = ⌊D/2⌋` (`exists_sparse_depth_class`), giving at
  most `(n + 1)/M + 1` blocks (fibres of `blockRoot`) of diameter `≤ 2M − 2 < D`. Farness forces
  the edge (block of its child endpoint) and the witness into different blocks `r₁ ≠ r₂`, so all
  selected edges lie in block `r₁` and no path inside block `r₂` carries a selected prime. The
  test for `p` uses the common offset `K₀ = b(r₂) − b(r₁)` (`|K₀| ≤ 2nh⌊e^B⌋^J`) and the steps of
  the paths `x₁ₚ → r₁` and `r₂ → w`, where `x₁ₚ = lowEnd` is the endpoint of the edge nearer to the
  block root; the tests are ordered lexicographically by `(depth x₁ₚ, p)`.
* `corrupt_assemble`: such tests form a triangular family (`triangular_of_coords`) that holds.
* `corrupt_tests_core`, `corrupt_tests_exist`: a line of the class supplies `K = ⌈B^{2ε}⌉`
  triangular tests with at most `2D` steps each.
* `corrupt_count_numerics`, `corrupt_size_numerics`: the counting conditions of both cases, the
  description count `(2K_max + 1)((2n+1)^{2D}(nJ+1))^K ≤ exp((C₀ + 16) B log² B)` and the
  logarithmic size `log(K_max + 2Dh e^{BJ} + 1) ≤ (C₀ + 16) B log B` for large `B`.
* `corruptClass_small`: OAI Lemma 14.6, via `exceptional_class_small`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-! ### The class -/

/-- A nonfixed tree prime whose edge has a corrupting witness: `p` occurs on the line, is not
fixed, its (unique) step `i` is a tree edge `i + 1`, and some other tree vertex `w` has offset
congruent to the edge endpoints modulo `p`. -/
def CorruptPrime (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ) (p : ℕ) : Prop :=
  p ∈ lineSupp n lab ∧ p ∉ fixedSet B n lab ∧
    ∃ i ∈ occ n lab p, i + 1 ∈ (lineTree n (pathOff h sg lab)).V ∧
      ∃ w ∈ (lineTree n (pathOff h sg lab)).V, w ≠ i + 1 ∧
        w ≠ (lineTree n (pathOff h sg lab)).par (i + 1) ∧
        (p : ℤ) ∣ pathOff h sg lab w - pathOff h sg lab (i + 1)

/-- The corrupted nonfixed tree primes of a line. -/
def corruptSet (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ) : Finset ℕ :=
  (lineSupp n lab).filter (CorruptPrime h B n sg lab)

/-- Lines with at least `B^{1-2ρ}` corrupted nonfixed tree primes. -/
def CorruptClass (h : ℕ) (B : ℝ) {n : ℕ} {D : Finset ℕ} (ε : Fin n → Bool) (e : Fin n → D) :
    Prop :=
  B ^ (1 - 2 * oaiRho) ≤ ((corruptSet h B n (extSgn ε) (extLab e)).card : ℝ)

/-! ### Elementary facts -/

/-- The data of a corrupted prime: its edge `c` (the step `c − 1` is its only occurrence) and a
witness `w ∉ {c, par c}` whose offset is congruent to both endpoints modulo `p`. -/
theorem corrupt_prime_facts {h : ℕ} {B : ℝ} {n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ} {p : ℕ}
    (hp : CorruptPrime h B n sg lab p) :
    ∃ c w : ℕ, c ≠ 0 ∧ c ∈ (lineTree n (pathOff h sg lab)).V ∧
      w ∈ (lineTree n (pathOff h sg lab)).V ∧ w ≠ c ∧
      w ≠ (lineTree n (pathOff h sg lab)).par c ∧
      (∀ i < n, p ∣ lab i → i = c - 1) ∧
      (p : ℤ) ∣ pathOff h sg lab w - pathOff h sg lab c ∧
      (p : ℤ) ∣ pathOff h sg lab w - pathOff h sg lab ((lineTree n (pathOff h sg lab)).par c) := by
  obtain ⟨hS, hF, i, hi, hcV, w, hwV, hw1, hw2, hdvd⟩ := hp
  obtain ⟨hin, hpi⟩ := Finset.mem_filter.1 hi
  rw [Finset.mem_range] at hin
  have huniq : ∀ i' < n, p ∣ lab i' → i' = i + 1 - 1 := by
    intro i' hi' hpi'
    have hocc : (occ n lab p).card ≤ 1 := by
      by_contra hcon
      exact hF (Finset.mem_filter.2 ⟨hS, Or.inr (by omega)⟩)
    rw [Nat.add_sub_cancel]
    exact Finset.card_le_one.1 hocc i' (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi', hpi'⟩) i hi
  have hedge : (p : ℤ) ∣ pathOff h sg lab (i + 1) -
      pathOff h sg lab ((lineTree n (pathOff h sg lab)).par (i + 1)) := by
    rw [lineTree_par, Nat.add_sub_cancel, firstVisit_spec (pathOff h sg lab) i, pathOff_succ]
    have : (p : ℤ) ∣ (lab i : ℤ) := by exact_mod_cast hpi
    rw [add_sub_cancel_left]
    exact Dvd.dvd.mul_left this _
  refine ⟨i + 1, w, by omega, hcV, hwV, hw1, hw2, huniq, hdvd, ?_⟩
  have := dvd_add hdvd hedge
  rwa [sub_add_sub_cancel] at this

/-- `|b_j| ≤ j h L` when the labels before `j` are at most `L`. -/
theorem corrupt_abs_pathOff_le (h : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ) {L j : ℕ}
    (hL : ∀ i < j, lab i ≤ L) : |pathOff h sg lab j| ≤ (j * h * L : ℕ) := by
  unfold pathOff
  calc |∑ i ∈ Finset.range j, oaiSgn (sg i) * (h : ℤ) * (lab i : ℤ)|
      ≤ ∑ i ∈ Finset.range j, |oaiSgn (sg i) * (h : ℤ) * (lab i : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range j, ((h * L : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_mul]
        have h1 : |oaiSgn (sg i)| = 1 := by unfold oaiSgn; split_ifs <;> simp
        rw [h1, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hL i (Finset.mem_range.1 hi))
          (Nat.cast_nonneg _)
    _ = ((j * h * L : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- The oriented steps of `X` and `Y` number at most `|X| + |Y|`. -/
theorem corrupt_card_gapSteps_le {n : ℕ} (X Y : Finset ℕ) :
    (gapSteps n X Y).card ≤ X.card + Y.card := by
  unfold gapSteps
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine Finset.card_le_card_of_injOn (fun io => (io.1 : ℕ) + 1)
      (fun io hio => (Finset.mem_filter.1 (Finset.mem_coe.1 hio)).2.2) ?_
    intro a ha a' ha' haa
    simp only at haa
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2.1
    have h3 := (Finset.mem_filter.1 (Finset.mem_coe.1 ha')).2.1
    exact Prod.ext (Fin.ext (by omega)) (by rw [h2, h3])
  · refine Finset.card_le_card_of_injOn (fun io => (io.1 : ℕ) + 1)
      (fun io hio => (Finset.mem_filter.1 (Finset.mem_coe.1 hio)).2.2) ?_
    intro a ha a' ha' haa
    simp only at haa
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2.1
    have h3 := (Finset.mem_filter.1 (Finset.mem_coe.1 ha')).2.1
    exact Prod.ext (Fin.ext (by omega)) (by rw [h2, h3])

/-- Admissibility is monotone in the logarithmic size. -/
theorem corrupt_good_mono {r : ℕ} {t : OAITest r} {B M M' : ℝ} (ht : t.Good B M)
    (hMM : M ≤ M') : t.Good B M' :=
  ⟨ht.modc_ne, ht.Z_upd, ht.a_upd, ht.c_upd, fun f hf hZ => (ht.logZ f hf hZ).trans hMM⟩

/-! ### The tests -/

/-- The type 1 step tests of a description `(K₀, δ)`: test `j` is `dvdTest` with the common
offset `K₀`, and the steps and selected coordinate given by `δ (j mod K)`. -/
def corTests {n r : ℕ} (h : ℕ) (ε : Fin n → Bool) (s : Fin n → Finset (Fin r)) (K : ℕ)
    (hK : 0 < K) (K₀ : ℤ) (δ : Fin K → Finset (Fin n × Bool) × Fin r) (j : ℕ) : OAITest r :=
  dvdTest h ε s (δ (gapIdx K hK j)).1 K₀ (δ (gapIdx K hK j)).2

/-- Assembly: type 1 tests whose selected coordinates are distinct, avoid their own steps and
the steps of all earlier tests, and whose displacements are nonzero multiples of the selected
primes, form a triangular family that holds. -/
theorem corrupt_assemble {n r : ℕ} (h : ℕ) (ε : Fin n → Bool) (s : Fin n → Finset (Fin r))
    (f : Fin r → ℕ) {K : ℕ} (hK : 0 < K) {B M : ℝ} (K₀ : ℤ)
    (δ : Fin K → Finset (Fin n × Bool) × Fin r)
    (hinj : Function.Injective fun k => (δ k).2)
    (hown : ∀ k, (δ k).2 ∉ stepCoords s (δ k).1)
    (hZ : ∀ k, K₀ + stepDisp h ε s (δ k).1 f ≠ 0 ∧
      ((f (δ k).2 : ℕ) : ℤ) ∣ K₀ + stepDisp h ε s (δ k).1 f)
    (hlater : ∀ k l : Fin K, k < l → (δ l).2 ∉ stepCoords s (δ k).1)
    (hgood : ∀ k, (dvdTest h ε s (δ k).1 K₀ (δ k).2).Good B M) :
    OAITest.Triangular (corTests h ε s K hK K₀ δ) K B M ∧
      ∀ j, (corTests h ε s K hK K₀ δ j).Holds f := by
  refine ⟨?_, ?_⟩
  · refine triangular_of_coords _ K (fun j => testCoords s (δ (gapIdx K hK j)).1
      (δ (gapIdx K hK j)).2 (δ (gapIdx K hK j)).2) ?_ ?_ ?_ ?_
    · intro j _ f₁ f₂ hfg
      exact dvdTest_congr h ε s _ K₀ _ hfg
    · intro l hl l' hl' hll'
      have h0 : (δ (gapIdx K hK l)).2 = (δ (gapIdx K hK l')).2 := hll'
      have h2 := congrArg Fin.val (hinj h0)
      rwa [gapIdx_val_of_lt hK hl, gapIdx_val_of_lt hK hl'] at h2
    · intro j hj l hl hjl hmem
      have hlt : gapIdx K hK j < gapIdx K hK l := by
        rw [Fin.lt_def, gapIdx_val_of_lt hK hj, gapIdx_val_of_lt hK hl]; exact hjl
      rcases Finset.mem_insert.1 hmem with h1 | hmem
      · exact absurd (hinj h1) (ne_of_gt hlt)
      rcases Finset.mem_insert.1 hmem with h1 | hmem
      · exact absurd (hinj h1) (ne_of_gt hlt)
      · exact hlater _ _ hlt hmem
    · intro j _
      exact hgood _
  · intro j
    show (dvdTest h ε s (δ (gapIdx K hK j)).1 K₀ (δ (gapIdx K hK j)).2).Holds f
    unfold OAITest.Holds
    simp only [dvdTest, ↓reduceIte]
    have hZ' := dvdTest_Z h ε s (δ (gapIdx K hK j)).1 K₀ _ (hown _) f
    simp only [dvdTest] at hZ'
    rw [hZ']
    exact hZ _

/-! ### The data of a line -/

/-- The data of a line used by the tests of OAI Lemma 14.6: its tree `T` with offsets `b` and
labels `lab`, the corrupted primes `C` with edges `c p` and witnesses `w p`, and the facts used
about them (the step displacement `disp` and the tree telescoping `tree`). -/
structure CorData (h n r J : ℕ) (ε : Fin n → Bool) (s : Fin n → Finset (Fin r))
    (f : Fin r → ℕ) where
  /-- The first-visit tree -/
  T : RTree
  /-- The offsets -/
  b : ℕ → ℤ
  /-- The labels -/
  lab : ℕ → ℕ
  /-- The corrupted primes -/
  C : Finset ℕ
  /-- The edge of a corrupted prime -/
  c : ℕ → ℕ
  /-- The witness of a corrupted prime -/
  w : ℕ → ℕ
  edge : ∀ x ∈ T.V, x ≤ n
  card_V : T.V.card ≤ n + 1
  inj : ∀ x ∈ T.V, ∀ y ∈ T.V, b x = b y → x = y
  c_mem : ∀ p ∈ C, c p ∈ T.V ∧ c p ≠ 0
  w_mem : ∀ p ∈ C, w p ∈ T.V ∧ w p ≠ c p ∧ w p ≠ T.par (c p)
  dvd_c : ∀ p ∈ C, (p : ℤ) ∣ b (w p) - b (c p)
  dvd_par : ∀ p ∈ C, (p : ℤ) ∣ b (w p) - b (T.par (c p))
  coord : ∀ p ∈ C, ∀ (j : Fin r) (io : Fin n × Bool), f j = p → j ∈ s io.1 →
    (io.1 : ℕ) + 1 = c p
  surj : ∀ p ∈ C, ∃ j, f j = p
  shape : ∀ (i : Fin n) (j : Fin r), j ∈ s i → f j ∈ (lab i).primeFactors
  labJ : ∀ i < n, (lab i).primeFactors.card ≤ J
  disp : ∀ X Y : Finset ℕ, (∀ x ∈ X ∪ Y, x ∈ T.V ∧ x ≠ 0) →
    stepDisp h ε s (gapSteps n X Y) f =
      ∑ x ∈ X, (b x - b (x - 1)) - ∑ x ∈ Y, (b x - b (x - 1))
  tree : ∀ u ∈ T.V, ∀ v ∈ T.V, b v - b u =
    ∑ x ∈ T.anc v \ T.anc u, (b x - b (x - 1)) - ∑ x ∈ T.anc u \ T.anc v, (b x - b (x - 1))

namespace CorData

variable {h n r J : ℕ} {ε : Fin n → Bool} {s : Fin n → Finset (Fin r)} {f : Fin r → ℕ}
  (d : CorData h n r J ε s f)

/-- The endpoint of the edge of `p` nearer to its witness. -/
def u (p : ℕ) : ℕ := d.T.nearEnd (d.c p) (d.w p)

theorem u_mem {p : ℕ} (hp : p ∈ d.C) : d.u p ∈ d.T.V :=
  d.T.nearEnd_mem_V (d.c_mem p hp).1 (d.c_mem p hp).2 _

/-- From either endpoint of its edge, the witness of `p` has a nonzero displacement divisible
by `p`. -/
theorem endpoint_disp {p v : ℕ} (hp : p ∈ d.C) (hv : v = d.c p ∨ v = d.T.par (d.c p)) :
    d.b (d.w p) - d.b v ≠ 0 ∧ (p : ℤ) ∣ d.b (d.w p) - d.b v := by
  obtain ⟨hcV, hc0⟩ := d.c_mem p hp
  obtain ⟨hwV, hw1, hw2⟩ := d.w_mem p hp
  have hvV : v ∈ d.T.V := by
    rcases hv with rfl | rfl
    · exact hcV
    · exact d.T.par_mem _ hcV hc0
  refine ⟨fun h0 => ?_, ?_⟩
  · have := d.inj _ hwV _ hvV (by linarith)
    rcases hv with rfl | rfl
    · exact hw1 this
    · exact hw2 this
  · rcases hv with rfl | rfl
    · exact d.dvd_c p hp
    · exact d.dvd_par p hp

/-- A coordinate of the steps of `X, Y` lies in the shape of a step whose edge is in `X ∪ Y`. -/
theorem edge_of_mem_stepCoords {X Y : Finset ℕ} {j : Fin r}
    (hj : j ∈ stepCoords s (gapSteps n X Y)) : ∃ i : Fin n, (i : ℕ) + 1 ∈ X ∪ Y ∧ j ∈ s i := by
  obtain ⟨io, hio, hjs⟩ := Finset.mem_biUnion.1 hj
  exact ⟨io.1, gapSteps_mem_union hio, hjs⟩

/-- If a coordinate of a corrupted prime occurs on the steps of `X, Y`, its edge is in `X ∪ Y`. -/
theorem c_mem_of_mem_stepCoords {X Y : Finset ℕ} {p : ℕ} (hp : p ∈ d.C) {j : Fin r}
    (hjp : f j = p) (hj : j ∈ stepCoords s (gapSteps n X Y)) : d.c p ∈ X ∪ Y := by
  obtain ⟨i, hi, hji⟩ := edge_of_mem_stepCoords hj
  have := d.coord p hp j (i, true) hjp hji
  simp only at this
  rwa [← this]

/-- The displacement along the steps of a tree path. -/
theorem pathDisp {u v : ℕ} (hu : u ∈ d.T.V) (hv : v ∈ d.T.V) :
    stepDisp h ε s (gapSteps n (d.T.anc v \ d.T.anc u) (d.T.anc u \ d.T.anc v)) f =
      d.b v - d.b u := by
  rw [d.tree u hu v hv]
  refine d.disp _ _ fun x hx => ?_
  have hx' : x ∈ d.T.pathE v u := by
    unfold RTree.pathE; exact hx
  exact ⟨d.T.pathE_subset_V hv hu hx', fun h0 => d.T.zero_not_mem_pathE hv hu (h0 ▸ hx')⟩

/-- OAI, proof of Lemma 14.6, near case: "Use the path from the nearer edge endpoint to its
witness. This path avoids the prime's sole edge ... The resulting independent set has size at
least a constant times `B^{1-2ρ}/(JD + 1)`." If at least `(2DJ + 1)K` corrupted primes have
witnesses within distance `D`, then `K` of them supply type 1 tests with `K₀ = 0` along these
paths, none of which contains the coordinate of another selected prime. -/
theorem near_tests {K Dn : ℕ} (N : Finset ℕ) (hN : N ⊆ d.C)
    (hshort : ∀ p ∈ N, (d.T.pathE (d.u p) (d.w p)).card ≤ Dn)
    (hcard : (2 * (Dn * J) + 1) * K ≤ N.card) :
    ∃ δ : Fin K → Finset (Fin n × Bool) × Fin r, (∀ k, (δ k).1.card ≤ Dn) ∧
      Function.Injective (fun k => (δ k).2) ∧ (∀ k, (δ k).2 ∉ stepCoords s (δ k).1) ∧
      (∀ k, 0 + stepDisp h ε s (δ k).1 f ≠ 0 ∧
        ((f (δ k).2 : ℕ) : ℤ) ∣ 0 + stepDisp h ε s (δ k).1 f) ∧
      (∀ k l : Fin K, k < l → (δ l).2 ∉ stepCoords s (δ k).1) := by
  set dep : ℕ → Finset ℕ := fun p =>
    (d.T.pathE (d.u p) (d.w p)).biUnion fun x => (d.lab (x - 1)).primeFactors with hdep
  have hdepc : ∀ p ∈ N, (dep p).card ≤ Dn * J := by
    intro p hp
    have hpC := hN hp
    calc (dep p).card ≤ ∑ x ∈ d.T.pathE (d.u p) (d.w p), (d.lab (x - 1)).primeFactors.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ d.T.pathE (d.u p) (d.w p), J := by
          refine Finset.sum_le_sum fun x hx => d.labJ _ ?_
          have hxV := d.T.pathE_subset_V (d.u_mem hpC) (d.w_mem p hpC).1 hx
          have hx0 : x ≠ 0 := fun h0 =>
            d.T.zero_not_mem_pathE (d.u_mem hpC) (d.w_mem p hpC).1 (h0 ▸ hx)
          have := d.edge x hxV
          omega
      _ = (d.T.pathE (d.u p) (d.w p)).card * J := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Dn * J := Nat.mul_le_mul_right _ (hshort p hp)
  obtain ⟨t, htN, htcard, hind⟩ := exists_indep_subset dep (Dn * J) N hdepc
  have hKt : K ≤ t.card := by
    have h1 : (2 * (Dn * J) + 1) * K ≤ (2 * (Dn * J) + 1) * t.card := hcard.trans htcard
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  set g : Fin K → ℕ := fun k => t.orderEmbOfFin rfl (Fin.castLE hKt k) with hg
  have hgt : ∀ k, g k ∈ t := fun k => Finset.orderEmbOfFin_mem t rfl _
  have hgC : ∀ k, g k ∈ d.C := fun k => hN (htN (hgt k))
  have hginj : Function.Injective g := fun k l hkl =>
    Fin.castLE_injective hKt ((t.orderEmbOfFin rfl).injective hkl)
  choose sel hsel using fun k => d.surj (g k) (hgC k)
  have hXY : ∀ k, (d.T.anc (d.w (g k)) \ d.T.anc (d.u (g k))) ∪
      (d.T.anc (d.u (g k)) \ d.T.anc (d.w (g k))) = d.T.pathE (d.u (g k)) (d.w (g k)) := by
    intro k; unfold RTree.pathE; rw [Finset.union_comm]
  refine ⟨fun k => (gapSteps n (d.T.anc (d.w (g k)) \ d.T.anc (d.u (g k)))
    (d.T.anc (d.u (g k)) \ d.T.anc (d.w (g k))), sel k), ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine (corrupt_card_gapSteps_le _ _).trans ?_
    have hd : Disjoint (d.T.anc (d.w (g k)) \ d.T.anc (d.u (g k)))
        (d.T.anc (d.u (g k)) \ d.T.anc (d.w (g k))) := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      exact (Finset.mem_sdiff.1 ha).2 (Finset.mem_sdiff.1 ha').1
    rw [← Finset.card_union_of_disjoint hd, hXY k]
    exact hshort _ (htN (hgt k))
  · intro k l hkl
    apply hginj
    rw [← hsel k, ← hsel l]
    exact congrArg f hkl
  · intro k hmem
    have h1 := d.c_mem_of_mem_stepCoords (hgC k) (hsel k) hmem
    rw [hXY k] at h1
    exact d.T.nearEnd_not_mem_pathE (d.c_mem _ (hgC k)).1 (d.c_mem _ (hgC k)).2 _ h1
  · intro k
    simp only
    rw [zero_add, d.pathDisp (d.u_mem (hgC k)) (d.w_mem _ (hgC k)).1, hsel k]
    exact d.endpoint_disp (hgC k) d.T.nearEnd_eq_or
  · intro k l hkl hmem
    obtain ⟨i, hi, hji⟩ := edge_of_mem_stepCoords hmem
    have h1 := d.shape i (sel l) hji
    rw [hsel l] at h1
    rw [hXY k] at hi
    have h2 : g l ∈ dep (g k) := Finset.mem_biUnion.2 ⟨(i : ℕ) + 1, hi, by simpa using h1⟩
    have := hind (g k) (hgt k) (g l) (hgt l) h2
    exact absurd (hginj this) (ne_of_gt hkl)

/-- OAI, proof of Lemma 14.6, far case: "Root the two blocks at `c₁, c₂`. In block 1 let `x₁ₚ`
be the nearer endpoint of the prime edge ... If it contains a selected prime `q`, the nearer
endpoint of the `q`-edge is a strict ancestor of `x₁ₚ`." Cut the tree into blocks of diameter
`< D` at the vertices of a sparse depth class modulo `M = ⌊D/2⌋`; if the corrupted primes with
witnesses at distance `> D` outnumber `K` times the number of pairs of blocks, then `K` of them
share the pair of blocks `(r₁, r₂)` of edge and witness and supply type 1 tests with the common
offset `K₀ = b(r₂) − b(r₁)` along the paths `x₁ₚ → r₁` and `r₂ → w`, ordered by the depth of
`x₁ₚ`. -/
theorem far_tests {K Dn : ℕ} (hDn : 2 ≤ Dn) (F : Finset ℕ) (hF : F ⊆ d.C)
    (hlong : ∀ p ∈ F, Dn < (d.T.pathE (d.u p) (d.w p)).card)
    (hcard : ∀ Rc, Dn / 2 * Rc ≤ n + 1 + Dn / 2 → Rc * Rc * K ≤ F.card) :
    ∃ r₁ ∈ d.T.V, ∃ r₂ ∈ d.T.V, ∃ δ : Fin K → Finset (Fin n × Bool) × Fin r,
      (∀ k, (δ k).1.card ≤ 2 * Dn) ∧
      Function.Injective (fun k => (δ k).2) ∧ (∀ k, (δ k).2 ∉ stepCoords s (δ k).1) ∧
      (∀ k, (d.b r₂ - d.b r₁) + stepDisp h ε s (δ k).1 f ≠ 0 ∧
        ((f (δ k).2 : ℕ) : ℤ) ∣ (d.b r₂ - d.b r₁) + stepDisp h ε s (δ k).1 f) ∧
      (∀ k l : Fin K, k < l → (δ l).2 ∉ stepCoords s (δ k).1) := by
  set M := Dn / 2 with hM
  have hM0 : 0 < M := by omega
  have h2M : 2 * M ≤ Dn := by omega
  obtain ⟨s₀, hs₀, hsparse⟩ := d.T.exists_sparse_depth_class hM0
  set R := insert 0 (d.T.V.filter fun v => d.T.depth v % M = s₀) with hR
  have hR0 : 0 ∈ R := Finset.mem_insert_self _ _
  have hRV : R ⊆ d.T.V := Finset.insert_subset d.T.zero_mem (Finset.filter_subset _ _)
  have hanch : ∀ v ∈ d.T.V, d.T.depth v % M = s₀ → v ∈ R := fun v hv hvs =>
    Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hv, hvs⟩)
  have hRcard : M * R.card ≤ n + 1 + M := by
    have h1 := Finset.card_insert_le 0 (d.T.V.filter fun v => d.T.depth v % M = s₀)
    have h2 := d.card_V
    calc M * R.card ≤ M * ((d.T.V.filter fun v => d.T.depth v % M = s₀).card + 1) :=
          Nat.mul_le_mul_left _ h1
      _ = M * (d.T.V.filter fun v => d.T.depth v % M = s₀).card + M := by ring
      _ ≤ n + 1 + M := by omega
  -- farness: the edge and the witness lie in different blocks
  have hsplit : ∀ p ∈ F, d.T.blockRoot R (d.c p) ≠ d.T.blockRoot R (d.w p) := by
    intro p hp heq
    have hpC := hF hp
    obtain ⟨hcV, hc0⟩ := d.c_mem p hpC
    have hwV := (d.w_mem p hpC).1
    have h1 := d.T.card_pathE_block hR0 hM0 hs₀ hanch hcV hwV heq
    have h2 := d.T.card_pathE_nearEnd_le hcV hc0 (d.w p) (u := d.c p) (Or.inl rfl)
    have h3 := hlong p hp
    simp only [CorData.u] at h3
    omega
  -- pigeonhole over pairs of blocks
  have hmaps : ∀ p ∈ F, (d.T.blockRoot R (d.c p), d.T.blockRoot R (d.w p)) ∈ R ×ˢ R := by
    intro p hp
    have hpC := hF hp
    exact Finset.mem_product.2
      ⟨(Finset.mem_inter.1 (d.T.blockRoot_mem hR0 (d.c_mem p hpC).1)).2,
        (Finset.mem_inter.1 (d.T.blockRoot_mem hR0 (d.w_mem p hpC).1)).2⟩
  obtain ⟨⟨r₁, r₂⟩, hrr, hG⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
    ⟨(0, 0), Finset.mem_product.2 ⟨hR0, hR0⟩⟩
    (by rw [Finset.card_product]; exact hcard _ hRcard)
  set G := F.filter fun p => (d.T.blockRoot R (d.c p), d.T.blockRoot R (d.w p)) = (r₁, r₂)
    with hGdef
  have hGF : G ⊆ F := Finset.filter_subset _ _
  have hG1 : ∀ p ∈ G, d.T.blockRoot R (d.c p) = r₁ := fun p hp =>
    (Prod.mk.inj (Finset.mem_filter.1 hp).2).1
  have hG2 : ∀ p ∈ G, d.T.blockRoot R (d.w p) = r₂ := fun p hp =>
    (Prod.mk.inj (Finset.mem_filter.1 hp).2).2
  have hr₁R : r₁ ∈ R := (Finset.mem_product.1 hrr).1
  have hr₂R : r₂ ∈ R := (Finset.mem_product.1 hrr).2
  have hr₁V : r₁ ∈ d.T.V := hRV hr₁R
  have hr₂V : r₂ ∈ d.T.V := hRV hr₂R
  -- order the primes of `G` by the depth of the low endpoint of their edges
  set x₁ : ℕ → ℕ := fun p => d.T.lowEnd R (d.c p) with hx₁
  set key : ℕ → Lex (ℕ × ℕ) := fun p => toLex (d.T.depth (x₁ p), p) with hkey
  have hkeyinj : Function.Injective key := by
    intro p q hpq
    have := congrArg (fun z => (ofLex z).2) hpq
    simpa [key] using this
  set Gk := G.image key with hGk
  have hGkc : Gk.card = G.card := Finset.card_image_of_injective _ hkeyinj
  have hKG : K ≤ Gk.card := by rw [hGkc]; exact hG
  set E : Fin K → Lex (ℕ × ℕ) := fun k => Gk.orderEmbOfFin rfl (Fin.castLE hKG k) with hE
  set g : Fin K → ℕ := fun k => (ofLex (E k)).2 with hg
  have hgspec : ∀ k, g k ∈ G ∧ key (g k) = E k := by
    intro k
    obtain ⟨p, hp, hpk⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem Gk rfl (Fin.castLE hKG k))
    have hgk : g k = p := by
      show (ofLex (E k)).2 = p
      rw [show E k = key p from hpk.symm]
      rfl
    rw [hgk]
    exact ⟨hp, hpk⟩
  have hginj : Function.Injective g := by
    intro k l hkl
    have h1 : E k = E l := by rw [← (hgspec k).2, ← (hgspec l).2, hkl]
    exact Fin.castLE_injective hKG ((Gk.orderEmbOfFin rfl).injective h1)
  have hdepth : ∀ k l : Fin K, k < l → d.T.depth (x₁ (g k)) ≤ d.T.depth (x₁ (g l)) := by
    intro k l hkl
    have h1 : E k < E l := (Gk.orderEmbOfFin rfl).strictMono
      ((Fin.castLE_lt_castLE_iff hKG).2 hkl)
    rw [← (hgspec k).2, ← (hgspec l).2] at h1
    rcases Prod.Lex.toLex_lt_toLex.1 h1 with h2 | ⟨h2, -⟩
    · exact h2.le
    · exact h2.le
  have hgC : ∀ k, g k ∈ d.C := fun k => hF (hGF (hgspec k).1)
  choose sel hsel using fun k => d.surj (g k) (hgC k)
  -- facts on the primes of `G`
  have hfacts : ∀ p ∈ G, d.T.blockRoot R (x₁ p) = r₁ ∧ x₁ p ∈ d.T.V ∧
      d.T.anc (d.w p) \ d.T.anc r₂ ⊆ d.T.pathE (d.T.blockRoot R (d.w p)) (d.w p) ∧
      d.T.anc (x₁ p) \ d.T.anc r₁ ⊆ d.T.pathE (d.T.blockRoot R (x₁ p)) (x₁ p) ∧
      d.b r₂ - d.b r₁ + stepDisp h ε s (gapSteps n (d.T.anc (d.w p) \ d.T.anc r₂)
        (d.T.anc (x₁ p) \ d.T.anc r₁)) f = d.b (d.w p) - d.b (x₁ p) := by
    intro p hp
    have hpC := hF (hGF hp)
    obtain ⟨hcV, hc0⟩ := d.c_mem p hpC
    have hwV := (d.w_mem p hpC).1
    have hbx : d.T.blockRoot R (x₁ p) = r₁ := by
      rw [hx₁]; simp only; rw [d.T.blockRoot_lowEnd hcV hc0, hG1 p hp]
    have hxV : x₁ p ∈ d.T.V := d.T.lowEnd_mem_V hcV hc0
    have hr2 : r₂ ∈ d.T.anc (d.w p) := by
      have := (Finset.mem_inter.1 (d.T.blockRoot_mem hR0 hwV)).1
      rwa [hG2 p hp] at this
    have hr1 : r₁ ∈ d.T.anc (x₁ p) := by
      have := (Finset.mem_inter.1 (d.T.blockRoot_mem hR0 hxV)).1
      rwa [hbx] at this
    have hXs : d.T.anc (d.w p) \ d.T.anc r₂ ⊆ d.T.pathE (d.T.blockRoot R (d.w p)) (d.w p) := by
      rw [hG2 p hp]; intro x hx; exact Finset.mem_union_right _ hx
    have hYs : d.T.anc (x₁ p) \ d.T.anc r₁ ⊆ d.T.pathE (d.T.blockRoot R (x₁ p)) (x₁ p) := by
      rw [hbx]; intro x hx; exact Finset.mem_union_right _ hx
    refine ⟨hbx, hxV, hXs, hYs, ?_⟩
    have hedges : ∀ x ∈ (d.T.anc (d.w p) \ d.T.anc r₂) ∪ (d.T.anc (x₁ p) \ d.T.anc r₁),
        x ∈ d.T.V ∧ x ≠ 0 := by
      intro x hx
      rcases Finset.mem_union.1 hx with h1 | h1
      · obtain ⟨h2, h3, -⟩ := d.T.pathE_blockRoot_spec hR0 hwV (hXs h1)
        exact ⟨h2, h3⟩
      · obtain ⟨h2, h3, -⟩ := d.T.pathE_blockRoot_spec hR0 hxV (hYs h1)
        exact ⟨h2, h3⟩
    rw [d.disp _ _ hedges]
    have e1 := d.tree r₂ hr₂V (d.w p) hwV
    have e2 := d.tree r₁ hr₁V (x₁ p) hxV
    rw [Finset.sdiff_eq_empty_iff_subset.2 (d.T.anc_subset_of_mem hwV hr2),
      Finset.sum_empty, sub_zero] at e1
    rw [Finset.sdiff_eq_empty_iff_subset.2 (d.T.anc_subset_of_mem hxV hr1),
      Finset.sum_empty, sub_zero] at e2
    rw [← e1, ← e2]
    ring
  refine ⟨r₁, hr₁V, r₂, hr₂V, fun k => (gapSteps n (d.T.anc (d.w (g k)) \ d.T.anc r₂)
    (d.T.anc (x₁ (g k)) \ d.T.anc r₁), sel k), ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨hbx, hxV, hXs, hYs, -⟩ := hfacts _ (hgspec k).1
    have hpC := hgC k
    have hwV := (d.w_mem _ hpC).1
    refine (corrupt_card_gapSteps_le _ _).trans ?_
    have h1 := Finset.card_le_card hXs
    have h2 := Finset.card_le_card hYs
    rw [hG2 _ (hgspec k).1] at h1
    rw [hbx] at h2
    have h3 := d.T.card_pathE_block hR0 hM0 hs₀ hanch hr₂V hwV
      (by rw [d.T.blockRoot_self hr₂V hr₂R, hG2 _ (hgspec k).1])
    have h4 := d.T.card_pathE_block hR0 hM0 hs₀ hanch hr₁V hxV
      (by rw [d.T.blockRoot_self hr₁V hr₁R, hbx])
    omega
  · intro k l hkl
    apply hginj
    rw [← hsel k, ← hsel l]
    exact congrArg f hkl
  · intro k hmem
    obtain ⟨hbx, hxV, hXs, hYs, -⟩ := hfacts _ (hgspec k).1
    have hpC := hgC k
    obtain ⟨hcV, hc0⟩ := d.c_mem _ hpC
    have hwV := (d.w_mem _ hpC).1
    rcases Finset.mem_union.1 (d.c_mem_of_mem_stepCoords hpC (hsel k) hmem) with h1 | h1
    · have h2 := (d.T.pathE_blockRoot_spec hR0 hwV (hXs h1)).2.2.2.1
      exact hsplit _ (hGF (hgspec k).1) h2
    · have h2 := hYs h1
      rw [hx₁] at h2
      simp only at h2
      rw [d.T.blockRoot_lowEnd hcV hc0] at h2
      exact d.T.not_mem_pathE_lowEnd hR0 hcV hc0 h2
  · intro k
    obtain ⟨-, -, -, -, hdisp⟩ := hfacts _ (hgspec k).1
    simp only
    rw [hdisp, hsel k]
    exact d.endpoint_disp (hgC k) d.T.lowEnd_eq_or
  · intro k l hkl hmem
    obtain ⟨hbx, hxV, hXs, hYs, -⟩ := hfacts _ (hgspec k).1
    have hpC := hgC k
    have hwV := (d.w_mem _ hpC).1
    rcases Finset.mem_union.1 (d.c_mem_of_mem_stepCoords (hgC l) (hsel l) hmem) with h1 | h1
    · have h2 := (d.T.pathE_blockRoot_spec hR0 hwV (hXs h1)).2.2.2.1
      rw [hG1 _ (hgspec l).1, hG2 _ (hgspec k).1] at h2
      apply hsplit _ (hGF (hgspec k).1)
      rw [hG1 _ (hgspec k).1, hG2 _ (hgspec k).1, h2]
    · have h2 := (d.T.pathE_blockRoot_spec hR0 hxV (hYs h1)).2.2.2.2
      have h3 := hdepth k l hkl
      simp only [hx₁] at h2 h3
      omega

end CorData

/-! ### The tests supplied by a line of the class -/

/-- The logarithmic size of the tests: `log(|K₀| + |P| h e^{BJ}) ≤ log(K + 2D h e^{BJ} + 1)`
for `|K₀| ≤ K` and `|P| ≤ 2D`. -/
theorem corrupt_log_le {B : ℝ} {h J Kmax Dn Pc : ℕ} {K₀ : ℤ} (hK₀ : |K₀| ≤ (Kmax : ℤ))
    (hP : Pc ≤ 2 * Dn) :
    Real.log (|(K₀ : ℝ)| + Pc * h * Real.exp B ^ J) ≤
      Real.log ((Kmax : ℝ) + ((2 * Dn : ℕ) : ℝ) * h * Real.exp B ^ J + 1) := by
  have hK : |(K₀ : ℝ)| ≤ Kmax := by rw [← Int.cast_abs]; exact_mod_cast hK₀
  have hE : 0 ≤ (h : ℝ) * Real.exp B ^ J := by positivity
  have hP' : (Pc : ℝ) * h * Real.exp B ^ J ≤ ((2 * Dn : ℕ) : ℝ) * h * Real.exp B ^ J := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP) hE
  have hx0 : 0 ≤ |(K₀ : ℝ)| + Pc * h * Real.exp B ^ J := by positivity
  rcases hx0.lt_or_eq with hx | hx
  · exact Real.log_le_log hx (by linarith)
  · rw [← hx, Real.log_zero]
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ ((2 * Dn : ℕ) : ℝ) * h * Real.exp B ^ J := by positivity
    have : (0 : ℝ) ≤ Kmax := Nat.cast_nonneg _
    linarith

/-- OAI, proof of Lemma 14.6, for an abstract line with signs `sg`, labels `lab` (at most `J`
prime factors, values at most `L`), prime values `f` and shape `s`: if the corrupted primes are
numerous compared with the near-case and the far-case thresholds, the line supplies a
triangular family of `K` type 1 step tests with a common offset `|K₀| ≤ 2nhL` and at most `2D`
steps each, holding at `f`. -/
theorem corrupt_tests_core (h : ℕ) {B : ℝ} (hB0 : 0 ≤ B) {n r J Dn K Lab : ℕ} (hK : 0 < K)
    (sg : ℕ → Bool) (lab : ℕ → ℕ) (hlabJ : ∀ i < n, (lab i).primeFactors.card ≤ J)
    (hlabL : ∀ i < n, lab i ≤ Lab)
    (ε : Fin n → Bool) (hsg : ∀ i : Fin n, sg i = ε i)
    (s : Fin n → Finset (Fin r)) (f : Fin r → ℕ)
    (hs : ∀ (i : Fin n) (j : Fin r), j ∈ s i ↔ f j ∈ (lab i).primeFactors)
    (hsJ : ∀ i, (s i).card ≤ J)
    (hdec : ∀ i : Fin n, ∏ j ∈ s i, f j = lab i)
    (hsurj : ∀ p ∈ lineSupp n lab, ∃ j, f j = p) (hDn : 2 ≤ Dn)
    (hA : 2 * ((2 * (Dn * J) + 1) * K) ≤ (corruptSet h B n sg lab).card)
    (hRc : ∀ Rc, Dn / 2 * Rc ≤ n + 1 + Dn / 2 →
      2 * (Rc * Rc * K) ≤ (corruptSet h B n sg lab).card) :
    ∃ K₀ : ℤ, ∃ δ : Fin K → Finset (Fin n × Bool) × Fin r,
      K₀ ∈ Finset.Icc (-((2 * n * h * Lab : ℕ) : ℤ)) ((2 * n * h * Lab : ℕ) : ℤ) ∧
      (∀ k, (δ k).1.card ≤ 2 * Dn) ∧
      OAITest.Triangular (corTests h ε s K hK K₀ δ) K B
        (Real.log (((2 * n * h * Lab : ℕ) : ℝ) + ((2 * Dn : ℕ) : ℝ) * h * Real.exp B ^ J + 1)) ∧
      ∀ j, (corTests h ε s K hK K₀ δ j).Holds f := by
  set T := lineTree n (pathOff h sg lab) with hT
  set C := corruptSet h B n sg lab with hC
  have key : ∀ p : ℕ, ∃ c w : ℕ, p ∈ C → (c ≠ 0 ∧ c ∈ T.V ∧ w ∈ T.V ∧ w ≠ c ∧ w ≠ T.par c ∧
      (∀ i < n, p ∣ lab i → i = c - 1) ∧
      (p : ℤ) ∣ pathOff h sg lab w - pathOff h sg lab c ∧
      (p : ℤ) ∣ pathOff h sg lab w - pathOff h sg lab (T.par c)) := by
    intro p
    by_cases hp : p ∈ C
    · obtain ⟨c, w, hcw⟩ := corrupt_prime_facts (Finset.mem_filter.1 hp).2
      exact ⟨c, w, fun _ => hcw⟩
    · exact ⟨0, 0, fun h => absurd h hp⟩
  choose c w hcw using key
  have hedge : ∀ x ∈ T.V, x ≤ n := fun x hx => (mem_lineTree_V.1 hx).1
  have hterm : ∀ io : Fin n × Bool, stepTerm h ε s f io = (if io.2 then 1 else -1) *
      (pathOff h sg lab ((io.1 : ℕ) + 1) - pathOff h sg lab ((io.1 : ℕ) + 1 - 1)) := by
    intro io
    unfold stepTerm
    rw [Nat.add_sub_cancel, pathOff_succ, hsg io.1]
    have h1 : ∏ j ∈ s io.1, ((f j : ℕ) : ℤ) = (lab io.1 : ℤ) := by
      rw [← hdec io.1]; push_cast; rfl
    rw [h1]
    ring
  let d : CorData h n r J ε s f :=
    { T := T, b := pathOff h sg lab, lab := lab, C := C, c := c, w := w
      edge := hedge
      card_V := by
        show ((Finset.range (n + 1)).filter _).card ≤ n + 1
        exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
      inj := fun x hx y hy hxy => lineTree_inj hx hy hxy
      c_mem := fun p hp => ⟨(hcw p hp).2.1, (hcw p hp).1⟩
      w_mem := fun p hp => ⟨(hcw p hp).2.2.1, (hcw p hp).2.2.2.1, (hcw p hp).2.2.2.2.1⟩
      dvd_c := fun p hp => (hcw p hp).2.2.2.2.2.2.1
      dvd_par := fun p hp => (hcw p hp).2.2.2.2.2.2.2
      coord := by
        intro p hp j io hj hjs
        have h1 := (hs io.1 j).1 hjs
        rw [hj] at h1
        have h2 := (hcw p hp).2.2.2.2.2.1 io.1 io.1.2 (Nat.dvd_of_mem_primeFactors h1)
        have h3 := (hcw p hp).1
        omega
      surj := fun p hp => hsurj p (Finset.mem_filter.1 hp).1
      shape := fun i j hj => (hs i j).1 hj
      labJ := hlabJ
      disp := by
        intro X Y hXY
        have hX : ∀ x ∈ X, x ≠ 0 ∧ x ≤ n := fun x hx =>
          ⟨(hXY x (Finset.mem_union_left _ hx)).2,
            hedge x (hXY x (Finset.mem_union_left _ hx)).1⟩
        have hY : ∀ x ∈ Y, x ≠ 0 ∧ x ≤ n := fun x hx =>
          ⟨(hXY x (Finset.mem_union_right _ hx)).2,
            hedge x (hXY x (Finset.mem_union_right _ hx)).1⟩
        unfold stepDisp
        rw [Finset.sum_congr rfl fun io _ => hterm io]
        exact gapSteps_sum hX hY (fun x => pathOff h sg lab x - pathOff h sg lab (x - 1))
      tree := by
        intro u hu v hv
        have h2 := T.pos_sub_pos (fun x => pathOff h sg lab x - pathOff h sg lab (x - 1)) hu hv
        rw [lineTree_pos (pathOff_zero h sg lab) hv, lineTree_pos (pathOff_zero h sg lab) hu]
          at h2
        exact h2 }
  have hgood : ∀ (K₀ : ℤ) (P : Finset (Fin n × Bool)) (sel : Fin r),
      |K₀| ≤ ((2 * n * h * Lab : ℕ) : ℤ) → P.card ≤ 2 * Dn →
      (dvdTest h ε s P K₀ sel).Good B
        (Real.log (((2 * n * h * Lab : ℕ) : ℝ) + ((2 * Dn : ℕ) : ℝ) * h * Real.exp B ^ J + 1)) :=
    fun K₀ P sel hK₀ hP =>
      corrupt_good_mono (dvdTest_good h ε s P K₀ hB0 hsJ sel) (corrupt_log_le hK₀ hP)
  set N := C.filter fun p => (d.T.pathE (d.u p) (d.w p)).card ≤ Dn with hN
  set F := C.filter fun p => ¬ (d.T.pathE (d.u p) (d.w p)).card ≤ Dn with hF
  have hNF : N.card + F.card = C.card := Finset.card_filter_add_card_filter_not _
  by_cases hcase : C.card ≤ 2 * N.card
  · obtain ⟨δ, hcard, hinj, hown, hZ, hlater⟩ := d.near_tests (K := K) N
      (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.1 hp).2) (by omega)
    obtain ⟨htri, hholds⟩ := corrupt_assemble h ε s f hK 0 δ hinj hown hZ hlater
      fun k => hgood 0 _ _ (by rw [abs_zero]; exact Nat.cast_nonneg _)
        ((hcard k).trans (by omega))
    exact ⟨0, δ, Finset.mem_Icc.2 ⟨neg_nonpos.2 (Nat.cast_nonneg _), Nat.cast_nonneg _⟩,
      fun k => (hcard k).trans (by omega), htri, hholds⟩
  · obtain ⟨r₁, hr₁, r₂, hr₂, δ, hcard, hinj, hown, hZ, hlater⟩ := d.far_tests (K := K) hDn F
      (Finset.filter_subset _ _) (fun p hp => by have := (Finset.mem_filter.1 hp).2; omega)
      (fun Rc hR => by have := hRc Rc hR; omega)
    have hK₀ : |d.b r₂ - d.b r₁| ≤ ((2 * n * h * Lab : ℕ) : ℤ) := by
      have hr₂n := hedge r₂ hr₂
      have hr₁n := hedge r₁ hr₁
      have h1 := corrupt_abs_pathOff_le h sg lab (L := Lab) (j := r₂)
        (fun i hi => hlabL i (by omega))
      have h2 := corrupt_abs_pathOff_le h sg lab (L := Lab) (j := r₁)
        (fun i hi => hlabL i (by omega))
      have h3 : r₂ * h * Lab + r₁ * h * Lab ≤ 2 * n * h * Lab := by
        have e1 : r₂ * h * Lab ≤ n * h * Lab :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr₂n)
        have e2 : r₁ * h * Lab ≤ n * h * Lab :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr₁n)
        have e3 : 2 * n * h * Lab = n * h * Lab + n * h * Lab := by ring
        omega
      have h3' : ((r₂ * h * Lab : ℕ) : ℤ) + ((r₁ * h * Lab : ℕ) : ℤ) ≤
          ((2 * n * h * Lab : ℕ) : ℤ) := by exact_mod_cast h3
      calc |d.b r₂ - d.b r₁| ≤ |d.b r₂| + |d.b r₁| := abs_sub _ _
        _ ≤ _ := by
          show |pathOff h sg lab r₂| + |pathOff h sg lab r₁| ≤ _
          linarith
    obtain ⟨htri, hholds⟩ := corrupt_assemble h ε s f hK _ δ hinj hown hZ hlater
      fun k => hgood _ _ _ hK₀ (hcard k)
    exact ⟨_, δ, Finset.mem_Icc.2 (abs_le.1 hK₀), hcard, htri, hholds⟩

/-- Labels of an admissible family are at most `⌊e^B⌋^J`. -/
theorem corrupt_lab_le {B : ℝ} (hB : 0 ≤ B) {D : Finset ℕ} {J : ℕ} (hDok : LabelsOK B D J)
    {d : ℕ} (hd : d ∈ D) : d ≤ ⌊Real.exp B⌋₊ ^ J := by
  obtain ⟨hsq, hS, hJ⟩ := hDok d hd
  have h1 : 1 ≤ ⌊Real.exp B⌋₊ := (Nat.one_le_floor_iff _).2 (Real.one_le_exp hB)
  calc d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    _ ≤ ⌊Real.exp B⌋₊ ^ d.primeFactors.card :=
        Finset.prod_le_pow_card _ _ _ fun p hp => lt_of_mem_bandSet_exp (hS hp)
    _ ≤ ⌊Real.exp B⌋₊ ^ J := Nat.pow_le_pow_right h1 hJ

/-- OAI, proof of Lemma 14.6: a line with many corrupted primes supplies `K` triangular type 1
step tests holding at its encoded prime values. -/
theorem corrupt_tests_exist (h : ℕ) {B : ℝ} (hB0 : 0 ≤ B) {D : Finset ℕ} {J : ℕ}
    (hDok : LabelsOK B D J) {n Dn K : ℕ} (hK : 0 < K) (hDn : 2 ≤ Dn) (ε : Fin n → Bool)
    (e : Fin n → D)
    (hA : 2 * ((2 * (Dn * J) + 1) * K) ≤ (corruptSet h B n (extSgn ε) (extLab e)).card)
    (hRc : ∀ Rc, Dn / 2 * Rc ≤ n + 1 + Dn / 2 →
      2 * (Rc * Rc * K) ≤ (corruptSet h B n (extSgn ε) (extLab e)).card) :
    ∃ K₀ : ℤ, ∃ δ : Fin K → Finset (Fin n × Bool) × Fin (tupR (labTup e)),
      K₀ ∈ Finset.Icc (-((2 * n * h * ⌊Real.exp B⌋₊ ^ J : ℕ) : ℤ))
        ((2 * n * h * ⌊Real.exp B⌋₊ ^ J : ℕ) : ℤ) ∧
      (∀ k, (δ k).1.card ≤ 2 * Dn) ∧
      OAITest.Triangular (corTests h ε (tupShape (labTup e)) K hK K₀ δ) K B
        (Real.log (((2 * n * h * ⌊Real.exp B⌋₊ ^ J : ℕ) : ℝ) +
          ((2 * Dn : ℕ) : ℝ) * h * Real.exp B ^ J + 1)) ∧
      ∀ j, (corTests h ε (tupShape (labTup e)) K hK K₀ δ j).Holds (tupF (labTup e)) := by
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
  have hsJ : ∀ i, (tupShape (labTup e) i).card ≤ J := fun i => by
    rw [card_tupShape]; exact (hDok _ (e i).2).2.2
  exact corrupt_tests_core h hB0 hK (extSgn ε) (extLab e)
    (fun i hi => (hDok _ (extLab_mem e hi)).2.2)
    (fun i hi => corrupt_lab_le hB0 hDok (extLab_mem e hi)) ε hsg
    (tupShape (labTup e)) (tupF (labTup e)) hs hsJ hdec hsurj hDn hA hRc

/-! ### The numerics -/

/-- The distance threshold `D = ⌊B^{1-3ρ}⌋` separating the near and far cases. -/
def corDn (B : ℝ) : ℕ := ⌊B ^ (1 - 3 * oaiRho)⌋₊

/-- The bound `2nh⌊e^B⌋^J` for the common offsets. -/
def corKmax (h : ℕ) (C₀ B : ℝ) : ℕ := 2 * oaiEll B * h * ⌊Real.exp B⌋₊ ^ oaiJ C₀ B

/-- The logarithmic size `log(K_max + 2Dh e^{BJ} + 1)` of the tests. -/
def corM (h : ℕ) (C₀ B : ℝ) : ℝ :=
  Real.log ((corKmax h C₀ B : ℝ) + ((2 * corDn B : ℕ) : ℝ) * h * Real.exp B ^ oaiJ C₀ B + 1)

/-- The description count `(2K_max + 1) ((2n+1)^{2D} (nJ+1))^K`. -/
def corDmax (h : ℕ) (C₀ B : ℝ) : ℕ :=
  (2 * corKmax h C₀ B + 1) *
    ((2 * oaiEll B + 1) ^ (2 * corDn B) * (oaiEll B * oaiJ C₀ B + 1)) ^ oaiK B

/-- The counting conditions of both cases hold for large `B`: with `t = B^{1/5000}`, one has
`D ≤ t^{4250}`, `J ≪ t^{50}`, `K ≤ 2t`, and a number `R` of blocks with `⌊D/2⌋ R ≤ n + 1 + ⌊D/2⌋`
satisfies `R ≤ 13 t^{750}`, while `B^{1−2ρ} = t^{4500}`. -/
theorem corrupt_count_numerics (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∀ᶠ B : ℝ in atTop,
    2 ≤ corDn B ∧ ∀ m : ℕ, B ^ (1 - 2 * oaiRho) ≤ m →
      2 * ((2 * (corDn B * oaiJ C₀ B) + 1) * oaiK B) ≤ m ∧
      ∀ Rc : ℕ, corDn B / 2 * Rc ≤ oaiEll B + 1 + corDn B / 2 →
        2 * (Rc * Rc * oaiK B) ≤ m := by
  set A := 100 * C₀ + 1 with hA
  have ht : Tendsto (fun B : ℝ => B ^ ((1 : ℝ) / 5000)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    ht.eventually_ge_atTop (max (4 * (2 * A + 1)) 676)] with B hB1 htB
  set t := B ^ ((1 : ℝ) / 5000) with htdef
  have hB0 : 0 < B := by linarith
  have htpow : ∀ (k : ℕ) (a : ℝ), a = k / 5000 → B ^ a = t ^ k := by
    intro k a ha
    rw [ha, htdef, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
    congr 1; ring
  have ht676 : 676 ≤ t := le_trans (le_max_right _ _) htB
  have htA : 4 * (2 * A + 1) ≤ t := le_trans (le_max_left _ _) htB
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hBt : B = t ^ 5000 := by
    rw [← htpow 5000 1 (by norm_num), Real.rpow_one]
  have hDnle : (corDn B : ℝ) ≤ t ^ 4250 := by
    rw [← htpow 4250 (1 - 3 * oaiRho) (by norm_num [oaiRho])]
    exact Nat.floor_le (Real.rpow_nonneg hB0.le _)
  have hDnge : t ^ 4250 - 1 < (corDn B : ℝ) := by
    rw [← htpow 4250 (1 - 3 * oaiRho) (by norm_num [oaiRho])]
    have := Nat.lt_floor_add_one (B ^ (1 - 3 * oaiRho))
    unfold corDn; linarith
  have hK : (oaiK B : ℝ) ≤ 2 * t := by
    have h1 : (oaiK B : ℝ) ≤ B ^ (2 * oaiEps) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hB0.le _)).le
    rw [htpow 1 (2 * oaiEps) (by norm_num [oaiEps]), pow_one] at h1
    linarith
  have hJ : (oaiJ C₀ B : ℝ) ≤ A * t ^ 50 := by
    have h1 := oaiJ_le (by linarith : (0 : ℝ) ≤ C₀) hB1
    have h2 : Real.log B ≤ B ^ ((1 : ℝ) / 100) / (1 / 100) :=
      Real.log_le_rpow_div hB0.le (by norm_num)
    rw [htpow 50 ((1 : ℝ) / 100) (by norm_num)] at h2
    have h3 : 1 ≤ t ^ 50 := one_le_pow₀ ht1
    have h4 : C₀ * Real.log B ≤ C₀ * (100 * t ^ 50) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hA]; nlinarith
  have hn : (oaiEll B : ℝ) ≤ 2 * t ^ 5000 := by
    unfold oaiEll; push_cast
    have := Nat.floor_le hB0.le; rw [← hBt]; linarith
  have hm : ∀ m : ℕ, B ^ (1 - 2 * oaiRho) ≤ m → t ^ 4500 ≤ (m : ℝ) := by
    intro m hm; rwa [htpow 4500 _ (by norm_num [oaiRho])] at hm
  have ht4250 : t ≤ t ^ 4250 := le_self_pow₀ ht1 (by norm_num)
  refine ⟨?_, fun m hm' => ⟨?_, fun Rc hRc => ?_⟩⟩
  · have h1 : (1 : ℝ) < corDn B := by linarith
    have h2 : 1 < corDn B := by exact_mod_cast h1
    omega
  · have hm4500 := hm m hm'
    suffices hsuff : ((2 * ((2 * (corDn B * oaiJ C₀ B) + 1) * oaiK B) : ℕ) : ℝ) ≤ m by
      exact_mod_cast hsuff
    push_cast
    have hDJ : (corDn B : ℝ) * oaiJ C₀ B ≤ A * t ^ 4300 := by
      calc (corDn B : ℝ) * oaiJ C₀ B ≤ t ^ 4250 * (A * t ^ 50) :=
            mul_le_mul hDnle hJ (Nat.cast_nonneg _) (by positivity)
        _ = A * t ^ 4300 := by ring
    have h1 : 1 ≤ t ^ 4300 := one_le_pow₀ ht1
    have h2 : 2 * ((corDn B : ℝ) * oaiJ C₀ B) + 1 ≤ (2 * A + 1) * t ^ 4300 := by nlinarith
    have h3 : 2 * ((2 * ((corDn B : ℝ) * oaiJ C₀ B) + 1) * oaiK B) ≤
        2 * (((2 * A + 1) * t ^ 4300) * (2 * t)) := by
      have := mul_le_mul h2 hK (Nat.cast_nonneg _) (by positivity)
      linarith
    have h4 : 4 * (2 * A + 1) * t ^ 4301 ≤ t ^ 4500 := by
      have e1 : t ^ 4500 = t ^ 199 * t ^ 4301 := by ring
      have e2 : 4 * (2 * A + 1) ≤ t ^ 199 := htA.trans (le_self_pow₀ ht1 (by norm_num))
      rw [e1]
      exact mul_le_mul_of_nonneg_right e2 (by positivity)
    have e3 : 2 * (((2 * A + 1) * t ^ 4300) * (2 * t)) = 4 * (2 * A + 1) * t ^ 4301 := by ring
    linarith
  · have hm4500 := hm m hm'
    set Mh := corDn B / 2 with hMh
    have hMh2 : corDn B ≤ 2 * Mh + 1 := by omega
    have hMhR : (corDn B : ℝ) ≤ 2 * Mh + 1 := by exact_mod_cast hMh2
    have hMhge : t ^ 4250 / 4 ≤ (Mh : ℝ) := by nlinarith
    have hRcR : (Mh : ℝ) * Rc ≤ oaiEll B + 1 + Mh := by exact_mod_cast hRc
    have hRc13 : (Rc : ℝ) ≤ 13 * t ^ 750 := by
      have h1 : 1 ≤ t ^ 750 := one_le_pow₀ ht1
      rcases Nat.eq_zero_or_pos Rc with h0 | h0
      · rw [h0]; push_cast; linarith
      · have hRc1 : (1 : ℝ) ≤ Rc := by exact_mod_cast h0
        have h2 : (Mh : ℝ) * (Rc - 1) ≤ 3 * t ^ 5000 := by
          have : (1 : ℝ) ≤ t ^ 5000 := one_le_pow₀ ht1
          nlinarith
        have h3 : t ^ 4250 / 4 * (Rc - 1) ≤ (Mh : ℝ) * (Rc - 1) :=
          mul_le_mul_of_nonneg_right hMhge (by linarith)
        have e1 : t ^ 5000 = t ^ 4250 * t ^ 750 := by ring
        have h4 : t ^ 4250 * ((Rc : ℝ) - 1 - 12 * t ^ 750) ≤ 0 := by nlinarith
        have h5 : (0 : ℝ) < t ^ 4250 := by positivity
        have h6 : (Rc : ℝ) - 1 - 12 * t ^ 750 ≤ 0 := by
          by_contra hcon
          push Not at hcon
          have := mul_pos h5 hcon
          linarith
        linarith
    suffices hsuff : ((2 * (Rc * Rc * oaiK B) : ℕ) : ℝ) ≤ m by exact_mod_cast hsuff
    push_cast
    have h1 : (Rc : ℝ) * Rc ≤ 169 * t ^ 1500 := by
      have h0 : (0 : ℝ) ≤ Rc := Nat.cast_nonneg _
      calc (Rc : ℝ) * Rc ≤ (13 * t ^ 750) * (13 * t ^ 750) :=
            mul_le_mul hRc13 hRc13 h0 (by positivity)
        _ = 169 * t ^ 1500 := by ring
    have h2 : 2 * ((Rc : ℝ) * Rc * oaiK B) ≤ 2 * (169 * t ^ 1500 * (2 * t)) := by
      have := mul_le_mul h1 hK (Nat.cast_nonneg _) (by positivity)
      linarith
    have h3 : 676 * t ^ 1501 ≤ t ^ 4500 := by
      have e1 : t ^ 4500 = t ^ 2999 * t ^ 1501 := by ring
      have e2 : 676 ≤ t ^ 2999 := ht676.trans (le_self_pow₀ ht1 (by norm_num))
      rw [e1]
      exact mul_le_mul_of_nonneg_right e2 (by positivity)
    have e3 : 2 * (169 * t ^ 1500 * (2 * t)) = 676 * t ^ 1501 := by ring
    linarith

/-- `e^B ≥ 10hB + 1` for `B ≥ 20h + 2`. -/
theorem corrupt_exp_big (h : ℕ) {B : ℝ} (hB : 20 * (h : ℝ) + 2 ≤ B) :
    10 * h * B + 1 ≤ Real.exp B := by
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hB0 : 0 ≤ B := by linarith
  have h1 := Real.pow_div_factorial_le_exp B hB0 2
  norm_num [Nat.factorial] at h1
  nlinarith

/-- `2K + 1 ≤ E·E^J` from `K ≤ 2nhE^J` and `4nh + 1 ≤ E`. -/
theorem corrupt_aux_one {Km n h E EJ : ℝ} (hKm : Km ≤ 2 * n * h * EJ)
    (hE : 4 * n * h + 1 ≤ E) (hEJ : 1 ≤ EJ) : 2 * Km + 1 ≤ E * EJ := by
  nlinarith

/-- `K + 2DhE^J + 1 ≤ E·E^J` from `K ≤ 2nhE^J` and `2nh + 2Dh + 1 ≤ E`. -/
theorem corrupt_aux_two {Km n h E EJ Dn : ℝ} (hKm : Km ≤ 2 * n * h * EJ)
    (hE : 2 * n * h + 2 * Dn * h + 1 ≤ E) (hEJ : 1 ≤ EJ) : Km + 2 * Dn * h * EJ + 1 ≤ E * EJ := by
  nlinarith

/-- The size conditions hold for large `B`: `e^B ≥ 10hB + 1` gives
`2K_max + 1 ≤ e^{B(J+1)}` and `K_max + 2Dh e^{BJ} + 1 ≤ e^{B(J+1)}`, and
`((2n+1)^{2D}(nJ+1))^K ≤ B^{(4D+3)K} ≤ e^{14 B log B}`; with `J + 1 ≤ (C₀ + 2) log B` the
description count is at most `exp((C₀ + 16) B log² B)` and the logarithmic size at most
`(C₀ + 16) B log B`. -/
theorem corrupt_size_numerics (h : ℕ) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∀ᶠ B : ℝ in atTop,
    ((corDmax h C₀ B : ℕ) : ℝ) ≤ Real.exp ((C₀ + 16) * B * Real.log B ^ 2) ∧
      0 ≤ corM h C₀ B ∧ corM h C₀ B ≤ (C₀ + 16) * B * Real.log B := by
  filter_upwards [eventually_ge_atTop (max (Real.exp 1) (max 5 (2 * C₀ + 3))),
    eventually_ge_atTop (20 * (h : ℝ) + 2)] with B hB hBh
  have hBe : Real.exp 1 ≤ B := le_trans (le_max_left _ _) hB
  have hB5 : 5 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  have hBC : 2 * C₀ + 3 ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hL1 : 1 ≤ Real.log B := by
    have := Real.log_le_log (Real.exp_pos 1) hBe
    rwa [Real.log_exp] at this
  have hL0 : 0 ≤ Real.log B := by linarith
  have hLB : Real.log B ≤ B := by linarith [Real.log_le_sub_one_of_pos hB0]
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hn : (oaiEll B : ℝ) ≤ 2 * B := by
    unfold oaiEll; push_cast
    have := Nat.floor_le hB0.le; linarith
  have hDn85 : (corDn B : ℝ) ≤ B ^ (1 - 3 * oaiRho) := Nat.floor_le (Real.rpow_nonneg hB0.le _)
  have hDn : (corDn B : ℝ) ≤ B := by
    refine hDn85.trans ?_
    calc B ^ (1 - 3 * oaiRho) ≤ B ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiRho; norm_num)
      _ = B := Real.rpow_one B
  have hJ : (oaiJ C₀ B : ℝ) ≤ C₀ * Real.log B + 1 := oaiJ_le (by linarith) hB1
  have hJ2 : (oaiJ C₀ B : ℝ) + 1 ≤ (C₀ + 2) * Real.log B := by nlinarith
  have hJ0 : (0 : ℝ) ≤ oaiJ C₀ B := Nat.cast_nonneg _
  -- the polynomial part of the description count
  have hK : (oaiK B : ℝ) ≤ B ^ (2 * oaiEps) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hB0.le _)).le
  have hX1 : 1 ≤ B ^ (1 - 3 * oaiRho) := Real.one_le_rpow hB1 (by unfold oaiRho; norm_num)
  have hY1 : 1 ≤ B ^ (2 * oaiEps) := Real.one_le_rpow hB1 (by unfold oaiEps; norm_num)
  have hXY : B ^ (1 - 3 * oaiRho) * B ^ (2 * oaiEps) ≤ B := by
    rw [← Real.rpow_add hB0]
    calc B ^ (1 - 3 * oaiRho + 2 * oaiEps) ≤ B ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiRho oaiEps; norm_num)
      _ = B := Real.rpow_one B
  have hm : (((4 * corDn B + 3) * oaiK B : ℕ) : ℝ) ≤ 14 * B := by
    push_cast
    have e1 : 4 * (corDn B : ℝ) + 3 ≤ 7 * B ^ (1 - 3 * oaiRho) := by linarith
    have e2 : (oaiK B : ℝ) ≤ 2 * B ^ (2 * oaiEps) := by linarith
    calc (4 * (corDn B : ℝ) + 3) * oaiK B
        ≤ (7 * B ^ (1 - 3 * oaiRho)) * (2 * B ^ (2 * oaiEps)) :=
          mul_le_mul e1 e2 (Nat.cast_nonneg _) (by positivity)
      _ = 14 * (B ^ (1 - 3 * oaiRho) * B ^ (2 * oaiEps)) := by ring
      _ ≤ 14 * B := by linarith
  have hb1 : ((2 * oaiEll B + 1 : ℕ) : ℝ) ≤ B ^ 2 := by push_cast; nlinarith
  have hb2 : ((oaiEll B * oaiJ C₀ B + 1 : ℕ) : ℝ) ≤ B ^ 3 := by
    push_cast
    have hJB : (oaiJ C₀ B : ℝ) ≤ C₀ * B + 1 := by
      have : C₀ * Real.log B ≤ C₀ * B := mul_le_mul_of_nonneg_left hLB (by linarith)
      linarith
    have e1 : (oaiEll B : ℝ) * oaiJ C₀ B ≤ 2 * B * (C₀ * B + 1) :=
      mul_le_mul hn hJB hJ0 (by linarith)
    have e2 : (2 * C₀ + 3) * B ^ 2 ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right hBC (sq_nonneg B)
    nlinarith
  have h2 : ((((2 * oaiEll B + 1) ^ (2 * corDn B) * (oaiEll B * oaiJ C₀ B + 1)) ^ oaiK B : ℕ) :
      ℝ) ≤ Real.exp (14 * B * Real.log B) := by
    have hcast : ((((2 * oaiEll B + 1) ^ (2 * corDn B) * (oaiEll B * oaiJ C₀ B + 1)) ^
        oaiK B : ℕ) : ℝ) = (((2 * oaiEll B + 1 : ℕ) : ℝ) ^ (2 * corDn B) *
          ((oaiEll B * oaiJ C₀ B + 1 : ℕ) : ℝ)) ^ oaiK B := by
      simp only [Nat.cast_pow, Nat.cast_mul]
    calc ((((2 * oaiEll B + 1) ^ (2 * corDn B) * (oaiEll B * oaiJ C₀ B + 1)) ^ oaiK B : ℕ) : ℝ)
        = (((2 * oaiEll B + 1 : ℕ) : ℝ) ^ (2 * corDn B) *
          ((oaiEll B * oaiJ C₀ B + 1 : ℕ) : ℝ)) ^ oaiK B := hcast
      _ ≤ ((B ^ 2) ^ (2 * corDn B) * B ^ 3) ^ oaiK B := by gcongr
      _ = B ^ ((4 * corDn B + 3) * oaiK B) := by ring
      _ = Real.exp ((((4 * corDn B + 3) * oaiK B : ℕ) : ℝ) * Real.log B) :=
          classNum_pow_eq_exp_mul_log hB0 _
      _ ≤ Real.exp (14 * B * Real.log B) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hm hL0)
  -- the exponential part
  have hEbig := corrupt_exp_big h hBh
  have hnh : (oaiEll B : ℝ) * h ≤ 2 * (B * h) := by
    have := mul_le_mul_of_nonneg_right hn hh0
    linarith [show 2 * B * (h : ℝ) = 2 * (B * h) by ring]
  have hDh : (corDn B : ℝ) * h ≤ B * h := mul_le_mul_of_nonneg_right hDn hh0
  have hBh0 : 0 ≤ B * (h : ℝ) := by positivity
  have e10 : 10 * (h : ℝ) * B = 10 * (B * h) := by ring
  have hE4 : 4 * (oaiEll B : ℝ) * h + 1 ≤ Real.exp B := by
    linarith [show 4 * (oaiEll B : ℝ) * h = 4 * ((oaiEll B : ℝ) * h) by ring]
  have hE2 : 2 * (oaiEll B : ℝ) * h + 2 * (corDn B : ℝ) * h + 1 ≤ Real.exp B := by
    linarith [show 2 * (oaiEll B : ℝ) * h = 2 * ((oaiEll B : ℝ) * h) by ring,
      show 2 * (corDn B : ℝ) * h = 2 * ((corDn B : ℝ) * h) by ring]
  have hE1 : 1 ≤ Real.exp B := Real.one_le_exp hB0.le
  have hEJ1 : 1 ≤ Real.exp B ^ oaiJ C₀ B := one_le_pow₀ hE1
  have hfloor : ((⌊Real.exp B⌋₊ : ℕ) : ℝ) ^ oaiJ C₀ B ≤ Real.exp B ^ oaiJ C₀ B :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) _
  have hKmax : (corKmax h C₀ B : ℝ) ≤ 2 * oaiEll B * h * Real.exp B ^ oaiJ C₀ B := by
    have e : (corKmax h C₀ B : ℝ) = 2 * oaiEll B * h * ((⌊Real.exp B⌋₊ : ℕ) : ℝ) ^ oaiJ C₀ B := by
      unfold corKmax
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [e]
    have : (0 : ℝ) ≤ 2 * oaiEll B * h := by positivity
    exact mul_le_mul_of_nonneg_left hfloor this
  have hlogEJ : Real.log (Real.exp B * Real.exp B ^ oaiJ C₀ B) = ((oaiJ C₀ B : ℝ) + 1) * B := by
    rw [← pow_succ', Real.log_pow, Real.log_exp]; push_cast; ring
  -- the logarithmic size
  have hargeq : (corKmax h C₀ B : ℝ) + ((2 * corDn B : ℕ) : ℝ) * h * Real.exp B ^ oaiJ C₀ B + 1 =
      (corKmax h C₀ B : ℝ) + 2 * (corDn B : ℝ) * h * Real.exp B ^ oaiJ C₀ B + 1 := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  have harg : (corKmax h C₀ B : ℝ) + ((2 * corDn B : ℕ) : ℝ) * h * Real.exp B ^ oaiJ C₀ B + 1 ≤
      Real.exp B * Real.exp B ^ oaiJ C₀ B :=
    hargeq ▸ corrupt_aux_two hKmax hE2 hEJ1
  have harg1 : 1 ≤ (corKmax h C₀ B : ℝ) + ((2 * corDn B : ℕ) : ℝ) * h *
      Real.exp B ^ oaiJ C₀ B + 1 := by
    have : (0 : ℝ) ≤ ((2 * corDn B : ℕ) : ℝ) * h * Real.exp B ^ oaiJ C₀ B := by positivity
    have : (0 : ℝ) ≤ corKmax h C₀ B := Nat.cast_nonneg _
    linarith
  have hM : corM h C₀ B ≤ (C₀ + 16) * B * Real.log B := by
    unfold corM
    calc Real.log ((corKmax h C₀ B : ℝ) + ((2 * corDn B : ℕ) : ℝ) * h *
          Real.exp B ^ oaiJ C₀ B + 1)
        ≤ Real.log (Real.exp B * Real.exp B ^ oaiJ C₀ B) := Real.log_le_log (by linarith) harg
      _ = ((oaiJ C₀ B : ℝ) + 1) * B := hlogEJ
      _ ≤ (C₀ + 2) * Real.log B * B := mul_le_mul_of_nonneg_right hJ2 hB0.le
      _ ≤ (C₀ + 16) * B * Real.log B := by
          have e : 0 ≤ B * Real.log B := by positivity
          linarith [show (C₀ + 16) * B * Real.log B =
            (C₀ + 2) * Real.log B * B + 14 * (B * Real.log B) by ring]
  refine ⟨?_, ?_, hM⟩
  · -- the description count
    have h1 : ((2 * corKmax h C₀ B + 1 : ℕ) : ℝ) ≤ Real.exp (((oaiJ C₀ B : ℝ) + 1) * B) := by
      have e : ((2 * corKmax h C₀ B + 1 : ℕ) : ℝ) = 2 * (corKmax h C₀ B : ℝ) + 1 := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have e2 : Real.exp (((oaiJ C₀ B : ℝ) + 1) * B) = Real.exp B * Real.exp B ^ oaiJ C₀ B := by
        rw [← hlogEJ, Real.exp_log (by positivity)]
      calc ((2 * corKmax h C₀ B + 1 : ℕ) : ℝ) = 2 * (corKmax h C₀ B : ℝ) + 1 := e
        _ ≤ Real.exp B * Real.exp B ^ oaiJ C₀ B := corrupt_aux_one hKmax hE4 hEJ1
        _ = Real.exp (((oaiJ C₀ B : ℝ) + 1) * B) := e2.symm
    have hcast2 : ((corDmax h C₀ B : ℕ) : ℝ) = ((2 * corKmax h C₀ B + 1 : ℕ) : ℝ) *
        ((((2 * oaiEll B + 1) ^ (2 * corDn B) * (oaiEll B * oaiJ C₀ B + 1)) ^ oaiK B : ℕ) :
          ℝ) := by
      unfold corDmax; exact Nat.cast_mul _ _
    have e2 : Real.log B ≤ Real.log B ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left hL0 hL1
    have e4 : B * Real.log B ≤ B * Real.log B ^ 2 := mul_le_mul_of_nonneg_left e2 hB0.le
    have e5 : (C₀ + 16) * (B * Real.log B) ≤ (C₀ + 16) * (B * Real.log B ^ 2) :=
      mul_le_mul_of_nonneg_left e4 (by linarith)
    have e1 : ((oaiJ C₀ B : ℝ) + 1) * B ≤ (C₀ + 2) * Real.log B * B :=
      mul_le_mul_of_nonneg_right hJ2 hB0.le
    calc ((corDmax h C₀ B : ℕ) : ℝ) = ((2 * corKmax h C₀ B + 1 : ℕ) : ℝ) *
          ((((2 * oaiEll B + 1) ^ (2 * corDn B) * (oaiEll B * oaiJ C₀ B + 1)) ^ oaiK B : ℕ) :
            ℝ) := hcast2
      _ ≤ Real.exp (((oaiJ C₀ B : ℝ) + 1) * B) * Real.exp (14 * B * Real.log B) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (((oaiJ C₀ B : ℝ) + 1) * B + 14 * B * Real.log B) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((C₀ + 16) * B * Real.log B ^ 2) := by
          apply Real.exp_le_exp.2
          calc ((oaiJ C₀ B : ℝ) + 1) * B + 14 * B * Real.log B
              ≤ (C₀ + 2) * Real.log B * B + 14 * B * Real.log B := by linarith
            _ = (C₀ + 16) * (B * Real.log B) := by ring
            _ ≤ (C₀ + 16) * (B * Real.log B ^ 2) := e5
            _ = (C₀ + 16) * B * Real.log B ^ 2 := by ring
  · unfold corM
    exact Real.log_nonneg harg1

/-! ### OAI Lemma 14.6 -/

/-- OAI Lemma 14.6: lines with at least `B^{1−2ρ}` corrupted nonfixed tree primes have total
absolute contribution at most `exp(−B^{1+ε/2})` (via `exceptional_class_small`). -/
theorem corruptClass_small (h : ℕ) (τ C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      ∑ ε : Fin (oaiEll B) → Bool, ∑ e : Fin (oaiEll B) → D, tInd (CorruptClass h B ε e) *
        resAvg B (kerMaj B (oaiEll B) (extLab e) (pathOff h (extSgn ε) (extLab e))) ≤
      Real.exp (-B ^ (1 + oaiEps / 2)) := by
  filter_upwards [exceptional_class_small h τ C₀ (C₀ + 16) hC₀ (by linarith),
    corrupt_count_numerics C₀ hC₀, corrupt_size_numerics h C₀ hC₀,
    eventually_ge_atTop (1 : ℝ)] with B hexc hcnt hsize hB1
  intro H D hD
  obtain ⟨hDn, hcnt⟩ := hcnt
  obtain ⟨hDmax, hM0, hM⟩ := hsize
  have hB0 : 0 < B := by linarith
  have hK : 0 < oaiK B := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hB0 _)
  have hDok := labelsOK_of_admissible hD
  -- the descriptions: a common offset and, per test, a step set and a selected coordinate
  let n := oaiEll B
  let stepSets : Finset (Finset (Fin n × Bool)) :=
    (Finset.univ : Finset (Fin n × Bool)).powerset.filter fun A => A.card ≤ 2 * corDn B
  let Δ : (Fin n → Bool) → (r : ℕ) → (Fin n → Finset (Fin r)) →
      Finset (ℤ × (Fin (oaiK B) → Finset (Fin n × Bool) × Fin r)) := fun ε r s =>
    if r ≤ n * oaiJ C₀ B then
      ((Finset.Icc (-(corKmax h C₀ B : ℤ)) (corKmax h C₀ B : ℤ)) ×ˢ
        (Fintype.piFinset fun _ : Fin (oaiK B) =>
          stepSets ×ˢ (Finset.univ : Finset (Fin r)))).filter
        fun δ => OAITest.Triangular (corTests h ε s (oaiK B) hK δ.1 δ.2) (oaiK B) B
          (corM h C₀ B)
    else ∅
  have hstep : stepSets.card ≤ (2 * n + 1) ^ (2 * corDn B) := by
    have h1 := gap_card_powerset_le (Finset.univ : Finset (Fin n × Bool)) (2 * corDn B)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
    rw [show 2 * n = n * 2 by ring]
    exact h1
  refine hexc H D hD (fun ε e => CorruptClass h B ε e) (oaiK B) (corM h C₀ B) Δ
    (fun ε r s δ => corTests h ε s (oaiK B) hK δ.1 δ.2) (corDmax h C₀ B) hM0 hM
    (Nat.le_ceil _) hDmax ?_ ?_ ?_
  · intro ε r s δ hδ
    simp only [Δ] at hδ
    split_ifs at hδ with hr
    · exact (Finset.mem_filter.1 hδ).2
    · exact absurd hδ (Finset.notMem_empty _)
  · intro ε r s
    simp only [Δ]
    split_ifs with hr
    · refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Int.card_Icc, Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      unfold corDmax
      have e1 : ((corKmax h C₀ B : ℤ) + 1 - -(corKmax h C₀ B : ℤ)).toNat =
          2 * corKmax h C₀ B + 1 := by omega
      rw [e1]
      refine Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left ?_ _)
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul hstep (Nat.le_succ_of_le hr)
    · simp
  · intro ε e hcl
    have hcl' : B ^ (1 - 2 * oaiRho) ≤ ((corruptSet h B n (extSgn ε) (extLab e)).card : ℝ) := hcl
    obtain ⟨hA, hRc⟩ := hcnt _ hcl'
    obtain ⟨K₀, δ, hK₀, hcard, htri, hholds⟩ :=
      corrupt_tests_exist h hB0.le hDok hK hDn ε e hA hRc
    refine ⟨(K₀, δ), ?_, fun j _ => hholds j⟩
    have hr : tupR (labTup e) ≤ n * oaiJ C₀ B :=
      tupR_le fun k => (hDok _ (e k).2).2.2
    simp only [Δ, hr, ↓reduceIte, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨⟨hK₀, fun k => ?_⟩, htri⟩
    simp only [Finset.mem_univ, and_true, stepSets, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    exact hcard k

end

end GelfondSarnak.Morphic
