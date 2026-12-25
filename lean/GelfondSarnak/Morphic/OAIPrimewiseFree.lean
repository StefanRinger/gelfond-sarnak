import GelfondSarnak.Morphic.OAIPrimewise
import GelfondSarnak.Morphic.OAIGoodSingleton

/-!
# Nonfixed center tree primes in the primewise integration (OAI Lemma 16.4)

OAI, Section 16.3, proof of Lemma 16.4: "Nonfixed tree primes. A tagged nonfixed tree prime has
one occurrence. Its absolute integral is at most `2/p`: the lit residue contributes at most `1/p`
and the other residues at most `θ/p`. If the list fixes its residue, the bound only improves. An
untagged nonfixed prime on a nongood edge `Q` contributes at most
`u_Z(Q)/p + θ/p = ũ_Z(Q)/p`. Indeed its lit residue includes the normalizations of both
endpoints, and any additional activities can only reduce their product.

Now let `p` be an untagged nonfixed prime on a good edge `Q = (u, v)`. It occurs nowhere else on
the line and in no list. On its lit residue, noncorruption says that no other tree vertex is
active. Each endpoint has exactly one tree departure and no return incidence. Its entire prime
multiplier, including return factors, is therefore exactly `(1 − θ/p)β_Z² = θ(1 − θ/p)`. Let `a₀`
be its lit residue, and for `a ∈ ℤ/pℤ` define `ν_p(a) = #{0 ≤ i < ℓ : a + b_i ≡ 0 (mod p)}`. This
counts departures with multiplicity, including return departures. We have `ν_p(a₀) = 2`. On every
other residue the entire prime multiplier is exactly `−θβ_Z^{ν_p(a)}/p`. Consequently its signed
average is exactly `(θ/p)(1 − θ/p) − (θ/p²) ∑_{a≠a₀} β_Z^{ν_p(a)}
= (θ/p²)(1 − θ + ∑_{a≠a₀, ν_p(a)>0} (1 − β_Z^{ν_p(a)}))`. There are at most `r_p − 1` terms in
the last sum, where `r_p ≤ ℓ + 1` is the number of residue classes represented by tree vertices.
The displayed quantity is nonnegative and at most `θr_p/p² ≤ θ(ℓ + 1)/p² ≤ θ/(2p) = ũ_Z(Q)/p`
for sufficiently large `B`. Thus `θ = β_Z²` cancels the terms of order `1/p` before any absolute
value is taken. Removing return factors by an absolute estimate before taking this average would
not justify the calculation on the no-activity residues; here they have been retained
throughout."

## Lean form

For a line with signs `sg`, labels `lab`, offsets `b = pathOff h sg lab` and first-visit tree
`T = lineTree n b`, let `p` be a center prime, not fixed, with a tree occurrence. Then `p` occurs
on exactly one step `c − 1`, a tree step (`pwz_occ_data`), so `treeOcc T lab p = {c}`, its only
component is `Q = {par c, c}` with top `par c`, and
`optW = p⁻¹ (ũ_Z({c}) + f(Q))` (`pwz_optW_singleton`). The primewise average of `primeAvg` is
`λ^{−tok} |p⁻¹ ∑_{a<p} locFac(a) listFac(a)|`, and `locFac(a) = (1_{p ∣ a + b(c−1)} − θ/p) g(a)`
with `g(a) = ∏_{i<n} β_Z^{1_{p ∣ a + b_i}} = β_Z^{ν_p(a)}` (`pwz_locFac_eq`, `pwz_g_eq`).

* Tagged primes (`tok ≥ 1`) and untagged primes on nongood edges: the absolute average is at most
  `p⁻¹ (u_Z(Q) + θ)` (`pwz_sum_abs_le`), since at the lit residue `g(a) ≤ β_Z^{s(par c) + s(c)}`
  (`pwz_card_children_le`: the departures from both endpoints are counted by `ν_p`).
* Untagged primes on good edges: the list factor is `1` (`pwz_listFac_eq_one`), noncorruption and
  goodness give `ν_p(a₀) = 2` (`pwz_good_filter`), and `good_singleton_avg` (transported to
  `Fin p`) gives `0 ≤ avg ≤ θ n/p² ≤ θ/(2p)` (`pwz_good_sum`, using `2n ≤ p`).

The main result is `primeAvg_le_optW_free`. The hypotheses `¬ p ∣ h` and `U ⊆ goodOrigins` of
the statement are not used.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-! ### Center primes -/

theorem pwz_not_core {B : ℝ} {p : ℕ} (hp : p ∈ centerBand B) : p ∉ coreBand B := by
  intro h1
  simp only [coreBand, centerBand, Finset.mem_filter] at h1 hp
  linarith [h1.2.2.1, hp.2.2.2]

theorem pwz_prime {B : ℝ} {p : ℕ} (hp : p ∈ centerBand B) : p.Prime := by
  simp only [centerBand, Finset.mem_filter] at hp
  exact hp.2.1

/-! ### Residues modulo `p` -/

/-- The residue `a ∈ [0, p)` with `p ∣ a + t`. -/
def pwz_res (p : ℕ) (t : ℤ) : ℕ := ((-t) % (p : ℤ)).toNat

theorem pwz_res_cast {p : ℕ} (hp : 0 < p) (t : ℤ) : ((pwz_res p t : ℕ) : ℤ) = (-t) % (p : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))

theorem pwz_res_lt {p : ℕ} (hp : 0 < p) (t : ℤ) : pwz_res p t < p := by
  have h1 := pwz_res_cast hp t
  have h2 : (-t) % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  omega

theorem pwz_res_dvd {p : ℕ} (hp : 0 < p) (t : ℤ) : (p : ℤ) ∣ ((pwz_res p t : ℕ) : ℤ) + t := by
  rw [pwz_res_cast hp, Int.emod_def]
  exact ⟨-((-t) / (p : ℤ)), by ring⟩

/-- Two residues in `[0, p)` lit by the same offset coincide. -/
theorem pwz_unique {p a a' : ℕ} {t : ℤ} (ha : a < p) (ha' : a' < p) (h : (p : ℤ) ∣ (a : ℤ) + t)
    (h' : (p : ℤ) ∣ (a' : ℤ) + t) : a = a' := by
  have hd := dvd_sub h h'
  rw [show (a : ℤ) + t - ((a' : ℤ) + t) = (a : ℤ) - a' by ring] at hd
  have habs : |(a : ℤ) - a'| < p := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hd habs
  omega

/-! ### The return-factor product `g(a) = β_Z^{ν_p(a)}` -/

/-- `g(z) = ∏_{i<n} β_Z^{1_{p ∣ z + b_i}}` with `β_Z = 1/2`. -/
def pwz_g (n : ℕ) (b : ℕ → ℤ) (p : ℕ) (z : ℤ) : ℝ :=
  ∏ i ∈ Finset.range n, (if (p : ℤ) ∣ z + b i then (1 / 2 : ℝ) else 1)

theorem pwz_g_eq (n : ℕ) (b : ℕ → ℤ) (p : ℕ) (z : ℤ) :
    pwz_g n b p z = (1 / 2 : ℝ) ^ ((Finset.range n).filter fun i => (p : ℤ) ∣ z + b i).card := by
  unfold pwz_g
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem pwz_g_nonneg (n : ℕ) (b : ℕ → ℤ) (p : ℕ) (z : ℤ) : 0 ≤ pwz_g n b p z :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num

theorem pwz_g_le_one (n : ℕ) (b : ℕ → ℤ) (p : ℕ) (z : ℤ) : pwz_g n b p z ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => by split_ifs <;> norm_num) fun _ _ => by
    split_ifs <;> norm_num

/-- The kernel factor of a center prime with the single occurrence `j`. -/
theorem pwz_locFac_eq {B : ℝ} {n : ℕ} {lab : ℕ → ℕ} {b : ℕ → ℤ} {p j : ℕ}
    (hpC : p ∉ coreBand B) (hocc : occ n lab p = {j}) (z : ℤ) :
    locFac B n lab b p z =
      ((if (p : ℤ) ∣ z + b j then 1 else 0) - oaiTheta / p) * pwz_g n b p z := by
  simp only [locFac, edgeFac, oaiBeta, hpC, hocc, pwz_g, Finset.prod_singleton, ↓reduceIte]

/-! ### Trees -/

theorem pwz_off_par (n : ℕ) (b : ℕ → ℤ) (c : ℕ) : b ((lineTree n b).par c) = b (c - 1) := by
  rw [lineTree_par]
  exact firstVisit_spec b (c - 1)

/-- Tree steps have nonzero labels. -/
theorem pwz_lab_ne_zero {h n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ} {c : ℕ}
    (hc : c ∈ (lineTree n (pathOff h sg lab)).V) (hc0 : c ≠ 0) : lab (c - 1) ≠ 0 := by
  intro h0
  obtain ⟨-, hfv⟩ := mem_lineTree_V.1 hc
  obtain ⟨j, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h0
  have heq : pathOff h sg lab j = pathOff h sg lab (j + 1) := by
    rw [pathOff_succ, h0]; simp
  have := firstVisit_min (pathOff h sg lab) heq
  omega

/-- A label prime of the tree step `c − 1` divides the displacement of the edge `par c → c`. -/
theorem pwz_dvd_edge {h n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ} {p c : ℕ} (hc0 : c ≠ 0)
    (hpc : p ∣ lab (c - 1)) :
    (p : ℤ) ∣ pathOff h sg lab c - pathOff h sg lab ((lineTree n (pathOff h sg lab)).par c) := by
  rw [pwz_off_par n (pathOff h sg lab) c]
  obtain ⟨j, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hpc ⊢
  rw [pathOff_succ, add_sub_cancel_left]
  exact Dvd.dvd.mul_left (by exact_mod_cast hpc) _

/-- The component of a single edge `c` has top `par c`. -/
theorem pwz_compTop_singleton (T : RTree) {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) :
    compTop T {c} c = T.par c := by
  unfold compTop
  have hpar := T.par_mem c hc hc0
  have hset : insert 0 ((T.anc c).filter fun w => w ∉ ({c} : Finset ℕ)) =
      T.anc (T.par c) := by
    ext w
    rw [Finset.mem_insert, Finset.mem_filter, T.anc_eq_insert hc hc0, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨rfl | hw, hwc⟩)
      · exact T.zero_mem_anc hpar
      · exact absurd rfl hwc
      · exact hw
    · intro hw
      exact Or.inr ⟨Or.inr hw, fun h => T.par_not_mem_self hc hc0 (h ▸ hw)⟩
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    rw [hset] at hy
    exact T.le_of_mem_anc hpar hy
  · apply Finset.le_max'
    rw [hset]
    exact T.mem_anc_self _

theorem pwz_tops_singleton (T : RTree) {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) :
    tops T {c} = {T.par c} := by
  unfold tops
  rw [Finset.image_singleton, pwz_compTop_singleton T hc hc0]

theorem pwz_comp_singleton (T : RTree) {c : ℕ} (hc : c ∈ T.V) (hc0 : c ≠ 0) :
    comp T {c} (T.par c) = {T.par c, c} := by
  unfold comp
  rw [Finset.filter_singleton, if_pos (pwz_compTop_singleton T hc hc0)]

/-- The weight of a single tree edge `c`. -/
theorem pwz_optW_singleton (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (U : Finset ℕ) (lam : ℝ) (p : ℕ)
    {c : ℕ} (hc : c ∈ (lineTree n b).V) (hc0 : c ≠ 0) :
    optW n b B U lam p {c} = (p : ℝ)⁻¹ * (uTil n b B U p {c} ((lineTree n b).par c) +
      fTag (lineTree n b) B lam p {(lineTree n b).par c, c}) := by
  unfold optW
  rw [pwz_tops_singleton _ hc hc0]
  simp only [Finset.singleton_ne_empty, Finset.card_singleton, Finset.sum_singleton,
    Finset.prod_singleton, ↓reduceIte]
  rw [pwz_comp_singleton _ hc hc0]

theorem pwz_uTil_singleton {n : ℕ} {b : ℕ → ℤ} {B : ℝ} {U : Finset ℕ} {p : ℕ}
    (hpC : p ∉ coreBand B) (c t : ℕ) :
    uTil n b B U p {c} t = if IsGoodEdge n b c then oaiTheta / 2
      else uW (lineTree n b) B p (insert t {c}) + oaiTheta := by
  simp [uTil, hpC]

theorem pwz_uW_pair (T : RTree) {B : ℝ} {p : ℕ} (hpC : p ∉ coreBand B) {u v : ℕ} (huv : u ≠ v) :
    uW T B p {u, v} = (1 / 2 : ℝ) ^ (T.nChild u + T.nChild v) := by
  simp [uW, RTree.subtreeWeight, oaiAa, oaiBeta, hpC, Finset.card_pair huv,
    Finset.prod_pair huv, pow_add]

theorem pwz_fTag_pair (T : RTree) (B lam : ℝ) (p : ℕ) {u v : ℕ} (huv : u ≠ v) :
    fTag T B lam p {u, v} = Real.exp oaiKappa * uW T B p {u, v} / lam + lam⁻¹ := by
  simp [fTag, Finset.card_pair huv]

/-- The departures from both endpoints of an edge `par c → c` are lit when both endpoints are:
`ν_p(z) ≥ s(par c) + s(c)`. -/
theorem pwz_card_children_le {n : ℕ} {b : ℕ → ℤ} {p : ℕ} {z : ℤ} {c : ℕ}
    (hc : c ∈ (lineTree n b).V) (hc0 : c ≠ 0)
    (h1 : (p : ℤ) ∣ z + b ((lineTree n b).par c)) (h2 : (p : ℤ) ∣ z + b c) :
    (lineTree n b).nChild ((lineTree n b).par c) + (lineTree n b).nChild c ≤
      ((Finset.range n).filter fun i => (p : ℤ) ∣ z + b i).card := by
  have hne : (lineTree n b).par c ≠ c := ((lineTree n b).par_lt c hc hc0).ne
  have hdisj : Disjoint
      ((lineTree n b).V.filter fun c' => c' ≠ 0 ∧ (lineTree n b).par c' = (lineTree n b).par c)
      ((lineTree n b).V.filter fun c' => c' ≠ 0 ∧ (lineTree n b).par c' = c) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hne ((Finset.mem_filter.1 hx).2.2.symm.trans (Finset.mem_filter.1 hx').2.2)
  unfold RTree.nChild
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_le_card_of_injOn (fun c' => c' - 1) ?_ ?_
  · intro x hx
    show x - 1 ∈ ((Finset.range n).filter fun i => (p : ℤ) ∣ z + b i : Finset ℕ)
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hx
    have hxV : x ∈ (lineTree n b).V := by rcases hx with hx | hx <;> exact hx.1
    have hx0 : x ≠ 0 := by rcases hx with hx | hx <;> exact hx.2.1
    have hxn := (mem_lineTree_V.1 hxV).1
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    show (p : ℤ) ∣ z + b (x - 1)
    rw [← pwz_off_par n b x]
    rcases hx with hx | hx
    · rw [hx.2.2]; exact h1
    · rw [hx.2.2]; exact h2
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hx hy
    have hx0 : x ≠ 0 := by rcases hx with hx | hx <;> exact hx.2.1
    have hy0 : y ≠ 0 := by rcases hy with hy | hy <;> exact hy.2.1
    simp only at hxy
    omega

/-! ### The occurrence data of a nonfixed center tree prime -/

theorem pwz_occ_data {h : ℕ} {B : ℝ} {n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ} {p : ℕ}
    (hp : p ∈ centerBand B) (hpF : p ∉ fixedSet B n lab)
    (hocc : treeOcc (lineTree n (pathOff h sg lab)) lab p ≠ ∅) :
    ∃ c, c ∈ (lineTree n (pathOff h sg lab)).V ∧ c ≠ 0 ∧
      treeOcc (lineTree n (pathOff h sg lab)) lab p = {c} ∧ occ n lab p = {c - 1} ∧
      p ∈ lineSupp n lab := by
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 hocc
  obtain ⟨hcE, hpc⟩ := Finset.mem_filter.1 hc
  obtain ⟨hc0, hcV⟩ := Finset.mem_erase.1 hcE
  have hcn : c ≤ n := (mem_lineTree_V.1 hcV).1
  have hlab := pwz_lab_ne_zero hcV hc0
  have hpp := pwz_prime hp
  have hmem : c - 1 ∈ occ n lab p :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpc⟩
  have hS : p ∈ lineSupp n lab :=
    Finset.mem_biUnion.2 ⟨c - 1, Finset.mem_range.2 (by omega),
      Nat.mem_primeFactors.2 ⟨hpp, hpc, hlab⟩⟩
  have hcard : (occ n lab p).card ≤ 1 := by
    by_contra hcon
    exact hpF (Finset.mem_filter.2 ⟨hS, Or.inr (by omega)⟩)
  have hO : occ n lab p = {c - 1} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨hmem, fun j hj => Finset.card_le_one.1 hcard j hj _ hmem⟩
  refine ⟨c, hcV, hc0, ?_, hO, hS⟩
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨hc, fun c' hc' => ?_⟩
  obtain ⟨hcE', hpc'⟩ := Finset.mem_filter.1 hc'
  obtain ⟨hc0', hcV'⟩ := Finset.mem_erase.1 hcE'
  have hcn' := (mem_lineTree_V.1 hcV').1
  have : c' - 1 ∈ occ n lab p := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpc'⟩
  rw [hO, Finset.mem_singleton] at this
  omega

/-! ### Primewise averages and tokens of nonfixed center primes -/

theorem pwz_primeAvg_eq {h : ℕ} {B : ℝ} {n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ}
    {L : Finset (ℕ × PathSpec)} {Ch : Finset (ℕ × ℕ)} {lam : ℝ} {p : ℕ}
    (hpC : p ∉ coreBand B) (hpF : p ∉ fixedSet B n lab) :
    primeAvg h B n sg lab L Ch lam p = lam⁻¹ ^ tokAt h B n sg lab L p 0 *
      |(p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, locFac B n lab (pathOff h sg lab) p (a : ℤ) *
        listFac h (pathOff h sg lab) L p (a : ℤ)| := by
  simp only [primeAvg, hpC, hpF, ↓reduceIte]

theorem pwz_tokAt_eq {h : ℕ} {B : ℝ} {n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ}
    {L : Finset (ℕ × PathSpec)} {p : ℕ} (hpF : p ∉ fixedSet B n lab) (z : ℤ) :
    tokAt h B n sg lab L p z = (if p ∈ corruptSet h B n sg lab then 1 else 0) +
      (if p ∈ listPrimes L then 1 else 0) := by
  simp only [tokAt, hpF, ↓reduceIte]

/-- A prime outside the list primes imposes no list condition (labels nonzero). -/
theorem pwz_listFac_eq_one {h : ℕ} {b : ℕ → ℤ} {L : Finset (ℕ × PathSpec)} {p : ℕ}
    (hpp : p.Prime) (hL : ∀ c ∈ L, ∀ i < c.2.m, c.2.lab i ≠ 0) (hpL : p ∉ listPrimes L)
    (z : ℤ) : listFac h b L p z = 1 := by
  unfold listFac
  refine Finset.prod_eq_one fun c hc => ?_
  have hnot : p ∉ c.2.supp := fun hm => hpL (Finset.mem_biUnion.2 ⟨c, hc, hm⟩)
  rw [if_pos]
  refine ⟨fun h1 => absurd ?_ hnot, fun i hi hdvd => absurd ?_ hnot⟩
  · rw [← h1]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi,
      Nat.mem_primeFactors.2 ⟨hpp, hdvd, hL c hc i hi⟩⟩)

/-! ### The absolute bound -/

/-- `∑_{a<p} |(1_{p ∣ a+t} − θ/p) g(a)| ≤ u + θ` if `g ≤ u` at the lit residue. -/
theorem pwz_sum_abs_le {n : ℕ} {b : ℕ → ℤ} {p : ℕ} (hp : 0 < p) (t : ℤ) {u : ℝ}
    (hu : ∀ a < p, (p : ℤ) ∣ (a : ℤ) + t → pwz_g n b p a ≤ u) (hu0 : 0 ≤ u) :
    ∑ a ∈ Finset.range p,
      |((if (p : ℤ) ∣ (a : ℤ) + t then 1 else 0) - oaiTheta / p) * pwz_g n b p a| ≤
      u + oaiTheta := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hθp : oaiTheta / p ≤ 1 := by
    rw [div_le_one hpR]; norm_num [oaiTheta]; linarith
  have hθp0 : 0 ≤ oaiTheta / (p : ℝ) := by unfold oaiTheta; positivity
  have hterm : ∀ a ∈ Finset.range p,
      |((if (p : ℤ) ∣ (a : ℤ) + t then 1 else 0) - oaiTheta / p) * pwz_g n b p a| ≤
        (if (p : ℤ) ∣ (a : ℤ) + t then u else 0) + oaiTheta / p := by
    intro a ha
    have hg0 := pwz_g_nonneg n b p a
    have hg1 := pwz_g_le_one n b p a
    rw [abs_mul, abs_of_nonneg hg0]
    split_ifs with hd
    · rw [abs_of_nonneg (by linarith)]
      have := hu a (Finset.mem_range.1 ha) hd
      nlinarith
    · rw [zero_sub, abs_neg, abs_of_nonneg hθp0]
      nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  have hcard : ((Finset.range p).filter fun a : ℕ => (p : ℤ) ∣ (a : ℤ) + t).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha a' ha' => by
      rw [Finset.mem_filter, Finset.mem_range] at ha ha'
      exact pwz_unique ha.1 ha'.1 ha.2 ha'.2
  have hcardR : (((Finset.range p).filter fun a : ℕ => (p : ℤ) ∣ (a : ℤ) + t).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul,
    mul_div_cancel₀ _ hpR.ne']
  nlinarith

/-! ### The signed average on a good singleton -/

/-- OAI's exact signed average at a good singleton edge, via `good_singleton_avg`: with the lit
residue `a₀` (`ν_p(a₀) = 2`), `0 ≤ avg ≤ θ n/p²`. -/
theorem pwz_good_sum {n : ℕ} {b : ℕ → ℤ} {p : ℕ} (hp : 0 < p) (t : ℤ) {a₀ : ℕ} (ha₀ : a₀ < p)
    (hlit : (p : ℤ) ∣ (a₀ : ℤ) + t)
    (hν : ((Finset.range n).filter fun i => (p : ℤ) ∣ (a₀ : ℤ) + b i).card = 2) :
    0 ≤ (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p,
        ((if (p : ℤ) ∣ (a : ℤ) + t then 1 else 0) - oaiTheta / p) * pwz_g n b p a ∧
    (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p,
        ((if (p : ℤ) ∣ (a : ℤ) + t then 1 else 0) - oaiTheta / p) * pwz_g n b p a ≤
      oaiTheta * n / (p : ℝ) ^ 2 := by
  set ν : Fin p → ℕ := fun a =>
    ((Finset.range n).filter fun i => (p : ℤ) ∣ ((a : ℕ) : ℤ) + b i).card with hνdef
  set a₀' : Fin p := ⟨a₀, ha₀⟩ with ha₀'
  have hν' : ν a₀' = 2 := hν
  have hνa : ∀ a : Fin p, pwz_g n b p ((a : ℕ) : ℤ) = (1 / 2 : ℝ) ^ ν a := fun a =>
    pwz_g_eq n b p _
  have hθ : oaiTheta = (1 / 2 : ℝ) ^ 2 := by norm_num [oaiTheta]
  obtain ⟨-, k0, k1⟩ := good_singleton_avg hp ν a₀' hν' (β := 1 / 2) (by norm_num) (by norm_num)
  have hsum : ∑ a ∈ Finset.range p,
      ((if (p : ℤ) ∣ (a : ℤ) + t then 1 else 0) - oaiTheta / p) * pwz_g n b p a =
      (1 / 2 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ) ^ 2 / p) +
        ∑ a ∈ Finset.univ.erase a₀', (-((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ν a / p)) := by
    rw [Finset.sum_range, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀')]
    congr 1
    · show ((if (p : ℤ) ∣ (a₀ : ℤ) + t then (1 : ℝ) else 0) - oaiTheta / p) *
          pwz_g n b p a₀ = _
      rw [if_pos hlit, pwz_g_eq, hν, hθ]
      ring
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ a₀' := Finset.ne_of_mem_erase ha
      have hnd : ¬ (p : ℤ) ∣ ((a : ℕ) : ℤ) + t := by
        intro hd
        apply hne
        exact Fin.ext (pwz_unique a.isLt ha₀ hd hlit)
      rw [if_neg hnd, hνa, hθ]
      ring
  have hcard : ((Finset.univ.filter fun a : Fin p => 0 < ν a).card : ℝ) ≤ n := by
    have hsub : (Finset.univ.filter fun a : Fin p => 0 < ν a) ⊆
        (Finset.range n).image (fun i => (⟨pwz_res p (b i), pwz_res_lt hp _⟩ : Fin p)) := by
      intro a ha
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (Finset.mem_filter.1 ha).2
      obtain ⟨hin, hid⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_image.2 ⟨i, hin,
        Fin.ext (pwz_unique (pwz_res_lt hp _) a.isLt (pwz_res_dvd hp _) hid)⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range n).le)
    exact_mod_cast this
  rw [hsum]
  refine ⟨k0, k1.trans ?_⟩
  rw [hθ]
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right hp2]
  exact mul_le_mul_of_nonneg_left hcard (by positivity)

/-- On a good edge with no corrupting vertex, the residue lighting the edge lights exactly the
two positions `par c` and `c` of the line. -/
theorem pwz_good_filter {n : ℕ} {b : ℕ → ℤ} {p c : ℕ} {z : ℤ}
    (hcV : c ∈ (lineTree n b).V) (hc0 : c ≠ 0) (hgood : IsGoodEdge n b c)
    (hnc : ∀ w ∈ (lineTree n b).V, w ≠ c → w ≠ (lineTree n b).par c →
      ¬ (p : ℤ) ∣ b w - b c)
    (h1 : (p : ℤ) ∣ z + b ((lineTree n b).par c)) (h2 : (p : ℤ) ∣ z + b c) :
    ((Finset.range n).filter fun i => (p : ℤ) ∣ z + b i) = {(lineTree n b).par c, c} := by
  obtain ⟨-, hc1, -, hpR, hcR⟩ := hgood
  have hcn : c ≤ n := (mem_lineTree_V.1 hcV).1
  have hparc : (lineTree n b).par c < c := (lineTree n b).par_lt c hcV hc0
  -- `c < n`: `c` has a child
  have hcn' : c < n := by
    have hpos : 0 < (lineTree n b).nChild c := by rw [hc1]; norm_num
    obtain ⟨c', hc'⟩ := Finset.card_pos.1 hpos
    obtain ⟨hc'V, hc'0, hpc'⟩ := Finset.mem_filter.1 hc'
    have := (lineTree n b).par_lt c' hc'V hc'0
    have := (mem_lineTree_V.1 hc'V).1
    omega
  ext i
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hin, hid⟩
    set w := firstVisit b i with hw
    have hwi : w ≤ i := firstVisit_le b i
    have hwV : w ∈ (lineTree n b).V :=
      mem_lineTree_V.2 ⟨by omega, firstVisit_firstVisit b i⟩
    have hbw : b w = b i := firstVisit_spec b i
    have hwc : w = c ∨ w = (lineTree n b).par c := by
      by_contra hcon
      push Not at hcon
      apply hnc w hwV hcon.1 hcon.2
      have := dvd_sub hid h2
      rwa [show z + b i - (z + b c) = b w - b c by rw [hbw]; ring] at this
    have hiw : i = w := by
      by_contra hne
      have hlt : w < i := lt_of_le_of_ne hwi (Ne.symm hne)
      have hret : i - 1 ∈ returnSteps n b := by
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
        rw [show i - 1 + 1 = i by omega]
        exact fun h => hne (h ▸ hw).symm
      have hwR : w ∈ returnVerts n b := by
        refine Finset.mem_biUnion.2 ⟨i - 1, hret, ?_⟩
        rw [show i - 1 + 1 = i by omega]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 hw)
      rcases hwc with hwc | hwc
      · exact hcR (hwc ▸ hwR)
      · exact hpR (hwc ▸ hwR)
    rcases hwc with hwc | hwc
    · right; rw [hiw, hwc]
    · left; rw [hiw, hwc]
  · rintro (rfl | rfl)
    · exact ⟨by omega, h1⟩
    · exact ⟨hcn', h2⟩

/-! ### The main result -/

/-- OAI Lemma 16.4, nonfixed center tree primes: the primewise average is at most the weight of
the occurrence set (a single tree edge). -/
theorem primeAvg_le_optW_free {h : ℕ} {B : ℝ} {n : ℕ} (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) (hL : ∀ c ∈ L, ∀ i < c.2.m, c.2.lab i ≠ 0) (U : Finset ℕ)
    (hU : U ⊆ goodOrigins n (pathOff h sg lab))
    {lam : ℝ} (hlam : 1 ≤ lam) {p : ℕ} (hp : p ∈ centerBand B) (hph : ¬ p ∣ h)
    (hpF : p ∉ fixedSet B n lab) (hpn : 2 * n ≤ p)
    (hocc : treeOcc (lineTree n (pathOff h sg lab)) lab p ≠ ∅) :
    primeAvg h B n sg lab L (chargeSet n (pathOff h sg lab) U) lam p ≤
      optW n (pathOff h sg lab) B U lam p (treeOcc (lineTree n (pathOff h sg lab)) lab p) := by
  have hpC : p ∉ coreBand B := pwz_not_core hp
  have hpp : p.Prime := pwz_prime hp
  have hp0 : 0 < p := hpp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hlam0 : 0 < lam := by linarith
  obtain ⟨c, hcV, hc0, hTO, hO, hS⟩ := pwz_occ_data hp hpF hocc
  have hmem : c - 1 ∈ occ n lab p := by rw [hO]; exact Finset.mem_singleton_self _
  have hpc : p ∣ lab (c - 1) := (Finset.mem_filter.1 hmem).2
  have hedge := pwz_dvd_edge (h := h) (n := n) (sg := sg) hc0 hpc
  -- noncorruption
  have hnc : p ∉ corruptSet h B n sg lab → ∀ w ∈ (lineTree n (pathOff h sg lab)).V, w ≠ c →
      w ≠ (lineTree n (pathOff h sg lab)).par c →
      ¬ (p : ℤ) ∣ pathOff h sg lab w - pathOff h sg lab c := by
    intro hcor w hwV hw1 hw2 hdvd
    apply hcor
    have hc1 : c - 1 + 1 = c := by omega
    refine Finset.mem_filter.2 ⟨hS, hS, hpF, c - 1, hmem, ?_⟩
    rw [hc1]
    exact ⟨hcV, w, hwV, hw1, hw2, hdvd⟩
  have hlist : p ∉ listPrimes L → ∀ z : ℤ, listFac h (pathOff h sg lab) L p z = 1 :=
    fun hpL z => pwz_listFac_eq_one hpp hL hpL z
  rw [pwz_primeAvg_eq hpC hpF, pwz_tokAt_eq hpF, hTO]
  clear hTO hocc hU
  generalize pathOff h sg lab = b at *
  have hne : (lineTree n b).par c ≠ c := ((lineTree n b).par_lt c hcV hc0).ne
  rw [pwz_optW_singleton _ _ _ _ _ _ hcV hc0, pwz_uTil_singleton hpC,
    pwz_fTag_pair _ _ _ _ hne]
  set u := uW (lineTree n b) B p {(lineTree n b).par c, c} with hu
  have hu_eq : u = (1 / 2 : ℝ) ^ ((lineTree n b).nChild ((lineTree n b).par c) +
      (lineTree n b).nChild c) := pwz_uW_pair _ hpC hne
  have hu0 : 0 ≤ u := by rw [hu_eq]; positivity
  -- the lit residue
  have hglit : ∀ a < p, (p : ℤ) ∣ (a : ℤ) + b (c - 1) → pwz_g n b p a ≤ u := by
    intro a _ hd
    have h1 : (p : ℤ) ∣ (a : ℤ) + b ((lineTree n b).par c) := by rw [pwz_off_par n b c]; exact hd
    have h2 : (p : ℤ) ∣ (a : ℤ) + b c := by
      have := dvd_add h1 hedge
      rwa [show (a : ℤ) + b ((lineTree n b).par c) + (b c - b ((lineTree n b).par c)) =
        (a : ℤ) + b c by ring] at this
    rw [pwz_g_eq, hu_eq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (pwz_card_children_le hcV hc0 h1 h2)
  have hlocabs : ∑ a ∈ Finset.range p, |locFac B n lab b p (a : ℤ)| ≤ u + oaiTheta := by
    simp_rw [pwz_locFac_eq hpC hO]
    exact pwz_sum_abs_le hp0 _ hglit hu0
  have hG : |(p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, locFac B n lab b p (a : ℤ) *
      listFac h b L p (a : ℤ)| ≤ (p : ℝ)⁻¹ * (u + oaiTheta) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hpR)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hpR).le
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) hlocabs
    rw [abs_mul, abs_of_nonneg (listFac_nonneg _ _ _ _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (listFac_le_one _ _ _ _ _)
  have hκ : 1 ≤ Real.exp oaiKappa := Real.one_le_exp (by norm_num [oaiKappa, oaiEta, oaiEps])
  have hfT0 : 0 ≤ Real.exp oaiKappa * u / lam + lam⁻¹ := by positivity
  have huTil0 : 0 ≤ (if IsGoodEdge n b c then oaiTheta / 2 else u + oaiTheta) := by
    have : (0 : ℝ) ≤ oaiTheta := by norm_num [oaiTheta]
    split_ifs
    · linarith
    · linarith
  set k := (if p ∈ corruptSet h B n sg lab then 1 else 0) + (if p ∈ listPrimes L then 1 else 0)
    with hk
  by_cases hk0 : k = 0
  · have hcor : p ∉ corruptSet h B n sg lab := by
      intro hm; simp [hk, hm] at hk0
    have hlp : p ∉ listPrimes L := by
      intro hm; simp [hk, hm] at hk0
    rw [hk0, pow_zero, one_mul]
    by_cases hgood : IsGoodEdge n b c
    · rw [if_pos hgood]
      -- the exact signed average
      simp_rw [hlist hlp, mul_one, pwz_locFac_eq hpC hO]
      set t := b (c - 1) with ht
      have ha₀ := pwz_res_lt hp0 t
      have hlit := pwz_res_dvd hp0 t
      have h1 : (p : ℤ) ∣ ((pwz_res p t : ℕ) : ℤ) + b ((lineTree n b).par c) := by
        rw [pwz_off_par n b c]; exact hlit
      have h2 : (p : ℤ) ∣ ((pwz_res p t : ℕ) : ℤ) + b c := by
        have := dvd_add h1 hedge
        rwa [show ((pwz_res p t : ℕ) : ℤ) + b ((lineTree n b).par c) +
          (b c - b ((lineTree n b).par c)) = ((pwz_res p t : ℕ) : ℤ) + b c by ring] at this
      have hν : ((Finset.range n).filter fun i => (p : ℤ) ∣ ((pwz_res p t : ℕ) : ℤ) + b i).card
          = 2 := by
        rw [pwz_good_filter hcV hc0 hgood (hnc hcor) h1 h2, Finset.card_pair hne]
      obtain ⟨g0, g1⟩ := pwz_good_sum (b := b) hp0 t ha₀ hlit hν
      rw [abs_of_nonneg g0]
      refine g1.trans ?_
      have h2n : (2 * n : ℝ) ≤ p := by exact_mod_cast hpn
      have hθ0 : (0 : ℝ) ≤ oaiTheta := by norm_num [oaiTheta]
      have : oaiTheta * n / (p : ℝ) ^ 2 ≤ (p : ℝ)⁻¹ * (oaiTheta / 2) := by
        rw [div_le_iff₀ (by positivity)]
        have : (p : ℝ)⁻¹ * (oaiTheta / 2) * (p : ℝ) ^ 2 = oaiTheta * p / 2 := by
          field_simp
        rw [this]
        nlinarith
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hpR).le
    · rw [if_neg hgood]
      refine hG.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hpR).le
  · have hpow : lam⁻¹ ^ k ≤ lam⁻¹ :=
      pow_le_of_le_one (inv_nonneg.2 hlam0.le) (inv_le_one_of_one_le₀ hlam) hk0
    refine (mul_le_mul hpow hG (abs_nonneg _) (inv_nonneg.2 hlam0.le)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hpR).le
    have h1 : lam⁻¹ * u ≤ Real.exp oaiKappa * u / lam := by
      rw [show Real.exp oaiKappa * u / lam = Real.exp oaiKappa * (lam⁻¹ * u) by ring]
      exact le_mul_of_one_le_left (mul_nonneg (inv_nonneg.2 hlam0.le) hu0) hκ
    have h2 : lam⁻¹ * oaiTheta ≤ lam⁻¹ :=
      mul_le_of_le_one_right (inv_nonneg.2 hlam0.le) (by norm_num [oaiTheta])
    nlinarith

end

end GelfondSarnak.Morphic
