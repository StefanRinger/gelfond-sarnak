import GelfondSarnak.Morphic.OAIMainTerm
import GelfondSarnak.Morphic.OAISubtreeWeights
import GelfondSarnak.Morphic.OAIGoodEdges

/-!
# Primewise integration: the definitions of OAI Section 16 in Lean form

OAI, Section 16.3, proof of Lemma 16.4: "Apart from these cutoffs, the kernel and each
compatible list cylinder separate by prime. The inner center-prime averages therefore factor,
with their signs intact. ... Charging the cutoffs. Use the origin cutoff at each return step.
For each `u ∈ U`, use the endpoint cutoff at `u` of its incoming tree edge ... A charged cutoff
with label `d` is at most `exp{−κ(v_C − T√v_C)} exp{κ ∑_{p∈C, p∤d} 1_{p∣n+b(u)}}`."

## Deviation in bookkeeping (not in the mathematics)

OAI records tree labels by tokens, groups and multiplicities, divides by the factorials
(16.9) and sums the exponential series of Lemma 16.6. We use instead:

* **Rankin weights for the tags.** On the retained set the number of tagged tokens and list
  primes is at most `N_exc` (Lemma 16.3(ii)), so `1_{R_d} ≤ λ^{N_exc} ∏_p λ^{−tok_p}`. The
  token count `tok_p` of a prime depends only on its own residue (`tokAt`), so the weights
  enter the primewise averages (`primeAvg`).
* **A product over primes of option sums.** A tree label assignment is the same as the family
  of tree occurrence sets `o_p` (`treeOcc`); the primewise bound of Lemma 16.4 is a function
  `optW p o_p` of `o_p` alone, so the sum over label assignments is at most
  `∏_p ∑_o optW p o` (no factorials). The tagged part of `optW` is the product over the
  components of `o` of `f(Q) = e^κ u_a(Q)/λ + λ^{−|E(Q)|}`, which sums to `O(1)`.
* **Pivots from the labels.** A good origin `u` is a pivot when some core prime has a single
  occurrence component with top `u`; the remaining good origins form `U` and are charged.
  Since this is decided by the labels, no good edge is skipped; a tagged core component with
  top in `U` costs `e^κ`, which is absorbed by `λ`.

## Contents

* `oaiBeta`, `oaiAa`, `edgeFac`, `locFac`, `cutProd`: the factorization
  `K_d = cutProd · ∏_{p∈S} locFac_p` of the normalized kernel.
* `chargeSet`, `oaiCharge`, `chFac`: the charged cutoffs.
* `listFac`, `listPrimes`: the primewise factors of a list cylinder.
* `unlitOcc`, `tokFix`, `tokAt`: tokens.
* `primeAvg`: the primewise averages of Lemma 16.4.
* `treeOcc`, `compTop`, `tops`, `comp`: tree occurrence sets and their components.
* `uW`, `uTil`, `fTag`, `optW`: the weights of occurrence sets.
* `sBand`, `sBg`: the background exponent (16.7).
* `goodOrigins`, `pivots`, `chargedSet`: pivots and charged good origins of a line.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-! ### The primewise factors of the kernel -/

/-- `β_a`: `β_C = (1 + A)⁻¹` on the core band and `β_Z = 1/2` otherwise. -/
def oaiBeta (B : ℝ) (p : ℕ) : ℝ := if p ∈ coreBand B then (1 + oaiA)⁻¹ else 1 / 2

/-- `A_a`: `A` on the core band and `1` otherwise, so that `β_a = (1 + A_a)⁻¹`. -/
def oaiAa (B : ℝ) (p : ℕ) : ℝ := if p ∈ coreBand B then oaiA else 1

/-- The factor of a label prime `p` at the origin `z` of its step: `A 1_{p∣z}` for core primes,
`1_{p∣z} − θ/p` for center primes. -/
def edgeFac (B : ℝ) (p : ℕ) (z : ℤ) : ℝ :=
  if p ∈ coreBand B then oaiA * (if (p : ℤ) ∣ z then 1 else 0)
  else (if (p : ℤ) ∣ z then 1 else 0) - oaiTheta / p

/-- The primewise factor of the normalized kernel of a line with labels `lab` and offsets `b`:
`∏_{i<n, p∣e_i} λ_p(z + b_i) · ∏_{i<n} β_p^{1_{p ∣ z + b_i}}`. -/
def locFac (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) (p : ℕ) (z : ℤ) : ℝ :=
  (∏ i ∈ occ n lab p, edgeFac B p (z + b i)) *
    ∏ i ∈ Finset.range n, (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1)

/-- The product of all cutoff values of a line: `∏_{i<n} w_{e_i}(z + b_i) w_{e_i}(z + b_{i+1})`. -/
def cutProd (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) (w : ℕ → ℤ → ℝ) (z : ℤ) : ℝ :=
  ∏ i ∈ Finset.range n, w (lab i) (z + b i) * w (lab i) (z + b (i + 1))

/-! ### Charged cutoffs -/

/-- The charged cutoffs, as pairs (step, position): the origin cutoff `(i, i)` of every return
step `i` and the endpoint cutoff `(u − 1, u)` of the incoming tree edge at every `u ∈ U`. -/
def chargeSet (n : ℕ) (b : ℕ → ℤ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  (returnSteps n b).image (fun i => (i, i)) ∪ U.image (fun u => (u - 1, u))

/-- The constant part of a charged cutoff: `κ (v_C − T √v_C)`. -/
def oaiCharge (B T : ℝ) : ℝ := oaiKappa * (coreMass B - T * Real.sqrt (coreMass B))

/-- The primewise factor of the charges (used for core primes):
`∏_{(i,j)∈Ch, p∤e_i} exp(κ 1_{p ∣ z + b_j})`. -/
def chFac (lab : ℕ → ℕ) (b : ℕ → ℤ) (Ch : Finset (ℕ × ℕ)) (p : ℕ) (z : ℤ) : ℝ :=
  ∏ c ∈ Ch, if p ∣ lab c.1 then 1 else if (p : ℤ) ∣ z + b c.2 then Real.exp oaiKappa else 1

/-! ### Lists -/

/-- The qualification conditions of an attached list at the prime `p`: for every entry
`(j, σ)`, `p ∣ z + b_j` if `p` is the extra prime of `σ`, and `p ∣ z + b_j + z_i(σ)` whenever
`p` divides the label `e_{i+1}(σ)`. -/
def listFac (h : ℕ) (b : ℕ → ℤ) (L : Finset (ℕ × PathSpec)) (p : ℕ) (z : ℤ) : ℝ :=
  ∏ c ∈ L, if (c.2.p = p → (p : ℤ) ∣ z + b c.1) ∧
      ∀ i < c.2.m, p ∣ c.2.lab i → (p : ℤ) ∣ z + b c.1 + c.2.off h i then 1 else 0

/-- The primes of an attached list: the union of the supports of its specifications. -/
def listPrimes (L : Finset (ℕ × PathSpec)) : Finset ℕ := L.biUnion fun c => c.2.supp

/-! ### Tokens -/

/-- The unlit occurrences `{i ∈ occ p : p ∤ z + b_i}` (tree and return steps). -/
def unlitOcc (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) (p : ℕ) (z : ℤ) : Finset ℕ :=
  (occ n lab p).filter fun i => ¬ (p : ℤ) ∣ z + b i

/-- The tagged tokens of a fixed prime at `z` (OAI §16.2, tags (ii)): if it has several active
components on the first-visit tree or an unlit occurrence, the number of its active components
plus the number of its unlit occurrences; otherwise `0`. -/
def tokFix (h n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ) (p : ℕ) (z : ℤ) : ℕ :=
  if 2 ≤ (lineTree n (pathOff h sg lab)).nComp (actSet h n sg lab p z) ∨
      (unlitOcc n lab (pathOff h sg lab) p z).Nonempty then
    (lineTree n (pathOff h sg lab)).nComp (actSet h n sg lab p z) +
      (unlitOcc n lab (pathOff h sg lab) p z).card
  else 0

/-- All tags of `p` at `z`: the tokens of a fixed prime, one token for a corrupted nonfixed
prime (tag (iii)), and one more if `p` is a prime of the list (tag (i)). -/
def tokAt (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ) (L : Finset (ℕ × PathSpec))
    (p : ℕ) (z : ℤ) : ℕ :=
  (if p ∈ fixedSet B n lab then tokFix h n sg lab p z
    else if p ∈ corruptSet h B n sg lab then 1 else 0) +
  (if p ∈ listPrimes L then 1 else 0)

/-! ### The primewise averages of Lemma 16.4 -/

/-- The primewise average at `p` with Rankin parameter `λ` (`lam`), over residues `a mod p`:
core primes `E_a λ^{−tok} chFac locFac listFac`; fixed center primes
`E_a λ^{−tok} |locFac| listFac`; other center primes `λ^{−tok} |E_a locFac listFac|` (their token
count does not depend on `a`; the signed average stays inside, (16.6)). -/
def primeAvg (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) (Ch : Finset (ℕ × ℕ)) (lam : ℝ) (p : ℕ) : ℝ :=
  if p ∈ coreBand B then
    (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, lam⁻¹ ^ tokAt h B n sg lab L p (a : ℤ) *
      chFac lab (pathOff h sg lab) Ch p (a : ℤ) * locFac B n lab (pathOff h sg lab) p (a : ℤ) *
      listFac h (pathOff h sg lab) L p (a : ℤ)
  else if p ∈ fixedSet B n lab then
    (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, lam⁻¹ ^ tokAt h B n sg lab L p (a : ℤ) *
      |locFac B n lab (pathOff h sg lab) p (a : ℤ)| * listFac h (pathOff h sg lab) L p (a : ℤ)
  else
    lam⁻¹ ^ tokAt h B n sg lab L p 0 *
      |(p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, locFac B n lab (pathOff h sg lab) p (a : ℤ) *
        listFac h (pathOff h sg lab) L p (a : ℤ)|

/-! ### Tree occurrence sets and their components -/

/-- The tree occurrences of `p`, named by child vertices: the vertices `c ≠ 0` whose incoming
tree step `c − 1` carries `p`. -/
def treeOcc (T : RTree) (lab : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  (T.V.erase 0).filter fun c => p ∣ lab (c - 1)

/-- The top of the component of `c` in an edge set `o` (edges named by child vertices): the
deepest ancestor-or-self of `c` whose incoming edge is not in `o` (the root if there is none). -/
def compTop (T : RTree) (o : Finset ℕ) (c : ℕ) : ℕ :=
  (insert 0 ((T.anc c).filter fun w => w ∉ o)).max' (Finset.insert_nonempty _ _)

/-- The tops of the components of `o`. -/
def tops (T : RTree) (o : Finset ℕ) : Finset ℕ := o.image (compTop T o)

/-- The vertex set of the component of `o` with top `t`. -/
def comp (T : RTree) (o : Finset ℕ) (t : ℕ) : Finset ℕ :=
  insert t (o.filter fun c => compTop T o c = t)

/-! ### Weights of occurrence sets -/

/-- `u_a(Q) = A_a^{|E(Q)|} ∏_{v∈Q} β_a^{s(v)}` with the parameters of the band of `p`. -/
def uW (T : RTree) (B : ℝ) (p : ℕ) (Q : Finset ℕ) : ℝ :=
  T.subtreeWeight (oaiAa B p) (oaiBeta B p) Q

/-- The modified weight `ũ_a` (OAI, before (16.4)) of a one-component occurrence set `o` with
top `t`, except that the core weight is `0` for tops in `U` (these occurrence sets do not occur
for core primes once `U` is the set of charged good origins): for center primes `θ/2` on a
single good edge, `u_Z + θ` on a single other edge, `u_Z` otherwise. -/
def uTil (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (U : Finset ℕ) (p : ℕ) (o : Finset ℕ) (t : ℕ) : ℝ :=
  if p ∈ coreBand B then (if t ∈ U then 0 else uW (lineTree n b) B p (insert t o))
  else if o.card = 1 then
    (if ∀ c ∈ o, IsGoodEdge n b c then oaiTheta / 2
      else uW (lineTree n b) B p (insert t o) + oaiTheta)
  else uW (lineTree n b) B p (insert t o)

/-- The weight of a tagged component `Q`: `f(Q) = e^κ u_a(Q)/λ + λ^{−|E(Q)|}`. -/
def fTag (T : RTree) (B lam : ℝ) (p : ℕ) (Q : Finset ℕ) : ℝ :=
  Real.exp oaiKappa * uW T B p Q / lam + lam⁻¹ ^ (Q.card - 1)

/-- The weight of the tree occurrence set `o` of a prime `p` (the primewise bound of
OAI Lemma 16.4): `1` for `o = ∅`, otherwise
`p⁻¹ (ũ_a(o) 1_{o has one component} + ∏_{components Q of o} f(Q))`. -/
def optW (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (U : Finset ℕ) (lam : ℝ) (p : ℕ) (o : Finset ℕ) : ℝ :=
  if o = ∅ then 1 else
    (p : ℝ)⁻¹ * ((if (tops (lineTree n b) o).card = 1 then
        ∑ t ∈ tops (lineTree n b) o, uTil n b B U p o t else 0) +
      ∏ t ∈ tops (lineTree n b) o, fTag (lineTree n b) B lam p (comp (lineTree n b) o t))

/-! ### The background exponent -/

/-- `S_a(T) = ∑_{v∈V(T)} (1 − β_a^{s(v)})` for the band of `p` (16.2). -/
def sBand (T : RTree) (B : ℝ) (p : ℕ) : ℝ := ∑ v ∈ T.V, (1 - oaiBeta B p ^ T.nChild v)

/-- The background exponent of a prime (16.7): `S_a(T) − 1_{a=C} β_C (e^κ − 1) |U|`. -/
def sBg (T : RTree) (B : ℝ) (U : Finset ℕ) (p : ℕ) : ℝ :=
  sBand T B p -
    (if p ∈ coreBand B then (1 + oaiA)⁻¹ * (Real.exp oaiKappa - 1) * (U.card : ℝ) else 0)

/-! ### Pivots and charged good origins -/

/-- The origins `par c` of the good edges `par c → c`. -/
def goodOrigins (n : ℕ) (b : ℕ → ℤ) : Finset ℕ :=
  (((lineTree n b).V.erase 0).filter fun c => IsGoodEdge n b c).image (lineTree n b).par

/-- The pivots of a line: good origins `u` at which some core prime has a single occurrence
component with top `u`. -/
def pivots (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) : Finset ℕ :=
  (goodOrigins n b).filter fun u =>
    ∃ p ∈ coreBand B, tops (lineTree n b) (treeOcc (lineTree n b) lab p) = {u}

/-- The charged good origins `U`: the good origins that are not pivots. -/
def chargedSet (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) : Finset ℕ :=
  goodOrigins n b \ pivots B n lab b

/-! ### Elementary facts -/

theorem optW_empty (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (U : Finset ℕ) (lam : ℝ) (p : ℕ) :
    optW n b B U lam p ∅ = 1 := by
  simp [optW]

theorem oaiBeta_pos (B : ℝ) (p : ℕ) : 0 < oaiBeta B p := by
  unfold oaiBeta
  split_ifs
  · have := one_le_oaiA; positivity
  · norm_num

theorem oaiBeta_le_one (B : ℝ) (p : ℕ) : oaiBeta B p ≤ 1 := by
  unfold oaiBeta
  split_ifs
  · have := one_le_oaiA; exact inv_le_one_of_one_le₀ (by linarith)
  · norm_num

theorem oaiBeta_eq (B : ℝ) (p : ℕ) : oaiBeta B p = (1 + oaiAa B p)⁻¹ := by
  unfold oaiBeta oaiAa; split_ifs <;> norm_num

theorem oaiAa_pos (B : ℝ) (p : ℕ) : 0 < oaiAa B p := by
  unfold oaiAa; split_ifs
  · have := one_le_oaiA; linarith
  · norm_num

theorem chFac_nonneg (lab : ℕ → ℕ) (b : ℕ → ℤ) (Ch : Finset (ℕ × ℕ)) (p : ℕ) (z : ℤ) :
    0 ≤ chFac lab b Ch p z :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> first | exact (Real.exp_pos _).le | norm_num

theorem listFac_nonneg (h : ℕ) (b : ℕ → ℤ) (L : Finset (ℕ × PathSpec)) (p : ℕ) (z : ℤ) :
    0 ≤ listFac h b L p z :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num

theorem listFac_le_one (h : ℕ) (b : ℕ → ℤ) (L : Finset (ℕ × PathSpec)) (p : ℕ) (z : ℤ) :
    listFac h b L p z ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => by split_ifs <;> norm_num) fun _ _ => by
    split_ifs <;> norm_num

end

end GelfondSarnak.Morphic
