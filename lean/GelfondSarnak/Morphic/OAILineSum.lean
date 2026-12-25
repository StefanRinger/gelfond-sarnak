import GelfondSarnak.Morphic.OAIMainTermDefs
import GelfondSarnak.Morphic.OAILineEnum
import GelfondSarnak.Morphic.OAIPivotSum
import GelfondSarnak.Morphic.OAIOptionSums
import GelfondSarnak.Morphic.OAIPivotFacts
import GelfondSarnak.Morphic.OAITokenBound
import GelfondSarnak.MorphicInputs.OAIMassProof
import GelfondSarnak.Morphic.OAIWeights

/-!
# Summing the line weights over a fixed topology (OAI Lemmas 16.5 and 16.6)

OAI, proof of Lemma 16.5: "Fix all other prime values and order the selected slots
ancestor-first by their tops. If the token of a selected slot occurs on the edge leaving `u`, its
top is `u` or an ancestor of `u`. Thus that edge's product contains its selected prime and only
earlier selected primes. The bin requirement has the form `H < p_i D_i(p_1, …, p_{i−1}) ≤ τH`,
where `D_i` is positive and all its other factors have been fixed. [...] Eliminate the selected
variables in reverse ancestor order. Each bound is uniform in the remaining earlier values, so
induction gives one such factor per selected slot. [...] All unselected variables keep their
unrestricted harmonic sums." and "Every non-skipped good edge therefore pays either its pivot
saving or the stronger factor `B^{−100}` from its origin in `U`."

OAI, proof of Lemma 16.6: "First apply Lemmas 16.4 and 16.5 to valid assigned records. The pivot
bound is uniform in the detailed record and may be factored out for each topology. [...] For the
untagged tokens, retain (16.9) and sum over unrestricted multiplicities. Their total is at most
`∏_{a,Q} ∑_{j≥0} (v_a ũ_a(Q))^j / j! = exp(∑_a v_a ∑_Q ũ_a(Q))`. These are finite products of
positive convergent series. They cancel the unmodified background terms `−v_C S_C(T) − v_Z S_Z(T)`
in (16.5). By (16.4), the remaining exponential is `exp(−(θ/2) v_Z |G| + θ v_Z |E(T) ∖ G|)`.
[...] Write `g = |G|`, `b = |E(T) ∖ G|` and `r = r∗`. Then `ℓ = g + b + r` and `b ≤ 10(r + 1)`."

## Lean form

For a line of length `n` with signs `ε` and a topology `c` (`lineCode`), `sum_code_le` bounds the
sum of the line weights `lineWeight` (OAI (16.5) after primewise integration) over all label
assignments `e : Fin n → D` with topology `c` by

`e^{2 v_S} · (e^{−ch})^r · ((3 c_w + e^{−ch}) e^{−θ v_Z / 2})^g · (e^{θ v_Z})^k`,

where `r` is the number of returns of `c`, `g` the number of good edges, `k` the number of other
tree edges (`r + g + k = n`, `k ≤ 10(r + 1)`), `v_S = bandMass B`, `v_Z = centerMass B`, and `c_w`
bounds the harmonic sums of core primes in windows `H < pX ≤ τH`. The proof follows OAI:

* `lsu_reindex` (labels to occurrence vectors): all lines with the topology `c` share the tree
  data of a reference line `e₀` (`lineCode_congr`); the weight of `e` depends only on its tree
  occurrence vector `o = lineOcc e` (`lsu_lineWeight_eq`), the map `e ↦ o` is injective
  (`lineOcc_injective`), and `o` satisfies the bin condition at the edge leaving every good origin
  (`lsu_mem_Ofilt`, from `lab_eq_prod_lineOcc`).
* `lsu_fiber_le` (Lemma 16.5 and the cancellation of Lemma 16.6): for a fixed pivot set
  `Piv ⊆ G` and `U = G ∖ Piv`, the sequential pivot elimination `pivot_sum_le` gives the factor
  `c_w ∑_Q pivW ≤ 3 c_w` per pivot (`lsu_sum_pivW_le`), and the unrestricted option sums of
  `sum_optW_le` cancel the background exponent `sBg` up to `exp(2 v_S − (θ/2) v_Z g + θ v_Z k)`
  (`lsu_prod_optW_le`, `lsu_exponent_le`; the core correction is nonpositive since
  `β_C e^κ ≤ 1`, `lsu_beta_exp_le`).
* `lsu_sum_piv`: summing over the pivot sets, `∑_{Piv ⊆ G} (3c_w)^{|Piv|} (e^{−ch})^{|G ∖ Piv|} =
  (3c_w + e^{−ch})^{|G|}`.

In OAI the pivots are chosen slots and the charged good origins pay `B^{−100}`; here a good origin
is a pivot exactly when some core prime has a single occurrence component with top there
(`pivots`), and the charge `e^{−ch}` of the charged origins is kept symbolic.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-! ### Definitions -/

/-- The pivots of an occurrence vector `o`: the origins `u ∈ GO` at which some core prime has a
single occurrence component, with top `u`. -/
def lsuPivOf (T : RTree) (B : ℝ) (GO : Finset ℕ) (o : bandSet B → Finset ℕ) : Finset ℕ :=
  GO.filter fun u => ∃ p : bandSet B, (p : ℕ) ∈ coreBand B ∧ tops T (o p) = {u}

/-- The prefactor `(e^{−ch})^{r + |U|} exp(−∑_{p∈S} sBg_p(U)/p)` of a line weight. -/
def lsuA (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (r : ℕ) (ch : ℝ) (U : Finset ℕ) : ℝ :=
  Real.exp (-ch) ^ (r + U.card) * Real.exp (-∑ p ∈ bandSet B, sBg (lineTree n b) B U p / p)

/-- The line weight as a function of the occurrence vector `o`, for the tree data of `b`. -/
def lsuG (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (r : ℕ) (lam ch : ℝ) (o : bandSet B → Finset ℕ) : ℝ :=
  lsuA n b B r ch (goodOrigins n b \ lsuPivOf (lineTree n b) B (goodOrigins n b) o) *
    ∏ p : bandSet B,
      optW n b B (goodOrigins n b \ lsuPivOf (lineTree n b) B (goodOrigins n b) o) lam p (o p)

/-- The occurrence vectors with entries in `V(T) ∖ {0}` satisfying the bin condition
`H < label ≤ τH` at the edge `u → u + 1` of every `u ∈ GO`. -/
def lsuOfilt (T : RTree) (B : ℝ) (GO : Finset ℕ) (H τ : ℝ) : Finset (bandSet B → Finset ℕ) :=
  (Fintype.piFinset fun _ : bandSet B => (T.V.erase 0).powerset).filter fun o =>
    ∀ u ∈ GO, H < ∏ p : bandSet B, (if u + 1 ∈ o p then ((p : ℕ) : ℝ) else 1) ∧
      ∏ p : bandSet B, (if u + 1 ∈ o p then ((p : ℕ) : ℝ) else 1) ≤ τ * H

/-- The bracket of `sum_optW_le`: `∑_Q ũ_a(Q)` for the band of `p`. -/
def lsuX (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (U : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ coreBand B then
    sBand (lineTree n b) B p - (1 - (1 + oaiA)⁻¹) * (U.card : ℝ)
  else
    sBand (lineTree n b) B p
      - oaiTheta / 2 * ((((lineTree n b).V.erase 0).filter (IsGoodEdge n b)).card : ℝ)
      + oaiTheta * ((((lineTree n b).V.erase 0).filter (fun c => ¬ IsGoodEdge n b c)).card : ℝ)

/-! ### Elementary facts -/

theorem lsu_lsuA_nonneg (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (r : ℕ) (ch : ℝ) (U : Finset ℕ) :
    0 ≤ lsuA n b B r ch U :=
  mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le

theorem lsu_lsuG_nonneg (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (r : ℕ) {lam : ℝ} (hlam : 0 < lam) (ch : ℝ)
    (o : bandSet B → Finset ℕ) : 0 ≤ lsuG n b B r lam ch o :=
  mul_nonneg (lsu_lsuA_nonneg _ _ _ _ _ _)
    (Finset.prod_nonneg fun _ _ => optW_nonneg _ _ _ _ hlam _ _)

theorem lsu_pivW_nonneg (T : RTree) {lam : ℝ} (hlam : 0 < lam) (u : ℕ) (Q : Finset ℕ) :
    0 ≤ pivW T lam u Q := by
  have hA : 0 < oaiA := lt_of_lt_of_le zero_lt_one one_le_oaiA
  have hsw : 0 ≤ T.subtreeWeight oaiA (1 + oaiA)⁻¹ (insert u Q) := by
    unfold RTree.subtreeWeight
    exact mul_nonneg (pow_nonneg hA.le _)
      (Finset.prod_nonneg fun v _ => pow_nonneg (by positivity) _)
  unfold pivW
  refine add_nonneg hsw (add_nonneg ?_ (pow_nonneg (inv_nonneg.2 hlam.le) _))
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le hsw) hlam.le

/-- `β_C e^κ ≤ 1`, since `A = e^{2κ}`. -/
theorem lsu_beta_exp_le : (1 + oaiA)⁻¹ * Real.exp oaiKappa ≤ 1 := by
  have hA : oaiA = Real.exp oaiKappa * Real.exp oaiKappa := by
    unfold oaiA; rw [two_mul, Real.exp_add]
  have hx := Real.exp_pos oaiKappa
  have hA1 := one_le_oaiA
  rw [inv_mul_le_iff₀ (by linarith), mul_one, hA]
  nlinarith [sq_nonneg (Real.exp oaiKappa - 1)]

/-! ### From labels to occurrence vectors -/

/-- The weight of a line with the topology of `e₀` is a function of its occurrence vector. -/
theorem lsu_lineWeight_eq {h : ℕ} {B : ℝ} {D : Finset ℕ} {n : ℕ} (ε : Fin n → Bool)
    {e e₀ : Fin n → D} (hc : lineCode h ε e = lineCode h ε e₀) (lam ch : ℝ) :
    lineWeight n h B D ε e lam ch =
      lsuG n (pathOff h (extSgn ε) (extLab e₀)) B
        (returnSteps n (pathOff h (extSgn ε) (extLab e₀))).card lam ch (lineOcc h B ε e) := by
  obtain ⟨-, hR, hGO, -, hsBg, hoptW, htops⟩ := lineCode_congr hc B
  have hU : chargedSet B n (extLab e) (pathOff h (extSgn ε) (extLab e)) =
      goodOrigins n (pathOff h (extSgn ε) (extLab e₀)) \
        lsuPivOf (lineTree n (pathOff h (extSgn ε) (extLab e₀))) B
          (goodOrigins n (pathOff h (extSgn ε) (extLab e₀))) (lineOcc h B ε e) := by
    unfold chargedSet lsuPivOf
    rw [pivots_eq, hGO]
    congr 1
    refine Finset.filter_congr fun u _ => ?_
    simp only [htops _ (treeOcc_subset ε e _)]
  set U := goodOrigins n (pathOff h (extSgn ε) (extLab e₀)) \
    lsuPivOf (lineTree n (pathOff h (extSgn ε) (extLab e₀))) B
      (goodOrigins n (pathOff h (extSgn ε) (extLab e₀))) (lineOcc h B ε e) with hUdef
  have h1 : ∑ p ∈ bandSet B, sBg (lineTree n (pathOff h (extSgn ε) (extLab e))) B U p / p =
      ∑ p ∈ bandSet B, sBg (lineTree n (pathOff h (extSgn ε) (extLab e₀))) B U p / p :=
    Finset.sum_congr rfl fun p _ => by rw [hsBg]
  have h2 : ∏ p ∈ bandSet B, optW n (pathOff h (extSgn ε) (extLab e)) B U lam p
        (treeOcc (lineTree n (pathOff h (extSgn ε) (extLab e))) (extLab e) p) =
      ∏ p : bandSet B, optW n (pathOff h (extSgn ε) (extLab e₀)) B U lam p
        (lineOcc h B ε e p) := by
    rw [← Finset.prod_coe_sort (bandSet B)]
    exact Finset.prod_congr rfl fun p _ => hoptW _ _ _ _ (treeOcc_subset ε e p)
  unfold lineWeight lsuG lsuA
  rw [hU, hR, h1, h2]

/-- The occurrence vector of a line with the topology of `e₀` lies in `V(T₀) ∖ {0}` and
satisfies the bin conditions at the good origins. -/
theorem lsu_mem_Ofilt {h : ℕ} {B : ℝ} {D : Finset ℕ}
    (hsq : ∀ d ∈ D, Squarefree d) (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (hD0 : ∀ d ∈ D, d ≠ 0) {H τ : ℝ} (hwinD : ∀ d ∈ D, H < (d : ℝ) ∧ (d : ℝ) ≤ τ * H)
    {n : ℕ} (ε : Fin n → Bool) {e e₀ : Fin n → D} (hc : lineCode h ε e = lineCode h ε e₀) :
    lineOcc h B ε e ∈ lsuOfilt (lineTree n (pathOff h (extSgn ε) (extLab e₀))) B
      (goodOrigins n (pathOff h (extSgn ε) (extLab e₀))) H τ := by
  obtain ⟨hV, -, hGO, -⟩ := lineCode_congr hc B
  unfold lsuOfilt
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun p => Finset.mem_powerset.2 ?_, fun u hu => ?_⟩
  · rw [← hV]; exact treeOcc_subset ε e p
  · rw [← hGO] at hu
    obtain ⟨-, -, hu1, -⟩ := goodOrigin_spec hu
    have hmem : u + 1 ∈ (lineTree n (pathOff h (extSgn ε) (extLab e))).V.erase 0 :=
      Finset.mem_erase.2 ⟨by omega, hu1⟩
    have hlab := lab_eq_prod_lineOcc hsq hband hD0 ε e hmem
    rw [Nat.add_sub_cancel] at hlab
    have hun : u < n := by have := (mem_lineTree_V.1 hu1).1; omega
    rw [← hlab]
    exact hwinD _ (extLab_mem e hun)

/-- Steps 3–4: the sum of the line weights over a topology is at most the sum of `lsuG` over
the occurrence vectors satisfying the bin conditions. -/
theorem lsu_reindex {h : ℕ} (hh : 1 ≤ h) {B : ℝ} {D : Finset ℕ}
    (hsq : ∀ d ∈ D, Squarefree d) (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (hD0 : ∀ d ∈ D, d ≠ 0) {H τ : ℝ} (hwinD : ∀ d ∈ D, H < (d : ℝ) ∧ (d : ℝ) ≤ τ * H)
    {n : ℕ} (ε : Fin n → Bool) (e₀ : Fin n → D) {lam : ℝ} (hlam : 0 < lam) (ch : ℝ) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin n → D => lineCode h ε e = lineCode h ε e₀),
        lineWeight n h B D ε e lam ch ≤
      ∑ o ∈ lsuOfilt (lineTree n (pathOff h (extSgn ε) (extLab e₀))) B
          (goodOrigins n (pathOff h (extSgn ε) (extLab e₀))) H τ,
        lsuG n (pathOff h (extSgn ε) (extLab e₀)) B
          (returnSteps n (pathOff h (extSgn ε) (extLab e₀))).card lam ch o := by
  rw [Finset.sum_congr rfl fun e he => lsu_lineWeight_eq ε (Finset.mem_filter.1 he).2 lam ch]
  have hinj : Set.InjOn (lineOcc h B ε)
      (Finset.univ.filter (fun e : Fin n → D => lineCode h ε e = lineCode h ε e₀) :
        Set (Fin n → D)) := by
    intro e he e' he' hee
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 he')).2
    exact lineOcc_injective hh hsq hband hD0 ε (h1.trans h2.symm) hee
  rw [← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun o _ _ => lsu_lsuG_nonneg _ _ _ _ hlam _ _
  intro o ho
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ho
  exact lsu_mem_Ofilt hsq hband hD0 hwinD ε (Finset.mem_filter.1 he).2

/-! ### The pivot factor and the option sums -/

/-- Step 7: the pivot weights of the one-component occurrence sets with top `u` sum to at
most `3`. -/
theorem lsu_sum_pivW_le (T : RTree) {B : ℝ} {p₀ : ℕ} (hp₀ : p₀ ∈ coreBand B) {lam : ℝ}
    (hlam : 2 * (Real.exp oaiKappa + 2) * (T.V.card : ℝ) ≤ lam) {u : ℕ} (hu : u ∈ T.V) :
    ∑ Q ∈ (T.V.erase 0).powerset.filter (fun Q => tops T Q = {u}), pivW T lam u Q ≤ 3 := by
  rw [Finset.sum_congr rfl fun Q _ => pivW_eq (T := T) hp₀ lam u Q]
  exact sum_pivot_weight_le T B lam hp₀ hu hlam

/-- Step 8: the product over `S` of the unrestricted option sums is at most
`exp(∑_{p∈S} (2 + X_p)/p)`. -/
theorem lsu_prod_optW_le {n : ℕ} {b : ℕ → ℤ} {B : ℝ} {U : Finset ℕ}
    (hU : U ⊆ goodOrigins n b) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : 2 * (Real.exp oaiKappa + 2) * ((lineTree n b).V.card : ℝ) ≤ lam) :
    ∏ p : bandSet B, ∑ Q ∈ ((lineTree n b).V.erase 0).powerset, optW n b B U lam p Q ≤
      Real.exp (∑ p ∈ bandSet B, ((p : ℝ))⁻¹ * (2 + lsuX n b B U p)) := by
  rw [Real.exp_sum, ← Finset.prod_coe_sort (bandSet B)]
  refine Finset.prod_le_prod₀
    (fun p _ => Finset.sum_nonneg fun Q _ => optW_nonneg _ _ _ _ hlam0 _ _) fun p _ => ?_
  calc ∑ Q ∈ ((lineTree n b).V.erase 0).powerset, optW n b B U lam p Q
      ≤ 1 + (((p : ℕ) : ℝ))⁻¹ * (2 + lsuX n b B U p) :=
        sum_optW_le n b B U hU lam hlam (bandSet_prime p.2).pos
    _ ≤ _ := by
        have := Real.add_one_le_exp ((((p : ℕ) : ℝ))⁻¹ * (2 + lsuX n b B U p))
        linarith

/-- Step 9: the option sums cancel the background exponent up to
`2 v_S + (θ k − (θ/2) g) v_Z`. -/
theorem lsu_exponent_le (n : ℕ) (b : ℕ → ℤ) (B : ℝ) (U : Finset ℕ) :
    -∑ p ∈ bandSet B, sBg (lineTree n b) B U p / p +
        ∑ p ∈ bandSet B, ((p : ℝ))⁻¹ * (2 + lsuX n b B U p) ≤
      2 * bandMass B +
        (oaiTheta * ((((lineTree n b).V.erase 0).filter (fun c => ¬ IsGoodEdge n b c)).card : ℝ)
          - oaiTheta / 2 * ((((lineTree n b).V.erase 0).filter (IsGoodEdge n b)).card : ℝ)) *
          centerMass B := by
  set k : ℝ := ((((lineTree n b).V.erase 0).filter (fun c => ¬ IsGoodEdge n b c)).card : ℝ)
    with hk
  set g : ℝ := ((((lineTree n b).V.erase 0).filter (IsGoodEdge n b)).card : ℝ) with hg
  set F : ℕ → ℝ := fun p => ((p : ℝ))⁻¹ * (2 + lsuX n b B U p) - sBg (lineTree n b) B U p / p
    with hF
  have hcore : ∀ p ∈ coreBand B, F p ≤ 2 * (1 / (p : ℝ)) := by
    intro p hp
    have hβ := lsu_beta_exp_le
    have hp0 : 0 ≤ ((p : ℝ))⁻¹ := inv_nonneg.2 (Nat.cast_nonneg p)
    have hU0 : 0 ≤ (U.card : ℝ) := Nat.cast_nonneg _
    have key : F p - 2 * (1 / (p : ℝ)) =
        ((p : ℝ))⁻¹ * (U.card : ℝ) * ((1 + oaiA)⁻¹ * Real.exp oaiKappa - 1) := by
      simp only [hF, lsuX, sBg, hp, ↓reduceIte]
      ring
    have : ((p : ℝ))⁻¹ * (U.card : ℝ) * ((1 + oaiA)⁻¹ * Real.exp oaiKappa - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp0 hU0) (by linarith)
    linarith
  have hcenter : ∀ p ∈ centerBand B,
      F p = 2 * (1 / (p : ℝ)) + (oaiTheta * k - oaiTheta / 2 * g) * (1 / (p : ℝ)) := by
    intro p hp
    have hpc : p ∉ coreBand B := Finset.disjoint_right.1 (disjoint_coreBand_centerBand B) hp
    simp only [hF, lsuX, sBg, hpc, ↓reduceIte, sub_zero]
    ring
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
  change ∑ p ∈ bandSet B, F p ≤ _
  unfold bandMass centerMass
  rw [bandSet, Finset.sum_union (disjoint_coreBand_centerBand B),
    Finset.sum_union (disjoint_coreBand_centerBand B)]
  calc ∑ p ∈ coreBand B, F p + ∑ p ∈ centerBand B, F p
      ≤ ∑ p ∈ coreBand B, 2 * (1 / (p : ℝ)) + ∑ p ∈ centerBand B,
          (2 * (1 / (p : ℝ)) + (oaiTheta * k - oaiTheta / 2 * g) * (1 / (p : ℝ))) :=
        add_le_add (Finset.sum_le_sum hcore) (le_of_eq (Finset.sum_congr rfl hcenter))
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

/-! ### The fiber of a pivot set -/

theorem lsu_lsuG_of_piv {n : ℕ} {b : ℕ → ℤ} {B : ℝ} {r : ℕ} {lam ch : ℝ}
    {o : bandSet B → Finset ℕ} {Piv : Finset ℕ}
    (h : lsuPivOf (lineTree n b) B (goodOrigins n b) o = Piv) :
    lsuG n b B r lam ch o = lsuA n b B r ch (goodOrigins n b \ Piv) *
      ∏ p : bandSet B, optW n b B (goodOrigins n b \ Piv) lam p (o p) := by
  unfold lsuG; rw [h]

/-- The occurrence vectors with pivot set `Piv` satisfy the hypotheses of the pivot lemma. -/
theorem lsu_fiber_subset {n : ℕ} {b : ℕ → ℤ} {B H τ : ℝ} (Piv : Finset ℕ) :
    (lsuOfilt (lineTree n b) B (goodOrigins n b) H τ).filter
        (fun o => lsuPivOf (lineTree n b) B (goodOrigins n b) o = Piv) ⊆
      (Fintype.piFinset fun _ : bandSet B => ((lineTree n b).V.erase 0).powerset).filter
        (fun o => ∀ u ∈ Piv, (∃ p : bandSet B, (p : ℕ) ∈ coreBand B ∧
            o p ∈ ((lineTree n b).V.erase 0).powerset.filter
              (fun Q => tops (lineTree n b) Q = {u})) ∧
          H < ∏ p : bandSet B, (if u + 1 ∈ o p then ((p : ℕ) : ℝ) else 1) ∧
          ∏ p : bandSet B, (if u + 1 ∈ o p then ((p : ℕ) : ℝ) else 1) ≤ τ * H) := by
  intro o ho
  obtain ⟨ho1, hpo⟩ := Finset.mem_filter.1 ho
  unfold lsuOfilt at ho1
  obtain ⟨hpi, hwo⟩ := Finset.mem_filter.1 ho1
  refine Finset.mem_filter.2 ⟨hpi, fun u hu => ?_⟩
  have hu' : u ∈ lsuPivOf (lineTree n b) B (goodOrigins n b) o := hpo ▸ hu
  unfold lsuPivOf at hu'
  obtain ⟨hug, p, hp, hpt⟩ := Finset.mem_filter.1 hu'
  exact ⟨⟨p, hp, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 hpi p, hpt⟩⟩, hwo u hug⟩

/-- Steps 5–9: the occurrence vectors with a fixed pivot set `Piv ⊆ G` contribute at most
`(e^{−ch})^{r + |G ∖ Piv|} (3 c_w)^{|Piv|} exp(2 v_S + (θ k − (θ/2) g) v_Z)`. -/
theorem lsu_fiber_le {n : ℕ} {b : ℕ → ℤ} {B : ℝ} (hcore : (coreBand B).Nonempty) {H τ cw : ℝ}
    (hwin : ∀ X : ℝ, 1 ≤ X →
      ∑ p ∈ (coreBand B).filter (fun p : ℕ => H < (p : ℝ) * X ∧ (p : ℝ) * X ≤ τ * H),
        ((p : ℝ))⁻¹ ≤ cw)
    {lam : ℝ} (hlam : 2 * (Real.exp oaiKappa + 2) * ((n : ℝ) + 1) ≤ lam) (r : ℕ) (ch : ℝ)
    {Piv : Finset ℕ} (hPiv : Piv ⊆ goodOrigins n b) :
    ∑ o ∈ (lsuOfilt (lineTree n b) B (goodOrigins n b) H τ).filter
        (fun o => lsuPivOf (lineTree n b) B (goodOrigins n b) o = Piv), lsuG n b B r lam ch o ≤
      Real.exp (-ch) ^ (r + (goodOrigins n b \ Piv).card) * (3 * cw) ^ Piv.card *
        Real.exp (2 * bandMass B +
          (oaiTheta * ((((lineTree n b).V.erase 0).filter (fun c => ¬ IsGoodEdge n b c)).card : ℝ)
            - oaiTheta / 2 * ((((lineTree n b).V.erase 0).filter (IsGoodEdge n b)).card : ℝ)) *
            centerMass B) := by
  have hcw : 0 ≤ cw := le_trans (Finset.sum_nonneg fun p _ => by positivity) (hwin 1 le_rfl)
  have hk0 : 0 < 2 * (Real.exp oaiKappa + 2) := by have := Real.exp_pos oaiKappa; positivity
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hV : ((lineTree n b).V.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast tkb_card_V_le n b
  have hlamT : 2 * (Real.exp oaiKappa + 2) * ((lineTree n b).V.card : ℝ) ≤ lam :=
    le_trans (mul_le_mul_of_nonneg_left hV hk0.le) hlam
  obtain ⟨p₀, hp₀⟩ := hcore
  have hUGO : goodOrigins n b \ Piv ⊆ goodOrigins n b := Finset.sdiff_subset
  -- the pivot elimination (OAI Lemma 16.5)
  have hpiv := pivot_sum_le (P := bandSet B) (E := (lineTree n b).V.erase 0) (PC := coreBand B)
    (Piv := Piv) (fun p Q => optW n b B (goodOrigins n b \ Piv) lam p Q)
    (fun p Q => optW_nonneg n b B _ hlam0 p Q) (fun p => optW_empty n b B _ lam p)
    (fun u => u + 1)
    (fun u => ((lineTree n b).V.erase 0).powerset.filter (fun Q => tops (lineTree n b) Q = {u}))
    (pivW (lineTree n b) lam) (lineTree n b).depth
    (fun u Q => lsu_pivW_nonneg (lineTree n b) hlam0 u Q)
    (by
      intro u hu Q hQ
      obtain ⟨hQE, hQt⟩ := Finset.mem_filter.1 hQ
      exact ⟨succ_mem_of_tops_eq (hPiv hu) (Finset.mem_powerset.1 hQE) hQt,
        Finset.mem_powerset.1 hQE⟩)
    (by
      intro u _ u' _ hne
      rw [Finset.disjoint_left]
      intro Q hQ hQ'
      have h1 := (Finset.mem_filter.1 hQ).2
      have h2 := (Finset.mem_filter.1 hQ').2
      rw [h1] at h2
      exact hne (Finset.singleton_inj.1 h2))
    (by
      intro u hu u' _ hne Q hQ hmem
      obtain ⟨hQE, hQt⟩ := Finset.mem_filter.1 hQ
      exact depth_lt_of_tops_eq (hPiv hu) hne (Finset.mem_powerset.1 hQE) hQt hmem)
    (by
      intro u hu p hp Q hQ
      have hut : u ∉ goodOrigins n b \ Piv := fun h => (Finset.mem_sdiff.1 h).2 hu
      show optW n b B (goodOrigins n b \ Piv) lam p Q ≤ _
      rw [optW_of_tops_eq hp (Finset.mem_filter.1 hQ).2 hut, inv_mul_eq_div])
    (fun p hp => Finset.mem_union_left _ hp) (fun p hp => (bandSet_prime hp).pos) H τ cw hwin
  -- the pivot factor (step 7)
  have hpf : ∏ u ∈ Piv, (cw * ∑ Q ∈ ((lineTree n b).V.erase 0).powerset.filter
      (fun Q => tops (lineTree n b) Q = {u}), pivW (lineTree n b) lam u Q) ≤
        (3 * cw) ^ Piv.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun u _ => mul_nonneg hcw
      (Finset.sum_nonneg fun Q _ => lsu_pivW_nonneg _ hlam0 u Q)) fun u hu => ?_
    rw [mul_comm 3 cw]
    exact mul_le_mul_of_nonneg_left
      (lsu_sum_pivW_le _ hp₀ hlamT (goodOrigin_spec (hPiv hu)).2.1) hcw
  -- the option sums (steps 8 and 9)
  have hos := lsu_prod_optW_le (B := B) hUGO hlam0 hlamT
  have hex := lsu_exponent_le n b B (goodOrigins n b \ Piv)
  have hW0 : ∀ o : bandSet B → Finset ℕ,
      0 ≤ ∏ p : bandSet B, optW n b B (goodOrigins n b \ Piv) lam p (o p) :=
    fun o => Finset.prod_nonneg fun p _ => optW_nonneg _ _ _ _ hlam0 _ _
  have hA0 := lsu_lsuA_nonneg n b B r ch (goodOrigins n b \ Piv)
  calc _ = ∑ o ∈ (lsuOfilt (lineTree n b) B (goodOrigins n b) H τ).filter
          (fun o => lsuPivOf (lineTree n b) B (goodOrigins n b) o = Piv),
          lsuA n b B r ch (goodOrigins n b \ Piv) *
            ∏ p : bandSet B, optW n b B (goodOrigins n b \ Piv) lam p (o p) :=
        Finset.sum_congr rfl fun o ho => lsu_lsuG_of_piv (Finset.mem_filter.1 ho).2
    _ = lsuA n b B r ch (goodOrigins n b \ Piv) *
          ∑ o ∈ (lsuOfilt (lineTree n b) B (goodOrigins n b) H τ).filter
            (fun o => lsuPivOf (lineTree n b) B (goodOrigins n b) o = Piv),
            ∏ p : bandSet B, optW n b B (goodOrigins n b \ Piv) lam p (o p) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ lsuA n b B r ch (goodOrigins n b \ Piv) *
          ∑ o ∈ (Fintype.piFinset fun _ : bandSet B => ((lineTree n b).V.erase 0).powerset).filter
            (fun o => ∀ u ∈ Piv, (∃ p : bandSet B, (p : ℕ) ∈ coreBand B ∧
                o p ∈ ((lineTree n b).V.erase 0).powerset.filter
                  (fun Q => tops (lineTree n b) Q = {u})) ∧
              H < ∏ p : bandSet B, (if u + 1 ∈ o p then ((p : ℕ) : ℝ) else 1) ∧
              ∏ p : bandSet B, (if u + 1 ∈ o p then ((p : ℕ) : ℝ) else 1) ≤ τ * H),
            ∏ p : bandSet B, optW n b B (goodOrigins n b \ Piv) lam p (o p) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (lsu_fiber_subset Piv) fun o _ _ => hW0 o) hA0
    _ ≤ lsuA n b B r ch (goodOrigins n b \ Piv) *
          ((3 * cw) ^ Piv.card *
            Real.exp (∑ p ∈ bandSet B,
              ((p : ℝ))⁻¹ * (2 + lsuX n b B (goodOrigins n b \ Piv) p))) := by
        refine mul_le_mul_of_nonneg_left (hpiv.trans ?_) hA0
        exact mul_le_mul hpf hos
          (Finset.prod_nonneg fun p _ => Finset.sum_nonneg fun Q _ => optW_nonneg _ _ _ _ hlam0 _ _)
          (pow_nonneg (by linarith) _)
    _ = Real.exp (-ch) ^ (r + (goodOrigins n b \ Piv).card) * (3 * cw) ^ Piv.card *
          Real.exp (-∑ p ∈ bandSet B, sBg (lineTree n b) B (goodOrigins n b \ Piv) p / p +
            ∑ p ∈ bandSet B, ((p : ℝ))⁻¹ * (2 + lsuX n b B (goodOrigins n b \ Piv) p)) := by
        rw [lsuA, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hex)
          (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (pow_nonneg (by linarith) _))

/-! ### Summing over the pivot sets -/

/-- Step 10: `∑_{Piv ⊆ G} y^{r + |G ∖ Piv|} x^{|Piv|} Z = y^r (x + y)^{|G|} Z`. -/
theorem lsu_sum_piv (GO : Finset ℕ) (x y Z : ℝ) (r : ℕ) :
    ∑ Piv ∈ GO.powerset, y ^ (r + (GO \ Piv).card) * x ^ Piv.card * Z =
      y ^ r * (x + y) ^ GO.card * Z := by
  rw [← Finset.sum_pow_mul_eq_add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Piv hPiv => ?_
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hPiv), pow_add]
  ring

/-! ### The main estimate -/

/-- OAI Lemmas 16.5 and 16.6 for a fixed topology: the line weights of all label assignments
with signs `ε` and topology `c` sum to at most
`e^{2 v_S} (e^{−ch})^r ((3 c_w + e^{−ch}) e^{−θ v_Z/2})^g (e^{θ v_Z})^k`, where `r` is the number
of returns of `c` and `r + g + k = n`, `k ≤ 10(r + 1)`. -/
theorem sum_code_le {h : ℕ} (hh : 1 ≤ h) {B : ℝ} {D : Finset ℕ}
    (hsq : ∀ d ∈ D, Squarefree d) (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (hD0 : ∀ d ∈ D, d ≠ 0) (hcore : (coreBand B).Nonempty) {H τ : ℝ}
    (hwinD : ∀ d ∈ D, H < (d : ℝ) ∧ (d : ℝ) ≤ τ * H) {cw : ℝ}
    (hwin : ∀ X : ℝ, 1 ≤ X →
      ∑ p ∈ (coreBand B).filter (fun p : ℕ => H < (p : ℝ) * X ∧ (p : ℝ) * X ≤ τ * H),
        ((p : ℝ))⁻¹ ≤ cw)
    {n : ℕ} (ε : Fin n → Bool) (c : Fin n → Option (Fin (n + 1))) {lam : ℝ}
    (hlam : 2 * (Real.exp oaiKappa + 2) * ((n : ℝ) + 1) ≤ lam) (ch : ℝ) :
    ∃ g k : ℕ, (Finset.univ.filter fun i : Fin n => c i ≠ none).card + g + k = n ∧
      k ≤ 10 * ((Finset.univ.filter fun i : Fin n => c i ≠ none).card + 1) ∧
      ∑ e ∈ Finset.univ.filter (fun e : Fin n → D => lineCode h ε e = c),
          lineWeight n h B D ε e lam ch ≤
        Real.exp (2 * bandMass B) *
          Real.exp (-ch) ^ (Finset.univ.filter fun i : Fin n => c i ≠ none).card *
          ((3 * cw + Real.exp (-ch)) * Real.exp (-(oaiTheta * centerMass B / 2))) ^ g *
          Real.exp (oaiTheta * centerMass B) ^ k := by
  have hcw : 0 ≤ cw := le_trans (Finset.sum_nonneg fun p _ => by positivity) (hwin 1 le_rfl)
  have hlam0 : 0 < lam := lt_of_lt_of_le (by have := Real.exp_pos oaiKappa; positivity) hlam
  by_cases hne : (Finset.univ.filter (fun e : Fin n → D => lineCode h ε e = c)).Nonempty
  swap
  · -- no line has the topology `c`
    have hrn : (Finset.univ.filter fun i : Fin n => c i ≠ none).card ≤ n :=
      (Finset.card_filter_le _ _).trans (by simp)
    refine ⟨n - (Finset.univ.filter fun i : Fin n => c i ≠ none).card, 0, by omega, by omega, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    have := Real.exp_pos (-ch)
    positivity
  obtain ⟨e₀, he₀⟩ := hne
  have hc₀ : lineCode h ε e₀ = c := (Finset.mem_filter.1 he₀).2
  subst hc₀
  have hr := card_returnSteps_eq (h := h) ε e₀
  set b₀ := pathOff h (extSgn ε) (extLab e₀) with hb₀
  refine ⟨(goodOrigins n b₀).card,
    (((lineTree n b₀).V.erase 0).filter (fun c => ¬ IsGoodEdge n b₀ c)).card, ?_, ?_, ?_⟩
  · have h1 := card_edges_add_returns n b₀
    have h2 := Finset.card_filter_add_card_filter_not (s := (lineTree n b₀).V.erase 0)
      (IsGoodEdge n b₀)
    have h3 := card_goodOrigins n b₀
    omega
  · have := card_bad_edges_le n b₀
    omega
  · have hexp : Real.exp (2 * bandMass B +
        (oaiTheta * ((((lineTree n b₀).V.erase 0).filter
            (fun c => ¬ IsGoodEdge n b₀ c)).card : ℝ)
          - oaiTheta / 2 * ((((lineTree n b₀).V.erase 0).filter (IsGoodEdge n b₀)).card : ℝ)) *
          centerMass B) =
        Real.exp (2 * bandMass B) *
          Real.exp (oaiTheta * centerMass B) ^
            (((lineTree n b₀).V.erase 0).filter (fun c => ¬ IsGoodEdge n b₀ c)).card *
          Real.exp (-(oaiTheta * centerMass B / 2)) ^ (goodOrigins n b₀).card := by
      rw [card_goodOrigins, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
        ← Real.exp_add]
      congr 1
      ring
    rw [← hr]
    calc _ ≤ _ := lsu_reindex hh hsq hband hD0 hwinD ε e₀ hlam0 ch
      _ = ∑ Piv ∈ (goodOrigins n b₀).powerset,
            ∑ o ∈ (lsuOfilt (lineTree n b₀) B (goodOrigins n b₀) H τ).filter
              (fun o => lsuPivOf (lineTree n b₀) B (goodOrigins n b₀) o = Piv),
            lsuG n b₀ B (returnSteps n b₀).card lam ch o :=
          (Finset.sum_fiberwise_of_maps_to
            (fun o _ => Finset.mem_powerset.2 (Finset.filter_subset _ _)) _).symm
      _ ≤ ∑ Piv ∈ (goodOrigins n b₀).powerset,
            Real.exp (-ch) ^ ((returnSteps n b₀).card + (goodOrigins n b₀ \ Piv).card) *
              (3 * cw) ^ Piv.card *
              Real.exp (2 * bandMass B +
                (oaiTheta * ((((lineTree n b₀).V.erase 0).filter
                    (fun c => ¬ IsGoodEdge n b₀ c)).card : ℝ)
                  - oaiTheta / 2 *
                    ((((lineTree n b₀).V.erase 0).filter (IsGoodEdge n b₀)).card : ℝ)) *
                  centerMass B) :=
          Finset.sum_le_sum fun Piv hPiv =>
            lsu_fiber_le hcore hwin hlam _ ch (Finset.mem_powerset.1 hPiv)
      _ = _ := by
          rw [lsu_sum_piv, hexp, mul_pow]
          ring

end

end GelfondSarnak.Morphic
