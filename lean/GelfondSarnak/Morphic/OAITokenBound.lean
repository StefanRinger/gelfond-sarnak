import GelfondSarnak.Morphic.OAIPrimewise

/-!
# The number of tags on the retained set: OAI Lemma 16.3(ii)

OAI, Section 16: "Put `s(v) = #{children of v}`, `M₀ = t₀(LJ + 1)`, `N_exc = B^{1−ρ/2}`."

OAI, Lemma 16.3: "For retained data, these records have the following properties. ...
(ii) The total number of tagged tokens and list prime slots is at most `N_exc`, for sufficiently
large `B`."

OAI, proof of Lemma 16.3(ii): "By Proposition 14.1, the fixed primes with several active
components contribute `O(B^{1−2ρ} B^ρ) = O(B^{1−ρ})` subtree tokens. Unlit fixed occurrences
contribute `O(t₀)` ghosts and at most that many newly tagged connected labels. Corrupted nonfixed
primes contribute `O(B^{1−2ρ})` ghosts. Lists contribute `O(M₀)` slots and at most one new token
per newly tagged connected tree prime: disconnected primes and primes with unlit occurrences have
already been counted. Since `M₀ = O(B^{1−ρ+4ε} log B)`, `1 − ρ + 4ε < 1 − ρ/2`, the sum of these
bounds is at most `N_exc` eventually."

## Lean form

`N_exc = ⌊B^{1−ρ/2}⌋` (`oaiNexc`). The tags of a prime `p` at a residue point `z` are counted
by `tokAt` (OAI Section 16.2 in the bookkeeping of `OAIPrimewise`): `tokFix` for a fixed prime
(its number of active components plus its number of unlit occurrences, if it has several active
components or an unlit occurrence), one for a corrupted nonfixed prime, and one more for a prime
of the list. `tokAt_sum_le` states that `∑_{p∈S} tokAt p z ≤ N_exc` for large `B`, every
admissible family, every line, every list of the main term (`lowLists`, fewer than `t₀` entries)
and every retained point `z` (OAI Proposition 14.1). The proof follows the text:

* list primes (`tkb_card_listPrimes_le`): a valid specification has at most `L J + 1` support
  primes, so a list of fewer than `t₀` entries has at most `t₀ (L J + 1) = M₀` primes;
* corrupted nonfixed primes: fewer than `B^{1−2ρ}` (last condition of `Retained`);
* fixed primes (`tkb_tokFix_le`, `tkb_sum_tokFix_le`): `tokFix ≤ 1_{≥2 comp.} nComp + 2 #unlit`;
  a fixed prime with an unlit occurrence is a repeated center prime (core occurrences are lit),
  so the unlit occurrences number `< t₀`; the primes with several components are fewer than
  `B^{1−2ρ}` and each has `nComp ≤ |V|/M + 1 + t₀ + 2K` (`nComp_le_of_retained`, `M = ⌊L/2⌋`);
* the numerics (`tkb_numerics`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

/-- `N_exc = ⌊B^{1−ρ/2}⌋` (OAI Section 16). -/
def oaiNexc (B : ℝ) : ℕ := ⌊B ^ (1 - oaiRho / 2)⌋₊

/-! ### Counting the list primes -/

/-- A valid specification has at most `L J + 1` support primes when the labels have at most
`J` prime factors. -/
theorem tkb_card_supp_le {h : ℕ} {B : ℝ} {Lmax : ℕ} {D : Finset ℕ} {J : ℕ}
    (hD : LabelsOK B D J) {σ : PathSpec} (hσ : σ.Valid h B Lmax D) :
    σ.supp.card ≤ Lmax * J + 1 := by
  unfold PathSpec.supp
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  calc ((Finset.range σ.m).biUnion fun i => (σ.lab i).primeFactors).card
      ≤ ∑ i ∈ Finset.range σ.m, ((σ.lab i).primeFactors).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range σ.m, J := Finset.sum_le_sum fun i hi =>
        (hD _ (hσ.2.2.1 i (Finset.mem_range.1 hi))).2.2
    _ = σ.m * J := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ Lmax * J := Nat.mul_le_mul_right _ hσ.2.1

/-- A list of entries has at most `|L| (L J + 1)` primes. -/
theorem tkb_card_listPrimes_le {h : ℕ} {B : ℝ} {n Lmax : ℕ} {D : Finset ℕ} {J : ℕ}
    (hD : LabelsOK B D J) {L : Finset (ℕ × PathSpec)} (hL : L ⊆ entrySet h B n Lmax D) :
    (listPrimes L).card ≤ L.card * (Lmax * J + 1) := by
  unfold listPrimes
  calc (L.biUnion fun c => c.2.supp).card ≤ ∑ c ∈ L, c.2.supp.card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ L, (Lmax * J + 1) := Finset.sum_le_sum fun c hc =>
        tkb_card_supp_le hD (mem_entrySet.1 (hL hc)).2.2.1
    _ = L.card * (Lmax * J + 1) := by rw [Finset.sum_const, smul_eq_mul]

/-! ### Splitting the tags -/

/-- The tags split into the tokens of the fixed primes, the corrupted primes and the list
primes. -/
theorem tkb_sum_tokAt_le (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) (z : ℤ) :
    ∑ p ∈ bandSet B, tokAt h B n sg lab L p z ≤
      ∑ p ∈ (bandSet B).filter (· ∈ fixedSet B n lab), tokFix h n sg lab p z +
        (corruptSet h B n sg lab).card + (listPrimes L).card := by
  calc ∑ p ∈ bandSet B, tokAt h B n sg lab L p z
      ≤ ∑ p ∈ bandSet B, ((if p ∈ fixedSet B n lab then tokFix h n sg lab p z else 0) +
          (if p ∈ corruptSet h B n sg lab then 1 else 0) +
          (if p ∈ listPrimes L then 1 else 0)) :=
        Finset.sum_le_sum fun p _ => by unfold tokAt; split_ifs <;> omega
    _ = ∑ p ∈ (bandSet B).filter (· ∈ fixedSet B n lab), tokFix h n sg lab p z +
          ((bandSet B).filter (· ∈ corruptSet h B n sg lab)).card +
          ((bandSet B).filter (· ∈ listPrimes L)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_filter,
          Finset.card_filter, Finset.card_filter]
    _ ≤ _ := by
        gcongr
        · exact fun q hq => (Finset.mem_filter.1 hq).2
        · exact fun q hq => (Finset.mem_filter.1 hq).2

/-! ### The tokens of the fixed primes -/

/-- A fixed prime of `S` with an unlit occurrence is a repeated center prime, when all core
occurrences are lit. -/
theorem tkb_mem_repCenter {h : ℕ} {B : ℝ} {n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ}
    (hlab0 : ∀ i < n, lab i ≠ 0) {z : ℤ} (hcore : CoreLit h B n sg lab z) {p : ℕ}
    (hpS : p ∈ bandSet B) (hpF : p ∈ fixedSet B n lab)
    (hU : (unlitOcc n lab (pathOff h sg lab) p z).Nonempty) : p ∈ repCenter B n lab := by
  obtain ⟨i, hi⟩ := hU
  unfold unlitOcc occ at hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨⟨hin, hpi⟩, hnd⟩ := hi
  have hpF' := Finset.mem_filter.1 hpF
  have hnC : p ∉ coreBand B := fun hC =>
    hnd (hcore i hin p (Nat.mem_primeFactors.2 ⟨bandSet_prime hpS, hpi, hlab0 i hin⟩) hC)
  refine Finset.mem_filter.2 ⟨hpF'.1, ?_, ?_⟩
  · rcases Finset.mem_union.1 hpS with h1 | h1
    · exact absurd h1 hnC
    · exact h1
  · rcases hpF'.2 with h1 | h1
    · exact absurd h1 hnC
    · exact h1

/-- `tokFix ≤ 1_{nComp ≥ 2} nComp + 2 · 1_{p repeated center} #unlit` for a fixed prime of `S`,
when all core occurrences are lit. -/
theorem tkb_tokFix_le {h : ℕ} {B : ℝ} {n : ℕ} {sg : ℕ → Bool} {lab : ℕ → ℕ}
    (hlab0 : ∀ i < n, lab i ≠ 0) {z : ℤ} (hcore : CoreLit h B n sg lab z) {p : ℕ}
    (hpS : p ∈ bandSet B) (hpF : p ∈ fixedSet B n lab) :
    tokFix h n sg lab p z ≤
      (if 2 ≤ (lineTree n (pathOff h sg lab)).nComp (actSet h n sg lab p z) then
        (lineTree n (pathOff h sg lab)).nComp (actSet h n sg lab p z) else 0) +
      2 * (if p ∈ repCenter B n lab then (unlitOcc n lab (pathOff h sg lab) p z).card
        else 0) := by
  have key : (if p ∈ repCenter B n lab then (unlitOcc n lab (pathOff h sg lab) p z).card
      else 0) = (unlitOcc n lab (pathOff h sg lab) p z).card := by
    split_ifs with hrep
    · rfl
    · have hne : ¬ (unlitOcc n lab (pathOff h sg lab) p z).Nonempty := fun hU =>
        hrep (tkb_mem_repCenter hlab0 hcore hpS hpF hU)
      rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
  rw [key]
  unfold tokFix
  split_ifs with hc h2
  · omega
  · rcases hc with hc | hc
    · omega
    · have := Finset.card_pos.2 hc
      omega
  · omega
  · omega

/-- The tokens of the fixed primes of `S`: at most the components of the primes with several
components plus twice the unlit repeated center occurrences. -/
theorem tkb_sum_tokFix_le (h : ℕ) (B : ℝ) (D : Finset ℕ) {n : ℕ} (hlab0 : ∀ d ∈ D, d ≠ 0)
    (ε : Fin n → Bool) (e : Fin n → D) (x : ℤ) (hcore : CoreLit h B n (extSgn ε) (extLab e) x) :
    ∑ p ∈ (bandSet B).filter (· ∈ fixedSet B n (extLab e)),
        tokFix h n (extSgn ε) (extLab e) p x ≤
      ∑ p ∈ multiCompSet h B ε e x, (lineTree n (pathOff h (extSgn ε) (extLab e))).nComp
          (actSet h n (extSgn ε) (extLab e) p x) +
        2 * unlitCount n (extLab e) (pathOff h (extSgn ε) (extLab e))
          (repCenter B n (extLab e)) x := by
  have hlab0' : ∀ i < n, extLab e i ≠ 0 := fun i hi => by
    rw [extLab_of_lt e hi]; exact hlab0 _ (e ⟨i, hi⟩).2
  set T := lineTree n (pathOff h (extSgn ε) (extLab e)) with hT
  set N : ℕ → ℕ := fun p => T.nComp (actSet h n (extSgn ε) (extLab e) p x) with hN
  set U : ℕ → ℕ := fun p => (unlitOcc n (extLab e) (pathOff h (extSgn ε) (extLab e)) p x).card
    with hU
  set S := (bandSet B).filter (· ∈ fixedSet B n (extLab e)) with hS
  calc ∑ p ∈ S, tokFix h n (extSgn ε) (extLab e) p x
      ≤ ∑ p ∈ S, ((if 2 ≤ N p then N p else 0) +
          2 * (if p ∈ repCenter B n (extLab e) then U p else 0)) :=
        Finset.sum_le_sum fun p hp =>
          tkb_tokFix_le hlab0' hcore (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
    _ = ∑ p ∈ S.filter (fun p => 2 ≤ N p), N p +
          2 * ∑ p ∈ S.filter (· ∈ repCenter B n (extLab e)), U p := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
    _ ≤ ∑ p ∈ multiCompSet h B ε e x, N p + 2 * ∑ p ∈ repCenter B n (extLab e), U p := by
        gcongr
        · intro p hp
          obtain ⟨hpS, h2⟩ := Finset.mem_filter.1 hp
          obtain ⟨hpb, hpF⟩ := Finset.mem_filter.1 hpS
          exact Finset.mem_filter.2 ⟨hpF, hpb, h2⟩
        · exact fun p hp => (Finset.mem_filter.1 hp).2
    _ = _ := rfl

/-- `M ∑_{p ∈ multiCompSet} nComp ≤ |multiCompSet| (|V| + M (1 + t₀ + 2K))` on the retained
set (property 2 of OAI Proposition 14.1). -/
theorem tkb_nComp_sum_le (h : ℕ) (B : ℝ) (D : Finset ℕ) {n : ℕ} (hlab0 : ∀ d ∈ D, d ≠ 0)
    (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) (ε : Fin n → Bool) (e : Fin n → D) (x : ℤ)
    (hR : Retained h B D ε e x) {M : ℕ} (hM : 0 < M) (hML : 2 * M ≤ oaiSpecLen B + 2) :
    M * ∑ p ∈ multiCompSet h B ε e x, (lineTree n (pathOff h (extSgn ε) (extLab e))).nComp
        (actSet h n (extSgn ε) (extLab e) p x) ≤
      (multiCompSet h B ε e x).card *
        ((lineTree n (pathOff h (extSgn ε) (extLab e))).V.card +
          M * (1 + oaiT0 B + 2 * oaiK B)) := by
  rw [Finset.mul_sum]
  calc ∑ p ∈ multiCompSet h B ε e x, M * (lineTree n (pathOff h (extSgn ε) (extLab e))).nComp
        (actSet h n (extSgn ε) (extLab e) p x)
      ≤ ∑ _p ∈ multiCompSet h B ε e x,
          ((lineTree n (pathOff h (extSgn ε) (extLab e))).V.card +
            M * (1 + oaiT0 B + 2 * oaiK B)) :=
        Finset.sum_le_sum fun p hp =>
          nComp_le_of_retained h B D hlab0 hband ε e x hR hM hML p
            (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2.1
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- The first-visit tree of a line of length `n` has at most `n + 1` vertices. -/
theorem tkb_card_V_le (n : ℕ) (b : ℕ → ℤ) : (lineTree n b).V.card ≤ n + 1 := by
  calc (lineTree n b).V.card ≤ (Finset.range (n + 1)).card :=
        Finset.card_le_card fun v hv =>
          Finset.mem_range.2 (Nat.lt_succ_of_le (mem_lineTree_V.1 hv).1)
    _ = n + 1 := Finset.card_range _

/-! ### Numerics -/

/-- The numerics of OAI Lemma 16.3(ii): with `M = ⌊L/2⌋`, eventually `M ≥ 1` and
`B^{1−2ρ}((2B+1)/M + 1 + t₀ + 2K) + 2t₀ + B^{1−2ρ} + t₀(LJ + 1) ≤ B^{1−ρ/2}`. -/
theorem tkb_numerics (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∀ᶠ B : ℝ in atTop,
    1 ≤ oaiSpecLen B / 2 ∧
    B ^ (1 - 2 * oaiRho) * ((2 * B + 1) / ((oaiSpecLen B / 2 : ℕ) : ℝ) +
        (1 + (oaiT0 B : ℝ) + 2 * (oaiK B : ℝ))) + 2 * (oaiT0 B : ℝ) + B ^ (1 - 2 * oaiRho) +
      (oaiT0 B : ℝ) * ((oaiSpecLen B : ℝ) * (oaiJ C₀ B : ℝ) + 1) ≤ B ^ (1 - oaiRho / 2) := by
  have hδ : 0 < oaiRho / 2 - 4 * oaiEps := by unfold oaiRho oaiEps; norm_num
  have hρ : 0 < 1 - oaiRho := by unfold oaiRho; norm_num
  have hC0 : 0 < C₀ := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop hρ).eventually_ge_atTop 4,
    (tendsto_rpow_atTop hδ).eventually_ge_atTop 56,
    (isLittleO_log_rpow_atTop hδ).def (by positivity : (0 : ℝ) < 1 / (4 * C₀))]
    with B hB1 hP4 hR56 hlog
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogB,
    abs_of_nonneg (Real.rpow_nonneg hB0.le _)] at hlog
  set P := B ^ (1 - oaiRho) with hP
  set Q := B ^ (4 * oaiEps) with hQ
  set R := B ^ (oaiRho / 2 - 4 * oaiEps) with hR
  set a := B ^ (1 - 2 * oaiRho) with ha
  have hPQR : P * Q * R = B ^ (1 - oaiRho / 2) := by
    rw [hP, hQ, hR, ← Real.rpow_add hB0, ← Real.rpow_add hB0]
    congr 1; ring
  have haB : a * B = P ^ 2 := by
    rw [ha, hP, ← Real.rpow_add_one hB0.ne', ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
    congr 1; push_cast; ring
  have haP : a ≤ P := Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiRho; norm_num)
  have ha0 : 0 ≤ a := Real.rpow_nonneg hB0.le _
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hB1 (by unfold oaiEps; norm_num)
  have hK2 : B ^ (2 * oaiEps) ≤ Q :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiEps; norm_num)
  have ht : (oaiT0 B : ℝ) ≤ Q + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hB0.le _)).le
  have hK : (oaiK B : ℝ) ≤ B ^ (2 * oaiEps) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hB0.le _)).le
  have hLsp : (oaiSpecLen B : ℝ) ≤ P := Nat.floor_le (Real.rpow_nonneg hB0.le _)
  have hLsp' : P < (oaiSpecLen B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJ := oaiJ_le hC0.le hB1
  obtain ⟨M, hMdef⟩ : ∃ M, M = oaiSpecLen B / 2 := ⟨_, rfl⟩
  rw [← hMdef]
  have hM2 : ((oaiSpecLen B : ℕ) : ℝ) ≤ 2 * (M : ℝ) + 1 := by
    have : oaiSpecLen B ≤ 2 * M + 1 := by omega
    exact_mod_cast this
  have hMP : P / 4 ≤ (M : ℝ) := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  refine ⟨hM1, ?_⟩
  have hP0 : 0 ≤ P := by linarith
  have hPQ : P ≤ P * Q := le_mul_of_one_le_right hP0 hQ1
  have hQPQ : Q ≤ P * Q := le_mul_of_one_le_left (by linarith) (by linarith)
  -- the term `B^{1−2ρ} (2B + 1)/M ≤ 12 P ≤ 12 P Q`
  have h1 : a * ((2 * B + 1) / (M : ℝ)) ≤ 12 * (P * Q) := by
    rw [mul_div_assoc', div_le_iff₀ hMpos]
    have e1 : a * (2 * B + 1) ≤ a * (3 * B) :=
      mul_le_mul_of_nonneg_left (by linarith) ha0
    have e2 : P * (P / 4) ≤ P * (M : ℝ) := mul_le_mul_of_nonneg_left hMP hP0
    have e3 : P * (M : ℝ) * 1 ≤ P * (M : ℝ) * Q :=
      mul_le_mul_of_nonneg_left hQ1 (mul_nonneg hP0 hMpos.le)
    have e4 : a * (3 * B) = 3 * P ^ 2 := by rw [← haB]; ring
    have e5 : P * (P / 4) = P ^ 2 / 4 := by ring
    linarith
  -- the term `B^{1−2ρ} (1 + t₀ + 2K) ≤ 7 P Q`
  have h2 : a * (1 + (oaiT0 B : ℝ) + 2 * (oaiK B : ℝ)) ≤ 7 * (P * Q) := by
    have e1 : 1 + (oaiT0 B : ℝ) + 2 * (oaiK B : ℝ) ≤ 7 * Q := by linarith
    have e2 : 0 ≤ 1 + (oaiT0 B : ℝ) + 2 * (oaiK B : ℝ) := by positivity
    calc a * (1 + (oaiT0 B : ℝ) + 2 * (oaiK B : ℝ))
        ≤ P * (7 * Q) := mul_le_mul haP e1 e2 hP0
      _ = 7 * (P * Q) := by ring
  -- the list term `t₀ (L J + 1) ≤ 2 C₀ P Q log B + 4 P Q`
  have h5 : (oaiT0 B : ℝ) * ((oaiSpecLen B : ℝ) * (oaiJ C₀ B : ℝ) + 1) ≤
      2 * C₀ * Real.log B * (P * Q) + 4 * (P * Q) := by
    have e1 : (oaiSpecLen B : ℝ) * (oaiJ C₀ B : ℝ) ≤ P * (C₀ * Real.log B + 1) :=
      mul_le_mul hLsp hJ (Nat.cast_nonneg _) hP0
    have e2 : (oaiT0 B : ℝ) ≤ 2 * Q := by linarith
    have e3 : 0 ≤ (oaiSpecLen B : ℝ) * (oaiJ C₀ B : ℝ) + 1 := by positivity
    have e4 : (oaiT0 B : ℝ) * ((oaiSpecLen B : ℝ) * (oaiJ C₀ B : ℝ) + 1) ≤
        2 * Q * (P * (C₀ * Real.log B + 1) + 1) :=
      mul_le_mul e2 (by linarith) e3 (by linarith)
    have e5 : 2 * Q * (P * (C₀ * Real.log B + 1) + 1) =
        2 * C₀ * Real.log B * (P * Q) + 2 * (P * Q) + 2 * Q := by ring
    linarith
  -- the final comparison `28 + 2 C₀ log B ≤ R`
  have h6 : 28 + 2 * C₀ * Real.log B ≤ R := by
    have : 2 * C₀ * Real.log B ≤ R / 2 := by
      have e1 : Real.log B ≤ 1 / (4 * C₀) * R := hlog
      have e2 : 2 * C₀ * (1 / (4 * C₀) * R) = R / 2 := by field_simp; ring
      have e3 : 2 * C₀ * Real.log B ≤ 2 * C₀ * (1 / (4 * C₀) * R) :=
        mul_le_mul_of_nonneg_left e1 (by linarith)
      linarith
    linarith
  have h7 : (P * Q) * (28 + 2 * C₀ * Real.log B) ≤ (P * Q) * R :=
    mul_le_mul_of_nonneg_left h6 (by linarith)
  rw [← hPQR, mul_add]
  have ht2 : 2 * (oaiT0 B : ℝ) ≤ 4 * (P * Q) := by linarith
  linarith

/-! ### OAI Lemma 16.3(ii) -/

/-- OAI Lemma 16.3(ii): on the retained set, the total number of tagged tokens and list prime
slots is at most `N_exc`, for large `B`. -/
theorem tokAt_sum_le (h : ℕ) (τ C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      ∀ (ε : Fin (oaiEll B) → Bool) (e : Fin (oaiEll B) → D) (L : Finset (ℕ × PathSpec)),
        L ∈ lowLists h B (oaiEll B) (oaiSpecLen B) D (oaiT0 B) →
        ∀ z : ℤ, Retained h B D ε e z →
          ∑ p ∈ bandSet B, tokAt h B (oaiEll B) (extSgn ε) (extLab e) L p z ≤ oaiNexc B := by
  filter_upwards [tkb_numerics C₀ hC₀, eventually_ge_atTop (1 : ℝ)] with B hnum hB1
  intro H D hadm ε e L hL z hR
  obtain ⟨hM1, hnum⟩ := hnum
  have hB0 : 0 < B := by linarith
  have hlab0 : ∀ d ∈ D, d ≠ 0 := fun d hd => by
    have := (hadm.2.2 d hd).2.2.1; omega
  have hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B := fun d hd p hp =>
    (hadm.2.2 d hd).2.1 p hp
  have hDok := labelsOK_of_admissible hadm
  obtain ⟨hLsub, hLcard⟩ := mem_lowLists.1 hL
  -- the counts in `ℕ`
  have hX := tkb_sum_tokAt_le h B (oaiEll B) (extSgn ε) (extLab e) L z
  have hY1 := tkb_sum_tokFix_le h B D hlab0 ε e z hR.1
  have hNs := tkb_nComp_sum_le h B D hlab0 hband ε e z hR hM1
    (M := oaiSpecLen B / 2) (by omega)
  have hU := hR.2.2.1
  have hmc := hR.2.2.2.2.1
  have hcor := hR.2.2.2.2.2
  have hY3 : (listPrimes L).card ≤ oaiT0 B * (oaiSpecLen B * oaiJ C₀ B + 1) :=
    (tkb_card_listPrimes_le hDok hLsub).trans (Nat.mul_le_mul_right _ hLcard.le)
  have hV := tkb_card_V_le (oaiEll B) (pathOff h (extSgn ε) (extLab e))
  -- names
  set X := ∑ p ∈ bandSet B, tokAt h B (oaiEll B) (extSgn ε) (extLab e) L p z with hXdef
  set Y1 := ∑ p ∈ (bandSet B).filter (· ∈ fixedSet B (oaiEll B) (extLab e)),
    tokFix h (oaiEll B) (extSgn ε) (extLab e) p z with hY1def
  set Ns := ∑ p ∈ multiCompSet h B ε e z,
    (lineTree (oaiEll B) (pathOff h (extSgn ε) (extLab e))).nComp
      (actSet h (oaiEll B) (extSgn ε) (extLab e) p z) with hNsdef
  set U := unlitCount (oaiEll B) (extLab e) (pathOff h (extSgn ε) (extLab e))
    (repCenter B (oaiEll B) (extLab e)) z with hUdef
  set V := (lineTree (oaiEll B) (pathOff h (extSgn ε) (extLab e))).V.card with hVdef
  set mc := (multiCompSet h B ε e z).card with hmcdef
  set Y2 := (corruptSet h B (oaiEll B) (extSgn ε) (extLab e)).card with hY2def
  set Y3 := (listPrimes L).card with hY3def
  set M := oaiSpecLen B / 2 with hMdef
  set a := B ^ (1 - 2 * oaiRho) with ha
  -- the casts to `ℝ`
  have hXr : (X : ℝ) ≤ Ns + 2 * U + Y2 + Y3 := by
    have : X ≤ Ns + 2 * U + Y2 + Y3 := by omega
    exact_mod_cast this
  have hUr : (U : ℝ) ≤ oaiT0 B := by exact_mod_cast hU.le
  have hY3r : (Y3 : ℝ) ≤ (oaiT0 B : ℝ) * ((oaiSpecLen B : ℝ) * (oaiJ C₀ B : ℝ) + 1) := by
    exact_mod_cast hY3
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hNsr : (M : ℝ) * Ns ≤ mc * (V + M * (1 + (oaiT0 B : ℝ) + 2 * (oaiK B : ℝ))) := by
    exact_mod_cast hNs
  have hVr : (V : ℝ) ≤ 2 * B + 1 := by
    have e1 : (V : ℝ) ≤ (oaiEll B : ℝ) + 1 := by exact_mod_cast hV
    have e2 : (oaiEll B : ℝ) ≤ 2 * B := by
      unfold oaiEll
      push_cast
      have := Nat.floor_le hB0.le
      linarith
    linarith
  have hc0 : (0 : ℝ) ≤ 1 + (oaiT0 B : ℝ) + 2 * (oaiK B : ℝ) := by positivity
  have hNs1 : (Ns : ℝ) ≤ mc * ((V : ℝ) / M + (1 + (oaiT0 B : ℝ) + 2 * (oaiK B : ℝ))) := by
    refine le_of_mul_le_mul_left ?_ hMpos
    calc (M : ℝ) * Ns ≤ mc * (V + M * (1 + (oaiT0 B : ℝ) + 2 * (oaiK B : ℝ))) := hNsr
      _ = (M : ℝ) * (mc * ((V : ℝ) / M + (1 + (oaiT0 B : ℝ) + 2 * (oaiK B : ℝ)))) := by
          field_simp
  have hNs2 : (mc : ℝ) * ((V : ℝ) / M + (1 + (oaiT0 B : ℝ) + 2 * (oaiK B : ℝ))) ≤
      a * ((2 * B + 1) / M + (1 + (oaiT0 B : ℝ) + 2 * (oaiK B : ℝ))) := by
    refine mul_le_mul hmc.le ?_ (by positivity) (Real.rpow_nonneg hB0.le _)
    gcongr
  unfold oaiNexc
  apply Nat.le_floor
  linarith

end

end GelfondSarnak.Morphic
