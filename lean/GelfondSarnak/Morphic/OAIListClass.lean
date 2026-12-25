import GelfondSarnak.Morphic.OAIListEnc

/-!
# Lines with attached lists: OAI Lemma 13.7 in the setting of Proposition 15.3

OAI, Proposition 15.3, proof: "Refine the error count by the lit or unlit status of every line
occurrence. Joint qualification fixes one residue for each distinct prime used by the
specifications, or is inconsistent and contributes zero. For each refinement, Lemma 13.6 gives
`A^{ℓJ} ∏_p p^{−1}`, with the product over distinct prime labels, rather than charging a shared
residue repeatedly. The line and lists have at most `ℓJ + 2t₀(LJ + 1) = O(B log B)` prime slots.
Their equality patterns, occurrence statuses and all choices of witness constraints have cost
`exp(O(B log² B))`. These are exactly the positive majorant and description budget required
by Lemma 13.7. Its reverse elimination applies to the system just supplied by Lemma 15.2 and
gives `O(e^{−B^{1+ε/2}})`."

OAI, Lemma 13.6 (Absolute reciprocal counting): "Consider a line of length `ℓ` together with at
most `2t₀` attached qualifying specifications, each of length at most `L`. ... Then
`E |K_d(n)| 1_E(n) ∏_{σ∈A} 1{σ qualifies at its assigned vertex} ≤ A^{ℓJ} ∏_{p used} 1/p`."

OAI, Lemma 13.7 (Triangular arithmetic saving): "... Assume the choices of tests and their order
have `exp(O(B log² B))` descriptions. Then their total absolute contribution, also allowing the
attached specifications in Lemma 13.6, is `O(exp(−B^{1+ε/2}))`."

Lean form. A line `(ε, e)` of length `ℓ = oaiEll B` carries a list `L` of at most `k ≤ 2t₀`
entries (`L ⊆ entrySet`), encoded by its structure `listStruct` and its label tuple `listTuple`
on `N = ℓ + k(L + 1)` slots (`OAIListEnc`).

* `lcl_majorant`: Lemma 13.6 with attached specifications,
  `E[kerMaj · I_L] ≤ (2A)^{ℓJ} ∏_{p ∈ tupSupp} 1/p`; the attached factors are the indicators
  `lclChi` that all residue conditions of the list at one prime hold;
* `lcl_inj`: the encoding `(ε, e, L) ↦ (listStruct, listTuple)` is injective;
* `lcl_sum_le`: the class bound `|S| (2A)^{ℓJ} (NJ+1)^{1+JN} D_max max(1,v)^{NJ} β^K`, where
  `S = lclStructs` is a finite set of structures;
* `list_class_small`: for large `B`, the weighted class sum is at most `exp(−B^{1+ε/2})`, using
  the numerics `class_bound_small` with `N ≤ 3B` slots and `⌈C_x⌉ |S| D_max` descriptions.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical Filter
open scoped BigOperators

theorem lcl_tInd_true {P : Prop} (hP : P) : tInd P = 1 := by unfold tInd; simp [hP]

theorem lcl_tInd_false {P : Prop} (hP : ¬ P) : tInd P = 0 := by unfold tInd; simp [hP]

/-! ### Slots of the label tuple -/

/-- Every enumerated entry is a member of the list or the padding entry. -/
theorem lcl_entAt_cases (L : Finset (ℕ × PathSpec)) (i : ℕ) :
    entAt L i ∈ L ∨ entAt L i = padEntry := by
  by_cases hi : i < L.card
  · exact Or.inl (entAt_mem hi)
  · exact Or.inr (entAt_of_ge (not_lt.1 hi))

/-- The value of a slot: a line label, an entry label (padded by `1`) or an extra prime. -/
theorem lcl_slot_val {n k Lmax : ℕ} (lab : ℕ → ℕ) (L : Finset (ℕ × PathSpec))
    (s : Fin (n + k * (Lmax + 1))) :
    (∃ s' : Fin n, listTuple n k Lmax lab L s = lab s') ∨
    (∃ (i : Fin k) (t : ℕ), t < Lmax ∧ listTuple n k Lmax lab L s =
      if t < (entAt L i).2.m then (entAt L i).2.lab t else 1) ∨
    (∃ i : Fin k, listTuple n k Lmax lab L s = (entAt L i).2.p) := by
  rcases slot_cases s with ⟨s', rfl⟩ | ⟨i, ⟨t, ht⟩, rfl⟩
  · exact Or.inl ⟨s', listTuple_lineSlot lab L s'⟩
  · by_cases htL : t < Lmax
    · exact Or.inr (Or.inl ⟨i, t, htL, listTuple_specSlot lab L i t htL⟩)
    · have hlast : (⟨t, ht⟩ : Fin (Lmax + 1)) = Fin.last Lmax := Fin.ext (by simp; omega)
      exact Or.inr (Or.inr ⟨i, by rw [hlast]; exact listTuple_primeSlot lab L i⟩)

/-- Every slot value is squarefree with at most `J` prime factors, all in `S`. -/
theorem lcl_slot_good {h : ℕ} {B : ℝ} {n k Lmax : ℕ} {D : Finset ℕ} {J : ℕ}
    (hD : LabelsOK B D J) (hJ : 1 ≤ J) (e : Fin n → D) {L : Finset (ℕ × PathSpec)}
    (hL : L ⊆ entrySet h B n Lmax D) (s : Fin (n + k * (Lmax + 1))) :
    Squarefree (listTuple n k Lmax (extLab e) L s) ∧
      (listTuple n k Lmax (extLab e) L s).primeFactors ⊆ bandSet B ∧
      (listTuple n k Lmax (extLab e) L s).primeFactors.card ≤ J := by
  have hone : Squarefree 1 ∧ (1 : ℕ).primeFactors ⊆ bandSet B ∧
      (1 : ℕ).primeFactors.card ≤ J := by simp
  rcases lcl_slot_val (extLab e) L s with ⟨s', hs⟩ | ⟨i, t, ht, hs⟩ | ⟨i, hs⟩
  · rw [hs, extLab_of_lt e s'.2]; exact hD _ (e _).2
  · rw [hs]
    split_ifs with htm
    · rcases lcl_entAt_cases L i with hmem | hpad
      · have hV := (mem_entrySet.1 (hL hmem)).2.2.1
        exact hD _ (hV.2.2.1 t htm)
      · simp [hpad, padEntry] at htm
    · exact hone
  · rw [hs]
    rcases lcl_entAt_cases L i with hmem | hpad
    · have hV := (mem_entrySet.1 (hL hmem)).2.2.1
      have hp := bandSet_prime hV.2.2.2.2.1
      refine ⟨hp.squarefree, ?_, ?_⟩
      · rw [hp.primeFactors]; exact Finset.singleton_subset_iff.2 hV.2.2.2.2.1
      · rw [hp.primeFactors, Finset.card_singleton]; exact hJ
    · rw [hpad]; exact hone

/-- The primes of the specifications of a list, `⋃_{(j,σ)∈L} Π(σ)`. -/
def lclListPrimes (L : Finset (ℕ × PathSpec)) : Finset ℕ := L.biUnion fun c => c.2.supp

/-- The primes of the tuple are line primes or list primes. -/
theorem lcl_tupSupp_subset {h : ℕ} {B : ℝ} {n k Lmax : ℕ} {D : Finset ℕ} (e : Fin n → D)
    {L : Finset (ℕ × PathSpec)} (hL : L ⊆ entrySet h B n Lmax D) :
    tupSupp (listTuple n k Lmax (extLab e) L) ⊆ lineSupp n (extLab e) ∪ lclListPrimes L := by
  intro p hp
  obtain ⟨s, -, hps⟩ := Finset.mem_biUnion.1 hp
  rcases lcl_slot_val (extLab e) L s with ⟨s', hs⟩ | ⟨i, t, ht, hs⟩ | ⟨i, hs⟩
  · rw [hs] at hps
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨s', Finset.mem_range.2 s'.2, hps⟩)
  · rw [hs] at hps
    split_ifs at hps with htm
    · rcases lcl_entAt_cases L i with hmem | hpad
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hmem, ?_⟩)
        rw [PathSpec.supp_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, Finset.mem_range.2 htm, hps⟩)
      · simp [hpad, padEntry] at htm
    · simp at hps
  · rw [hs] at hps
    rcases lcl_entAt_cases L i with hmem | hpad
    · have hV := (mem_entrySet.1 (hL hmem)).2.2.1
      have hpr := bandSet_prime hV.2.2.2.2.1
      rw [hpr.primeFactors, Finset.mem_singleton] at hps
      subst hps
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hmem, ?_⟩)
      rw [PathSpec.supp_eq]
      exact Finset.mem_insert_self _ _
    · simp [hpad, padEntry] at hps

/-! ### The majorant: OAI Lemma 13.6 with attached specifications -/

/-- The residue conditions at the prime `q` imposed by qualification of the entry `c`. -/
def lclCond (h : ℕ) (b : ℕ → ℤ) (c : ℕ × PathSpec) (q : ℕ) (x : ℤ) : Prop :=
  (q = c.2.p → (q : ℤ) ∣ x + b c.1) ∧
    ∀ i < c.2.m, q ∈ (c.2.lab i).primeFactors → (q : ℤ) ∣ x + b c.1 + c.2.off h i

/-- The attached factor at `q`: all residue conditions of the list at `q` hold. -/
def lclChi (h : ℕ) (b : ℕ → ℤ) (L : Finset (ℕ × PathSpec)) (q : ℕ) (x : ℤ) : ℝ :=
  tInd (∀ c ∈ L, lclCond h b c q x)

theorem lclCond_of_qual (h : ℕ) (b : ℕ → ℤ) (c : ℕ × PathSpec) (q : ℕ) {x : ℤ}
    (hQ : c.2.Qual h (x + b c.1)) : lclCond h b c q x := by
  refine ⟨fun hq => ?_, fun i hi hqi => ?_⟩
  · rw [hq]; exact hQ.1
  · exact (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_primeFactors hqi)).trans (hQ.2 i hi)

theorem lclCond_periodic (h : ℕ) (b : ℕ → ℤ) (c : ℕ × PathSpec) (q : ℕ) (x : ℤ) :
    lclCond h b c q (x + q) ↔ lclCond h b c q x := by
  have e1 : (q : ℤ) ∣ x + q + b c.1 ↔ (q : ℤ) ∣ x + b c.1 := by
    rw [show x + (q : ℤ) + b c.1 = x + b c.1 + q by ring, dvd_add_self_right]
  have e2 : ∀ i, (q : ℤ) ∣ x + q + b c.1 + c.2.off h i ↔ (q : ℤ) ∣ x + b c.1 + c.2.off h i := by
    intro i
    rw [show x + (q : ℤ) + b c.1 + c.2.off h i = x + b c.1 + c.2.off h i + q by ring,
      dvd_add_self_right]
  unfold lclCond
  simp only [e1, e2]

theorem lclChi_periodic (h : ℕ) (b : ℕ → ℤ) (L : Finset (ℕ × PathSpec)) (q : ℕ) (x : ℤ) :
    lclChi h b L q (x + q) = lclChi h b L q x := by
  unfold lclChi
  exact tInd_congr (forall₂_congr fun c _ => lclCond_periodic h b c q x)

theorem lclChi_le_dvd (h : ℕ) (b : ℕ → ℤ) {L : Finset (ℕ × PathSpec)} {q : ℕ}
    (hq : q ∈ lclListPrimes L) :
    ∃ c₀ : ℤ, ∀ x, lclChi h b L q x ≤ if (q : ℤ) ∣ x + c₀ then 1 else 0 := by
  obtain ⟨c, hc, hqc⟩ := Finset.mem_biUnion.1 hq
  rw [PathSpec.supp_eq] at hqc
  have key : ∃ c₀ : ℤ, ∀ x, lclCond h b c q x → (q : ℤ) ∣ x + c₀ := by
    rcases Finset.mem_insert.1 hqc with hqp | hq'
    · exact ⟨b c.1, fun x hx => hx.1 hqp⟩
    · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.1 hq'
      refine ⟨b c.1 + c.2.off h i, fun x hx => ?_⟩
      rw [← add_assoc]
      exact hx.2 i (Finset.mem_range.1 hi) hqi
  obtain ⟨c₀, hc₀⟩ := key
  refine ⟨c₀, fun x => ?_⟩
  unfold lclChi
  by_cases hall : ∀ c ∈ L, lclCond h b c q x
  · simp only [hc₀ x (hall c hc), ↓reduceIte]
    exact tInd_le_one _
  · rw [lcl_tInd_false hall]
    split_ifs <;> norm_num

theorem lcl_listInd_le_prod_chi (h : ℕ) (b : ℕ → ℤ) (L : Finset (ℕ × PathSpec)) (T : Finset ℕ)
    (x : ℤ) : listInd h b L x ≤ ∏ q ∈ T, lclChi h b L q x := by
  rw [listInd_eq_ite]
  split_ifs with hall
  · refine le_of_eq (Finset.prod_eq_one fun q _ => ?_).symm
    unfold lclChi tInd
    simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    exact fun c hc => lclCond_of_qual h b c q (hall c hc)
  · exact Finset.prod_nonneg fun q _ => tInd_nonneg _

/-- OAI Lemma 13.6, (13.5), for a line with an attached list:
`E[kerMaj · I_L] ≤ (2A)^{nJ} ∏_{p ∈ tupSupp} 1/p`, the product over the distinct primes of the
line labels and of the list. -/
theorem lcl_majorant {h : ℕ} {B : ℝ} {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J)
    {n k Lmax : ℕ} (e : Fin n → D) (b : ℕ → ℤ) {L : Finset (ℕ × PathSpec)}
    (hL : L ⊆ entrySet h B n Lmax D) :
    resAvg B (fun x => kerMaj B n (extLab e) b x * listInd h b L x) ≤
      (2 * oaiA) ^ (n * J) * ∏ p ∈ tupSupp (listTuple n k Lmax (extLab e) L), (p : ℝ)⁻¹ := by
  have hlab0 : ∀ i < n, extLab e i ≠ 0 := by
    intro i hi
    rw [extLab_of_lt e hi]
    exact (hD _ (e ⟨i, hi⟩).2).1.ne_zero
  have hS : ∀ i < n, (extLab e i).primeFactors ⊆ bandSet B := by
    intro i hi
    rw [extLab_of_lt e hi]
    exact (hD _ (e ⟨i, hi⟩).2).2.1
  have hT : lclListPrimes L ⊆ bandSet B := by
    intro q hq
    obtain ⟨c, hc, hqc⟩ := Finset.mem_biUnion.1 hq
    have hV := (mem_entrySet.1 (hL hc)).2.2.1
    rw [PathSpec.supp_eq] at hqc
    rcases Finset.mem_insert.1 hqc with rfl | hq'
    · exact hV.2.2.2.2.1
    · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.1 hq'
      exact (hD _ (hV.2.2.1 i (Finset.mem_range.1 hi))).2.1 hqi
  have h1 := resAvg_kerMaj_mul_le B hlab0 hS b hT (lclChi h b L)
    (fun q _ x => tInd_nonneg _) (fun q _ x => tInd_le_one _)
    (fun q _ x => lclChi_periodic h b L q x) (fun q hq => lclChi_le_dvd h b hq)
  have h0 : resAvg B (fun x => kerMaj B n (extLab e) b x * listInd h b L x) ≤
      resAvg B (fun x => kerMaj B n (extLab e) b x * ∏ q ∈ lclListPrimes L, lclChi h b L q x) :=
    resAvg_mono B fun x => mul_le_mul_of_nonneg_left
      (lcl_listInd_le_prod_chi h b L _ x) (kerMaj_nonneg B n _ b x)
  refine h0.trans (h1.trans ?_)
  set U := lineSupp n (extLab e)
  set T := lclListPrimes L
  set m : ℕ → ℕ := fun p => (occ n (extLab e) p).card
  have hsplit : ∏ p ∈ U ∪ T, oaiA ^ m p * ((m p : ℝ) + 1) / p =
      (∏ p ∈ U ∪ T, oaiA ^ m p * ((m p : ℝ) + 1)) * ∏ p ∈ U ∪ T, (p : ℝ)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [div_eq_mul_inv]
  have hzero : ∀ p ∈ U ∪ T, p ∉ U → m p = 0 := by
    intro p hp hpU
    have hpT : p ∈ T := by
      rcases Finset.mem_union.1 hp with h' | h'
      · exact absurd h' hpU
      · exact h'
    have hpr := bandSet_prime (hT hpT)
    simp only [m, Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun i hi => hpU ?_
    obtain ⟨hi, hpi⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_biUnion.2 ⟨i, hi, Nat.mem_primeFactors.2
      ⟨hpr, hpi, hlab0 i (Finset.mem_range.1 hi)⟩⟩
  have hsum : ∑ p ∈ U ∪ T, m p ≤ n * J := by
    rw [← Finset.sum_subset Finset.subset_union_left hzero]
    simp only [m, U]
    rw [sum_card_occ n (extLab e) hlab0]
    calc ∑ i ∈ Finset.range n, (extLab e i).primeFactors.card ≤ ∑ _i ∈ Finset.range n, J := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [extLab_of_lt e (Finset.mem_range.1 hi)]
          exact (hD _ (e ⟨i, Finset.mem_range.1 hi⟩).2).2.2
      _ = n * J := by simp
  have hA : (1 : ℝ) ≤ 2 * oaiA := by linarith [one_le_oaiA]
  have hsub := lcl_tupSupp_subset (k := k) e hL
  have hprod : ∏ p ∈ U ∪ T, (p : ℝ)⁻¹ ≤
      ∏ p ∈ tupSupp (listTuple n k Lmax (extLab e) L), (p : ℝ)⁻¹ := by
    rw [← Finset.prod_sdiff hsub]
    have h2 : ∏ p ∈ (U ∪ T) \ tupSupp (listTuple n k Lmax (extLab e) L), (p : ℝ)⁻¹ ≤ 1 :=
      Finset.prod_le_one₀ (fun p _ => by positivity) fun p _ => Nat.cast_inv_le_one p
    have h3 : 0 ≤ ∏ p ∈ tupSupp (listTuple n k Lmax (extLab e) L), (p : ℝ)⁻¹ :=
      Finset.prod_nonneg fun p _ => by positivity
    nlinarith
  rw [hsplit]
  exact mul_le_mul ((prod_occ_le _ m).trans (pow_le_pow_right₀ hA hsum)) hprod
    (Finset.prod_nonneg fun p _ => by positivity) (by positivity)

/-! ### Injectivity of the encoding -/

theorem lcl_spec_ext {σ τ : PathSpec} (hm : σ.m = τ.m) (hs : ∀ t, σ.sgn t = τ.sgn t)
    (hl : ∀ t, σ.lab t = τ.lab t) (hp : σ.p = τ.p) (hi0 : σ.i0 = τ.i0) : σ = τ := by
  cases σ; cases τ
  simp only [PathSpec.mk.injEq]
  exact ⟨hm, funext hs, funext hl, hp, hi0⟩

/-- A list is determined by its size and its enumerated entries. -/
theorem lcl_eq_of_entAt {L L' : Finset (ℕ × PathSpec)} (hc : L.card = L'.card)
    (he : ∀ i < L.card, entAt L i = entAt L' i) : L = L' := by
  ext c
  constructor
  · intro hcL
    obtain ⟨i, hi, rfl⟩ := exists_entAt hcL
    rw [he i hi]
    exact entAt_mem (by omega)
  · intro hcL
    obtain ⟨i, hi, rfl⟩ := exists_entAt hcL
    rw [← he i (by omega)]
    exact entAt_mem (by omega)

/-- The encoding `(ε, e, L) ↦ (listStruct ε L, listTuple e L)` is injective on lists of at most
`k` normalized entries. -/
theorem lcl_inj {h : ℕ} {B : ℝ} {n k Lmax : ℕ} {D : Finset ℕ} {ε ε' : Fin n → Bool}
    {e e' : Fin n → D} {L L' : Finset (ℕ × PathSpec)} (hL : L ⊆ entrySet h B n Lmax D)
    (hL' : L' ⊆ entrySet h B n Lmax D) (hk : L.card ≤ k)
    (hst : listStruct k Lmax ε L = listStruct k Lmax ε' L')
    (htup : listTuple n k Lmax (extLab e) L = listTuple n k Lmax (extLab e') L') :
    ε = ε' ∧ e = e' ∧ L = L' := by
  have hε : ε = ε' := congrArg Prod.fst hst
  have he : e = e' := by
    funext s
    apply Subtype.ext
    have := congrFun htup (lineSlot n k Lmax s)
    rwa [listTuple_lineSlot, listTuple_lineSlot, extLab_of_lt e s.2, extLab_of_lt e' s.2]
      at this
  have hc : L.card = L'.card := congrArg (fun st => st.2.1) hst
  refine ⟨hε, he, lcl_eq_of_entAt hc fun i hi => ?_⟩
  have hik : i < k := by omega
  have hsti := congrFun (congrArg (fun st => st.2.2) hst) ⟨i, hik⟩
  simp only [listStruct, Prod.mk.injEq] at hsti
  obtain ⟨h1, hm, hsg, hi0⟩ := hsti
  have hmem := entAt_mem hi
  have hmem' := entAt_mem (show i < L'.card by omega)
  obtain ⟨-, hN, hV, -⟩ := mem_entrySet.1 (hL hmem)
  obtain ⟨-, hN', hV', -⟩ := mem_entrySet.1 (hL' hmem')
  have hp : (entAt L i).2.p = (entAt L' i).2.p := by
    have := congrFun htup (specSlot n k Lmax ⟨i, hik⟩ (Fin.last Lmax))
    rwa [listTuple_primeSlot, listTuple_primeSlot] at this
  have hlab : ∀ t < (entAt L i).2.m, (entAt L i).2.lab t = (entAt L' i).2.lab t := by
    intro t ht
    have htL : t < Lmax := lt_of_lt_of_le ht hV.2.1
    have := congrFun htup (specSlot n k Lmax ⟨i, hik⟩ ⟨t, by omega⟩)
    rw [listTuple_specSlot _ _ _ t htL, listTuple_specSlot _ _ _ t htL] at this
    have ht' : t < (entAt L' i).2.m := by omega
    simpa [ht, ht'] using this
  refine Prod.ext h1 (lcl_spec_ext hm (fun t => ?_) (fun t => ?_) hp hi0)
  · by_cases ht : t < Lmax
    · exact congrFun hsg ⟨t, ht⟩
    · rw [(hN t (by have := hV.2.1; omega)).1, (hN' t (by have := hV'.2.1; omega)).1]
  · by_cases ht : t < (entAt L i).2.m
    · exact hlab t ht
    · rw [(hN t (by omega)).2, (hN' t (by omega)).2]

/-! ### The finite set of structures -/

/-- A finite set containing all structures of lines with at most `k` entries. -/
def lclStructs (n k Lmax : ℕ) : Finset (ListStruct n k Lmax) :=
  (Finset.univ : Finset (Fin n → Bool)) ×ˢ (Finset.range (k + 1) ×ˢ
    Fintype.piFinset fun _ : Fin k => Finset.range (n + 1) ×ˢ (Finset.range (Lmax + 1) ×ˢ
      ((Finset.univ : Finset (Fin Lmax → Bool)) ×ˢ Finset.range (Lmax + 1))))

theorem lcl_listStruct_mem {h : ℕ} {B : ℝ} {n k Lmax : ℕ} {D : Finset ℕ} (ε : Fin n → Bool)
    {L : Finset (ℕ × PathSpec)} (hL : L ⊆ entrySet h B n Lmax D) (hk : L.card ≤ k) :
    listStruct k Lmax ε L ∈ lclStructs n k Lmax := by
  simp only [lclStructs, listStruct, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range, Fintype.mem_piFinset]
  refine ⟨by omega, fun i => ?_⟩
  rcases lcl_entAt_cases L i with hmem | hpad
  · obtain ⟨h1, -, hV, -⟩ := mem_entrySet.1 (hL hmem)
    have h2 := hV.2.1
    have h3 := hV.2.2.2.2.2.2.1
    exact ⟨by omega, by omega, by omega⟩
  · rw [hpad]; simp [padEntry]

theorem lcl_card_structs (n k Lmax : ℕ) :
    (lclStructs n k Lmax).card =
      2 ^ n * ((k + 1) * ((n + 1) * ((Lmax + 1) * (2 ^ Lmax * (Lmax + 1)))) ^ k) := by
  simp [lclStructs, Finset.card_product, Fintype.card_piFinset, Finset.prod_const]

theorem lcl_card_bound_aux (n k Lmax Y : ℕ) (h2 : 2 ≤ Y) (hn : n + 1 ≤ Y) (hL : Lmax + 1 ≤ Y)
    (hk : k + 1 ≤ Y) :
    2 ^ n * ((k + 1) * ((n + 1) * ((Lmax + 1) * (2 ^ Lmax * (Lmax + 1)))) ^ k) ≤
      Y ^ (n + 1 + k * (Lmax + 3)) := by
  calc 2 ^ n * ((k + 1) * ((n + 1) * ((Lmax + 1) * (2 ^ Lmax * (Lmax + 1)))) ^ k)
      ≤ Y ^ n * (Y * (Y * (Y * (Y ^ Lmax * Y))) ^ k) := by
        gcongr
    _ = Y ^ (n + 1 + k * (Lmax + 3)) := by ring

theorem lcl_card_structs_le (n k Lmax : ℕ) :
    (lclStructs n k Lmax).card ≤ (n + Lmax + k + 2) ^ (n + 1 + k * (Lmax + 3)) := by
  rw [lcl_card_structs]
  exact lcl_card_bound_aux n k Lmax _ (by omega) (by omega) (by omega) (by omega)

/-! ### The class bound for a fixed `B` -/

/-- The encoded sum of OAI Lemma 13.7 for one structure:
`∑_{(r,s,f)} 1[some description holds] ∏_j 1/f(j) ≤ (NJ+1)^{1+JN} D_max max(1,v)^{NJ} β^K`. -/
theorem lcl_enc_le {B : ℝ} (hB : 1 ≤ B) {M : ℝ} (hM : 0 ≤ M)
    (hv : 0 < ∑ q ∈ bandSet B, (q : ℝ)⁻¹) (N J K : ℕ) {ι : ℕ → Type*}
    (Δ : (r : ℕ) → (Fin N → Finset (Fin r)) → Finset (ι r))
    (tests : (r : ℕ) → (Fin N → Finset (Fin r)) → ι r → ℕ → OAITest r)
    (htri : ∀ r s, ∀ δ ∈ Δ r s, OAITest.Triangular (tests r s δ) K B M)
    (Dmax : ℕ) (hΔ : ∀ r s, (Δ r s).card ≤ Dmax) :
    ∑ x ∈ encSpace B N J,
        tInd (∃ δ ∈ Δ x.1 x.2.1, ∀ j < K, (tests x.1 x.2.1 δ j).Holds x.2.2) *
          ∏ j, (x.2.2 j : ℝ)⁻¹ ≤
      (((N * J : ℕ) : ℝ) + 1) ^ (1 + J * N) * Dmax *
        (max 1 (∑ q ∈ bandSet B, (q : ℝ)⁻¹)) ^ (N * J) * ((M + 2 + B) / oaiP0 B) ^ K := by
  set v := ∑ q ∈ bandSet B, (q : ℝ)⁻¹
  set β := (M + 2 + B) / oaiP0 B
  have hβ : 0 ≤ β := div_nonneg (by linarith) (Real.exp_pos _).le
  have hV1 : (1 : ℝ) ≤ max 1 v := le_max_left _ _
  rw [sum_encSpace_eq]
  have hinner : ∀ r ∈ Finset.range (N * J + 1), ∀ s ∈ shapes (N := N) r J,
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B),
        tInd (∃ δ ∈ Δ r s, ∀ j < K, (tests r s δ j).Holds f) * ∏ j, (f j : ℝ)⁻¹ ≤
        Dmax * ((max 1 v) ^ (N * J) * β ^ K) := by
    intro r hr s _
    have hrn : r ≤ N * J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    have := sum_exists_tests_le hB hM hv K (Δ r s) (tests r s) (htri r s)
    have hcomm : ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B),
        tInd (∃ δ ∈ Δ r s, ∀ j < K, (tests r s δ j).Holds f) * ∏ j, (f j : ℝ)⁻¹ =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B), (∏ i, (f i : ℝ)⁻¹) *
          tInd (∃ δ ∈ Δ r s, ∀ j < K, (tests r s δ j).Holds f) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [mul_comm]
    rw [hcomm]
    refine this.trans ?_
    have hvV : v ^ (r - K) ≤ (max 1 v) ^ (N * J) := by
      calc v ^ (r - K) ≤ (max 1 v) ^ (r - K) :=
            pow_le_pow_left₀ hv.le (le_max_right _ _) _
        _ ≤ (max 1 v) ^ (N * J) := pow_le_pow_right₀ hV1 (by omega)
    have hD' : ((Δ r s).card : ℝ) ≤ Dmax := by exact_mod_cast hΔ r s
    exact mul_le_mul hD' (mul_le_mul_of_nonneg_right hvV (pow_nonneg hβ _))
      (mul_nonneg (pow_nonneg hv.le _) (pow_nonneg hβ _)) (Nat.cast_nonneg _)
  calc ∑ r ∈ Finset.range (N * J + 1), ∑ s ∈ shapes (N := N) r J,
        ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B),
          tInd (∃ δ ∈ Δ r s, ∀ j < K, (tests r s δ j).Holds f) * ∏ j, (f j : ℝ)⁻¹
      ≤ ∑ r ∈ Finset.range (N * J + 1), ∑ _s ∈ shapes (N := N) r J,
          (Dmax : ℝ) * ((max 1 v) ^ (N * J) * β ^ K) :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => hinner r hr s hs
    _ ≤ ∑ _r ∈ Finset.range (N * J + 1), (((N * J : ℕ) : ℝ) + 1) ^ (J * N) *
          ((Dmax : ℝ) * ((max 1 v) ^ (N * J) * β ^ K)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hrn : r ≤ N * J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
        have hc := card_shapes_le (N := N) r J
        have hc' : ((shapes (N := N) r J).card : ℝ) ≤ (((N * J : ℕ) : ℝ) + 1) ^ (J * N) := by
          refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ _)
          have : (r : ℝ) ≤ ((N * J : ℕ) : ℝ) := by exact_mod_cast hrn
          linarith
        exact mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = (((N * J : ℕ) : ℝ) + 1) ^ (1 + J * N) * Dmax * (max 1 v) ^ (N * J) * β ^ K := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_add, pow_one]
        push_cast
        ring

/-- OAI Lemma 13.7 for lines with attached lists, for a fixed `B`: if every member of a class
of lines with lists of at most `k` entries supplies a triangular family of `K` tests on the
encoded prime values of its label tuple, chosen from at most `D_max` descriptions per structure,
then the class sum is at most `|S| (2A)^{nJ} (NJ+1)^{1+JN} D_max max(1,v)^{NJ} β^K`. -/
theorem lcl_sum_le {B : ℝ} (hB : 1 ≤ B) {M : ℝ} (hM : 0 ≤ M)
    (hv : 0 < ∑ q ∈ bandSet B, (q : ℝ)⁻¹) (h : ℕ) {D : Finset ℕ} {J : ℕ}
    (hD : LabelsOK B D J) (hJ : 1 ≤ J) (n k Lmax : ℕ)
    (Cls : (Fin n → Bool) → (Fin n → D) → Finset (ℕ × PathSpec) → Prop) (K : ℕ)
    {ι : ℕ → Type*}
    (Δ : ListStruct n k Lmax → (r : ℕ) → (Fin (n + k * (Lmax + 1)) → Finset (Fin r)) →
      Finset (ι r))
    (tests : ListStruct n k Lmax → (r : ℕ) → (Fin (n + k * (Lmax + 1)) → Finset (Fin r)) →
      ι r → ℕ → OAITest r)
    (htri : ∀ st r s, ∀ δ ∈ Δ st r s, OAITest.Triangular (tests st r s δ) K B M)
    (Dmax : ℕ) (hΔ : ∀ st r s, (Δ st r s).card ≤ Dmax)
    (hcls : ∀ ε e L, L ⊆ entrySet h B n Lmax D → L.card ≤ k → Cls ε e L →
      ∃ δ ∈ Δ (listStruct k Lmax ε L) (tupR (listTuple n k Lmax (extLab e) L))
          (tupShape (listTuple n k Lmax (extLab e) L)),
        ∀ j < K, (tests (listStruct k Lmax ε L) (tupR (listTuple n k Lmax (extLab e) L))
          (tupShape (listTuple n k Lmax (extLab e) L)) δ j).Holds
          (tupF (listTuple n k Lmax (extLab e) L))) :
    ∑ ε : Fin n → Bool, ∑ e : Fin n → D,
      ∑ L ∈ (entrySet h B n Lmax D).powerset.filter (fun L => L.card ≤ k),
        tInd (Cls ε e L) * resAvg B (fun x =>
          kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
            listInd h (pathOff h (extSgn ε) (extLab e)) L x) ≤
      ((lclStructs n k Lmax).card : ℝ) * ((2 * oaiA) ^ (n * J) *
        ((((n + k * (Lmax + 1)) * J : ℕ) : ℝ) + 1) ^ (1 + J * (n + k * (Lmax + 1))) * Dmax *
        (max 1 (∑ q ∈ bandSet B, (q : ℝ)⁻¹)) ^ ((n + k * (Lmax + 1)) * J) *
        ((M + 2 + B) / oaiP0 B) ^ K) := by
  have hA : (0 : ℝ) ≤ 2 * oaiA := by linarith [one_le_oaiA]
  -- the weight of a structure on encodings
  set Φ : ListStruct n k Lmax →
      ((r : ℕ) × ((Fin (n + k * (Lmax + 1)) → Finset (Fin r)) × (Fin r → ℕ))) → ℝ :=
    fun st x => tInd (∃ δ ∈ Δ st x.1 x.2.1, ∀ j < K, (tests st x.1 x.2.1 δ j).Holds x.2.2)
    with hΦ
  set G : ListStruct n k Lmax × (Fin (n + k * (Lmax + 1)) → ℕ) → ℝ :=
    fun z => Φ z.1 (enc z.2) * ∏ p ∈ tupSupp z.2, (p : ℝ)⁻¹ with hG
  have hG0 : ∀ z, 0 ≤ G z := fun z =>
    mul_nonneg (tInd_nonneg _) (Finset.prod_nonneg fun p _ => by positivity)
  set Lists := (entrySet h B n Lmax D).powerset.filter (fun L => L.card ≤ k) with hLists
  have hmemL : ∀ L ∈ Lists, L ⊆ entrySet h B n Lmax D ∧ L.card ≤ k := by
    intro L hL
    rwa [hLists, Finset.mem_filter, Finset.mem_powerset] at hL
  set f : (Fin n → Bool) × ((Fin n → D) × Finset (ℕ × PathSpec)) →
      ListStruct n k Lmax × (Fin (n + k * (Lmax + 1)) → ℕ) :=
    fun y => (listStruct k Lmax y.1 y.2.2, listTuple n k Lmax (extLab y.2.1) y.2.2) with hf
  set Dom := (Finset.univ : Finset (Fin n → Bool)) ×ˢ
    ((Finset.univ : Finset (Fin n → D)) ×ˢ Lists) with hDom
  set T := ((Finset.univ : Finset (Fin n → D)) ×ˢ Lists).image
    (fun y => listTuple n k Lmax (extLab y.1) y.2) with hT
  -- step 1: the majorant and the class indicator
  have hstep1 : ∀ ε e, ∀ L ∈ Lists, tInd (Cls ε e L) * resAvg B (fun x =>
      kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
        listInd h (pathOff h (extSgn ε) (extLab e)) L x) ≤
      (2 * oaiA) ^ (n * J) * G (f (ε, (e, L))) := by
    intro ε e L hL
    obtain ⟨hL1, hL2⟩ := hmemL L hL
    have hmaj := lcl_majorant (k := k) hD e (pathOff h (extSgn ε) (extLab e)) hL1
    by_cases hc : Cls ε e L
    · have h1 : tInd (Cls ε e L) = 1 := lcl_tInd_true hc
      have h2 : Φ (listStruct k Lmax ε L) (enc (listTuple n k Lmax (extLab e) L)) = 1 := by
        simp only [hΦ, enc]
        exact lcl_tInd_true (hcls ε e L hL1 hL2 hc)
      simp only [hG, hf]
      rw [h1, h2, one_mul, one_mul]
      exact hmaj
    · have h1 : tInd (Cls ε e L) = 0 := lcl_tInd_false hc
      rw [h1, zero_mul]
      exact mul_nonneg (pow_nonneg hA _) (hG0 _)
  -- step 2: regroup by structure and tuple
  have hinj : Set.InjOn f (Dom : Set _) := by
    rintro ⟨ε, e, L⟩ hy ⟨ε', e', L'⟩ hy' hyy
    simp only [hDom, Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ,
      true_and, Finset.mem_coe] at hy hy'
    obtain ⟨hL1, hL2⟩ := hmemL L hy
    obtain ⟨hL1', -⟩ := hmemL L' hy'
    simp only [hf, Prod.mk.injEq] at hyy
    obtain ⟨rfl, rfl, rfl⟩ := lcl_inj hL1 hL1' hL2 hyy.1 hyy.2
    rfl
  have himg : Dom.image f ⊆ lclStructs n k Lmax ×ˢ T := by
    intro z hz
    obtain ⟨⟨ε, e, L⟩, hy, rfl⟩ := Finset.mem_image.1 hz
    simp only [hDom, Finset.mem_product, Finset.mem_univ, true_and] at hy
    obtain ⟨hL1, hL2⟩ := hmemL L hy
    refine Finset.mem_product.2 ⟨lcl_listStruct_mem ε hL1 hL2, ?_⟩
    exact Finset.mem_image.2 ⟨(e, L), Finset.mem_product.2 ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have hstep2 : ∑ y ∈ Dom, G (f y) ≤ ∑ st ∈ lclStructs n k Lmax, ∑ t ∈ T, G (st, t) := by
    calc ∑ y ∈ Dom, G (f y) = ∑ z ∈ Dom.image f, G z := (Finset.sum_image hinj).symm
      _ ≤ ∑ z ∈ lclStructs n k Lmax ×ˢ T, G z :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun z _ _ => hG0 z
      _ = ∑ st ∈ lclStructs n k Lmax, ∑ t ∈ T, G (st, t) := Finset.sum_product _ _ _
  -- step 3: the encoded sum for one structure
  have hE : ∀ t ∈ T, ∀ s, Squarefree (t s) ∧ (t s).primeFactors ⊆ bandSet B ∧
      (t s).primeFactors.card ≤ J := by
    intro t ht s
    obtain ⟨⟨e, L⟩, hy, rfl⟩ := Finset.mem_image.1 ht
    have hL := (hmemL L (Finset.mem_product.1 hy).2).1
    exact lcl_slot_good hD hJ e hL s
  have hstep3 : ∀ st, ∑ t ∈ T, G (st, t) ≤
      ((((n + k * (Lmax + 1)) * J : ℕ) : ℝ) + 1) ^ (1 + J * (n + k * (Lmax + 1))) * Dmax *
        (max 1 (∑ q ∈ bandSet B, (q : ℝ)⁻¹)) ^ ((n + k * (Lmax + 1)) * J) *
        ((M + 2 + B) / oaiP0 B) ^ K := by
    intro st
    have h1 := sum_tuple_enc_le B J T hE (Φ st) (fun x => tInd_nonneg _)
    have h2 := lcl_enc_le hB hM hv (n + k * (Lmax + 1)) J K (Δ st) (tests st) (htri st) Dmax
      (hΔ st)
    exact h1.trans h2
  -- assembly
  have hsumeq : ∀ g : (Fin n → Bool) × ((Fin n → D) × Finset (ℕ × PathSpec)) → ℝ,
      ∑ ε : Fin n → Bool, ∑ e : Fin n → D, ∑ L ∈ Lists, g (ε, (e, L)) = ∑ y ∈ Dom, g y := by
    intro g
    rw [hDom, Finset.sum_product]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Finset.sum_product]
  calc ∑ ε : Fin n → Bool, ∑ e : Fin n → D, ∑ L ∈ Lists,
        tInd (Cls ε e L) * resAvg B (fun x =>
          kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
            listInd h (pathOff h (extSgn ε) (extLab e)) L x)
      ≤ ∑ ε : Fin n → Bool, ∑ e : Fin n → D, ∑ L ∈ Lists,
          (2 * oaiA) ^ (n * J) * G (f (ε, (e, L))) :=
        Finset.sum_le_sum fun ε _ => Finset.sum_le_sum fun e _ =>
          Finset.sum_le_sum fun L hL => hstep1 ε e L hL
    _ = (2 * oaiA) ^ (n * J) * ∑ y ∈ Dom, G (f y) := by
        rw [hsumeq (fun y => (2 * oaiA) ^ (n * J) * G (f y)), Finset.mul_sum]
    _ ≤ (2 * oaiA) ^ (n * J) * ∑ _st ∈ lclStructs n k Lmax,
          ((((n + k * (Lmax + 1)) * J : ℕ) : ℝ) + 1) ^ (1 + J * (n + k * (Lmax + 1))) * Dmax *
            (max 1 (∑ q ∈ bandSet B, (q : ℝ)⁻¹)) ^ ((n + k * (Lmax + 1)) * J) *
            ((M + 2 + B) / oaiP0 B) ^ K := by
        refine mul_le_mul_of_nonneg_left (hstep2.trans ?_) (pow_nonneg hA _)
        exact Finset.sum_le_sum fun st _ => hstep3 st
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ### Numerics -/

/-- Eventually `k (L + 1) ≤ B` for all `k ≤ 2t₀`, since `4ε < ρ`. -/
theorem lcl_ev_slots : ∀ᶠ B : ℝ in atTop, ∀ k : ℕ, k ≤ 2 * oaiT0 B →
    ((k * (oaiSpecLen B + 1) : ℕ) : ℝ) ≤ B := by
  have hexp : 0 < oaiRho - 4 * oaiEps := by unfold oaiRho oaiEps; norm_num
  filter_upwards [(tendsto_rpow_atTop hexp).eventually_ge_atTop 8,
    eventually_ge_atTop (1 : ℝ)] with B hB8 hB1
  intro k hk
  have hB0 : 0 < B := by linarith
  have ha1 : 1 ≤ B ^ (4 * oaiEps) := Real.one_le_rpow hB1 (by unfold oaiEps; norm_num)
  have hc1 : 1 ≤ B ^ (1 - oaiRho) := Real.one_le_rpow hB1 (by unfold oaiRho; norm_num)
  have hkR : (k : ℝ) ≤ 4 * B ^ (4 * oaiEps) := by
    have h1 : (k : ℝ) ≤ 2 * (oaiT0 B : ℝ) := by exact_mod_cast hk
    have h2 : (oaiT0 B : ℝ) < B ^ (4 * oaiEps) + 1 := by
      unfold oaiT0; exact Nat.ceil_lt_add_one (Real.rpow_nonneg hB0.le _)
    linarith
  have hLR : ((oaiSpecLen B : ℕ) : ℝ) + 1 ≤ 2 * B ^ (1 - oaiRho) := by
    have := Nat.floor_le (Real.rpow_nonneg hB0.le (1 - oaiRho))
    unfold oaiSpecLen; linarith
  have hprod : B ^ (4 * oaiEps) * B ^ (1 - oaiRho) * B ^ (oaiRho - 4 * oaiEps) = B := by
    rw [← Real.rpow_add hB0, ← Real.rpow_add hB0,
      show 4 * oaiEps + (1 - oaiRho) + (oaiRho - 4 * oaiEps) = 1 by ring, Real.rpow_one]
  push_cast
  calc (k : ℝ) * ((oaiSpecLen B : ℝ) + 1) ≤ (4 * B ^ (4 * oaiEps)) * (2 * B ^ (1 - oaiRho)) :=
        mul_le_mul hkR hLR (by positivity) (by positivity)
    _ = 8 * (B ^ (4 * oaiEps) * B ^ (1 - oaiRho)) := by ring
    _ ≤ B ^ (oaiRho - 4 * oaiEps) * (B ^ (4 * oaiEps) * B ^ (1 - oaiRho)) :=
        mul_le_mul_of_nonneg_right hB8 (by positivity)
    _ = B ^ (4 * oaiEps) * B ^ (1 - oaiRho) * B ^ (oaiRho - 4 * oaiEps) := by ring
    _ = B := hprod

/-- The number of structures: `|S| ≤ exp(36 B log² B)`. -/
theorem lcl_card_structs_real {B : ℝ} {n k Lmax : ℕ} (hB : 1 ≤ B) (hL : 1 ≤ Real.log B)
    (hn : (n : ℝ) ≤ 2 * B) (hLmax : (Lmax : ℝ) ≤ B) (hkL : ((k * (Lmax + 1) : ℕ) : ℝ) ≤ B) :
    ((lclStructs n k Lmax).card : ℝ) ≤ Real.exp (36 * B * Real.log B ^ 2) := by
  have hB0 : 0 < B := by linarith
  have hcard : ((lclStructs n k Lmax).card : ℝ) ≤
      ((n + Lmax + k + 2 : ℕ) : ℝ) ^ (n + 1 + k * (Lmax + 3)) := by
    exact_mod_cast lcl_card_structs_le n k Lmax
  have hk : (k : ℝ) ≤ B := by
    have : k ≤ k * (Lmax + 1) := Nat.le_mul_of_pos_right k (by omega)
    have : (k : ℝ) ≤ ((k * (Lmax + 1) : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hY : ((n + Lmax + k + 2 : ℕ) : ℝ) ≤ 6 * B := by push_cast; linarith
  have hE : ((n + 1 + k * (Lmax + 3) : ℕ) : ℝ) ≤ 6 * B := by
    have h1 : k * (Lmax + 3) ≤ 3 * (k * (Lmax + 1)) := by nlinarith
    have h2 : ((k * (Lmax + 3) : ℕ) : ℝ) ≤ 3 * ((k * (Lmax + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2 ⊢
    push_cast at hkL
    linarith
  have hlog6 : Real.log (6 * B) ≤ 6 * Real.log B := by
    rw [Real.log_mul (by norm_num) hB0.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have hlog0 : 0 ≤ Real.log (6 * B) := Real.log_nonneg (by linarith)
  calc ((lclStructs n k Lmax).card : ℝ)
      ≤ ((n + Lmax + k + 2 : ℕ) : ℝ) ^ (n + 1 + k * (Lmax + 3)) := hcard
    _ ≤ (6 * B) ^ (n + 1 + k * (Lmax + 3)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hY _
    _ = Real.exp (((n + 1 + k * (Lmax + 3) : ℕ) : ℝ) * Real.log (6 * B)) :=
        classNum_pow_eq_exp_mul_log (by linarith) _
    _ ≤ Real.exp (36 * B * Real.log B ^ 2) := by
        apply Real.exp_le_exp.2
        calc ((n + 1 + k * (Lmax + 3) : ℕ) : ℝ) * Real.log (6 * B)
            ≤ (6 * B) * (6 * Real.log B) := mul_le_mul hE hlog6 hlog0 (by linarith)
          _ = 36 * B * Real.log B := by ring
          _ ≤ 36 * B * Real.log B ^ 2 := by
              have : Real.log B ≤ Real.log B ^ 2 := by nlinarith
              have : 0 ≤ 36 * B := by linarith
              nlinarith

/-- The description count: `⌈C_x⌉ |S| D_max ≤ exp((C + 38) B log² B)`. -/
theorem lcl_dmax_le {B C Cx : ℝ} {S Dmax : ℕ} (hB : 1 ≤ B) (hL : 1 ≤ Real.log B)
    (hCx0 : 0 ≤ Cx) (hCx : Cx ≤ Real.exp B)
    (hS : (S : ℝ) ≤ Real.exp (36 * B * Real.log B ^ 2))
    (hD : (Dmax : ℝ) ≤ Real.exp (C * B * Real.log B ^ 2)) :
    ((⌈Cx⌉₊ * S * Dmax : ℕ) : ℝ) ≤ Real.exp ((C + 38) * B * Real.log B ^ 2) := by
  have he2 : (2 : ℝ) ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  have hceil : (⌈Cx⌉₊ : ℝ) ≤ Real.exp (2 * B * Real.log B ^ 2) := by
    have h1 : (⌈Cx⌉₊ : ℝ) < Cx + 1 := Nat.ceil_lt_add_one hCx0
    have h2 : Cx + 1 ≤ Real.exp B * Real.exp B := by nlinarith [hCx]
    have h3 : Real.exp B * Real.exp B ≤ Real.exp (2 * B * Real.log B ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have : 1 ≤ Real.log B ^ 2 := by nlinarith
      nlinarith
    linarith
  push_cast
  calc (⌈Cx⌉₊ : ℝ) * S * Dmax ≤ Real.exp (2 * B * Real.log B ^ 2) *
        Real.exp (36 * B * Real.log B ^ 2) * Real.exp (C * B * Real.log B ^ 2) := by
        apply mul_le_mul (mul_le_mul hceil hS (Nat.cast_nonneg _) (Real.exp_pos _).le) hD
          (Nat.cast_nonneg _) (by positivity)
    _ = Real.exp ((C + 38) * B * Real.log B ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- Comparison with the bound of `class_bound_small`. -/
theorem lcl_combine {Cx a X1 X2 X3 : ℝ} {n N J S Dmax : ℕ} (ha : 1 ≤ a) (hX1 : 0 ≤ X1)
    (hX2 : 0 ≤ X2) (hX3 : 0 ≤ X3) (hnN : n ≤ N) :
    Cx * ((S : ℝ) * (a ^ (n * J) * X1 * Dmax * X2 * X3)) ≤
      2 ^ N * (a ^ (N * J) * X1 * ((⌈Cx⌉₊ * S * Dmax : ℕ) : ℝ) * X2 * X3) := by
  have hP : 0 ≤ X1 * X2 * X3 * (S : ℝ) * Dmax := by positivity
  have hpow : a ^ (n * J) ≤ a ^ (N * J) := pow_le_pow_right₀ ha (Nat.mul_le_mul_right _ hnN)
  have hceil : Cx ≤ (⌈Cx⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hcoef : Cx * a ^ (n * J) ≤ 2 ^ N * (a ^ (N * J) * ⌈Cx⌉₊) := by
    have h1 : Cx * a ^ (n * J) ≤ ⌈Cx⌉₊ * a ^ (N * J) :=
      mul_le_mul hceil hpow (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    have h3 : 0 ≤ (⌈Cx⌉₊ : ℝ) * a ^ (N * J) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    nlinarith
  calc Cx * ((S : ℝ) * (a ^ (n * J) * X1 * Dmax * X2 * X3))
      = (Cx * a ^ (n * J)) * (X1 * X2 * X3 * (S : ℝ) * Dmax) := by ring
    _ ≤ (2 ^ N * (a ^ (N * J) * ⌈Cx⌉₊)) * (X1 * X2 * X3 * (S : ℝ) * Dmax) :=
        mul_le_mul_of_nonneg_right hcoef hP
    _ = _ := by push_cast; ring

/-! ### The final form -/

/-- OAI Proposition 15.3, proof, with OAI Lemmas 13.6 and 13.7: classes of closed lines with
attached lists of at most `k ≤ 2t₀` jointly qualifying specifications, each member supplying
`K ≥ B^{2ε}` triangular tests from at most `exp(C B log² B)` descriptions, have total absolute
contribution, weighted by any factor `0 ≤ C_x ≤ e^B`, at most `exp(−B^{1+ε/2})`. -/
theorem list_class_small (h : ℕ) (τ C₀ C : ℝ) (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) :
    ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      ∀ (k : ℕ) (Cx : ℝ), k ≤ 2 * oaiT0 B → 0 ≤ Cx → Cx ≤ Real.exp B →
      ∀ (Cls : (Fin (oaiEll B) → Bool) → (Fin (oaiEll B) → D) → Finset (ℕ × PathSpec) → Prop)
        (K : ℕ) (M : ℝ) {ι : ℕ → Type}
        (Δ : ListStruct (oaiEll B) k (oaiSpecLen B) → (r : ℕ) →
          (Fin (oaiEll B + k * (oaiSpecLen B + 1)) → Finset (Fin r)) → Finset (ι r))
        (tests : ListStruct (oaiEll B) k (oaiSpecLen B) → (r : ℕ) →
          (Fin (oaiEll B + k * (oaiSpecLen B + 1)) → Finset (Fin r)) → ι r → ℕ → OAITest r)
        (Dmax : ℕ),
        0 ≤ M → M ≤ C * B * Real.log B → B ^ (2 * oaiEps) ≤ K →
        (Dmax : ℝ) ≤ Real.exp (C * B * Real.log B ^ 2) →
        (∀ st r s, ∀ δ ∈ Δ st r s, OAITest.Triangular (tests st r s δ) K B M) →
        (∀ st r s, (Δ st r s).card ≤ Dmax) →
        (∀ ε e L, L ⊆ entrySet h B (oaiEll B) (oaiSpecLen B) D → L.card ≤ k → Cls ε e L →
          ∃ δ ∈ Δ (listStruct k (oaiSpecLen B) ε L)
              (tupR (listTuple (oaiEll B) k (oaiSpecLen B) (extLab e) L))
              (tupShape (listTuple (oaiEll B) k (oaiSpecLen B) (extLab e) L)),
            ∀ j < K, (tests (listStruct k (oaiSpecLen B) ε L)
              (tupR (listTuple (oaiEll B) k (oaiSpecLen B) (extLab e) L))
              (tupShape (listTuple (oaiEll B) k (oaiSpecLen B) (extLab e) L)) δ j).Holds
              (tupF (listTuple (oaiEll B) k (oaiSpecLen B) (extLab e) L))) →
        Cx * ∑ ε : Fin (oaiEll B) → Bool, ∑ e : Fin (oaiEll B) → D,
          ∑ L ∈ (entrySet h B (oaiEll B) (oaiSpecLen B) D).powerset.filter
              (fun L => L.card ≤ k),
            tInd (Cls ε e L) * resAvg B (fun x =>
              kerMaj B (oaiEll B) (extLab e) (pathOff h (extSgn ε) (extLab e)) x *
                listInd h (pathOff h (extSgn ε) (extLab e)) L x) ≤
        Real.exp (-B ^ (1 + oaiEps / 2)) := by
  set C' := C + 2 * C₀ + 40 with hC'
  have hC'1 : 1 ≤ C' := by simp only [C']; linarith
  filter_upwards [class_bound_small C' hC'1, coreMass_ge, eventually_ge_atTop (Real.exp 1),
    lcl_ev_slots] with B hnum hcore hBe hslots
  intro H D hD k Cx hk hCx0 hCxB Cls K M ι Δ tests Dmax hM0 hM hK hDmax htri hΔ hcls
  have hB1 : 1 ≤ B := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hBe
  have hB0 : 0 < B := by linarith
  have hL1 : 1 ≤ Real.log B := by
    have := Real.log_le_log (Real.exp_pos 1) hBe
    rwa [Real.log_exp] at this
  have hL0 : 0 ≤ Real.log B := by linarith
  -- `0 < ∑_{q∈S} 1/q`
  have hv : 0 < ∑ q ∈ bandSet B, (q : ℝ)⁻¹ := by
    have h1 : coreMass B ≤ ∑ q ∈ bandSet B, (q : ℝ)⁻¹ := by
      unfold coreMass
      calc ∑ p ∈ coreBand B, (1 : ℝ) / p = ∑ p ∈ coreBand B, (p : ℝ)⁻¹ := by
            simp only [one_div]
        _ ≤ ∑ q ∈ bandSet B, (q : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              fun p _ _ => by positivity
    linarith
  have hDok := labelsOK_of_admissible hD
  have hJ1 : 1 ≤ oaiJ C₀ B := by
    have hpos : (0 : ℤ) < ⌈C₀ * Real.log B⌉ := Int.ceil_pos.2 (by nlinarith)
    unfold oaiJ
    omega
  have hsum := lcl_sum_le hB1 hM0 hv h hDok hJ1 (oaiEll B) k (oaiSpecLen B) Cls K Δ tests htri
    Dmax hΔ hcls
  -- the size parameters
  have hkL : ((k * (oaiSpecLen B + 1) : ℕ) : ℝ) ≤ B := hslots k hk
  have hn : (oaiEll B : ℝ) ≤ 2 * B := by
    unfold oaiEll
    push_cast
    have := Nat.floor_le hB0.le
    linarith
  have hLmax : (oaiSpecLen B : ℝ) ≤ B := by
    unfold oaiSpecLen
    calc (⌊B ^ (1 - oaiRho)⌋₊ : ℝ) ≤ B ^ (1 - oaiRho) := Nat.floor_le (Real.rpow_nonneg hB0.le _)
      _ ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by unfold oaiRho; norm_num)
      _ = B := Real.rpow_one B
  have hN3 : ((oaiEll B + k * (oaiSpecLen B + 1) : ℕ) : ℝ) ≤ 3 * B := by
    push_cast at hkL ⊢
    linarith
  have hJC : (oaiJ C₀ B : ℝ) ≤ C' * Real.log B := by
    have := oaiJ_le (by linarith : (0 : ℝ) ≤ C₀) hB1
    have h2 : C₀ * Real.log B + 1 ≤ C' * Real.log B := by
      simp only [C']; nlinarith
    linarith
  have hS := lcl_card_structs_real hB1 hL1 hn hLmax hkL
  have hDm := lcl_dmax_le hB1 hL1 hCx0 hCxB hS hDmax
  have hDm' : ((⌈Cx⌉₊ * (lclStructs (oaiEll B) k (oaiSpecLen B)).card * Dmax : ℕ) : ℝ) ≤
      Real.exp (C' * B * Real.log B ^ 2) := by
    refine hDm.trans (Real.exp_le_exp.2 ?_)
    have : 0 ≤ B * Real.log B ^ 2 := by positivity
    have h2 : C + 38 ≤ C' := by simp only [C']; linarith
    nlinarith
  have hMC : M ≤ C' * B * Real.log B := by
    refine hM.trans ?_
    have : 0 ≤ B * Real.log B := by positivity
    have : C ≤ C' := by simp only [C']; linarith
    nlinarith
  have hfin := hnum (oaiEll B + k * (oaiSpecLen B + 1)) (oaiJ C₀ B)
    (⌈Cx⌉₊ * (lclStructs (oaiEll B) k (oaiSpecLen B)).card * Dmax) K M hN3 hJC hDm' hK hM0 hMC
  refine le_trans ?_ hfin
  refine (mul_le_mul_of_nonneg_left hsum hCx0).trans ?_
  have hβ0 : 0 ≤ (M + 2 + B) / oaiP0 B := div_nonneg (by linarith) (Real.exp_pos _).le
  exact lcl_combine (by linarith [one_le_oaiA]) (by positivity)
    (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (pow_nonneg hβ0 _)
    (Nat.le_add_right _ _)

end

end GelfondSarnak.Morphic
