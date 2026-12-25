import GelfondSarnak.Morphic.OAIPrimewise

/-!
# Primewise factorization of the retained main term (OAI Lemma 16.4, first part)

OAI, Section 16.3, proof of Lemma 16.4: "Order of integration. The set `F` does not contain
every core prime. Put `C′ = C ∖ F` and `Z′ = Z ∖ F`. At fixed `n_F` use exactly the inequality
`|E_{C′} E_{Z′} K_d I_L| ≤ E_{C′} |E_{Z′} K_d I_L|`. (16.6) In the inner average hold all core
coordinates as parameters. The cutoffs can depend on the background core coordinates in `C′`,
but never on `Z′`. Apart from these cutoffs, the kernel and each compatible list cylinder
separate by prime. The inner center-prime averages therefore factor, with their signs intact.
We will subsequently use positive majorants in the other coordinates."

"Charging the cutoffs. Use the origin cutoff at each return step. For each `u ∈ U`, use the
endpoint cutoff at `u` of its incoming tree edge ... These are distinct cutoff occurrences ...
A charged cutoff with label `d` is at most `exp{−κ(v_C − T√v_C)} exp{κ ∑_{p∈C, p∤d} 1_{p∣n+b(u)}}`.
This inequality holds also off its support. The other cutoff factors are at most one."

## Lean form

Write `lab = extLab e`, `b = pathOff h (extSgn ε) lab`, `F` for the fixed primes and
`F' = F ∪ C`.

* `lineKernel_eq_cutProd_mul`: `K_d(z) = cutProd(z) · ∏_{p∈S} locFac_p(z)`;
* `listInd_eq_prod_listFac`: `I_L(z) = ∏_{p∈S} listFac_p(z)` for valid specifications;
* `cutProd_le_charge`: for a set `Ch` of distinct cutoff occurrences (pairs `(i, i)` and
  `(i, i + 1)` with `i < n`), `cutProd(z) ≤ exp(−κ(v_C − T√v_C))^{|Ch|} ∏_{p∈C} chFac_p(z)`;
* `tInd_retained_le_rankin`: the Rankin bound `1_{R_d}(z) ≤ λ^N ∏_{p∈S} λ^{−tok_p(z)}` when the
  number of tags on the retained set is at most `N`;
* periodicity: `locFac_p`, `chFac_p`, `listFac_p`, `tokAt … p` only see `z mod p`
  (`locFac_liftΩ`, …), and `cutProd` only sees the core residues (`cutProd_liftΩ_mergeΩ`);
* `mainLL_le_prod_primeAvg`: the order of integration. The `y`-average over the coordinates
  outside `F` is split into an average over `C′ = C ∖ F` and an inner average over the
  coordinates outside `F'`; the absolute value is moved between them (16.6), the inner average
  factors over primes with its signs intact, and the outer coordinates (now all of `F'`) are
  bounded by positive primewise majorants (Rankin weights, charged cutoffs). The result is
  `mainLL ≤ λ^N exp(−κ(v_C − T√v_C))^{|Ch|} ∏_{p∈S} primeAvg_p`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-! ### Step 1: the kernel factors over primes, apart from the cutoffs -/

/-- `1/W(x) = ∏_{p∈S} β_p^{1_{p∣x}}`. -/
theorem pwf_inv_oaiW (B : ℝ) (x : ℤ) :
    (oaiW B x)⁻¹ = ∏ p ∈ bandSet B, (if (p : ℤ) ∣ x then oaiBeta B p else 1) := by
  rw [oaiW_eq_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold oaiBeta
  split_ifs <;> norm_num

/-- `A^{ω_C(d)} 1_{d_C ∣ x} ∏_{p∣d, p∈Z} (1_{p∣x} − θ/p) = ∏_{p∣d} edgeFac_p(x)`. -/
theorem pwf_prod_edgeFac (B : ℝ) {d : ℕ} (hS : d.primeFactors ⊆ bandSet B) (x : ℤ) :
    oaiA ^ omegaCore B d * (if (coreDivisor B d : ℤ) ∣ x then 1 else 0) *
      ∏ p ∈ d.primeFactors ∩ centerBand B, ((if (p : ℤ) ∣ x then 1 else 0) - oaiTheta / p) =
      ∏ p ∈ d.primeFactors, edgeFac B p x := by
  have hsplit : d.primeFactors = (d.primeFactors ∩ coreBand B) ∪
      (d.primeFactors ∩ centerBand B) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hp
      rcases Finset.mem_union.1 (hS hp) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint (d.primeFactors ∩ coreBand B) (d.primeFactors ∩ centerBand B) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right
        (disjoint_coreBand_centerBand B))
  have hprime : ∀ p ∈ d.primeFactors ∩ coreBand B, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1
  conv_rhs => rw [hsplit]
  rw [Finset.prod_union hdisj]
  congr 1
  · rw [Finset.prod_congr rfl fun p hp => (show edgeFac B p x = oaiA *
        (if (p : ℤ) ∣ x then 1 else 0) by simp [edgeFac, (Finset.mem_inter.1 hp).2]),
      Finset.prod_mul_distrib, Finset.prod_const, prod_ind_dvd_int hprime]
    rfl
  · refine Finset.prod_congr rfl fun p hp => ?_
    have : p ∉ coreBand B :=
      Finset.disjoint_right.1 (disjoint_coreBand_centerBand B) (Finset.mem_inter.1 hp).2
    simp [edgeFac, this]

/-- One normalized edge factor: `g_d(x, y)/W(x) = w(x) w(y) ∏_{p∣d} edgeFac_p(x) ∏_{p∈S}
β_p^{1_{p∣x}}`. -/
theorem pwf_edge_div (B : ℝ) {d : ℕ} (hS : d.primeFactors ⊆ bandSet B) (u : ℤ → ℝ) (x y : ℤ) :
    edgeWeight B d u x y / oaiW B x = u x * u y * ((∏ p ∈ d.primeFactors, edgeFac B p x) *
      ∏ p ∈ bandSet B, (if (p : ℤ) ∣ x then oaiBeta B p else 1)) := by
  rw [div_eq_mul_inv, pwf_inv_oaiW, ← pwf_prod_edgeFac B hS x]
  unfold edgeWeight
  ring

/-- Kernel factorization (OAI, proof of Lemma 16.4: "apart from these cutoffs, the kernel ...
separate[s] by prime"): `K_d(z) = cutProd(z) · ∏_{p∈S} locFac_p(z)`. -/
theorem lineKernel_eq_cutProd_mul {h : ℕ} {B : ℝ} {D : Finset ℕ} {n : ℕ}
    (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) (hD0 : ∀ d ∈ D, d ≠ 0)
    (ε : Fin n → Bool) (e : Fin n → D) (w : ℕ → ℤ → ℝ) (z : ℤ) :
    lineKernel B h w ε e z = cutProd n (extLab e) (pathOff h (extSgn ε) (extLab e)) w z *
      ∏ p ∈ bandSet B, locFac B n (extLab e) (pathOff h (extSgn ε) (extLab e)) p z := by
  set lab := extLab e with hlab_def
  set b := pathOff h (extSgn ε) lab with hb_def
  set F : ℕ → ℝ := fun i => w (lab i) (z + b i) * w (lab i) (z + b (i + 1)) *
    ((∏ p ∈ (lab i).primeFactors, edgeFac B p (z + b i)) *
      ∏ p ∈ bandSet B, (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1)) with hF_def
  have hF : ∀ i : Fin n, edgeWeight B (e i) (w (e i)) (z + lineOffset h ε e i)
      (z + lineOffset h ε e ((i : ℕ) + 1)) / oaiW B (z + lineOffset h ε e i) = F i := by
    intro i
    have hlab : lab i = ((e i : D) : ℕ) := by
      simp only [hlab_def, extLab_of_lt e i.2, Fin.eta]
    rw [lineOffset_eq_pathOff h ε e i.2.le, lineOffset_eq_pathOff h ε e (Nat.succ_le_of_lt i.2),
      pwf_edge_div B (hband _ (e i).2)]
    simp only [hF_def, hlab, hb_def]
    rfl
  have e2 : ∏ i ∈ Finset.range n, ∏ p ∈ (lab i).primeFactors, edgeFac B p (z + b i) =
      ∏ p ∈ bandSet B, ∏ i ∈ occ n lab p, edgeFac B p (z + b i) := by
    refine Finset.prod_comm' fun i p => ?_
    simp only [occ, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hp⟩
      exact ⟨⟨hi, Nat.dvd_of_mem_primeFactors hp⟩, hband _ (extLab_mem e hi) hp⟩
    · rintro ⟨⟨hi, hpi⟩, hp⟩
      exact ⟨hi, Nat.mem_primeFactors.2 ⟨bandSet_prime hp, hpi, hD0 _ (extLab_mem e hi)⟩⟩
  have e3 : ∏ i ∈ Finset.range n, ∏ p ∈ bandSet B,
      (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1) =
      ∏ p ∈ bandSet B, ∏ i ∈ Finset.range n, (if (p : ℤ) ∣ z + b i then oaiBeta B p else 1) :=
    Finset.prod_comm
  unfold lineKernel
  rw [Finset.prod_congr rfl fun i _ => hF i, Fin.prod_univ_eq_prod_range F n]
  unfold cutProd locFac
  rw [Finset.prod_mul_distrib (s := bandSet B), ← e2, ← e3, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]

/-! ### Step 2: the list cylinder factors over primes -/

/-- List factorization: for valid specifications (squarefree labels with prime factors in `S`,
extra prime in `S`), `I_L(z) = ∏_{p∈S} listFac_p(z)`. -/
theorem listInd_eq_prod_listFac {h : ℕ} {B : ℝ} {D : Finset ℕ} {Lmax : ℕ}
    (hsq : ∀ d ∈ D, Squarefree d) (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (b : ℕ → ℤ) (L : Finset (ℕ × PathSpec)) (hL : ∀ c ∈ L, c.2.Valid h B Lmax D) (z : ℤ) :
    listInd h b L z = ∏ p ∈ bandSet B, listFac h b L p z := by
  unfold listInd listFac
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun c hc => ?_
  have hv := hL c hc
  have key : c.2.Qual h (z + b c.1) ↔ ∀ p ∈ bandSet B, ((c.2.p = p → (p : ℤ) ∣ z + b c.1) ∧
      ∀ i < c.2.m, p ∣ c.2.lab i → (p : ℤ) ∣ z + b c.1 + c.2.off h i) := by
    constructor
    · rintro ⟨h1, h2⟩ p _
      refine ⟨fun hp => hp ▸ h1, fun i hi hpi => ?_⟩
      exact (Int.natCast_dvd_natCast.2 hpi).trans (h2 i hi)
    · intro H
      refine ⟨(H _ hv.2.2.2.2.1).1 rfl, fun i hi => ?_⟩
      have hD := hv.2.2.1 i hi
      rw [squarefree_dvd_iff (hsq _ hD)]
      intro q hq
      exact (H q (hband _ hD hq)).2 i hi (Nat.dvd_of_mem_primeFactors hq)
  rw [Finset.prod_boole]
  unfold qualInd
  by_cases hq : c.2.Qual h (z + b c.1)
  · simp only [hq, ↓reduceIte]
    exact (ite_eq_left_iff.2 fun H => absurd (key.1 hq) H).symm
  · simp only [hq, ↓reduceIte]
    exact (ite_eq_right_iff.2 fun H => absurd (key.2 H) hq).symm

/-! ### Step 3: charging the cutoffs -/

/-- `κ > 0`. -/
theorem pwf_kappa_pos : 0 < oaiKappa := by
  unfold oaiKappa oaiEta oaiEps; norm_num

/-- `exp(κ k_d(y)) = ∏_{p∈C} (1 if p ∣ d, else e^κ if p ∣ y, else 1)`. -/
theorem pwf_exp_coreCount (B : ℝ) (d : ℕ) (y : ℤ) :
    Real.exp (oaiKappa * coreCount B d y) = ∏ p ∈ coreBand B,
      (if p ∣ d then 1 else if (p : ℤ) ∣ y then Real.exp oaiKappa else 1) := by
  have e1 : ∀ p ∈ coreBand B, (if p ∣ d then 1 else if (p : ℤ) ∣ y then Real.exp oaiKappa else 1)
      = if ((p : ℤ) ∣ y ∧ ¬ p ∣ d) then Real.exp oaiKappa else 1 := by
    intro p _
    by_cases h1 : p ∣ d <;> by_cases h2 : (p : ℤ) ∣ y <;> simp [h1, h2]
  rw [Finset.prod_congr rfl e1, ← Finset.prod_filter, Finset.prod_const, mul_comm,
    Real.exp_nat_mul]
  rfl

/-- A charged cutoff: `w_d(y) ≤ exp(−κ(v_C − T√v_C)) exp(κ k_d(y))`; this holds also off the
support of `w_d`. -/
theorem pwf_cutoff_le {B T : ℝ} {d : ℕ} {u : ℤ → ℝ} (hu : IsPermittedCutoff B T d u) (y : ℤ) :
    u y ≤ Real.exp (-oaiCharge B T) * Real.exp (oaiKappa * coreCount B d y) := by
  by_cases hlt : (coreCount B d y : ℝ) < coreMass B - T * Real.sqrt (coreMass B)
  · rw [hu.2.2 y hlt]; positivity
  · push Not at hlt
    rw [← Real.exp_add]
    have : oaiCharge B T ≤ oaiKappa * coreCount B d y := by
      unfold oaiCharge; exact mul_le_mul_of_nonneg_left hlt pwf_kappa_pos.le
    calc u y ≤ 1 := (hu.1 y).2
      _ ≤ _ := Real.one_le_exp (by linarith)

/-- The cutoff occurrences of a line: `(i, i)` (origin) and `(i, i + 1)` (endpoint), `i < n`. -/
def pwfPairs (n : ℕ) : Finset (ℕ × ℕ) := (Finset.range n).biUnion fun i => {(i, i), (i, i + 1)}

/-- `cutProd` as a product over the cutoff occurrences. -/
theorem pwf_cutProd_eq (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) (w : ℕ → ℤ → ℝ) (z : ℤ) :
    cutProd n lab b w z = ∏ c ∈ pwfPairs n, w (lab c.1) (z + b c.2) := by
  unfold pwfPairs cutProd
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_pair (by simp)]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
    rcases hc with rfl | rfl <;> rcases hc' with h' | h' <;>
      simp only [Prod.mk.injEq] at h' <;> exact hij h'.1

theorem pwf_mem_pairs {n : ℕ} {c : ℕ × ℕ} (hc : c.1 < n ∧ (c.2 = c.1 ∨ c.2 = c.1 + 1)) :
    c ∈ pwfPairs n := by
  unfold pwfPairs
  rw [Finset.mem_biUnion]
  refine ⟨c.1, Finset.mem_range.2 hc.1, ?_⟩
  obtain ⟨c1, c2⟩ := c
  simp only at hc
  rcases hc.2 with rfl | rfl <;> simp

theorem pwf_mem_pairs_iff {n : ℕ} {c : ℕ × ℕ} :
    c ∈ pwfPairs n ↔ c.1 < n ∧ (c.2 = c.1 ∨ c.2 = c.1 + 1) := by
  refine ⟨fun hc => ?_, pwf_mem_pairs⟩
  unfold pwfPairs at hc
  obtain ⟨i, hi, hc⟩ := Finset.mem_biUnion.1 hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact ⟨Finset.mem_range.1 hi, Or.inl rfl⟩
  · exact ⟨Finset.mem_range.1 hi, Or.inr rfl⟩

/-- `cutProd ≥ 0` for permitted cutoffs. -/
theorem pwf_cutProd_nonneg {B T : ℝ} {D : Finset ℕ} {n : ℕ} {lab : ℕ → ℕ}
    (hlab : ∀ i < n, lab i ∈ D) (b : ℕ → ℤ) {w : ℕ → ℤ → ℝ}
    (hw : ∀ d ∈ D, IsPermittedCutoff B T d (w d)) (z : ℤ) : 0 ≤ cutProd n lab b w z :=
  Finset.prod_nonneg fun i hi => mul_nonneg ((hw _ (hlab i (Finset.mem_range.1 hi))).1 _).1
    ((hw _ (hlab i (Finset.mem_range.1 hi))).1 _).1

/-- Charging the cutoffs (OAI, proof of Lemma 16.4): for distinct cutoff occurrences `Ch`,
`cutProd(z) ≤ exp(−κ(v_C − T√v_C))^{|Ch|} ∏_{p∈C} chFac_p(z)`. -/
theorem cutProd_le_charge {B T : ℝ} {D : Finset ℕ} {n : ℕ} {lab : ℕ → ℕ}
    (hlab : ∀ i < n, lab i ∈ D) (b : ℕ → ℤ) {w : ℕ → ℤ → ℝ}
    (hw : ∀ d ∈ D, IsPermittedCutoff B T d (w d)) (Ch : Finset (ℕ × ℕ))
    (hCh : ∀ c ∈ Ch, c.1 < n ∧ (c.2 = c.1 ∨ c.2 = c.1 + 1)) (z : ℤ) :
    cutProd n lab b w z ≤
      Real.exp (-oaiCharge B T) ^ Ch.card * ∏ p ∈ coreBand B, chFac lab b Ch p z := by
  set f : ℕ × ℕ → ℝ := fun c => w (lab c.1) (z + b c.2) with hf_def
  have hChP : Ch ⊆ pwfPairs n := fun c hc => pwf_mem_pairs (hCh c hc)
  have hf : ∀ c ∈ pwfPairs n, 0 ≤ f c ∧ f c ≤ 1 := fun c hc =>
    (hw _ (hlab _ (pwf_mem_pairs_iff.1 hc).1)).1 _
  rw [pwf_cutProd_eq, ← Finset.prod_sdiff hChP]
  calc (∏ c ∈ pwfPairs n \ Ch, f c) * ∏ c ∈ Ch, f c ≤ 1 * ∏ c ∈ Ch, f c :=
        mul_le_mul_of_nonneg_right
          (Finset.prod_le_one₀ (fun c hc => (hf c (Finset.mem_sdiff.1 hc).1).1)
            fun c hc => (hf c (Finset.mem_sdiff.1 hc).1).2)
          (Finset.prod_nonneg fun c hc => (hf c (hChP hc)).1)
    _ = ∏ c ∈ Ch, f c := one_mul _
    _ ≤ ∏ c ∈ Ch, (Real.exp (-oaiCharge B T) * ∏ p ∈ coreBand B,
          (if p ∣ lab c.1 then 1 else if (p : ℤ) ∣ z + b c.2 then Real.exp oaiKappa else 1)) := by
        refine Finset.prod_le_prod₀ (fun c hc => (hf c (hChP hc)).1) fun c hc => ?_
        rw [← pwf_exp_coreCount]
        exact pwf_cutoff_le (hw _ (hlab _ (hCh c hc).1)) _
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_comm]
        rfl

/-! ### Step 4: Rankin weights for the tags -/

/-- The Rankin bound `1_P ≤ λ^N ∏_{p∈s} λ^{−tok_p}` when `P` forces `∑_p tok_p ≤ N`. -/
theorem pwf_rankin {P : Prop} {s : Finset ℕ} {tok : ℕ → ℕ} {lam : ℝ} (hlam : 1 ≤ lam) (N : ℕ)
    (htok : P → ∑ p ∈ s, tok p ≤ N) : tInd P ≤ lam ^ N * ∏ p ∈ s, lam⁻¹ ^ tok p := by
  have hl0 : 0 < lam := by linarith
  by_cases hP : P
  · rw [tInd_of_true hP, Finset.prod_pow_eq_pow_sum, inv_pow, ← div_eq_mul_inv,
      one_le_div (pow_pos hl0 _)]
    exact pow_le_pow_right₀ hlam (htok hP)
  · simp only [tInd, hP, ↓reduceIte]; positivity

/-- Rankin weights on the retained set: if every retained point carries at most `N` tags, then
`1_{R_d}(z) ≤ λ^N ∏_{p∈S} λ^{−tok_p(z)}`. -/
theorem tInd_retained_le_rankin {h : ℕ} {B : ℝ} {D : Finset ℕ} {n : ℕ} (ε : Fin n → Bool)
    (e : Fin n → D) (L : Finset (ℕ × PathSpec)) {lam : ℝ} (hlam : 1 ≤ lam) (N : ℕ) (z : ℤ)
    (htok : Retained h B D ε e z →
      ∑ p ∈ bandSet B, tokAt h B n (extSgn ε) (extLab e) L p z ≤ N) :
    tInd (Retained h B D ε e z) ≤
      lam ^ N * ∏ p ∈ bandSet B, lam⁻¹ ^ tokAt h B n (extSgn ε) (extLab e) L p z :=
  pwf_rankin hlam N htok

/-! ### Step 5: periodicity -/

/-- `locFac_p` only sees `z mod p`. -/
theorem pwf_locFac_congr (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) {p : ℕ} {z z' : ℤ}
    (hzz : (p : ℤ) ∣ z' - z) : locFac B n lab b p z = locFac B n lab b p z' := by
  unfold locFac edgeFac
  simp only [dvd_add_iff_of_dvd_sub hzz]

/-- `chFac_p` only sees `z mod p`. -/
theorem pwf_chFac_congr (lab : ℕ → ℕ) (b : ℕ → ℤ) (Ch : Finset (ℕ × ℕ)) {p : ℕ} {z z' : ℤ}
    (hzz : (p : ℤ) ∣ z' - z) : chFac lab b Ch p z = chFac lab b Ch p z' := by
  unfold chFac
  simp only [dvd_add_iff_of_dvd_sub hzz]

/-- `listFac_p` only sees `z mod p`. -/
theorem pwf_listFac_congr (h : ℕ) (b : ℕ → ℤ) (L : Finset (ℕ × PathSpec)) {p : ℕ} {z z' : ℤ}
    (hzz : (p : ℤ) ∣ z' - z) : listFac h b L p z = listFac h b L p z' := by
  unfold listFac
  simp only [add_assoc, dvd_add_iff_of_dvd_sub hzz]

/-- The token count of `p` only sees `z mod p` (active sets and unlit occurrences do). -/
theorem pwf_tokAt_congr (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) {p : ℕ} {z z' : ℤ} (hzz : (p : ℤ) ∣ z' - z) :
    tokAt h B n sg lab L p z = tokAt h B n sg lab L p z' := by
  unfold tokAt tokFix unlitOcc actSet
  simp only [dvd_add_iff_of_dvd_sub hzz]

/-- `liftΩ x ≡ x_p (mod p)`. -/
theorem pwf_dvd_coord_sub {B : ℝ} (x : OmegaB B) (p : bandSet B) :
    ((p : ℕ) : ℤ) ∣ ((x p : ℕ) : ℤ) - liftΩ B x := by
  have h1 : resFin p (bandSet_coe_pos p) (liftΩ B x) = x p := congrFun (resVec_liftΩ B x) p
  have h2 : resFin p (bandSet_coe_pos p) ((x p : ℕ) : ℤ) = x p := by
    apply Fin.ext
    have := resFin_val p (bandSet_coe_pos p) ((x p : ℕ) : ℤ)
    have hlt : ((x p : ℕ) : ℤ) < ((p : ℕ) : ℤ) := by exact_mod_cast (x p).2
    rw [Int.emod_eq_of_lt (by positivity) hlt] at this
    exact_mod_cast this
  exact (resFin_eq_iff _ _ _ _).1 (h2.trans h1.symm)

/-- Points with the same coordinate at `p` have lifts congruent modulo `p`. -/
theorem pwf_dvd_lift_sub {B : ℝ} {x y : OmegaB B} {p : bandSet B} (hxy : x p = y p) :
    ((p : ℕ) : ℤ) ∣ liftΩ B y - liftΩ B x := by
  have h1 : resFin p (bandSet_coe_pos p) (liftΩ B x) = x p := congrFun (resVec_liftΩ B x) p
  have h2 : resFin p (bandSet_coe_pos p) (liftΩ B y) = y p := congrFun (resVec_liftΩ B y) p
  exact (resFin_eq_iff _ _ _ _).1 (h2.trans (hxy.symm.trans h1.symm))

/-- Periodicity: `locFac_p(liftΩ x) = locFac_p(x_p)`. -/
theorem locFac_liftΩ (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) {p : ℕ} (hp : p ∈ bandSet B)
    (x : OmegaB B) :
    locFac B n lab b p (liftΩ B x) = locFac B n lab b p ((x ⟨p, hp⟩ : ℕ) : ℤ) :=
  pwf_locFac_congr B n lab b (pwf_dvd_coord_sub x ⟨p, hp⟩)

/-- Periodicity: `chFac_p(liftΩ x) = chFac_p(x_p)`. -/
theorem chFac_liftΩ {B : ℝ} (lab : ℕ → ℕ) (b : ℕ → ℤ) (Ch : Finset (ℕ × ℕ)) {p : ℕ}
    (hp : p ∈ bandSet B) (x : OmegaB B) :
    chFac lab b Ch p (liftΩ B x) = chFac lab b Ch p ((x ⟨p, hp⟩ : ℕ) : ℤ) :=
  pwf_chFac_congr lab b Ch (pwf_dvd_coord_sub x ⟨p, hp⟩)

/-- Periodicity: `listFac_p(liftΩ x) = listFac_p(x_p)`. -/
theorem listFac_liftΩ {B : ℝ} (h : ℕ) (b : ℕ → ℤ) (L : Finset (ℕ × PathSpec)) {p : ℕ}
    (hp : p ∈ bandSet B) (x : OmegaB B) :
    listFac h b L p (liftΩ B x) = listFac h b L p ((x ⟨p, hp⟩ : ℕ) : ℤ) :=
  pwf_listFac_congr h b L (pwf_dvd_coord_sub x ⟨p, hp⟩)

/-- Periodicity: `tok_p(liftΩ x) = tok_p(x_p)`. -/
theorem tokAt_liftΩ (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) {p : ℕ} (hp : p ∈ bandSet B) (x : OmegaB B) :
    tokAt h B n sg lab L p (liftΩ B x) = tokAt h B n sg lab L p ((x ⟨p, hp⟩ : ℕ) : ℤ) :=
  pwf_tokAt_congr h B n sg lab L (pwf_dvd_coord_sub x ⟨p, hp⟩)

/-- The cutoffs only see the core residues. -/
theorem pwf_cutProd_congr_core {B T : ℝ} {D : Finset ℕ} {n : ℕ} {lab : ℕ → ℕ}
    (hlab : ∀ i < n, lab i ∈ D) (b : ℕ → ℤ) {w : ℕ → ℤ → ℝ}
    (hw : ∀ d ∈ D, IsPermittedCutoff B T d (w d)) {z z' : ℤ}
    (hzz : ∀ p ∈ coreBand B, (p : ℤ) ∣ z' - z) :
    cutProd n lab b w z = cutProd n lab b w z' := by
  have key : ∀ i < n, ∀ c : ℤ, w (lab i) (z + c) = w (lab i) (z' + c) := by
    intro i hi c
    refine (hw _ (hlab i hi)).2.1 _ _ fun p hp => ?_
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have : z' + c - (z + c) = z' - z := by ring
    rw [this]; exact hzz p hp
  unfold cutProd
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [key i (Finset.mem_range.1 hi), key i (Finset.mem_range.1 hi)]

/-- `cutProd` at `liftΩ (z ⊕_{F'} y)` equals `cutProd` at `liftΩ z` when `C ⊆ F'`. -/
theorem cutProd_liftΩ_mergeΩ {B T : ℝ} {D : Finset ℕ} {n : ℕ} {lab : ℕ → ℕ}
    (hlab : ∀ i < n, lab i ∈ D) (b : ℕ → ℤ) {w : ℕ → ℤ → ℝ}
    (hw : ∀ d ∈ D, IsPermittedCutoff B T d (w d)) {F' : Finset ℕ} (hF' : coreBand B ⊆ F')
    (z y : OmegaB B) :
    cutProd n lab b w (liftΩ B (mergeΩ F' z y)) = cutProd n lab b w (liftΩ B z) := by
  refine pwf_cutProd_congr_core hlab b hw fun p hp => ?_
  exact pwf_dvd_lift_sub (p := ⟨p, coreBand_sub B hp⟩) (mergeΩ_agree F' z y _ (hF' hp))

/-! ### Step 6: the order of integration -/

/-- The integrand `K_d I_L` in factored form: `cutProd · ∏_{p∈S} locFac_p · ∏_{p∈S} listFac_p`. -/
def pwfKer (h : ℕ) (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) (w : ℕ → ℤ → ℝ)
    (L : Finset (ℕ × PathSpec)) (u : ℤ) : ℝ :=
  cutProd n lab b w u * (∏ p ∈ bandSet B, locFac B n lab b p u) *
    ∏ p ∈ bandSet B, listFac h b L p u

/-- The primewise factor `ψ_p(a) = locFac_p(a) listFac_p(a)` of the integrand. -/
def pwfPsi (h : ℕ) (B : ℝ) (n : ℕ) (lab : ℕ → ℕ) (b : ℕ → ℤ) (L : Finset (ℕ × PathSpec))
    (p : ℕ) (a : ℤ) : ℝ :=
  locFac B n lab b p a * listFac h b L p a

/-- The primewise majorant whose average over `a mod p` is `primeAvg_p`: the summands of
`primeAvg` for core and fixed center primes, the constant `primeAvg_p` for the others. -/
def pwfPhi (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ) (L : Finset (ℕ × PathSpec))
    (Ch : Finset (ℕ × ℕ)) (lam : ℝ) (p : ℕ) (a : ℤ) : ℝ :=
  if p ∈ coreBand B then
    lam⁻¹ ^ tokAt h B n sg lab L p a * chFac lab (pathOff h sg lab) Ch p a *
      locFac B n lab (pathOff h sg lab) p a * listFac h (pathOff h sg lab) L p a
  else if p ∈ fixedSet B n lab then
    lam⁻¹ ^ tokAt h B n sg lab L p a * |locFac B n lab (pathOff h sg lab) p a| *
      listFac h (pathOff h sg lab) L p a
  else primeAvg h B n sg lab L Ch lam p

/-- Core local factors are nonnegative. -/
theorem pwf_locFac_nonneg_core {B : ℝ} {n : ℕ} {lab : ℕ → ℕ} {b : ℕ → ℤ} {p : ℕ}
    (hp : p ∈ coreBand B) (z : ℤ) : 0 ≤ locFac B n lab b p z := by
  unfold locFac edgeFac
  have hA : 0 ≤ oaiA := (Real.exp_pos _).le
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (Finset.prod_nonneg fun i _ => ?_)
  · simp only [hp, ↓reduceIte]
    split_ifs <;> simp [hA]
  · split_ifs
    · exact (oaiBeta_pos B p).le
    · norm_num

/-- The token count of a nonfixed prime does not depend on its residue. -/
theorem pwf_tokAt_nonfixed (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) {p : ℕ} (hp : p ∉ fixedSet B n lab) (a a' : ℤ) :
    tokAt h B n sg lab L p a = tokAt h B n sg lab L p a' := by
  unfold tokAt; simp [hp]

/-- `primeAvg_p = p⁻¹ ∑_{a<p} Φ_p(a)`. -/
theorem pwf_primeAvg_eq (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) (Ch : Finset (ℕ × ℕ)) (lam : ℝ) {p : ℕ} (hp : p ≠ 0) :
    primeAvg h B n sg lab L Ch lam p =
      (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, pwfPhi h B n sg lab L Ch lam p a := by
  unfold pwfPhi
  by_cases hC : p ∈ coreBand B
  · simp only [hC, ↓reduceIte]
    unfold primeAvg
    simp only [hC, ↓reduceIte]
  · by_cases hF : p ∈ fixedSet B n lab
    · simp only [hC, hF, ↓reduceIte]
      unfold primeAvg
      simp only [hC, hF, ↓reduceIte]
    · simp only [hC, hF, ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
      field_simp

/-- The factor at `p` of the pointwise majorant is `Φ_p`. -/
theorem pwf_factor_eq (h : ℕ) (B : ℝ) (n : ℕ) (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) (Ch : Finset (ℕ × ℕ)) (lam : ℝ) (p : ℕ) (a : ℤ) :
    lam⁻¹ ^ tokAt h B n sg lab L p a *
      (if p ∈ coreBand B then chFac lab (pathOff h sg lab) Ch p a else 1) *
      |if p ∈ fixedSet B n lab ∪ coreBand B then pwfPsi h B n lab (pathOff h sg lab) L p a
        else (p : ℝ)⁻¹ * ∑ a' ∈ Finset.range p, pwfPsi h B n lab (pathOff h sg lab) L p a'| =
      pwfPhi h B n sg lab L Ch lam p a := by
  unfold pwfPhi pwfPsi
  by_cases hC : p ∈ coreBand B
  · have hF' : p ∈ fixedSet B n lab ∪ coreBand B := Finset.mem_union_right _ hC
    simp only [hC, hF', ↓reduceIte]
    rw [abs_of_nonneg (mul_nonneg (pwf_locFac_nonneg_core hC _) (listFac_nonneg _ _ _ _ _))]
    ring
  · by_cases hF : p ∈ fixedSet B n lab
    · have hF' : p ∈ fixedSet B n lab ∪ coreBand B := Finset.mem_union_left _ hF
      simp only [hC, hF, hF', ↓reduceIte]
      rw [abs_mul, abs_of_nonneg (listFac_nonneg _ _ _ _ _)]
      ring
    · have hF' : p ∉ fixedSet B n lab ∪ coreBand B := by simp [hC, hF]
      simp only [hC, hF, hF', ↓reduceIte, mul_one]
      unfold primeAvg
      simp only [hC, hF, ↓reduceIte]
      rw [pwf_tokAt_nonfixed h B n sg lab L hF a 0]

/-- Merging in two stages: `x ⊕_F (y₁ ⊕_{F'} y₂) = (x ⊕_F y₁) ⊕_{F'} y₂` for `F ⊆ F'`. -/
theorem pwf_mergeΩ_mergeΩ {B : ℝ} {F F' : Finset ℕ} (hFF : F ⊆ F') (x y₁ y₂ : OmegaB B) :
    mergeΩ F x (mergeΩ F' y₁ y₂) = mergeΩ F' (mergeΩ F x y₁) y₂ := by
  funext p
  unfold mergeΩ
  by_cases h1 : (p : ℕ) ∈ F
  · simp [h1, hFF h1]
  · by_cases h2 : (p : ℕ) ∈ F' <;> simp [h1, h2]

/-- A predicate depending only on the residues modulo `F ⊆ S` gives a function on `Ω` depending
only on the coordinates in `F`. -/
theorem pwf_dependsOn {B : ℝ} {F : Finset ℕ} (hFS : F ⊆ bandSet B) (Ret : ℤ → Prop)
    (hRet : ∀ x x', FixedEq F x x' → (Ret x ↔ Ret x')) :
    DependsOn F (fun x : OmegaB B => tInd (Ret (liftΩ B x))) := by
  intro x y hxy
  have hfix : FixedEq F (liftΩ B x) (liftΩ B y) := fun p hp =>
    pwf_dvd_lift_sub (p := ⟨p, hFS hp⟩) (hxy ⟨p, hFS hp⟩ hp)
  show tInd _ = tInd _
  congr 1
  exact propext (hRet _ _ hfix)

/-- A product over `S` of functions of `z mod p`, evaluated at `liftΩ z`, in coordinates. -/
theorem pwf_prod_coord {B : ℝ} (f : ℕ → ℤ → ℝ)
    (hf : ∀ p ∈ bandSet B, ∀ u v : ℤ, (p : ℤ) ∣ v - u → f p u = f p v) (z : OmegaB B) :
    ∏ p ∈ bandSet B, f p (liftΩ B z) = ∏ p : bandSet B, f p ((z p : ℕ) : ℤ) :=
  (Finset.prod_coe_sort (bandSet B) (fun p => f p (liftΩ B z))).symm.trans
    (Finset.prod_congr rfl fun p _ => hf p p.2 _ _ (pwf_dvd_coord_sub z p))

/-- `E_y [c ∏_{p∈S} ψ_p((z ⊕_{F'} y)_p)] = c ∏_{p∈S} (ψ_p(z_p) if p ∈ F', else E_a ψ_p(a))`. -/
theorem pwf_avgΩ_merge_prod {B : ℝ} (F' : Finset ℕ) (c : ℝ) (ψ : ℕ → ℤ → ℝ) (z : OmegaB B) :
    avgΩ B (fun y => c * ∏ p : bandSet B, ψ p ((mergeΩ F' z y p : ℕ) : ℤ)) =
      c * ∏ p : bandSet B, (if (p : ℕ) ∈ F' then ψ p ((z p : ℕ) : ℤ)
        else ((p : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.range p, ψ p a) := by
  rw [avgΩ_const_mul]
  congr 1
  calc avgΩ B (fun y => ∏ p : bandSet B, ψ p ((mergeΩ F' z y p : ℕ) : ℤ))
      = avgΩ B (fun y => ∏ p : bandSet B, (fun (q : bandSet B) (a : Fin (q : ℕ)) =>
          if (q : ℕ) ∈ F' then ψ q ((z q : ℕ) : ℤ) else ψ q ((a : ℕ) : ℤ)) p (y p)) := by
        congr 1
        funext y
        refine Finset.prod_congr rfl fun p _ => ?_
        dsimp only
        unfold mergeΩ
        split_ifs <;> rfl
    _ = ∏ p : bandSet B, ((p : ℕ) : ℝ)⁻¹ * ∑ a, (fun (q : bandSet B) (a : Fin (q : ℕ)) =>
          if (q : ℕ) ∈ F' then ψ q ((z q : ℕ) : ℤ) else ψ q ((a : ℕ) : ℤ)) p a :=
        avgΩ_prod B (fun (q : bandSet B) (a : Fin (q : ℕ)) =>
          if (q : ℕ) ∈ F' then ψ q ((z q : ℕ) : ℤ) else ψ q ((a : ℕ) : ℤ))
    _ = _ := by
        refine Finset.prod_congr rfl fun p _ => ?_
        dsimp only
        have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (bandSet_coe_pos p).ne'
        by_cases hp : (p : ℕ) ∈ F'
        · simp only [hp, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp
        · simp only [hp, ↓reduceIte]
          rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => ψ p (a : ℤ))]

/-- The inner average over the coordinates outside `F' ⊇ C` factors over primes, with its signs
intact: `E_y K(z ⊕_{F'} y) = cutProd(z) ∏_{p∈S} (ψ_p(z_p) if p ∈ F', else E_a ψ_p(a))`. -/
theorem pwf_inner {h : ℕ} {B T : ℝ} {D : Finset ℕ} {n : ℕ} {lab : ℕ → ℕ}
    (hlabD : ∀ i < n, lab i ∈ D) (b : ℕ → ℤ) {w : ℕ → ℤ → ℝ}
    (hw : ∀ d ∈ D, IsPermittedCutoff B T d (w d)) (L : Finset (ℕ × PathSpec))
    {F' : Finset ℕ} (hCF' : coreBand B ⊆ F') (z : OmegaB B) :
    avgΩ B (fun y => pwfKer h B n lab b w L (liftΩ B (mergeΩ F' z y))) =
      cutProd n lab b w (liftΩ B z) * ∏ p : bandSet B,
        (if (p : ℕ) ∈ F' then pwfPsi h B n lab b L p ((z p : ℕ) : ℤ)
          else ((p : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.range p, pwfPsi h B n lab b L p a) := by
  have hG : ∀ y, pwfKer h B n lab b w L (liftΩ B (mergeΩ F' z y)) =
      cutProd n lab b w (liftΩ B z) *
        ∏ p : bandSet B, pwfPsi h B n lab b L p ((mergeΩ F' z y p : ℕ) : ℤ) := by
    intro y
    unfold pwfKer
    rw [cutProd_liftΩ_mergeΩ hlabD b hw hCF', mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine pwf_prod_coord (pwfPsi h B n lab b L) (fun p _ u v huv => ?_) _
    unfold pwfPsi
    rw [pwf_locFac_congr B n lab b huv, pwf_listFac_congr h b L huv]
  rw [show (fun y => pwfKer h B n lab b w L (liftΩ B (mergeΩ F' z y))) = fun y =>
      cutProd n lab b w (liftΩ B z) *
        ∏ p : bandSet B, pwfPsi h B n lab b L p ((mergeΩ F' z y p : ℕ) : ℤ) from funext hG]
  exact pwf_avgΩ_merge_prod F' _ _ z

/-- The Rankin bound in coordinates. -/
theorem pwf_rankin_coord {h : ℕ} {B : ℝ} {n : ℕ} (sg : ℕ → Bool) (lab : ℕ → ℕ)
    (L : Finset (ℕ × PathSpec)) {lam : ℝ} (hlam : 1 ≤ lam) (N : ℕ) (Ret : ℤ → Prop)
    (htok : ∀ z, Ret z → ∑ p ∈ bandSet B, tokAt h B n sg lab L p z ≤ N) (z : OmegaB B) :
    tInd (Ret (liftΩ B z)) ≤
      lam ^ N * ∏ p : bandSet B, lam⁻¹ ^ tokAt h B n sg lab L p ((z p : ℕ) : ℤ) := by
  refine (pwf_rankin hlam N (htok (liftΩ B z))).trans (le_of_eq ?_)
  congr 1
  refine pwf_prod_coord (fun p u => lam⁻¹ ^ tokAt h B n sg lab L p u)
    (fun p _ u v huv => ?_) z
  rw [pwf_tokAt_congr h B n sg lab L huv]

/-- The charging bound in coordinates. -/
theorem pwf_charge_coord {B T : ℝ} {D : Finset ℕ} {n : ℕ} {lab : ℕ → ℕ}
    (hlabD : ∀ i < n, lab i ∈ D) (b : ℕ → ℤ) {w : ℕ → ℤ → ℝ}
    (hw : ∀ d ∈ D, IsPermittedCutoff B T d (w d)) (Ch : Finset (ℕ × ℕ))
    (hCh : ∀ c ∈ Ch, c.1 < n ∧ (c.2 = c.1 ∨ c.2 = c.1 + 1)) (z : OmegaB B) :
    cutProd n lab b w (liftΩ B z) ≤ Real.exp (-oaiCharge B T) ^ Ch.card *
      ∏ p : bandSet B, (if (p : ℕ) ∈ coreBand B then chFac lab b Ch p ((z p : ℕ) : ℤ) else 1) := by
  refine (cutProd_le_charge hlabD b hw Ch hCh _).trans (le_of_eq ?_)
  congr 1
  have e1 : ∏ p ∈ coreBand B, chFac lab b Ch p (liftΩ B z) =
      ∏ p ∈ bandSet B, (if p ∈ coreBand B then chFac lab b Ch p (liftΩ B z) else 1) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 (coreBand_sub B)]
  rw [e1]
  refine pwf_prod_coord (fun p u => if p ∈ coreBand B then chFac lab b Ch p u else 1)
    (fun p _ u v huv => ?_) z
  split_ifs
  · exact pwf_chFac_congr lab b Ch huv
  · rfl

/-- The order of integration (OAI, proof of Lemma 16.4), for any predicate `Ret` depending only on
the residues modulo the fixed primes and forcing at most `N` tags:
`E_x [1_{Ret}(x) |E_y K(x ⊕_F y)|] ≤ λ^N exp(−κ(v_C − T√v_C))^{|Ch|} ∏_{p∈S} primeAvg_p`. -/
theorem pwf_main {h : ℕ} {B T : ℝ} {D : Finset ℕ} {n : ℕ} {lab : ℕ → ℕ} (sg : ℕ → Bool)
    (hlabD : ∀ i < n, lab i ∈ D) (hFS : fixedSet B n lab ⊆ bandSet B)
    {w : ℕ → ℤ → ℝ} (hw : ∀ d ∈ D, IsPermittedCutoff B T d (w d))
    (L : Finset (ℕ × PathSpec)) (Ch : Finset (ℕ × ℕ))
    (hCh : ∀ c ∈ Ch, c.1 < n ∧ (c.2 = c.1 ∨ c.2 = c.1 + 1))
    {lam : ℝ} (hlam : 1 ≤ lam) (N : ℕ) (Ret : ℤ → Prop)
    (hRet : ∀ x x', FixedEq (fixedSet B n lab) x x' → (Ret x ↔ Ret x'))
    (htok : ∀ z, Ret z → ∑ p ∈ bandSet B, tokAt h B n sg lab L p z ≤ N) :
    avgΩ B (fun x => tInd (Ret (liftΩ B x)) *
      |avgΩ B (fun y => pwfKer h B n lab (pathOff h sg lab) w L
        (liftΩ B (mergeΩ (fixedSet B n lab) x y)))|) ≤
    lam ^ N * Real.exp (-oaiCharge B T) ^ Ch.card *
      ∏ p ∈ bandSet B, primeAvg h B n sg lab L Ch lam p := by
  have hFF' : fixedSet B n lab ⊆ fixedSet B n lab ∪ coreBand B := Finset.subset_union_left
  have hCF' : coreBand B ⊆ fixedSet B n lab ∪ coreBand B := Finset.subset_union_right
  have hR := pwf_dependsOn hFS Ret hRet
  have hlam0 : 0 < lam := by linarith
  -- (16.6): the absolute value is moved inside the average over the core coordinates `C ∖ F`.
  have step1 : ∀ x : OmegaB B,
      |avgΩ B (fun y => pwfKer h B n lab (pathOff h sg lab) w L
        (liftΩ B (mergeΩ (fixedSet B n lab) x y)))| ≤
      avgΩ B (fun y₁ => |avgΩ B (fun y₂ => pwfKer h B n lab (pathOff h sg lab) w L
        (liftΩ B (mergeΩ (fixedSet B n lab ∪ coreBand B) (mergeΩ (fixedSet B n lab) x y₁)
          y₂)))|) := by
    intro x
    rw [avgΩ_eq_avgΩ_merge (fixedSet B n lab ∪ coreBand B)]
    refine (abs_avgΩ_le B _).trans (le_of_eq ?_)
    congr 1
    funext y₁
    congr 2
    funext y₂
    rw [pwf_mergeΩ_mergeΩ hFF']
  -- The inner average factors over primes; the outer coordinates get positive majorants.
  have step2 : ∀ z : OmegaB B, tInd (Ret (liftΩ B z)) *
      |avgΩ B (fun y => pwfKer h B n lab (pathOff h sg lab) w L
        (liftΩ B (mergeΩ (fixedSet B n lab ∪ coreBand B) z y)))| ≤
      (lam ^ N * Real.exp (-oaiCharge B T) ^ Ch.card) *
        ∏ p : bandSet B, pwfPhi h B n sg lab L Ch lam p ((z p : ℕ) : ℤ) := by
    intro z
    rw [pwf_inner hlabD (pathOff h sg lab) hw L hCF' z, abs_mul, Finset.abs_prod,
      abs_of_nonneg (pwf_cutProd_nonneg hlabD _ hw _)]
    have hRz := pwf_rankin_coord (h := h) sg lab L hlam N Ret htok z
    have hCz := pwf_charge_coord hlabD (pathOff h sg lab) hw Ch hCh z
    have hX0 : 0 ≤ ∏ p : bandSet B,
        |if (p : ℕ) ∈ fixedSet B n lab ∪ coreBand B then
          pwfPsi h B n lab (pathOff h sg lab) L p ((z p : ℕ) : ℤ)
        else ((p : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.range p, pwfPsi h B n lab (pathOff h sg lab) L p a| :=
      Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hT0 : 0 ≤ lam ^ N * ∏ p : bandSet B, lam⁻¹ ^ tokAt h B n sg lab L p ((z p : ℕ) : ℤ) :=
      mul_nonneg (pow_nonneg hlam0.le _)
        (Finset.prod_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 hlam0.le) _)
    calc _ ≤ (lam ^ N * ∏ p : bandSet B, lam⁻¹ ^ tokAt h B n sg lab L p ((z p : ℕ) : ℤ)) *
          ((Real.exp (-oaiCharge B T) ^ Ch.card * ∏ p : bandSet B,
            (if (p : ℕ) ∈ coreBand B then chFac lab (pathOff h sg lab) Ch p ((z p : ℕ) : ℤ)
              else 1)) *
          ∏ p : bandSet B,
            |if (p : ℕ) ∈ fixedSet B n lab ∪ coreBand B then
              pwfPsi h B n lab (pathOff h sg lab) L p ((z p : ℕ) : ℤ)
            else ((p : ℕ) : ℝ)⁻¹ *
              ∑ a ∈ Finset.range p, pwfPsi h B n lab (pathOff h sg lab) L p a|) :=
          mul_le_mul hRz (mul_le_mul_of_nonneg_right hCz hX0)
            (mul_nonneg (pwf_cutProd_nonneg hlabD _ hw _) hX0) hT0
      _ = (lam ^ N * Real.exp (-oaiCharge B T) ^ Ch.card) * ∏ p : bandSet B,
          (lam⁻¹ ^ tokAt h B n sg lab L p ((z p : ℕ) : ℤ) *
            (if (p : ℕ) ∈ coreBand B then chFac lab (pathOff h sg lab) Ch p ((z p : ℕ) : ℤ)
              else 1) *
            |if (p : ℕ) ∈ fixedSet B n lab ∪ coreBand B then
              pwfPsi h B n lab (pathOff h sg lab) L p ((z p : ℕ) : ℤ)
            else ((p : ℕ) : ℝ)⁻¹ *
              ∑ a ∈ Finset.range p, pwfPsi h B n lab (pathOff h sg lab) L p a|) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          ring
      _ = _ := by
          congr 1
          exact Finset.prod_congr rfl fun p _ => pwf_factor_eq h B n sg lab L Ch lam p _
  have e : ∀ p : bandSet B, ((p : ℕ) : ℝ)⁻¹ *
      ∑ a : Fin (p : ℕ), pwfPhi h B n sg lab L Ch lam p ((a : ℕ) : ℤ) =
      primeAvg h B n sg lab L Ch lam p := fun p => by
    rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => pwfPhi h B n sg lab L Ch lam p (a : ℤ)),
      pwf_primeAvg_eq h B n sg lab L Ch lam (bandSet_coe_pos p).ne']
  calc _ ≤ avgΩ B (fun x => tInd (Ret (liftΩ B x)) *
          avgΩ B (fun y₁ => (fun z => |avgΩ B (fun y₂ => pwfKer h B n lab (pathOff h sg lab) w L
            (liftΩ B (mergeΩ (fixedSet B n lab ∪ coreBand B) z y₂)))|)
              (mergeΩ (fixedSet B n lab) x y₁))) :=
        avgΩ_mono B fun x => mul_le_mul_of_nonneg_left (step1 x) (tInd_nonneg' _)
    _ = avgΩ B (fun z => tInd (Ret (liftΩ B z)) *
          |avgΩ B (fun y => pwfKer h B n lab (pathOff h sg lab) w L
            (liftΩ B (mergeΩ (fixedSet B n lab ∪ coreBand B) z y)))|) :=
        (avgΩ_mul_eq_avgΩ_merge (fixedSet B n lab) hR (fun z =>
          |avgΩ B (fun y => pwfKer h B n lab (pathOff h sg lab) w L
            (liftΩ B (mergeΩ (fixedSet B n lab ∪ coreBand B) z y)))|)).symm
    _ ≤ avgΩ B (fun z => (lam ^ N * Real.exp (-oaiCharge B T) ^ Ch.card) *
          ∏ p : bandSet B, pwfPhi h B n sg lab L Ch lam p ((z p : ℕ) : ℤ)) :=
        avgΩ_mono B step2
    _ = (lam ^ N * Real.exp (-oaiCharge B T) ^ Ch.card) * ∏ p : bandSet B,
          ((p : ℕ) : ℝ)⁻¹ * ∑ a : Fin (p : ℕ), pwfPhi h B n sg lab L Ch lam p ((a : ℕ) : ℤ) := by
        rw [avgΩ_const_mul]
        congr 1
        exact avgΩ_prod B (fun p a => pwfPhi h B n sg lab L Ch lam p ((a : ℕ) : ℤ))
    _ = _ := by
        congr 1
        exact (Finset.prod_congr rfl fun p _ => e p).trans
          (Finset.prod_coe_sort (bandSet B) (fun p => primeAvg h B n sg lab L Ch lam p))

/-- OAI Lemma 16.4, factorization part ("Order of integration", "Charging the cutoffs"): the
retained conditional main term of a line and a list is at most
`λ^N exp(−κ(v_C − T√v_C))^{|Ch|} ∏_{p∈S} primeAvg_p`, for any set `Ch` of distinct cutoff
occurrences and any bound `N` on the number of tags on the retained set. -/
theorem mainLL_le_prod_primeAvg {h : ℕ} {B T : ℝ} {D : Finset ℕ} {n : ℕ}
    (hsq : ∀ d ∈ D, Squarefree d) (hband : ∀ d ∈ D, d.primeFactors ⊆ bandSet B)
    (hD0 : ∀ d ∈ D, d ≠ 0)
    (ε : Fin n → Bool) (e : Fin n → D) (w : ℕ → ℤ → ℝ)
    (hw : ∀ d ∈ D, IsPermittedCutoff B T d (w d))
    (L : Finset (ℕ × PathSpec)) (hL : ∀ c ∈ L, c.2.Valid h B (oaiSpecLen B) D)
    (Ch : Finset (ℕ × ℕ)) (hCh : ∀ c ∈ Ch, c.1 < n ∧ (c.2 = c.1 ∨ c.2 = c.1 + 1))
    {lam : ℝ} (hlam : 1 ≤ lam) (N : ℕ)
    (htok : ∀ z : ℤ, Retained h B D ε e z →
      ∑ p ∈ bandSet B, tokAt h B n (extSgn ε) (extLab e) L p z ≤ N) :
    mainLL h B D ε e w L ≤ lam ^ N * Real.exp (-oaiCharge B T) ^ Ch.card *
      ∏ p ∈ bandSet B, primeAvg h B n (extSgn ε) (extLab e) L Ch lam p := by
  have hlabD : ∀ i < n, extLab e i ∈ D := fun i hi => extLab_mem e hi
  have hFS : fixedSet B n (extLab e) ⊆ bandSet B := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hp).1
    exact hband _ (hlabD i (Finset.mem_range.1 hi)) hpi
  have hK : ∀ u : ℤ, lineKernel B h w ε e u * listInd h (pathOff h (extSgn ε) (extLab e)) L u =
      pwfKer h B n (extLab e) (pathOff h (extSgn ε) (extLab e)) w L u := by
    intro u
    rw [lineKernel_eq_cutProd_mul hband hD0, listInd_eq_prod_listFac hsq hband _ L hL]
    rfl
  have hmain : mainLL h B D ε e w L = avgΩ B (fun x => tInd (Retained h B D ε e (liftΩ B x)) *
      |avgΩ B (fun y => pwfKer h B n (extLab e) (pathOff h (extSgn ε) (extLab e)) w L
        (liftΩ B (mergeΩ (fixedSet B n (extLab e)) x y)))|) := by
    unfold mainLL
    simp only [hK]
  rw [hmain]
  exact pwf_main (extSgn ε) hlabD hFS hw L Ch hCh hlam N (Retained h B D ε e)
    (fun x x' hx => retained_congr h B D hsq ε e hx) htok

end

end GelfondSarnak.Morphic
