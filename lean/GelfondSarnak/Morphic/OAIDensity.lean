import GelfondSarnak.Morphic.OAISpec
import GelfondSarnak.Morphic.OAITraceNumerics

/-!
# Density of the deleted set: OAI Lemma 13.4

OAI, Lemma 13.4: `P(n ∉ Y) ≤ P₀^{−1+o(1)}` (13.3). Proof in the preprint: "It suffices to count
all qualifying specifications. For fixed edge labels, signs, and suffix, its displacement
`D = z_m − z_{i₀−1}` is nonzero because the path vertices are distinct ... Sum the extra prime
first ... The support weight for the remaining distinct edge primes is the product of their
reciprocals."

The Lean proof follows this union bound with one change in the bookkeeping of repeated edge
primes: instead of partitions of the at most `LJ` edge-prime slots into equality classes, the
labels are summed one at a time, and a label `d` contributes only its primes not yet used,
`∑_{d∈D} ∏_{q ∣ d, q ∉ U} q⁻¹ ≤ (|U| + 1)^J ∏_{q∈S} (1 + q⁻¹)` (`sum_new_primes_le`). Both give
`exp(O(LJ log B))`.

* `resAvg_qualInd_le`: `P(σ qualifies) ≤ ∏_{q∈Π} q⁻¹` ("in the latter case its measure is
  `∏_{q∈Π} q⁻¹`");
* `sum_inv_bandSet_dvd_le`: `∑_{p∈S, p∣D} 1/p ≤ log|D| / (log P₀ · P₀)`;
* `density_raw`: the union bound
  `P(n ∉ Y) ≤ L² 2^L ((LJ + 1)^J ∏_{q∈S}(1 + q⁻¹))^L log(Z_max) / (log P₀ · P₀)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Filter
open scoped BigOperators

/-! ### Counting label supports -/

/-- `#{A ⊆ U : |A| ≤ J} ≤ (|U| + 1)^J`. -/
theorem card_powerset_le_le (U : Finset ℕ) (J : ℕ) :
    ((U.powerset.filter fun A => A.card ≤ J).card : ℝ) ≤ ((U.card : ℝ) + 1) ^ J := by
  have hsub : U.powerset.filter (fun A => A.card ≤ J) ⊆
      (Finset.range (J + 1)).biUnion fun k => U.powersetCard k := by
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    exact Finset.mem_biUnion.2 ⟨A.card, Finset.mem_range.2 (by omega),
      Finset.mem_powersetCard.2 ⟨hA.1, rfl⟩⟩
  calc ((U.powerset.filter fun A => A.card ≤ J).card : ℝ)
      ≤ (((Finset.range (J + 1)).biUnion fun k => U.powersetCard k).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (J + 1), ((U.powersetCard k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (J + 1), (U.card : ℝ) ^ k * 1 ^ (J - k) * (J.choose k : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.card_powersetCard, one_pow, mul_one]
        have h1 : ((U.card.choose k : ℕ) : ℝ) ≤ (U.card : ℝ) ^ k := by
          exact_mod_cast Nat.choose_le_pow U.card k
        have h2 : (1 : ℝ) ≤ (J.choose k : ℝ) := by
          exact_mod_cast Nat.choose_pos (by have := Finset.mem_range.1 hk; omega)
        have h3 : (0 : ℝ) ≤ (U.card : ℝ) ^ k := by positivity
        nlinarith
    _ = ((U.card : ℝ) + 1) ^ J := (add_pow _ _ _).symm

/-- Admissible labels: squarefree, prime factors in `S`, at most `J` of them. -/
def LabelsOK (B : ℝ) (D : Finset ℕ) (J : ℕ) : Prop :=
  ∀ d ∈ D, Squarefree d ∧ d.primeFactors ⊆ bandSet B ∧ d.primeFactors.card ≤ J

/-- Summing a label over `D`, counting only its primes outside a set `U` of already used primes:
`∑_{d∈D} ∏_{q ∣ d, q ∉ U} q⁻¹ ≤ (|U| + 1)^J ∏_{q∈S} (1 + q⁻¹)`. -/
theorem sum_new_primes_le {B : ℝ} {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J)
    (U : Finset ℕ) :
    ∑ d ∈ D, ∏ q ∈ d.primeFactors \ U, (q : ℝ)⁻¹ ≤
      ((U.card : ℝ) + 1) ^ J * ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹) := by
  set f : ℕ → Finset ℕ × Finset ℕ := fun d => (d.primeFactors ∩ U, d.primeFactors \ U)
  have hinj : Set.InjOn f D := by
    intro d hd d' hd' hdd
    simp only [f, Prod.mk.injEq] at hdd
    have : d.primeFactors = d'.primeFactors := by
      rw [← Finset.sdiff_union_inter d.primeFactors U,
        ← Finset.sdiff_union_inter d'.primeFactors U, hdd.1, hdd.2]
    rw [← Nat.prod_primeFactors_of_squarefree (hD d hd).1,
      ← Nat.prod_primeFactors_of_squarefree (hD d' hd').1, this]
  set T := (U.powerset.filter fun A => A.card ≤ J) ×ˢ (bandSet B).powerset with hT
  have himg : D.image f ⊆ T := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    simp only [T, f, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨Finset.inter_subset_right, ?_⟩, Finset.sdiff_subset.trans (hD d hd).2.1⟩
    exact (Finset.card_le_card Finset.inter_subset_left).trans (hD d hd).2.2
  have hnn : ∀ x : Finset ℕ × Finset ℕ, 0 ≤ ∏ q ∈ x.2, (q : ℝ)⁻¹ :=
    fun x => Finset.prod_nonneg fun q _ => by positivity
  calc ∑ d ∈ D, ∏ q ∈ d.primeFactors \ U, (q : ℝ)⁻¹
      = ∑ x ∈ D.image f, ∏ q ∈ x.2, (q : ℝ)⁻¹ := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ x ∈ T, ∏ q ∈ x.2, (q : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun x _ _ => hnn x
    _ = ((U.powerset.filter fun A => A.card ≤ J).card : ℝ) *
          ∑ C ∈ (bandSet B).powerset, ∏ q ∈ C, (q : ℝ)⁻¹ := by
        rw [hT, Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((U.card : ℝ) + 1) ^ J * ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹) := by
        rw [Finset.prod_one_add]
        exact mul_le_mul_of_nonneg_right (card_powerset_le_le U J)
          (Finset.sum_nonneg fun C _ => Finset.prod_nonneg fun q _ => by positivity)

/-- The prime support of a tuple of labels. -/
def labSupp {m : ℕ} {D : Finset ℕ} (e : Fin m → D) : Finset ℕ :=
  Finset.univ.biUnion fun i => (e i : ℕ).primeFactors

theorem labSupp_cons {n : ℕ} {D : Finset ℕ} (d : D) (e : Fin n → D) :
    labSupp (Fin.cons d e : Fin (n + 1) → D) = (d : ℕ).primeFactors ∪ labSupp e := by
  ext q
  simp [labSupp, Fin.exists_fin_succ, and_or_left]

theorem card_labSupp_le {n : ℕ} {B : ℝ} {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J)
    (e : Fin n → D) : (labSupp e).card ≤ n * J := by
  calc (labSupp e).card ≤ ∑ i : Fin n, ((e i : ℕ).primeFactors).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, J := Finset.sum_le_sum fun i _ => (hD _ (e i).2).2.2
    _ = n * J := by simp

/-- `∑_{e ∈ D^m} ∏_{q∈Π(e)} q⁻¹ ≤ ((mJ + 1)^J ∏_{q∈S} (1 + q⁻¹))^m`: the support weight of the
edge primes, summed over all label tuples of length `m`. -/
theorem sum_labSupp_le {B : ℝ} {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J) :
    ∀ m : ℕ, ∑ e : Fin m → D, ∏ q ∈ labSupp e, (q : ℝ)⁻¹ ≤
      ((((m * J : ℕ) : ℝ) + 1) ^ J * ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹)) ^ m
  | 0 => by simp [labSupp]
  | n + 1 => by
    set E := ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹) with hE
    have hE0 : 0 ≤ E := Finset.prod_nonneg fun q _ => by positivity
    have ih := sum_labSupp_le hD n
    set X : ℕ → ℝ := fun k => ((((k * J : ℕ) : ℝ) + 1) ^ J * E) with hX
    have hXmono : X n ≤ X (n + 1) := by
      simp only [X]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ J) hE0
      have : n * J ≤ (n + 1) * J := Nat.mul_le_mul_right J (Nat.le_succ n)
      have : ((n * J : ℕ) : ℝ) ≤ (((n + 1) * J : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hX0 : 0 ≤ X n := by simp only [X]; positivity
    have hstep : ∀ e' : Fin n → D,
        ∑ d : D, ∏ q ∈ labSupp (Fin.cons d e' : Fin (n + 1) → D), (q : ℝ)⁻¹ ≤
          X (n + 1) * ∏ q ∈ labSupp e', (q : ℝ)⁻¹ := by
      intro e'
      have hP0 : 0 ≤ ∏ q ∈ labSupp e', (q : ℝ)⁻¹ := Finset.prod_nonneg fun q _ => by positivity
      calc ∑ d : D, ∏ q ∈ labSupp (Fin.cons d e' : Fin (n + 1) → D), (q : ℝ)⁻¹
          = ∑ d : D, (∏ q ∈ labSupp e', (q : ℝ)⁻¹) *
              ∏ q ∈ (d : ℕ).primeFactors \ labSupp e', (q : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [labSupp_cons, Finset.union_comm, ← Finset.union_sdiff_self_eq_union,
              Finset.prod_union Finset.disjoint_sdiff]
        _ = (∏ q ∈ labSupp e', (q : ℝ)⁻¹) *
              ∑ d ∈ D, ∏ q ∈ d.primeFactors \ labSupp e', (q : ℝ)⁻¹ := by
            rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_coe_sort D (fun d => ∏ q ∈ d.primeFactors \ labSupp e', (q : ℝ)⁻¹)
        _ ≤ (∏ q ∈ labSupp e', (q : ℝ)⁻¹) * ((((labSupp e').card : ℝ) + 1) ^ J * E) :=
            mul_le_mul_of_nonneg_left (sum_new_primes_le hD _) hP0
        _ ≤ (∏ q ∈ labSupp e', (q : ℝ)⁻¹) * X (n + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hP0
            simp only [X]
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ J) hE0
            have h1 := card_labSupp_le hD e'
            have h2 : n * J ≤ (n + 1) * J := Nat.mul_le_mul_right J (Nat.le_succ n)
            have : ((labSupp e').card : ℝ) ≤ (((n + 1) * J : ℕ) : ℝ) := by
              exact_mod_cast h1.trans h2
            linarith
        _ = X (n + 1) * ∏ q ∈ labSupp e', (q : ℝ)⁻¹ := mul_comm _ _
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => (D : Type))).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    calc ∑ e' : Fin n → D, ∑ d : D,
          ∏ q ∈ labSupp ((Fin.consEquiv fun _ : Fin (n + 1) => (D : Type)) (d, e')), (q : ℝ)⁻¹
        ≤ ∑ e' : Fin n → D, X (n + 1) * ∏ q ∈ labSupp e', (q : ℝ)⁻¹ :=
          Finset.sum_le_sum fun e' _ => hstep e'
      _ = X (n + 1) * ∑ e' : Fin n → D, ∏ q ∈ labSupp e', (q : ℝ)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ X (n + 1) * X n ^ n :=
          mul_le_mul_of_nonneg_left ih (by simp only [X]; positivity)
      _ ≤ X (n + 1) * X (n + 1) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hXmono n) (by simp only [X]; positivity)
      _ = X (n + 1) ^ (n + 1) := by ring

/-! ### Qualification probabilities -/

open Classical in
/-- The indicator of qualification at `x`. -/
def qualInd (h : ℕ) (σ : PathSpec) (x : ℤ) : ℝ := if σ.Qual h x then 1 else 0

theorem qualInd_nonneg (h : ℕ) (σ : PathSpec) (x : ℤ) : 0 ≤ qualInd h σ x := by
  unfold qualInd; split_ifs <;> norm_num

/-- The edge primes of a valid specification. -/
theorem PathSpec.supp_eq (σ : PathSpec) :
    σ.supp = insert σ.p ((Finset.range σ.m).biUnion fun i => (σ.lab i).primeFactors) := rfl

theorem PathSpec.p_not_mem_edges (h : ℕ) {B : ℝ} {L : ℕ} {D : Finset ℕ} {σ : PathSpec}
    (hV : σ.Valid h B L D) :
    σ.p ∉ (Finset.range σ.m).biUnion fun i => (σ.lab i).primeFactors := by
  intro hp
  obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.1 hp
  exact hV.2.2.2.2.2.1 i (Finset.mem_range.1 hi) (Nat.dvd_of_mem_primeFactors hpi)

/-- "The cylinder is either empty or fixes one residue at each prime in `Π`; in the latter case
its measure is `∏_{q∈Π} q⁻¹`": `P(σ qualifies) ≤ ∏_{q∈Π} q⁻¹`. -/
theorem resAvg_qualInd_le {B : ℝ} (h : ℕ) {L : ℕ} {D : Finset ℕ}
    (hD : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) {σ : PathSpec} (hV : σ.Valid h B L D) :
    resAvg B (qualInd h σ) ≤ ∏ q ∈ σ.supp, (q : ℝ)⁻¹ := by
  classical
  have hsupp : σ.supp ⊆ bandSet B := by
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hV.2.2.2.2.1
    · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.1 hq
      exact hD _ (hV.2.2.1 i (Finset.mem_range.1 hi)) hqi
  set c : ℕ → ℤ := fun q =>
    if hq : ∃ i, i < σ.m ∧ q ∈ (σ.lab i).primeFactors then σ.off h hq.choose else 0 with hc
  have hpt : ∀ x, qualInd h σ x ≤
      ∏ q ∈ σ.supp, (if (q : ℤ) ∣ x + c q then (1 : ℝ) else 0) := by
    intro x
    unfold qualInd
    split_ifs with hQ
    · rw [Finset.prod_eq_one]
      intro q hq
      suffices hq' : (q : ℤ) ∣ x + c q by simp [hq']
      by_cases hex : ∃ i, i < σ.m ∧ q ∈ (σ.lab i).primeFactors
      · simp only [c, hex, ↓reduceDIte]
        have hspec := hex.choose_spec
        exact (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mem_primeFactors hspec.2)).trans
          (hQ.2 _ hspec.1)
      · simp only [c, hex, ↓reduceDIte, add_zero]
        rcases Finset.mem_insert.1 hq with rfl | hq'
        · exact hQ.1
        · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.1 hq'
          exact absurd ⟨i, Finset.mem_range.1 hi, hqi⟩ hex
    · exact Finset.prod_nonneg fun q _ => by split_ifs <;> norm_num
  calc resAvg B (qualInd h σ)
      ≤ resAvg B (fun x => ∏ q ∈ σ.supp, (if (q : ℤ) ∣ x + c q then (1 : ℝ) else 0)) :=
        resAvg_mono B hpt
    _ ≤ ∏ q ∈ σ.supp, (q : ℝ)⁻¹ :=
        resAvg_prod_dvd_le B hsupp (fun q x => if (q : ℤ) ∣ x + c q then (1 : ℝ) else 0) c
          (fun q _ x => by split_ifs <;> norm_num) (fun q _ x => le_rfl)

/-- `∑_{p∈S, p∣Z} 1/p ≤ log|Z| / (log P₀ · P₀)` for `Z ≠ 0`: the number of such primes is at most
`log|Z| / log P₀`, each exceeds `P₀`. -/
theorem sum_inv_bandSet_dvd_le {B : ℝ} (hB : 1 ≤ B) {Z : ℤ} (hZ : Z ≠ 0) :
    ∑ p ∈ (bandSet B).filter (fun p : ℕ => (p : ℤ) ∣ Z), (p : ℝ)⁻¹ ≤
      Real.log |(Z : ℝ)| / (B ^ (1 - oaiEps) * oaiP0 B) := by
  set F := (bandSet B).filter (fun p : ℕ => (p : ℤ) ∣ Z) with hF
  have hP0pos : 0 < oaiP0 B := Real.exp_pos _
  have hgt : ∀ p ∈ F, oaiP0 B < p := fun p hp => by
    have hp' := (Finset.mem_filter.1 hp).1
    have hlog : B ^ (1 - oaiEps) < Real.log p ∧ p.Prime := by
      rcases Finset.mem_union.mp hp' with h | h
      · obtain ⟨-, hpr, h1, -⟩ := Finset.mem_filter.mp h
        refine ⟨lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hB ?_) h1, hpr⟩
        unfold oaiEta oaiEps; norm_num
      · obtain ⟨-, hpr, h1, -⟩ := Finset.mem_filter.mp h
        exact ⟨h1, hpr⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hlog.2.pos
    unfold oaiP0
    calc Real.exp (B ^ (1 - oaiEps)) < Real.exp (Real.log p) := Real.exp_lt_exp.mpr hlog.1
      _ = p := Real.exp_log hp0
  -- the product of the primes in `F` divides `Z`
  have hprime : ∀ p ∈ F, p.Prime := fun p hp => bandSet_prime (Finset.mem_filter.1 hp).1
  have hdvd : (∏ p ∈ F, p) ∣ Z.natAbs := by
    refine Finset.prod_primes_dvd _ (fun p hp => (hprime p hp).prime) fun p hp => ?_
    have := (Finset.mem_filter.1 hp).2
    exact Int.natAbs_dvd_natAbs.2 this |>.trans (by simp)
  have hle : (∏ p ∈ F, (p : ℝ)) ≤ |(Z : ℝ)| := by
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hZ) hdvd
    have h2 : ((∏ p ∈ F, p : ℕ) : ℝ) ≤ (Z.natAbs : ℝ) := by exact_mod_cast this
    rw [Nat.cast_natAbs, Int.cast_abs] at h2
    push_cast at h2
    exact h2
  have hpow : oaiP0 B ^ F.card ≤ ∏ p ∈ F, (p : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hP0pos.le) fun p hp => (hgt p hp).le
  have hlogP0 : Real.log (oaiP0 B) = B ^ (1 - oaiEps) := by unfold oaiP0; exact Real.log_exp _
  have hBpos : 0 < B ^ (1 - oaiEps) := Real.rpow_pos_of_pos (by linarith) _
  have hcard : (F.card : ℝ) * B ^ (1 - oaiEps) ≤ Real.log |(Z : ℝ)| := by
    have hZpos : 0 < |(Z : ℝ)| := abs_pos.2 (by exact_mod_cast hZ)
    have h1 : Real.log (oaiP0 B ^ F.card) ≤ Real.log |(Z : ℝ)| :=
      Real.log_le_log (pow_pos hP0pos _) (hpow.trans hle)
    rwa [Real.log_pow, hlogP0] at h1
  calc ∑ p ∈ F, (p : ℝ)⁻¹ ≤ ∑ _p ∈ F, (oaiP0 B)⁻¹ :=
        Finset.sum_le_sum fun p hp => inv_anti₀ hP0pos (hgt p hp).le
    _ = F.card / oaiP0 B := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ Real.log |(Z : ℝ)| / (B ^ (1 - oaiEps) * oaiP0 B) := by
        rw [div_le_div_iff₀ hP0pos (mul_pos hBpos hP0pos)]
        nlinarith

/-! ### The union bound -/

/-- The specification with length `m`, signs `ε`, labels `e` (given on `Fin m`), extra prime `p`
and suffix index `i0`. -/
def specOf {D : Finset ℕ} (m : ℕ) (ε : Fin m → Bool) (e : Fin m → D) (p i0 : ℕ) : PathSpec :=
  ⟨m, fun i => if hi : i < m then ε ⟨i, hi⟩ else false,
    fun i => if hi : i < m then (e ⟨i, hi⟩ : ℕ) else 0, p, i0⟩

theorem specOf_edges {D : Finset ℕ} (m : ℕ) (ε : Fin m → Bool) (e : Fin m → D) (p i0 : ℕ) :
    ((Finset.range (specOf m ε e p i0).m).biUnion
      fun i => ((specOf m ε e p i0).lab i).primeFactors) = labSupp e := by
  ext q
  simp only [specOf, labSupp, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hq⟩
    simp only [hi, ↓reduceDIte] at hq
    exact ⟨⟨i, hi⟩, hq⟩
  · rintro ⟨i, hq⟩
    exact ⟨i, i.2, by simp only [i.2, ↓reduceDIte]; exact hq⟩

/-- Specifications agreeing in length, extra prime, suffix index, and in signs and labels below
the length, are valid and qualify together. -/
theorem PathSpec.valid_qual_congr (h : ℕ) {B : ℝ} {L : ℕ} {D : Finset ℕ} {σ τ : PathSpec}
    (hm : σ.m = τ.m) (hp : σ.p = τ.p) (hi0 : σ.i0 = τ.i0)
    (hs : ∀ i < σ.m, σ.sgn i = τ.sgn i) (hl : ∀ i < σ.m, σ.lab i = τ.lab i)
    (hV : σ.Valid h B L D) {x : ℤ} (hQ : σ.Qual h x) : τ.Valid h B L D ∧ τ.Qual h x := by
  have hoff : ∀ j ≤ σ.m, σ.off h j = τ.off h j := fun j hj =>
    pathOff_congr h σ.sgn σ.lab j (fun i hi => hs i (by omega)) (fun i hi => hl i (by omega))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hV
  refine ⟨⟨hm ▸ h1, hm ▸ h2, fun i hi => ?_, fun j hj k hk hjk => ?_, hp ▸ h5,
    fun i hi => ?_, hi0 ▸ hm ▸ h7, ?_⟩, ?_, fun i hi => ?_⟩
  · rw [← hl i (hm ▸ hi)]; exact h3 i (hm ▸ hi)
  · rw [← hoff j (hm ▸ hj), ← hoff k (hm ▸ hk)] at hjk
    exact h4 j (hm ▸ hj) k (hm ▸ hk) hjk
  · rw [← hl i (hm ▸ hi), ← hp]; exact h6 i (hm ▸ hi)
  · rw [← hm, ← hi0, ← hoff _ le_rfl, ← hoff _ h7.le, ← hp]; exact h8
  · rw [← hp]; exact hQ.1
  · rw [← hl i (hm ▸ hi), ← hoff i (by rw [hm]; exact hi.le)]; exact hQ.2 i (hm ▸ hi)

open Classical in
/-- A term of the union bound over specifications. -/
def unionTerm (h : ℕ) (B : ℝ) (L : ℕ) (D : Finset ℕ) (m : ℕ) (ε : Fin m → Bool) (e : Fin m → D)
    (i0 p : ℕ) (x : ℤ) : ℝ :=
  if (specOf m ε e p i0).Valid h B L D then qualInd h (specOf m ε e p i0) x else 0

theorem unionTerm_nonneg (h : ℕ) (B : ℝ) (L : ℕ) (D : Finset ℕ) (m : ℕ) (ε : Fin m → Bool)
    (e : Fin m → D) (i0 p : ℕ) (x : ℤ) : 0 ≤ unionTerm h B L D m ε e i0 p x := by
  unfold unionTerm; split_ifs
  · exact qualInd_nonneg _ _ _
  · exact le_rfl

/-- "It suffices to count all qualifying specifications": pointwise union bound for `1_{Y^c}`. -/
theorem ind_compl_oaiY_le (h : ℕ) (B : ℝ) (D : Finset ℕ) (x : ℤ) :
    (oaiY B h D)ᶜ.indicator (fun _ => (1 : ℝ)) x ≤
      ∑ m ∈ Finset.Icc 1 (oaiSpecLen B), ∑ ε : Fin m → Bool, ∑ e : Fin m → D,
        ∑ i0 ∈ Finset.range m, ∑ p ∈ bandSet B, unionTerm h B (oaiSpecLen B) D m ε e i0 p x := by
  have hnn : ∀ m (ε : Fin m → Bool) (e : Fin m → D) i0 p,
      0 ≤ unionTerm h B (oaiSpecLen B) D m ε e i0 p x :=
    fun m ε e i0 p => unionTerm_nonneg _ _ _ _ _ _ _ _ _ _
  by_cases hx : x ∈ oaiY B h D
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
    exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun ε _ => Finset.sum_nonneg
      fun e _ => Finset.sum_nonneg fun i0 _ => Finset.sum_nonneg fun p _ => hnn m ε e i0 p
  · rw [Set.indicator_of_mem (Set.mem_compl hx)]
    have hx' : ∃ σ : PathSpec, σ.Valid h B (oaiSpecLen B) D ∧
        σ.Primitive h B (oaiSpecLen B) D ∧ σ.Qual h x := by
      unfold oaiY at hx
      simp only [Set.mem_ofPred_eq, not_forall, not_not] at hx
      obtain ⟨σ, hV, hP, hQ⟩ := hx
      exact ⟨σ, hV, hP, hQ⟩
    obtain ⟨σ, hV, -, hQ⟩ := hx'
    set m := σ.m with hm
    set ε : Fin m → Bool := fun i => σ.sgn i with hε
    set e : Fin m → D := fun i => ⟨σ.lab i, hV.2.2.1 i i.2⟩ with he
    have hτ := PathSpec.valid_qual_congr h (σ := σ) (τ := specOf m ε e σ.p σ.i0) rfl rfl rfl
      (fun i hi => by simp [specOf, hi, ε, m]) (fun i hi => by simp [specOf, hi, e, m]) hV hQ
    have hone : unionTerm h B (oaiSpecLen B) D m ε e σ.i0 σ.p x = 1 := by
      unfold unionTerm qualInd
      simp only [hτ.1, hτ.2, ↓reduceIte]
    have hm1 : m ∈ Finset.Icc 1 (oaiSpecLen B) := Finset.mem_Icc.2 ⟨hV.1, hV.2.1⟩
    have hi0 : σ.i0 ∈ Finset.range m := Finset.mem_range.2 hV.2.2.2.2.2.2.1
    have hp : σ.p ∈ bandSet B := hV.2.2.2.2.1
    calc (1 : ℝ) = unionTerm h B (oaiSpecLen B) D m ε e σ.i0 σ.p x := hone.symm
      _ ≤ ∑ p ∈ bandSet B, unionTerm h B (oaiSpecLen B) D m ε e σ.i0 p x :=
          Finset.single_le_sum (fun p _ => hnn m ε e σ.i0 p) hp
      _ ≤ ∑ i0 ∈ Finset.range m, ∑ p ∈ bandSet B, unionTerm h B (oaiSpecLen B) D m ε e i0 p x :=
          Finset.single_le_sum (f := fun i0 => ∑ p ∈ bandSet B,
            unionTerm h B (oaiSpecLen B) D m ε e i0 p x)
            (fun i0 _ => Finset.sum_nonneg fun p _ => hnn m ε e i0 p) hi0
      _ ≤ ∑ e' : Fin m → D, ∑ i0 ∈ Finset.range m, ∑ p ∈ bandSet B,
            unionTerm h B (oaiSpecLen B) D m ε e' i0 p x :=
          Finset.single_le_sum (f := fun e' : Fin m → D => ∑ i0 ∈ Finset.range m,
            ∑ p ∈ bandSet B, unionTerm h B (oaiSpecLen B) D m ε e' i0 p x)
            (fun e' _ => Finset.sum_nonneg fun i0 _ => Finset.sum_nonneg fun p _ =>
              hnn m ε e' i0 p) (Finset.mem_univ e)
      _ ≤ ∑ ε' : Fin m → Bool, ∑ e' : Fin m → D, ∑ i0 ∈ Finset.range m, ∑ p ∈ bandSet B,
            unionTerm h B (oaiSpecLen B) D m ε' e' i0 p x :=
          Finset.single_le_sum (f := fun ε' : Fin m → Bool => ∑ e' : Fin m → D,
            ∑ i0 ∈ Finset.range m, ∑ p ∈ bandSet B,
              unionTerm h B (oaiSpecLen B) D m ε' e' i0 p x)
            (fun ε' _ => Finset.sum_nonneg fun e' _ => Finset.sum_nonneg fun i0 _ =>
              Finset.sum_nonneg fun p _ => hnn m ε' e' i0 p) (Finset.mem_univ ε)
      _ ≤ _ :=
          Finset.single_le_sum (f := fun m' => ∑ ε' : Fin m' → Bool, ∑ e' : Fin m' → D,
            ∑ i0 ∈ Finset.range m', ∑ p ∈ bandSet B,
              unionTerm h B (oaiSpecLen B) D m' ε' e' i0 p x)
            (fun m' _ => Finset.sum_nonneg fun ε' _ => Finset.sum_nonneg fun e' _ =>
              Finset.sum_nonneg fun i0 _ => Finset.sum_nonneg fun p _ => hnn m' ε' e' i0 p) hm1

/-- `|z_j − z_k| ≤ ∑_{i<m} h e_i` for `k ≤ j ≤ m`. -/
theorem abs_pathOff_sub_le (h : ℕ) (ε : ℕ → Bool) (e : ℕ → ℕ) {k j m : ℕ} (hkj : k ≤ j)
    (hjm : j ≤ m) :
    |(pathOff h ε e j - pathOff h ε e k : ℤ)| ≤ ∑ i ∈ Finset.range m, (h : ℤ) * e i := by
  have hsub : pathOff h ε e j - pathOff h ε e k =
      ∑ i ∈ Finset.Ico k j, oaiSgn (ε i) * (h : ℤ) * (e i : ℤ) := by
    unfold pathOff
    rw [Finset.sum_Ico_eq_sub _ hkj]
  rw [hsub]
  calc |∑ i ∈ Finset.Ico k j, oaiSgn (ε i) * (h : ℤ) * (e i : ℤ)|
      ≤ ∑ i ∈ Finset.Ico k j, |oaiSgn (ε i) * (h : ℤ) * (e i : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.Ico k j, (h : ℤ) * e i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_mul]
        have : |oaiSgn (ε i)| = 1 := by cases ε i <;> simp [oaiSgn]
        rw [this, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ ∑ i ∈ Finset.range m, (h : ℤ) * e i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
        intro i hi
        rw [Finset.mem_Ico] at hi
        exact Finset.mem_range.2 (by omega)

/-- "Sum the extra prime first, keeping these numerical edge labels fixed": for fixed length,
signs, labels and suffix index,
`∑_{p∈S} P(valid and qualifying) ≤ ∏_{q∈Π(e)} q⁻¹ · log Z_max / (log P₀ · P₀)`. -/
theorem sum_p_unionTerm_le {B : ℝ} (hB : 1 ≤ B) (h : ℕ) {L : ℕ} {D : Finset ℕ}
    (hDS : ∀ d ∈ D, d.primeFactors ⊆ bandSet B) {Zmax : ℝ} (hZ1 : 1 ≤ Zmax)
    (hZmax : ∀ d ∈ D, (L : ℝ) * h * d ≤ Zmax) {m : ℕ} (hm : m ≤ L)
    (ε : Fin m → Bool) (e : Fin m → D) (i0 : ℕ) :
    ∑ p ∈ bandSet B, resAvg B (unionTerm h B L D m ε e i0 p) ≤
      (∏ q ∈ labSupp e, (q : ℝ)⁻¹) * (Real.log Zmax / (B ^ (1 - oaiEps) * oaiP0 B)) := by
  classical
  set P := ∏ q ∈ labSupp e, (q : ℝ)⁻¹ with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun q _ => by positivity
  have hBpos : 0 < B ^ (1 - oaiEps) * oaiP0 B :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
  have hΛ0 : 0 ≤ Real.log Zmax / (B ^ (1 - oaiEps) * oaiP0 B) :=
    div_nonneg (Real.log_nonneg hZ1) hBpos.le
  -- the displacement does not depend on `p`
  set sg : ℕ → Bool := fun i => if hi : i < m then ε ⟨i, hi⟩ else false
  set lb : ℕ → ℕ := fun i => if hi : i < m then (e ⟨i, hi⟩ : ℕ) else 0
  set Z : ℤ := pathOff h sg lb m - pathOff h sg lb i0 with hZ
  have hoff : ∀ p j, (specOf m ε e p i0).off h j = pathOff h sg lb j := fun p j => rfl
  have hterm : ∀ p ∈ bandSet B, resAvg B (unionTerm h B L D m ε e i0 p) ≤
      (if (p : ℤ) ∣ Z then (p : ℝ)⁻¹ else 0) * P := by
    intro p _
    by_cases hV : (specOf m ε e p i0).Valid h B L D
    · have hfun : unionTerm h B L D m ε e i0 p = qualInd h (specOf m ε e p i0) := by
        funext x; unfold unionTerm; simp only [hV, ↓reduceIte]
      have hdvd : (p : ℤ) ∣ Z := by
        have := hV.2.2.2.2.2.2.2
        rwa [hoff, hoff] at this
      rw [hfun]
      simp only [hdvd, ↓reduceIte]
      have hDS' : ∀ d ∈ D, d.primeFactors ⊆ bandSet B := hDS
      calc resAvg B (qualInd h (specOf m ε e p i0))
          ≤ ∏ q ∈ (specOf m ε e p i0).supp, (q : ℝ)⁻¹ := resAvg_qualInd_le h hDS' hV
        _ = (p : ℝ)⁻¹ * P := by
            rw [PathSpec.supp_eq, Finset.prod_insert (PathSpec.p_not_mem_edges h hV),
              specOf_edges]
            rfl
    · have hfun : unionTerm h B L D m ε e i0 p = fun _ => 0 := by
        funext x; unfold unionTerm; simp only [hV, ↓reduceIte]
      rw [hfun]
      have : resAvg B (fun _ => (0 : ℝ)) = 0 := by simp [resAvg]
      rw [this]
      exact mul_nonneg (by split_ifs <;> positivity) hP0
  by_cases hex : ∃ p ∈ bandSet B, (specOf m ε e p i0).Valid h B L D
  · obtain ⟨p₀, -, hV₀⟩ := hex
    have hm1 : 1 ≤ m := hV₀.1
    have hi0 : i0 < m := hV₀.2.2.2.2.2.2.1
    have hZ0 : Z ≠ 0 := by
      intro h0
      have := hV₀.2.2.2.1 m le_rfl i0 hi0.le (by rw [hoff, hoff]; omega)
      omega
    have hZle : |(Z : ℝ)| ≤ Zmax := by
      have h1 := abs_pathOff_sub_le h sg lb hi0.le (le_refl m)
      have h1' : |(Z : ℝ)| ≤ ∑ i ∈ Finset.range m, (h : ℝ) * lb i := by
        rw [← Int.cast_abs]; exact_mod_cast h1
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hm1.trans hm
      have h2 : ∀ i ∈ Finset.range m, (h : ℝ) * lb i ≤ Zmax / L := by
        intro i hi
        have hi' := Finset.mem_range.1 hi
        have hlb : lb i = (e ⟨i, hi'⟩ : ℕ) := by simp only [lb, hi', ↓reduceDIte]
        rw [hlb, le_div_iff₀ (by linarith)]
        have := hZmax _ (e ⟨i, hi'⟩).2
        linarith
      calc |(Z : ℝ)| ≤ ∑ i ∈ Finset.range m, (h : ℝ) * lb i := h1'
        _ ≤ ∑ _i ∈ Finset.range m, Zmax / L := Finset.sum_le_sum h2
        _ = m * (Zmax / L) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ L * (Zmax / L) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ?_
            exact div_nonneg (by linarith) (by linarith)
        _ = Zmax := by field_simp
    have hZpos : 0 < |(Z : ℝ)| := abs_pos.2 (by exact_mod_cast hZ0)
    calc ∑ p ∈ bandSet B, resAvg B (unionTerm h B L D m ε e i0 p)
        ≤ ∑ p ∈ bandSet B, (if (p : ℤ) ∣ Z then (p : ℝ)⁻¹ else 0) * P :=
          Finset.sum_le_sum hterm
      _ = P * ∑ p ∈ (bandSet B).filter (fun p : ℕ => (p : ℤ) ∣ Z), (p : ℝ)⁻¹ := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> ring
      _ ≤ P * (Real.log |(Z : ℝ)| / (B ^ (1 - oaiEps) * oaiP0 B)) :=
          mul_le_mul_of_nonneg_left (sum_inv_bandSet_dvd_le hB hZ0) hP0
      _ ≤ P * (Real.log Zmax / (B ^ (1 - oaiEps) * oaiP0 B)) := by
          refine mul_le_mul_of_nonneg_left ?_ hP0
          exact div_le_div_of_nonneg_right (Real.log_le_log hZpos hZle) hBpos.le
  · push Not at hex
    calc ∑ p ∈ bandSet B, resAvg B (unionTerm h B L D m ε e i0 p)
        = ∑ p ∈ bandSet B, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hfun : unionTerm h B L D m ε e i0 p = fun _ => 0 := by
            funext x; unfold unionTerm; simp only [hex p hp, ↓reduceIte]
          rw [hfun]; simp [resAvg]
      _ = 0 := Finset.sum_const_zero
      _ ≤ _ := mul_nonneg hP0 hΛ0

/-- `1 ≤ ∏_{q∈S} (1 + q⁻¹)`. -/
theorem one_le_prod_one_add_inv (B : ℝ) : 1 ≤ ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹) := by
  calc (1 : ℝ) = ∏ _q ∈ bandSet B, (1 : ℝ) := by simp
    _ ≤ ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹) :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun q _ => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith

/-- The union bound for Lemma 13.4:
`P(n ∉ Y) ≤ L² 2^L ((LJ + 1)^J ∏_{q∈S}(1 + q⁻¹))^L · log Z_max / (log P₀ · P₀)`, where
`L = ⌊B^{1−ρ}⌋`, the labels have at most `J` prime factors and `L h d ≤ Z_max` for `d ∈ D`. -/
theorem density_raw {B : ℝ} (hB : 1 ≤ B) (h : ℕ) {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J)
    {Zmax : ℝ} (hZ1 : 1 ≤ Zmax) (hZmax : ∀ d ∈ D, (oaiSpecLen B : ℝ) * h * d ≤ Zmax) :
    resAvg B ((oaiY B h D)ᶜ.indicator fun _ => (1 : ℝ)) ≤
      (oaiSpecLen B : ℝ) ^ 2 * 2 ^ oaiSpecLen B *
        ((((oaiSpecLen B * J : ℕ) : ℝ) + 1) ^ J * ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹)) ^
          oaiSpecLen B * (Real.log Zmax / (B ^ (1 - oaiEps) * oaiP0 B)) := by
  set L := oaiSpecLen B with hL
  set Λ := Real.log Zmax / (B ^ (1 - oaiEps) * oaiP0 B) with hΛ
  set E := ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹) with hE
  set X : ℕ → ℝ := fun k => (((k * J : ℕ) : ℝ) + 1) ^ J * E with hX
  have hE1 : 1 ≤ E := one_le_prod_one_add_inv B
  have hX1 : ∀ k, 1 ≤ X k := fun k => by
    simp only [X]
    have : (1 : ℝ) ≤ (((k * J : ℕ) : ℝ) + 1) ^ J := one_le_pow₀ (by
      have : (0 : ℝ) ≤ ((k * J : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
    nlinarith
  have hXmono : ∀ k ≤ L, X k ≤ X L := fun k hk => by
    simp only [X]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ J) (by linarith)
    have : ((k * J : ℕ) : ℝ) ≤ ((L * J : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right J hk
    linarith
  have hBpos : 0 < B ^ (1 - oaiEps) * oaiP0 B :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
  have hΛ0 : 0 ≤ Λ := div_nonneg (Real.log_nonneg hZ1) hBpos.le
  have hDS : ∀ d ∈ D, d.primeFactors ⊆ bandSet B := fun d hd => (hD d hd).2.1
  calc resAvg B ((oaiY B h D)ᶜ.indicator fun _ => (1 : ℝ))
      ≤ resAvg B (fun x => ∑ m ∈ Finset.Icc 1 L, ∑ ε : Fin m → Bool, ∑ e : Fin m → D,
          ∑ i0 ∈ Finset.range m, ∑ p ∈ bandSet B, unionTerm h B L D m ε e i0 p x) :=
        resAvg_mono B fun x => ind_compl_oaiY_le h B D x
    _ = ∑ m ∈ Finset.Icc 1 L, ∑ ε : Fin m → Bool, ∑ e : Fin m → D,
          ∑ i0 ∈ Finset.range m, ∑ p ∈ bandSet B, resAvg B (unionTerm h B L D m ε e i0 p) := by
        simp only [resAvg_sum]
    _ ≤ ∑ m ∈ Finset.Icc 1 L, ∑ _ε : Fin m → Bool, ∑ e : Fin m → D,
          ∑ _i0 ∈ Finset.range m, (∏ q ∈ labSupp e, (q : ℝ)⁻¹) * Λ := by
        refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun ε _ =>
          Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun i0 _ => ?_
        exact sum_p_unionTerm_le hB h hDS hZ1 hZmax (Finset.mem_Icc.1 hm).2 ε e i0
    _ = ∑ m ∈ Finset.Icc 1 L, (2 ^ m * m * Λ) *
          ∑ e : Fin m → D, ∏ q ∈ labSupp e, (q : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        push_cast; ring
    _ ≤ ∑ _m ∈ Finset.Icc 1 L, (2 ^ L * L * Λ) * X L ^ L := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmL := (Finset.mem_Icc.1 hm).2
        have h1 : (2 : ℝ) ^ m * m * Λ ≤ 2 ^ L * L * Λ := by
          refine mul_le_mul_of_nonneg_right ?_ hΛ0
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hmL) (by exact_mod_cast hmL)
            (by positivity) (by positivity)
        have h2 : ∑ e : Fin m → D, ∏ q ∈ labSupp e, (q : ℝ)⁻¹ ≤ X L ^ L :=
          (sum_labSupp_le hD m).trans ((pow_le_pow_left₀ (by linarith [hX1 m]) (hXmono m hmL)
            m).trans (pow_le_pow_right₀ (hX1 L) hmL))
        exact mul_le_mul h1 h2 (Finset.sum_nonneg fun e _ => Finset.prod_nonneg fun q _ =>
          by positivity) (by positivity)
    _ = (L : ℝ) ^ 2 * 2 ^ L * X L ^ L * Λ := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp only [Nat.add_sub_cancel]
        ring

/-! ### Numerics for Lemma 13.4 -/

/-- The exponent bound behind "`LJ log B = O(B^{1−ρ} log² B) = o(log P₀)`": for large `B`,
`2 log B + B^{1−ρ}(1 + J' log(B^{1−ρ} J' + 1) + 6 log B + 4) + log(K₃ B) ≤ B^{1−ε}/2`
with `J' = C₀ log B + 1` and `K₃ = C₀ + h + 3`. -/
theorem numerics_density (h : ℕ) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∀ᶠ B : ℝ in atTop,
    2 * Real.log B + B ^ (1 - oaiRho) * (1 + (C₀ * Real.log B + 1) *
      Real.log (B ^ (1 - oaiRho) * (C₀ * Real.log B + 1) + 1) + (6 * Real.log B + 4)) +
      Real.log ((C₀ + h + 3) * B) ≤ B ^ (1 - oaiEps) / 2 := by
  set K3 : ℝ := C₀ + h + 3 with hK3
  have hK3pos : 1 ≤ K3 := by simp only [K3]; have : (0 : ℝ) ≤ h := Nat.cast_nonneg h; linarith
  have hlK3 : 0 ≤ Real.log K3 := Real.log_nonneg hK3pos
  set K : ℝ := 3 * (C₀ + 1) + 18 + Real.log K3 with hK
  have hKpos : 0 < K := by simp only [K]; positivity
  set r : ℝ := 1 / 40 - oaiEps with hr
  have hr0 : 0 < r := by simp only [r]; unfold oaiEps; norm_num
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (C₀ + 2),
    (tendsto_rpow_atTop hr0).eventually_ge_atTop (12800 * K)] with B hBe hBC hBr
  have hB1 : 1 ≤ B := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hBe
  have hB0 : 0 < B := by linarith
  set ℓ := Real.log B with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    have := Real.log_le_log (Real.exp_pos 1) hBe
    rwa [Real.log_exp] at this
  have hℓB : ℓ ≤ B := by
    have := Real.log_le_sub_one_of_pos hB0; linarith
  have hℓC : Real.log (C₀ + 2) ≤ ℓ := Real.log_le_log (by linarith) hBC
  set b := B ^ (1 - oaiRho) with hb
  have hb1 : 1 ≤ b := Real.one_le_rpow hB1 (by unfold oaiRho; norm_num)
  have hbB : b ≤ B := by
    have := Real.rpow_le_rpow_of_exponent_le hB1 (show 1 - oaiRho ≤ 1 by unfold oaiRho; norm_num)
    rwa [Real.rpow_one] at this
  -- the logarithm of the slot count
  have hJ' : C₀ * ℓ + 1 ≤ (C₀ + 1) * ℓ := by nlinarith
  have hslot : b * (C₀ * ℓ + 1) + 1 ≤ (C₀ + 2) * B ^ 2 := by
    have h1 : b * (C₀ * ℓ + 1) ≤ B * ((C₀ + 1) * B) := by
      apply mul_le_mul hbB (hJ'.trans (by nlinarith)) (by positivity) hB0.le
    nlinarith
  have hlogslot : Real.log (b * (C₀ * ℓ + 1) + 1) ≤ 3 * ℓ := by
    have hpos : 0 < b * (C₀ * ℓ + 1) + 1 := by positivity
    calc Real.log (b * (C₀ * ℓ + 1) + 1) ≤ Real.log ((C₀ + 2) * B ^ 2) :=
          Real.log_le_log hpos hslot
      _ = Real.log (C₀ + 2) + 2 * ℓ := by
          rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 3 * ℓ := by linarith
  have hlogslot0 : 0 ≤ Real.log (b * (C₀ * ℓ + 1) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ b * (C₀ * ℓ + 1)))
  have hinner : 1 + (C₀ * ℓ + 1) * Real.log (b * (C₀ * ℓ + 1) + 1) + (6 * ℓ + 4) ≤
      (3 * (C₀ + 1) + 11) * ℓ ^ 2 := by
    have h1 : (C₀ * ℓ + 1) * Real.log (b * (C₀ * ℓ + 1) + 1) ≤ ((C₀ + 1) * ℓ) * (3 * ℓ) :=
      mul_le_mul hJ' hlogslot hlogslot0 (by positivity)
    nlinarith
  have hlogK : Real.log (K3 * B) = Real.log K3 + ℓ := Real.log_mul (by linarith) hB0.ne'
  -- collect: everything is at most `K b ℓ²`
  have htot : 2 * ℓ + b * (1 + (C₀ * ℓ + 1) * Real.log (b * (C₀ * ℓ + 1) + 1) + (6 * ℓ + 4)) +
      Real.log (K3 * B) ≤ K * b * ℓ ^ 2 := by
    rw [hlogK]
    have h1 : b * (1 + (C₀ * ℓ + 1) * Real.log (b * (C₀ * ℓ + 1) + 1) + (6 * ℓ + 4)) ≤
        b * ((3 * (C₀ + 1) + 11) * ℓ ^ 2) := mul_le_mul_of_nonneg_left hinner (by linarith)
    have hl2 : ℓ ≤ ℓ ^ 2 := by nlinarith
    have hl2' : ℓ ^ 2 ≤ b * ℓ ^ 2 := le_mul_of_one_le_left (by positivity) hb1
    have hbl : 1 ≤ b * ℓ ^ 2 := by nlinarith
    have hA : Real.log K3 ≤ Real.log K3 * (b * ℓ ^ 2) := le_mul_of_one_le_right hlK3 hbl
    have hKe : K * b * ℓ ^ 2 = 7 * (b * ℓ ^ 2) + Real.log K3 * (b * ℓ ^ 2) +
        b * ((3 * (C₀ + 1) + 11) * ℓ ^ 2) := by simp only [K]; ring
    rw [hKe]
    linarith
  -- `ℓ² ≤ 6400 B^{1/40}`
  have hlogv : ℓ ≤ B ^ (1 / 80 : ℝ) / (1 / 80) :=
    Real.log_le_rpow_div hB0.le (by norm_num)
  have hv : ℓ ^ 2 ≤ 6400 * B ^ (1 / 40 : ℝ) := by
    have h1 : ℓ ≤ 80 * B ^ (1 / 80 : ℝ) := by
      have : B ^ (1 / 80 : ℝ) / (1 / 80) = 80 * B ^ (1 / 80 : ℝ) := by ring
      linarith
    have h2 : (B ^ (1 / 80 : ℝ)) ^ 2 = B ^ (1 / 40 : ℝ) := by
      rw [sq, ← Real.rpow_add hB0]; norm_num
    have h3 : ℓ ^ 2 ≤ (80 * B ^ (1 / 80 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    nlinarith
  have hexp : b * B ^ (1 / 40 : ℝ) * B ^ r = B ^ (1 - oaiEps) := by
    simp only [b, r]
    rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]
    congr 1; unfold oaiRho; ring
  have hfin : K * b * ℓ ^ 2 ≤ B ^ (1 - oaiEps) / 2 := by
    have h1 : K * b * ℓ ^ 2 ≤ K * b * (6400 * B ^ (1 / 40 : ℝ)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    have h2 : 0 ≤ b * B ^ (1 / 40 : ℝ) := by positivity
    rw [← hexp]
    nlinarith
  calc 2 * ℓ + b * (1 + (C₀ * ℓ + 1) * Real.log (b * (C₀ * ℓ + 1) + 1) + (6 * ℓ + 4)) +
        Real.log (K3 * B) ≤ K * b * ℓ ^ 2 := htot
    _ ≤ B ^ (1 - oaiEps) / 2 := hfin

/-- `∏_{q∈S}(1 + q⁻¹) ≤ exp(∑_{q∈S} 1/q)`. -/
theorem prod_one_add_inv_le_exp (B : ℝ) :
    ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹) ≤ Real.exp (bandMass B) := by
  unfold bandMass
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun q _ => by positivity) fun q _ => by
    have := Real.add_one_le_exp ((q : ℝ)⁻¹)
    rw [one_div]; linarith

/-- Lemma 13.4 (Density of the deleted set): for large `B` and every admissible family,
`P(n ∉ Y) ≤ P₀^{−1/2}` (the preprint's (13.3) gives `P₀^{−1+o(1)}`; the exponent `−1/2` is what
Section 17 uses). -/
theorem oaiY_density (h : ℕ) (hh : 1 ≤ h) (τ : ℝ) (hτ : τ < 2) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ), IsAdmissibleFamily B τ C₀ H D →
      resAvg B ((oaiY B h D)ᶜ.indicator fun _ => (1 : ℝ)) ≤ oaiP0 B ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [numerics_density h C₀ hC₀, eventually_ge_atTop (1 : ℝ)] with B hnum hB1
  intro H D hD
  obtain ⟨hH1, hHC, hDp⟩ := hD
  have hB0 : 0 < B := by linarith
  have hℓ0 : 0 ≤ Real.log B := Real.log_nonneg hB1
  set L := oaiSpecLen B with hL
  set b := B ^ (1 - oaiRho) with hb
  have hLb : (L : ℝ) ≤ b := Nat.floor_le (by positivity)
  have hbB : b ≤ B := by
    have := Real.rpow_le_rpow_of_exponent_le hB1 (show 1 - oaiRho ≤ 1 by unfold oaiRho; norm_num)
    rwa [Real.rpow_one] at this
  set J : ℕ := (⌈C₀ * Real.log B⌉).toNat with hJ
  have hDok : LabelsOK B D J := fun d hd => by
    obtain ⟨hsq, hS, -, -, -, hcard⟩ := hDp d hd
    exact ⟨hsq, fun p hp => hS p hp, by omega⟩
  set J' : ℝ := C₀ * Real.log B + 1 with hJ'
  have hJJ' : (J : ℝ) ≤ J' := by
    have h0 : 0 ≤ ⌈C₀ * Real.log B⌉ := Int.ceil_nonneg (by positivity)
    have h1 : ((J : ℕ) : ℤ) = ⌈C₀ * Real.log B⌉ := by rw [hJ]; exact Int.toNat_of_nonneg h0
    have h2 : (J : ℝ) = ((⌈C₀ * Real.log B⌉ : ℤ) : ℝ) := by exact_mod_cast h1
    rw [h2]; exact (Int.ceil_lt_add_one _).le
  set K3 : ℝ := C₀ + h + 3 with hK3
  set Zmax : ℝ := B * h * (2 * Real.exp (C₀ * B)) with hZmax
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hZ1 : 1 ≤ Zmax := by
    have h0 : 1 ≤ Real.exp (C₀ * B) := Real.one_le_exp (by positivity)
    have h1 : 1 ≤ B * h := one_le_mul_of_one_le_of_one_le hB1 hh1
    have h2 : 1 ≤ 2 * Real.exp (C₀ * B) := by linarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hZd : ∀ d ∈ D, (L : ℝ) * h * d ≤ Zmax := fun d hd => by
    obtain ⟨-, -, -, -, hdτ, -⟩ := hDp d hd
    have hd2 : (d : ℝ) ≤ 2 * Real.exp (C₀ * B) := by
      have : τ * H ≤ 2 * Real.exp (C₀ * B) := by
        have hτ0 : τ ≤ 2 := hτ.le
        nlinarith
      linarith
    simp only [Zmax]
    have hLB : (L : ℝ) ≤ B := hLb.trans hbB
    have := mul_le_mul hLB le_rfl (Nat.cast_nonneg h) hB0.le
    exact mul_le_mul this hd2 (Nat.cast_nonneg _) (by positivity)
  have hlogZ : Real.log Zmax ≤ K3 * B := by
    have hZ0 : 0 < Zmax := by linarith
    have e1 : Real.log Zmax = Real.log B + Real.log h + (Real.log 2 + C₀ * B) := by
      simp only [Zmax]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp]
    have l1 : Real.log B ≤ B := by have := Real.log_le_sub_one_of_pos hB0; linarith
    have l2 : Real.log h ≤ h := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < h by linarith); linarith
    have l3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    rw [e1]; simp only [K3]
    nlinarith
  -- the union bound
  have hraw := density_raw hB1 h hDok hZ1 hZd
  set E := ∏ q ∈ bandSet B, (1 + (q : ℝ)⁻¹) with hE
  set X := (((L * J : ℕ) : ℝ) + 1) ^ J * E with hX
  set u := B ^ (1 - oaiEps) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hB1 (by unfold oaiEps; norm_num)
  have hE1 : 1 ≤ E := one_le_prod_one_add_inv B
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ (((L * J : ℕ) : ℝ) + 1) ^ J :=
      one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    simp only [X]; nlinarith
  -- the four factors
  have hA1 : (L : ℝ) ^ 2 ≤ Real.exp (2 * Real.log B) := by
    rw [show 2 * Real.log B = (2 : ℕ) * Real.log B by norm_num, Real.exp_nat_mul,
      Real.exp_log hB0]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hLb.trans hbB) 2
  have hA2 : (2 : ℝ) ^ L ≤ Real.exp b := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ L ≤ Real.exp 1 ^ L := pow_le_pow_left₀ (by norm_num) h2e L
      _ = Real.exp (L * 1) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp b := Real.exp_le_exp.2 (by linarith)
  set stuff : ℝ := J' * Real.log (b * J' + 1) + (6 * Real.log B + 4) with hstuff
  have hlogX : Real.log X ≤ stuff := by
    have hpos : (0 : ℝ) < ((L * J : ℕ) : ℝ) + 1 := by positivity
    rw [hX, Real.log_mul (by positivity) (by linarith), Real.log_pow]
    have h1 : (J : ℝ) * Real.log (((L * J : ℕ) : ℝ) + 1) ≤ J' * Real.log (b * J' + 1) := by
      have hLJ : ((L * J : ℕ) : ℝ) + 1 ≤ b * J' + 1 := by
        push_cast
        have := mul_le_mul hLb hJJ' (Nat.cast_nonneg _) (by positivity)
        linarith
      exact mul_le_mul hJJ' (Real.log_le_log hpos hLJ)
        (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by positivity)
    have h2 : Real.log E ≤ 6 * Real.log B + 4 := by
      have := Real.log_le_log (by linarith) (prod_one_add_inv_le_exp B)
      rw [Real.log_exp] at this
      linarith [bandMass_le hB1, mertensBound_le hB1]
    simp only [stuff]
    linarith
  have hA3 : X ^ L ≤ Real.exp (b * stuff) := by
    have hlX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    calc X ^ L = Real.exp (L * Real.log X) := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      _ ≤ Real.exp (b * stuff) :=
          Real.exp_le_exp.2 (mul_le_mul hLb hlogX hlX0 (by positivity))
  have hA4 : Real.log Zmax / (u * oaiP0 B) ≤
      Real.exp (Real.log (K3 * B)) * Real.exp (-u) := by
    have hK3B : 0 < K3 * B := by
      simp only [K3]; have : (0 : ℝ) ≤ h := Nat.cast_nonneg h; positivity
    rw [Real.exp_log hK3B, show oaiP0 B = Real.exp u from rfl, Real.exp_neg]
    have hexp0 : 0 < Real.exp u := Real.exp_pos u
    rw [div_le_iff₀ (mul_pos (by linarith) hexp0)]
    calc Real.log Zmax ≤ K3 * B := hlogZ
      _ ≤ K3 * B * (Real.exp u)⁻¹ * (u * Real.exp u) := by
          rw [show K3 * B * (Real.exp u)⁻¹ * (u * Real.exp u) = K3 * B * u by
            field_simp]
          exact le_mul_of_one_le_right hK3B.le hu1
  calc resAvg B ((oaiY B h D)ᶜ.indicator fun _ => (1 : ℝ))
      ≤ (L : ℝ) ^ 2 * 2 ^ L * X ^ L * (Real.log Zmax / (u * oaiP0 B)) := hraw
    _ ≤ Real.exp (2 * Real.log B) * Real.exp b * Real.exp (b * stuff) *
          (Real.exp (Real.log (K3 * B)) * Real.exp (-u)) := by
        have hΛ0 : 0 ≤ Real.log Zmax / (u * oaiP0 B) :=
          div_nonneg (Real.log_nonneg hZ1) (mul_pos (by linarith) (Real.exp_pos _)).le
        gcongr
    _ = Real.exp (2 * Real.log B + b * (1 + stuff) + Real.log (K3 * B) - u) := by
        rw [show 2 * Real.log B + b * (1 + stuff) + Real.log (K3 * B) - u =
          2 * Real.log B + b + b * stuff + (Real.log (K3 * B) + -u) by ring]
        simp only [Real.exp_add]
    _ ≤ Real.exp (-u / 2) := by
        refine Real.exp_le_exp.2 ?_
        have := hnum
        simp only [stuff, J', b, u] at this ⊢
        linarith
    _ = oaiP0 B ^ (-(1 / 2 : ℝ)) := by
        rw [show oaiP0 B = Real.exp u from rfl, ← Real.exp_mul]; ring_nf

end

end GelfondSarnak.Morphic
