import GelfondSarnak.Morphic.OAIConfig

/-!
# Exceptional classes of closed lines: OAI Lemma 13.7 assembled

OAI, Lemma 13.7: "In the positive count of Lemma 13.6, suppose every configuration under
consideration supplies at least `B^{2ε}` distinct prime variables `q_1, …, q_k` and tests with the
following properties. Test `j` uses only `q_j`, the earlier variables `q_1, …, q_{j−1}`, and
nonselected variables, and is either
1. `q_j ∣ D_j`, where `D_j ≠ 0` is independent of `q_j` and `log(|D_j| + 2) = O(B log B)`; or
2. `a_j q_j + c_j ≡ 0 (mod r_j)`, where `a_j, c_j, r_j` are independent of `q_j`, `r_j` is an
   earlier or nonselected prime variable, and `a_j ≢ 0 (mod r_j)`.
Assume the choices of tests and their order have `exp(O(B log² B))` descriptions. Then their
total absolute contribution ... is `O(exp(−B^{1+ε/2}))`."

Lean form. A configuration is encoded as in `OAIConfig` by `(r, shape, f)` with prime values
`f : Fin r → S`. A test (`OAITest`) is a predicate on `f` of type 1 or type 2; `OAITest.Good`
says that its data do not depend on the selected coordinate. A triangular family
(`OAITest.Triangular`) has injective selected coordinates and test `j` depends only on
coordinates not selected later. Then

* `OAITest.Good.sum_le`: one test costs at most `(M + 2 + B)/P₀`;
* `sum_exists_tests_le`: `∑_f ∏_j f(j)⁻¹ 1[some family in Δ holds at f] ≤ |Δ| v^{r−K} β^K`;
* `sum_class_le`: for a class of closed lines whose every member supplies a triangular family of
  `K` tests from a description set of size `≤ D_max`,
  `∑_{ε,e ∈ class} E kerMaj ≤ 2^n (2A)^{nJ} (nJ+1)^{1+Jn} D_max max(1,v)^{nJ} β^K`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

/-- A test of OAI Lemma 13.7 on prime values `f : Fin r → ℕ`: type 1 is `D ≠ 0 ∧ f(sel) ∣ D`,
type 2 is `f(mod) ∤ a ∧ f(mod) ∣ a f(sel) + c`. -/
structure OAITest (r : ℕ) where
  /-- The selected coordinate `q_j` -/
  sel : Fin r
  /-- `true` for type 1 -/
  type1 : Bool
  /-- The displacement `D_j` of a type 1 test -/
  Z : (Fin r → ℕ) → ℤ
  /-- The coordinate of the modulus `r_j` of a type 2 test -/
  modc : Fin r
  /-- The coefficient `a_j` of a type 2 test -/
  a : (Fin r → ℕ) → ℤ
  /-- The constant `c_j` of a type 2 test -/
  c : (Fin r → ℕ) → ℤ

namespace OAITest

variable {r : ℕ}

/-- The test holds at `f`. -/
def Holds (t : OAITest r) (f : Fin r → ℕ) : Prop :=
  if t.type1 then t.Z f ≠ 0 ∧ ((f t.sel : ℕ) : ℤ) ∣ t.Z f
  else ¬ ((f t.modc : ℕ) : ℤ) ∣ t.a f ∧ ((f t.modc : ℕ) : ℤ) ∣ t.a f * (f t.sel : ℕ) + t.c f

/-- Admissible test data: independent of the selected coordinate, with `log |D| ≤ M`. -/
structure Good (t : OAITest r) (B M : ℝ) : Prop where
  modc_ne : t.type1 = false → t.modc ≠ t.sel
  Z_upd : ∀ f q, t.Z (Function.update f t.sel q) = t.Z f
  a_upd : ∀ f q, t.a (Function.update f t.sel q) = t.a f
  c_upd : ∀ f q, t.c (Function.update f t.sel q) = t.c f
  logZ : ∀ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B), t.Z f ≠ 0 →
    Real.log |(t.Z f : ℝ)| ≤ M

/-- OAI Lemma 13.7, proof: "For the first type of test, `∑_{q|D_j} 1/q ≪ B log B/P₀`. For the
second type ... `≤ (1 + B)/P₀`." -/
theorem Good.sum_le {t : OAITest r} {B M : ℝ} (ht : t.Good B M) (hB : 1 ≤ B) (hM : 0 ≤ M)
    {f : Fin r → ℕ} (hf : f ∈ Fintype.piFinset fun _ : Fin r => bandSet B) :
    ∑ q ∈ bandSet B, (q : ℝ)⁻¹ * tInd (t.Holds (Function.update f t.sel q)) ≤
      (M + 2 + B) / oaiP0 B := by
  have hP0 : 0 < oaiP0 B := Real.exp_pos _
  cases htype : t.type1
  · have hmod : ∀ q, Function.update f t.sel q t.modc = f t.modc := fun q =>
      Function.update_of_ne (ht.modc_ne htype) _ _
    have hiff : ∀ q : ℕ, t.Holds (Function.update f t.sel q) ↔
        (¬ ((f t.modc : ℕ) : ℤ) ∣ t.a f ∧ ((f t.modc : ℕ) : ℤ) ∣ t.a f * (q : ℤ) + t.c f) := by
      intro q
      simp only [Holds, htype, Bool.false_eq_true, ↓reduceIte, hmod, ht.a_upd, ht.c_upd,
        Function.update_self]
    rw [Finset.sum_congr rfl fun q _ => by rw [tInd_congr (hiff q)]]
    refine (sum_inv_test_progression_le hB (t.a f) (t.c f)
      (Fintype.mem_piFinset.1 hf t.modc)).trans ?_
    gcongr
    linarith
  · have hiff : ∀ q : ℕ, t.Holds (Function.update f t.sel q) ↔
        (t.Z f ≠ 0 ∧ (q : ℤ) ∣ t.Z f) := by
      intro q
      simp only [Holds, htype, ↓reduceIte, ht.Z_upd, Function.update_self]
    rw [Finset.sum_congr rfl fun q _ => by rw [tInd_congr (hiff q)]]
    refine (sum_inv_test_dvd_le hB (t.Z f) hM (ht.logZ f hf)).trans ?_
    have h1 : 1 ≤ B ^ (1 - oaiEps) := Real.one_le_rpow hB (by unfold oaiEps; norm_num)
    calc M / (B ^ (1 - oaiEps) * oaiP0 B) ≤ M / oaiP0 B := by
          apply div_le_div_of_nonneg_left hM hP0
          nlinarith
      _ ≤ (M + 2 + B) / oaiP0 B := by
          gcongr
          linarith

/-- A triangular family of `K` admissible tests. -/
structure Triangular (tests : ℕ → OAITest r) (K : ℕ) (B M : ℝ) : Prop where
  inj : Set.InjOn (fun l => (tests l).sel) (Set.Iio K)
  dep : ∀ j < K, ∀ f g : Fin r → ℕ, (∀ i, (∀ l < K, (tests l).sel = i → l ≤ j) → f i = g i) →
    ((tests j).Holds f ↔ (tests j).Holds g)
  good : ∀ j < K, (tests j).Good B M

end OAITest

/-- OAI Lemma 13.7, the elimination for one encoded shape and a union over descriptions:
`∑_{f : Fin r → S} ∏_j f(j)⁻¹ 1[∃ δ ∈ Δ, all tests of δ hold] ≤ |Δ| v^{r−K} β^K`,
`v = ∑_{q∈S} 1/q`, `β = (M + 2 + B)/P₀`. -/
theorem sum_exists_tests_le {r : ℕ} {ι : Type*} {B M : ℝ} (hB : 1 ≤ B) (hM : 0 ≤ M)
    (hv : 0 < ∑ q ∈ bandSet B, (q : ℝ)⁻¹) (K : ℕ) (Δ : Finset ι)
    (tests : ι → ℕ → OAITest r) (htri : ∀ δ ∈ Δ, OAITest.Triangular (tests δ) K B M) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B),
        (∏ i, (f i : ℝ)⁻¹) * tInd (∃ δ ∈ Δ, ∀ j < K, (tests δ j).Holds f) ≤
      Δ.card * ((∑ q ∈ bandSet B, (q : ℝ)⁻¹) ^ (r - K) * ((M + 2 + B) / oaiP0 B) ^ K) := by
  set P := bandSet B
  set v := ∑ q ∈ P, (q : ℝ)⁻¹
  set β := (M + 2 + B) / oaiP0 B
  have hw : ∀ p ∈ P, (0 : ℝ) ≤ (p : ℝ)⁻¹ := fun p _ => by positivity
  -- union bound over descriptions
  have hunion : ∀ f : Fin r → ℕ, tInd (∃ δ ∈ Δ, ∀ j < K, (tests δ j).Holds f) ≤
      ∑ δ ∈ Δ, ∏ j ∈ Finset.range K, tInd ((tests δ j).Holds f) := by
    intro f
    by_cases hex : ∃ δ ∈ Δ, ∀ j < K, (tests δ j).Holds f
    · obtain ⟨δ₀, hδ₀, hall⟩ := hex
      have h1 : tInd (∃ δ ∈ Δ, ∀ j < K, (tests δ j).Holds f) = 1 := by
        unfold tInd; rw [if_pos ⟨δ₀, hδ₀, hall⟩]
      have h2 : ∏ j ∈ Finset.range K, tInd ((tests δ₀ j).Holds f) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        unfold tInd; rw [if_pos (hall j (Finset.mem_range.1 hj))]
      rw [h1]
      calc (1 : ℝ) = ∏ j ∈ Finset.range K, tInd ((tests δ₀ j).Holds f) := h2.symm
        _ ≤ _ := Finset.single_le_sum (f := fun δ => ∏ j ∈ Finset.range K,
              tInd ((tests δ j).Holds f))
            (fun δ _ => Finset.prod_nonneg fun j _ => tInd_nonneg _) hδ₀
    · have h1 : tInd (∃ δ ∈ Δ, ∀ j < K, (tests δ j).Holds f) = 0 := by
        unfold tInd; rw [if_neg hex]
      rw [h1]
      exact Finset.sum_nonneg fun δ _ => Finset.prod_nonneg fun j _ => tInd_nonneg _
  calc ∑ f ∈ Fintype.piFinset (fun _ : Fin r => P),
        (∏ i, (f i : ℝ)⁻¹) * tInd (∃ δ ∈ Δ, ∀ j < K, (tests δ j).Holds f)
      ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin r => P),
          (∏ i, (f i : ℝ)⁻¹) * ∑ δ ∈ Δ, ∏ j ∈ Finset.range K, tInd ((tests δ j).Holds f) := by
        refine Finset.sum_le_sum fun f hf => ?_
        refine mul_le_mul_of_nonneg_left (hunion f) ?_
        exact Finset.prod_nonneg fun i _ => by positivity
    _ = ∑ δ ∈ Δ, ∑ f ∈ Fintype.piFinset (fun _ : Fin r => P),
          (∏ i, (f i : ℝ)⁻¹) * ∏ j ∈ Finset.range K, tInd ((tests δ j).Holds f) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ _δ ∈ Δ, v ^ (r - K) * β ^ K := by
        refine Finset.sum_le_sum fun δ hδ => ?_
        have ht := htri δ hδ
        have := sum_triangular_le P (fun p => (p : ℝ)⁻¹) hw hv (fun l => (tests δ l).sel)
          (fun j f => (tests δ j).Holds f) β K ht.inj ht.dep
          (fun j hj f hf => (ht.good j hj).sum_le hB hM hf)
        rwa [Fintype.card_fin] at this
    _ = Δ.card * (v ^ (r - K) * β ^ K) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The encoded form of `sum_tuple_le` for a weight on encodings. -/
theorem sum_tuple_enc_le {N : ℕ} (B : ℝ) (J : ℕ) (E : Finset (Fin N → ℕ))
    (hE : ∀ e ∈ E, ∀ k, Squarefree (e k) ∧ (e k).primeFactors ⊆ bandSet B ∧
      (e k).primeFactors.card ≤ J)
    (Φ : ((r : ℕ) × ((Fin N → Finset (Fin r)) × (Fin r → ℕ))) → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) :
    ∑ e ∈ E, Φ (enc e) * ∏ p ∈ tupSupp e, (p : ℝ)⁻¹ ≤
      ∑ x ∈ encSpace B N J, Φ x * ∏ j, (x.2.2 j : ℝ)⁻¹ := by
  set F : ((r : ℕ) × ((Fin N → Finset (Fin r)) × (Fin r → ℕ))) → ℝ :=
    fun x => Φ x * ∏ j, (x.2.2 j : ℝ)⁻¹ with hF
  have hterm : ∀ e ∈ E, Φ (enc e) * ∏ p ∈ tupSupp e, (p : ℝ)⁻¹ = F (enc e) := by
    intro e _
    simp only [hF, enc]
    rw [prod_tupSupp_inv]
  have hdec : ∀ e ∈ E, decEnc (enc e) = e := fun e he => decode_tup fun k => (hE e he k).1
  have hinj : Set.InjOn enc (E : Set (Fin N → ℕ)) := by
    intro e he e' he' h
    rw [← hdec e he, ← hdec e' he', h]
  have hF0 : ∀ x, 0 ≤ F x := fun x =>
    mul_nonneg (hΦ x) (Finset.prod_nonneg fun j _ => inv_nonneg.2 (Nat.cast_nonneg _))
  calc ∑ e ∈ E, Φ (enc e) * ∏ p ∈ tupSupp e, (p : ℝ)⁻¹ = ∑ e ∈ E, F (enc e) :=
        Finset.sum_congr rfl hterm
    _ = ∑ x ∈ E.image enc, F x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ encSpace B N J, F x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hF0 x
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
        exact enc_mem (fun k => (hE e he k).2.2) (fun k => (hE e he k).2.1)

/-- The labels of a `Fin n`-indexed line as natural numbers. -/
def labTup {n : ℕ} {D : Finset ℕ} (e : Fin n → D) : Fin n → ℕ := fun k => ((e k : D) : ℕ)

theorem labTup_injective {n : ℕ} {D : Finset ℕ} : Function.Injective (labTup (n := n) (D := D)) := by
  intro e e' h
  funext k
  exact Subtype.ext (congrFun h k)

theorem lineSupp_extLab {n : ℕ} {D : Finset ℕ} (e : Fin n → D) :
    lineSupp n (extLab e) = tupSupp (labTup e) := by
  ext p
  simp only [lineSupp, tupSupp, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and,
    labTup]
  constructor
  · rintro ⟨i, hi, hp⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    rwa [extLab_of_lt e hi] at hp
  · rintro ⟨k, hp⟩
    refine ⟨k, k.2, ?_⟩
    rw [extLab_of_lt e k.2]
    exact hp

/-- OAI Lemma 13.6, (13.5) without attached specifications:
`E kerMaj ≤ (2A)^{nJ} ∏_{p used} 1/p`. -/
theorem resAvg_kerMaj_le {B : ℝ} {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J) {n : ℕ}
    (e : Fin n → D) (b : ℕ → ℤ) :
    resAvg B (kerMaj B n (extLab e) b) ≤
      (2 * oaiA) ^ (n * J) * ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹ := by
  have hlab0 : ∀ i < n, extLab e i ≠ 0 := by
    intro i hi
    rw [extLab_of_lt e hi]
    exact (hD _ (e ⟨i, hi⟩).2).1.ne_zero
  have hS : ∀ i < n, (extLab e i).primeFactors ⊆ bandSet B := by
    intro i hi
    rw [extLab_of_lt e hi]
    exact (hD _ (e ⟨i, hi⟩).2).2.1
  have h0 := resAvg_kerMaj_mul_le B hlab0 hS b (T := ∅) (Finset.empty_subset _) (fun _ _ => 0)
    (by simp) (by simp) (by simp) (by simp)
  simp only [Finset.prod_empty, mul_one, Finset.union_empty] at h0
  have hfun : (fun x => kerMaj B n (extLab e) b x) = kerMaj B n (extLab e) b := rfl
  rw [hfun] at h0
  refine h0.trans ?_
  set U := lineSupp n (extLab e)
  set m : ℕ → ℕ := fun p => (occ n (extLab e) p).card
  have hsplit : ∏ p ∈ U, oaiA ^ m p * ((m p : ℝ) + 1) / p =
      (∏ p ∈ U, oaiA ^ m p * ((m p : ℝ) + 1)) * ∏ p ∈ U, (p : ℝ)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [div_eq_mul_inv]
  have hsum : ∑ p ∈ U, m p ≤ n * J := by
    rw [sum_card_occ n (extLab e) hlab0]
    calc ∑ i ∈ Finset.range n, (extLab e i).primeFactors.card ≤ ∑ _i ∈ Finset.range n, J := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [extLab_of_lt e (Finset.mem_range.1 hi)]
          exact (hD _ (e ⟨i, Finset.mem_range.1 hi⟩).2).2.2
      _ = n * J := by simp
  have hA : (1 : ℝ) ≤ 2 * oaiA := by linarith [one_le_oaiA]
  rw [hsplit, ← lineSupp_extLab]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun p _ => by positivity)
  exact (prod_occ_le U m).trans (pow_le_pow_right₀ hA hsum)

/-- OAI Lemma 13.7 for a class of closed lines: if every line of the class supplies a
triangular family of `K` tests on its encoded prime values, chosen from a description set of
size at most `D_max`, then
`∑_{ε,e} 1_{class} E kerMaj ≤ 2^n (2A)^{nJ} (nJ+1)^{1+Jn} D_max max(1,v)^{nJ} β^K`. -/
theorem sum_class_le {B : ℝ} (hB : 1 ≤ B) {M : ℝ} (hM : 0 ≤ M)
    (hv : 0 < ∑ q ∈ bandSet B, (q : ℝ)⁻¹) (h : ℕ) {D : Finset ℕ} {J : ℕ} (hD : LabelsOK B D J)
    (n : ℕ) (Cls : (Fin n → Bool) → (Fin n → D) → Prop) (K : ℕ) {ι : ℕ → Type*}
    (Δ : (Fin n → Bool) → (r : ℕ) → (Fin n → Finset (Fin r)) → Finset (ι r))
    (tests : (Fin n → Bool) → (r : ℕ) → (Fin n → Finset (Fin r)) → ι r → ℕ → OAITest r)
    (htri : ∀ ε r s, ∀ δ ∈ Δ ε r s, OAITest.Triangular (tests ε r s δ) K B M)
    (Dmax : ℕ) (hΔ : ∀ ε r s, (Δ ε r s).card ≤ Dmax)
    (hcls : ∀ ε e, Cls ε e → ∃ δ ∈ Δ ε (tupR (labTup e)) (tupShape (labTup e)),
      ∀ j < K, (tests ε (tupR (labTup e)) (tupShape (labTup e)) δ j).Holds (tupF (labTup e))) :
    ∑ ε : Fin n → Bool, ∑ e : Fin n → D, tInd (Cls ε e) *
        resAvg B (kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e))) ≤
      2 ^ n * ((2 * oaiA) ^ (n * J) * (((n * J : ℕ) : ℝ) + 1) ^ (1 + J * n) * Dmax *
        (max 1 (∑ q ∈ bandSet B, (q : ℝ)⁻¹)) ^ (n * J) * ((M + 2 + B) / oaiP0 B) ^ K) := by
  set v := ∑ q ∈ bandSet B, (q : ℝ)⁻¹
  set β := (M + 2 + B) / oaiP0 B
  have hβ : 0 ≤ β := div_nonneg (by linarith) (Real.exp_pos _).le
  have hA : (0 : ℝ) ≤ 2 * oaiA := by linarith [one_le_oaiA]
  have hV1 : (1 : ℝ) ≤ max 1 v := le_max_left _ _
  rw [show (2 : ℝ) ^ n = ∑ _ε : Fin n → Bool, (1 : ℝ) by simp [Finset.card_univ]]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ε _ => ?_
  rw [one_mul]
  -- the weight on encodings
  set Φ : ((r : ℕ) × ((Fin n → Finset (Fin r)) × (Fin r → ℕ))) → ℝ := fun x =>
    tInd (∃ δ ∈ Δ ε x.1 x.2.1, ∀ j < K, (tests ε x.1 x.2.1 δ j).Holds x.2.2) with hΦ
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => tInd_nonneg _
  -- step 1: kernel majorant and class indicator
  have hstep1 : ∀ e : Fin n → D, tInd (Cls ε e) *
      resAvg B (kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e))) ≤
      (2 * oaiA) ^ (n * J) * (Φ (enc (labTup e)) * ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹) := by
    intro e
    have hk := resAvg_kerMaj_le hD e (pathOff h (extSgn ε) (extLab e))
    have hprod0 : 0 ≤ ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹ :=
      Finset.prod_nonneg fun p _ => by positivity
    by_cases hc : Cls ε e
    · have h1 : tInd (Cls ε e) = 1 := by unfold tInd; rw [if_pos hc]
      have h2 : Φ (enc (labTup e)) = 1 := by
        simp only [hΦ, enc]
        unfold tInd; rw [if_pos (hcls ε e hc)]
      rw [h1, h2, one_mul, one_mul]
      exact hk
    · have h1 : tInd (Cls ε e) = 0 := by unfold tInd; rw [if_neg hc]
      rw [h1, zero_mul]
      exact mul_nonneg (pow_nonneg hA _) (mul_nonneg (hΦ0 _) hprod0)
  -- step 2: pass to label tuples and encodings
  have hE : ∀ lab ∈ (Finset.univ : Finset (Fin n → D)).image labTup, ∀ k,
      Squarefree (lab k) ∧ (lab k).primeFactors ⊆ bandSet B ∧ (lab k).primeFactors.card ≤ J := by
    intro lab hlab k
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hlab
    exact hD _ (e k).2
  have hstep2 : ∑ e : Fin n → D, Φ (enc (labTup e)) * ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹ ≤
      ∑ x ∈ encSpace B n J, Φ x * ∏ j, (x.2.2 j : ℝ)⁻¹ := by
    rw [← Finset.sum_image (f := fun lab => Φ (enc lab) * ∏ p ∈ tupSupp lab, (p : ℝ)⁻¹)
      (fun a _ b _ hab => labTup_injective hab)]
    exact sum_tuple_enc_le B J _ hE Φ hΦ0
  -- step 3: the encoded sum
  have hstep3 : ∑ x ∈ encSpace B n J, Φ x * ∏ j, (x.2.2 j : ℝ)⁻¹ ≤
      (((n * J : ℕ) : ℝ) + 1) ^ (1 + J * n) * Dmax * (max 1 v) ^ (n * J) * β ^ K := by
    rw [sum_encSpace_eq]
    have hinner : ∀ r ∈ Finset.range (n * J + 1), ∀ s ∈ shapes (N := n) r J,
        ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B),
          Φ ⟨r, (s, f)⟩ * ∏ j, (f j : ℝ)⁻¹ ≤ Dmax * ((max 1 v) ^ (n * J) * β ^ K) := by
      intro r hr s _
      have hrn : r ≤ n * J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      have := sum_exists_tests_le hB hM hv K (Δ ε r s) (tests ε r s) (htri ε r s)
      have hcomm : ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B),
          Φ ⟨r, (s, f)⟩ * ∏ j, (f j : ℝ)⁻¹ =
          ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B), (∏ i, (f i : ℝ)⁻¹) *
            tInd (∃ δ ∈ Δ ε r s, ∀ j < K, (tests ε r s δ j).Holds f) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [mul_comm]
      rw [hcomm]
      refine this.trans ?_
      have hvV : v ^ (r - K) ≤ (max 1 v) ^ (n * J) := by
        calc v ^ (r - K) ≤ (max 1 v) ^ (r - K) :=
              pow_le_pow_left₀ hv.le (le_max_right _ _) _
          _ ≤ (max 1 v) ^ (n * J) := pow_le_pow_right₀ hV1 (by omega)
      have hD' : ((Δ ε r s).card : ℝ) ≤ Dmax := by exact_mod_cast hΔ ε r s
      apply mul_le_mul hD' (mul_le_mul_of_nonneg_right hvV (pow_nonneg hβ _))
        (mul_nonneg (pow_nonneg hv.le _) (pow_nonneg hβ _)) (Nat.cast_nonneg _)
    calc ∑ r ∈ Finset.range (n * J + 1), ∑ s ∈ shapes (N := n) r J,
          ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B), Φ ⟨r, (s, f)⟩ * ∏ j, (f j : ℝ)⁻¹
        ≤ ∑ r ∈ Finset.range (n * J + 1), ∑ _s ∈ shapes (N := n) r J,
            (Dmax : ℝ) * ((max 1 v) ^ (n * J) * β ^ K) :=
          Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => hinner r hr s hs
      _ ≤ ∑ _r ∈ Finset.range (n * J + 1), (((n * J : ℕ) : ℝ) + 1) ^ (J * n) *
            ((Dmax : ℝ) * ((max 1 v) ^ (n * J) * β ^ K)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hrn : r ≤ n * J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
          have hc := card_shapes_le (N := n) r J
          have hc' : ((shapes (N := n) r J).card : ℝ) ≤ (((n * J : ℕ) : ℝ) + 1) ^ (J * n) := by
            refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ _)
            have : (r : ℝ) ≤ ((n * J : ℕ) : ℝ) := by exact_mod_cast hrn
            linarith
          exact mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = (((n * J : ℕ) : ℝ) + 1) ^ (1 + J * n) * Dmax * (max 1 v) ^ (n * J) * β ^ K := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_add, pow_one]
          push_cast
          ring
  calc ∑ e : Fin n → D, tInd (Cls ε e) *
        resAvg B (kerMaj B n (extLab e) (pathOff h (extSgn ε) (extLab e)))
      ≤ ∑ e : Fin n → D, (2 * oaiA) ^ (n * J) *
          (Φ (enc (labTup e)) * ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹) :=
        Finset.sum_le_sum fun e _ => hstep1 e
    _ = (2 * oaiA) ^ (n * J) * ∑ e : Fin n → D,
          Φ (enc (labTup e)) * ∏ p ∈ tupSupp (labTup e), (p : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (2 * oaiA) ^ (n * J) * ((((n * J : ℕ) : ℝ) + 1) ^ (1 + J * n) * Dmax *
          (max 1 v) ^ (n * J) * β ^ K) :=
        mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (pow_nonneg hA _)
    _ = _ := by ring

end

end GelfondSarnak.Morphic
