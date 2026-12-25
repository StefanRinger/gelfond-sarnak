import GelfondSarnak.Morphic.OAIKernelBound

/-!
# Configurations as prime variables: the description count of OAI Lemmas 13.6 and 13.7

OAI, Lemma 13.6, proof: "A partition of `R` slots has at most `R^R` descriptions. All further
indices have polynomially many choices in `B` per slot ... giving the stated entropy." and
Lemma 13.7: "Sum the selected variables ...".

Lean replacement of slot partitions. A tuple of `N` labels `e : Fin N → ℕ` (squarefree, prime
factors in `S`, at most `J` of them) is encoded by the number `r` of its distinct primes, the
increasing enumeration `f : Fin r → ℕ` of these primes, and the shape
`k ↦ {j : f j ∣ e_k} ⊆ Fin r` (`tupR`, `tupF`, `tupShape`); `decode` inverts it. Then
`∏_{p used} 1/p = ∏_j 1/f(j)` and (`sum_tuple_le`)

`∑_{e∈E} G(e) ∏_{p used} 1/p ≤ ∑_{r ≤ NJ} ∑_{shapes} ∑_{f : Fin r → S} G(decode shape f) ∏_j
1/f(j)`,

where the inner sum runs over *all* `f`, numerical distinctness being dropped ("dropping it is
unnecessary for the progression bound"). There are at most `(r + 1)^{JN}` shapes
(`card_shapes_le`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.MorphicInputs Classical
open scoped BigOperators

variable {N : ℕ}

/-- The primes used by a tuple of labels. -/
def tupSupp (e : Fin N → ℕ) : Finset ℕ := Finset.univ.biUnion fun k => (e k).primeFactors

/-- The number of distinct primes of a tuple. -/
def tupR (e : Fin N → ℕ) : ℕ := (tupSupp e).card

/-- The increasing enumeration of the primes of a tuple. -/
def tupF (e : Fin N → ℕ) : Fin (tupR e) → ℕ := fun j => (tupSupp e).orderEmbOfFin rfl j

/-- The shape: for each label, the indices of its primes. -/
def tupShape (e : Fin N → ℕ) : Fin N → Finset (Fin (tupR e)) :=
  fun k => Finset.univ.filter fun j => tupF e j ∈ (e k).primeFactors

/-- Decoding: `e_k = ∏_{j ∈ shape_k} f(j)`. -/
def decode {r : ℕ} (shape : Fin N → Finset (Fin r)) (f : Fin r → ℕ) : Fin N → ℕ :=
  fun k => ∏ j ∈ shape k, f j

theorem tupF_mem (e : Fin N → ℕ) (j : Fin (tupR e)) : tupF e j ∈ tupSupp e :=
  Finset.orderEmbOfFin_mem _ _ j

theorem tupF_injective (e : Fin N → ℕ) : Function.Injective (tupF e) :=
  ((tupSupp e).orderEmbOfFin rfl).injective

theorem tupF_surj (e : Fin N → ℕ) {p : ℕ} (hp : p ∈ tupSupp e) : ∃ j, tupF e j = p := by
  have := (tupSupp e).range_orderEmbOfFin rfl
  have hp' : p ∈ Set.range ((tupSupp e).orderEmbOfFin rfl) := by
    rw [this]; exact Finset.mem_coe.2 hp
  obtain ⟨j, hj⟩ := hp'
  exact ⟨j, hj⟩

theorem mem_tupSupp {e : Fin N → ℕ} {k : Fin N} {p : ℕ} (hp : p ∈ (e k).primeFactors) :
    p ∈ tupSupp e := Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hp⟩

/-- The shape of a label enumerates its prime factors. -/
theorem image_tupShape (e : Fin N → ℕ) (k : Fin N) :
    (tupShape e k).image (tupF e) = (e k).primeFactors := by
  ext p
  simp only [Finset.mem_image, tupShape, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hp
    obtain ⟨j, hj⟩ := tupF_surj e (mem_tupSupp hp)
    exact ⟨j, hj ▸ hp, hj⟩

theorem card_tupShape (e : Fin N → ℕ) (k : Fin N) :
    (tupShape e k).card = (e k).primeFactors.card := by
  rw [← image_tupShape e k, Finset.card_image_of_injective _ (tupF_injective e)]

theorem decode_tup {e : Fin N → ℕ} (he : ∀ k, Squarefree (e k)) :
    decode (tupShape e) (tupF e) = e := by
  funext k
  unfold decode
  rw [show ∏ j ∈ tupShape e k, tupF e j = ∏ p ∈ (tupShape e k).image (tupF e), p from
    (Finset.prod_image (f := fun p : ℕ => p) fun a _ b _ hab => tupF_injective e hab).symm,
    image_tupShape]
  exact Nat.prod_primeFactors_of_squarefree (he k)

theorem prod_tupSupp_inv (e : Fin N → ℕ) :
    ∏ p ∈ tupSupp e, (p : ℝ)⁻¹ = ∏ j, (tupF e j : ℝ)⁻¹ := by
  rw [← Finset.prod_image (f := fun p : ℕ => (p : ℝ)⁻¹) (s := Finset.univ) (g := tupF e)
    fun a _ b _ hab => tupF_injective e hab]
  congr 1
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun hp => tupF_surj e hp, fun ⟨j, hj⟩ => hj ▸ tupF_mem e j⟩

theorem tupR_le {e : Fin N → ℕ} {J : ℕ} (hJ : ∀ k, (e k).primeFactors.card ≤ J) :
    tupR e ≤ N * J := by
  unfold tupR tupSupp
  calc _ ≤ ∑ k : Fin N, (e k).primeFactors.card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin N, J := Finset.sum_le_sum fun k _ => hJ k
    _ = N * J := by simp

/-- The shapes with at most `J` primes per label. -/
def shapes (r J : ℕ) : Finset (Fin N → Finset (Fin r)) :=
  Fintype.piFinset fun _ => (Finset.univ : Finset (Fin r)).powerset.filter fun A => A.card ≤ J

theorem card_shapes_le (r J : ℕ) :
    ((shapes (N := N) r J).card : ℝ) ≤ ((r : ℝ) + 1) ^ (J * N) := by
  unfold shapes
  rw [Fintype.card_piFinset]
  push_cast
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ N
  -- transport the count of `card_powerset_le_le` along `Fin r ≃ range r`
  have h1 : ((Finset.univ : Finset (Fin r)).powerset.filter fun A => A.card ≤ J).card =
      ((Finset.range r).powerset.filter fun A => A.card ≤ J).card := by
    refine Finset.card_bij (fun A _ => A.map Fin.valEmbedding) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
      refine ⟨fun x hx => ?_, by rw [Finset.card_map]; exact hA.2⟩
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_range.2 y.2
    · intro A _ A' _ h
      exact Finset.map_injective _ h
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      refine ⟨Finset.univ.filter fun j : Fin r => (j : ℕ) ∈ A, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        calc _ ≤ A.card := by
              refine Finset.card_le_card_of_injOn (fun j => (j : ℕ)) ?_ ?_
              · intro j hj
                exact (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
              · intro a _ b _ hab; exact Fin.ext hab
          _ ≤ J := hA.2
      · ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          exact ⟨⟨x, Finset.mem_range.1 (hA.1 hx)⟩, hx, rfl⟩
  rw [h1]
  have := card_powerset_le_le (Finset.range r) J
  rwa [Finset.card_range] at this

/-- The encodings of all tuples with at most `J` primes per label, as a finite sigma type. -/
def encSpace (B : ℝ) (N J : ℕ) :
    Finset ((r : ℕ) × ((Fin N → Finset (Fin r)) × (Fin r → ℕ))) :=
  (Finset.range (N * J + 1)).sigma fun r => shapes r J ×ˢ Fintype.piFinset fun _ => bandSet B

/-- The encoding of a tuple. -/
def enc (e : Fin N → ℕ) : (r : ℕ) × ((Fin N → Finset (Fin r)) × (Fin r → ℕ)) :=
  ⟨tupR e, (tupShape e, tupF e)⟩

/-- The decoding of an encoding. -/
def decEnc (x : (r : ℕ) × ((Fin N → Finset (Fin r)) × (Fin r → ℕ))) : Fin N → ℕ :=
  decode x.2.1 x.2.2

theorem enc_mem {B : ℝ} {J : ℕ} {e : Fin N → ℕ} (hJ : ∀ k, (e k).primeFactors.card ≤ J)
    (hS : ∀ k, (e k).primeFactors ⊆ bandSet B) : enc e ∈ encSpace B N J := by
  unfold enc encSpace
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product]
  refine ⟨Nat.lt_succ_of_le (tupR_le hJ), ?_, ?_⟩
  · simp only [shapes, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    intro k; rw [card_tupShape]; exact hJ k
  · rw [Fintype.mem_piFinset]
    intro j
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (tupF_mem e j)
    exact hS k hk

/-- The description count of OAI Lemma 13.6 in encoded form:
`∑_{e∈E} G(e) ∏_{p used} 1/p ≤ ∑_{(r, shape, f)} G(decode shape f) ∏_j 1/f(j)`. -/
theorem sum_tuple_le (B : ℝ) (J : ℕ) (E : Finset (Fin N → ℕ))
    (hE : ∀ e ∈ E, ∀ k, Squarefree (e k) ∧ (e k).primeFactors ⊆ bandSet B ∧
      (e k).primeFactors.card ≤ J)
    (G : (Fin N → ℕ) → ℝ) (hG : ∀ e, 0 ≤ G e) :
    ∑ e ∈ E, G e * ∏ p ∈ tupSupp e, (p : ℝ)⁻¹ ≤
      ∑ x ∈ encSpace B N J, G (decEnc x) * ∏ j, (x.2.2 j : ℝ)⁻¹ := by
  set F : ((r : ℕ) × ((Fin N → Finset (Fin r)) × (Fin r → ℕ))) → ℝ :=
    fun x => G (decEnc x) * ∏ j, (x.2.2 j : ℝ)⁻¹ with hF
  have hterm : ∀ e ∈ E, G e * ∏ p ∈ tupSupp e, (p : ℝ)⁻¹ = F (enc e) := by
    intro e he
    simp only [hF, enc, decEnc]
    rw [decode_tup fun k => (hE e he k).1, prod_tupSupp_inv]
  have hdec : ∀ e ∈ E, decEnc (enc e) = e := fun e he => decode_tup fun k => (hE e he k).1
  have hinj : Set.InjOn enc (E : Set (Fin N → ℕ)) := by
    intro e he e' he' h
    rw [← hdec e he, ← hdec e' he', h]
  have hF0 : ∀ x ∈ encSpace B N J, 0 ≤ F x := by
    intro x hx
    simp only [encSpace, Finset.mem_sigma, Finset.mem_product, Fintype.mem_piFinset] at hx
    exact mul_nonneg (hG _) (Finset.prod_nonneg fun j _ => inv_nonneg.2 (Nat.cast_nonneg _))
  calc ∑ e ∈ E, G e * ∏ p ∈ tupSupp e, (p : ℝ)⁻¹ = ∑ e ∈ E, F (enc e) :=
        Finset.sum_congr rfl hterm
    _ = ∑ x ∈ E.image enc, F x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ encSpace B N J, F x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ => hF0 x hx
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
        exact enc_mem (fun k => (hE e he k).2.2) (fun k => (hE e he k).2.1)

theorem sum_encSpace_eq (B : ℝ) (N J : ℕ)
    (F : ((r : ℕ) × ((Fin N → Finset (Fin r)) × (Fin r → ℕ))) → ℝ) :
    ∑ x ∈ encSpace B N J, F x =
      ∑ r ∈ Finset.range (N * J + 1), ∑ s ∈ shapes r J,
        ∑ f ∈ Fintype.piFinset (fun _ : Fin r => bandSet B), F ⟨r, (s, f)⟩ := by
  unfold encSpace
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_product]

end

end GelfondSarnak.Morphic
