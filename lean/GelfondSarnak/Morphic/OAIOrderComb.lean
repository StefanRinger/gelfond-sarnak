import GelfondSarnak.Morphic.OAITree

/-!
# Chains and antichains in finite partial orders (Mirsky, Erdős–Szekeres)

OAI, proof of Lemma 14.4: "every finite partially ordered set with `u` elements has a chain or an
antichain of size at least `√u` ... The Erdős–Szekeres monotone-subsequence theorem".

This file proves the two combinatorial facts used there.

* `exists_chain_or_antichain` (Mirsky's theorem, dual Dilworth): a finite strict partial order
  with more than `a * b` elements has a chain with `a + 1` elements or an antichain with `b + 1`
  elements. Proof: the height `chainHeight s r x` of `x` is the largest cardinality of a chain in
  `s` whose maximum is `x`. If some height exceeds `a`, a chain of `a + 1` elements exists.
  Otherwise the height maps `s` into `{1, …, a}`, some fiber has more than `b` elements by the
  pigeonhole principle, and elements of equal height are pairwise incomparable, since `r x y`
  forces the height of `y` to exceed the height of `x`.
* `erdos_szekeres_pair` (Erdős–Szekeres): for two injective rankings `f, g` on more than `a * b`
  elements there is a set of `a + 1` elements on which `f` and `g` increase together, or one of
  `b + 1` elements on which they are opposite. It follows from Mirsky's theorem applied to the
  product order `r x y := f x < f y ∧ g x < g y`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

open Classical

section OrderComb

variable {α : Type*}

/-- A finite set is an `r`-chain when any two distinct elements are `r`-comparable. -/
def IsRChain (r : α → α → Prop) (t : Finset α) : Prop :=
  ∀ x ∈ t, ∀ y ∈ t, x ≠ y → r x y ∨ r y x

/-- The `r`-chains inside `s` whose maximum is `x`. -/
noncomputable def chainsTo (s : Finset α) (r : α → α → Prop) (x : α) : Finset (Finset α) :=
  s.powerset.filter (fun t => IsRChain r t ∧ x ∈ t ∧ ∀ y ∈ t, y ≠ x → r y x)

/-- The height of `x`: the largest cardinality of an `r`-chain in `s` with maximum `x`. -/
noncomputable def chainHeight (s : Finset α) (r : α → α → Prop) (x : α) : ℕ :=
  (chainsTo s r x).sup Finset.card

lemma mem_chainsTo {s : Finset α} {r : α → α → Prop} {x : α} {t : Finset α} :
    t ∈ chainsTo s r x ↔ t ⊆ s ∧ IsRChain r t ∧ x ∈ t ∧ ∀ y ∈ t, y ≠ x → r y x := by
  simp [chainsTo]

lemma singleton_mem_chainsTo {s : Finset α} {r : α → α → Prop} {x : α} (hx : x ∈ s) :
    ({x} : Finset α) ∈ chainsTo s r x := by
  rw [mem_chainsTo]
  refine ⟨by simpa using hx, ?_, by simp, ?_⟩
  · intro y hy z hz hyz
    simp only [Finset.mem_singleton] at hy hz
    exact absurd (hy.trans hz.symm) hyz
  · intro y hy hyx
    simp only [Finset.mem_singleton] at hy
    exact absurd hy hyx

lemma exists_chain_eq_height {s : Finset α} {r : α → α → Prop} {x : α} (hx : x ∈ s) :
    ∃ t ∈ chainsTo s r x, t.card = chainHeight s r x := by
  obtain ⟨t, ht, heq⟩ :=
    Finset.exists_mem_eq_sup (chainsTo s r x) ⟨_, singleton_mem_chainsTo hx⟩ Finset.card
  exact ⟨t, ht, heq.symm⟩

lemma height_lt_of_rel {s : Finset α} {r : α → α → Prop} (hirr : ∀ x, ¬ r x x)
    (htrans : ∀ x y z, r x y → r y z → r x z) {x y : α} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : r x y) : chainHeight s r x < chainHeight s r y := by
  obtain ⟨t, ht, hcard⟩ := exists_chain_eq_height (r := r) hx
  rw [mem_chainsTo] at ht
  obtain ⟨hts, hchain, hxt, hmax⟩ := ht
  -- every element of `t` is below `y`
  have hbelow : ∀ z ∈ t, r z y := by
    intro z hz
    by_cases hzx : z = x
    · exact hzx ▸ hxy
    · exact htrans z x y (hmax z hz hzx) hxy
  have hyt : y ∉ t := fun hy' => hirr y (hbelow y hy')
  have hmem : insert y t ∈ chainsTo s r y := by
    rw [mem_chainsTo]
    refine ⟨Finset.insert_subset hy hts, ?_, Finset.mem_insert_self y t, ?_⟩
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact absurd rfl huv
        · exact Or.inr (hbelow v hv')
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Or.inl (hbelow u hu')
        · exact hchain u hu' v hv' huv
    · intro u hu huy
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact absurd rfl huy
      · exact hbelow u hu'
  have hle : (insert y t).card ≤ chainHeight s r y := Finset.le_sup (f := Finset.card) hmem
  rw [Finset.card_insert_of_notMem hyt, hcard] at hle
  omega

/-- Mirsky: a finite strict partial order with more than `a * b` elements has a chain with
`a + 1` elements or an antichain with `b + 1` elements. -/
theorem exists_chain_or_antichain {α : Type*} (s : Finset α) (r : α → α → Prop)
    (hirr : ∀ x, ¬ r x x) (htrans : ∀ x y z, r x y → r y z → r x z) (a b : ℕ)
    (hs : a * b < s.card) :
    (∃ t ⊆ s, t.card = a + 1 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → r x y ∨ r y x) ∨
    (∃ t ⊆ s, t.card = b + 1 ∧ ∀ x ∈ t, ∀ y ∈ t, ¬ r x y) := by
  by_cases hbig : ∃ x ∈ s, a + 1 ≤ chainHeight s r x
  · -- a long chain
    left
    obtain ⟨x, hx, hax⟩ := hbig
    obtain ⟨t, ht, hcard⟩ := exists_chain_eq_height (r := r) hx
    rw [mem_chainsTo] at ht
    obtain ⟨hts, hchain, -, -⟩ := ht
    obtain ⟨u, hut, hucard⟩ := Finset.exists_subset_card_eq (s := t) (n := a + 1) (by omega)
    exact ⟨u, hut.trans hts, hucard, fun x hx y hy hxy => hchain x (hut hx) y (hut hy) hxy⟩
  · -- all heights lie in `{1, …, a}`: pigeonhole on a level set
    right
    push Not at hbig
    have hmaps : ∀ x ∈ s, chainHeight s r x ∈ Finset.Icc 1 a := by
      intro x hx
      rw [Finset.mem_Icc]
      refine ⟨?_, by have := hbig x hx; omega⟩
      have h1 : ({x} : Finset α).card ≤ chainHeight s r x :=
        Finset.le_sup (f := Finset.card) (singleton_mem_chainsTo hx)
      simpa using h1
    have hfiber : ∃ k ∈ Finset.Icc 1 a,
        b < (s.filter fun x => chainHeight s r x = k).card := by
      by_contra hno
      push Not at hno
      have hsum := Finset.card_eq_sum_card_fiberwise (f := chainHeight s r) (s := s)
        (t := Finset.Icc 1 a) (fun x hx => hmaps x hx)
      have hle : s.card ≤ a * b := by
        rw [hsum]
        calc _ ≤ ∑ _k ∈ Finset.Icc 1 a, b := Finset.sum_le_sum hno
          _ = a * b := by simp
      omega
    obtain ⟨k, -, hk⟩ := hfiber
    obtain ⟨u, hu, hucard⟩ :=
      Finset.exists_subset_card_eq (s := s.filter fun x => chainHeight s r x = k) (n := b + 1)
        (by omega)
    refine ⟨u, hu.trans (Finset.filter_subset _ _), hucard, ?_⟩
    intro x hx y hy hxy
    have hx' := hu hx
    have hy' := hu hy
    rw [Finset.mem_filter] at hx' hy'
    have := height_lt_of_rel hirr htrans hx'.1 hy'.1 hxy
    omega

-- The injectivity hypothesis on `f` is part of the stated interface but is not needed in the proof:
-- `f x < f y` already forces `x ≠ y`.
set_option linter.unusedVariables false in
/-- Erdős–Szekeres for two injective rankings: with more than `a * b` elements there is a set of
`a + 1` elements on which `f` and `g` increase together, or one of `b + 1` elements on which
they are opposite. -/
theorem erdos_szekeres_pair {α : Type*} (s : Finset α) (f g : α → ℕ) (hf : Set.InjOn f s)
    (hg : Set.InjOn g s) (a b : ℕ) (hs : a * b < s.card) :
    (∃ t ⊆ s, t.card = a + 1 ∧ ∀ x ∈ t, ∀ y ∈ t, f x < f y → g x < g y) ∨
    (∃ t ⊆ s, t.card = b + 1 ∧ ∀ x ∈ t, ∀ y ∈ t, f x < f y → g y < g x) := by
  rcases exists_chain_or_antichain s (fun x y => f x < f y ∧ g x < g y)
      (fun x h => lt_irrefl _ h.1)
      (fun x y z hxy hyz => ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩) a b hs with
    ⟨t, hts, hcard, hchain⟩ | ⟨t, hts, hcard, hanti⟩
  · left
    refine ⟨t, hts, hcard, ?_⟩
    intro x hx y hy hfxy
    have hne : x ≠ y := by
      rintro rfl
      exact lt_irrefl _ hfxy
    rcases hchain x hx y hy hne with h | h
    · exact h.2
    · exact absurd (h.1.trans hfxy) (lt_irrefl _)
  · right
    refine ⟨t, hts, hcard, ?_⟩
    intro x hx y hy hfxy
    have hng : ¬ g x < g y := fun h => hanti x hx y hy ⟨hfxy, h⟩
    rcases lt_or_eq_of_le (not_lt.mp hng) with h | h
    · exact h
    · have hxy : y = x := hg (hts hy) (hts hx) h
      subst hxy
      exact absurd hfxy (lt_irrefl _)

end OrderComb

end GelfondSarnak.Morphic
