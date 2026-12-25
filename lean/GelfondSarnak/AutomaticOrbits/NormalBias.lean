import GelfondSarnak.Automata.ProductWordBias

/-!
# Biased letter frequencies on few position sets

Paper: proof of `b:automatic-normality`, necessity: "Choose a letter of failed-law probability
`lam0 ≠ 1/m` and put `ε = |lam0 − 1/m|/3`. Let `𝓔_l` be the fixed set of words having a letter
frequency differing from `1/m` by at least `ε` on some possible `I` of size at least
`l/(2bR)`. Under the uniform word law its probability tends to zero: for a centred bounded
indicator `Z`, `𝔼e^{tZ} ≤ e^{2t²}` for `|t| ≤ 1`, so exponential Markov gives at most
`2e^{−ε²|I|/8}` for each `I`. Sum over the polynomially many sets. For the retained starts,
however, the product law … gives `𝓔_l` probability at least `1/2` for large `l`."

The exponential moment bounds are `Automata.OutputLaw.centeredLetterCount_upper_tail` and
`…_lower_tail` (constant `1/4` in the exponent). We use the exponential tail also for the
product law of the retained starts (instead of Chebyshev).

* `normalBiasEvent`: the set `𝓔` for a family `𝓘` of position sets.
* `normal_uniform_bias_le`: its uniform probability is at most `|𝓘| · 2e^{−ε²s/4}`.
* `normal_product_bias_ge`: under a product law with mass `lam0` at the letter on some `I ∈ 𝓘`,
  `|lam0 − 1/m| ≥ 3ε`, its probability is at least `1 − 2e^{−ε²|I|}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata
open scoped BigOperators

variable {A J : Type} [Fintype A] [Fintype J]

/-- The uniform law on the alphabet. -/
def normalUniformLaw (A : Type) [Fintype A] [Nonempty A] : OutputLaw A where
  mass _ := (Fintype.card A : ℝ)⁻¹
  nonnegative _ := by positivity
  total_mass := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem normalUniformLaw_mass [Nonempty A] (x : A) :
    (normalUniformLaw A).mass x = (Fintype.card A : ℝ)⁻¹ := rfl

/-- The number of positions of `I` carrying the letter `a`. -/
def normalLetterCount (word : J → A) (I : Finset (J)) (a : A) : ℕ :=
  (I.filter fun j => word j = a).card

/-- Paper: proof of `b:automatic-normality`, the set `𝓔_l`: words with a letter frequency
differing from `1/m` by at least `ε` on some position set of the family. -/
def normalBiasEvent (𝓘 : Finset (Finset J)) (a : A) (ε : ℝ) : Finset (J → A) :=
  Finset.univ.filter fun word => ∃ I ∈ 𝓘,
    ε * (I.card : ℝ) ≤ |(normalLetterCount word I a : ℝ) - (I.card : ℝ) / (Fintype.card A : ℝ)|

omit [Fintype J] in
/-- The centered letter count against arbitrary laws is the letter count minus the sum of the
letter masses. -/
theorem normal_centered_eq (laws : J → OutputLaw A) (I : Finset (J)) (a : A)
    (word : J → A) :
    OutputLaw.centeredLetterCount laws I a word =
      (normalLetterCount word I a : ℝ) - ∑ j ∈ I, (laws j).mass a := by
  unfold OutputLaw.centeredLetterCount normalLetterCount
  rw [Finset.sum_sub_distrib, Finset.sum_boole]

/-- Event probabilities are subadditive. -/
theorem normal_eventProbability_union_le {B : Type} [Fintype B] [DecidableEq B] (law : OutputLaw B)
    (s t : Finset B) :
    law.eventProbability (s ∪ t) ≤ law.eventProbability s + law.eventProbability t := by
  unfold OutputLaw.eventProbability
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := law.mass)
  have h0 : 0 ≤ ∑ x ∈ s ∩ t, law.mass x := Finset.sum_nonneg fun x _ => law.nonnegative x
  linarith

/-- Event probabilities are subadditive over finite unions. -/
theorem normal_eventProbability_biUnion_le {B ι : Type} [Fintype B] [DecidableEq B] (law : OutputLaw B)
    (T : Finset ι) (f : ι → Finset B) :
    law.eventProbability (T.biUnion f) ≤ ∑ i ∈ T, law.eventProbability (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [OutputLaw.eventProbability]
  | insert i T hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      exact (normal_eventProbability_union_le law _ _).trans (add_le_add le_rfl ih)

/-- Paper: proof of `b:automatic-normality`: the uniform probability of `𝓔` is at most
`|𝓘| · 2e^{−ε²s/4}` when all sets of `𝓘` have at least `s` elements. -/
theorem normal_uniform_bias_le [Nonempty A] (𝓘 : Finset (Finset J)) (a : A) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (s : ℝ) (hs : ∀ I ∈ 𝓘, s ≤ (I.card : ℝ)) :
    (OutputLaw.product (fun _ : J => normalUniformLaw A)).eventProbability
        (normalBiasEvent 𝓘 a ε) ≤
      (𝓘.card : ℝ) * (2 * Real.exp (-(ε ^ 2 * s) / 4)) := by
  have hc : ∀ (I : Finset J) (word : J → A),
      OutputLaw.centeredLetterCount (fun _ : J => normalUniformLaw A) I a word =
        (normalLetterCount word I a : ℝ) - (I.card : ℝ) / (Fintype.card A : ℝ) := by
    intro I word
    rw [normal_centered_eq, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
      normalUniformLaw_mass]
  have hsub : normalBiasEvent 𝓘 a ε ⊆ 𝓘.biUnion (fun I =>
      (Finset.univ.filter fun word : J → A => ε * (I.card : ℝ) ≤
        OutputLaw.centeredLetterCount (fun _ : J => normalUniformLaw A) I a word) ∪
      (Finset.univ.filter fun word : J → A =>
        OutputLaw.centeredLetterCount (fun _ : J => normalUniformLaw A) I a word ≤
          -(ε * (I.card : ℝ)))) := by
    intro word hw
    obtain ⟨I, hI, hbias⟩ := (Finset.mem_filter.mp hw).2
    refine Finset.mem_biUnion.mpr ⟨I, hI, ?_⟩
    rcases le_abs'.mp hbias with h | h
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hc]; linarith⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hc]; linarith⟩)
  refine (OutputLaw.eventProbability_mono
    (OutputLaw.product (fun _ : J => normalUniformLaw A)) hsub).trans ?_
  refine (normal_eventProbability_biUnion_le
    (OutputLaw.product (fun _ : J => normalUniformLaw A)) 𝓘 _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro I hI
  refine (normal_eventProbability_union_le
    (OutputLaw.product (fun _ : J => normalUniformLaw A)) _ _).trans ?_
  have hexp : Real.exp (-(ε ^ 2 * (I.card : ℝ)) / 4) ≤ Real.exp (-(ε ^ 2 * s) / 4) := by
    apply Real.exp_le_exp.mpr
    have : s ≤ I.card := hs I hI
    nlinarith [sq_nonneg ε]
  have h1 := OutputLaw.centeredLetterCount_upper_tail
    (fun _ : J => normalUniformLaw A) I a ε hε hε1
  have h2 := OutputLaw.centeredLetterCount_lower_tail
    (fun _ : J => normalUniformLaw A) I a ε hε hε1
  linarith

/-- Paper: proof of `b:automatic-normality`: under a product law whose letter mass is `lam0` at
every position of some `I ∈ 𝓘`, with `|lam0 − 1/m| ≥ 3ε`, the event `𝓔` has probability at least
`1 − 2e^{−ε²|I|}`. -/
theorem normal_product_bias_ge (𝓘 : Finset (Finset J)) (a : A) (ε : ℝ) (hε : 0 < ε)
    (hε2 : 2 * ε ≤ 1) (laws : J → OutputLaw A) (I : Finset (J)) (hI : I ∈ 𝓘)
    (lam0 : ℝ) (hlaw : ∀ j ∈ I, (laws j).mass a = lam0)
    (hgap : 3 * ε ≤ |lam0 - (Fintype.card A : ℝ)⁻¹|) :
    1 - 2 * Real.exp (-(ε ^ 2 * (I.card : ℝ))) ≤
      (OutputLaw.product laws).eventProbability (normalBiasEvent 𝓘 a ε) := by
  set P := OutputLaw.product laws
  set up := Finset.univ.filter fun word : J → A =>
    (2 * ε) * (I.card : ℝ) ≤ OutputLaw.centeredLetterCount laws I a word
  set lo := Finset.univ.filter fun word : J → A =>
    OutputLaw.centeredLetterCount laws I a word ≤ -((2 * ε) * (I.card : ℝ))
  have h1 := OutputLaw.centeredLetterCount_upper_tail laws I a (2 * ε) (by positivity) hε2
  have h2 := OutputLaw.centeredLetterCount_lower_tail laws I a (2 * ε) (by positivity) hε2
  have hexp : Real.exp (-((2 * ε) ^ 2 * (I.card : ℝ)) / 4) =
      Real.exp (-(ε ^ 2 * (I.card : ℝ))) := by congr 1; ring
  rw [hexp] at h1 h2
  -- the complement of the bias event lies in the two tails
  have hcover : (Finset.univ : Finset (J → A)) ⊆ normalBiasEvent 𝓘 a ε ∪ (up ∪ lo) := by
    intro word _
    by_cases hw : word ∈ normalBiasEvent 𝓘 a ε
    · exact Finset.mem_union_left _ hw
    · apply Finset.mem_union_right
      have hnot : |(normalLetterCount word I a : ℝ) - (I.card : ℝ) / (Fintype.card A : ℝ)| <
          ε * (I.card : ℝ) := by
        by_contra h
        push Not at h
        exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, hI, h⟩)
      have hc : OutputLaw.centeredLetterCount laws I a word =
          (normalLetterCount word I a : ℝ) - (I.card : ℝ) * lam0 := by
        rw [normal_centered_eq, Finset.sum_congr rfl hlaw, Finset.sum_const, nsmul_eq_mul]
      have hdiff : (normalLetterCount word I a : ℝ) - (I.card : ℝ) / (Fintype.card A : ℝ) =
          OutputLaw.centeredLetterCount laws I a word +
            (I.card : ℝ) * (lam0 - (Fintype.card A : ℝ)⁻¹) := by
        rw [hc]; ring
      rw [hdiff] at hnot
      have hcard0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
      have hbig : 3 * ε * (I.card : ℝ) ≤ |(I.card : ℝ) * (lam0 - (Fintype.card A : ℝ)⁻¹)| := by
        rw [abs_mul, abs_of_nonneg hcard0]
        nlinarith
      by_contra hno
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_le, up, lo] at hno
      have habs : |OutputLaw.centeredLetterCount laws I a word| < 2 * ε * (I.card : ℝ) :=
        abs_lt.mpr ⟨by linarith [hno.2], hno.1⟩
      have := abs_add_le (OutputLaw.centeredLetterCount laws I a word +
        (I.card : ℝ) * (lam0 - (Fintype.card A : ℝ)⁻¹))
        (-OutputLaw.centeredLetterCount laws I a word)
      rw [show OutputLaw.centeredLetterCount laws I a word +
          (I.card : ℝ) * (lam0 - (Fintype.card A : ℝ)⁻¹) +
          -OutputLaw.centeredLetterCount laws I a word =
          (I.card : ℝ) * (lam0 - (Fintype.card A : ℝ)⁻¹) by ring, abs_neg] at this
      linarith
  have htotal : P.eventProbability Finset.univ = 1 := by
    simp [OutputLaw.eventProbability, OutputLaw.total_mass]
  have hmono := OutputLaw.eventProbability_mono P hcover
  rw [htotal] at hmono
  have hu := normal_eventProbability_union_le P (normalBiasEvent 𝓘 a ε) (up ∪ lo)
  have hu2 := normal_eventProbability_union_le P up lo
  have h1' : P.eventProbability up ≤ Real.exp (-(ε ^ 2 * (I.card : ℝ))) := h1
  have h2' : P.eventProbability lo ≤ Real.exp (-(ε ^ 2 * (I.card : ℝ))) := h2
  have hall : 1 ≤ P.eventProbability (normalBiasEvent 𝓘 a ε) +
      (Real.exp (-(ε ^ 2 * (I.card : ℝ))) + Real.exp (-(ε ^ 2 * (I.card : ℝ)))) :=
    hmono.trans (hu.trans (add_le_add le_rfl (hu2.trans (add_le_add h1' h2'))))
  linarith

/-- `normal_uniform_bias_le` as an explicit sum, free of the instance on `J → A`. -/
theorem normal_uniform_bias_sum_le [Nonempty A] (𝓘 : Finset (Finset J)) (a : A) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (s : ℝ) (hs : ∀ I ∈ 𝓘, s ≤ (I.card : ℝ)) :
    ∑ w ∈ normalBiasEvent 𝓘 a ε, ∏ j : J, (normalUniformLaw A).mass (w j) ≤
      (𝓘.card : ℝ) * (2 * Real.exp (-(ε ^ 2 * s) / 4)) :=
  normal_uniform_bias_le 𝓘 a ε hε hε1 s hs

/-- `normal_product_bias_ge` as an explicit sum, free of the instance on `J → A`. -/
theorem normal_product_bias_sum_ge (𝓘 : Finset (Finset J)) (a : A) (ε : ℝ) (hε : 0 < ε)
    (hε2 : 2 * ε ≤ 1) (laws : J → OutputLaw A) (I : Finset J) (hI : I ∈ 𝓘)
    (lam0 : ℝ) (hlaw : ∀ j ∈ I, (laws j).mass a = lam0)
    (hgap : 3 * ε ≤ |lam0 - (Fintype.card A : ℝ)⁻¹|) :
    1 - 2 * Real.exp (-(ε ^ 2 * (I.card : ℝ))) ≤
      ∑ w ∈ normalBiasEvent 𝓘 a ε, ∏ j : J, (laws j).mass (w j) :=
  normal_product_bias_ge 𝓘 a ε hε hε2 laws I hI lam0 hlaw hgap

end GelfondSarnak.AutomaticOrbits
