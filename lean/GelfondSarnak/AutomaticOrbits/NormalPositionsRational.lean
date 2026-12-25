import GelfondSarnak.AutomaticOrbits.NormalNecessary
import GelfondSarnak.AutomaticOrbits.NormalPrimeWindow

/-!
# Positions for polynomials with rational nonconstant coefficients

Paper: proof of `b:automatic-normality`, necessity: "Put `R = Dq^L` and
`I(n) = {0 ≤ j < l : ⌊F(n+j)⌋ ≡ d + q^L t (mod R)}`. … For rational nonconstant coefficients one
class of `n + j mod bR` works, so every start has enough positions."

With `δ` a common denominator of the nonconstant coefficients, `⌊P(m)⌋ mod R` depends only on
`m mod δR` (`normal_poly_floor_periodic`). The required witness `n₀` of `AutTestRequired` gives
the residue on the class of `n₀`; every start has at least `⌊l/(δR)⌋` such positions.

Main result: `normPositionsRational_holds : NormPositionsRationalStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical Filter Topology
open GelfondSarnak.Targets
open scoped BigOperators

/-- A common denominator of finitely many rational reals. -/
theorem normal_common_denominator (S : Finset ℕ) (a : ℕ → ℝ) (h : ∀ i ∈ S, ∃ r : ℚ, a i = r) :
    ∃ δ : ℕ, 0 < δ ∧ ∀ i ∈ S, ∃ z : ℤ, (δ : ℝ) * a i = z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i S hi ih =>
      obtain ⟨δ, hδ, hS⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      obtain ⟨r, hr⟩ := h i (Finset.mem_insert_self i S)
      refine ⟨δ * r.den, Nat.mul_pos hδ r.den_pos, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · refine ⟨δ * r.num, ?_⟩
        rw [hr]
        push_cast
        rw [mul_assoc, ← Rat.cast_natCast r.den, ← Rat.cast_mul, Rat.den_mul_eq_num]
        push_cast; ring
      · obtain ⟨z, hz⟩ := hS j hj
        refine ⟨r.den * z, ?_⟩
        push_cast
        rw [← hz]; ring

/-- The nonconstant coefficients of `P` have a common denominator `δ`. -/
theorem normal_rational_denominator (P : Polynomial ℝ) (hP : RationalNonconstantCoeffs P) :
    ∃ δ : ℕ, 0 < δ ∧ ∀ i : ℕ, 1 ≤ i → ∃ z : ℤ, (δ : ℝ) * P.coeff i = z := by
  obtain ⟨δ, hδ, hS⟩ := normal_common_denominator (Finset.Icc 1 P.natDegree) P.coeff
    (fun i hi => hP i (Finset.mem_Icc.mp hi).1)
  refine ⟨δ, hδ, fun i hi => ?_⟩
  by_cases hid : i ≤ P.natDegree
  · exact hS i (Finset.mem_Icc.mpr ⟨hi, hid⟩)
  · refine ⟨0, ?_⟩
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

/-- Paper: proof of `b:automatic-normality`: with a common denominator `δ` of the nonconstant
coefficients, `P(m) − P(m') ∈ Rℤ` whenever `δR ∣ m − m'`. -/
theorem normal_poly_periodic (P : Polynomial ℝ) (δ R : ℕ)
    (hδ : ∀ i : ℕ, 1 ≤ i → ∃ z : ℤ, (δ : ℝ) * P.coeff i = z) (m m' : ℤ)
    (hmm : ((δ * R : ℕ) : ℤ) ∣ m - m') :
    ∃ w : ℤ, P.eval (m : ℝ) - P.eval (m' : ℝ) = (R : ℝ) * w := by
  obtain ⟨t, ht⟩ := hmm
  have hterm : ∀ i : ℕ, ∃ w : ℤ, P.coeff i * ((m : ℝ) ^ i - (m' : ℝ) ^ i) = (R : ℝ) * w := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨0, by simp⟩
    obtain ⟨z, hz⟩ := hδ i hi
    obtain ⟨s, hs⟩ := sub_dvd_pow_sub_pow m m' i
    refine ⟨z * t * s, ?_⟩
    have hcast : (m : ℝ) ^ i - (m' : ℝ) ^ i = ((m ^ i - m' ^ i : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, hs, ht]
    push_cast
    rw [← hz]; ring
  choose w hw using hterm
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), w i, ?_⟩
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hw i]; ring

/-- The floors are congruent modulo `R` along the classes modulo `δR`. -/
theorem normal_poly_floor_periodic (P : Polynomial ℝ) (δ R : ℕ)
    (hδ : ∀ i : ℕ, 1 ≤ i → ∃ z : ℤ, (δ : ℝ) * P.coeff i = z) (m m' : ℤ)
    (hmm : ((δ * R : ℕ) : ℤ) ∣ m - m') :
    ((Int.floor (P.eval (m : ℝ)) : ℤ) : ZMod R) = ((Int.floor (P.eval (m' : ℝ)) : ℤ) : ZMod R) := by
  obtain ⟨w, hw⟩ := normal_poly_periodic P δ R hδ m m' hmm
  have heq : P.eval (m : ℝ) = P.eval (m' : ℝ) + ((R * w : ℤ) : ℝ) := by push_cast; linarith
  rw [heq, Int.floor_add_intCast]
  push_cast
  simp

/-- At least `⌊l/m⌋` positions `j < l` lie in a prescribed class modulo `m`. -/
theorem normal_class_positions_card (l m : ℕ) (hm : 0 < m) (n : ℕ) (n₀ : ℤ) :
    l / m ≤ ((Finset.univ : Finset (Fin l)).filter fun j =>
      (m : ℤ) ∣ ((n + j.val : ℕ) : ℤ) - n₀).card := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  set r₀ : ℕ := ((n₀ - n) % (m : ℤ)).toNat with hr₀
  have hr₀lt : r₀ < m := by
    have h1 : 0 ≤ (n₀ - n) % (m : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
    have h2 : (n₀ - n) % (m : ℤ) < m := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
    omega
  have hr₀cast : (r₀ : ℤ) = (n₀ - n) % (m : ℤ) := by
    rw [hr₀, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))]
  set f : ℕ → Fin l := fun i => ⟨min (r₀ + m * i) (l - 1), by omega⟩ with hf
  apply le_trans _ (Finset.card_le_card_of_injOn f (s := Finset.range (l / m)) ?_ ?_)
  · simp
  · intro i hi
    have hi' : i < l / m := Finset.mem_range.mp hi
    have hlt : r₀ + m * i < l := by
      have h1 : m * (i + 1) ≤ m * (l / m) := Nat.mul_le_mul_left _ hi'
      have h2 : m * (l / m) ≤ l := Nat.mul_div_le l m
      nlinarith
    have hmin : min (r₀ + m * i) (l - 1) = r₀ + m * i := min_eq_left (by omega)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, hf, hmin]
    have : ((n + (r₀ + m * i) : ℕ) : ℤ) - n₀ = (m : ℤ) * (i - (n₀ - n) / m) := by
      push_cast
      have := Int.emod_add_ediv_mul (n₀ - n) (m : ℤ)
      rw [← hr₀cast] at this
      linarith
    rw [this]
    exact dvd_mul_right _ _
  · intro i hi i' hi' heq
    have hlt : ∀ i, i < l / m → r₀ + m * i < l := by
      intro i hi
      have h1 : m * (i + 1) ≤ m * (l / m) := Nat.mul_le_mul_left _ hi
      have h2 : m * (l / m) ≤ l := Nat.mul_div_le l m
      nlinarith
    have h1 := hlt i (Finset.mem_range.mp hi)
    have h2 := hlt i' (Finset.mem_range.mp hi')
    have := congrArg Fin.val heq
    simp only [hf, min_eq_left (show r₀ + m * i ≤ l - 1 by omega),
      min_eq_left (show r₀ + m * i' ≤ l - 1 by omega)] at this
    have : m * i = m * i' := by omega
    exact Nat.eq_of_mul_eq_mul_left hm this

/-- The residue word of a polynomial input is a real-polynomial residue word. -/
theorem normal_poly_residueWord_mem (P : Polynomial ℝ) (hdeg : 2 ≤ P.natDegree)
    (hlc : 0 < P.leadingCoeff) (R : ℕ) [NeZero R] (l n : ℕ) :
    normalResidueWord (.polynomial P hdeg hlc) R l n ∈
      Transfer.polynomialResidueWordFinset R P.natDegree l := by
  rw [Transfer.mem_polynomialResidueWordFinset]
  have h := Transfer.sequenceWord_floorResidue_mem P P.natDegree le_rfl R l n
  convert h using 1
  funext j
  simp [normalResidueWord, sequenceWord, Transfer.floorResidueSequence, AdmissibleInput.eval]

/-- Paper: proof of `b:automatic-normality`, rational nonconstant coefficients: every start has
`≥ l/(2δR)` positions. -/
theorem normPositionsRational_holds : NormPositionsRationalStatement := by
  intro P hdeg hlc hrat R _ c b u v hu huv _ hwit
  obtain ⟨n₀, hn₀⟩ := hwit
  obtain ⟨δ, hδ, hδc⟩ := normal_rational_denominator P hrat
  have hRpos : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  set m := δ * R with hm
  have hmpos : 0 < m := Nat.mul_pos hδ hRpos
  obtain ⟨γ₀, hγ₀, hcount⟩ := normal_window_count hu huv b
  refine ⟨γ₀, 2 * m, P.natDegree, 2 * m, hγ₀, by positivity, fun l hl => ?_⟩
  filter_upwards [hcount] with X hX
  refine hX.trans ?_
  have hsub : ((Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n => b = true → Nat.Prime n) ⊆
      (Finset.Icc ⌈u * X⌉₊ ⌊v * X⌋₊).filter fun n => (b = true → Nat.Prime n) ∧
        normalResidueWord (.polynomial P hdeg hlc) R l n ∈
          Transfer.polynomialResidueWordFinset R P.natDegree l ∧
        (l : ℝ) ≤ (2 * m : ℕ) * ((normalHitSet (normalResidueWord (.polynomial P hdeg hlc) R l n)
          (c : ZMod R)).card : ℝ) := by
    intro n hn
    obtain ⟨hnI, hnp⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hnI, hnp, normal_poly_residueWord_mem P hdeg hlc R l n, ?_⟩
    -- the class of `n₀` hits the residue
    have hclass : ((Finset.univ : Finset (Fin l)).filter fun j =>
        (m : ℤ) ∣ ((n + j.val : ℕ) : ℤ) - n₀) ⊆
        normalHitSet (normalResidueWord (.polynomial P hdeg hlc) R l n) (c : ZMod R) := by
      intro j hj
      have hdvd := (Finset.mem_filter.mp hj).2
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      show ((Int.floor (P.eval ((n + j.val : ℕ) : ℝ)) : ℤ) : ZMod R) = (c : ZMod R)
      have h1 := normal_poly_floor_periodic P δ R hδc ((n + j.val : ℕ) : ℤ) n₀
        (by rw [← hm]; exact_mod_cast hdvd)
      have h2 : ((Int.floor (P.eval (n₀ : ℝ)) : ℤ) : ZMod R) = ((c : ℤ) : ZMod R) :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr hn₀
      have hcastn : (((n + j.val : ℕ) : ℤ) : ℝ) = ((n + j.val : ℕ) : ℝ) := by push_cast; ring
      rw [hcastn] at h1
      rw [h1, h2, Int.cast_natCast]
    have hcard := (normal_class_positions_card l m hmpos n n₀).trans (Finset.card_le_card hclass)
    have hlm : (l : ℝ) ≤ (2 * m : ℕ) * ((l / m : ℕ) : ℝ) := by
      have h1 : l < m * (l / m) + m := by
        have := Nat.lt_div_mul_add (a := l) hmpos; linarith [Nat.mul_comm m (l / m)]
      have h2 : l ≤ 2 * m * (l / m) := by
        have : m ≤ m * (l / m) := by
          have : 1 ≤ l / m := (Nat.le_div_iff_mul_le hmpos).mpr (by omega)
          nlinarith
        nlinarith
      exact_mod_cast h2
    refine hlm.trans ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
  exact_mod_cast Finset.card_le_card hsub

end GelfondSarnak.AutomaticOrbits
