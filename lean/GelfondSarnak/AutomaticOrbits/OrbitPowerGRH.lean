import GelfondSarnak.AutomaticOrbits.OrbitCoreLevel
import GelfondSarnak.GRH.Exponents

/-!
# Twisted sums over progression cuts

Finite-sum tools for `AutomaticOrbitPowerStatement` (power saving with progressions and twists
`e(Q₀(n))`), the twisted versions of `OrbitCoreG`:

* `OrbitPowerG.grh_finset_sum_twist`, `OrbitPowerG.grh_cut_sum`: Lemma `a:grh-progression` /
  `a:polynomial-twist` (with the proved `Unconditional.grhDirichlet`) for a finite family of
  progression-interval functions, summed against `u(n) e(Q₀(n))` on an interval or on a
  progression cut (the cut modulus `m` costs a factor `m`);
* `OrbitPowerG.cmp_cut_sum`: Proposition `b:z1-comparison` with twist on every residue class
  modulo `R` inside a progression cut (factor `R m`);
* `OrbitPowerG.cut_card_le`: a cut of modulus `m` has at most `N/m + 1` elements in `[1, N]`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata GelfondSarnak.PisotNumeration GelfondSarnak.Targets

namespace OrbitPowerG

/-- `‖e(x)‖ = 1` (a copy of `LocalLaws.bg_norm_eR`). -/
theorem norm_eR_eq_one (x : ℝ) : ‖eR x‖ = 1 := by
  unfold eR
  rw [show (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `eR = e` (a copy of `PisotNumeration.eR_eq_e`, `PisotNumeration/CAperPhase.lean`). -/
theorem eR_eq_e' (t : ℝ) : eR t = GelfondSarnak.e t := by
  rw [eR, GelfondSarnak.e_eq_exp]
  congr 1
  push_cast
  ring

/-- Paper: Lemma `a:polynomial-twist` (with `Unconditional.grhDirichlet`) for a finite family
of progression-interval functions on an interval, twisted by `e(Q₀(n))`. -/
theorem grh_finset_sum_twist (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (I : Finset ι) (N : ℕ), 2 ≤ N → ∀ R : ℕ, 1 ≤ R →
      ∀ (p : ι → ℕ → Prop) [∀ i, DecidablePred (p i)] (g : ι → ZMod R → ℂ),
      (∀ i ∈ I, ∀ a, ‖g i a‖ ≤ 1) →
      (∀ i ∈ I, ∀ x y z : ℕ, x ≤ y → y ≤ z → p i x → p i z → p i y) →
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k →
      ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₂ ≤ N →
        ‖∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            ∑ i ∈ I, (if p i n then g i n else 0)‖ ≤
          ((I.card : ℝ) * R) * (C * (N : ℝ) ^ (1 - GRH.polynomialExponent k)) := by
  obtain ⟨C, hC, hfam⟩ := grh_signed_interval_family_bound Unconditional.grhDirichlet k
  refine ⟨C, hC, ?_⟩
  intro ι I N hN R hR p _ g hg hp u hu Q₀ hQ₀ m₁ m₂ hm₁ hm₂
  have : NeZero R := ⟨by omega⟩
  have hord : ∀ x : ↥I × ZMod R,
      Set.OrdConnected (((Finset.Icc m₁ m₂).filter (p x.1) : Finset ℕ) : Set ℕ) := by
    intro x
    rw [Set.ordConnected_iff]
    intro a ha b hb _ y hy
    simp only [Finset.coe_filter, Finset.mem_Icc] at ha hb ⊢
    exact ⟨⟨ha.1.1.trans hy.1, hy.2.trans hb.1.2⟩,
      hp x.1 x.1.2 a y b hy.1 hy.2 ha.2 hb.2⟩
  have h := hfam (↥I × ZMod R) N hN Q₀ hQ₀ R hR (fun x => x.2) (fun x => g x.1 x.2)
    (fun x => (Finset.Icc m₁ m₂).filter (p x.1)) (fun x => hg x.1 x.1.2 x.2) hord
    (fun x n hn => hm₁.trans (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1)
    (fun x n hn => (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).2.trans hm₂) u hu
  have hcard : (Fintype.card (↥I × ZMod R) : ℝ) = (I.card : ℝ) * R := by
    rw [Fintype.card_prod, Fintype.card_coe, ZMod.card]
    push_cast
    ring
  rw [hcard] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  have hper : ∀ i : ↥I, ∑ a : ZMod R, g i.1 a *
      ∑ n ∈ ((Finset.Icc m₁ m₂).filter (p i.1)).filter (fun n : ℕ => (n : ZMod R) = a),
        (u.value n : ℂ) * GelfondSarnak.e (Polynomial.eval (n : ℝ) Q₀) =
      ∑ n ∈ (Finset.Icc m₁ m₂).filter (p i.1),
        (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * g i.1 n := by
    intro i
    rw [← Finset.sum_fiberwise ((Finset.Icc m₁ m₂).filter (p i.1)) (fun n => (n : ZMod R))
      (fun n => (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * g i.1 n)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [(Finset.mem_filter.1 hn).2, eR_eq_e']
    ring
  calc ∑ n ∈ Finset.Icc m₁ m₂, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
        ∑ i ∈ I, (if p i n then g i n else 0)
      = ∑ i ∈ I, ∑ n ∈ (Finset.Icc m₁ m₂).filter (p i),
          (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * g i n := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> simp
    _ = ∑ i : ↥I, ∑ n ∈ (Finset.Icc m₁ m₂).filter (p i.1),
          (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * g i.1 n :=
        (Finset.sum_coe_sort I (fun i => ∑ n ∈ (Finset.Icc m₁ m₂).filter (p i),
          (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * g i n)).symm
    _ = _ := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => (hper i).symm

/-- Membership in a progression cut. -/
theorem mem_cut_indices (cut : ProgressionCut) (N n : ℕ) :
    n ∈ cut.indices N ↔ (1 ≤ n ∧ n ≤ N) ∧ cut.lower ≤ (n : ℝ) ∧ (n : ℝ) ≤ cut.upper ∧
      Int.ModEq (cut.modulus : ℤ) (n : ℤ) cut.residue := by
  simp only [ProgressionCut.indices, Finset.mem_filter, Finset.mem_Icc]

/-- The twisted family bound on a progression cut of modulus `m`: the cut costs a factor `m`. -/
theorem grh_cut_sum (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (I : Finset ι) (N : ℕ), 2 ≤ N → ∀ R : ℕ, 1 ≤ R →
      ∀ (p : ι → ℕ → Prop) [∀ i, DecidablePred (p i)] (g : ι → ZMod R → ℂ),
      (∀ i ∈ I, ∀ a, ‖g i a‖ ≤ 1) →
      (∀ i ∈ I, ∀ x y z : ℕ, x ≤ y → y ≤ z → p i x → p i z → p i y) →
      ∀ u : ArithmeticWeight, (u = .moebius ∨ u = .liouville) →
      ∀ Q₀ : Polynomial ℝ, Q₀.natDegree ≤ k → ∀ cut : ProgressionCut,
        ‖∑ n ∈ cut.indices N, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
            ∑ i ∈ I, (if p i n then g i n else 0)‖ ≤
          ((I.card : ℝ) * (R * cut.modulus)) *
            (C * (N : ℝ) ^ (1 - GRH.polynomialExponent k)) := by
  obtain ⟨C, hC, htw⟩ := grh_finset_sum_twist k
  refine ⟨C, hC, ?_⟩
  intro ι I N hN R hR p _ g hg hp u hu Q₀ hQ₀ cut
  set m := cut.modulus with hm
  have hm1 : 1 ≤ m := cut.modulus_pos
  set R' := R * m with hR'
  have hR'1 : 1 ≤ R' := Nat.mul_pos hR hm1
  have : NeZero R' := ⟨by omega⟩
  have hdvd : R ∣ R' := dvd_mul_right R m
  set p' : ι → ℕ → Prop := fun i n => p i n ∧ cut.lower ≤ (n : ℝ) ∧ (n : ℝ) ≤ cut.upper
    with hp'
  set g' : ι → ZMod R' → ℂ := fun i a =>
    if Int.ModEq (m : ℤ) ((a.val : ℕ) : ℤ) cut.residue then g i (ZMod.cast a) else 0 with hg'
  have hg'b : ∀ i ∈ I, ∀ a, ‖g' i a‖ ≤ 1 := by
    intro i hi a
    simp only [hg']
    split_ifs
    · exact hg i hi _
    · simp
  have hp'c : ∀ i ∈ I, ∀ x y z : ℕ, x ≤ y → y ≤ z → p' i x → p' i z → p' i y := by
    intro i hi x y z hxy hyz hx hz
    have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
    have hyz' : (y : ℝ) ≤ z := by exact_mod_cast hyz
    exact ⟨hp i hi x y z hxy hyz hx.1 hz.1, hx.2.1.trans hxy', hyz'.trans hz.2.2⟩
  have h := htw I N hN R' hR'1 p' g' hg'b hp'c u hu Q₀ hQ₀ 1 N le_rfl le_rfl
  have hR'R : ((R' : ℕ) : ℝ) = (R : ℝ) * m := by simp only [hR']; push_cast; ring
  rw [hR'R] at h
  refine le_of_eq_of_le ?_ h
  congr 1
  -- the key identity `g' i n = 1[n ≡ r (m)] g i n`
  have hkey : ∀ i (n : ℕ), g' i (n : ZMod R') =
      if Int.ModEq (m : ℤ) (n : ℤ) cut.residue then g i (n : ZMod R) else 0 := by
    intro i n
    simp only [hg', ZMod.val_natCast, ZMod.cast_natCast hdvd]
    have hmod : Int.ModEq (m : ℤ) ((n % R' : ℕ) : ℤ) (n : ℤ) := by
      rw [Int.natCast_modEq_iff]
      exact Nat.mod_mod_of_dvd n (dvd_mul_left m R)
    by_cases hc : Int.ModEq (m : ℤ) (n : ℤ) cut.residue
    · rw [if_pos (hmod.trans hc), if_pos hc]
    · rw [if_neg (fun h' => hc (hmod.symm.trans h')), if_neg hc]
  have hsub : cut.indices N ⊆ Finset.Icc 1 N := fun n hn =>
    Finset.mem_Icc.2 ((mem_cut_indices cut N n).1 hn).1
  have hpt : ∀ n ∈ cut.indices N, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
      ∑ i ∈ I, (if p i n then g i n else 0) =
      (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
      ∑ i ∈ I, (if p' i n then g' i n else 0) := by
    intro n hc
    have hc' := (mem_cut_indices cut N n).1 hc
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hkey, if_pos hc'.2.2.2]
    simp only [hp']
    by_cases hpi : p i n
    · rw [if_pos hpi, if_pos ⟨hpi, hc'.2.1, hc'.2.2.1⟩]
    · rw [if_neg hpi, if_neg (fun h' => hpi h'.1)]
  rw [Finset.sum_congr rfl hpt]
  apply Finset.sum_subset hsub
  intro n hn hc
  have hzero : ∀ i, (if p' i n then g' i (n : ZMod R') else 0) = 0 := by
    intro i
    rw [hkey]
    simp only [hp']
    by_cases hpi : p i n ∧ cut.lower ≤ (n : ℝ) ∧ (n : ℝ) ≤ cut.upper
    · rw [if_pos hpi]
      have hn' := Finset.mem_Icc.1 hn
      have : ¬ Int.ModEq (m : ℤ) (n : ℤ) cut.residue := fun h' =>
        hc ((mem_cut_indices cut N n).2 ⟨hn', hpi.2.1, hpi.2.2, h'⟩)
      rw [if_neg this]
    · rw [if_neg hpi]
  rw [Finset.sum_eq_zero (fun i _ => hzero i), mul_zero]

/-- Paper: Proposition `b:z1-comparison` with twist `e(Q₀(n))` on every residue class modulo
`R` inside a progression cut of modulus `m`, with bounded coefficients depending on the class
(factor `R m`). -/
theorem cmp_cut_sum {t' : ℕ} {Q : Fin t' → ℕ} (hQ : ∀ c, 2 ≤ Q c)
    {S : Fin t' → Type} [∀ c, Fintype (S c)] [∀ c, DecidableEq (S c)]
    {M : ∀ c, Automaton (Q c) (S c)} (F : ∀ c, ResetFrame (M c)) {P : Polynomial ℚ}
    (hPn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) {B₀ η₀ C₀ : ℝ} {k : ℕ}
    (hcmp : ∀ X : ℝ, 2 ≤ X →
      ∀ b : Fin t' → ℤ, (∀ a, |((b a : ℤ) : ℝ)| ≤ X ^ B₀) →
      ∀ o : ∀ a, S a → ℂ, (∀ a s, ‖o a s‖ ≤ 1) →
      (∀ a s, o a ((M a).step ⟨0, by have := hQ a; omega⟩ s) = o a s) →
      ∀ w : ArithmeticWeight, ∀ cut : ProgressionCut, cut.upper ≤ X →
      ∀ Q : Polynomial ℝ, Q.natDegree ≤ k →
        ‖∑ n ∈ (cut.indices ⌊X⌋₊).filter (fun n => ∀ a, 0 ≤ intEval P n + b a),
            (w.value n : ℂ) * eR (Q.eval (n : ℝ)) *
              (∏ a, (M a).lsdOutput (hQ a) (o a) (intEval P n + b a).toNat -
                ∏ a, autStructuredMean (F a) (hQ a) (o a) (intEval P n + b a).toNat)‖ ≤
          C₀ * X ^ (1 - η₀))
    (X : ℝ) (hX : 2 ≤ X) (b : Fin t' → ℕ) (hb : ∀ c, (b c : ℝ) ≤ X ^ B₀)
    (o : ∀ a, S a → ℂ) (ho : ∀ a s, ‖o a s‖ ≤ 1)
    (hoz : ∀ a s, o a ((M a).step ⟨0, by have := hQ a; omega⟩ s) = o a s)
    (u : ArithmeticWeight) (R : ℕ) [NeZero R] (κ : ZMod R → ℂ) (hκ : ∀ a, ‖κ a‖ ≤ 1)
    (cut : ProgressionCut) (hcut : cut.upper ≤ X) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k) :
    ‖∑ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * (κ (n : ZMod R) *
        (∏ c, (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c) -
          ∏ c, autStructuredMean (F c) (hQ c) (o c) ((intEval P n).toNat + b c)))‖ ≤
      (R * cut.modulus) * (C₀ * X ^ (1 - η₀)) := by
  set m := cut.modulus with hm
  have hm1 : 1 ≤ m := cut.modulus_pos
  set R' := R * m with hR'
  have hR0 : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hR'1 : 1 ≤ R' := Nat.mul_pos hR0 hm1
  have : NeZero R' := ⟨by omega⟩
  have hdvd : R ∣ R' := dvd_mul_right R m
  have hbZ : ∀ c, |(((b c : ℕ) : ℤ) : ℝ)| ≤ X ^ B₀ := fun c => by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hb c
  set f : ℕ → ℂ := fun n => (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
    (∏ c, (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c) -
      ∏ c, autStructuredMean (F c) (hQ c) (o c) ((intEval P n).toNat + b c)) with hf
  have hE0 : 0 ≤ C₀ * X ^ (1 - η₀) :=
    (norm_nonneg _).trans (hcmp X hX (fun c => (b c : ℤ)) hbZ o ho hoz u cut hcut Q₀ hQ₀)
  have hrw : ∀ n ∈ cut.indices ⌊X⌋₊, (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * (κ (n : ZMod R) *
      (∏ c, (M c).lsdOutput (hQ c) (o c) ((intEval P n).toNat + b c) -
        ∏ c, autStructuredMean (F c) (hQ c) (o c) ((intEval P n).toNat + b c))) =
      (fun a : ZMod R' => κ (ZMod.cast a)) (n : ZMod R') * f n := by
    intro n _
    simp only [hf, ZMod.cast_natCast hdvd]
    ring
  rw [Finset.sum_congr rfl hrw]
  have hR'R : ((R' : ℕ) : ℝ) = (R : ℝ) * m := by simp only [hR']; push_cast; ring
  rw [← hR'R]
  refine OrbitCoreG.norm_sum_residue_le _ f _ (fun a => hκ _) _ fun a => ?_
  by_cases ha : Int.ModEq (m : ℤ) ((a.val : ℕ) : ℤ) cut.residue
  · let cut' : ProgressionCut := ⟨cut.lower, cut.upper, ((a.val : ℕ) : ℤ), R', hR'1⟩
    have h := hcmp X hX (fun c => (b c : ℤ)) hbZ o ho hoz u cut' hcut Q₀ hQ₀
    have hset : (cut'.indices ⌊X⌋₊).filter
        (fun n => ∀ c, 0 ≤ intEval P n + (fun c => (b c : ℤ)) c) =
        (cut.indices ⌊X⌋₊).filter (fun n : ℕ => (n : ZMod R') = a) := by
      ext n
      rw [Finset.mem_filter, Finset.mem_filter, mem_cut_indices, mem_cut_indices]
      constructor
      · rintro ⟨⟨hnI, h1, h2, h3⟩, _⟩
        have h3' : Int.ModEq (R' : ℤ) (n : ℤ) ((a.val : ℕ) : ℤ) := h3
        have h4 : Int.ModEq (m : ℤ) (n : ℤ) ((a.val : ℕ) : ℤ) := by
          have : Int.ModEq ((R : ℤ) * (m : ℤ)) (n : ℤ) ((a.val : ℕ) : ℤ) := by
            have e : ((R' : ℕ) : ℤ) = (R : ℤ) * (m : ℤ) := by simp only [hR']; push_cast; ring
            rw [← e]
            exact h3'
          exact this.of_mul_left _
        refine ⟨⟨hnI, h1, h2, h4.trans ha⟩, ?_⟩
        have := (ZMod.intCast_eq_intCast_iff (n : ℤ) ((a.val : ℕ) : ℤ) R').2 h3'
        simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using this
      · rintro ⟨⟨hnI, h1, h2, _⟩, h4⟩
        refine ⟨⟨hnI, h1, h2, ?_⟩, fun c => ?_⟩
        · apply (ZMod.intCast_eq_intCast_iff (n : ℤ) ((a.val : ℕ) : ℤ) R').1
          simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using h4
        · have := PrimeLevel.intEval_nonneg hPn hnI.1
          positivity
    rw [hset] at h
    refine le_of_eq_of_le ?_ h
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := ((mem_cut_indices cut _ n).1 (Finset.mem_filter.1 hn).1).1.1
    simp only [hf, OrbitCoreL.toNat_add_eq hPn hn1]
  · have hempty : (cut.indices ⌊X⌋₊).filter (fun n : ℕ => (n : ZMod R') = a) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      rw [Finset.mem_filter, mem_cut_indices] at hn
      obtain ⟨⟨_, _, _, h3⟩, h4⟩ := hn
      have h5 : Int.ModEq (R' : ℤ) (n : ℤ) ((a.val : ℕ) : ℤ) := by
        apply (ZMod.intCast_eq_intCast_iff (n : ℤ) ((a.val : ℕ) : ℤ) R').1
        simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using h4
      have h6 : Int.ModEq (m : ℤ) (n : ℤ) ((a.val : ℕ) : ℤ) := by
        have : Int.ModEq ((R : ℤ) * (m : ℤ)) (n : ℤ) ((a.val : ℕ) : ℤ) := by
          have e : ((R' : ℕ) : ℤ) = (R : ℤ) * (m : ℤ) := by simp only [hR']; push_cast; ring
          rw [← e]
          exact h5
        exact this.of_mul_left _
      exact ha (h6.symm.trans h3)
    rw [hempty, Finset.sum_empty, norm_zero]
    exact hE0

/-- A progression cut of modulus `m` has at most `N/m + 1` elements in `[1, N]`. -/
theorem cut_card_le (cut : ProgressionCut) (N : ℕ) :
    ((cut.indices N).card : ℝ) ≤ (N : ℝ) / cut.modulus + 1 := by
  set m := cut.modulus with hm
  have hm1 : 1 ≤ m := cut.modulus_pos
  have hc : (cut.indices N).card ≤ N / m + 1 := by
    calc (cut.indices N).card ≤ (Finset.range (N / m + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun n => n / m)
          · intro n hn
            have hn' := (mem_cut_indices cut N n).1 (Finset.mem_coe.1 hn)
            exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le
              (Nat.div_le_div_right hn'.1.2)))
          · intro n hn n' hn' hnn
            have h1 := (mem_cut_indices cut N n).1 (Finset.mem_coe.1 hn)
            have h2 := (mem_cut_indices cut N n').1 (Finset.mem_coe.1 hn')
            have hmod : n % m = n' % m := Int.natCast_modEq_iff.1 (h1.2.2.2.trans h2.2.2.2.symm)
            have hdiv : n / m = n' / m := hnn
            rw [← Nat.div_add_mod n m, ← Nat.div_add_mod n' m, hdiv, hmod]
      _ = N / m + 1 := Finset.card_range _
  have h1 : (((N / m : ℕ) : ℝ)) ≤ (N : ℝ) / m := Nat.cast_div_le
  calc ((cut.indices N).card : ℝ) ≤ ((N / m + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ (N : ℝ) / m + 1 := by push_cast; linarith

end OrbitPowerG

end GelfondSarnak.AutomaticOrbits
