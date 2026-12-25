import GelfondSarnak.AutomaticOrbits.ComparePolyTypeI
import GelfondSarnak.AutomaticOrbits.ComparePolyTypeII
import GelfondSarnak.AutomaticOrbits.CompareTypeIIAssembly

/-!
# The model families in degree at least two

Paper, §`b:rational-models`: "The preparation of §`b:sp-pol` applies with one position
`S_a = {0}` per representative base and the additive constant `b_a` in the model for base `a`.
The selected base is the one carrying the centred output." The global data have the `t`
pairwise multiplicatively independent bases `q_a`, one position per base and twist degree
`max k 1`; the reference base is the selected base. The coefficient box of
`b:glob-coefficient-uniformity` covers the shifts `|b_a| ≤ X^{B₀}` with exponent `B₀ + 1`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Polynomial Transfer PolynomialRows Targets Parameters TestGeometry Filter Local PisotNumeration

/-- Paper: §`b:rational-models`. The global data of the comparison: the `t` bases, one position
per base, twist degree `max k 1`. -/
def cmpGlobalData {t : ℕ} (q : Fin t → ℕ) (hq : ∀ a, 2 ≤ q a) (hind : MulIndependentBases q)
    (sel : Fin t) (k : ℕ) : GlobalData where
  bases :=
    { count := t
      count_pos := Nat.succ_le_of_lt sel.pos
      base := q
      base_ge_two := hq
      distinct := by
        intro i j hij
        by_contra hne
        have h := hind i j hne 1 1 (by simpa using hij)
        omega }
  positionCount := fun _ => 1
  positionCount_pos := fun _ => le_rfl
  twistDegree := max k 1
  twistDegree_pos := le_max_right _ _

theorem cmp_independent_of_mulIndependent {t : ℕ} {q : Fin t → ℕ}
    (hind : MulIndependentBases q) (sel : Fin t) :
    ∀ a, a ≠ sel → ¬ MultiplicativelyDependent (q a) (q sel) := by
  rintro a ha ⟨m, n, hm, hn, h⟩
  have := hind a sel ha m n h
  omega

/-- With one position per base and one group, a label is its base. -/
theorem cmp_label_base_bijective {shape : LocalShape} (hgroups : shape.groups = 1)
    (hpositions : ∀ a, shape.positionCount a = 1) :
    Function.Bijective (fun label : LocalLabel shape => label.2.1) := by
  constructor
  · rintro ⟨g, a, j⟩ ⟨g', a', j'⟩ h
    simp only at h
    subst h
    have hg : g = g' := Fin.ext (by have := g.isLt; have := g'.isLt; omega)
    have h1 := j.isLt
    have h2 := j'.isLt
    have h3 := hpositions a
    have hj : j = j' := Fin.ext (by omega)
    subst hg hj
    rfl
  · intro a
    exact ⟨(⟨0, by omega⟩, ⟨a, ⟨0, by rw [hpositions]; omega⟩⟩), rfl⟩

/-- With one position per base, a label is its group and its base. -/
theorem cmp_label_group_base_bijective {shape : LocalShape}
    (hpositions : ∀ a, shape.positionCount a = 1) :
    Function.Bijective (fun label : LocalLabel shape => (label.1, label.2.1)) := by
  constructor
  · rintro ⟨g, a, j⟩ ⟨g', a', j'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hg, ha⟩ := h
    subst hg ha
    have h1 := j.isLt
    have h2 := j'.isLt
    have h3 := hpositions a
    have hj : j = j' := Fin.ext (by omega)
    subst hj
    rfl
  · rintro ⟨g, a⟩
    exact ⟨(g, ⟨a, ⟨0, by rw [hpositions]; omega⟩⟩), rfl⟩

/-- The zero positions are injective (one position per base). -/
theorem cmp_zeroPositions_injective {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
    (hind : MulIndependentBases q) (sel : Fin t) (k : ℕ) :
    ∀ a, Function.Injective ((fun _ _ => 0 : GlobalPosition (cmpGlobalData q hq hind sel k)) a) := by
  intro a x y _
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  change x.val < 1 at hx
  change y.val < 1 at hy
  omega

/-- The real polynomial of an integer-valued rational polynomial keeps degree and leading
coefficient. -/
theorem cmp_map_natDegree (P : Polynomial ℚ) :
    (P.map (Rat.castHom ℝ)).natDegree = P.natDegree :=
  natDegree_map _

theorem cmp_map_coeff_natDegree (P : Polynomial ℚ) :
    (P.map (Rat.castHom ℝ)).coeff P.natDegree = (P.leadingCoeff : ℝ) := by
  rw [coeff_map]
  rfl

/-- The coefficient box for the shifted polynomials `P + b_a`. -/
theorem cmp_shift_coefficients (P : Polynomial ℚ) {X B₀ : ℝ} (hX : 2 ≤ X)
    (hconst : (∑ i ∈ Finset.range P.natDegree, |(P.map (Rat.castHom ℝ)).coeff i|) ≤ X ^ B₀)
    (s : ℝ) (hs : |s| ≤ X ^ B₀) :
    ∀ i < P.natDegree, |((P.map (Rat.castHom ℝ)) + C s).coeff i| ≤ X ^ (B₀ + 1) := by
  intro i hi
  have hXpos : 0 < X := by linarith
  have hsingle : |(P.map (Rat.castHom ℝ)).coeff i| ≤
      ∑ j ∈ Finset.range P.natDegree, |(P.map (Rat.castHom ℝ)).coeff j| :=
    Finset.single_le_sum (f := fun j => |(P.map (Rat.castHom ℝ)).coeff j|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.mpr hi)
  have hC : |(C s : Polynomial ℝ).coeff i| ≤ |s| := by
    rw [coeff_C]
    split_ifs
    · exact le_rfl
    · simp
  rw [coeff_add]
  calc |(P.map (Rat.castHom ℝ)).coeff i + (C s).coeff i|
      ≤ |(P.map (Rat.castHom ℝ)).coeff i| + |(C s).coeff i| := abs_add_le _ _
    _ ≤ X ^ B₀ + X ^ B₀ := add_le_add (hsingle.trans hconst) (hC.trans hs)
    _ ≤ X ^ B₀ * X := by nlinarith [Real.rpow_nonneg hXpos.le B₀]
    _ = X ^ (B₀ + 1) := (Real.rpow_add_one hXpos.ne' B₀).symm

/-- Paper: §`b:rational-models`, Type I. The Type-I model family of the comparison in degree at
least two, with the selected base as reference base. -/
theorem cmp_poly_typeI_family {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
    (hind : MulIndependentBases q) (sel : Fin t) (P : Polynomial ℚ)
    (hdeg : 2 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) (B₀ : ℝ) (hB₀ : 0 < B₀) (k : ℕ) :
    ∃ (fixed : LocalFixed (globalLocalShape (cmpGlobalData q hq hind sel k) P.natDegree 1
        (by omega) (Or.inl rfl)))
      (c scalePower errorConstant errorPower X₀ : ℝ),
      0 < c ∧ c ≤ 1 / 4 ∧ 0 < scalePower ∧ 0 ≤ errorConstant ∧ 0 < errorPower ∧
      fixed.retained = {fixed.reference} ∧ fixed.reference.2.1 = sel ∧
      CmpTypeIModelFamily ⟨_, fixed⟩ (fun a => a) P B₀ k c scalePower errorConstant
        errorPower X₀ := by
  let data := cmpGlobalData q hq hind sel k
  have hindep := cmp_independent_of_mulIndependent hind sel
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (show q sel ≠ 1 by have := hq sel; omega)
  have hlcR : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlc
  have hmodels := cmp_typeI_original_models data P.natDegree hdeg sel ⟨0, Nat.zero_lt_one⟩
    hindep hp hpdvd (P.leadingCoeff : ℝ) (B₀ + 1) hlcR
  obtain ⟨b, epsilon, scalePower, errorConstant, errorPower, hb, hbSmall, hepsilon, _,
    hscale, herrorConstant, herrorPower, cutoff, length, fixed, configuration, hev⟩ := hmodels
  let PR := P.map (Rat.castHom ℝ)
  let Cst := ∑ i ∈ Finset.range P.natDegree, |PR.coeff i|
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hev.and ((eventually_ge_atTop (2 : ℝ)).and
    (((tendsto_rpow_atTop hepsilon).eventually (eventually_ge_atTop (P.leadingCoeff : ℝ))).and
      ((tendsto_rpow_atTop hB₀).eventually (eventually_ge_atTop Cst)))))
  refine ⟨fixed, b, scalePower, errorConstant, errorPower, X₀, hb, hbSmall, hscale,
    by linarith, herrorPower, configuration.retained_eq, configuration.reference_base_eq, ?_⟩
  intro X hX m hm hmc bsh hbsh Q hQ A L hint
  obtain ⟨hevX, hX2, hlead, hCst⟩ := hX₀ X hX
  have hXpos : 0 < X := by linarith
  have hmUpper : (m : ℝ) ≤ X ^ (2 * b) := by
    rw [mul_comm, Real.rpow_mul hXpos.le]
    simpa only [Real.rpow_two] using hmc
  have hPR : PR.natDegree = P.natDegree := cmp_map_natDegree P
  have hlead' : PR.coeff P.natDegree = (P.leadingCoeff : ℝ) := cmp_map_coeff_natDegree P
  obtain ⟨model, htrunc⟩ := hevX PR hPR hlead'.ge (hlead'.trans_le hlead) (fun _ _ => 0)
    (cmp_zeroPositions_injective hq hind sel k)
    (fun _ _ => by simp only [Nat.cast_zero]; positivity) m hm hmUpper Q
    (hQ.trans (le_max_left _ _)) (fun a => ((bsh a : ℤ) : ℝ))
    (fun a => cmp_shift_coefficients P hX2 hCst _ (hbsh a)) A L hint
  have hinput : ∀ (label : LocalLabel (globalLocalShape data P.natDegree 1 (by omega)
      (Or.inl rfl))) (n : ℤ),
      PR.eval ((m : ℝ) * (n : ℝ) + (((fun _ _ => 0 : GlobalPosition data) label.2.1 label.2.2 :
        ℕ) : ℝ)) + ((bsh label.2.1 : ℤ) : ℝ) =
      cmpLabelInput (fun a => a) P (fun _ => m) bsh label n := by
    intro label n
    simp only [cmpLabelInput, Nat.cast_zero, add_zero, PR]
  have hphase : ∀ n : ℤ, (∑ group : Fin 1, (-1 : ℝ) ^ group.val * Q.eval ((m : ℝ) * (n : ℝ))) =
      Q.eval ((m : ℝ) * (n : ℝ)) := by
    intro n
    simp
  refine ⟨model.congr hinput hphase (fun _ => rfl), ?_⟩
  intro n hn label
  rw [CmpModel.congr_scale, ← hinput]
  exact htrunc n hn label

/-- Paper: §`b:rational-models`, Type II. The Type-II model family of the comparison in degree
at least two, for every outer cutoff `0 < c ≤ 1/4`. -/
theorem cmp_poly_typeII_family {t : ℕ} {q : Fin t → ℕ} (hq : ∀ a, 2 ≤ q a)
    (hind : MulIndependentBases q) (sel : Fin t) (P : Polynomial ℚ)
    (hdeg : 2 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) (B₀ : ℝ) (hB₀ : 0 < B₀) (k : ℕ)
    (c : ℝ) (hc : 0 < c) (hc4 : c ≤ 1 / 4) :
    ∃ (fixed : LocalFixed (globalLocalShape (cmpGlobalData q hq hind sel k) P.natDegree 2
        (by omega) (Or.inr rfl)))
      (scalePower errorConstant errorPower D ρ X₀ : ℝ),
      0 < scalePower ∧ 0 ≤ errorConstant ∧ 0 < errorPower ∧ 0 ≤ D ∧ 0 < ρ ∧
      fixed.retained = {fixed.reference} ∧ fixed.reference.2.1 = sel ∧
      CmpTypeIIModelFamily ⟨_, fixed⟩ (fun g => g) (fun a => a) P B₀ k c scalePower
        errorConstant errorPower D ρ X₀ := by
  let data := cmpGlobalData q hq hind sel k
  have hindep := cmp_independent_of_mulIndependent hind sel
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (show q sel ≠ 1 by have := hq sel; omega)
  have hlcR : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlc
  have hmodels := cmp_typeII_original_models data P.natDegree hdeg sel ⟨0, Nat.zero_lt_one⟩
    hindep hp hpdvd hc hc4 hlcR (B₀ + 1)
  obtain ⟨epsilon, ρ, D, scalePower, errorConstant, errorPower, hepsilon, _, hρ, hD,
    hscale, herrorConstant, herrorPower, cutoff, length, fixed, configuration, hev⟩ := hmodels
  let PR := P.map (Rat.castHom ℝ)
  let Cst := ∑ i ∈ Finset.range P.natDegree, |PR.coeff i|
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hev.and ((eventually_ge_atTop (2 : ℝ)).and
    (((tendsto_rpow_atTop hepsilon).eventually (eventually_ge_atTop (P.leadingCoeff : ℝ))).and
      ((tendsto_rpow_atTop hB₀).eventually (eventually_ge_atTop Cst)))))
  refine ⟨fixed, scalePower, errorConstant, errorPower, D, ρ, X₀, hscale, by linarith,
    herrorPower, hD.le, hρ, configuration.retained_eq, configuration.reference_base_eq, ?_⟩
  intro X hX bsh hbsh Mb Y hMb hY hMbc hYc hlow hup
  obtain ⟨hevX, hX2, hlead, hCst⟩ := hX₀ X hX
  have hXpos : 0 < X := by linarith
  have hXc : 0 < X ^ c := Real.rpow_pos_of_pos hXpos c
  have hsplit : X ^ (1 - c) * X ^ c = X := by
    rw [← Real.rpow_add hXpos]; simp
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hMbpos : (0 : ℝ) < Mb := by exact_mod_cast hMb
  have hYlow : X ^ c / 4 ≤ (Y : ℝ) := by linarith
  have hMlow : X ^ c / 4 ≤ (Mb : ℝ) := by linarith
  have hYup : (Y : ℝ) ≤ 4 * X ^ (1 - c) := by
    have h1 : X ^ c / 2 * (Y : ℝ) < 2 * X := by nlinarith
    nlinarith
  have hMup : (Mb : ℝ) ≤ 4 * X ^ (1 - c) := by
    have h1 : X ^ c / 2 * (Mb : ℝ) < 2 * X := by nlinarith
    nlinarith
  have hPR : PR.natDegree = P.natDegree := cmp_map_natDegree P
  have hlead' : PR.coeff P.natDegree = (P.leadingCoeff : ℝ) := cmp_map_coeff_natDegree P
  have hcoeffP : ∀ i < P.natDegree, |PR.coeff i| ≤ X ^ (B₀ + 1) := by
    intro i hi
    have h := cmp_shift_coefficients P hX2 hCst 0 (by simp; positivity) i hi
    simpa only [map_zero, add_zero] using h
  obtain ⟨badPairs, hcard, hgood⟩ := hevX (Y : ℝ) hYlow hYup Mb hMb hMlow hMup PR hPR hlead'.ge
    (hlead'.trans_le hlead) hcoeffP (fun _ _ => 0)
    (cmp_zeroPositions_injective hq hind sel k)
    (fun _ _ => by simp only [Nat.cast_zero]; positivity)
  refine ⟨badPairs, by nlinarith [hcard], ?_⟩
  intro m₁ hm₁ m₂ hm₂ hpair Q hQ A L hint
  obtain ⟨model, htrunc⟩ := hgood m₁ m₂ hm₁ hm₂ hpair Q (hQ.trans (le_max_left _ _))
    (fun a => ((bsh a : ℤ) : ℝ)) (fun a => cmp_shift_coefficients P hX2 hCst _ (hbsh a)) A L hint
  have hinput : ∀ (label : LocalLabel (globalLocalShape data P.natDegree 2 (by omega)
      (Or.inr rfl))) (n : ℤ),
      PR.eval ((twoGroupMultiplier m₁ m₂ label.1 : ℝ) * (n : ℝ) +
        (((fun _ _ => 0 : GlobalPosition data) label.2.1 label.2.2 : ℕ) : ℝ)) +
        ((bsh label.2.1 : ℤ) : ℝ) =
      cmpLabelInput (fun a => a) P (fun g => twoGroupMultiplier m₁ m₂ g) bsh label n := by
    intro label n
    simp only [cmpLabelInput, Nat.cast_zero, add_zero, PR]
  have hphase : ∀ n : ℤ, (∑ group : Fin 2, (-1 : ℝ) ^ group.val *
      Q.eval ((twoGroupMultiplier m₁ m₂ group : ℝ) * (n : ℝ))) =
      Q.eval ((m₁ : ℝ) * (n : ℝ)) - Q.eval ((m₂ : ℝ) * (n : ℝ)) := by
    intro n
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
      cmp_twoGroupMultiplier_zero, cmp_twoGroupMultiplier_one]
    ring
  refine ⟨model.congr hinput hphase (fun G => by simp), ?_⟩
  intro n hn label
  rw [CmpModel.congr_scale, ← hinput]
  exact htrunc n hn label

end GelfondSarnak.AutomaticOrbits
