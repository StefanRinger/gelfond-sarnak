import GelfondSarnak.Morphic.RawLowerProof

/-!
# The centering terms: expansion of the centering product

Paper, proof of Proposition d:projected-flatness: "Expand the centering product and remove its
leading term. Each remaining term has `d = uw`, `w > 1` a product of a nonempty subset of its
`𝒵`-primes, coefficient `(−ϑ)^{ω(w)}/w`, and divisibility condition `u ∣ n`. Its cutoff is
`w_d = w_u`. … also `∑_w 1/w = O(1)` and `∑_u A₀^{ω_𝒞(u)}/u ≤ L₀`."

* `centerF_sub_divF_modelPoint`, `ae_centerF_sub_divF`: `Γ_d − 1_{d∣n} =
  ∑_{∅≠W⊆𝒵_d} (−ϑ)^{|W|}/w_W · 1_{(d/w_W)∣n}`;
* `cutoffF_div_wOf`, `omegaCore_div_wOf`: `w_d = w_u`, `ω_𝒞(d) = ω_𝒞(u)`;
* `sum_oaiA_div_le_oaiL0`: `∑_{u∈U} A₀^{ω_𝒞(u)}/u ≤ L₀` for distinct squarefree band products;
* `sum_theta_pow_le`: `∑_W ϑ^{|W|} ≤ (1 + ϑ)^{ω(d)}`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate

/-- `w_W = ∏_{p∈W} p`. -/
def wOf (W : Finset ℕ) : ℕ := ∏ p ∈ W, p

/-- The `𝒵`-primes of `d`. -/
def zPart (B : ℝ) (d : ℕ) : Finset ℕ := d.primeFactors ∩ centerBand B

/-- The nonempty sets of `𝒵`-primes of `d`. -/
def centerIdx (B : ℝ) (d : ℕ) : Finset (Finset ℕ) := (zPart B d).powerset.erase ∅

/-- The coefficient `(−ϑ)^{|W|}/w_W`. -/
def centerCoeff (W : Finset ℕ) : ℝ := (-oaiTheta) ^ W.card / (wOf W : ℝ)

theorem disjoint_core_center (B : ℝ) : Disjoint (coreBand B) (centerBand B) := by
  refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
  have a := (Finset.mem_filter.mp h1).2.2.1
  have b := (Finset.mem_filter.mp h2).2.2.2
  linarith

theorem prime_of_mem_zPart {B : ℝ} {d p : ℕ} (hp : p ∈ zPart B d) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1

theorem prime_of_mem_centerIdx {B : ℝ} {d : ℕ} {W : Finset ℕ} (hW : W ∈ centerIdx B d) :
    ∀ p ∈ W, p.Prime := fun p hp =>
  prime_of_mem_zPart ((Finset.mem_powerset.mp (Finset.mem_of_mem_erase hW)) hp)

theorem subset_of_mem_centerIdx {B : ℝ} {d : ℕ} {W : Finset ℕ} (hW : W ∈ centerIdx B d) :
    W ⊆ zPart B d := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hW)

theorem wOf_pos {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) : 0 < wOf W :=
  Finset.prod_pos fun p hp => (hW p hp).pos

/-- `d = (d / w_W) w_W` and `d / w_W = ∏_{p∣d, p∉W} p` for squarefree `d` and `W` among its
primes. -/
theorem div_wOf_eq {d : ℕ} (hd : Squarefree d) {W : Finset ℕ} (hW : W ⊆ d.primeFactors) :
    d / wOf W = ∏ p ∈ d.primeFactors \ W, p := by
  have h := Finset.prod_sdiff hW (f := fun p => p)
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  have hpos : 0 < wOf W := wOf_pos fun p hp => Nat.prime_of_mem_primeFactors (hW hp)
  calc d / wOf W = ((∏ p ∈ d.primeFactors \ W, p) * wOf W) / wOf W := by rw [wOf, h]
    _ = ∏ p ∈ d.primeFactors \ W, p := Nat.mul_div_cancel _ hpos

theorem wOf_mul_div {d : ℕ} (hd : Squarefree d) {W : Finset ℕ} (hW : W ⊆ d.primeFactors) :
    d / wOf W * wOf W = d := by
  rw [div_wOf_eq hd hW]
  have h := Finset.prod_sdiff hW (f := fun p => p)
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  exact h

theorem primeFactors_div_wOf {d : ℕ} (hd : Squarefree d) {W : Finset ℕ}
    (hW : W ⊆ d.primeFactors) : (d / wOf W).primeFactors = d.primeFactors \ W := by
  rw [div_wOf_eq hd hW, Nat.primeFactors_prod]
  intro p hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1

/-- Products of divisibility tests over distinct primes at the samples. -/
theorem prod_divF_modelPoint_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (N : ℕ → ℕ)
    (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (j n : ℕ) :
    ∏ p ∈ S, divF p (modelPoint N u t j n) = divF (∏ p ∈ S, p) (modelPoint N u t j n) := by
  have h1 : 1 ≤ ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS p hp).pos
  rw [Finset.prod_congr rfl fun p hp => divF_modelPoint (hS p hp).one_lt.le N u t j n,
    divF_modelPoint h1, Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    exact Finset.prod_primes_dvd n (fun p hp => (hS p hp).prime) h
  · intro h p hp
    exact (Finset.dvd_prod_of_mem (fun q => q) hp).trans h

/-- (centering terms) At the samples,
`Γ_d − 1_{d∣n} = ∑_{∅≠W⊆𝒵_d} (−ϑ)^{|W|}/w_W · 1_{(d/w_W)∣n}`. -/
theorem centerF_sub_divF_modelPoint {B : ℝ} {d : ℕ} (hd : Squarefree d)
    (hS : ∀ p ∈ d.primeFactors, p ∈ bandSet B) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ)
    (j n : ℕ) :
    centerF B d (modelPoint N u t j n) - divF d (modelPoint N u t j n) =
      ∑ W ∈ centerIdx B d, centerCoeff W * divF (d / wOf W) (modelPoint N u t j n) := by
  set pt := modelPoint N u t j n with hpt
  set C := d.primeFactors ∩ coreBand B with hC
  set Z := zPart B d with hZ
  have hprimeD : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  -- expansion over all subsets of `Z`
  have hexp : centerF B d pt =
      ∑ W ∈ Z.powerset, centerCoeff W * divF (d / wOf W) pt := by
    unfold centerF
    have e1 : ∏ p ∈ d.primeFactors ∩ centerBand B, (divF p pt - oaiTheta / p) =
        ∏ p ∈ Z, ((-oaiTheta / p) + divF p pt) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      ring
    rw [e1, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W hW => ?_
    have hWZ : W ⊆ Z := Finset.mem_powerset.mp hW
    have hWd : W ⊆ d.primeFactors := hWZ.trans Finset.inter_subset_left
    have hWp : ∀ p ∈ W, p.Prime := fun p hp => hprimeD p (hWd hp)
    have hcoef : ∏ p ∈ W, (-oaiTheta / (p : ℝ)) = centerCoeff W := by
      unfold centerCoeff wOf
      rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
    -- the remaining primes
    have hset : C ∪ (Z \ W) = d.primeFactors \ W := by
      ext p
      simp only [hC, hZ, zPart, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · refine ⟨h1, fun hpW => ?_⟩
          have := (Finset.mem_inter.mp (hWZ hpW)).2
          exact Finset.disjoint_left.mp (disjoint_core_center B) h2 this
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        rcases Finset.mem_union.mp (hS p h1) with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨⟨h1, h⟩, h2⟩
    have hdisj : Disjoint C (Z \ W) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      exact Finset.disjoint_left.mp (disjoint_core_center B) (Finset.mem_inter.mp h1).2
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).2
    have hprod : (∏ p ∈ C, divF p pt) * ∏ p ∈ Z \ W, divF p pt =
        divF (d / wOf W) pt := by
      rw [← Finset.prod_union hdisj, hset, div_wOf_eq hd hWd]
      exact prod_divF_modelPoint_eq (fun p hp => hprimeD p (Finset.mem_sdiff.mp hp).1) N u t j n
    rw [hcoef, ← hprod]
    ring
  rw [hexp, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset Z)]
  have h0 : centerCoeff ∅ * divF (d / wOf ∅) pt = divF d pt := by
    simp [centerCoeff, wOf]
  rw [h0]
  unfold centerIdx
  ring

/-- (centering terms) The expansion holds almost surely on every limit model. -/
theorem ae_centerF_sub_divF {M : ℕ → ℕ} {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ}
    {ξ : Measure ModelPt} (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (hM : ∀ᶠ j in atTop, 1 ≤ M j) {B : ℝ} {d : ℕ} (hd : Squarefree d)
    (hS : ∀ p ∈ d.primeFactors, p ∈ bandSet B) :
    ∀ᵐ ω ∂ξ, centerF B d ω - divF d ω =
      ∑ W ∈ centerIdx B d, centerCoeff W * divF (d / wOf W) ω := by
  refine hξ.ae_mem_of_eventually hM
    (F := {ω | centerF B d ω - divF d ω =
      ∑ W ∈ centerIdx B d, centerCoeff W * divF (d / wOf W) ω})
    (isClosed_eq ((continuous_centerF B d).sub (continuous_divF d))
      (continuous_finsetSum _ fun W _ => continuous_const.mul (continuous_divF _))) ?_
  intro j n _
  exact centerF_sub_divF_modelPoint hd hS N u t j n

/-! ### Cutoffs and core counts of `u = d/w` -/

theorem dvd_iff_dvd_div_wOf {B : ℝ} {d : ℕ} (hd : Squarefree d) {W : Finset ℕ}
    (hW : W ∈ centerIdx B d) {p : ℕ} (hp : p ∈ coreBand B) :
    p ∣ d ↔ p ∣ d / wOf W := by
  have hWd : W ⊆ d.primeFactors := (subset_of_mem_centerIdx hW).trans Finset.inter_subset_left
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
  constructor
  · intro h
    have hpd : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, h, hd.ne_zero⟩
    have hpW : p ∉ W := fun hpW =>
      Finset.disjoint_left.mp (disjoint_core_center B) hp
        (Finset.mem_inter.mp (subset_of_mem_centerIdx hW hpW)).2
    rw [div_wOf_eq hd hWd]
    exact Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_sdiff.mpr ⟨hpd, hpW⟩)
  · intro h
    have hw : wOf W ∣ d := ⟨d / wOf W, by rw [mul_comm, wOf_mul_div hd hWd]⟩
    exact h.trans (Nat.div_dvd_of_dvd hw)

theorem coreCountF_div_wOf {B : ℝ} {d : ℕ} (hd : Squarefree d) {W : Finset ℕ}
    (hW : W ∈ centerIdx B d) : coreCountF B d = coreCountF B (d / wOf W) := by
  funext ω
  unfold coreCountF
  congr 1
  exact Finset.filter_congr fun p hp => by rw [dvd_iff_dvd_div_wOf hd hW hp]

/-- `w_d = w_u` for `u = d/w_W`. -/
theorem cutoffF_div_wOf (φ : ℝ → ℝ) {B : ℝ} {d : ℕ} (hd : Squarefree d) {W : Finset ℕ}
    (hW : W ∈ centerIdx B d) : cutoffF φ B d = cutoffF φ B (d / wOf W) := by
  funext ω
  unfold cutoffF
  rw [coreCountF_div_wOf hd hW]

theorem omegaCore_div_wOf {B : ℝ} {d : ℕ} (hd : Squarefree d) {W : Finset ℕ}
    (hW : W ∈ centerIdx B d) : omegaCore B (d / wOf W) = omegaCore B d := by
  have hWd : W ⊆ d.primeFactors := (subset_of_mem_centerIdx hW).trans Finset.inter_subset_left
  unfold omegaCore
  rw [primeFactors_div_wOf hd hWd]
  congr 1
  ext p
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, fun hpW => ?_⟩, h3⟩
    exact Finset.disjoint_left.mp (disjoint_core_center B) h3
      (Finset.mem_inter.mp (subset_of_mem_centerIdx hW hpW)).2

theorem squarefree_div_wOf {d : ℕ} (hd : Squarefree d) {W : Finset ℕ}
    (hW : W ⊆ d.primeFactors) : Squarefree (d / wOf W) :=
  hd.squarefree_of_dvd (Nat.div_dvd_of_dvd ⟨d / wOf W, by rw [mul_comm, wOf_mul_div hd hW]⟩)

/-! ### Sums against `L₀` -/

/-- The local weight `g(p) = A₀/p` on `𝒞`, `1/p` on `𝒵`. -/
def bandWeight (B : ℝ) (p : ℕ) : ℝ := if p ∈ coreBand B then oaiA / p else 1 / p

theorem oaiA_pow_div_eq_prod {B : ℝ} {u : ℕ} (hu : Squarefree u) :
    oaiA ^ omegaCore B u / (u : ℝ) = ∏ p ∈ u.primeFactors, bandWeight B p := by
  have e : ∀ p ∈ u.primeFactors, bandWeight B p =
      (if p ∈ coreBand B then oaiA else 1) * (1 / (p : ℝ)) := fun p _ => by
    unfold bandWeight; split_ifs <;> ring
  rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
    mul_one, Finset.prod_const]
  have hcard : (u.primeFactors.filter (fun p => p ∈ coreBand B)).card = omegaCore B u := by
    unfold omegaCore; rw [Finset.filter_mem_eq_inter]
  rw [hcard]
  have hprod : ∏ p ∈ u.primeFactors, (1 / (p : ℝ)) = 1 / (u : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hu]
  rw [hprod]; ring

theorem bandWeight_nonneg (B : ℝ) (p : ℕ) : 0 ≤ bandWeight B p := by
  unfold bandWeight
  have : 0 ≤ oaiA := (Real.exp_pos _).le
  split_ifs <;> positivity

theorem prod_one_add_bandWeight (B : ℝ) :
    ∏ p ∈ bandSet B, (1 + bandWeight B p) = oaiL0 B := by
  unfold bandSet oaiL0
  rw [Finset.prod_union (disjoint_core_center B)]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    unfold bandWeight; rw [if_pos hp]
  · refine Finset.prod_congr rfl fun p hp => ?_
    unfold bandWeight
    rw [if_neg fun h => Finset.disjoint_left.mp (disjoint_core_center B) h hp]

/-- `∑_{u∈U} A₀^{ω_𝒞(u)}/u ≤ L₀` for distinct squarefree products of band primes. -/
theorem sum_oaiA_div_le_oaiL0 {B : ℝ} (U : Finset ℕ)
    (hU : ∀ u ∈ U, Squarefree u ∧ ∀ p ∈ u.primeFactors, p ∈ bandSet B) :
    ∑ u ∈ U, oaiA ^ omegaCore B u / (u : ℝ) ≤ oaiL0 B := by
  rw [Finset.sum_congr rfl fun u hu => oaiA_pow_div_eq_prod (hU u hu).1]
  have hinj : Set.InjOn Nat.primeFactors U := by
    intro a ha b hb hab
    rw [← Nat.prod_primeFactors_of_squarefree (hU a ha).1,
      ← Nat.prod_primeFactors_of_squarefree (hU b hb).1, hab]
  rw [← Finset.sum_image (f := fun S => ∏ p ∈ S, bandWeight B p) hinj]
  calc ∑ S ∈ U.image Nat.primeFactors, ∏ p ∈ S, bandWeight B p
      ≤ ∑ S ∈ (bandSet B).powerset, ∏ p ∈ S, bandWeight B p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ =>
          Finset.prod_nonneg fun p _ => bandWeight_nonneg B p
        intro S hS
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hS
        exact Finset.mem_powerset.mpr fun p hp => (hU u hu).2 p hp
    _ = ∏ p ∈ bandSet B, (bandWeight B p + 1) := by
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_const_one, mul_one]
    _ = oaiL0 B := by
        rw [← prod_one_add_bandWeight]
        exact Finset.prod_congr rfl fun p _ => add_comm _ _

theorem abs_centerCoeff {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) :
    |centerCoeff W| = oaiTheta ^ W.card / (wOf W : ℝ) := by
  unfold centerCoeff
  have hw : (0 : ℝ) < wOf W := by exact_mod_cast wOf_pos hW
  rw [abs_div, abs_of_pos hw, abs_pow, abs_neg, abs_of_pos (by unfold oaiTheta; norm_num)]

/-- `∑_{W ⊆ 𝒵_d} ϑ^{|W|} ≤ (1 + ϑ)^{ω(d)}`. -/
theorem sum_theta_pow_le (B : ℝ) (d : ℕ) :
    ∑ W ∈ centerIdx B d, oaiTheta ^ W.card ≤ (1 + oaiTheta) ^ d.primeFactors.card := by
  have hθ : (0 : ℝ) ≤ oaiTheta := by unfold oaiTheta; norm_num
  calc ∑ W ∈ centerIdx B d, oaiTheta ^ W.card
      ≤ ∑ W ∈ (zPart B d).powerset, oaiTheta ^ W.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun W _ _ => pow_nonneg hθ _
    _ = (oaiTheta + 1) ^ (zPart B d).card := by
        rw [← Finset.prod_const, Finset.prod_add]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.prod_const, Finset.prod_const_one, mul_one]
    _ ≤ (1 + oaiTheta) ^ d.primeFactors.card := by
        rw [add_comm]
        exact pow_le_pow_right₀ (by linarith) (Finset.card_le_card Finset.inter_subset_left)

end

end GelfondSarnak.Morphic
