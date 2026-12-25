import GelfondSarnak.Morphic.RationalIntertwine
import GelfondSarnak.Morphic.ModelHeights

/-!
# Evaluation on multiples and projected multiplicativity

Paper, proof of Theorem `d:weight-spectrum`, "A common model and removal of a moving twist":
"Evaluation on multiples defines a pullback `J_d` from the model at `c` to that at `c/d`, and
counting gives `E_{c/d} J_d F = d E_c(1_{d∣n} F)`, `J_d S^d = S J_d`, `‖J_d‖_{2→2} ≤ √d`. These
identities extend from continuous to bounded measurable functions by equality of measures. In the
projection limits one may use `d l!` on the domain and `l!` on the target, so
`J_d 𝓡_c = 𝓡_{c/d} J_d`. Multiplicativity before the limit, and commutation with the coprimality
indicator, imply (d:projected-multiplicativity) `J_d A° = a(d) A°` on `(n, d) = 1`."

Contents:

* `multPt d`: the map of the model space realizing evaluation on multiples (height `×d`, residue
  phases to the `d`-th power, affine index `(d', r) ↦ ((d'+1)d − 1, r)`), with
  `multPt d (sample n) = sample (dn)` and `S^d ∘ multPt d = multPt d ∘ S`.
* `resFun d G`: continuous residue tests, equal to `G(n mod d)` at the sample `n`
  (the divisibility indicator `1_{d∣n}` and the coprimality indicator `1_{(n,d)=1}`).
* `map_multPt_eq`: `(η_{c/d})_* multPt d = d · η_c|_{d∣n}` for limits along the windows `M_j` and
  `⌊M_j/d⌋` (this is `E_{c/d} J_d F = d E_c(1_{d∣n} F)` for all bounded measurable `F`).
* `projectedMultiplicativity`: `1_{(n,d)=1} J_d A° = a(d) 1_{(n,d)=1} A°` in `L²(η_{c/d})`, for
  `a(d) = lim_j a_j(d)`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace BoundedContinuousFunction

/-! ### Point limits along eventually nonempty windows -/

theorem IsPointLimit.shift {M : ℕ → ℕ} {p : ℕ → ℕ → ModelPt} {ξ : Measure ModelPt}
    (h : IsPointLimit M p ξ) (j₀ : ℕ) :
    IsPointLimit (fun j => M (j + j₀)) (fun j => p (j + j₀)) ξ :=
  ⟨h.1, fun f => (h.2 f).comp (tendsto_add_atTop_nat j₀)⟩

theorem IsPointLimit.ae_mem_of_eventually {M : ℕ → ℕ} {p : ℕ → ℕ → ModelPt}
    {ξ : Measure ModelPt} (h : IsPointLimit M p ξ) (hM : ∀ᶠ j in atTop, 1 ≤ M j)
    {F : Set ModelPt} (hF : IsClosed F) (hmem : ∀ j, ∀ n ∈ Finset.Icc 1 (M j), p j n ∈ F) :
    ∀ᵐ x ∂ξ, x ∈ F := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hM
  exact (h.shift j₀).ae_mem (fun j => hj₀ _ (by omega)) hF (fun j n hn => hmem _ n hn)

/-! ### Evaluation on multiples -/

/-- The affine index of `(d', r)` evaluated at multiples of `d`: `((d'+1)d − 1, r)`. -/
def multIdx (d : ℕ) (i : AffIdx) : AffIdx := ((i.1 + 1) * d - 1, i.2)

def multArr (d : ℕ) (α : AffIdx → ℂ) : AffIdx → ℂ := fun i => α (multIdx d i)

/-- Evaluation on multiples of `d` in the model space. -/
def multPt (d : ℕ) (ω : ModelPt) : ModelPt :=
  ((d : ℝ) * ω.1, fun q => ω.2.1 q ^ d, multArr d ω.2.2.1, multArr d ω.2.2.2.1,
    multArr d ω.2.2.2.2)

theorem continuous_multArr (d : ℕ) : Continuous (multArr d) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_multPt (d : ℕ) : Continuous (multPt d) := by
  unfold multPt
  refine (continuous_const.mul continuous_fst).prodMk (Continuous.prodMk ?_ (Continuous.prodMk ?_
    (Continuous.prodMk ?_ ?_)))
  · exact continuous_pi fun q =>
      ((continuous_apply q).comp (continuous_fst.comp continuous_snd)).pow d
  · exact (continuous_multArr d).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  · exact (continuous_multArr d).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  · exact (continuous_multArr d).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))

theorem measurable_multPt (d : ℕ) : Measurable (multPt d) := (continuous_multPt d).measurable

theorem multIdx_cast {d : ℕ} (hd : 1 ≤ d) (i : AffIdx) :
    (((multIdx d i).1 : ℕ) : ℤ) + 1 = ((i.1 : ℤ) + 1) * d := by
  simp only [multIdx]
  have : 1 ≤ (i.1 + 1) * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  push_cast [Nat.cast_sub this]
  ring

theorem multArr_affArr {d : ℕ} (hd : 1 ≤ d) (b : ℕ → ℂ) (n : ℕ) :
    multArr d (affArr b n) = affArr b (d * n) := by
  funext i
  have h := multIdx_cast hd i
  simp only [multArr, affArr]
  congr 1
  rw [h, show (multIdx d i).2 = i.2 from rfl]
  push_cast
  ring

theorem multPt_modelPoint {d : ℕ} (hd : 1 ≤ d) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ)
    (j n : ℕ) : multPt d (modelPoint N u t j n) = modelPoint N u t j (d * n) := by
  simp only [multPt, modelPoint, multArr_affArr hd, Prod.mk.injEq, and_true]
  constructor
  · push_cast; ring
  · funext q; rw [← pow_mul, Nat.mul_comm n d]

theorem modelShift_iterate_res (ω : ModelPt) (k : ℕ) (q : ℕ) :
    (modelShift^[k] ω).2.1 q = ω.2.1 q * rootQ (q + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show (modelShift^[k] ω).2.1 q * rootQ (q + 1) = _
    rw [ih, pow_succ, mul_assoc]

theorem modelShift_iterate_u (ω : ModelPt) (k : ℕ) :
    (modelShift^[k] ω).2.2.2.1 = affShift^[k] ω.2.2.2.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem affShift_iterate_multArr {d : ℕ} (hd : 1 ≤ d) (α : AffIdx → ℂ) :
    affShift^[d] (multArr d α) = multArr d (affShift α) := by
  funext i
  rw [affShift_iterate_apply]
  show α (multIdx d (i.1, i.2 + (d : ℤ) * ((i.1 : ℤ) + 1))) =
    α ((multIdx d i).1, (multIdx d i).2 + (((multIdx d i).1 : ℤ) + 1))
  rw [multIdx_cast hd]
  simp only [multIdx]
  congr 2
  ring

/-- `S^d ∘ multPt d = multPt d ∘ S` (`J_d S^d = S J_d`). -/
theorem modelShift_iterate_multPt {d : ℕ} (hd : 1 ≤ d) :
    modelShift^[d] ∘ multPt d = multPt d ∘ modelShift := by
  funext ω
  simp only [Function.comp_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · rw [modelShift_iterate_fst]; rfl
  · funext q
    rw [modelShift_iterate_res]
    show ω.2.1 q ^ d * rootQ (q + 1) ^ d = (ω.2.1 q * rootQ (q + 1)) ^ d
    rw [mul_pow]
  · rw [modelShift_iterate_a]
    exact affShift_iterate_multArr hd _
  · rw [modelShift_iterate_u]
    exact affShift_iterate_multArr hd _
  · rw [modelShift_iterate_z]
    exact affShift_iterate_multArr hd _

/-! ### Residue tests -/

/-- A continuous residue test, `G(n mod d)` at the sample `n`. -/
def resFun (d : ℕ) (G : Fin d → ℂ) (ω : ModelPt) : ℂ :=
  clampC 1 (interpPoly d G (ω.2.1 (d - 1)))

theorem continuous_resFun (d : ℕ) (G : Fin d → ℂ) : Continuous (resFun d G) :=
  (continuous_clampC 1).comp ((continuous_interpPoly d G).comp
    ((continuous_apply _).comp (continuous_fst.comp continuous_snd)))

theorem norm_resFun_le (d : ℕ) (G : Fin d → ℂ) (ω : ModelPt) : ‖resFun d G ω‖ ≤ 2 :=
  (norm_clampC_le zero_le_one _).trans (by norm_num)

def resTest (d : ℕ) (G : Fin d → ℂ) : ModelPt →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (resFun d G) (continuous_resFun d G) 2
    (norm_resFun_le d G)

theorem rootQ_pow_mod {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : rootQ d ^ n = rootQ d ^ (n % d) := by
  have hp := isPrimitiveRoot_rootQ hd
  conv_lhs => rw [← Nat.mod_add_div n d, pow_add, pow_mul, hp.pow_eq_one, one_pow, mul_one]

theorem resFun_rootQ_pow {d : ℕ} (hd : 1 ≤ d) {G : Fin d → ℂ} (hG : ∀ r, ‖G r‖ ≤ 1)
    {ω : ModelPt} {n : ℕ} (hω : ω.2.1 (d - 1) = rootQ d ^ n) :
    resFun d G ω = G ⟨n % d, Nat.mod_lt n (by omega)⟩ := by
  rw [resFun, hω, interpPoly_rootQ_pow hd, clampC_of_norm_le (hG _)]

theorem modelPoint_res {d : ℕ} (hd : 1 ≤ d) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ)
    (j n : ℕ) : (modelPoint N u t j n).2.1 (d - 1) = rootQ d ^ n := by
  show rootQ (d - 1 + 1) ^ n = _
  rw [Nat.sub_add_cancel hd]

theorem resFun_modelPoint {d : ℕ} (hd : 1 ≤ d) {G : Fin d → ℂ} (hG : ∀ r, ‖G r‖ ≤ 1)
    (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (j n : ℕ) :
    resFun d G (modelPoint N u t j n) = G ⟨n % d, Nat.mod_lt n (by omega)⟩ :=
  resFun_rootQ_pow hd hG (modelPoint_res hd N u t j n)

theorem resFun_modelShift_iterate {d : ℕ} (hd : 1 ≤ d) (G : Fin d → ℂ) (ω : ModelPt) :
    resFun d G (modelShift^[d] ω) = resFun d G ω := by
  have hp := isPrimitiveRoot_rootQ hd
  unfold resFun
  rw [modelShift_iterate_res, Nat.sub_add_cancel hd, hp.pow_eq_one, mul_one]

/-- The residue phases of the model lie on the roots of unity of each order. -/
def resSupport (d : ℕ) : Set ModelPt :=
  {ω | ω.2.1 (d - 1) ∈ Set.range fun r : Fin d => rootQ d ^ (r : ℕ)}

theorem isClosed_resSupport (d : ℕ) : IsClosed (resSupport d) :=
  (Set.finite_range _).isClosed.preimage ((continuous_apply _).comp (continuous_fst.comp continuous_snd))

theorem modelPoint_mem_resSupport {d : ℕ} (hd : 1 ≤ d) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ)
    (t : ℕ → ℝ) (j n : ℕ) : modelPoint N u t j n ∈ resSupport d :=
  ⟨⟨n % d, Nat.mod_lt n (by omega)⟩, by
    show rootQ d ^ (n % d) = _
    rw [modelPoint_res hd, ← rootQ_pow_mod hd]⟩

theorem resFun_of_mem_resSupport {d : ℕ} (hd : 1 ≤ d) {G : Fin d → ℂ} (hG : ∀ r, ‖G r‖ ≤ 1)
    {ω : ModelPt} (hω : ω ∈ resSupport d) :
    ∃ r : Fin d, ω.2.1 (d - 1) = rootQ d ^ (r : ℕ) ∧ resFun d G ω = G r := by
  obtain ⟨r, hr⟩ := hω
  refine ⟨r, hr.symm, ?_⟩
  rw [resFun_rootQ_pow hd hG hr.symm]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt r.isLt)

/-- The divisibility indicator on residues. -/
def divIndicator (d : ℕ) : Fin d → ℂ := fun r => if (r : ℕ) = 0 then 1 else 0

/-- The coprimality indicator on residues. -/
def copIndicator (d : ℕ) : Fin d → ℂ := fun r => if Nat.Coprime r d then 1 else 0

theorem norm_divIndicator_le (d : ℕ) (r : Fin d) : ‖divIndicator d r‖ ≤ 1 := by
  unfold divIndicator; split_ifs <;> simp

theorem norm_copIndicator_le (d : ℕ) (r : Fin d) : ‖copIndicator d r‖ ≤ 1 := by
  unfold copIndicator; split_ifs <;> simp

theorem resFun_div_modelPoint {d : ℕ} (hd : 1 ≤ d) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ)
    (j n : ℕ) : resFun d (divIndicator d) (modelPoint N u t j n) = if d ∣ n then 1 else 0 := by
  rw [resFun_modelPoint hd (norm_divIndicator_le d)]
  simp only [divIndicator, Nat.dvd_iff_mod_eq_zero]

theorem resFun_cop_modelPoint {d : ℕ} (hd : 1 ≤ d) (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ)
    (j n : ℕ) :
    resFun d (copIndicator d) (modelPoint N u t j n) = if Nat.Coprime n d then 1 else 0 := by
  rw [resFun_modelPoint hd (norm_copIndicator_le d)]
  have h : Nat.Coprime (n % d) d ↔ Nat.Coprime n d := by
    unfold Nat.Coprime; rw [← Nat.gcd_rec, Nat.gcd_comm]
  simp only [copIndicator, h]

/-- The divisibility set `d ∣ n` of the model. -/
def divSet (d : ℕ) : Set ModelPt := {ω | ω.2.1 (d - 1) = 1}

theorem measurableSet_divSet (d : ℕ) : MeasurableSet (divSet d) :=
  (isClosed_eq ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
    continuous_const).measurableSet

theorem resFun_div_eq_indicator {d : ℕ} (hd : 1 ≤ d) {ω : ModelPt} (hω : ω ∈ resSupport d) :
    resFun d (divIndicator d) ω = (divSet d).indicator 1 ω := by
  obtain ⟨r, hr, hval⟩ := resFun_of_mem_resSupport hd (norm_divIndicator_le d) hω
  have hp := isPrimitiveRoot_rootQ hd
  rw [hval]
  by_cases h0 : (r : ℕ) = 0
  · have hmem : ω ∈ divSet d := by
      show ω.2.1 (d - 1) = 1
      rw [hr, h0, pow_zero]
    rw [Set.indicator_of_mem hmem, divIndicator, if_pos h0]; rfl
  · have hmem : ω ∉ divSet d := by
      intro h
      have h1 : rootQ d ^ (r : ℕ) = 1 := by rw [← hr]; exact h
      have := (hp.pow_eq_one_iff_dvd _).mp h1
      exact h0 (Nat.eq_zero_of_dvd_of_lt this r.isLt)
    rw [Set.indicator_of_notMem hmem, divIndicator, if_neg h0]

/-! ### Counting multiples -/

theorem sum_filter_dvd_Icc {β : Type*} [AddCommMonoid β] {d : ℕ} (hd : 1 ≤ d) (M : ℕ)
    (F : ℕ → β) :
    ∑ m ∈ (Finset.Icc 1 M).filter (fun m => d ∣ m), F m =
      ∑ n ∈ Finset.Icc 1 (M / d), F (d * n) := by
  symm
  rw [← Finset.sum_image (s := Finset.Icc 1 (M / d)) (g := fun n => d * n) (f := F)
    (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
  congr 1
  ext m
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩,
      dvd_mul_right d n⟩
    calc d * n ≤ d * (M / d) := Nat.mul_le_mul_left d hn2
      _ ≤ M := Nat.mul_div_le M d
  · rintro ⟨⟨hm1, hm2⟩, ⟨n, rfl⟩⟩
    refine ⟨n, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos n with h | h
      · simp [h] at hm1
      · exact h
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hm2)

theorem tendsto_natDiv_div {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun j => ((M j / d : ℕ) : ℝ) / M j) atTop (𝓝 ((d : ℝ)⁻¹)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hup : ∀ j, ((M j / d : ℕ) : ℝ) / M j ≤ (d : ℝ)⁻¹ := by
    intro j
    rcases Nat.eq_zero_or_pos (M j) with h | h
    · simp only [h, Nat.zero_div, Nat.cast_zero, div_zero]; positivity
    · have hMpos : (0 : ℝ) < M j := by exact_mod_cast h
      rw [div_le_iff₀ hMpos, ← div_eq_inv_mul, le_div_iff₀ hdpos]
      exact_mod_cast Nat.div_mul_le_self (M j) d
  have hlo : ∀ᶠ j in atTop, (d : ℝ)⁻¹ - 1 / M j ≤ ((M j / d : ℕ) : ℝ) / M j := by
    filter_upwards [hM.eventually (eventually_ge_atTop 1)] with j hj
    have hMpos : (0 : ℝ) < M j := by exact_mod_cast hj
    have h1 : (M j : ℝ) < d * (((M j / d : ℕ) : ℝ) + 1) := by
      have := Nat.lt_mul_div_succ (M j) (show 0 < d by omega)
      exact_mod_cast this
    rw [le_div_iff₀ hMpos, sub_mul, one_div, inv_mul_cancel₀ hMpos.ne']
    have : (d : ℝ)⁻¹ * M j < ((M j / d : ℕ) : ℝ) + 1 := by
      rw [inv_mul_lt_iff₀ hdpos]; linarith
    linarith
  have hlim : Tendsto (fun j => (d : ℝ)⁻¹ - 1 / (M j : ℝ)) atTop (𝓝 (d : ℝ)⁻¹) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat.comp hM).const_sub ((d : ℝ)⁻¹)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlo
    (Eventually.of_forall hup)

/-! ### The measure identity `E_{c/d} J_d F = d E_c(1_{d∣n} F)` -/

/-- Paper, proof of Theorem `d:weight-spectrum`: "counting gives
`E_{c/d} J_d F = d E_c(1_{d∣n} F)` [...] These identities extend from continuous to bounded
measurable functions by equality of measures." For limits `ξ` along the windows `M_j` and `ξ'`
along `⌊M_j/d⌋`, the image of `ξ'` under evaluation on multiples is `d` times the restriction of
`ξ` to the divisibility set. -/
theorem map_multPt_eq {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {d : ℕ} (hd : 1 ≤ d) {ξ ξ' : Measure ModelPt}
    (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (hξ' : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξ') :
    ξ'.map (multPt d) = (d : ENNReal) • ξ.restrict (divSet d) := by
  haveI := hξ.1
  haveI := hξ'.1
  haveI : IsProbabilityMeasure (ξ'.map (multPt d)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_multPt d).aemeasurable).mpr hξ'.1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set ψ := resTest d (divIndicator d) with hψ
  -- the complex identity for bounded continuous tests
  have key : ∀ f : ModelPt →ᵇ ℂ,
      ∫ ω, f ω * ψ ω ∂ξ = (d : ℂ)⁻¹ * ∫ ω, f (multPt d ω) ∂ξ' := by
    intro f
    set T : ℕ → ℂ := fun j => ∑ n ∈ Finset.Icc 1 (M j / d),
      f (modelPoint N u t j (d * n)) with hT
    have h1 := hξ.2 (f * ψ)
    have h1' : ∀ j, ((Finset.Icc 1 (M j)).card : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (M j), (f * ψ) (modelPoint N u t j n) = (M j : ℂ)⁻¹ * T j := by
      intro j
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      congr 1
      simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, hψ, resTest,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup, resFun_div_modelPoint hd,
        mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, sum_filter_dvd_Icc hd]
    simp only [h1'] at h1
    have h2 := hξ'.2 (f.compContinuous ⟨multPt d, continuous_multPt d⟩)
    have h2' : ∀ j, ((Finset.Icc 1 (M j / d)).card : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 (M j / d),
          (f.compContinuous ⟨multPt d, continuous_multPt d⟩) (modelPoint N u t j n) =
        ((M j / d : ℕ) : ℂ)⁻¹ * T j := by
      intro j
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
        multPt_modelPoint hd]
    simp only [h2'] at h2
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at h2
    -- `M⁻¹ T = (⌊M/d⌋/M) (⌊M/d⌋⁻¹ T)` eventually
    have hratio : Tendsto (fun j => ((M j / d : ℕ) : ℂ) / (M j : ℂ)) atTop
        (𝓝 ((d : ℂ)⁻¹)) := by
      have := (Complex.continuous_ofReal.tendsto _).comp (tendsto_natDiv_div hM hd)
      have e1 : (((d : ℝ)⁻¹ : ℝ) : ℂ) = (d : ℂ)⁻¹ := by push_cast; rfl
      rw [e1] at this
      refine this.congr fun j => ?_
      simp only [Function.comp_apply]
      push_cast
      rfl
    have h3 := hratio.mul h2
    have hev : ∀ᶠ j in atTop, ((M j / d : ℕ) : ℂ) / (M j : ℂ) *
        (((M j / d : ℕ) : ℂ)⁻¹ * T j) = (M j : ℂ)⁻¹ * T j := by
      have hMd : Tendsto (fun j => M j / d) atTop atTop :=
        (Nat.tendsto_div_const_atTop (by omega)).comp hM
      filter_upwards [hMd.eventually (eventually_ge_atTop 1)] with j hj
      have hj0 : ((M j / d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show M j / d ≠ 0 by omega)
      have hM0 : (M j : ℂ) ≠ 0 := by
        have := Nat.div_le_self (M j) d
        exact_mod_cast (show M j ≠ 0 by omega)
      field_simp
    have h4 := h3.congr' hev
    have h5 := tendsto_nhds_unique h1 h4
    simpa only [BoundedContinuousFunction.coe_mul, Pi.mul_apply] using h5
  -- the divisibility test is the indicator almost everywhere
  have hMev : ∀ᶠ j in atTop, 1 ≤ M j := hM.eventually (eventually_ge_atTop 1)
  have hsupp : ∀ᵐ ω ∂ξ, ω ∈ resSupport d :=
    hξ.ae_mem_of_eventually hMev (isClosed_resSupport d)
      (fun j n _ => modelPoint_mem_resSupport hd N u t j n)
  haveI : IsFiniteMeasure ((d : ENNReal) • ξ.restrict (divSet d)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) (measure_lt_top _ _)⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have hk := key (bcfOfReal g)
  have hL : ∫ ω, g ω ∂(ξ'.map (multPt d)) = ∫ ω, g (multPt d ω) ∂ξ' :=
    integral_map (measurable_multPt d).aemeasurable g.continuous.aestronglyMeasurable
  have hR : ∫ ω, g ω ∂((d : ENNReal) • ξ.restrict (divSet d)) =
      (d : ℝ) * ∫ ω, (divSet d).indicator g ω ∂ξ := by
    rw [integral_smul_measure, integral_indicator (measurableSet_divSet d),
      ENNReal.toReal_natCast, smul_eq_mul]
  rw [hL, hR]
  have hind : ∫ ω, (bcfOfReal g) ω * ψ ω ∂ξ = ((∫ ω, (divSet d).indicator g ω ∂ξ : ℝ) : ℂ) := by
    refine Eq.trans ?_ integral_ofReal
    refine integral_congr_ae (hsupp.mono fun ω hω => ?_)
    simp only [hψ, resTest, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      resFun_div_eq_indicator hd hω, bcfOfReal_apply]
    by_cases h : ω ∈ divSet d
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
  have hcomp : ∫ ω, (bcfOfReal g) (multPt d ω) ∂ξ' = ((∫ ω, g (multPt d ω) ∂ξ' : ℝ) : ℂ) := by
    exact integral_ofReal
  rw [hind, hcomp] at hk
  have hk' : ((∫ ω, (divSet d).indicator g ω ∂ξ : ℝ) : ℂ) * d =
      ((∫ ω, g (multPt d ω) ∂ξ' : ℝ) : ℂ) := by
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [hk]; field_simp
  have := congrArg Complex.re hk'
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero] at this
  linarith

theorem map_multPt_le {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {d : ℕ} (hd : 1 ≤ d) {ξ ξ' : Measure ModelPt}
    (hξ : IsPointLimit M (modelPoint N u t) ξ)
    (hξ' : IsPointLimit (fun j => M j / d) (modelPoint N u t) ξ') :
    ξ'.map (multPt d) ≤ (d : ENNReal) • ξ := by
  rw [map_multPt_eq hM hd hξ hξ']
  refine Measure.le_iff'.mpr fun s => ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' le_rfl (Measure.le_iff'.mp Measure.restrict_le_self s)

end

end GelfondSarnak.Morphic
