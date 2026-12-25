import GelfondSarnak.PisotNumeration.CLowSlice
import GelfondSarnak.PisotNumeration.CTorFourier

/-!
# Points of the central torus without a good trial

Paper, c:pisot-lower-elimination (proof), central word: "Pulling a marker character through
`Q^3` back to the central torus gives a nonzero row of norm at most `Q^{2A_1+5} < Q^{F_1}`, so
missing all markers again costs a power. … Slicing in the first variable bounds each preimage
strip."

For the affine map `Ψ(x) = π(P + G x̃)` of the central torus `𝕋^n` into `V` (`G` integral):

* `clow_push_fourier`: the image of Haar measure has vanishing Fourier coefficient at every `k`
  with `kG ≠ 0`;
* `clow_cent_bad_volume`: the Haar measure of the `x` such that `Ψ(x)` has no good trial is at
  most `C (β^u)^{-c} + C_s u #Nset τ/|phys(G e_0)|`, if `kG ≠ 0` for `0 < ‖k‖ ≤ β^u` and `Nset`
  contains the lattice translates of every trial.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix UnitAddTorus

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The affine map of the central torus into `V`. -/
def clowPsi {n : ℕ} (P : Fin (dimP β) → ℝ) (G : Matrix (Fin (dimP β)) (Fin n) ℤ)
    (x : UnitAddTorus (Fin n)) : CTorV β :=
  ctorProj (P + (G.map (fun z : ℤ => (z : ℝ))) *ᵥ ctorLift 0 x)

theorem clowPsi_measurable {n : ℕ} (P : Fin (dimP β) → ℝ) (G : Matrix (Fin (dimP β)) (Fin n) ℤ) :
    Measurable (clowPsi P G) := by
  unfold clowPsi
  refine ctorProj_continuous.measurable.comp ?_
  refine (measurable_const.add ?_)
  exact (Continuous.measurable (by fun_prop : Continuous fun y : Fin n → ℝ =>
    (G.map (fun z : ℤ => (z : ℝ))) *ᵥ y)).comp (ctorTor_lift_measurable 0)

theorem clow_mFourier_psi {n : ℕ} (P : Fin (dimP β) → ℝ) (G : Matrix (Fin (dimP β)) (Fin n) ℤ)
    (k : Fin (dimP β) → ℤ) (x : UnitAddTorus (Fin n)) :
    mFourier k (clowPsi P G x) = mFourier k (ctorProj P) * mFourier (k ᵥ* G) x := by
  conv_rhs => rw [← ctorTor_proj_lift 0 x]
  unfold clowPsi
  rw [ctorTor_mFourier_proj, ctorTor_mFourier_proj, ctorTor_mFourier_proj, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, vecMul]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Paper, c:pisot-lower-elimination (proof): the image of Haar measure of the central torus
has vanishing Fourier coefficients at the rows with `kG ≠ 0`. -/
theorem clow_push_fourier {n : ℕ} (P : Fin (dimP β) → ℝ) (G : Matrix (Fin (dimP β)) (Fin n) ℤ)
    (k : Fin (dimP β) → ℤ) (hk : k ᵥ* G ≠ 0) :
    ∫ y, mFourier k y ∂(volume.map (clowPsi P G)) = 0 := by
  rw [integral_map (clowPsi_measurable P G).aemeasurable
    (mFourier k).continuous.aestronglyMeasurable]
  simp_rw [clow_mFourier_psi]
  rw [integral_const_mul, ctorTor_integral_mFourier, if_neg hk, mul_zero]

theorem clow_push_fourierSmall {n : ℕ} (P : Fin (dimP β) → ℝ)
    (G : Matrix (Fin (dimP β)) (Fin n) ℤ) {Q η : ℝ} (hQ : 0 ≤ Q)
    (hG : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ Q ^ η → k ᵥ* G ≠ 0) :
    CTorFourierSmall (volume.map (clowPsi P G)) Q η := fun k hk hkQ => by
  rw [clow_push_fourier P G k (hG k hk hkQ), norm_zero]
  exact Real.rpow_nonneg hQ _

/-- Paper, c:pisot-lower-elimination (proof), central word: the points of the central torus
whose image has no good trial. -/
theorem clow_cent_bad_volume (hP : IsPisot β) (mk : CLowMarker β) :
    ∃ G : ℕ, 1 ≤ G ∧ ∃ c C Cs : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ Cs ∧ ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u →
      ∀ (D : ℕ) (τ : ℝ), 0 ≤ τ → ∀ {n : ℕ} (hn : 0 < n) (P : Fin (dimP β) → ℝ)
        (Gm : Matrix (Fin (dimP β)) (Fin n) ℤ),
        ∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ) ≠ 0 →
        (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ (β ^ u) ^ (1 : ℝ) → k ᵥ* Gm ≠ 0) →
        ∀ (Nset : ℕ → Finset (Fin (dimP β) → ℤ)) (Nc : ℕ),
        (∀ e', (Nset e').card ≤ Nc) →
        (∀ e' : ℕ, 2 * e' ≤ u → ∀ (x : Fin n → ℝ), (∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) →
          ∀ m : Fin (dimP β) → ℤ,
          (Amul^[e'] (P + (Gm.map (fun z : ℤ => (z : ℝ))) *ᵥ x) -
            fun k => (m k : ℝ)) ∈ ctorBox mk.a (mk.ε / 2) → m ∈ Nset e') →
        volume {x : UnitAddTorus (Fin n) |
            ¬ clowGood mk D (clowTrials G u) (mk.ε / 2) τ (clowPsi P Gm x)} ≤
          ENNReal.ofReal (C * ((β : ℝ) ^ u) ^ (-c) +
            Cs * u * Nc * |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| * τ) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨cmin, hcmin0, hcmin⟩ := exists_cmin hP
  set U : Set (CTorV β) := ctorProj '' ctorBox mk.a (mk.ε / 2) with hU
  obtain ⟨δ₁, hδ₁, G, hG⟩ := ctorTor_trials_positive_gen hβ (calgA β) (ctorTor_domHyp_V hP)
    (ctorTor_growthHyp_V hP) U mk.isOpen_U mk.volume_U (η := 1) (κ := 1 / 2) (by norm_num)
    (by norm_num)
  set G' := G + 1 with hG'
  have hG'0 : (0 : ℝ) < G' := by positivity
  obtain ⟨c₁, C₁, hc₁, W₁, hW₁⟩ := hG (1 / (4 * G')) (by positivity)
  refine ⟨G', by omega, c₁, max C₁ 0, 4 / cmin, hc₁, le_max_right _ _, by positivity,
    max W₁ (4 * G'), fun u hu D τ hτ0 n hn P Gm hcol hFour Nset Nc hNc hN => ?_⟩
  have hu₁ : W₁ ≤ u := le_trans (le_max_left _ _) hu
  have hu₂ : 4 * G' ≤ u := le_trans (le_max_right _ _) hu
  set Q : ℝ := β ^ u with hQ
  have hQ0 : 0 < Q := pow_pos hβ0 _
  set L : ℕ := u / (2 * G') with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Nat.le_div_iff_mul_le (by omega)]; omega
  set e : Fin L → ℕ := clowTrials G' u with he
  have hgap : ∀ i j : Fin L, i < j → e i + G ≤ e j := by
    intro i j hij
    have : (i : ℕ) + 1 ≤ j := hij
    have := Nat.mul_le_mul_right G' this
    simp only [he, clowTrials]
    rw [add_mul, one_mul] at this
    omega
  have heκ : ∀ j : Fin L, (e j : ℝ) ≤ 1 / 2 * u := by
    intro j
    have : ((2 * e j : ℕ) : ℝ) ≤ u := by exact_mod_cast clow_trials_le G' u j
    push_cast at this
    linarith
  have hlam : 1 / (4 * (G' : ℝ)) * u ≤ L := by
    have hdm := Nat.div_add_mod u (2 * G')
    have hmod := Nat.mod_lt u (show 2 * G' > 0 by omega)
    have h2 : u ≤ 4 * G' * L := by rw [hL]; nlinarith
    have h3 : (u : ℝ) ≤ 4 * G' * L := by exact_mod_cast h2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  set ν : Measure (CTorV β) := volume.map (clowPsi P Gm) with hν
  have hνp : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hNM := hW₁ u hu₁ ν hνp (clow_push_fourierSmall P Gm hQ0.le hFour) L e hgap
    heκ hlam (fun _ => 0)
  set b : Fin (dimP β) → ℝ := fun i => mk.a i - 1 / 2 with hb
  set Tj : Fin L → Set ℝ := fun j =>
    {t | -β ^ mk.J₀ * t + -phys β (fun k => (mk.c₀ k : ℝ)) ∈ ctorBadR β (D - e j - mk.J₀) τ}
    with hTj
  set S : Fin L → Set (Fin (dimP β) → ℝ) := fun j =>
    {y | y ∈ ctorBox mk.a (mk.ε / 2) ∧ phys β y ∈ Tj j} with hS
  set Bad : Fin L → Set (CTorV β) := fun j => (ctorA β)^[e j] ⁻¹' (ctorLift b ⁻¹' S j)
    with hBad
  set NM : Set (CTorV β) :=
    {x | (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) U x : ℝ) < δ₁ * L} with hNMdef
  have hsub : {x : UnitAddTorus (Fin n) |
      ¬ clowGood mk D e (mk.ε / 2) τ (clowPsi P Gm x)} ⊆
        clowPsi P Gm ⁻¹' NM ∪ ⋃ j, clowPsi P Gm ⁻¹' Bad j := by
    intro x hx
    by_contra hq'
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, not_or, not_exists] at hq'
    obtain ⟨hq1, hq2⟩ := hq'
    apply hx
    set q := clowPsi P Gm x
    have hhits : (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) U q) ≠ 0 := by
      intro h0
      apply hq1
      show (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) U q : ℝ) < δ₁ * L
      rw [h0, Nat.cast_zero]
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      positivity
    unfold ctorHits at hhits
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hhits)
    rw [Finset.mem_filter, add_zero] at hj
    obtain ⟨y, hy, hyq⟩ := hj.2
    have hqy : (ctorA β)^[e j] q = ctorProj y := by rw [hyq]; rfl
    refine ⟨j, y, hy, hqy, fun hmem => hq2 j ?_⟩
    show ctorLift b ((ctorA β)^[e j] q) ∈ S j
    have hyI : ∀ i, y i ∈ Set.Ioc (b i) (b i + 1) := by
      intro i
      have := abs_lt.1 (hy i)
      have h14 := mk.ε_le
      simp only [hb, Set.mem_Ioc]
      constructor <;> linarith
    rw [hqy, ctorTor_lift_proj b hyI]
    refine ⟨hy, ?_⟩
    show -β ^ mk.J₀ * phys β y + -phys β (fun k => (mk.c₀ k : ℝ)) ∈ ctorBadR β _ τ
    rw [← ctorTor_forced_rem]
    exact hmem
  have hcol' : |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| ≥ 0 := abs_nonneg _
  have hbadj : ∀ j, volume (clowPsi P Gm ⁻¹' Bad j) ≤
      ENNReal.ofReal (Nc * |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| * (4 * τ / cmin)) := by
    intro j
    have h1 := clow_pull_strip hn P Gm (e j) mk.a b mk.ε (Tj j) hcol hβ0 (Nset (e j))
      (hN (e j) (clow_trials_le G' u j))
    have hT : volume (Tj j) ≤ ENNReal.ofReal (4 * τ / cmin) := by
      refine (ctorTor_volume_affine_le ?_ _ _).trans
        (ctorTor_badR_volume hβ hcmin0 hcmin _ hτ0)
      rw [abs_neg, abs_of_pos (pow_pos hβ0 _)]
      exact one_le_pow₀ hβ.le
    have hinv : |(β ^ e j * ∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| ≤
        |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| := by
      rw [mul_inv, abs_mul]
      have : |(β ^ e j)⁻¹| ≤ 1 := by
        rw [abs_inv, abs_of_pos (pow_pos hβ0 _)]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hβ.le)
      calc |(β ^ e j)⁻¹| * |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹|
          ≤ 1 * |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| := by gcongr
        _ = _ := one_mul _
    refine le_trans ?_ (le_trans h1 ?_)
    · exact le_of_eq rfl
    · calc ((Nset (e j)).card : ENNReal) * (ENNReal.ofReal
            |(β ^ e j * ∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| * volume (Tj j))
          ≤ (Nc : ENNReal) * (ENNReal.ofReal |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| *
              ENNReal.ofReal (4 * τ / cmin)) := by
            gcongr
            · exact_mod_cast hNc (e j)
          _ = _ := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (abs_nonneg _),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  have hNMv : volume (clowPsi P Gm ⁻¹' NM) ≤ ENNReal.ofReal (max C₁ 0 * Q ^ (-c₁)) := by
    refine (Measure.le_map_apply (clowPsi_measurable P Gm).aemeasurable NM).trans ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (hNM.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)
  have hsum : volume (⋃ j, clowPsi P Gm ⁻¹' Bad j) ≤
      ENNReal.ofReal (L * (Nc * |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| * (4 * τ / cmin))) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hbadj j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hLu : (L : ℝ) ≤ u := by exact_mod_cast Nat.div_le_self _ _
  calc volume {x : UnitAddTorus (Fin n) | ¬ clowGood mk D e (mk.ε / 2) τ (clowPsi P Gm x)}
      ≤ volume (clowPsi P Gm ⁻¹' NM ∪ ⋃ j, clowPsi P Gm ⁻¹' Bad j) := measure_mono hsub
    _ ≤ volume (clowPsi P Gm ⁻¹' NM) + volume (⋃ j, clowPsi P Gm ⁻¹' Bad j) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (max C₁ 0 * Q ^ (-c₁)) + ENNReal.ofReal
          (L * (Nc * |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| * (4 * τ / cmin))) :=
        add_le_add hNMv hsum
    _ = ENNReal.ofReal (max C₁ 0 * Q ^ (-c₁) +
          L * (Nc * |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| * (4 * τ / cmin))) :=
        (ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hQ0.le _))
          (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : (L : ℝ) * (Nc * |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| * (4 * τ / cmin)) ≤
            4 / cmin * u * Nc * |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| * τ := by
          rw [show (L : ℝ) * (Nc * |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| * (4 * τ / cmin)) =
            4 / cmin * L * Nc * |(∑ k, (Gm k ⟨0, hn⟩ : ℝ) * β ^ (k : ℕ))⁻¹| * τ by ring]
          gcongr
        linarith

end GelfondSarnak.PisotNumeration
