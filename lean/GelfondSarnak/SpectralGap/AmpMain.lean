import GelfondSarnak.SpectralGap.AmpLinear
import GelfondSarnak.SpectralGap.AmpMajorant
import GelfondSarnak.Spectral.MatrixFourierTransfer

/-!
# From one strict moment to the full torus and to integral lines

Paper: e:torus-amplification and e:line in exponential large-deviation form.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Spectral

open scoped BigOperators Matrix
open MeasureTheory

variable {d : ℕ}

/-- The incidence matrix over `ℤ`. -/
def ampIntIncidence (σ : Substitution (Fin d)) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => (incidenceMatrix σ i j : ℤ)

theorem ampPhase_action (σ : Substitution (Fin d)) (n : ℕ) (k : Fin d → ℤ)
    (z : Fin d → FrequencyCircle) :
    torusPhase k ((incidenceTorusAction σ)^[n] z) = torusPhase (k ᵥ* ampIntIncidence σ ^ n) z := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ y, torusPhase k (incidenceTorusAction σ y) =
        torusPhase (k ᵥ* ampIntIncidence σ) y := fun y =>
      (congrArg (torusPhase k) (congrFun (integerTorusHom_incidence σ) y)).symm.trans
        (torusPhase_integerTorusHom (ampIntIncidence σ) k y)
    rw [Function.iterate_succ_apply', hstep, ih, pow_succ', ← Matrix.vecMul_vecMul]

theorem ampPhase_sum {α : Type*} (J : Finset α) (k : α → Fin d → ℤ)
    (z : Fin d → FrequencyCircle) :
    ∏ j ∈ J, torusPhase (k j) z = torusPhase (∑ j ∈ J, k j) z := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [ampPhase_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ampPhase_add]

/-- Evaluation of a transported frequency on a real column. -/
theorem ampEval_pow (σ : Substitution (Fin d)) (n : ℕ) (k : Fin d → ℤ) (w : Fin d → ℝ) :
    ∑ i, ((k ᵥ* ampIntIncidence σ ^ n) i : ℝ) * w i =
      ∑ i, (k i : ℝ) * (ampRealIncidence σ ^ n *ᵥ w) i := by
  have h1 : (fun i => (((k ᵥ* ampIntIncidence σ ^ n) i : ℤ) : ℝ)) =
      (fun i => ((k i : ℤ) : ℝ)) ᵥ* ampRealIncidence σ ^ n := by
    have h2 : ampRealIncidence σ = (ampIntIncidence σ).map (Int.castRingHom ℝ) := by
      ext i j; simp [ampRealIncidence, ampIntIncidence]
    rw [h2, ← Matrix.map_pow]
    ext i
    simp [Matrix.vecMul, dotProduct]
  change (fun i => (((k ᵥ* ampIntIncidence σ ^ n) i : ℤ) : ℝ)) ⬝ᵥ w = _
  rw [h1, ← Matrix.dotProduct_mulVec]
  rfl

/-- Uniform growth constants for a finite frequency set. -/
theorem ampUniform_growth {ι : Type*} [Zero ι] (Γ : Finset ι) (val : ι → ℕ → ℝ) (θ : ℝ)
    (hθ : 0 < θ)
    (H : ∀ k ∈ Γ, k ≠ 0 → ∃ cm cp : ℝ, 0 < cm ∧ 0 < cp ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      cm * θ ^ n ≤ |val k n| ∧ |val k n| ≤ cp * θ ^ n) :
    ∃ cm cp : ℝ, 0 < cm ∧ 0 < cp ∧ ∃ n₀ : ℕ, ∀ k ∈ Γ, k ≠ 0 → ∀ n ≥ n₀,
      cm * θ ^ n ≤ |val k n| ∧ |val k n| ≤ cp * θ ^ n := by
  classical
  induction Γ using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, one_pos, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨cm, cp, h1, h2, n₀, h3⟩ := ih fun k hk => H k (Finset.mem_insert_of_mem hk)
    by_cases h0 : a = 0
    · refine ⟨cm, cp, h1, h2, n₀, fun k hk hne => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact absurd h0 hne
      · exact h3 k hk hne
    obtain ⟨cm', cp', h1', h2', n₀', h3'⟩ := H a (Finset.mem_insert_self _ _) h0
    refine ⟨min cm cm', max cp cp', lt_min h1 h1', lt_max_of_lt_left h2, max n₀ n₀',
      fun k hk hne n hn => ?_⟩
    have hp : 0 ≤ θ ^ n := by positivity
    rcases Finset.mem_insert.mp hk with rfl | hk
    · obtain ⟨g1, g2⟩ := h3' n ((le_max_right _ _).trans hn)
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans g1,
        g2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)⟩
    · obtain ⟨g1, g2⟩ := h3 k hk hne n ((le_max_left _ _).trans hn)
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans g1,
        g2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Common form of e:torus-amplification and e:line for a parametrized family of torus points
whose characters integrate to the indicator of a real linear condition. -/
theorem ampCore (σ : Substitution (Fin d)) (θ : ℝ) (hθ : 1 < θ) (hgap : FiniteGap σ θ)
    (μ : Measure X) [IsProbabilityMeasure μ] (φ : X → Fin d → FrequencyCircle)
    (hφ : Continuous φ) (w : Fin d → ℝ)
    (hchar : ∀ k : Fin d → ℤ, ∫ x, torusPhase k (φ x) ∂μ =
      if ∑ i, (k i : ℝ) * w i = 0 then 1 else 0)
    (hgrowth : ∀ k : Fin d → ℤ, k ≠ 0 → ∃ cm cp : ℝ, 0 < cm ∧ 0 < cp ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      cm * θ ^ n ≤ |∑ i, (k i : ℝ) * (ampRealIncidence σ ^ n *ᵥ w) i| ∧
        |∑ i, (k i : ℝ) * (ampRealIncidence σ ^ n *ᵥ w) i| ≤ cp * θ ^ n) :
    ∃ C c a ω : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ a ∧ 0 < ω ∧ a + ω < Real.log θ / 2 ∧
      ∀ K : ℕ, 1 ≤ K → ∃ E : Set X, MeasurableSet E ∧
        μ E ≤ ENNReal.ofReal (C * Real.exp (-c * K)) ∧
        ∀ x ∉ E, ∀ i m : ℕ, i + m ≤ K →
          frobeniusNorm (additiveFourierProduct σ m ((incidenceTorusAction σ)^[i] (φ x))) ≤
            C * Real.exp (a * K) * Real.exp (ω * m) := by
  classical
  have hθ0 : 0 < θ := by linarith
  have hL : 0 < Real.log θ / 2 := by have := Real.log_pos hθ; positivity
  set L := Real.log θ / 2 with hLdef
  obtain ⟨h, hh, hmom⟩ := hgap
  have hpow : θ ^ ((h : ℝ) / 2) = Real.exp (L * h) := by
    rw [Real.rpow_def_of_pos hθ0, hLdef]; congr 1; ring
  rw [hpow] at hmom
  have hmean : ∫ z, Real.exp (-(L * h)) * frobeniusNorm (additiveFourierProduct σ h z)
      ∂letterTorusHaar d < 1 := by
    rw [integral_const_mul]
    calc _ < Real.exp (-(L * h)) * Real.exp (L * h) :=
          mul_lt_mul_of_pos_left hmom (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
  obtain ⟨G, Γ, c, a, hGc, hG0, hGle, h0Γ, hc0, ha0, ha1, hexp⟩ := ampMajorant _
    (continuous_const.mul (ampContinuous_norm σ h))
    (fun z => mul_nonneg (Real.exp_pos _).le (frobeniusNorm_nonneg _)) hmean
  obtain ⟨cm, cp, hcm, hcp, n₀, hunif⟩ := ampUniform_growth Γ
    (fun k n => ∑ i, (k i : ℝ) * (ampRealIncidence σ ^ n *ᵥ w) i) θ hθ0
    (fun k _ hk => hgrowth k hk)
  have hΘ : 1 < θ ^ h := one_lt_pow₀ hθ (by omega)
  obtain ⟨g, hgsep⟩ : ∃ g : ℕ, 1 + cp / cm < (θ ^ h) ^ g := pow_unbounded_of_one_lt _ hΘ
  have hg : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h' | h'
    · subst h'
      have : 0 < cp / cm := by positivity
      simp only [pow_zero] at hgsep
      linarith
    · exact h'
  refine ampSubproducts_of_expectation σ L hL μ φ hφ h hh G hGc hG0 (fun z => ?_) (-Real.log a)
    (by have := Real.log_neg ha0 ha1; linarith) n₀ g hg ?_
  · have h1 := mul_le_mul_of_nonneg_left (hGle z) (Real.exp_pos (L * h)).le
    change Real.exp (L * h) * (Real.exp (-(L * h)) *
      frobeniusNorm (additiveFourierProduct σ h z)) ≤ _ at h1
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
  intro r J hJ
  have hkey := ampIntegral_prod μ Γ h0Γ c
    (fun k j x => torusPhase k ((incidenceTorusAction σ)^[h * j] (φ x)))
    (fun k j => (torusPhase k).continuous.comp ((ampContinuous_action σ _).comp hφ)) J ?_
  · have h1 : (∫ x, ∏ j ∈ J, G ((incidenceTorusAction σ)^[h * j] (φ x)) ∂μ : ℝ) =
        (a : ℝ) ^ J.card := by
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal, Complex.ofReal_pow, ← hc0, ← hkey]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Complex.ofReal_prod, hexp]
    rw [h1, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log ha0]
  · intro f hf
    simp only [ampPhase_action, ampPhase_sum]
    rw [hchar]
    set y : ℕ → ℝ := fun j => if hj : j ∈ J then
      ∑ i, (f j hj i : ℝ) * (ampRealIncidence σ ^ (h * j) *ᵥ w) i else 0 with hy
    have hval : ∑ i, ((∑ j ∈ J.attach, f j.1 j.2 ᵥ* ampIntIncidence σ ^ (h * j.1)) i : ℝ) * w i =
        ∑ j ∈ J, y j := by
      rw [← Finset.sum_attach J]
      simp only [Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ampEval_pow, hy]
      simp only [Finset.coe_mem, dite_true]
    rw [hval]
    refine if_congr ⟨fun hsum => ?_, fun hall => ?_⟩ rfl rfl
    · have hlac := ampLacunary_zero hΘ hcm hcp.le hg hgsep r J (fun j hj => (hJ j hj).2) y ?_ hsum
      · intro j hj
        by_contra hne
        have h1 := (hunif _ (hf j hj) hne (h * j) ?_).1
        · have h2 := hlac j hj
          simp only [hy, dite_eq_left hj] at h2
          simp only [h2, abs_zero] at h1
          have : 0 < cm * θ ^ (h * j) := by positivity
          linarith
        · exact (hJ j hj).1.trans (Nat.le_mul_of_pos_left _ hh)
      · intro j hj hne
        simp only [hy, dite_eq_left hj] at hne ⊢
        rw [← pow_mul]
        refine hunif _ (hf j hj) ?_ (h * j) ((hJ j hj).1.trans (Nat.le_mul_of_pos_left _ hh))
        intro h0
        exact hne (by simp [h0])
    · refine Finset.sum_eq_zero fun j hj => ?_
      simp [hy, hj, hall j hj]

/-- The Perron data in real matrix form. -/
theorem ampPerron_data (σ : Substitution (Fin d)) (θ : ℝ) (hθ : IsPositivePerronValue σ θ) :
    1 < θ ∧ ∃ v : Fin d → ℝ, (∀ i, 0 < v i) ∧ ampRealIncidence σ *ᵥ v = θ • v := hθ

theorem ampIntRow_dot_ne_zero (σ : Substitution (Fin d)) (hirr : IrreducibleIncidence σ)
    (θ : ℝ) (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) (hev : ampRealIncidence σ *ᵥ v = θ • v)
    (k : Fin d → ℤ) (hk : k ≠ 0) : (∑ i, (k i : ℝ) * v i) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hv0 : v ≠ 0 := fun h => (hv i).ne' (congrFun h i)
  have hk' : (fun i => (k i : ℚ)) ≠ 0 := fun h => hi (by simpa using congrFun h i)
  simpa using ampRow_dot_ne_zero σ hirr θ v hv0 hev _ hk'

/-- Paper: e:torus-amplification. One strict moment gives exponentially small exceptional sets
on the full torus. -/
theorem torusProducts_of_finiteGap {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ)
    (_hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hgap : FiniteGap σ θ) : TorusProducts σ θ := by
  obtain ⟨hθ1, v, hv, hev⟩ := ampPerron_data σ θ hθ
  have hθ0 : 0 < θ := by linarith
  obtain ⟨C, c, a, ω, hC, hc, -, -, hlt, H⟩ := ampCore σ θ hθ1 hgap (letterTorusHaar d) id
    continuous_id v (fun k => by
      simp only [id, integral_torusPhase]
      refine if_congr ⟨fun h => by simp [h], fun h => ?_⟩ rfl rfl
      by_contra hk
      exact ampIntRow_dot_ne_zero σ hirr θ v hv hev k hk h)
    (fun k hk => by
      have h1 := abs_pos.mpr (ampIntRow_dot_ne_zero σ hirr θ v hv hev k hk)
      have h2 : ∀ n : ℕ, |∑ i, (k i : ℝ) * (ampRealIncidence σ ^ n *ᵥ v) i| =
          |∑ i, (k i : ℝ) * v i| * θ ^ n := by
        intro n
        rw [ampMulVec_pow hev, ← abs_of_pos (pow_pos hθ0 n), ← abs_mul, abs_of_pos (pow_pos hθ0 n),
          Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨_, _, h1, h1, 0, fun n _ => ⟨(h2 n).ge, (h2 n).le⟩⟩)
  refine ⟨C, c, a + ω, hC, hc, hlt, fun n hn => ?_⟩
  obtain ⟨E, hE, hEμ, hb⟩ := H n hn
  refine ⟨E, hE, hEμ, fun z hz => ?_⟩
  have h1 := hb z hz 0 n (by omega)
  rw [mul_assoc, ← Real.exp_add, ← add_mul] at h1
  exact h1

/-- Paper: e:line and e:generic-subproducts. One strict moment gives simultaneous subproduct
bounds on every positive integral line. -/
theorem lineSubproducts_of_finiteGap {d : ℕ} (σ : Substitution (Fin d)) (θ : ℝ)
    (hprim : IsPrimitive σ) (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ)
    (hgap : FiniteGap σ θ) (u : Fin d → ℕ) (hu : ∀ i, 0 < u i) : LineSubproducts σ θ u := by
  obtain ⟨hθ1, v, hv, hev⟩ := ampPerron_data σ θ hθ
  refine ampCore σ θ hθ1 hgap circleHaar (fun t i => u i • t)
    (continuous_pi fun i => continuous_id.nsmul _) (fun i => (u i : ℝ)) (fun k => ?_)
    (fun k hk => ampLineGrowth σ hprim θ hθ1 v hv hev (fun i => (u i : ℝ))
      (fun i => by exact_mod_cast hu i) (fun i => (k i : ℝ))
      (ampIntRow_dot_ne_zero σ hirr θ v hv hev k hk))
  have h1 : ∀ t : FrequencyCircle, torusPhase k (fun i => u i • t) =
      fourier (∑ i, k i * (u i : ℤ)) t := by
    intro t
    rw [torusPhase_eq_fourier_sum, fourier_apply, fourier_apply, one_zsmul, Finset.sum_smul]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, natCast_zsmul]
  simp_rw [h1, integral_fourier_circleHaar]
  refine if_congr ?_ rfl rfl
  rw [← Int.cast_inj (α := ℝ)]
  push_cast
  rfl

end GelfondSarnak.Spectral
