import GelfondSarnak.Supplements.Statements
import GelfondSarnak.SpectralGap.AmpMain

/-!
# Paper: e:line, copied auxiliary lemmas

Copies (renamed `mf_… ↦ lm_…`) of the lemmas in `Supplements/MaximalFirstLine.lean`:
`lm_spacing_constants`, `lm_line_growth`, `lm_line_character`, `lm_line_product`
(e:line-product), `lm_aligned` (a copy of `Spectral.ampAligned`), `lm_holder_classes`. The only
change is one more conclusion of `lm_aligned`, the lower bound `m ≤ h (j₂ - j₁) + h (j₀ + 3)` for
the number of complete blocks. `lm_torus_product` is the analogue of `lm_line_product` on the
full torus (e:torus-amplification).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix
open MeasureTheory

namespace GelfondSarnak.SpectralWords

open Spectral

variable {d : ℕ}

/-- The spacing constants `c = min_{Γ \ 0} |k v|`, `C = max_{Γ \ 0} |k v|` with `C < (θ^{hg}-1) c`.
-/
theorem lm_spacing_constants {θ : ℝ} {h g : ℕ} (hΘg : 1 < θ ^ (h * g)) (v : Fin d → ℝ)
    (Γ : Finset (Fin d → ℤ)) (hne : ∀ k ∈ Γ, k ≠ 0 → (∑ i, (k i : ℝ) * v i) ≠ 0)
    (hsp : Supplements.MajorantSpacing θ h g v Γ) :
    ∃ cmin Cmax : ℝ, 0 < cmin ∧ 0 ≤ Cmax ∧ Cmax < (θ ^ (h * g) - 1) * cmin ∧
      ∀ k ∈ Γ, k ≠ 0 → cmin ≤ |∑ i, (k i : ℝ) * v i| ∧ |∑ i, (k i : ℝ) * v i| ≤ Cmax := by
  classical
  set Γ' := Γ.filter (fun k => k ≠ 0) with hΓ'
  by_cases hne' : Γ'.Nonempty
  · obtain ⟨k₁, hk₁, hmin⟩ := Γ'.exists_min_image (fun k => |∑ i, (k i : ℝ) * v i|) hne'
    obtain ⟨k₂, hk₂, hmax⟩ := Γ'.exists_max_image (fun k => |∑ i, (k i : ℝ) * v i|) hne'
    rw [hΓ', Finset.mem_filter] at hk₁ hk₂
    refine ⟨|∑ i, (k₁ i : ℝ) * v i|, |∑ i, (k₂ i : ℝ) * v i|, abs_pos.mpr (hne k₁ hk₁.1 hk₁.2),
      abs_nonneg _, hsp k₂ hk₂.1 k₁ hk₁.1 hk₁.2, fun k hk hk0 => ⟨?_, ?_⟩⟩
    · exact hmin k (by rw [hΓ', Finset.mem_filter]; exact ⟨hk, hk0⟩)
    · exact hmax k (by rw [hΓ', Finset.mem_filter]; exact ⟨hk, hk0⟩)
  · refine ⟨1, 0, one_pos, le_rfl, by rw [mul_one]; linarith, fun k hk hk0 => ?_⟩
    exact absurd ⟨k, by rw [hΓ', Finset.mem_filter]; exact ⟨hk, hk0⟩⟩ hne'

/-- Paper: `e:line-growth` with one fixed pair of Perron constants after the transient, so
that the growth constants of all frequencies of `Γ` respect the spacing. -/
theorem lm_line_growth (σ : Substitution (Fin d)) (hprim : IsPrimitive σ) (θ : ℝ) (hθ : 1 < θ)
    (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) (hev : ampRealIncidence σ *ᵥ v = θ • v)
    (u : Fin d → ℝ) (hu : ∀ i, 0 < u i) (Γ : Finset (Fin d → ℤ)) (Θg cmin Cmax : ℝ)
    (hΘg : 1 < Θg) (hcmin : 0 < cmin) (hCmax : 0 ≤ Cmax) (hsep : Cmax < (Θg - 1) * cmin)
    (hcC : ∀ k ∈ Γ, k ≠ 0 → cmin ≤ |∑ i, (k i : ℝ) * v i| ∧ |∑ i, (k i : ℝ) * v i| ≤ Cmax) :
    ∃ (cm cp : ℝ) (n₀ : ℕ), 0 < cm ∧ 0 ≤ cp ∧ cp < (Θg - 1) * cm ∧
      ∀ k ∈ Γ, k ≠ 0 → ∀ n ≥ n₀,
        cm * θ ^ n ≤ |∑ i, (k i : ℝ) * (ampRealIncidence σ ^ n *ᵥ u) i| ∧
          |∑ i, (k i : ℝ) * (ampRealIncidence σ ^ n *ᵥ u) i| ≤ cp * θ ^ n := by
  classical
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨1, 0, 0, one_pos, le_rfl, by rw [mul_one]; linarith, fun k _ hk => ?_⟩
    exact absurd (funext fun i => i.elim0) hk
  have hθ0 : 0 < θ := by linarith
  set M := ampRealIncidence σ with hM
  have hMnn : ∀ i j, 0 ≤ M i j := fun i j => by simp [hM, ampRealIncidence]
  obtain ⟨lo₀, hi₀, hlo₀, H⟩ := ampPrimitive_between σ hprim θ hθ v hv hev u hu hd
  set S : ℝ := ∑ k ∈ Γ, ∑ i, |(k i : ℝ)| * v i with hS
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hv i).le
  set Δ : ℝ := (Θg - 1) * cmin - Cmax with hΔ
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  set ε : ℝ := lo₀ * Δ / (2 * (S * Θg + 1)) with hε
  have hSΘ : 0 < S * Θg + 1 := by positivity
  have hε0 : 0 < ε := by positivity
  have hεeq : (S * Θg + 1) * ε = lo₀ * Δ / 2 := by rw [hε]; field_simp
  have hSεΘ : S * ε * Θg ≤ lo₀ * Δ / 2 := by
    have : S * ε * Θg ≤ (S * Θg + 1) * ε := by nlinarith
    linarith
  obtain ⟨n₀, hn₀⟩ := H ε hε0
  obtain ⟨lo, hi, h1, h2, -, h4, h5⟩ := hn₀ n₀ le_rfl
  have hprop : ∀ m : ℕ, AmpBetween v (M ^ (n₀ + m) *ᵥ u) (lo * θ ^ (n₀ + m)) (hi * θ ^ (n₀ + m)) := by
    intro m
    induction m with
    | zero => simpa using h5
    | succ m ih =>
      have h6 := ih.mulVec hMnn hev
      rw [Matrix.mulVec_mulVec, ← pow_succ'] at h6
      rw [← add_assoc, pow_succ θ, ← mul_assoc, ← mul_assoc]
      exact h6
  have hlo : lo₀ ≤ lo := h1
  have hlo0 : 0 < lo := lt_of_lt_of_le hlo₀ hlo
  refine ⟨lo * cmin - S * ε, lo * Cmax + S * ε, n₀, ?_, by positivity, ?_, ?_⟩
  · have hΔle : Δ < Θg * cmin := by rw [hΔ]; nlinarith
    have h7 : S * ε * Θg < lo₀ * cmin * Θg := by nlinarith
    have h8 : S * ε < lo₀ * cmin := by
      have := (mul_lt_mul_iff_left₀ (by linarith : (0 : ℝ) < Θg)).mp h7
      exact this
    have h9 : lo₀ * cmin ≤ lo * cmin := mul_le_mul_of_nonneg_right hlo hcmin.le
    linarith
  · have h7 : lo₀ * Δ ≤ lo * Δ := mul_le_mul_of_nonneg_right hlo hΔ0.le
    have h8 : S * ε * Θg < lo * Δ := by nlinarith
    rw [hΔ] at h8
    nlinarith
  · intro k hk hk0 n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hp : 0 < θ ^ (n₀ + m) := pow_pos hθ0 _
    set x := M ^ (n₀ + m) *ᵥ u with hx
    have hb := hprop m
    set Sk : ℝ := ∑ i, |(k i : ℝ)| * v i with hSk
    have hSkS : Sk ≤ S := Finset.single_le_sum (f := fun k : Fin d → ℤ => ∑ i, |(k i : ℝ)| * v i)
      (fun _ _ => Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hv i).le) hk
    have hSk0 : 0 ≤ Sk := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hv i).le
    have hdiff : |∑ i, (k i : ℝ) * x i - lo * θ ^ (n₀ + m) * ∑ i, (k i : ℝ) * v i| ≤
        S * ε * θ ^ (n₀ + m) := by
      have h6 : |∑ i, (k i : ℝ) * x i - lo * θ ^ (n₀ + m) * ∑ i, (k i : ℝ) * v i| ≤
          Sk * ((hi - lo) * θ ^ (n₀ + m)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, hSk, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [show (k i : ℝ) * x i - lo * θ ^ (n₀ + m) * ((k i : ℝ) * v i) =
          (k i : ℝ) * (x i - lo * θ ^ (n₀ + m) * v i) by ring, abs_mul, mul_assoc |(k i : ℝ)|]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (by linarith [(hb i).1])]
        have := (hb i).2
        nlinarith [hv i]
      refine h6.trans ?_
      have h7 : Sk * (hi - lo) ≤ S * ε :=
        mul_le_mul hSkS h4 (by linarith) hS0
      calc Sk * ((hi - lo) * θ ^ (n₀ + m)) = Sk * (hi - lo) * θ ^ (n₀ + m) := by ring
        _ ≤ S * ε * θ ^ (n₀ + m) := mul_le_mul_of_nonneg_right h7 hp.le
    obtain ⟨hk1, hk2⟩ := hcC k hk hk0
    have h7 : |lo * θ ^ (n₀ + m) * ∑ i, (k i : ℝ) * v i| =
        lo * θ ^ (n₀ + m) * |∑ i, (k i : ℝ) * v i| := by
      rw [abs_mul, abs_of_pos (mul_pos hlo0 hp)]
    have hlow := abs_sub_abs_le_abs_sub (lo * θ ^ (n₀ + m) * ∑ i, (k i : ℝ) * v i)
      (∑ i, (k i : ℝ) * x i)
    rw [abs_sub_comm, h7] at hlow
    have hup := abs_sub_abs_le_abs_sub (∑ i, (k i : ℝ) * x i)
      (lo * θ ^ (n₀ + m) * ∑ i, (k i : ℝ) * v i)
    rw [h7] at hup
    have hA : lo * θ ^ (n₀ + m) * cmin ≤ lo * θ ^ (n₀ + m) * |∑ i, (k i : ℝ) * v i| :=
      mul_le_mul_of_nonneg_left hk1 (by positivity)
    have hB : lo * θ ^ (n₀ + m) * |∑ i, (k i : ℝ) * v i| ≤ lo * θ ^ (n₀ + m) * Cmax :=
      mul_le_mul_of_nonneg_left hk2 (by positivity)
    constructor
    · nlinarith
    · nlinarith

/-- The characters along a positive integral line. -/
theorem lm_line_character (u : Fin d → ℕ) (k : Fin d → ℤ) :
    ∫ t, torusPhase k (fun i => u i • t) ∂circleHaar =
      if ∑ i, (k i : ℝ) * (u i : ℝ) = 0 then 1 else 0 := by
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

/-- Paper: `e:line-product`. Exact expectation of products of the majorant along a positive
integral line, in one residue class of levels modulo `g`. -/
theorem lm_line_product (σ : Substitution (Fin d)) (θ : ℝ) (hprim : IsPrimitive σ)
    (hθ : IsPositivePerronValue σ θ) (hirr : IrreducibleIncidence σ) (h : ℕ) (hh : 1 ≤ h)
    (G : (Fin d → FrequencyCircle) → ℝ) (Γ : Finset (Fin d → ℤ)) (coeff : (Fin d → ℤ) → ℂ)
    (hGexp : ∀ z, (G z : ℂ) = ∑ k ∈ Γ, coeff k * torusPhase k z)
    (v : Fin d → ℝ) (hv : ∀ i, 0 < v i)
    (hev : (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v)
    (g : ℕ) (hg : 1 ≤ g) (hsp : Supplements.MajorantSpacing θ h g v Γ) (u : Fin d → ℕ)
    (hu : ∀ i, 0 < u i) :
    ∃ j₀ : ℕ, ∀ (r : ℕ) (J : Finset ℕ), (∀ j ∈ J, j₀ ≤ j ∧ j % g = r) →
      ∫ t, ∏ j ∈ J, G ((incidenceTorusAction σ)^[h * j] (fun i => u i • t)) ∂circleHaar =
        (∫ z, G z ∂letterTorusHaar d) ^ J.card := by
  classical
  have hθ1 := hθ.1
  have hθ0 : 0 < θ := by linarith
  have hev' : ampRealIncidence σ *ᵥ v = θ • v := hev
  have hΘg : 1 < θ ^ (h * g) := one_lt_pow₀ hθ1 (by positivity)
  obtain ⟨cmin, Cmax, hcmin, hCmax, hsep0, hcC⟩ := lm_spacing_constants hΘg v Γ
    (fun k _ hk => ampIntRow_dot_ne_zero σ hirr θ v hv hev' k hk) hsp
  obtain ⟨cm, cp, n₀, hcm, hcp, hsep, hgrowth⟩ := lm_line_growth σ hprim θ hθ1 v hv hev'
    (fun i => (u i : ℝ)) (fun i => by exact_mod_cast hu i) Γ _ cmin Cmax hΘg hcmin hCmax hsep0 hcC
  have hΘ : 1 < θ ^ h := one_lt_pow₀ hθ1 (by omega)
  have hgsep : 1 + cp / cm < (θ ^ h) ^ g := by
    rw [← pow_mul]
    have : cp / cm < θ ^ (h * g) - 1 := by rw [div_lt_iff₀ hcm]; linarith
    linarith
  refine ⟨n₀, fun r J hJ => ?_⟩
  set Γ' : Finset (Fin d → ℤ) := insert 0 Γ with hΓ'
  set c' : (Fin d → ℤ) → ℂ := fun k => if k ∈ Γ then coeff k else 0 with hc'
  have hG' : ∀ z, (G z : ℂ) = ∑ k ∈ Γ', c' k * torusPhase k z := by
    intro z
    rw [hGexp z]
    by_cases h0 : (0 : Fin d → ℤ) ∈ Γ
    · rw [hΓ', Finset.insert_eq_of_mem h0]
      exact Finset.sum_congr rfl fun k hk => by simp [hc', hk]
    · rw [hΓ', Finset.sum_insert h0]
      simp only [hc', h0, ite_false, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun k hk => by simp [hk]
  have hφ : Continuous (fun t : FrequencyCircle => fun i => u i • t) :=
    continuous_pi fun i => continuous_id.nsmul _
  have hmean : ((∫ z, G z ∂letterTorusHaar d : ℝ) : ℂ) = c' 0 := by
    rw [← integral_complex_ofReal]
    simp_rw [hG']
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, integral_torusPhase]
      rw [Finset.sum_eq_single (0 : Fin d → ℤ)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h0; exact absurd (Finset.mem_insert_self 0 Γ) h0
    · intro k _
      exact (ampIntegrable_of_continuous _ (torusPhase k).continuous).const_mul _
  have hkey := ampIntegral_prod circleHaar Γ' (Finset.mem_insert_self 0 Γ) c'
    (fun k j t => torusPhase k ((incidenceTorusAction σ)^[h * j] (fun i => u i • t)))
    (fun k j => (torusPhase k).continuous.comp ((ampContinuous_action σ _).comp hφ)) J ?_
  · apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_pow, hmean, ← hkey]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Complex.ofReal_prod, hG']
  · intro f hf
    simp only [ampPhase_action, ampPhase_sum]
    rw [lm_line_character]
    set w : Fin d → ℝ := fun i => (u i : ℝ) with hw
    set y : ℕ → ℝ := fun j => if hj : j ∈ J then
      ∑ i, (f j hj i : ℝ) * (ampRealIncidence σ ^ (h * j) *ᵥ w) i else 0 with hy
    have hval : ∑ i, ((∑ j ∈ J.attach, f j.1 j.2 ᵥ* ampIntIncidence σ ^ (h * j.1)) i : ℝ) *
        (u i : ℝ) = ∑ j ∈ J, y j := by
      rw [← Finset.sum_attach J]
      simp only [Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ampEval_pow, hy]
      simp only [Finset.coe_mem, dite_true]
      rfl
    rw [hval]
    refine if_congr ⟨fun hsum => ?_, fun hall => ?_⟩ rfl rfl
    · have hlac := ampLacunary_zero hΘ hcm hcp hg hgsep r J (fun j hj => (hJ j hj).2) y ?_ hsum
      · intro j hj
        by_contra hne
        have hfΓ : f j hj ∈ Γ := (Finset.mem_insert.mp (hf j hj)).resolve_left hne
        have h1 := (hgrowth _ hfΓ hne (h * j) ?_).1
        · have h2 := hlac j hj
          simp only [hy, dite_eq_left hj] at h2
          simp only [h2, abs_zero] at h1
          have : 0 < cm * θ ^ (h * j) := by positivity
          linarith
        · exact (hJ j hj).1.trans (Nat.le_mul_of_pos_left _ hh)
      · intro j hj hne
        simp only [hy, dite_eq_left hj] at hne ⊢
        rw [← pow_mul]
        have hf0 : f j hj ≠ 0 := by
          intro h0
          exact hne (by simp [h0])
        have hfΓ : f j hj ∈ Γ := (Finset.mem_insert.mp (hf j hj)).resolve_left hf0
        exact hgrowth _ hfΓ hf0 (h * j) ((hJ j hj).1.trans (Nat.le_mul_of_pos_left _ hh))
    · refine Finset.sum_eq_zero fun j hj => ?_
      simp [hy, hj, hall j hj]

/-- Copy of `Spectral.ampAligned` (`SpectralGap/AmpSubproducts.lean`) with the block levels chosen
before the torus point, so that the decomposition can be integrated. -/
theorem lm_aligned (σ : Substitution (Fin d)) (h : ℕ) (hh : 1 ≤ h) (L D : ℝ) (hD1 : 1 ≤ D)
    (j₀ : ℕ) (G : (Fin d → FrequencyCircle) → ℝ) (hG0 : ∀ z, 0 < G z)
    (hG : ∀ z, frobeniusNorm (additiveFourierProduct σ h z) ≤ Real.exp (L * h) * G z)
    (hD : ∀ m ≤ h * (j₀ + 3), ∀ z, frobeniusNorm (additiveFourierProduct σ m z) ≤ D)
    (i m : ℕ) :
    ∃ j₁ j₂ : ℕ, j₀ ≤ j₁ ∧ j₁ ≤ j₂ ∧ h * (j₂ - j₁) ≤ m ∧ m ≤ h * (j₂ - j₁) + h * (j₀ + 3) ∧
      ∀ w : Fin d → FrequencyCircle,
        frobeniusNorm (additiveFourierProduct σ m ((incidenceTorusAction σ)^[i] w)) ≤
          D ^ 3 * (Real.exp (L * (h * (j₂ - j₁) : ℕ)) *
            ∏ j ∈ Finset.Ico j₁ j₂, G ((incidenceTorusAction σ)^[h * j] w)) := by
  have hD0 : 0 ≤ D := by linarith
  rcases le_or_gt m (h * (j₀ + 3)) with hm | hm
  · refine ⟨j₀, j₀, le_rfl, le_rfl, by simp, by simpa using hm, fun w => ?_⟩
    simp only [Nat.sub_self, mul_zero, Nat.cast_zero, Real.exp_zero, Finset.Ico_self,
      Finset.prod_empty, mul_one]
    exact (hD m hm _).trans (le_self_pow₀ hD1 (by norm_num))
  · have e1 := Nat.div_add_mod i h
    have e2 := Nat.mod_lt i (by omega : 0 < h)
    have e3 := Nat.div_add_mod (i + m) h
    have e4 := Nat.mod_lt (i + m) (by omega : 0 < h)
    set j₁ := i / h + 1 + j₀ with hj₁
    generalize hj₂ : (i + m) / h = j₂ at e3
    have h1 : h * j₁ = h * (i / h) + h + h * j₀ := by rw [hj₁]; ring
    have h2 : h * (j₀ + 3) = h * j₀ + 3 * h := by ring
    have hle : j₁ ≤ j₂ := by
      by_contra hcon
      push Not at hcon
      have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hcon)
      rw [Nat.succ_eq_add_one, mul_add, mul_one] at this
      omega
    have h3 : h * j₁ ≤ h * j₂ := Nat.mul_le_mul_left h hle
    have h4 : h * (j₂ - j₁) = h * j₂ - h * j₁ := Nat.mul_sub _ _ _
    refine ⟨j₁, j₂, Nat.le_add_left _ _, hle, by omega, by omega, fun w => ?_⟩
    obtain ⟨p, hp⟩ : ∃ p, h * j₁ = i + p := Nat.exists_eq_add_of_le (by omega)
    obtain ⟨r, hr⟩ : ∃ r, m = p + (h * (j₂ - j₁) + r) := ⟨m - p - h * (j₂ - j₁), by omega⟩
    have hp' : p ≤ h * (j₀ + 3) := by omega
    have hr' : r ≤ h * (j₀ + 3) := by omega
    conv_lhs => rw [hr]
    have hit : (incidenceTorusAction σ)^[p] ((incidenceTorusAction σ)^[i] w) =
        (incidenceTorusAction σ)^[h * j₁] w := by
      rw [← Function.iterate_add_apply, hp, add_comm p i]
    rw [additiveFourierProduct_add, additiveFourierProduct_add, hit]
    have hprod : ∏ j ∈ Finset.Ico j₁ j₂, G ((incidenceTorusAction σ)^[h * j] w) =
        ∏ j ∈ Finset.range (j₂ - j₁),
          G ((incidenceTorusAction σ)^[h * j] ((incidenceTorusAction σ)^[h * j₁] w)) := by
      rw [Finset.prod_Ico_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Function.iterate_add_apply]
      congr 3
      ring
    rw [hprod]
    have hb := ampBlocks σ h L D G hG0 hG (hD 0 (Nat.zero_le _)) (j₂ - j₁)
      ((incidenceTorusAction σ)^[h * j₁] w)
    refine (frobeniusNorm_mul_le _ _).trans ?_
    refine (mul_le_mul ((frobeniusNorm_mul_le _ _).trans
      (mul_le_mul (hD r hr' _) hb (frobeniusNorm_nonneg _) hD0)) (hD p hp' _)
      (frobeniusNorm_nonneg _) ?_).trans (le_of_eq (by ring))
    exact mul_nonneg hD0 ((frobeniusNorm_nonneg _).trans hb)

/-- Normalised arithmetic-geometric mean: `∫ ∏_r F_r^{1/g} ≤ ∏_r (∫ F_r)^{1/g}` for positive
continuous functions on a probability space (Hölder across `g` factors). -/
theorem lm_holder_classes {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (g : ℕ) (hg : 1 ≤ g)
    (F : ℕ → X → ℝ) (hF : ∀ r, Continuous (F r)) (hF0 : ∀ r x, 0 ≤ F r x)
    (hint : ∀ r, 0 < ∫ x, F r x ∂μ) :
    ∫ x, ∏ r ∈ Finset.range g, F r x ^ (1 / (g : ℝ)) ∂μ ≤
      ∏ r ∈ Finset.range g, (∫ x, F r x ∂μ) ^ (1 / (g : ℝ)) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  set w : ℕ → ℝ := fun r => ∫ x, F r x ∂μ with hw
  set P : ℝ := ∏ r ∈ Finset.range g, w r ^ (1 / (g : ℝ)) with hP
  have hP0 : 0 < P := Finset.prod_pos fun r _ => Real.rpow_pos_of_pos (hint r) _
  have hpt : ∀ x, ∏ r ∈ Finset.range g, F r x ^ (1 / (g : ℝ)) ≤
      P * ∑ r ∈ Finset.range g, (1 / (g : ℝ)) * (F r x / w r) := by
    intro x
    have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.range g)
      (fun _ => 1 / (g : ℝ)) (fun r => F r x / w r) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp)
      (fun r _ => div_nonneg (hF0 r x) (hint r).le)
    have hsplit : ∏ r ∈ Finset.range g, F r x ^ (1 / (g : ℝ)) =
        P * ∏ r ∈ Finset.range g, (F r x / w r) ^ (1 / (g : ℝ)) := by
      rw [hP, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Real.div_rpow (hF0 r x) (hint r).le, mul_div_cancel₀ _
        (Real.rpow_pos_of_pos (hint r) _).ne']
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hamgm hP0.le
  have hcont : ∀ r, Continuous fun x => F r x ^ (1 / (g : ℝ)) := fun r =>
    (hF r).rpow_const fun _ => Or.inr (by positivity)
  have hi1 : Integrable (fun x => ∏ r ∈ Finset.range g, F r x ^ (1 / (g : ℝ))) μ :=
    ampIntegrable_of_continuous μ (continuous_finsetProd _ fun r _ => hcont r)
  have hi2 : Integrable (fun x => P * ∑ r ∈ Finset.range g, (1 / (g : ℝ)) * (F r x / w r)) μ :=
    ampIntegrable_of_continuous μ (continuous_const.mul (continuous_finsetSum _ fun r _ =>
      continuous_const.mul ((hF r).div_const _)))
  refine (integral_mono hi1 hi2 hpt).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum]
  · have : ∀ r ∈ Finset.range g, ∫ x, (1 / (g : ℝ)) * (F r x / w r) ∂μ = 1 / (g : ℝ) := by
      intro r _
      rw [integral_const_mul, integral_div, div_self (hint r).ne', mul_one]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · intro r _
    exact ampIntegrable_of_continuous μ (continuous_const.mul ((hF r).div_const _))

/-- Paper: e:torus-amplification. Exact expectation of products of the majorant on the full
torus in one residue class of levels modulo `g`; all levels are allowed (analogue of
`lm_line_product`; on the torus the Perron column itself gives the growth). -/
theorem lm_torus_product (σ : Substitution (Fin d)) (θ : ℝ) (hθ : IsPositivePerronValue σ θ)
    (hirr : IrreducibleIncidence σ) (h : ℕ) (hh : 1 ≤ h)
    (G : (Fin d → FrequencyCircle) → ℝ) (Γ : Finset (Fin d → ℤ)) (coeff : (Fin d → ℤ) → ℂ)
    (hGexp : ∀ z, (G z : ℂ) = ∑ k ∈ Γ, coeff k * torusPhase k z)
    (v : Fin d → ℝ) (hv : ∀ i, 0 < v i)
    (hev : (fun i j => (incidenceMatrix σ i j : ℝ)) *ᵥ v = θ • v)
    (g : ℕ) (hg : 1 ≤ g) (hsp : Supplements.MajorantSpacing θ h g v Γ) (r : ℕ) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j % g = r) :
    ∫ z, ∏ j ∈ J, G ((incidenceTorusAction σ)^[h * j] z) ∂letterTorusHaar d =
      (∫ z, G z ∂letterTorusHaar d) ^ J.card := by
  classical
  have hθ1 := hθ.1
  have hθ0 : 0 < θ := by linarith
  have hev' : ampRealIncidence σ *ᵥ v = θ • v := hev
  have hΘg : 1 < θ ^ (h * g) := one_lt_pow₀ hθ1 (by positivity)
  obtain ⟨cmin, Cmax, hcmin, hCmax, hsep0, hcC⟩ := lm_spacing_constants hΘg v Γ
    (fun k _ hk => ampIntRow_dot_ne_zero σ hirr θ v hv hev' k hk) hsp
  have hΘ : 1 < θ ^ h := one_lt_pow₀ hθ1 (by omega)
  have hgsep : 1 + Cmax / cmin < (θ ^ h) ^ g := by
    rw [← pow_mul]
    have : Cmax / cmin < θ ^ (h * g) - 1 := by rw [div_lt_iff₀ hcmin]; linarith
    linarith
  set Γ' : Finset (Fin d → ℤ) := insert 0 Γ with hΓ'
  set c' : (Fin d → ℤ) → ℂ := fun k => if k ∈ Γ then coeff k else 0 with hc'
  have hG' : ∀ z, (G z : ℂ) = ∑ k ∈ Γ', c' k * torusPhase k z := by
    intro z
    rw [hGexp z]
    by_cases h0 : (0 : Fin d → ℤ) ∈ Γ
    · rw [hΓ', Finset.insert_eq_of_mem h0]
      exact Finset.sum_congr rfl fun k hk => by simp [hc', hk]
    · rw [hΓ', Finset.sum_insert h0]
      simp only [hc', h0, ite_false, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun k hk => by simp [hk]
  have hmean : ((∫ z, G z ∂letterTorusHaar d : ℝ) : ℂ) = c' 0 := by
    rw [← integral_complex_ofReal]
    simp_rw [hG']
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, integral_torusPhase]
      rw [Finset.sum_eq_single (0 : Fin d → ℤ)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h0; exact absurd (Finset.mem_insert_self 0 Γ) h0
    · intro k _
      exact (ampIntegrable_of_continuous _ (torusPhase k).continuous).const_mul _
  have hkey := ampIntegral_prod (letterTorusHaar d) Γ' (Finset.mem_insert_self 0 Γ) c'
    (fun k j z => torusPhase k ((incidenceTorusAction σ)^[h * j] z))
    (fun k j => (torusPhase k).continuous.comp (ampContinuous_action σ _)) J ?_
  · apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_pow, hmean, ← hkey]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Complex.ofReal_prod, hG']
  · intro f hf
    simp only [ampPhase_action, ampPhase_sum]
    rw [integral_torusPhase]
    set y : ℕ → ℝ := fun j => if hj : j ∈ J then
      θ ^ (h * j) * ∑ i, (f j hj i : ℝ) * v i else 0 with hy
    refine if_congr ⟨fun hsum => ?_, fun hall => ?_⟩ rfl rfl
    · have hval : ∑ j ∈ J, y j = 0 := by
        have h1 := congrArg (fun k : Fin d → ℤ => ∑ i, (k i : ℝ) * v i) hsum
        simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero] at h1
        rw [← h1, ← Finset.sum_attach J]
        simp only [Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ampEval_pow, ampMulVec_pow hev', hy]
        simp only [Finset.coe_mem, dite_true, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hlac := ampLacunary_zero hΘ hcmin hCmax hg hgsep r J hJ y ?_ hval
      · intro j hj
        by_contra hne
        have h2 := hlac j hj
        simp only [hy, dite_eq_left hj] at h2
        have h3 : ∑ i, (f j hj i : ℝ) * v i = 0 := by
          rcases mul_eq_zero.mp h2 with h4 | h4
          · exact absurd h4 (pow_pos hθ0 _).ne'
          · exact h4
        exact ampIntRow_dot_ne_zero σ hirr θ v hv hev' _ hne h3
      · intro j hj hne
        simp only [hy, dite_eq_left hj] at hne ⊢
        have hf0 : f j hj ≠ 0 := by
          intro h0
          exact hne (by simp [h0])
        have hfΓ : f j hj ∈ Γ := (Finset.mem_insert.mp (hf j hj)).resolve_left hf0
        obtain ⟨hc1, hc2⟩ := hcC _ hfΓ hf0
        rw [abs_mul, abs_of_pos (pow_pos hθ0 _), ← pow_mul]
        constructor
        · rw [mul_comm cmin]; exact mul_le_mul_of_nonneg_left hc1 (pow_pos hθ0 _).le
        · rw [mul_comm Cmax]; exact mul_le_mul_of_nonneg_left hc2 (pow_pos hθ0 _).le
    · exact Finset.sum_eq_zero fun j _ => by simp [hall j.1 j.2]

end GelfondSarnak.SpectralWords
