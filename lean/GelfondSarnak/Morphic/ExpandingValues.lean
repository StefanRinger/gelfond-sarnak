import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Non-constancy of `Φ` and many values (abstract part of the proof "when `ρ > 1`")

Paper, proof of Proposition d:translation-configurations when `ρ > 1`: "On every compactly
contained open subinterval of `J`, the function `Φ(t) = qF_{z,A}(X₁(t)) − pF_{z,B}(X₂(t))`
cannot be constant almost everywhere. Otherwise its two absolute increments agree;
(d:local-modulus-eq) after affine changes of variable gives equal quantities
`q(Dp)^θ|J'|A(z)` and `p(Dq)^θ|J'|A(z)`, contrary to `p < q` and `θ < 1`. It assumes arbitrarily
many values off the cuts: a finite range, with relative continuity there, would make it
constant off the cuts in some nonempty interval."

* `not_const_of_modulus`: the comparison of the two integral moduli;
* `exists_many_good_values`: a right-continuous function that is constant on no closed
  subinterval takes any number of distinct values at points of a dense set.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace GelfondSarnak.Morphic

noncomputable section

/-- `q P^θ > p Q^θ` for `P = Dp`, `Q = Dq`, `p < q`, `θ < 1`. -/
theorem modulus_key {p q Dm θ : ℝ} (hp : 0 < p) (hpq : p < q) (hDm : 0 < Dm) (hθ : θ < 1) :
    p * (Dm * q) ^ θ < q * (Dm * p) ^ θ := by
  have hq : 0 < q := by linarith
  rw [Real.mul_rpow hDm.le hq.le, Real.mul_rpow hDm.le hp.le]
  have hDθ : 0 < Dm ^ θ := Real.rpow_pos_of_pos hDm θ
  have hpθ : 0 < p ^ θ := Real.rpow_pos_of_pos hp θ
  have hqθ : 0 < q ^ θ := Real.rpow_pos_of_pos hq θ
  have h1 : p ^ (1 - θ) < q ^ (1 - θ) := Real.rpow_lt_rpow hp.le hpq (by linarith)
  have hp' : p = p ^ (1 - θ) * p ^ θ := by
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  have hq' : q = q ^ (1 - θ) * q ^ θ := by
    rw [← Real.rpow_add hq, sub_add_cancel, Real.rpow_one]
  have : p ^ (1 - θ) * (p ^ θ * q ^ θ) < q ^ (1 - θ) * (p ^ θ * q ^ θ) :=
    mul_lt_mul_of_pos_right h1 (mul_pos hpθ hqθ)
  calc p * (Dm ^ θ * q ^ θ) = Dm ^ θ * (p ^ (1 - θ) * (p ^ θ * q ^ θ)) := by
        conv_lhs => rw [hp']
        ring
    _ < Dm ^ θ * (q ^ (1 - θ) * (p ^ θ * q ^ θ)) := mul_lt_mul_of_pos_left this hDθ
    _ = q * (Dm ^ θ * p ^ θ) := by
        conv_rhs => rw [hq']
        ring

/-- The integral of the increments of `f(Pt + b)` is `P^{-1}` times that of `f`. -/
theorem integral_increment_comp {f : ℝ → ℝ} {P b α β τ : ℝ} (hP : 0 < P) :
    ∫ t in α..(β - τ), |f (P * (t + τ) + b) - f (P * t + b)| =
      P⁻¹ * ∫ x in (P * α + b)..(P * β + b - P * τ), |f (x + P * τ) - f x| := by
  have h := intervalIntegral.integral_comp_mul_add (fun x => |f (x + P * τ) - f x|) hP.ne' b
    (a := α) (b := β - τ)
  have e : ∀ t, P * (t + τ) + b = P * t + b + P * τ := fun t => by ring
  simp_rw [e]
  rw [h, smul_eq_mul, show P * (β - τ) + b = P * β + b - P * τ by ring]

/-- Paper, proof "when `ρ > 1`": `Φ` is not constant on `[α, β]`, by the comparison of the
two integral moduli. -/
theorem not_const_of_modulus {fA fB : ℝ → ℝ} {θ Dm p q Am α β b₁ b₂ : ℝ} (hθ : θ < 1)
    (hp : 0 < p) (hpq : p < q) (hDm : 0 < Dm) (hAm : 0 < Am) (hαβ : α < β)
    (hupB : ∀ ε > 0, ∃ η > 0, ∀ u, 0 < u → u < η →
      (u ^ θ)⁻¹ * ∫ x in (Dm * q * α + b₂)..(Dm * q * β + b₂ - u), |fB (x + u) - fB x| ≤
        (Dm * q * β + b₂ - (Dm * q * α + b₂)) * Am + ε)
    (hloA : ∀ ε > 0, ∀ η > 0, ∃ u, 0 < u ∧ u < η ∧
      (Dm * p * β + b₁ - (Dm * p * α + b₁)) * Am - ε ≤
        (u ^ θ)⁻¹ * ∫ x in (Dm * p * α + b₁)..(Dm * p * β + b₁ - u), |fA (x + u) - fA x|)
    (hconst : ∀ t ∈ Icc α β, q * fA (Dm * p * t + b₁) - p * fB (Dm * q * t + b₂) =
      q * fA (Dm * p * α + b₁) - p * fB (Dm * q * α + b₂)) : False := by
  set P := Dm * p with hPdef
  set Q := Dm * q with hQdef
  have hq : 0 < q := by linarith
  have hP : 0 < P := mul_pos hDm hp
  have hQ : 0 < Q := mul_pos hDm hq
  -- the identity of the two integrals
  have hident : ∀ τ, 0 < τ → τ < β - α →
      q * (P⁻¹ * ∫ x in (P * α + b₁)..(P * β + b₁ - P * τ), |fA (x + P * τ) - fA x|) =
        p * (Q⁻¹ * ∫ x in (Q * α + b₂)..(Q * β + b₂ - Q * τ), |fB (x + Q * τ) - fB x|) := by
    intro τ hτ hτβ
    rw [← integral_increment_comp hP, ← integral_increment_comp hQ,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    have h1 := hconst t ⟨ht.1, by linarith [ht.2]⟩
    have h2 := hconst (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have e : q * (fA (P * (t + τ) + b₁) - fA (P * t + b₁)) =
        p * (fB (Q * (t + τ) + b₂) - fB (Q * t + b₂)) := by linarith
    rw [← abs_of_pos hq, ← abs_of_pos hp, ← abs_mul, ← abs_mul, e]
  -- normalized form
  set cA := q * P⁻¹ * P ^ θ with hcA
  set cB := p * Q⁻¹ * Q ^ θ with hcB
  set HA : ℝ → ℝ := fun u => (u ^ θ)⁻¹ *
    ∫ x in (P * α + b₁)..(P * β + b₁ - u), |fA (x + u) - fA x| with hHA
  set HB : ℝ → ℝ := fun u => (u ^ θ)⁻¹ *
    ∫ x in (Q * α + b₂)..(Q * β + b₂ - u), |fB (x + u) - fB x| with hHB
  have hnorm : ∀ τ, 0 < τ → τ < β - α → cA * HA (P * τ) = cB * HB (Q * τ) := by
    intro τ hτ hτβ
    have h := hident τ hτ hτβ
    have hPτ : 0 < (P * τ) ^ θ := Real.rpow_pos_of_pos (mul_pos hP hτ) θ
    have hQτ : 0 < (Q * τ) ^ θ := Real.rpow_pos_of_pos (mul_pos hQ hτ) θ
    have hτθ : 0 < τ ^ θ := Real.rpow_pos_of_pos hτ θ
    have eA : ∫ x in (P * α + b₁)..(P * β + b₁ - P * τ), |fA (x + P * τ) - fA x| =
        (P * τ) ^ θ * HA (P * τ) := by
      simp only [hHA]
      rw [← mul_assoc, mul_inv_cancel₀ hPτ.ne', one_mul]
    have eB : ∫ x in (Q * α + b₂)..(Q * β + b₂ - Q * τ), |fB (x + Q * τ) - fB x| =
        (Q * τ) ^ θ * HB (Q * τ) := by
      simp only [hHB]
      rw [← mul_assoc, mul_inv_cancel₀ hQτ.ne', one_mul]
    rw [eA, eB, Real.mul_rpow hP.le hτ.le, Real.mul_rpow hQ.le hτ.le] at h
    have h' : τ ^ θ * (cA * HA (P * τ)) = τ ^ θ * (cB * HB (Q * τ)) := by
      simp only [hcA, hcB]
      linarith [h]
    exact mul_left_cancel₀ hτθ.ne' h'
  -- the limits
  set LA := (P * β + b₁ - (P * α + b₁)) * Am with hLA
  set LB := (Q * β + b₂ - (Q * α + b₂)) * Am with hLB
  have hcA0 : 0 < cA := mul_pos (mul_pos hq (inv_pos.mpr hP)) (Real.rpow_pos_of_pos hP θ)
  have hcB0 : 0 < cB := mul_pos (mul_pos hp (inv_pos.mpr hQ)) (Real.rpow_pos_of_pos hQ θ)
  have hgap : cB * LB < cA * LA := by
    have hk := modulus_key hp hpq hDm hθ
    have eA : cA * LA = q * P ^ θ * ((β - α) * Am) := by
      simp only [hcA, hLA]
      field_simp
      ring
    have eB : cB * LB = p * Q ^ θ * ((β - α) * Am) := by
      simp only [hcB, hLB]
      field_simp
      ring
    rw [eA, eB]
    exact mul_lt_mul_of_pos_right hk (mul_pos (by linarith) hAm)
  set ε := (cA * LA - cB * LB) / (2 * (cA + cB)) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨ηB, hηB, hB⟩ := hupB ε hεpos
  obtain ⟨u, hu0, hu1, hA⟩ := hloA ε hεpos (min (P * (β - α)) (P * ηB / Q))
    (lt_min (mul_pos hP (by linarith)) (div_pos (mul_pos hP hηB) hQ))
  set τ := u / P with hτ
  have hτ0 : 0 < τ := div_pos hu0 hP
  have hτβ : τ < β - α := by
    rw [hτ, div_lt_iff₀ hP]
    linarith [min_le_left (P * (β - α)) (P * ηB / Q)]
  have hQτ : Q * τ < ηB := by
    have h1 : u < P * ηB / Q := lt_of_lt_of_le hu1 (min_le_right _ _)
    rw [hτ]
    rw [lt_div_iff₀ hQ] at h1
    rw [show Q * (u / P) = u * Q / P by ring, div_lt_iff₀ hP]
    linarith
  have hPτ : P * τ = u := by rw [hτ]; field_simp
  have hn := hnorm τ hτ0 hτβ
  rw [hPτ] at hn
  have hBτ := hB (Q * τ) (mul_pos hQ hτ0) hQτ
  have e1 : cA * (LA - ε) ≤ cA * HA u := mul_le_mul_of_nonneg_left hA hcA0.le
  have e2 : cB * HB (Q * τ) ≤ cB * (LB + ε) := mul_le_mul_of_nonneg_left hBτ hcB0.le
  have e3 : cA * (LA - ε) - cB * (LB + ε) = (cA * LA - cB * LB) / 2 := by
    rw [hε]
    field_simp
    ring
  have : (cA * LA - cB * LB) / 2 ≤ 0 := by linarith
  linarith

/-! ### Many values at points of a dense set -/

theorem exists_pos_le_dist (V : Finset ℝ) {w : ℝ} (hw : w ∉ V) :
    ∃ ε > 0, ∀ v ∈ V, ε ≤ |w - v| := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert u V hu ih =>
    have hwu : w ≠ u := fun h => hw (h ▸ Finset.mem_insert_self w V)
    have hwV : w ∉ V := fun h => hw (Finset.mem_insert_of_mem h)
    obtain ⟨ε, hε, hle⟩ := ih hwV
    refine ⟨min ε |w - u|, lt_min hε (abs_pos.mpr (sub_ne_zero.mpr hwu)), fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle v hv)

section Many

variable {Φ : ℝ → ℝ} {G : Set ℝ} {c d : ℝ}

/-- Two points of the dense set with distinct values in every subinterval. -/
theorem exists_two_good (hrc : ∀ t ∈ Ioo c d, ∀ ε > 0, ∃ η > 0, ∀ t', t ≤ t' → t' < t + η →
      |Φ t' - Φ t| < ε)
    (hG : Dense G) (hnc : ∀ α β, c < α → α < β → β < d → ∃ t ∈ Icc α β, Φ t ≠ Φ α)
    {α β : ℝ} (hcα : c ≤ α) (hαβ : α < β) (hβd : β ≤ d) :
    ∃ s ∈ G, s ∈ Ioo α β ∧ ∃ s' ∈ G, s' ∈ Ioo α β ∧ Φ s ≠ Φ s' := by
  set w := (β - α) / 3 with hw
  have hw0 : 0 < w := by rw [hw]; linarith
  obtain ⟨t, ht, hne⟩ := hnc (α + w) (β - w) (by linarith) (by linarith) (by linarith)
  set ε := |Φ t - Φ (α + w)| / 3 with hε
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨η₁, hη₁, h₁⟩ := hrc (α + w) ⟨by linarith, by linarith⟩ ε hε0
  obtain ⟨η₂, hη₂, h₂⟩ := hrc t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ε hε0
  obtain ⟨s, hsG, hs⟩ := hG.exists_between (show α + w < α + w + min η₁ w by
    linarith [lt_min hη₁ hw0])
  obtain ⟨s', hsG', hs'⟩ := hG.exists_between (show t < t + min η₂ w by
    linarith [lt_min hη₂ hw0])
  have hs1 := h₁ s hs.1.le (lt_of_lt_of_le hs.2 (by linarith [min_le_left η₁ w]))
  have hs2 := h₂ s' hs'.1.le (lt_of_lt_of_le hs'.2 (by linarith [min_le_left η₂ w]))
  refine ⟨s, hsG, ⟨by linarith [hs.1], by linarith [hs.2, min_le_right η₁ w]⟩, s', hsG',
    ⟨by linarith [hs'.1, ht.1], by linarith [hs'.2, min_le_right η₂ w, ht.2]⟩, fun heq => ?_⟩
  rw [heq] at hs1
  have : |Φ t - Φ (α + w)| < 2 * ε := by
    calc |Φ t - Φ (α + w)| ≤ |Φ s' - Φ (α + w)| + |Φ s' - Φ t| := by
          linarith [abs_sub_le (Φ t) (Φ s') (Φ (α + w)), abs_sub_comm (Φ s') (Φ t)]
      _ < ε + ε := add_lt_add hs1 hs2
      _ = 2 * ε := by ring
  rw [hε] at this
  have h0 : 0 < |Φ t - Φ (α + w)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith

/-- A point of the dense set in every subinterval whose value avoids a finite set. -/
theorem exists_good_avoid (hrc : ∀ t ∈ Ioo c d, ∀ ε > 0, ∃ η > 0, ∀ t', t ≤ t' → t' < t + η →
      |Φ t' - Φ t| < ε)
    (hG : Dense G) (hnc : ∀ α β, c < α → α < β → β < d → ∃ t ∈ Icc α β, Φ t ≠ Φ α)
    (V : Finset ℝ) : ∀ {α β : ℝ}, c ≤ α → α < β → β ≤ d →
      ∃ t ∈ G, t ∈ Ioo α β ∧ Φ t ∉ V := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    intro α β _ hαβ _
    obtain ⟨t, htG, ht⟩ := hG.exists_between hαβ
    exact ⟨t, htG, ht, Finset.notMem_empty _⟩
  | insert w V hwV ih =>
    intro α β hcα hαβ hβd
    obtain ⟨t, htG, ht, htV⟩ := ih hcα hαβ hβd
    by_cases htw : Φ t = w
    · have hwV' : w ∉ V := htw ▸ htV
      obtain ⟨ε, hε, hle⟩ := exists_pos_le_dist V hwV'
      obtain ⟨η, hη, hcont⟩ := hrc t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ε hε
      have hmin : t < min (t + η) β := lt_min (by linarith) ht.2
      obtain ⟨s, hsG, hs, s', hsG', hs', hne⟩ :=
        exists_two_good hrc hG hnc (α := t) (β := min (t + η) β) (by linarith [ht.1]) hmin
          (by linarith [min_le_right (t + η) β])
      have hnotV : ∀ x, t ≤ x → x < min (t + η) β → Φ x ∉ V := by
        intro x hx1 hx2 hxV
        have := hcont x hx1 (lt_of_lt_of_le hx2 (min_le_left _ _))
        rw [htw] at this
        have := hle (Φ x) hxV
        rw [abs_sub_comm] at this
        linarith
      have hin : ∀ x, x ∈ Ioo t (min (t + η) β) → x ∈ Ioo α β := fun x hx =>
        ⟨by linarith [ht.1, hx.1], lt_of_lt_of_le hx.2 (min_le_right _ _)⟩
      by_cases hsw : Φ s = w
      · refine ⟨s', hsG', hin s' hs', fun hmem => ?_⟩
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hne (hsw.trans h.symm)
        · exact hnotV s' hs'.1.le hs'.2 h
      · refine ⟨s, hsG, hin s hs, fun hmem => ?_⟩
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hsw h
        · exact hnotV s hs.1.le hs.2 h
    · exact ⟨t, htG, ht, fun hmem => by
        rcases Finset.mem_insert.mp hmem with h | h
        · exact htw h
        · exact htV h⟩

/-- Any number of points of the dense set with pairwise distinct values. -/
theorem exists_many_good_values (hrc : ∀ t ∈ Ioo c d, ∀ ε > 0, ∃ η > 0, ∀ t', t ≤ t' →
      t' < t + η → |Φ t' - Φ t| < ε)
    (hG : Dense G) (hnc : ∀ α β, c < α → α < β → β < d → ∃ t ∈ Icc α β, Φ t ≠ Φ α)
    {α β : ℝ} (hcα : c ≤ α) (hαβ : α < β) (hβd : β ≤ d) (M : ℕ) :
    ∃ T : Fin M → ℝ, (∀ j, T j ∈ G ∧ T j ∈ Ioo α β) ∧ Function.Injective (Φ ∘ T) := by
  classical
  induction M with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun i => i.elim0⟩
  | succ M ih =>
    obtain ⟨T, hT, hinj⟩ := ih
    obtain ⟨t, htG, ht, htV⟩ := exists_good_avoid hrc hG hnc
      (Finset.univ.image (Φ ∘ T)) hcα hαβ hβd
    refine ⟨Fin.cons t T, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · exact ⟨htG, ht⟩
      · simpa using hT i
    · rw [Fin.comp_cons, Fin.cons_injective_iff]
      refine ⟨fun ⟨i, hi⟩ => htV (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩), hinj⟩

end Many

end

end GelfondSarnak.Morphic
