import GelfondSarnak.SpectralGap.BinOrbit

/-!
# Return from a substitution power

Paper: e:binary-proof, last paragraph. Simultaneous subproduct bounds for a fixed power of the
substitution give the same bounds for the substitution itself.
-/

set_option autoImplicit false
noncomputable section

namespace GelfondSarnak.Spectral

open MeasureTheory
open scoped BigOperators

theorem bin_iterate_iterate (σ : Substitution (Fin 2)) (a q : ℕ) :
    iterateSubstitution (iterateSubstitution σ a) q = iterateSubstitution σ (a * q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
      funext i
      change substitute (iterateSubstitution (iterateSubstitution σ a) q)
        (iterateSubstitution σ a i) = _
      rw [ih, ← iterateSubstitution_add, Nat.mul_succ]

theorem bin_product_iterate (σ : Substitution (Fin 2)) (a q : ℕ)
    (z : Fin 2 → FrequencyCircle) :
    additiveFourierProduct (iterateSubstitution σ a) q z =
      additiveFourierProduct σ (a * q) z := by
  unfold additiveFourierProduct
  rw [bin_iterate_iterate]

theorem bin_action_iterate (σ : Substitution (Fin 2)) (a : ℕ) :
    incidenceTorusAction (iterateSubstitution σ a) = (incidenceTorusAction σ)^[a] := by
  funext z i
  have h1 := phaseMap_eq_incidenceTorusAction (iterateSubstitution σ a) z
  rw [phaseMap_iterate_eq_incidenceTorusAction] at h1
  exact fourier_one_injective (congrFun h1 i).symm

theorem bin_exists_uniform_bound (σ : Substitution (Fin 2)) (a : ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ≤ a, ∀ z, frobeniusNorm (additiveFourierProduct σ r z) ≤ R := by
  choose A hA1 hA using bin_exists_bound σ
  have hpos : ∀ r, 0 ≤ A r := fun r => by linarith [hA1 r]
  refine ⟨∑ r ∈ Finset.range (a + 1), A r, ?_, ?_⟩
  · exact (hA1 0).trans (Finset.single_le_sum (fun r _ => hpos r) (by simp))
  · intro r hr z
    exact (hA r z).trans (Finset.single_le_sum (fun r _ => hpos r)
      (Finset.mem_range.mpr (by omega)))

/-- Paper: e:binary-proof. Return from the power `a` to the original substitution. -/
theorem bin_power_reduction {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {π : X → Fin 2 → FrequencyCircle} (σ : Substitution (Fin 2)) (θ : ℝ)
    (a : ℕ) (ha : 1 ≤ a) (h : BaseSubproducts μ π (iterateSubstitution σ a) (θ ^ a)) :
    BaseSubproducts μ π σ θ := by
  obtain ⟨C, c, a₀, ω, hC, hc, ha₀, hω, hlt, h⟩ := h
  obtain ⟨R, hR1, hR⟩ := bin_exists_uniform_bound σ a
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hR0 : 0 < R := by linarith
  rw [Real.log_pow] at hlt
  refine ⟨C + R ^ 2 * C * Real.exp a₀ + R, c / a, a₀ / a, ω / a, by positivity,
    by positivity, by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, div_lt_iff₀ haR]; linarith
  intro K hK
  let K' := K / a + 1
  obtain ⟨E, hEm, hEμ, hE⟩ := h K' (Nat.le_add_left 1 _)
  have hK'low : (K : ℝ) / a ≤ K' := by
    rw [div_le_iff₀ haR]
    have : K < a * (K / a + 1) := Nat.lt_mul_div_succ K ha
    have : (K : ℝ) ≤ (a * K' : ℕ) := by exact_mod_cast this.le
    push_cast at this
    linarith
  have hK'high : (K' : ℝ) ≤ K / a + 1 := by
    simp only [K']; push_cast
    linarith [Nat.cast_div_le (α := ℝ) (m := K) (n := a)]
  have hCpos : 0 ≤ R ^ 2 * C * Real.exp a₀ := by positivity
  refine ⟨E, hEm, hEμ.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have : Real.exp (-c * K') ≤ Real.exp (-(c / a) * K) := by
      apply Real.exp_le_exp.mpr
      have : c * ((K : ℝ) / a) ≤ c * K' := by gcongr
      have e : c / a * (K : ℝ) = c * (K / a) := by ring
      linarith
    exact mul_le_mul (by linarith) this (Real.exp_pos _).le (by positivity)
  · intro x hx i m him
    have hKe : 1 ≤ Real.exp (a₀ / a * K) := Real.one_le_exp (by positivity)
    have hme : 1 ≤ Real.exp (ω / a * m) := Real.one_le_exp (by positivity)
    by_cases hsmall : m ≤ a
    · refine (hR m hsmall _).trans ?_
      calc R = R * 1 * 1 := by ring
        _ ≤ (C + R ^ 2 * C * Real.exp a₀ + R) * Real.exp (a₀ / a * K) *
          Real.exp (ω / a * m) := by gcongr; linarith
    · obtain ⟨i', s, hs, hi'⟩ : ∃ i' s, s ≤ a ∧ i + s = a * i' := by
        refine ⟨i / a + 1, a - i % a, by omega, ?_⟩
        have h1 := Nat.div_add_mod i a
        have h2 := Nat.mod_lt i ha
        rw [Nat.mul_succ]; omega
      obtain ⟨q, r, hr, hq⟩ : ∃ q r, r ≤ a ∧ m = s + (a * q + r) := by
        refine ⟨(m - s) / a, (m - s) % a, (Nat.mod_lt _ ha).le, ?_⟩
        rw [Nat.div_add_mod]; omega
      have hdecomp : additiveFourierProduct σ m ((incidenceTorusAction σ)^[i] (π x)) =
          additiveFourierProduct σ r ((incidenceTorusAction σ)^[a * q]
            ((incidenceTorusAction σ)^[s] ((incidenceTorusAction σ)^[i] (π x)))) *
          additiveFourierProduct (iterateSubstitution σ a) q
            ((incidenceTorusAction (iterateSubstitution σ a))^[i'] (π x)) *
          additiveFourierProduct σ s ((incidenceTorusAction σ)^[i] (π x)) := by
        have hpt : (incidenceTorusAction (iterateSubstitution σ a))^[i'] (π x) =
            (incidenceTorusAction σ)^[s] ((incidenceTorusAction σ)^[i] (π x)) := by
          rw [bin_action_iterate, ← Function.iterate_mul, ← Function.iterate_add_apply,
            add_comm s i, hi']
        rw [hpt, bin_product_iterate, hq, additiveFourierProduct_add σ s,
          additiveFourierProduct_add σ (a * q)]
      rw [hdecomp]
      refine (frobeniusNorm_triple_mul_le _ _ _).trans ?_
      have hmid := hE x hx i' q (by
        have h1 : a * (i' + q) ≤ K := by rw [Nat.mul_add]; omega
        have : i' + q ≤ K / a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact h1)
        omega)
      have h1 : Real.exp (a₀ * K') ≤ Real.exp a₀ * Real.exp (a₀ / a * K) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have : a₀ * K' ≤ a₀ * (K / a + 1) := by gcongr
        have e : a₀ / a * (K : ℝ) = a₀ * (K / a) := by ring
        linarith
      have h2 : Real.exp (ω * q) ≤ Real.exp (ω / a * m) := by
        apply Real.exp_le_exp.mpr
        have h3 : (a * q : ℕ) ≤ m := by omega
        have h4 : (a : ℝ) * q ≤ m := by exact_mod_cast h3
        have h5 : (q : ℝ) ≤ m / a := by rw [le_div_iff₀ haR]; linarith
        have e : ω / a * (m : ℝ) = ω * (m / a) := by ring
        rw [e]; gcongr
      calc _ ≤ R * (C * Real.exp (a₀ * K') * Real.exp (ω * q)) * R := by
            apply mul_le_mul (mul_le_mul (hR r hr _) hmid (frobeniusNorm_nonneg _) hR0.le)
              (hR s hs _) (frobeniusNorm_nonneg _) (by positivity)
        _ ≤ R * (C * (Real.exp a₀ * Real.exp (a₀ / a * K)) * Real.exp (ω / a * m)) * R := by
            gcongr
        _ = (R ^ 2 * C * Real.exp a₀) * Real.exp (a₀ / a * K) * Real.exp (ω / a * m) := by ring
        _ ≤ _ := by gcongr; linarith

end GelfondSarnak.Spectral
