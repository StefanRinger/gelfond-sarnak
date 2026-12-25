import GelfondSarnak.PisotNumeration.COstRReson
import GelfondSarnak.PisotNumeration.COstXMain

/-!
# The exact Ostrowski resonance: the nonresonant frequencies

Paper, Proposition `c:ostrowski-resonance` (proof): "Fourier inversion modulo `m` and
Theorem `c:ostrowski-character` discard every frequency for which `m ∤ d_α k_j`, with a power
error."

`costr_nonres`: replacing `∏_{j∈S} 1_{z_α(V_j(n)) ≡ w_j (m)}` by
`∏_{j∈S} (g₀/m) 1_{z_α(V_j(n)) ≡ w_j (g₀)}` costs `O(X^{1-c})` in sums with the five weights
over a progression cut, uniformly in the shifts and the words. Each discarded frequency vector
has an entry with `‖d_α k_j/m‖ ≥ 1/m`, and `ostrowskiCharacter_explicit` (Theorem
`c:ostrowski-character`, no twist) bounds it by `X log⁶(2X) X^{-c₂/m²}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Targets

variable {a : ℕ → ℕ} {A : ℕ}

/-- Paper: c:ostrowski-resonance (proof). The nonresonant frequencies of the Fourier
inversion modulo `m` contribute `O(X^{1-c})`. -/
theorem costr_nonres (hb : Bounded a A) (hdens : DensityCondition a A) (P : Polynomial ℚ)
    (hP : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (hS : S.Nonempty) (hS1 : P.natDegree = 1 → S.card = 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 ≤ C₁ ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ (wt : ArithmeticWeight) (cut : ProgressionCut), 1 ≤ cut.lower → cut.upper ≤ X →
        ∀ (b : ℕ → ℕ) (w : ℕ → ℤ),
        ‖∑ n ∈ cut.indices ⌊X⌋₊, (wt.value n : ℂ) *
              ∏ j ∈ S, costrInd m (z a (Vval P b j n).toNat) (w j) -
            ∑ n ∈ cut.indices ⌊X⌋₊, (wt.value n : ℂ) *
              ∏ j ∈ S, (((Nat.gcd m (dAlpha a A) : ℂ) / m) *
                costrInd (Nat.gcd m (dAlpha a A)) (z a (Vval P b j n).toNat) (w j))‖ ≤
          C₁ * X ^ (1 - c₁) := by
  classical
  set d := dAlpha a A with hd
  obtain ⟨c₂, hc₂, C, hC, hchar⟩ :=
    ostrowskiCharacter_explicit a A hb hdens P hP hP1 hlead S hS hS1 0
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set δ : ℝ := c₂ / (m : ℝ) ^ 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  set b₀ : ℝ := min (δ / 2) 1 with hb₀
  have hb₀0 : 0 < b₀ := lt_min (by positivity) one_pos
  have hb₀1 : b₀ ≤ 1 := min_le_right _ _
  have hb₀δ : b₀ ≤ δ / 2 := min_le_left _ _
  obtain ⟨CA, hCA, hlogb⟩ := cterm_log_pow_bound 6 hb₀0 hb₀1
  refine ⟨b₀, C * CA, hb₀0, hb₀1, by positivity, ?_⟩
  intro X hX wt cut hlo hup b w
  have hX0 : 0 < X := by linarith
  set I := cut.indices ⌊X⌋₊ with hI
  set Bad := (Fintype.piFinset fun _ : S => range m) \
    Fintype.piFinset (fun _ : S => costrRes m d) with hBad
  set Zs : ℕ → S → ℤ := fun n j => (z a (Vval P b j n).toNat : ℤ) with hZs
  set Ws : S → ℤ := fun j => w j with hWs
  -- the split for each `n`
  have hsplit : ∀ n : ℕ, ∏ j ∈ S, costrInd m (z a (Vval P b j n).toNat) (w j) -
      ∏ j ∈ S, (((Nat.gcd m d : ℂ) / m) * costrInd (Nat.gcd m d) (z a (Vval P b j n).toNat) (w j)) =
      ∑ κ ∈ Bad, ((m : ℂ)⁻¹) ^ S.card * eR (-(∑ j : S, (κ j : ℝ) * (Ws j : ℝ) / m)) *
        eR (∑ j : S, (κ j : ℝ) / m * (Zs n j : ℝ)) := by
    intro n
    rw [← prod_coe_sort S, ← prod_coe_sort S]
    have h := costr_prod_split (ι := S) hm d (Zs n) Ws
    simp only [hZs, hWs] at h ⊢
    rw [h, add_sub_cancel_left]
    refine sum_congr hBad.symm fun κ _ => ?_
    rw [costr_prod_phase, Fintype.card_coe]
  have hD : ∑ n ∈ I, (wt.value n : ℂ) * ∏ j ∈ S, costrInd m (z a (Vval P b j n).toNat) (w j) -
      ∑ n ∈ I, (wt.value n : ℂ) * ∏ j ∈ S, (((Nat.gcd m d : ℂ) / m) *
        costrInd (Nat.gcd m d) (z a (Vval P b j n).toNat) (w j)) =
      ∑ κ ∈ Bad, ((m : ℂ)⁻¹) ^ S.card * eR (-(∑ j : S, (κ j : ℝ) * (Ws j : ℝ) / m)) *
        ∑ n ∈ I, (wt.value n : ℂ) * eR (∑ j : S, (κ j : ℝ) / m * (Zs n j : ℝ)) := by
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub, hsplit, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun κ _ => sum_congr rfl fun n _ => by ring
  rw [hD]
  -- one frequency vector
  have hone : ∀ κ ∈ Bad, ‖∑ n ∈ I, (wt.value n : ℂ) *
      eR (∑ j : S, (κ j : ℝ) / m * (Zs n j : ℝ))‖ ≤ C * X * Real.log (2 * X) ^ 6 * X ^ (-δ) := by
    intro κ hκ
    obtain ⟨hκ1, hκ2⟩ := mem_sdiff.1 hκ
    rw [Fintype.mem_piFinset] at hκ1 hκ2
    push Not at hκ2
    obtain ⟨j₀, hj₀⟩ := hκ2
    have hnr : ¬ (m : ℤ) ∣ (d : ℤ) * (κ j₀ : ℕ) := by
      intro h
      exact hj₀ (mem_filter.2 ⟨hκ1 j₀, h⟩)
    set θ : ℕ → ℝ := fun j => if h : j ∈ S then (κ ⟨j, h⟩ : ℝ) / m else 0 with hθ
    have hθj : θ j₀ = (κ j₀ : ℝ) / m := by rw [hθ]; simp [j₀.2]
    have hsum : ∀ n, ∑ j : S, (κ j : ℝ) / m * (Zs n j : ℝ) =
        (0 : Polynomial ℝ).eval (n : ℝ) +
          ∑ j ∈ S, θ j * (z a (intEval P (n + j) + b j).toNat : ℝ) := by
      intro n
      rw [Polynomial.eval_zero, zero_add, ← sum_coe_sort S]
      refine sum_congr rfl fun j _ => ?_
      rw [hθ, hZs]
      simp only [j.2, dite_true, costr_Vval_nat, Int.cast_natCast]
    simp_rw [hsum]
    have h := hchar X hX wt cut hlo hup b θ 0 (by simp) j₀ j₀.2
    refine h.trans ?_
    have hdist := costr_nonres_dist hm hnr
    rw [← hθj] at hdist
    have hd2 : δ ≤ c₂ * distZ ((d : ℝ) * θ j₀) ^ 2 := by
      rw [hδ, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hc₂.le
      have h1 : (1 / (m : ℝ)) ^ 2 ≤ distZ ((d : ℝ) * θ j₀) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdist 2
      rw [div_pow, one_pow, one_div] at h1
      exact h1
    have hpow : X ^ (-(c₂ * distZ ((d : ℝ) * θ j₀) ^ 2)) ≤ X ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h0 : 0 ≤ C * X * Real.log (2 * X) ^ 6 := by
      have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
      positivity
    exact mul_le_mul_of_nonneg_left hpow h0
  -- all frequency vectors
  have hcard : (Bad.card : ℝ) ≤ (m : ℝ) ^ S.card := by
    have h1 : Bad.card ≤ (Fintype.piFinset fun _ : S => range m).card := card_le_card sdiff_subset
    rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_coe] at h1
    exact_mod_cast h1
  have hmpos : (0 : ℝ) < m := by linarith
  refine (norm_sum_le _ _).trans ?_
  have hlogX : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  calc ∑ κ ∈ Bad, ‖((m : ℂ)⁻¹) ^ S.card * eR (-(∑ j : S, (κ j : ℝ) * (Ws j : ℝ) / m)) *
          ∑ n ∈ I, (wt.value n : ℂ) * eR (∑ j : S, (κ j : ℝ) / m * (Zs n j : ℝ))‖
      ≤ ∑ _κ ∈ Bad, ((m : ℝ)⁻¹) ^ S.card * (C * X * Real.log (2 * X) ^ 6 * X ^ (-δ)) := by
        refine sum_le_sum fun κ hκ => ?_
        rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast, cfOrb_eR_eq,
          cterm_ePhase_eq_e, norm_e, mul_one]
        exact mul_le_mul_of_nonneg_left (hone κ hκ) (by positivity)
    _ = (Bad.card : ℝ) * ((m : ℝ)⁻¹) ^ S.card * (C * X * Real.log (2 * X) ^ 6 * X ^ (-δ)) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (m : ℝ) ^ S.card * ((m : ℝ)⁻¹) ^ S.card * (C * X * Real.log (2 * X) ^ 6 * X ^ (-δ)) := by
        gcongr
    _ = C * X * Real.log (2 * X) ^ 6 * X ^ (-δ) := by
        rw [← mul_pow, mul_inv_cancel₀ hmpos.ne', one_pow, one_mul]
    _ ≤ C * X * (CA * X ^ b₀) * X ^ (-δ) := by
        have h6 : Real.log (2 * X) ^ 6 ≤ (1 + Real.log (2 * X)) ^ 6 :=
          pow_le_pow_left₀ hlogX (by linarith) 6
        have := hlogb X hX
        gcongr
        exact h6.trans this
    _ = C * CA * (X * X ^ b₀ * X ^ (-δ)) := by ring
    _ ≤ C * CA * X ^ (1 - b₀) := by
        gcongr
        rw [← Real.rpow_one_add' hX0.le (by linarith), ← Real.rpow_add hX0]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

end GelfondSarnak.PisotNumeration.COst
