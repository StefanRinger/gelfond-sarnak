import GelfondSarnak.PisotNumeration.CAlgMatrix
import Mathlib.NumberTheory.NumberField.House
import GelfondSarnak.PisotNumeration.Interface

/-!
# Quantitative trace-dual and Liouville bounds (Paper, (c:trace-dual))

"For an integral character row `k` of `V`, write `ξ(k)` for the trace-dual element determined
by `Tr(ξ(k)β^i) = k_i`. The nonsingular trace matrix shows that a fixed integer multiple of
every `ξ(k)` belongs to `𝒪`. Consequently `|k|^{1−d} ≪ |ξ(k)^σ| ≪ |k|` (`k ≠ 0`). The lower
bounds are the nonzero algebraic norm bound after clearing that fixed denominator."

and, in the proof of (c:row-independence): "For a nonzero integral row `k` of length `d − 1`,
`‖kα‖ ≫ |k|^{1−d}` by the algebraic norm after subtracting a nearest integer", with
`α = (β, …, β^{d−1})` (Table `c:row-parameter-table`).

Here `|k|` is the sup norm `‖k‖` of `k : Fin n → ℤ`.

* `calg_norm_lower`: `1 ≤ |σ x| · U^{d−1}` for a nonzero algebraic integer `x ∈ ℚ(β)` all of
  whose conjugates are at most `U` (the product formula for the field norm; cf.
  `LambertDigits.Pisot.Rates.Effective.norm_lower`, reproved here with the sharp exponent);
* `calg_trace_dual`: (c:trace-dual), the two-sided bound at every embedding `σ`;
* `calg_trace_dual_real`: the physical case `|k|^{1−d} ≪ |ξ(k)| ≪ |k|` for `Pisot.xiF`;
* `calg_liouville`: `‖k·α‖_𝕋 ≫ |k|^{1−d}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Polynomial Module NumberField

variable {β : ℝ} [hβ : Fact (IsIntegral ℤ β)]

/-- A nonzero integer vector has sup norm at least one. -/
theorem calg_one_le_norm {n : ℕ} {k : Fin n → ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ ‖k‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  refine le_trans ?_ (norm_le_pi_norm k i)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

theorem calg_abs_le_norm {n : ℕ} (k : Fin n → ℤ) (i : Fin n) : |(k i : ℝ)| ≤ ‖k‖ := by
  rw [← Int.norm_eq_abs]
  exact norm_le_pi_norm k i

/-- The algebraic norm bound: a nonzero algebraic integer of `ℚ(β)` whose conjugates are all
at most `U` has `1 ≤ |σ x| U^{d−1}` at every embedding `σ`. -/
theorem calg_norm_lower {x : Fld β} (hx : IsIntegral ℤ x) (h0 : x ≠ 0) (σ : Emb β) {U : ℝ}
    (hb : ∀ τ : Emb β, ‖τ x‖ ≤ U) : 1 ≤ ‖σ x‖ * U ^ (dimP β - 1) := by
  let a : 𝓞 (Fld β) := ⟨x, hx⟩
  have ha : a ≠ 0 := fun h => h0 (congrArg (fun y : 𝓞 (Fld β) => (y : Fld β)) h)
  have hn : 1 ≤ ‖Algebra.norm ℚ x‖ := by
    change 1 ≤ ‖Algebra.norm ℚ (a : Fld β)‖
    rw [← Rat.norm_cast_real, Real.norm_eq_abs, ← Algebra.coe_norm_int, ← Int.cast_one,
      Rat.cast_intCast, ← Int.cast_abs, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)
  have hu : house x ≤ U := by
    rw [house_eq_sup']
    obtain ⟨τ, _, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun τ : Fld β →+* ℂ => ‖τ x‖₊)
    rw [heq]
    exact hb τ.toRatAlgHom
  have h := norm_norm_le_norm_mul_house_pow x σ.toRingHom
  rw [(pbasis β).finrank] at h
  calc (1 : ℝ) ≤ ‖Algebra.norm ℚ x‖ := hn
    _ ≤ ‖σ x‖ * house x ^ (dimP β - 1) := h
    _ ≤ ‖σ x‖ * U ^ (dimP β - 1) := by
        gcongr
        exact house_nonneg x

omit hβ in
theorem calg_isIntegral_intCast (n : ℤ) : IsIntegral ℤ (n : Fld β) := by
  have := isIntegral_algebraMap (R := ℤ) (A := Fld β) (x := n)
  rwa [algebraMap_int_eq, eq_intCast] at this

/-- A fixed nonzero integer `L` with `L β^∨_j` integral for all `j`. -/
theorem calg_exists_dual_denom :
    ∃ L : ℤ, L ≠ 0 ∧ ∀ j : Fin (dimP β), IsIntegral ℤ ((L : Fld β) * dualB β j) := by
  choose D hD hint using fun j : Fin (dimP β) => exists_integral_multiple (dualB β j)
  refine ⟨∏ j, D j, Finset.prod_ne_zero_iff.2 fun j _ => hD j, fun j => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  push_cast
  rw [show ((D j : Fld β) * ∏ i ∈ Finset.univ.erase j, (D i : Fld β)) * dualB β j =
      (∏ i ∈ Finset.univ.erase j, (D i : Fld β)) * ((D j : Fld β) * dualB β j) by ring]
  refine IsIntegral.mul ?_ (hint j)
  rw [← Int.cast_prod]
  exact calg_isIntegral_intCast _

theorem calgXi_ne_zero {k : Fin (dimP β) → ℤ} (hk : k ≠ 0) : calgXi β k ≠ 0 := by
  intro h
  apply xiF_ne_zero hk
  rw [← coe_calgXi, h]
  rfl

theorem calg_norm_emb_calgXi_le (k : Fin (dimP β) → ℤ) (σ : Emb β) :
    ‖σ (calgXi β k)‖ ≤ (∑ j, ‖σ (dualB β j)‖) * ‖k‖ := by
  unfold calgXi
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (calg_abs_le_norm k j) (norm_nonneg _)

/-- Paper: c:trace-dual. Quantitative trace-dual bounds: for every embedding `σ` and every
integral row `k`, `|ξ(k)^σ| ≤ C|k|`, and `|ξ(k)^σ| ≥ c|k|^{1−d}` when `k ≠ 0`. -/
theorem calg_trace_dual :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (k : Fin (dimP β) → ℤ) (σ : Emb β),
      ‖σ (calgXi β k)‖ ≤ C * ‖k‖ ∧
        (k ≠ 0 → c ≤ ‖σ (calgXi β k)‖ * ‖k‖ ^ (dimP β - 1)) := by
  obtain ⟨L, hL, hLint⟩ := calg_exists_dual_denom (β := β)
  set C : ℝ := ∑ τ : Emb β, ∑ j, ‖τ (dualB β j)‖ + 1 with hCdef
  have hC : 0 < C := by positivity
  have hCσ : ∀ σ : Emb β, ∑ j, ‖σ (dualB β j)‖ ≤ C := fun σ => by
    have := Finset.single_le_sum (f := fun τ : Emb β => ∑ j, ‖τ (dualB β j)‖)
      (fun τ _ => by positivity) (Finset.mem_univ σ)
    linarith
  have hup : ∀ (k : Fin (dimP β) → ℤ) (σ : Emb β), ‖σ (calgXi β k)‖ ≤ C * ‖k‖ := fun k σ =>
    (calg_norm_emb_calgXi_le k σ).trans (mul_le_mul_of_nonneg_right (hCσ σ) (norm_nonneg _))
  have hLpos : (0 : ℝ) < |(L : ℝ)| := by
    rw [abs_pos]; exact_mod_cast hL
  refine ⟨1 / (|(L : ℝ)| * (|(L : ℝ)| * C) ^ (dimP β - 1)), C, by positivity, hC,
    fun k σ => ⟨hup k σ, fun hk => ?_⟩⟩
  set x : Fld β := (L : Fld β) * calgXi β k
  have hxint : IsIntegral ℤ x := by
    have : x = ∑ j, (k j : Fld β) * ((L : Fld β) * dualB β j) := by
      simp only [x, calgXi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this]
    exact IsIntegral.sum _ fun j _ => IsIntegral.mul (calg_isIntegral_intCast _) (hLint j)
  have hx0 : x ≠ 0 := mul_ne_zero (by exact_mod_cast hL) (calgXi_ne_zero hk)
  have hnorm : ∀ τ : Emb β, ‖τ x‖ = |(L : ℝ)| * ‖τ (calgXi β k)‖ := fun τ => by
    simp only [x, map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  have hb : ∀ τ : Emb β, ‖τ x‖ ≤ |(L : ℝ)| * C * ‖k‖ := fun τ => by
    rw [hnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hup k τ) (abs_nonneg _)
  have h1 := calg_norm_lower hxint hx0 σ hb
  rw [hnorm, mul_pow] at h1
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ |(L : ℝ)| * ‖σ (calgXi β k)‖ * ((|(L : ℝ)| * C) ^ (dimP β - 1) *
      ‖k‖ ^ (dimP β - 1)) := h1
    _ = ‖σ (calgXi β k)‖ * ‖k‖ ^ (dimP β - 1) *
        (|(L : ℝ)| * (|(L : ℝ)| * C) ^ (dimP β - 1)) := by ring

/-- Paper: c:trace-dual, physical embedding: `c|k|^{1−d} ≤ |ξ(k)| ≤ C|k|` for the real
trace-dual frequency `Pisot.xiF β k` (`k ≠ 0` for the lower bound). -/
theorem calg_trace_dual_real :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : Fin (dimP β) → ℤ,
      |xiF β k| ≤ C * ‖k‖ ∧ (k ≠ 0 → c ≤ |xiF β k| * ‖k‖ ^ (dimP β - 1)) := by
  obtain ⟨c, C, hc, hC, h⟩ := calg_trace_dual (β := β)
  have he : ∀ k : Fin (dimP β) → ℤ, ‖realEmb β (calgXi β k)‖ = |xiF β k| := fun k => by
    rw [realEmb_apply, coe_calgXi, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨c, C, hc, hC, fun k => ?_⟩
  rw [← he]
  exact h k (realEmb β)

/-! ### The Liouville bound for `α = (β, …, β^{d−1})` -/

theorem calg_norm_emb_gen_le (σ : Emb β) :
    ‖σ (gen β)‖ ≤ ∑ τ : Emb β, ‖τ (gen β)‖ + 1 := by
  have := Finset.single_le_sum (f := fun τ : Emb β => ‖τ (gen β)‖)
    (fun τ _ => norm_nonneg _) (Finset.mem_univ σ)
  linarith

/-- Paper: c:row-independence (first sentence of its proof) and Table c:row-parameter-table,
Pisot row: for `α = (β, …, β^{d−1})` and a nonzero integral row `k` of length `d − 1`,
`‖k·α‖_𝕋 ≫ |k|^{1−d}`. -/
theorem calg_liouville :
    ∃ c : ℝ, 0 < c ∧ ∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 →
      c ≤ distZ (∑ i, (k i : ℝ) * β ^ ((i : ℕ) + 1)) * ‖k‖ ^ (dimP β - 1) := by
  set M : ℝ := ∑ τ : Emb β, ‖τ (gen β)‖ + 1 with hMdef
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ τ : Emb β, ‖τ (gen β)‖ := by positivity
    linarith
  set C1 : ℝ := 2 * (dimP β) * M ^ dimP β + 1 with hC1
  have hC1pos : 0 < C1 := by positivity
  refine ⟨1 / C1 ^ (dimP β - 1), by positivity, fun k hk => ?_⟩
  have hk1 := calg_one_le_norm hk
  set s : ℝ := ∑ i, (k i : ℝ) * β ^ ((i : ℕ) + 1) with hs
  set n : ℤ := round s with hn
  set x : Fld β := ∑ i, (k i : Fld β) * gen β ^ ((i : ℕ) + 1) - (n : Fld β) with hx
  have hcoe : ((x : Fld β) : ℝ) = s - n := by
    simp only [x, s]
    push_cast
    rfl
  -- integrality
  have hxint : IsIntegral ℤ x := by
    refine IsIntegral.sub (IsIntegral.sum _ fun i _ => IsIntegral.mul ?_ ?_) ?_
    · exact calg_isIntegral_intCast _
    · exact (isIntegral_gen (β := β)).pow _
    · exact calg_isIntegral_intCast _
  -- nonvanishing: a nonzero integer polynomial of degree `< d` cannot vanish at `β`
  have hx0 : x ≠ 0 := by
    intro h0
    set p : ℚ[X] := ∑ i, C ((k i : ℚ)) * X ^ ((i : ℕ) + 1) - C (n : ℚ) with hp
    have hpe : aeval (gen β) p = x := by
      simp only [p, x, map_sub, map_sum, map_mul, aeval_X, map_pow, map_intCast]
    have hdeg : p.natDegree ≤ dimP β - 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X_pow]
      have := i.2
      omega
    have hp0 : p = 0 := by
      by_contra hne
      have h1 := natDegree_le_natDegree
        (minpoly.degree_le_of_ne_zero (A := ℚ) (x := gen β) hne (by rw [hpe, h0]))
      rw [calg_minpoly_rat, (minpoly.monic hβ.out).natDegree_map, ← dimP_eq] at h1
      have hd : 0 < dimP β := by
        rw [dimP_eq]; exact minpoly.natDegree_pos hβ.out
      omega
    apply hk
    funext i
    have hc := congrArg (fun q : ℚ[X] => q.coeff ((i : ℕ) + 1)) hp0
    simp only [p, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C, coeff_zero] at hc
    rw [Finset.sum_eq_single i (fun j _ hji => by
      have : (i : ℕ) + 1 ≠ (j : ℕ) + 1 := fun h => hji (Fin.ext (by omega))
      rw [ite_eq_right_iff]
      exact fun h => absurd h this) (by simp)] at hc
    simpa using hc
  -- conjugate bounds
  have hsum : ∀ τ : Emb β, ‖∑ i, (k i : ℂ) * τ (gen β) ^ ((i : ℕ) + 1)‖ ≤
      (dimP β) * M ^ dimP β * ‖k‖ := fun τ => by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i : Fin (dimP β - 1), ‖(k i : ℂ) * τ (gen β) ^ ((i : ℕ) + 1)‖ ≤
        M ^ dimP β * ‖k‖ := fun i => by
      rw [norm_mul, norm_pow, Complex.norm_intCast, mul_comm]
      have h1 : ‖τ (gen β)‖ ^ ((i : ℕ) + 1) ≤ M ^ dimP β := by
        calc ‖τ (gen β)‖ ^ ((i : ℕ) + 1) ≤ M ^ ((i : ℕ) + 1) :=
              pow_le_pow_left₀ (norm_nonneg _) (calg_norm_emb_gen_le τ) _
          _ ≤ M ^ dimP β := pow_le_pow_right₀ hM1 (by have := i.2; omega)
      exact mul_le_mul h1 (calg_abs_le_norm k i) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((dimP β - 1 : ℕ) : ℝ) ≤ dimP β := by exact_mod_cast Nat.sub_le _ _
    have h0 : 0 ≤ M ^ dimP β * ‖k‖ := by positivity
    nlinarith
  have hsr : |s| ≤ (dimP β) * M ^ dimP β * ‖k‖ := by
    have := hsum (realEmb β)
    simp only [realEmb_apply, coe_gen] at this
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    convert this using 2
    simp only [s]
    push_cast
    rfl
  have hnb : |(n : ℝ)| ≤ (dimP β) * M ^ dimP β * ‖k‖ + ‖k‖ := by
    have h1 : |s - n| ≤ 1 / 2 := by
      rw [hn]; exact abs_sub_round s
    have : |(n : ℝ)| ≤ |s| + |s - n| := by
      calc |(n : ℝ)| = |s - (s - n)| := by ring_nf
        _ ≤ |s| + |s - n| := abs_sub _ _
    linarith
  have hb : ∀ τ : Emb β, ‖τ x‖ ≤ C1 * ‖k‖ := fun τ => by
    have : τ x = ∑ i, (k i : ℂ) * τ (gen β) ^ ((i : ℕ) + 1) - (n : ℂ) := by
      simp only [x, map_sub, map_sum, map_mul, map_intCast, map_pow]
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_intCast]
    have := hsum τ
    simp only [C1]
    nlinarith
  have h1 := calg_norm_lower hxint hx0 (realEmb β) hb
  rw [realEmb_apply, hcoe, Complex.norm_real, Real.norm_eq_abs, mul_pow] at h1
  have hd : distZ s = |s - n| := rfl
  rw [hd, div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ |s - n| * (C1 ^ (dimP β - 1) * ‖k‖ ^ (dimP β - 1)) := h1
    _ = |s - n| * ‖k‖ ^ (dimP β - 1) * C1 ^ (dimP β - 1) := by ring

end GelfondSarnak.PisotNumeration
