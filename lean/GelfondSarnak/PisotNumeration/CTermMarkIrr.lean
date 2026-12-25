import GelfondSarnak.PisotNumeration.CTermMarkA2
import GelfondSarnak.PisotNumeration.CAlgNorm

/-!
# The trial frequencies are irrational

Paper, Lemma `c:marker-failure` (2), proof.  At fixed `w` the `Λ`-weighted failure count
needs the nonzero trial modes to be `o(X)`; this uses that the leading coefficient
`α = a_s λ_F/c ∈ ℚ(β)` of the phase is irrational, with a Liouville bound
`|α − a/q| ≥ γ q^{−d}`.

* `cterm_liouville`: Liouville's inequality in `ℚ(β)`, via the algebraic norm.
* `cterm_irrational`: if `α = r ∈ ℚ`, apply an embedding `τ ≠ id` (`|τβ| < 1`): at `τ` the
  highest nonzero trial level dominates, so `|τα| ≥ κ_τ > 0`, while `|α| ≪ β^{−h₀}`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Liouville's inequality in `ℚ(β)`. -/
theorem cterm_liouville (x : Fld β) (hx : ∀ r : ℚ, (x : ℝ) ≠ r) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (num : ℤ) (q : ℕ), 1 ≤ q →
      γ / (q : ℝ) ^ dimP β ≤ |(x : ℝ) - num / q| := by
  obtain ⟨D, hD, hint⟩ := exists_integral_multiple x
  set Mx : ℝ := ∑ τ : Emb β, ‖τ x‖ + |(x : ℝ)| + 1 with hMx
  have hMx1 : 1 ≤ Mx := by
    have : 0 ≤ ∑ τ : Emb β, ‖τ x‖ := by positivity
    have := abs_nonneg (x : ℝ)
    linarith
  have hD1 : (1 : ℝ) ≤ |(D : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hD
  have hd1 : 1 ≤ dimP β := by
    rw [← card_emb]; exact Fintype.card_pos_iff.2 ⟨realEmb β⟩
  set γ : ℝ := min 1 (1 / (|(D : ℝ)| ^ dimP β * Mx ^ (dimP β - 1))) with hγ
  have hγ0 : 0 < γ := lt_min one_pos (by positivity)
  refine ⟨γ, hγ0, fun num q hq => ?_⟩
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hqd : (1 : ℝ) ≤ (q : ℝ) ^ dimP β := one_le_pow₀ hqr
  by_cases hfar : 1 ≤ |(x : ℝ) - num / q|
  · calc γ / (q : ℝ) ^ dimP β ≤ γ := div_le_self hγ0.le hqd
      _ ≤ 1 := min_le_left _ _
      _ ≤ _ := hfar
  push Not at hfar
  -- the algebraic integer `y = D(qx − num)`
  set y : Fld β := (D : Fld β) * ((q : Fld β) * x - (num : Fld β)) with hy
  have hyint : IsIntegral ℤ y := by
    have : y = (q : Fld β) * ((D : Fld β) * x) - ((D * num : ℤ) : Fld β) := by
      rw [hy]; push_cast; ring
    rw [this]
    refine IsIntegral.sub (IsIntegral.mul ?_ hint) (calg_isIntegral_intCast _)
    exact_mod_cast calg_isIntegral_intCast (q : ℤ)
  have hyreal : ((y : Fld β) : ℝ) = D * (q * ((x : ℝ) - num / q)) := by
    rw [hy]
    push_cast
    field_simp
  have hy0 : y ≠ 0 := by
    intro h
    have h1 : ((y : Fld β) : ℝ) = 0 := by rw [h]; rfl
    rw [hyreal] at h1
    have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    have : (x : ℝ) - num / q = 0 := by
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hD0
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 hq0.ne'
        · exact h3
    apply hx ((num : ℚ) / q)
    push_cast
    linarith
  -- the conjugates
  have hnum : |(num : ℝ)| ≤ q * (|(x : ℝ)| + 1) := by
    have h1 : |(num : ℝ) / q| ≤ |(x : ℝ)| + 1 := by
      have := abs_sub_abs_le_abs_sub ((num : ℝ) / q) (x : ℝ)
      rw [abs_sub_comm] at this
      linarith
    rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0] at h1
    linarith
  have hconj : ∀ τ : Emb β, ‖τ y‖ ≤ |(D : ℝ)| * q * Mx := by
    intro τ
    rw [hy, map_mul, map_sub, map_mul, map_intCast, map_natCast, map_intCast, norm_mul]
    have h1 : ‖((q : ℂ) * τ x - (num : ℂ))‖ ≤ q * ‖τ x‖ + q * (|(x : ℝ)| + 1) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast]
      linarith
    have h2 : ‖τ x‖ ≤ ∑ σ : Emb β, ‖σ x‖ :=
      single_le_sum (f := fun σ : Emb β => ‖σ x‖) (fun _ _ => norm_nonneg _) (mem_univ τ)
    rw [Complex.norm_intCast]
    calc |(D : ℝ)| * ‖((q : ℂ) * τ x - (num : ℂ))‖ ≤
        |(D : ℝ)| * (q * ‖τ x‖ + q * (|(x : ℝ)| + 1)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |(D : ℝ)| * q * Mx := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [hMx]
          nlinarith
  have hlow := calg_norm_lower hyint hy0 (realEmb β) hconj
  rw [realEmb_apply, Complex.norm_real, Real.norm_eq_abs, hyreal, abs_mul, abs_mul,
    abs_of_pos hq0] at hlow
  -- conclude
  set δ := |(x : ℝ) - num / q| with hδ
  have hU : (|(D : ℝ)| * q * Mx) ^ (dimP β - 1) =
      |(D : ℝ)| ^ (dimP β - 1) * (q : ℝ) ^ (dimP β - 1) * Mx ^ (dimP β - 1) := by
    rw [mul_pow, mul_pow]
  rw [hU] at hlow
  have hpowD : |(D : ℝ)| ^ dimP β = |(D : ℝ)| * |(D : ℝ)| ^ (dimP β - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd1]
  have hpowq : (q : ℝ) ^ dimP β = q * (q : ℝ) ^ (dimP β - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd1]
  have hK : 0 < |(D : ℝ)| ^ dimP β * Mx ^ (dimP β - 1) := by positivity
  calc γ / (q : ℝ) ^ dimP β ≤ 1 / (|(D : ℝ)| ^ dimP β * Mx ^ (dimP β - 1)) / (q : ℝ) ^ dimP β :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ δ := by
        rw [div_div, div_le_iff₀ (by positivity)]
        rw [hpowD, hpowq]
        nlinarith [hlow]

/-- The coercion of the trial element. -/
def ctermLamF (β : ℝ) [Fact (IsIntegral ℤ β)] (cF : Fld β) (lc : ℚ) {T : ℕ} (h : Fin T → ℕ)
    (F : Fin T → Fin (dimP β) → ℤ) : Fld β :=
  (lc : Fld β) / cF * ∑ i, calgXi β (F i) * (gen β ^ h i)⁻¹

theorem cterm_lamF_coe (cF : Fld β) (lc : ℚ) {T : ℕ} (h : Fin T → ℕ)
    (F : Fin T → Fin (dimP β) → ℤ) :
    ((ctermLamF β cF lc h F : Fld β) : ℝ) = (lc : ℝ) / (cF : ℝ) * ctermLam β h F := by
  unfold ctermLamF ctermLam
  rw [IntermediateField.coe_mul, IntermediateField.coe_div, IntermediateField.coe_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_pow, coe_gen,
    coe_calgXi, div_eq_mul_inv]

theorem cterm_emb_lamF (ψ : Emb β) (cF : Fld β) (lc : ℚ) {T : ℕ} (h : Fin T → ℕ)
    (F : Fin T → Fin (dimP β) → ℤ) :
    ψ (ctermLamF β cF lc h F) =
      ψ ((lc : Fld β) / cF) * ∑ i, ψ (calgXi β (F i)) * ((ψ (gen β)) ^ h i)⁻¹ := by
  unfold ctermLamF
  rw [map_mul, map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_inv₀, map_pow]

/-- Bounds for the conjugates `τ(ξ(F))` of the frequency vectors. -/
theorem cterm_emb_xi_bounds (ψ : Emb β) (m : ℕ) : ∃ κ Mτ : ℝ, 0 < κ ∧ 0 ≤ Mτ ∧
    ∀ F : Fin (dimP β) → ℤ, (∀ j, |F j| ≤ m) →
      ‖ψ (calgXi β F)‖ ≤ Mτ ∧ (F ≠ 0 → κ ≤ ‖ψ (calgXi β F)‖) := by
  set A : Set (Fin (dimP β) → ℤ) := Set.pi Set.univ fun _ => Set.Icc (-(m : ℤ)) m with hA
  have hAf : A.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  obtain ⟨κ, hκ, -, hκle⟩ := exists_pos_le_of_finite (hAf.image fun F => ‖ψ (calgXi β F)‖)
  refine ⟨κ, m * ∑ j, ‖ψ (dualB β j)‖, hκ, by positivity, fun F hF => ⟨?_, fun hF0 => ?_⟩⟩
  · unfold calgXi
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
    have : |(F j : ℝ)| ≤ m := by exact_mod_cast hF j
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  · refine hκle _ ⟨F, ?_, rfl⟩ (norm_pos_iff.2 ?_)
    · intro j _; exact abs_le.1 (hF j)
    · exact (map_ne_zero ψ).2 (calgXi_ne_zero hF0)

/-- The reversed geometric form of the conjugate frequency sum. -/
theorem cterm_rev_sum (z : ℂ) (hz : z ≠ 0) (h0 G T : ℕ) (a : Fin T → ℂ) :
    ∑ i : Fin T, a i * (z ^ (h0 + G * (i : ℕ)))⁻¹ =
      (z ^ (h0 + G * (T - 1)))⁻¹ * ∑ j ∈ range T,
        (if hj : j < T then a ⟨T - 1 - j, by omega⟩ else 0) * (z ^ G) ^ j := by
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => (z ^ (h0 + G * (T - 1)))⁻¹ *
    ((if hj : j < T then a ⟨T - 1 - j, by omega⟩ else 0) * (z ^ G) ^ j)) T]
  rw [← (Equiv.sum_comp Fin.revPerm (fun i : Fin T => a i * (z ^ (h0 + G * (i : ℕ)))⁻¹))]
  refine sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]
  have hrev : Fin.revPerm i = ⟨T - 1 - i, by omega⟩ := by
    ext; simp [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [hrev]
  have he : h0 + G * (T - 1) = (h0 + G * (T - 1 - i)) + G * i := by
    rw [add_assoc, ← mul_add]; congr 2; omega
  have hzG : z ^ G ≠ 0 := pow_ne_zero _ hz
  have hzi : (z ^ G) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hzG
  have hz1 : z ^ (h0 + G * (T - 1 - i)) ≠ 0 := pow_ne_zero _ hz
  have hpow : z ^ (h0 + G * (T - 1)) = z ^ (h0 + G * (T - 1 - i)) * (z ^ G) ^ (i : ℕ) := by
    rw [he, pow_add z (h0 + G * (T - 1 - i)) (G * i), pow_mul]
  rw [hpow, mul_inv]
  field_simp

/-- Paper: c:marker-failure (2), proof. For `G ≥ G₁`, `h₀ ≥ h₁` and a nonzero frequency
family, the leading coefficient `a_s λ_F/c ∈ ℚ(β)` of the trial phase is irrational. -/
theorem cterm_irrational (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β) (cF : Fld β)
    (hc : 0 < (cF : ℝ)) (lc : ℚ) (hlc : lc ≠ 0) (m : ℕ) :
    ∃ G1 h1 : ℕ, ∀ G, G1 ≤ G → ∀ h0, h1 ≤ h0 → ∀ (T : ℕ) (F : Fin T → Fin (dimP β) → ℤ),
      (∀ i k, |F i k| ≤ m) → F ≠ 0 → ∀ r : ℚ,
        ((ctermLamF β cF lc (ctermLev h0 G) F : Fld β) : ℝ) ≠ r := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨G0, μ, Mx, hG0, hμ, hMx, hlam⟩ := cterm_lam_bounds (β := β) hβ m
  have hcard : 1 < Fintype.card (Emb β) := by rw [card_emb]; have := two_le_dimP hint; omega
  obtain ⟨ψ, hψ⟩ := Fintype.exists_ne_of_one_lt_card hcard (realEmb β)
  have hgen0 : gen β ≠ 0 := by
    intro h
    have : ((gen β : Fld β) : ℝ) = 0 := by rw [h]; rfl
    rw [coe_gen] at this; linarith
  have hz0 : ψ (gen β) ≠ 0 := (map_ne_zero ψ).2 hgen0
  have ht0 : 0 < ‖ψ (gen β)‖ := norm_pos_iff.2 hz0
  have ht1 : ‖ψ (gen β)‖ < 1 := norm_emb_gen_lt_one hP ψ hψ
  obtain ⟨κ, Mτ, hκ, hMτ, hb⟩ := cterm_emb_xi_bounds ψ m
  obtain ⟨Gτ, hGτ⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < min (1 / 2) (κ / (4 * Mτ + 1)) from lt_min (by norm_num) (by positivity)) ht1
  have hcF0 : cF ≠ 0 := by
    intro h; rw [h] at hc; exact lt_irrefl _ hc
  have hlcF : ψ ((lc : Fld β) / cF) ≠ 0 :=
    (map_ne_zero ψ).2 (div_ne_zero (by exact_mod_cast hlc) hcF0)
  have hK0 : 0 < ‖ψ ((lc : Fld β) / cF)‖ * (κ / 2) := by
    have := norm_pos_iff.2 hlcF; positivity
  obtain ⟨h1, hh1⟩ := pow_unbounded_of_one_lt
    (|(lc : ℝ)| / (cF : ℝ) * (2 * Mx) / (‖ψ ((lc : Fld β) / cF)‖ * (κ / 2))) hβ
  refine ⟨max G0 Gτ, h1, fun G hG h0 hh0 T F hF hF0 r hr => ?_⟩
  have hGG0 : G0 ≤ G := le_of_max_le_left hG
  have hGGτ : Gτ ≤ G := le_of_max_le_right hG
  -- the real side is small
  obtain ⟨-, hup⟩ := hlam G hGG0 h0 T F hF hF0
  have hreal : |(r : ℝ)| < ‖ψ ((lc : Fld β) / cF)‖ * (κ / 2) := by
    rw [← hr, cterm_lamF_coe, abs_mul, abs_div, abs_of_pos hc]
    have hβh : β ^ h1 ≤ β ^ h0 := pow_le_pow_right₀ hβ.le hh0
    have hpos : 0 < β ^ h0 := pow_pos hβ0 h0
    calc |(lc : ℝ)| / (cF : ℝ) * |ctermLam β (ctermLev h0 G) F| ≤
        |(lc : ℝ)| / (cF : ℝ) * (2 * Mx * (β ^ h0)⁻¹) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
      _ = |(lc : ℝ)| / (cF : ℝ) * (2 * Mx) / β ^ h0 := by ring
      _ < ‖ψ ((lc : Fld β) / cF)‖ * (κ / 2) := by
          rw [div_lt_iff₀ hpos]
          rw [div_lt_iff₀ hK0] at hh1
          nlinarith
  -- the element is rational, so all its conjugates equal `r`
  have hx : ctermLamF β cF lc (ctermLev h0 G) F = algebraMap ℚ (Fld β) r := by
    apply Subtype.ext
    rw [hr]
    simp
  have hψx : ‖ψ (ctermLamF β cF lc (ctermLev h0 G) F)‖ = |(r : ℝ)| := by
    rw [hx, AlgHom.commutes]
    rw [show (algebraMap ℚ ℂ r) = (((r : ℝ)) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs]
  -- the conjugate side is large
  rw [cterm_emb_lamF] at hψx
  set z := ψ (gen β) with hz
  set a : Fin T → ℂ := fun i => ψ (calgXi β (F i)) with ha
  have hsum := cterm_rev_sum z hz0 h0 G T a
  simp only [ctermLev] at hψx
  rw [show (∑ i : Fin T, ψ (calgXi β (F i)) * (z ^ (h0 + G * (i : ℕ)))⁻¹) =
    ∑ i : Fin T, a i * (z ^ (h0 + G * (i : ℕ)))⁻¹ from rfl, hsum] at hψx
  set a' : ℕ → ℂ := fun j => if hj : j < T then a ⟨T - 1 - j, by omega⟩ else 0 with ha'
  set ρ : ℂ := z ^ G with hρ
  have hρn : ‖ρ‖ = ‖z‖ ^ G := by rw [hρ, norm_pow]
  have hρle : ‖ρ‖ < min (1 / 2) (κ / (4 * Mτ + 1)) := by
    rw [hρn]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one ht0.le ht1.le hGGτ) hGτ
  have hρ2 : ‖ρ‖ ≤ 1 / 2 := (lt_of_lt_of_le hρle (min_le_left _ _)).le
  have hρκ : ‖ρ‖ ≤ κ / (4 * Mτ + 1) := (lt_of_lt_of_le hρle (min_le_right _ _)).le
  have hρ1 : ‖ρ‖ < 1 := by linarith
  have hdom : Mτ * ‖ρ‖ / (1 - ‖ρ‖) ≤ κ / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : ‖ρ‖ * (4 * Mτ + 1) ≤ κ := by rwa [le_div_iff₀ (by positivity)] at hρκ
    have h0 := norm_nonneg ρ
    nlinarith
  have haM : ∀ j, ‖a' j‖ ≤ Mτ := by
    intro j
    simp only [ha']
    split_ifs with hj
    · exact (hb _ (fun k => hF _ k)).1
    · simpa using hMτ
  have hex : ∃ j, j < T ∧ a' j ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, F i ≠ 0 := by
      by_contra h; push Not at h; exact hF0 (funext h)
    refine ⟨T - 1 - i, by omega, ?_⟩
    simp only [ha', dif_pos (show T - 1 - (i : ℕ) < T by omega)]
    have : (⟨T - 1 - (T - 1 - (i : ℕ)), by omega⟩ : Fin T) = i := by ext; simp; omega
    rw [this]
    exact (map_ne_zero ψ).2 (calgXi_ne_zero hi)
  classical
  set j0 := Nat.find hex with hj0
  have hj0T : j0 < T := (Nat.find_spec hex).1
  have haj0 : a' j0 ≠ 0 := (Nat.find_spec hex).2
  have hzj : ∀ j < j0, a' j = 0 := by
    intro j hj
    have := Nat.find_min hex hj
    push Not at this
    exact this (hj.trans hj0T)
  have hκj0 : κ ≤ ‖a' j0‖ := by
    simp only [ha', dif_pos hj0T] at haj0 ⊢
    refine (hb _ (fun k => hF _ k)).2 ?_
    intro h
    apply haj0
    have h' : F ⟨T - 1 - j0, by omega⟩ = 0 := h
    have h0 : calgXi β 0 = 0 := by simp [calgXi]
    simp only [ha, h', h0, map_zero]
  have hlow := cterm_geom_lower a' T ρ hρ1 hdom haM hj0T hκj0 hzj
  -- `‖∑‖ ≥ κ/2 · t^{G j₀} ≥ κ/2 · t^{G(T−1)}`, hence `‖S‖ ≥ κ/2`
  have ht' : ‖z‖ ^ (G * (T - 1)) ≤ ‖ρ‖ ^ j0 := by
    rw [hρn, ← pow_mul]
    exact pow_le_pow_of_le_one ht0.le ht1.le (Nat.mul_le_mul_left G (by omega))
  have hS : κ / 2 ≤ ‖(z ^ (h0 + G * (T - 1)))⁻¹ * ∑ j ∈ range T, a' j * ρ ^ j‖ := by
    have hp1 : ‖z‖ ^ h0 ≤ 1 := pow_le_one₀ ht0.le ht1.le
    rw [norm_mul, norm_inv, norm_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos ht0 _), pow_add]
    calc κ / 2 * (‖z‖ ^ h0 * ‖z‖ ^ (G * (T - 1))) ≤ κ / 2 * (1 * ‖z‖ ^ (G * (T - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp1 (by positivity))
            (by positivity)
      _ ≤ κ / 2 * ‖ρ‖ ^ j0 := by rw [one_mul]; exact mul_le_mul_of_nonneg_left ht' (by positivity)
      _ ≤ _ := hlow
  rw [norm_mul] at hψx
  have := mul_le_mul_of_nonneg_left hS (norm_nonneg (ψ ((lc : Fld β) / cF)))
  linarith

end GelfondSarnak.PisotNumeration
