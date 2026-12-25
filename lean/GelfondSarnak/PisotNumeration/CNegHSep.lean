import GelfondSarnak.PisotNumeration.CNegHField
import GelfondSarnak.PisotNumeration.CNegTSep

/-!
# Case (B), part 2 of `c:pisot-separation`: the two applications of `c:small-coefficients`

Paper, proof of `c:pisot-separation` (2) in case (B). If the mixed row
`k w_{-j} + ℓ w_{R}` vanishes, then `β^j ξ(k) + β^{-R} ξ(ℓ) = q ∈ ℚ`
(`cnegT_mixed_row_eq_zero_iff`), and comparing two embeddings gives a vanishing-type identity
for a sum of two terms `a₀ u₀ + a₁ u₁` in the field `K` of all conjugates, to which
Lemma `c:small-coefficients` (`CSmallCoefficientsSum`, `r = 2`) applies:

* `cnegH_core_three` (`d ≥ 3`, two nonphysical embeddings `σ₂ ≠ σ₃`):
  `ξ(ℓ)^{σ₂} β_{σ₂}^{-R} − ξ(ℓ)^{σ₃} β_{σ₃}^{-R} = ξ(k)^{σ₃} β_{σ₃}^j − ξ(k)^{σ₂} β_{σ₂}^j`;
  the units are `u_i = β_{σ_i}^{-R}` with `H = R`;
* `cnegH_core_two` (`d = 2`, `N_β > 1`, the physical and the nonphysical embedding):
  `ξ(ℓ)' β'^{-R} − ξ(k) β^j = ξ(ℓ) β^{-R} − ξ(k)' β'^j`; the units are `β'^{-R}` and `β^j`
  with `H = R + j`, the height of their ratio being bounded below through the norm.

The output is the lower bound `e^{-δH} |a_i u_i| ≤ |a₀ u₀ + a₁ u₁|` with an explicit `δ`;
the size estimates at the scale `(ε, N)` are in `CNegHMain.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot NumberField

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cnegH_calgXi_neg (k : Fin (dimP β) → ℤ) : calgXi β (-k) = -calgXi β k := by
  simp only [calgXi, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

/-- Two distinct nonphysical embeddings when `d ≥ 3`. -/
theorem cnegH_two_nonphys (hd3 : 3 ≤ dimP β) :
    ∃ σ₂ σ₃ : Emb β, σ₂ ≠ realEmb β ∧ σ₃ ≠ realEmb β ∧ σ₂ ≠ σ₃ := by
  classical
  obtain ⟨σ₂, h2⟩ := csep_exists_nonphys (β := β) (by omega)
  have hcard : 0 < ((Finset.univ.erase (realEmb β)).erase σ₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h2, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_emb]
    omega
  obtain ⟨σ₃, h3⟩ := Finset.card_pos.1 hcard
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at h3
  exact ⟨σ₂, σ₃, h2, h3.2, Ne.symm h3.1⟩

/-- Applying an embedding to the rationality relation of a zero mixed row. -/
theorem cnegH_emb_rel {j R : ℕ} {k ℓ : Fin (dimP β) → ℤ} {q : ℚ}
    (hq : gen β ^ j * calgXi β k + (gen β)⁻¹ ^ R * calgXi β ℓ = algebraMap ℚ (Fld β) q)
    (σ : Emb β) :
    σ ((gen β)⁻¹ ^ R * calgXi β ℓ) = (q : ℂ) - σ (gen β ^ j * calgXi β k) := by
  have h := congrArg σ hq
  rw [map_add, AlgHom.commutes] at h
  rw [eq_sub_iff_add_eq, add_comm, h]
  simp

theorem cnegH_height_xi_neg_le {L : ℤ} (hL : L ≠ 0)
    (hLint : ∀ k : Fin (dimP β) → ℤ, IsIntegral ℤ ((L : Fld β) * calgXi β k)) (σ : Emb β)
    (k : Fin (dimP β) → ℤ) {B : ℝ} (hB : 1 ≤ B) (hb : ∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ B) :
    absLogHeight₁ (cnegHι σ (calgXi β (-k))) ≤ 2 * Real.log |(L : ℝ)| + Real.log B :=
  cnegH_height_xi_le hL hLint σ (-k) hB fun ψ => by
    rw [cnegH_calgXi_neg, map_neg, norm_neg]; exact hb ψ

theorem cnegH_ι_ne_zero (σ : Emb β) {k : Fin (dimP β) → ℤ} (hk : k ≠ 0) :
    cnegHι σ (calgXi β k) ≠ 0 :=
  (map_ne_zero_iff _ (cnegHι_injective σ)).2 (calgXi_ne_zero hk)

/-- Paper: c:pisot-separation (2), case (B), `d ≥ 3`: the application of
c:small-coefficients to two nonphysical embeddings (`δ = ν log β / 2`, `H = R`). -/
theorem cnegH_core_three (hS : CSmallCoefficientsSum) (hP : IsPisot β) (hd3 : 3 ≤ dimP β)
    {L : ℤ} (hL : L ≠ 0)
    (hLint : ∀ k : Fin (dimP β) → ℤ, IsIntegral ℤ ((L : Fld β) * calgXi β k)) :
    ∃ σ₂ σ₃ : Emb β, σ₂ ≠ realEmb β ∧ σ₃ ≠ realEmb β ∧ ∃ η H₀ : ℝ, 0 < η ∧
      ∀ (R j : ℕ) (k ℓ : Fin (dimP β) → ℤ) (q : ℚ) (B : ℝ), H₀ ≤ R → ℓ ≠ 0 → 1 ≤ B →
        (∀ ψ : Emb β, ‖ψ (calgXi β ℓ)‖ ≤ B) →
        2 * Real.log |(L : ℝ)| + Real.log B ≤ η * R →
        gen β ^ j * calgXi β k + (gen β)⁻¹ ^ R * calgXi β ℓ = algebraMap ℚ (Fld β) q →
        Real.exp (-(csampNu β * Real.log β / 2 * R)) *
            (‖σ₂ (calgXi β ℓ)‖ * ‖σ₂ (gen β)‖⁻¹ ^ R) ≤
          ‖σ₃ (gen β) ^ j * σ₃ (calgXi β k) - σ₂ (gen β) ^ j * σ₂ (calgXi β k)‖ := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : β ≠ 0 := by linarith
  have hd : 2 ≤ dimP β := by omega
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  obtain ⟨σ₂, σ₃, h2, h3, h23⟩ := cnegH_two_nonphys hd3
  have hn : (0 : ℝ) < Module.finrank ℚ (cnegHK β) := by exact_mod_cast Module.finrank_pos
  obtain ⟨η, H₀, hη, hsm⟩ := cnegH_small_two (c₀ := Real.log β / Module.finrank ℚ (cnegHK β))
    (C₀ := Real.log β) (δ := csampNu β * Real.log β / 2) hS hβ0 (by positivity) hlb
    (by have := csep_nu_pos hP hd; positivity)
  refine ⟨σ₂, σ₃, h2, h3, η, H₀, hη, fun R j k ℓ q B hH hℓ hB hb hηB hq => ?_⟩
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hratio : ∀ {σ σ' : Emb β}, σ ≠ σ' → Real.log β / Module.finrank ℚ (cnegHK β) * R ≤
      absLogHeight₁ (cnegHι σ ((gen β)⁻¹ ^ R) / cnegHι σ' ((gen β)⁻¹ ^ R)) := fun h => by
    have := cnegH_ratio_low hP h R
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    linarith
  have key := (hsm R hH (cnegHι σ₂ ((gen β)⁻¹ ^ R)) (cnegHι σ₃ ((gen β)⁻¹ ^ R))
    (cnegHι σ₂ (calgXi β ℓ)) (cnegHι σ₃ (calgXi β (-ℓ)))
    (cnegH_sunit_inv_pow hβ0 σ₂ R) (cnegH_sunit_inv_pow hβ0 σ₃ R)
    (by rw [mul_comm]; exact cnegH_height_inv_pow_le hP σ₂ R)
    (by rw [mul_comm]; exact cnegH_height_inv_pow_le hP σ₃ R) (hratio h23)
    (cnegH_ι_ne_zero σ₂ hℓ) (cnegH_ι_ne_zero σ₃ (neg_ne_zero.2 hℓ))
    ((cnegH_height_xi_le hL hLint σ₂ ℓ hB hb).trans hηB)
    ((cnegH_height_xi_neg_le hL hLint σ₃ ℓ hB hb).trans hηB)).1
  have e0 : cnegHφ β (cnegHι σ₂ (calgXi β ℓ) * cnegHι σ₂ ((gen β)⁻¹ ^ R)) =
      σ₂ ((gen β)⁻¹ ^ R * calgXi β ℓ) := by
    rw [map_mul, cnegHφ_ι, cnegHφ_ι, ← map_mul, mul_comm]
  have e1 : cnegHφ β (cnegHι σ₃ (calgXi β (-ℓ)) * cnegHι σ₃ ((gen β)⁻¹ ^ R)) =
      -σ₃ ((gen β)⁻¹ ^ R * calgXi β ℓ) := by
    rw [map_mul, cnegHφ_ι, cnegHφ_ι, ← map_mul, cnegH_calgXi_neg, mul_comm, mul_neg, map_neg]
  have hsum : cnegHφ β (cnegHι σ₂ (calgXi β ℓ) * cnegHι σ₂ ((gen β)⁻¹ ^ R) +
      cnegHι σ₃ (calgXi β (-ℓ)) * cnegHι σ₃ ((gen β)⁻¹ ^ R)) =
      σ₃ (gen β) ^ j * σ₃ (calgXi β k) - σ₂ (gen β) ^ j * σ₂ (calgXi β k) := by
    rw [map_add, e0, e1, cnegH_emb_rel hq, cnegH_emb_rel hq, map_mul, map_mul, map_pow,
      map_pow]
    ring
  have hn0 : ‖cnegHφ β (cnegHι σ₂ (calgXi β ℓ) * cnegHι σ₂ ((gen β)⁻¹ ^ R))‖ =
      ‖σ₂ (calgXi β ℓ)‖ * ‖σ₂ (gen β)‖⁻¹ ^ R := by
    rw [e0, map_mul, map_pow, map_inv₀, norm_mul, norm_pow, norm_inv, mul_comm]
  rw [hsum, hn0] at key
  exact key

/-- Paper: c:pisot-separation (2), case (B), `d = 2`, `N_β > 1`: the application of
c:small-coefficients to the physical and the nonphysical embedding (`δ = ν log β / 4`,
`H = R + j`). -/
theorem cnegH_core_two (hS : CSmallCoefficientsSum) (hP : IsPisot β) (hd2 : dimP β = 2)
    (hN : 1 < calgNβ β) {L : ℤ} (hL : L ≠ 0)
    (hLint : ∀ k : Fin (dimP β) → ℤ, IsIntegral ℤ ((L : Fld β) * calgXi β k)) :
    ∃ σ' : Emb β, σ' ≠ realEmb β ∧ ∃ η H₀ : ℝ, 0 < η ∧
      ∀ (R j : ℕ) (k ℓ : Fin (dimP β) → ℤ) (q : ℚ) (B : ℝ), H₀ ≤ R → k ≠ 0 → ℓ ≠ 0 →
        1 ≤ B → (∀ ψ : Emb β, ‖ψ (calgXi β ℓ)‖ ≤ B) → (∀ ψ : Emb β, ‖ψ (calgXi β k)‖ ≤ B) →
        2 * Real.log |(L : ℝ)| + Real.log B ≤ η * R →
        gen β ^ j * calgXi β k + (gen β)⁻¹ ^ R * calgXi β ℓ = algebraMap ℚ (Fld β) q →
        Real.exp (-(csampNu β * Real.log β / 4 * ((R : ℝ) + j))) *
            (‖σ' (calgXi β ℓ)‖ * ‖σ' (gen β)‖⁻¹ ^ R) ≤
          ‖realEmb β ((gen β)⁻¹ ^ R * calgXi β ℓ) - σ' (gen β ^ j * calgXi β k)‖ ∧
        Real.exp (-(csampNu β * Real.log β / 4 * ((R : ℝ) + j))) *
            (‖realEmb β (calgXi β k)‖ * β ^ j) ≤
          ‖realEmb β ((gen β)⁻¹ ^ R * calgXi β ℓ) - σ' (gen β ^ j * calgXi β k)‖ := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : β ≠ 0 := by linarith
  have hd : 2 ≤ dimP β := by omega
  have hlb : 0 < Real.log β := Real.log_pos hβ1
  have hlN : 0 < Real.log (calgNβ β) := Real.log_pos (by exact_mod_cast hN)
  obtain ⟨σ', hσ'⟩ := csep_exists_nonphys (β := β) hd
  have hn : (0 : ℝ) < Module.finrank ℚ (cnegHK β) := by exact_mod_cast Module.finrank_pos
  obtain ⟨η, H₀, hη, hsm⟩ := cnegH_small_two
    (c₀ := Real.log (calgNβ β) / (2 * Module.finrank ℚ (cnegHK β)))
    (C₀ := Real.log β) (δ := csampNu β * Real.log β / 4) hS hβ0 (by positivity) hlb
    (by have := csep_nu_pos hP hd; positivity)
  refine ⟨σ', hσ', η, H₀, hη, fun R j k ℓ q B hH hk hℓ hB hbℓ hbk hηB hq => ?_⟩
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hη' : 2 * Real.log |(L : ℝ)| + Real.log B ≤ η * ((R : ℝ) + j) :=
    hηB.trans (by nlinarith)
  -- the ratio of the two units
  have hu : cnegHι σ' ((gen β)⁻¹ ^ R) / cnegHι (realEmb β) (gen β ^ j) =
      (cnegHι (realEmb β) (gen β ^ j) * cnegHι σ' (gen β ^ R))⁻¹ := by
    rw [cnegH_ι_inv_pow, mul_inv, div_eq_mul_inv, mul_comm]
  have hratio : Real.log (calgNβ β) / (2 * Module.finrank ℚ (cnegHK β)) * ((R : ℝ) + j) ≤
      absLogHeight₁ (cnegHι σ' ((gen β)⁻¹ ^ R) / cnegHι (realEmb β) (gen β ^ j)) := by
    rw [hu, cnegH_absLogHeight₁_inv]
    have := cnegH_ratio_low_two hP hd2 hσ' R j
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have key := hsm ((R : ℝ) + j) (by linarith) (cnegHι σ' ((gen β)⁻¹ ^ R))
    (cnegHι (realEmb β) (gen β ^ j)) (cnegHι σ' (calgXi β ℓ))
    (cnegHι (realEmb β) (calgXi β (-k)))
    (cnegH_sunit_inv_pow hβ0 σ' R) (cnegH_sunit_pow hβ0 (realEmb β) j)
    ((cnegH_height_inv_pow_le hP σ' R).trans (by nlinarith))
    ((cnegH_height_pow_le hP (realEmb β) j).trans (by nlinarith)) hratio
    (cnegH_ι_ne_zero σ' hℓ) (cnegH_ι_ne_zero _ (neg_ne_zero.2 hk))
    ((cnegH_height_xi_le hL hLint σ' ℓ hB hbℓ).trans hη')
    ((cnegH_height_xi_neg_le hL hLint (realEmb β) k hB hbk).trans hη')
  have e0 : cnegHφ β (cnegHι σ' (calgXi β ℓ) * cnegHι σ' ((gen β)⁻¹ ^ R)) =
      σ' ((gen β)⁻¹ ^ R * calgXi β ℓ) := by
    rw [map_mul, cnegHφ_ι, cnegHφ_ι, ← map_mul, mul_comm]
  have e1 : cnegHφ β (cnegHι (realEmb β) (calgXi β (-k)) * cnegHι (realEmb β) (gen β ^ j)) =
      -realEmb β (gen β ^ j * calgXi β k) := by
    rw [map_mul, cnegHφ_ι, cnegHφ_ι, ← map_mul, cnegH_calgXi_neg, mul_comm, mul_neg, map_neg]
  have hsum : cnegHφ β (cnegHι σ' (calgXi β ℓ) * cnegHι σ' ((gen β)⁻¹ ^ R) +
      cnegHι (realEmb β) (calgXi β (-k)) * cnegHι (realEmb β) (gen β ^ j)) =
      realEmb β ((gen β)⁻¹ ^ R * calgXi β ℓ) - σ' (gen β ^ j * calgXi β k) := by
    rw [map_add, e0, e1, cnegH_emb_rel hq σ']
    have h := congrArg (realEmb β) hq
    rw [map_add, AlgHom.commutes] at h
    rw [show (q : ℂ) = algebraMap ℚ ℂ q by simp, ← h]
    ring
  rw [hsum] at key
  refine ⟨?_, ?_⟩
  · have := key.1
    rw [e0, map_mul, map_pow, map_inv₀, norm_mul, norm_pow, norm_inv, mul_comm
      (‖σ' (gen β)‖⁻¹ ^ R)] at this
    exact this
  · have := key.2
    rw [e1, norm_neg, map_mul, map_pow, norm_mul, norm_pow, realEmb_apply β (gen β),
      coe_gen, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      mul_comm (β ^ j)] at this
    exact this

end GelfondSarnak.PisotNumeration
