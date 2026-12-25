import GelfondSarnak.PisotNumeration.CSepGood

/-!
# Lemma `c:pisot-separation`, case (P) (Paper, Section `c:pisot-lower`)

`csep_separation`: for a Pisot number `β` of degree `d ≥ 2` and `c ∈ ℚ(β)`, `c ≠ 0`, the
statement `CSepStatement β c` (`CSepStatement.lean`): for sufficiently small fixed `ε` and
large `N`, parts 1, 2 (positive heights), 3 of `c:pisot-separation`, the size `Q^2` of the
anisotropic range, and the bound `N^{10A_1}` for all tested rows.

The proof follows the paper. The fixed choices are `ε₀ = 1/(5T₀)` (`csep_exponents`), so that
`K ≥ T₀W` and `β^{−νK} ≤ Q^{−n₀}`, and `N` so large that `Q^{1/20}` exceeds the constants of
the core statements. `c:small-coefficients` (Subspace theorem) is not used: only heights
`b ≥ 0` occur in case (P).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:pisot-separation, case (P). For a Pisot number of degree `d ≥ 2` and
`c ∈ ℚ(β)`, `c ≠ 0`: for sufficiently small fixed `ε` and large `N`, (1) `k w_b ≠ 0` for
`b = R, R_*, h + u_0` and `0 < |k| ≤ Q^{200d}`; (2) `k w_{h+u_0} + ℓ w_{R_*} ≠ 0` for
`h ≠ K + W`, `0 < |ℓ| ≤ Q^{η_*}` and `k` in the anisotropic range; (3)
`k w_c + ℓ w_{R_*} ≠ 0` for `|k| ≤ Q^{F_1}`, `0 < |ℓ| ≤ Q^{η_*}`; all tested rows have size at
most `N^{10A_1}`. -/
theorem csep_separation (hP : IsPisot β) (hd : 2 ≤ dimP β) (c : Fld β) (hc : c ≠ 0) :
    CSepStatement β c := by
  have hβ1 : 1 < β := hP.2.1
  obtain ⟨C₁, hC₁0, hC₁⟩ := csep_core_one c hP hd hc
  obtain ⟨C₂, hC₂0, hC₂⟩ := csep_core_two c hP hc
  obtain ⟨C₃, hC₃0, hC₃⟩ := csep_core_three c hP hc
  obtain ⟨Dk, hDk0, hDk⟩ := csep_norm_le_of_conj (β := β)
  obtain ⟨Dr, hDr0, hDr⟩ := csep_rowW_norm_le c hP hd
  obtain ⟨σ₀, hσ₀ne, hσ₀⟩ := csep_rho_attained hd
  obtain ⟨T₀, n₀, hρA, hρT, hn₁, hn₂, hT₁, hT₂, hT₃, hA1n, hF1⟩ := csep_exponents hP hd
  have hT₀1 : 1 ≤ T₀ := by omega
  refine ⟨1 / (5 * T₀), by positivity, fun ε hε hεle => ?_⟩
  have hεT : ε * (5 * T₀) ≤ 1 := by
    have h5 : (0 : ℝ) < 5 * T₀ := by positivity
    have := (le_div_iff₀ h5).1 hεle
    linarith only [this]
  set Cbig : ℝ := Dk + C₁ + C₂ * 2 ^ dimP β + 2 * C₃ with hCbig
  have h2d : (0 : ℝ) ≤ C₂ * 2 ^ dimP β := by positivity
  obtain ⟨W', hW'⟩ := pow_unbounded_of_one_lt ((Cbig + 1) ^ 20) hβ1
  obtain ⟨N₀, hN₀⟩ := csep_scale hP hε hT₀1 hεT (W' + 4)
  refine ⟨max N₀ (1 + 2 * Dr), fun N hN => ?_⟩
  obtain ⟨hWmin, -, hKT, hKH, hM, hTN, -⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hNr : 1 + 2 * Dr ≤ N := le_trans (le_max_right _ _) hN
  have hQbig : (Cbig + 1) ^ 20 ≤ csampQ β ε N :=
    hW'.le.trans (pow_le_pow_right₀ hβ1.le (by omega))
  have hC0 : 0 ≤ Cbig + 1 := by positivity
  have hQ20 : Cbig + 1 ≤ csampQ β ε N ^ ((1 : ℝ) / 20) := by
    calc Cbig + 1 = ((Cbig + 1) ^ 20) ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hC0]; norm_num
      _ ≤ csampQ β ε N ^ ((1 : ℝ) / 20) :=
          Real.rpow_le_rpow (by positivity) hQbig (by norm_num)
  exact csep_at_good_scale hP hd c hC₁0 hC₂0 hC₃0 hDr0.le hC₁ hC₂ hC₃ hDk hDr hσ₀ne hσ₀
    hρA hρT hn₁ hn₂ hT₁ hT₂ hT₃ hA1n hF1 (by omega) hKT hKH hM hTN hNr
    (by linarith only [hCbig, hQ20, hDk0, h2d, hC₃0]) (by linarith only [hCbig, hQ20, hDk0, hC₁0, hC₃0])
    (by linarith only [hCbig, hQ20, hDk0, h2d, hC₁0]) (by linarith only [hCbig, hQ20, h2d, hC₁0, hC₃0])

end GelfondSarnak.PisotNumeration
