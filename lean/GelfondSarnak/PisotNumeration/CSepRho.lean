import GelfondSarnak.PisotNumeration.CSepStatement

/-!
# The constants `ρ` and `ν` (Paper, Section `c:pisot-lower`)

`ρ = max_{σ ≠ id} |σ(β)|` (`csampRho`) and `ν = log_β(1/ρ)` (`csampNu`). For a Pisot number
of degree `d ≥ 2`:

* `csep_rho_attained`: some nonphysical embedding has `|σ₀(β)| = ρ`;
* `csep_le_rho`: `|σ(β)| ≤ ρ` at every nonphysical embedding;
* `csep_rho_pos`, `csep_rho_lt_one`, `csep_inv_le_rho`: `1/β ≤ ρ < 1` ("every nonphysical
  conjugate has modulus at least `1/β`", proof of `c:pisot-separation`);
* `csep_nu_pos`, `csep_nu_le_one`: `0 < ν ≤ 1`;
* `csep_rho_pow`: `ρ^n = β^{−νn}`;
* `csep_Nbeta_lt`: `N_β < β`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem csep_exists_nonphys (hd : 2 ≤ dimP β) : ∃ σ : Emb β, σ ≠ realEmb β := by
  have hcard : 1 < Fintype.card (Emb β) := by rw [card_emb]; omega
  exact Fintype.exists_ne_of_one_lt_card hcard (realEmb β)

theorem csep_rho_attained (hd : 2 ≤ dimP β) :
    ∃ σ₀ : Emb β, σ₀ ≠ realEmb β ∧ ‖σ₀ (gen β)‖ = csampRho β := by
  obtain ⟨σ, hσ⟩ := csep_exists_nonphys hd
  have : Nonempty {σ : Emb β // σ ≠ realEmb β} := ⟨⟨σ, hσ⟩⟩
  obtain ⟨⟨σ₀, h₀⟩, he⟩ := exists_eq_ciSup_of_finite
    (f := fun σ : {σ : Emb β // σ ≠ realEmb β} => ‖σ.1 (gen β)‖)
  exact ⟨σ₀, h₀, he⟩

theorem csep_le_rho {σ : Emb β} (hσ : σ ≠ realEmb β) : ‖σ (gen β)‖ ≤ csampRho β :=
  le_ciSup (f := fun σ : {σ : Emb β // σ ≠ realEmb β} => ‖σ.1 (gen β)‖)
    (Set.finite_range _).bddAbove ⟨σ, hσ⟩

theorem csep_rho_lt_one (hP : IsPisot β) (hd : 2 ≤ dimP β) : csampRho β < 1 := by
  obtain ⟨σ₀, h₀, he⟩ := csep_rho_attained hd
  rw [← he]
  exact norm_emb_gen_lt_one hP σ₀ h₀

theorem csep_Nbeta_ge_one (hP : IsPisot β) : (1 : ℝ) ≤ calgNβ β := by
  exact_mod_cast calgNβ_pos (by linarith [hP.2.1] : β ≠ 0)

theorem csep_inv_le_rho (hP : IsPisot β) (hd : 2 ≤ dimP β) : 1 / β ≤ csampRho β := by
  obtain ⟨σ₀, _, he⟩ := csep_rho_attained hd
  have hβ : 0 < β := by linarith [hP.2.1]
  have h1 := calg_natAbs_le_mul_norm_emb hP σ₀
  have h2 := csep_Nbeta_ge_one hP
  rw [← he, div_le_iff₀ hβ]
  linarith

theorem csep_rho_pos (hP : IsPisot β) (hd : 2 ≤ dimP β) : 0 < csampRho β :=
  lt_of_lt_of_le (by have : 0 < β := by linarith [hP.2.1]
                     positivity) (csep_inv_le_rho hP hd)

theorem csep_Nbeta_lt (hP : IsPisot β) (hd : 2 ≤ dimP β) : (calgNβ β : ℝ) < β := by
  obtain ⟨σ₀, h₀, _⟩ := csep_rho_attained hd
  have h1 := calg_natAbs_le_mul_norm_emb hP σ₀
  have h2 := norm_emb_gen_lt_one hP σ₀ h₀
  have hβ : 0 < β := by linarith [hP.2.1]
  nlinarith

theorem csep_nu_pos (hP : IsPisot β) (hd : 2 ≤ dimP β) : 0 < csampNu β := by
  unfold csampNu
  have h := csep_rho_lt_one hP hd
  have h0 := csep_rho_pos hP hd
  exact Real.logb_pos hP.2.1 (by rw [one_div, one_lt_inv₀ h0]; exact h)

theorem csep_nu_le_one (hP : IsPisot β) (hd : 2 ≤ dimP β) : csampNu β ≤ 1 := by
  unfold csampNu
  have hβ : 0 < β := by linarith [hP.2.1]
  have h0 := csep_rho_pos hP hd
  have h1 := csep_inv_le_rho hP hd
  rw [Real.logb_le_iff_le_rpow hP.2.1 (by positivity), Real.rpow_one, one_div,
    inv_le_comm₀ h0 hβ, ← one_div]
  exact h1

theorem csep_rpow_nu (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    β ^ csampNu β = 1 / csampRho β := by
  have hβ : 0 < β := by linarith [hP.2.1]
  have h0 := csep_rho_pos hP hd
  unfold csampNu
  exact Real.rpow_logb hβ (by linarith [hP.2.1]) (by positivity)

/-- `ρ^n = β^{−νn}`. -/
theorem csep_rho_pow (hP : IsPisot β) (hd : 2 ≤ dimP β) (n : ℕ) :
    csampRho β ^ n = β ^ (-(csampNu β * n)) := by
  have hβ : 0 < β := by linarith [hP.2.1]
  have h0 := csep_rho_pos hP hd
  rw [Real.rpow_neg hβ.le, Real.rpow_mul hβ.le, csep_rpow_nu hP hd, Real.rpow_natCast,
    one_div, inv_pow, inv_inv]

end GelfondSarnak.PisotNumeration
