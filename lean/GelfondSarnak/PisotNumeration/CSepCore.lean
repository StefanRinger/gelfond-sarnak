import GelfondSarnak.PisotNumeration.CSepRho

/-!
# Core estimates for `c:pisot-separation` (case (P)): parts 1 and 3, tools for part 2

Parameter-free forms of the arguments in the proof of Lemma `c:pisot-separation`.

* `csep_norm_vecMul_le`, `csep_vecMul_pow_le`: `|kM| ≤ d E |k|` for a matrix with entries at
  most `E`, and `|kA^j|, |k(N_βA^{−1})^j| ≤ C β^j |k|`;
* `csep_xi_integral`: a fixed integer `L ≠ 0` with `L ξ(k)` integral for every `k`;
* `csep_rat_conj_le`: for `X ∈ cℚ`, `|X^σ| ≤ K_c |X|` (comparison of the embeddings);
* `csep_rowW_add_eq_zero`: `k w_b + ℓ w_{b'} = 0` (`b, b' ≤ M₀`) forces
  `ξ(k)β^{−b} + ξ(ℓ)β^{−b'} ∈ cℚ`;
* `csep_core_one` (part 1): `k w_b ≠ 0` when `C|k|^d < β^b` and `d ≥ 2`;
* `csep_core_three` (part 3): `N_β^{M₀−b₀}k' + ℓ w_b ≠ 0` when `b₀ ≤ b ≤ M₀` and
  `C|ℓ|^{d−1}(|ℓ| + |k'|) |σ(β)|^b < 1` at a nonphysical embedding `σ` ("`|ℓA^{−R_*}B| ≫
  N^{.19ν}Q^{−(d−1)η_*}`, which cannot equal `−kN_β^{−b_0}`").
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Matrix

variable {β : ℝ} [hβ : Fact (IsIntegral ℤ β)]

theorem csep_calgXi_add (k l : Fin (dimP β) → ℤ) :
    calgXi β (k + l) = calgXi β k + calgXi β l := by
  unfold calgXi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  push_cast
  ring

omit hβ in
/-- `|kM| ≤ m E |k|` for an integral `m × n` matrix with entries at most `E`. -/
theorem csep_norm_vecMul_le {m n : ℕ} (k : Fin m → ℤ) (M : Matrix (Fin m) (Fin n) ℤ) {E : ℝ}
    (hE0 : 0 ≤ E) (hE : ∀ i j, |(M i j : ℝ)| ≤ E) : ‖k ᵥ* M‖ ≤ m * E * ‖k‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [Int.norm_eq_abs]
  simp only [vecMul, dotProduct]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin m, |(k i : ℝ) * (M i j : ℝ)| ≤ ‖k‖ * E := fun i => by
    rw [abs_mul]
    exact mul_le_mul (calg_abs_le_norm k i) (hE i j) (abs_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `|kA^j| ≤ C β^j |k|` and `|k(N_βA^{−1})^j| ≤ C β^j |k|`. -/
theorem csep_vecMul_pow_le (hP : IsPisot β) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : ℕ) (k : Fin (dimP β) → ℤ),
      ‖k ᵥ* (calgA β ^ j)‖ ≤ C * β ^ j * ‖k‖ ∧ ‖k ᵥ* (calgAinvN β ^ j)‖ ≤ C * β ^ j * ‖k‖ := by
  obtain ⟨C₀, hC₀, h⟩ := calgA_pow_entry_le hP
  have hβ : 0 < β := by linarith [hP.2.1]
  refine ⟨(dimP β) * C₀ + 1, by have : 0 ≤ (dimP β : ℝ) * C₀ := by positivity
                                linarith, fun j k => ⟨?_, ?_⟩⟩
  · refine (csep_norm_vecMul_le k _ (by positivity) fun i m => (h j i m).1).trans ?_
    have : 0 ≤ β ^ j * ‖k‖ := by positivity
    nlinarith
  · refine (csep_norm_vecMul_le k _ (by positivity) fun i m => (h j i m).2).trans ?_
    have : 0 ≤ β ^ j * ‖k‖ := by positivity
    nlinarith

/-- A fixed integer `L ≠ 0` with `L ξ(k)` integral for every integral row `k`. -/
theorem csep_xi_integral :
    ∃ L : ℤ, L ≠ 0 ∧ ∀ k : Fin (dimP β) → ℤ, IsIntegral ℤ ((L : Fld β) * calgXi β k) := by
  obtain ⟨L, hL, hLint⟩ := calg_exists_dual_denom (β := β)
  refine ⟨L, hL, fun k => ?_⟩
  have : (L : Fld β) * calgXi β k = ∑ j, (k j : Fld β) * ((L : Fld β) * dualB β j) := by
    simp only [calgXi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this]
  exact IsIntegral.sum _ fun j _ => IsIntegral.mul (calg_isIntegral_intCast _) (hLint j)

omit hβ in
theorem csep_norm_emb_rat_mul (q : ℚ) (c : Fld β) (σ : Emb β) :
    ‖σ (algebraMap ℚ (Fld β) q * c)‖ = |(q : ℝ)| * ‖σ c‖ := by
  rw [map_mul, AlgHom.commutes, norm_mul]
  congr 1
  rw [show (algebraMap ℚ ℂ q) = ((q : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs]

/-- Comparison of embeddings on `cℚ`: `|(qc)^σ| ≤ K_c |qc|`. -/
theorem csep_rat_conj_le {c : Fld β} (hc : c ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℚ) (σ : Emb β),
      ‖σ (algebraMap ℚ (Fld β) q * c)‖ ≤ K * |((algebraMap ℚ (Fld β) q * c : Fld β) : ℝ)| := by
  have hc0 : 0 < ‖realEmb β c‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 hc)
  set S : ℝ := ∑ τ : Emb β, ‖τ c‖ + 1
  refine ⟨S / ‖realEmb β c‖, by positivity, fun q σ => ?_⟩
  have h1 : |((algebraMap ℚ (Fld β) q * c : Fld β) : ℝ)| = |(q : ℝ)| * ‖realEmb β c‖ := by
    rw [← csep_norm_emb_rat_mul, realEmb_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [csep_norm_emb_rat_mul, h1]
  have hσ : ‖σ c‖ ≤ S := by
    have := Finset.single_le_sum (f := fun τ : Emb β => ‖τ c‖) (fun τ _ => norm_nonneg _)
      (Finset.mem_univ σ)
    simp only [S]
    linarith
  rw [div_mul_eq_mul_div, show S * (|(q : ℝ)| * ‖realEmb β c‖) / ‖realEmb β c‖ =
    |(q : ℝ)| * S by field_simp]
  exact mul_le_mul_of_nonneg_left hσ (abs_nonneg _)

variable (c : Fld β)

theorem csep_rowW_eq_vecMul_B (M₀ b : ℕ) (v : Fin (dimP β) → ℤ) :
    v ᵥ* calgW c M₀ b = (((calgNβ β : ℤ) ^ (M₀ - b)) • (v ᵥ* (calgAinvN β ^ b))) ᵥ* calgB c := by
  rw [calgW, vecMul_smul, ← vecMul_vecMul, smul_vecMul]

/-- `k w_b + ℓ w_{b'} = 0` with `b, b' ≤ M₀` forces `ξ(k)β^{−b} + ξ(ℓ)β^{−b'} ∈ cℚ`. -/
theorem csep_rowW_add_eq_zero (hP : IsPisot β) (hc : c ≠ 0) {k ℓ : Fin (dimP β) → ℤ}
    {M₀ b b' : ℕ} (hb : b ≤ M₀) (hb' : b' ≤ M₀)
    (h : k ᵥ* calgW c M₀ b + ℓ ᵥ* calgW c M₀ b' = 0) :
    ∃ q : ℚ, (gen β)⁻¹ ^ b * calgXi β k + (gen β)⁻¹ ^ b' * calgXi β ℓ =
      algebraMap ℚ (Fld β) q * c := by
  have hβ0 : β ≠ 0 := by linarith [hP.2.1]
  have hg := calg_gen_ne_zero hP
  rw [csep_rowW_eq_vecMul_B, csep_rowW_eq_vecMul_B, ← add_vecMul] at h
  obtain ⟨q, hq⟩ := (calg_rowB_eq_zero_iff c _).1 h
  rw [div_eq_iff hc, csep_calgXi_add, calgXi_smul, calgXi_smul, calgXi_vecMul_AinvN_pow hβ0,
    calgXi_vecMul_AinvN_pow hβ0] at hq
  have hN : (calgNβ β : Fld β) ≠ 0 := by exact_mod_cast (calgNβ_pos hβ0).ne'
  refine ⟨q / (calgNβ β : ℚ) ^ M₀, ?_⟩
  rw [map_div₀, map_pow, map_natCast]
  have e1 : ((calgNβ β : Fld β)) ^ M₀ = (calgNβ β : Fld β) ^ (M₀ - b) * (calgNβ β : Fld β) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  have e2 : ((calgNβ β : Fld β)) ^ M₀ =
      (calgNβ β : Fld β) ^ (M₀ - b') * (calgNβ β : Fld β) ^ b' := by
    rw [← pow_add, Nat.sub_add_cancel hb']
  push_cast at hq
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hN), ← hq]
  rw [mul_pow, mul_pow]
  linear_combination ((gen β)⁻¹ ^ b * calgXi β k) * e1 + ((gen β)⁻¹ ^ b' * calgXi β ℓ) * e2

/-- Paper: c:pisot-separation, part 1, core: for `d ≥ 2` there is `C` with `k w_b ≠ 0`
whenever `k ≠ 0` and `C|k|^d < β^b`. -/
theorem csep_core_one (hP : IsPisot β) (hd : 2 ≤ dimP β) (hc : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin (dimP β) → ℤ) (M₀ b : ℕ), k ≠ 0 →
      C * ‖k‖ ^ dimP β < β ^ b → k ᵥ* calgW c M₀ b ≠ 0 := by
  obtain ⟨C, hC, h⟩ := calg_sep_rowW_ne_zero c hP hc
  obtain ⟨σ, hσ⟩ := csep_exists_nonphys hd
  refine ⟨C, hC, fun k M₀ b hk hlt => h k M₀ b σ hk ?_⟩
  have h1 : ‖σ (gen β)‖ ^ b ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (norm_emb_gen_lt_one hP σ hσ).le
  have h2 : 0 ≤ C * ‖k‖ ^ dimP β := by positivity
  calc C * ‖k‖ ^ dimP β * ‖σ (gen β)‖ ^ b ≤ C * ‖k‖ ^ dimP β * 1 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ < β ^ b := by rw [mul_one]; exact hlt

/-- Paper: c:pisot-separation, part 3, core: `N_β^{M₀−b₀} k' + ℓ w_b ≠ 0` for `ℓ ≠ 0`,
`b₀ ≤ b ≤ M₀`, when `C|ℓ|^{d−1}(|ℓ| + |k'|)|σ(β)|^b < 1` at an embedding `σ`. -/
theorem csep_core_three (hP : IsPisot β) (hc : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k' : Fin (dimP β - 1) → ℤ) (ℓ : Fin (dimP β) → ℤ) (M₀ b₀ b : ℕ)
      (σ : Emb β), ℓ ≠ 0 → b₀ ≤ b → b ≤ M₀ →
      C * ‖ℓ‖ ^ (dimP β - 1) * (‖ℓ‖ + ‖k'‖) * ‖σ (gen β)‖ ^ b < 1 →
      ((calgNβ β : ℤ) ^ (M₀ - b₀)) • k' + ℓ ᵥ* calgW c M₀ b ≠ 0 := by
  obtain ⟨c₀, C₀, C₂, hc₀, hC₀, hC₂, hlow⟩ := calg_sep_row_lower c hP hc
  have hβ : 1 ≤ β := hP.2.1.le
  have hβ0 : β ≠ 0 := by linarith
  refine ⟨(C₀ + C₂) / c₀, by positivity, fun k' ℓ M₀ b₀ b σ hℓ hb₀ hb hlt h0 => ?_⟩
  set n : ℤ := (calgNβ β : ℤ)
  have hn : (0 : ℤ) < n := Int.natCast_pos.2 (calgNβ_pos hβ0)
  set x := (ℓ ᵥ* (calgAinvN β ^ b)) ᵥ* calgB c
  have hx : ℓ ᵥ* calgW c M₀ b = n ^ (M₀ - b) • x := by
    rw [csep_rowW_eq_vecMul_B, smul_vecMul]
  have hsplit : n ^ (M₀ - b₀) = n ^ (M₀ - b) * n ^ (b - b₀) := by
    rw [← pow_add]; congr 1; omega
  rw [hx, hsplit, mul_smul, ← smul_add] at h0
  have h1 : n ^ (b - b₀) • k' + x = 0 := by
    have hpow : n ^ (M₀ - b) ≠ 0 := pow_ne_zero _ hn.ne'
    funext i
    have := congrFun h0 i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
    simpa using this.resolve_left hpow
  have hxeq : x = -(n ^ (b - b₀) • k') := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
  have hNr : (1 : ℝ) ≤ (calgNβ β : ℝ) := by exact_mod_cast calgNβ_pos hβ0
  have hxn : ‖x‖ ≤ (calgNβ β : ℝ) ^ b * ‖k'‖ := by
    rw [hxeq, norm_neg]
    refine (norm_smul_le _ _).trans ?_
    rw [norm_pow, Int.norm_natCast]
    gcongr
    omega
  obtain ⟨h2⟩ : _ := And.intro (hlow ℓ b σ hℓ) trivial
  set s := ‖σ (gen β)‖
  have hs : 0 < s := norm_pos_iff.2 ((_root_.map_ne_zero σ).2 (calg_gen_ne_zero hP))
  set Nr : ℝ := (calgNβ β : ℝ)
  have hNb : 0 < Nr ^ b := by positivity
  have h3 : (Nr / β) ^ b ≤ Nr ^ b := by
    rw [div_pow]; exact div_le_self hNb.le (one_le_pow₀ hβ)
  have hl0 : 0 ≤ ‖ℓ‖ ^ (dimP β - 1) := by positivity
  -- `c₀ N^b ≤ s^b |ℓ|^{d−1} (C₀|ℓ| + C₂|k'|) N^b`
  have h4 : c₀ * Nr ^ b ≤ s ^ b * (‖ℓ‖ ^ (dimP β - 1) * (C₀ * ‖ℓ‖ + C₂ * ‖k'‖)) * Nr ^ b := by
    have e : c₀ * Nr ^ b = s ^ b * (c₀ * (Nr / s) ^ b) := by
      rw [div_pow]; field_simp
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
    calc ‖ℓ‖ ^ (dimP β - 1) * (C₀ * ‖ℓ‖ * (Nr / β) ^ b + C₂ * ‖x‖)
        ≤ ‖ℓ‖ ^ (dimP β - 1) * (C₀ * ‖ℓ‖ * Nr ^ b + C₂ * (Nr ^ b * ‖k'‖)) := by gcongr
      _ = _ := by ring
  have h5 : c₀ ≤ s ^ b * (‖ℓ‖ ^ (dimP β - 1) * (C₀ * ‖ℓ‖ + C₂ * ‖k'‖)) :=
    le_of_mul_le_mul_right h4 hNb
  have h6 : C₀ * ‖ℓ‖ + C₂ * ‖k'‖ ≤ (C₀ + C₂) * (‖ℓ‖ + ‖k'‖) := by
    have := norm_nonneg ℓ; have := norm_nonneg k'
    nlinarith
  have h7 : c₀ ≤ c₀ * ((C₀ + C₂) / c₀ * ‖ℓ‖ ^ (dimP β - 1) * (‖ℓ‖ + ‖k'‖) * s ^ b) := by
    refine h5.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h6 hl0) (by positivity)) ?_)
    field_simp
  have h8 := mul_lt_mul_of_pos_left hlt hc₀
  linarith

end GelfondSarnak.PisotNumeration
