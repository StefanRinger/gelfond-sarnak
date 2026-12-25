import GelfondSarnak.PisotNumeration.CAlgNorm

/-!
# Growth of the powers of `A` (Paper, proof of `c:pisot-separation`)

"Finally `N_β < β`, and every nonphysical conjugate has modulus at least `1/β`, because their
product has modulus `N_β/β` and all other factors have modulus below one. Thus
`‖A^j‖ ≪ β^{|j|}` for all integral `j`."  (pisot.tex, end of the proof of
`c:pisot-separation`.)

For a Pisot number `β`:

* `calg_norm_emb_gen_le_beta`: `|σ(β)| ≤ β` at every embedding;
* `calg_natAbs_le_mul_norm_emb`: `N_β ≤ β |σ(β)|` at every embedding, i.e. `|N_β/σ(β)| ≤ β`
  (this contains `N_β < β`-type information and `|σ(β)| ≥ N_β/β ≥ 1/β`);
* `calgA_pow_mulVec_le`, `calgA_pow_entry_le`: `|(A^j c)_i| ≤ C β^j |c|` and
  `|(A^j)_{ik}| ≤ C β^j` for `j ≥ 0`;
* the same bounds for the integral matrices `(N_β A^{−1})^j = N_β^j A^{−j}`, i.e. the negative
  powers: `‖A^{−j}‖ ≪ N_β^{−j} β^j ≤ β^j`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Polynomial Module Matrix

variable {β : ℝ} [hβ : Fact (IsIntegral ℤ β)]

/-- Integer coordinates are recovered from the conjugates:
`|c_i| ≤ ∑_σ |σ(∑ c_k β^k)| |σ(β^∨_i)|`. -/
theorem calg_abs_coord_le (c : Fin (dimP β) → ℤ) (i : Fin (dimP β)) :
    |(c i : ℝ)| ≤ ∑ σ : Emb β, ‖σ (ofCoords β c)‖ * ‖σ (dualB β i)‖ := by
  have h := coord_eq_sum_conjF (β := β) (fun k => (c k : ℝ)) i
  simp_rw [conjF_intVec] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp_rw [norm_mul]

omit hβ in
/-- For a Pisot number, `|σ(β)| ≤ β` at every embedding. -/
theorem calg_norm_emb_gen_le_beta (hP : IsPisot β) (σ : Emb β) : ‖σ (gen β)‖ ≤ β := by
  by_cases hσ : σ = realEmb β
  · subst hσ
    rw [realEmb_apply, coe_gen, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hP.2.1])]
  · exact (norm_emb_gen_lt_one hP σ hσ).le.trans hP.2.1.le

theorem calg_norm_emb_ofCoords_le (hP : IsPisot β) (σ : Emb β) (c : Fin (dimP β) → ℤ) :
    ‖σ (ofCoords β c)‖ ≤ (dimP β) * β ^ dimP β * ‖c‖ := by
  have hβ1 : 1 ≤ β := hP.2.1.le
  unfold ofCoords
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k : Fin (dimP β), ‖σ ((c k : Fld β) * gen β ^ (k : ℕ))‖ ≤ β ^ dimP β * ‖c‖ :=
    fun k => by
      rw [map_mul, map_intCast, map_pow, norm_mul, norm_pow, Complex.norm_intCast, mul_comm]
      have h1 : ‖σ (gen β)‖ ^ (k : ℕ) ≤ β ^ dimP β :=
        (pow_le_pow_left₀ (norm_nonneg _) (calg_norm_emb_gen_le_beta hP σ) _).trans
          (pow_le_pow_right₀ hβ1 k.2.le)
      exact mul_le_mul h1 (calg_abs_le_norm c k) (abs_nonneg _) (by positivity)
  refine (Finset.sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `N_β ≤ β |σ(β)|` at every embedding `σ` of a Pisot number, i.e. `|N_β / σ(β)| ≤ β`. -/
theorem calg_natAbs_le_mul_norm_emb (hP : IsPisot β) (σ : Emb β) :
    (calgNβ β : ℝ) ≤ β * ‖σ (gen β)‖ := by
  classical
  have hN : (calgNβ β : ℝ) = ∏ τ : Emb β, ‖τ (gen β)‖ := by
    have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (gen β)
    rw [calg_norm_gen] at h
    have h2 := congrArg norm h
    rw [norm_prod] at h2
    rw [← h2, eq_ratCast, Rat.cast_intCast, Complex.norm_intCast]
    unfold calgNβ
    rw [Nat.cast_natAbs]
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [hN, ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ), mul_comm β]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  let f : Emb β → ℝ := fun τ => if τ = realEmb β then β else 1
  have hf1 : ∀ τ, 1 ≤ f τ := fun τ => by
    simp only [f]; split_ifs
    · exact hP.2.1.le
    · exact le_rfl
  calc ∏ τ ∈ Finset.univ.erase σ, ‖τ (gen β)‖ ≤ ∏ τ ∈ Finset.univ.erase σ, f τ := by
        refine Finset.prod_le_prod₀ (fun τ _ => norm_nonneg _) fun τ _ => ?_
        simp only [f]
        split_ifs with h
        · exact calg_norm_emb_gen_le_beta hP τ
        · exact (norm_emb_gen_lt_one hP τ h).le
    _ ≤ ∏ τ, f τ :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
          (fun τ _ => zero_le_one.trans (hf1 τ)) fun τ _ _ => hf1 τ
    _ = β := by
        simp only [f]
        rw [Finset.prod_ite_eq' Finset.univ (realEmb β) (fun _ => β)]
        simp

omit hβ in
theorem calg_gen_ne_zero (hP : IsPisot β) : gen β ≠ 0 := fun h => by
  have : ((gen β : Fld β) : ℝ) = 0 := by rw [h]; rfl
  rw [coe_gen] at this
  linarith [hP.2.1]

theorem calg_norm_emb_Ninv_le (hP : IsPisot β) (σ : Emb β) :
    ‖σ ((calgNβ β : Fld β) * (gen β)⁻¹)‖ ≤ β := by
  have hσ0 : σ (gen β) ≠ 0 := by
    rw [_root_.map_ne_zero]; exact calg_gen_ne_zero hP
  rw [map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, Complex.norm_natCast,
    ← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.2 hσ0)]
  exact calg_natAbs_le_mul_norm_emb hP σ

/-- The constant of the power bounds. -/
def calgPowConst (β : ℝ) [Fact (IsIntegral ℤ β)] : ℝ :=
  (dimP β) * β ^ dimP β * ∑ i : Fin (dimP β), ∑ σ : Emb β, ‖σ (dualB β i)‖ + 1

theorem calgPowConst_pos (hP : IsPisot β) : 0 < calgPowConst β := by
  have : 0 < β := by linarith [hP.2.1]
  unfold calgPowConst
  positivity

/-- A vector bound from a conjugate factor: if `σ(ofCoords (M c)) = σ(γ)^j σ(ofCoords c)` with
`|σ(γ)| ≤ β`, then `|(M c)_i| ≤ C β^j |c|`. -/
theorem calg_coord_bound_of_factor (hP : IsPisot β) (γ : Fld β) (hγ : ∀ σ : Emb β, ‖σ γ‖ ≤ β)
    (j : ℕ) (c e : Fin (dimP β) → ℤ) (he : ofCoords β e = γ ^ j * ofCoords β c)
    (i : Fin (dimP β)) : |(e i : ℝ)| ≤ calgPowConst β * β ^ j * ‖c‖ := by
  have hβ0 : 0 ≤ β := by linarith [hP.2.1]
  refine (calg_abs_coord_le e i).trans ?_
  have hterm : ∀ σ : Emb β, ‖σ (ofCoords β e)‖ * ‖σ (dualB β i)‖ ≤
      β ^ j * ((dimP β) * β ^ dimP β * ‖c‖) * ‖σ (dualB β i)‖ := fun σ => by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [he, map_mul, map_pow, norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hγ σ) _)
      (calg_norm_emb_ofCoords_le hP σ c) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum fun σ _ => hterm σ).trans ?_
  rw [← Finset.mul_sum]
  have hS : ∑ σ : Emb β, ‖σ (dualB β i)‖ ≤
      ∑ i : Fin (dimP β), ∑ σ : Emb β, ‖σ (dualB β i)‖ :=
    Finset.single_le_sum (f := fun i : Fin (dimP β) => ∑ σ : Emb β, ‖σ (dualB β i)‖)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg _
  have hP0 : 0 ≤ (dimP β : ℝ) * β ^ dimP β := by positivity
  have hbj : 0 ≤ β ^ j := by positivity
  unfold calgPowConst
  have key : (dimP β : ℝ) * β ^ dimP β * ∑ σ : Emb β, ‖σ (dualB β i)‖ ≤
      (dimP β) * β ^ dimP β * ∑ i : Fin (dimP β), ∑ σ : Emb β, ‖σ (dualB β i)‖ + 1 := by
    nlinarith
  calc β ^ j * ((dimP β) * β ^ dimP β * ‖c‖) * ∑ σ : Emb β, ‖σ (dualB β i)‖
      = β ^ j * ‖c‖ * ((dimP β) * β ^ dimP β * ∑ σ : Emb β, ‖σ (dualB β i)‖) := by ring
    _ ≤ β ^ j * ‖c‖ * ((dimP β) * β ^ dimP β *
        ∑ i : Fin (dimP β), ∑ σ : Emb β, ‖σ (dualB β i)‖ + 1) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- Paper: c:pisot-separation (proof, last paragraph). `‖A^j c‖ ≤ C β^j ‖c‖` for `j ≥ 0`
(sup norms). -/
theorem calgA_pow_mulVec_le (hP : IsPisot β) (j : ℕ) (c : Fin (dimP β) → ℤ)
    (i : Fin (dimP β)) : |(((calgA β ^ j) *ᵥ c) i : ℝ)| ≤ calgPowConst β * β ^ j * ‖c‖ :=
  calg_coord_bound_of_factor hP (gen β) (calg_norm_emb_gen_le_beta hP) j c _
    (calgA_pow_ofCoords_mulVec j c) i

/-- Paper: c:pisot-separation (proof, last paragraph), negative powers:
`‖N_β^j A^{−j} c‖ ≤ C β^j ‖c‖` for `j ≥ 0`, with `N_β^j A^{−j} = (calgAinvN β)^j` integral. -/
theorem calgAinvN_pow_mulVec_le (hP : IsPisot β) (j : ℕ) (c : Fin (dimP β) → ℤ)
    (i : Fin (dimP β)) : |(((calgAinvN β ^ j) *ᵥ c) i : ℝ)| ≤ calgPowConst β * β ^ j * ‖c‖ :=
  calg_coord_bound_of_factor hP _ (calg_norm_emb_Ninv_le hP) j c _
    (calgAinvN_pow_ofCoords_mulVec (by linarith [hP.2.1]) j c) i

theorem calg_norm_single_le (k : Fin (dimP β)) : ‖(Pi.single k 1 : Fin (dimP β) → ℤ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = k
  · subst h; simp
  · simp [h]

/-- Paper: c:pisot-separation (proof, last paragraph). Entrywise `‖A^j‖ ≪ β^{|j|}`: for
`j ≥ 0`, `|(A^j)_{ik}| ≤ C β^j` and `|(N_β^j A^{−j})_{ik}| ≤ C β^j`. -/
theorem calgA_pow_entry_le (hP : IsPisot β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (i k : Fin (dimP β)),
      |((calgA β ^ j) i k : ℝ)| ≤ C * β ^ j ∧ |((calgAinvN β ^ j) i k : ℝ)| ≤ C * β ^ j := by
  refine ⟨calgPowConst β, calgPowConst_pos hP, fun j i k => ⟨?_, ?_⟩⟩
  · have h := calgA_pow_mulVec_le hP j (Pi.single k 1) i
    rw [mulVec_single_one, col_apply] at h
    refine h.trans ?_
    have : 0 ≤ calgPowConst β * β ^ j := by
      have := calgPowConst_pos hP; have : 0 < β := by linarith [hP.2.1]
      positivity
    simpa using mul_le_mul_of_nonneg_left (calg_norm_single_le k) this
  · have h := calgAinvN_pow_mulVec_le hP j (Pi.single k 1) i
    rw [mulVec_single_one, col_apply] at h
    refine h.trans ?_
    have : 0 ≤ calgPowConst β * β ^ j := by
      have := calgPowConst_pos hP; have : 0 < β := by linarith [hP.2.1]
      positivity
    simpa using mul_le_mul_of_nonneg_left (calg_norm_single_le k) this

end GelfondSarnak.PisotNumeration
