import GelfondSarnak.PisotNumeration.CLowFCentLaw
import GelfondSarnak.PisotNumeration.CLowCent
import GelfondSarnak.PisotNumeration.CLowCentBad
import GelfondSarnak.PisotNumeration.CSepRho
import GelfondSarnak.PisotNumeration.CAlgPow
import GelfondSarnak.Pisot.TraceChange

/-!
# Auxiliary bounds for the central slot

Paper, c:pisot-lower-elimination (proof), central factor. The level-`b_0` point of the
central flow is `P + G x` with the integral matrix `G = w_{b_0} = (N_β A^{-1})^{b_0} B`.

* `clowF_calgW_entry_le`: the entries of `calgW c b b` are `O(β^b)`;
* `clowF_W_mulVec_le`: hence `|G x|_∞ ≤ (d−1) C β^b |x|_∞`;
* `clowF_W_col_phys`: `β^b phys(G e_i) = N_β^b phys(B e_i)` (so `phys(G e_i) ≠ 0` and
  `|phys(G e_i)|^{-1} ≤ β^b / |phys(B e_i)|`);
* `clowF_W_row_ne_zero`: `k G ≠ 0` for `0 < ‖k‖` with `C ‖k‖^d < β^b` (`c:pisot-separation`);
* `clowF_trPow_le`: `|Tr(β^k δ)| ≤ C_δ β^k`;
* `clowF_int_box_card`, `clowF_int_box_mem`: the integer points near a real point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The entries of `w_b = calgW c b b` are `O(β^b)`. -/
theorem clowF_calgW_entry_le (hP : IsPisot β) (c : Fld β) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ (b : ℕ) (i : Fin (dimP β)) (m : Fin (dimP β - 1)),
      |(calgW c b b i m : ℝ)| ≤ Cg * β ^ b := by
  obtain ⟨C, hC, hpow⟩ := calgA_pow_entry_le hP
  set EB : ℝ := ∑ l, ∑ m, |(calgB c l m : ℝ)| + 1 with hEB
  have hEB0 : 0 < EB := by positivity
  have hβ0 : 0 < β := by linarith [hP.2.1]
  refine ⟨C * EB, mul_pos hC hEB0, fun b i m => ?_⟩
  have hW : (calgW c b b i m : ℝ) = ∑ l, ((calgAinvN β ^ b) i l : ℝ) * (calgB c l m : ℝ) := by
    unfold calgW
    rw [Nat.sub_self, pow_zero, one_smul, Matrix.mul_apply]
    push_cast; rfl
  rw [hW]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l, |((calgAinvN β ^ b) i l : ℝ) * (calgB c l m : ℝ)|
      ≤ ∑ l, C * β ^ b * |(calgB c l m : ℝ)| := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hpow b i l).2 (abs_nonneg _)
    _ = C * β ^ b * ∑ l, |(calgB c l m : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ C * β ^ b * EB := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : ∑ l, |(calgB c l m : ℝ)| ≤ ∑ l, ∑ m', |(calgB c l m' : ℝ)| :=
          Finset.sum_le_sum fun l _ =>
            Finset.single_le_sum (f := fun m' => |(calgB c l m' : ℝ)|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ m)
        linarith
    _ = C * EB * β ^ b := by ring

/-- `|w_b x|_∞ ≤ (d−1) C β^b s` for `|x|_∞ ≤ s`. -/
theorem clowF_W_mulVec_le (c : Fld β) {Cg : ℝ} (b : ℕ)
    (hCg : ∀ (i : Fin (dimP β)) (m : Fin (dimP β - 1)), |(calgW c b b i m : ℝ)| ≤ Cg * β ^ b)
    {s : ℝ} (x : Fin (dimP β - 1) → ℝ) (hx : ∀ m, |x m| ≤ s) (i : Fin (dimP β)) :
    |(((calgW c b b).map (fun z : ℤ => (z : ℝ))) *ᵥ x) i| ≤
      ((dimP β - 1 : ℕ) : ℝ) * (Cg * β ^ b) * s := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m, |(calgW c b b i m : ℝ) * x m| ≤ ∑ _m : Fin (dimP β - 1), Cg * β ^ b * s := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hCg i m) (hx m) (abs_nonneg _)
          ((abs_nonneg _).trans (hCg i m))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `β^b phys(w_b e_i) = N_β^b phys(B e_i)`. -/
theorem clowF_W_col_phys (c : Fld β) (b : ℕ) (i : Fin (dimP β - 1)) :
    β ^ b * ∑ k, (calgW c b b k i : ℝ) * β ^ (k : ℕ) =
      ((calgNβ β : ℝ) ^ b) * ∑ k, (calgB c k i : ℝ) * β ^ (k : ℕ) := by
  set y : Fin (dimP β) → ℝ := fun k => (calgW c b b k i : ℝ) with hy
  have h1 : phys β (Amul^[b] y) = β ^ b * phys β y := ctorTor_phys_Amul_iter b y
  have h2 : Amul^[b] y = fun k => ((calgNβ β : ℝ) ^ b) * (calgB c k i : ℝ) := by
    rw [ctorTor_Amul_iter_mat]
    funext k
    have hs := congrFun (congrFun (calgW_spec (β := β) c (M₀ := b) (b := b) le_rfl) k) i
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hs
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hy]
    have hs' : ((∑ j, (calgA β ^ b) k j * calgW c b b j i : ℤ) : ℝ) =
        (((calgNβ β : ℤ) ^ b * calgB c k i : ℤ) : ℝ) := by rw [hs]
    push_cast at hs'
    exact hs'
  unfold phys at h1
  rw [h2] at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The first column of `w_b` has nonzero physical part, with `|phys(w_b e_0)|^{-1} ≤
β^b / |phys(B e_0)|`. -/
theorem clowF_W_col_phys_bound (hP : IsPisot β) {c : Fld β} (hc : c ≠ 0) (b : ℕ)
    (i : Fin (dimP β - 1)) :
    ∑ k, (calgW c b b k i : ℝ) * β ^ (k : ℕ) ≠ 0 ∧
      |(∑ k, (calgW c b b k i : ℝ) * β ^ (k : ℕ))⁻¹| ≤
        β ^ b * |(∑ k, (calgB c k i : ℝ) * β ^ (k : ℕ))⁻¹| := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  have hB := calg_B_col_phys_ne_zero c hc i
  have hN1 : (1 : ℝ) ≤ calgNβ β := by
    have := calgNβ_pos (β := β) hβ0.ne'
    exact_mod_cast this
  have hNb : (1 : ℝ) ≤ (calgNβ β : ℝ) ^ b := one_le_pow₀ hN1
  have he := clowF_W_col_phys c b i
  have hβb : 0 < β ^ b := pow_pos hβ0 b
  have hW : ∑ k, (calgW c b b k i : ℝ) * β ^ (k : ℕ) =
      ((calgNβ β : ℝ) ^ b) * (∑ k, (calgB c k i : ℝ) * β ^ (k : ℕ)) / β ^ b := by
    rw [← he]; field_simp
  refine ⟨?_, ?_⟩
  · rw [hW]
    exact div_ne_zero (mul_ne_zero (by positivity) hB) hβb.ne'
  · rw [hW, inv_div, abs_div, abs_mul, abs_of_pos hβb, abs_of_pos (by positivity : (0 : ℝ) <
      (calgNβ β : ℝ) ^ b), abs_inv]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (calgNβ β : ℝ) ^ b * |∑ k, (calgB c k i : ℝ) *
      β ^ (k : ℕ)|)]
    have hBp : 0 < |∑ k, (calgB c k i : ℝ) * β ^ (k : ℕ)| := abs_pos.2 hB
    calc β ^ b = β ^ b * |∑ k, (calgB c k i : ℝ) * β ^ (k : ℕ)|⁻¹ *
          (1 * |∑ k, (calgB c k i : ℝ) * β ^ (k : ℕ)|) := by field_simp
      _ ≤ β ^ b * |∑ k, (calgB c k i : ℝ) * β ^ (k : ℕ)|⁻¹ *
          ((calgNβ β : ℝ) ^ b * |∑ k, (calgB c k i : ℝ) * β ^ (k : ℕ)|) := by
          gcongr
      _ = _ := by ring

/-- `c:pisot-separation` for the rows of `w_b`: `k w_b ≠ 0` for `0 < ‖k‖`, `C ‖k‖^d < β^b`. -/
theorem clowF_W_row_ne_zero (hP : IsPisot β) (hd : 2 ≤ dimP β) {c : Fld β} (hc : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin (dimP β) → ℤ) (b : ℕ), k ≠ 0 →
      C * ‖k‖ ^ dimP β < β ^ b → k ᵥ* calgW c b b ≠ 0 := by
  obtain ⟨C, hC, hsep⟩ := calg_sep_rowW_ne_zero (c := c) hP hc
  obtain ⟨σ, hσ⟩ := csep_exists_nonphys (β := β) hd
  have hσ1 : ‖σ (gen β)‖ < 1 := norm_emb_gen_lt_one hP σ hσ
  refine ⟨C, hC, fun k b hk hlt => hsep k b b σ hk ?_⟩
  have h1 : ‖σ (gen β)‖ ^ b ≤ 1 := pow_le_one₀ (norm_nonneg _) hσ1.le
  have h2 : 0 ≤ C * ‖k‖ ^ dimP β := by positivity
  calc C * ‖k‖ ^ dimP β * ‖σ (gen β)‖ ^ b ≤ C * ‖k‖ ^ dimP β * 1 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ < β ^ b := by rw [mul_one]; exact hlt

/-- `|Tr(β^k δ)| ≤ C_δ β^k`. -/
theorem clowF_trPow_le (hP : IsPisot β) (δ : Fld β) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ k : ℕ, |trPow β k δ| ≤ Ct * β ^ k := by
  obtain ⟨ρ₀, hρ0, hρ1, hall⟩ := trPow_sub_le hP
  obtain ⟨C, hC, hk⟩ := hall δ
  have hβ1 : 1 ≤ β := hP.2.1.le
  refine ⟨|(δ : ℝ)| + C, by positivity, fun k => ?_⟩
  have h1 := hk k
  have hρk : ρ₀ ^ k ≤ β ^ k := pow_le_pow_left₀ hρ0 (by linarith) k
  have hβk : 0 ≤ β ^ k := by positivity
  have h2 : |trPow β k δ| ≤ |β ^ k * (δ : ℝ)| + C * ρ₀ ^ k := by
    have := abs_sub_abs_le_abs_sub (trPow β k δ) (β ^ k * (δ : ℝ))
    linarith
  rw [abs_mul, abs_of_nonneg hβk] at h2
  nlinarith [mul_le_mul_of_nonneg_left hρk hC]

/-! ### Integer points near a real point -/

/-- The integer box `∏_i [⌈p_i⌉ − R, ⌊p_i⌋ + R]`. -/
def clowFIntBox {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (R : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (⌈p i⌉ - R) (⌊p i⌋ + R)

theorem clowF_int_box_card {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (R : ℕ) :
    (clowFIntBox p R).card ≤ (2 * R + 1) ^ Fintype.card ι := by
  unfold clowFIntBox
  rw [Fintype.card_piFinset]
  calc ∏ i, (Finset.Icc (⌈p i⌉ - R) (⌊p i⌋ + R)).card ≤ ∏ _i : ι, (2 * R + 1) := by
        refine Finset.prod_le_prod' fun i _ => ?_
        rw [Int.card_Icc]
        have h1 : ⌊p i⌋ ≤ ⌈p i⌉ := Int.floor_le_ceil _
        omega
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

theorem clowF_int_box_mem {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (R : ℕ)
    (m : ι → ℤ) (hm : ∀ i, |(m i : ℝ) - p i| ≤ R) : m ∈ clowFIntBox p R := by
  unfold clowFIntBox
  rw [Fintype.mem_piFinset]
  intro i
  have h := hm i
  rw [abs_le] at h
  rw [Finset.mem_Icc]
  constructor
  · have : ⌈p i⌉ ≤ m i + R := by
      rw [Int.ceil_le]; push_cast; linarith
    omega
  · have : m i - R ≤ ⌊p i⌋ := by
      rw [Int.le_floor]; push_cast; linarith
    omega

end GelfondSarnak.PisotNumeration
