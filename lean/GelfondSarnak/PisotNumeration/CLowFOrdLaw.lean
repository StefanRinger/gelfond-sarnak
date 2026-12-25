import GelfondSarnak.PisotNumeration.CLowFBase

/-!
# The ordinary direction law, numerically

Paper, c:pisot-lower-elimination (proof): "For a discarded ordinary window weight `p ∈ [M]`
by a smooth density … The individual tests show that both evaluated weights have mean
`1 + O(Q^{-20})`; the mixed tests give target-character means `O(Q^{-20})`. After normalization,
independent `p, p'` satisfy `(p − p') w_{h+u_0} v_i = (x, y) (mod 𝓛)`, `|x| ≤ Q^{-5/4}`,
`|y| ≪ Q^{-η_*}`."

The ordinary law is the ladder weight with `J = W + 2⌊W/10⌋` rungs, Fejér degree
`D = ⌈Q^{η_*}⌉` and power `r = ⌈(d+1)/η_*⌉` (`clowFOrdLaw`). For large `W`:

* `clowF_ord_Z`: the normalization `Z ≥ Q^{F_2/2 − 2d}/2` from the individual test (b);
* `clowF_ord_loc`: the pair law misses the ladder box of size `c₀` with probability
  `≤ 8 (2c₀)^{-2r} Q^{-2}`;
* `clowF_ord_target`: the target-character means are `≤ Q^{-3}` (tests (c), (d)).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The number of rungs `J = W + 2⌊W/10⌋` of the ordinary ladder. -/
def clowFJ (W : ℕ) : ℕ := W + 2 * (W / 10)

variable (β) in
/-- The Fejér degree `D = ⌈Q^{η_*}⌉` of the ordinary law. -/
def clowFDo (W : ℕ) : ℕ := ⌈((β : ℝ) ^ W) ^ csampEtaStar β⌉₊

variable (β) in
/-- The Fejér power `r = ⌈(d+1)/η_*⌉` of the ordinary law. -/
def clowFro : ℕ := ⌈((dimP β : ℝ) + 1) / csampEtaStar β⌉₊

variable (β) in
/-- The ordinary direction law at the velocity `α = w_{h+u_0} v_i`. -/
def clowFOrdLaw (W : ℕ) (α : Fin (dimP β) → ℝ) : FiniteLaw (Fin (clowFm β W + 1)) :=
  clowFLaw (clowFDo β W) (clowFro β) (clowLad (β := β) (clowFJ W)) α (clowFm β W)

/-- The ladder box: `‖p (A^j α)_m‖ ≤ c₀` for all rungs. -/
def clowFOrdBox (c₀ : ℝ) (W : ℕ) (α : Fin (dimP β) → ℝ) {M : ℕ} (p : Fin M) : Prop :=
  ∀ ι, dZ ((drawStep p : ℝ) * dotR (clowLad (β := β) (clowFJ W) ι) α) ≤ c₀

/-- The localization event of the ordinary slot: both draws in the ladder box. -/
def clowFOrdLoc (c₀ : ℝ) (W : ℕ) (α : Fin (dimP β) → ℝ) {M : ℕ} : Set (Fin M × Fin M) :=
  {x | clowFOrdBox c₀ W α x.1 ∧ clowFOrdBox c₀ W α x.2}

/-! ### Sizes -/

theorem clowF_J_le (W : ℕ) : (clowFJ W : ℝ) ≤ 6 / 5 * W := by
  unfold clowFJ
  have h := Nat.div_mul_le_self W 10
  have : ((W / 10 : ℕ) : ℝ) * 10 ≤ W := by exact_mod_cast h
  push_cast
  linarith

theorem clowF_J1_le {W : ℕ} (hW : 1 ≤ W) : ((clowFJ W : ℝ) + 1) ≤ 3 * W := by
  have h := clowF_J_le W
  have : (1 : ℝ) ≤ W := by exact_mod_cast hW
  linarith

theorem clowF_beta_J_le (hβ : 1 < β) (W : ℕ) :
    (β : ℝ) ^ clowFJ W ≤ ((β : ℝ) ^ W) ^ (6 / 5 : ℝ) :=
  clowF_beta_pow_le hβ (clowF_J_le W)

theorem clowF_Do_bounds (hβ : 1 < β) (W : ℕ) (hη : 0 < csampEtaStar β) :
    ((β : ℝ) ^ W) ^ csampEtaStar β ≤ clowFDo β W ∧
      (clowFDo β W : ℝ) ≤ 2 * ((β : ℝ) ^ W) ^ csampEtaStar β := by
  have h1 : (1 : ℝ) ≤ ((β : ℝ) ^ W) ^ csampEtaStar β :=
    Real.one_le_rpow (clowF_Q_ge_one hβ W) hη.le
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ ((β : ℝ) ^ W) ^ csampEtaStar β by linarith)
  unfold clowFDo
  exact ⟨Nat.le_ceil _, by linarith⟩

theorem clowF_ro_mul (hη : 0 < csampEtaStar β) :
    (dimP β : ℝ) + 1 ≤ clowFro β * csampEtaStar β := by
  have h := Nat.le_ceil (((dimP β : ℝ) + 1) / csampEtaStar β)
  unfold clowFro
  rwa [div_le_iff₀ hη] at h

/-- The size of the ladder frequencies: `r (J+1) d D C β^J ≤ Q^{η_* + 13/10}` and
`r (J+1) d D C ≤ Q^{2 η_*}`, for large `W`. -/
theorem clowF_ord_size (hP : IsPisot β) (hd : 2 ≤ dimP β) (C : ℝ) (hC : 0 ≤ C) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
      (clowFro β : ℝ) * ((clowFJ W + 1) * dimP β) * clowFDo β W * C ≤
          ((β : ℝ) ^ W) ^ (2 * csampEtaStar β) ∧
        (clowFro β : ℝ) * ((clowFJ W + 1) * dimP β) * clowFDo β W * C * β ^ clowFJ W ≤
          ((β : ℝ) ^ W) ^ (2 * csampEtaStar β + 6 / 5) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨-, -, -, -, hη, hη1, hd2⟩ := clowF_exps hP hd
  obtain ⟨W₁, hW₁⟩ := clowF_absorb hβ (6 * clowFro β * dimP β * C) 1 hη
  refine ⟨max W₁ 1, fun W hW => ?_⟩
  have hW1 : 1 ≤ W := le_trans (le_max_right _ _) hW
  have hab := hW₁ W (le_trans (le_max_left _ _) hW)
  rw [pow_one] at hab
  set Q := (β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := clowF_Q_ge_one hβ W
  have hQ0 : 0 < Q := by linarith
  have hJ1 := clowF_J1_le hW1
  obtain ⟨-, hD2⟩ := clowF_Do_bounds hβ W hη
  have hr0 : (0 : ℝ) ≤ clowFro β := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ dimP β := Nat.cast_nonneg _
  have h1 : (clowFro β : ℝ) * ((clowFJ W + 1) * dimP β) * clowFDo β W * C ≤ Q ^ (2 * csampEtaStar β) := by
    calc (clowFro β : ℝ) * ((clowFJ W + 1) * dimP β) * clowFDo β W * C
        ≤ (clowFro β : ℝ) * ((3 * W) * dimP β) * (2 * Q ^ csampEtaStar β) * C := by
          gcongr
      _ = (6 * clowFro β * dimP β * C * W) * Q ^ csampEtaStar β := by ring
      _ ≤ Q ^ csampEtaStar β * Q ^ csampEtaStar β :=
          mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg hQ0.le _)
      _ = Q ^ (2 * csampEtaStar β) := by rw [clowF_rpow_mul hQ0]; ring_nf
  refine ⟨h1, ?_⟩
  calc (clowFro β : ℝ) * ((clowFJ W + 1) * dimP β) * clowFDo β W * C * β ^ clowFJ W
      ≤ Q ^ (2 * csampEtaStar β) * Q ^ (6 / 5 : ℝ) :=
        mul_le_mul h1 (clowF_beta_J_le hβ W) (by positivity) (Real.rpow_nonneg hQ0.le _)
    _ = _ := clowF_rpow_mul hQ0 _ _

/-! ### The normalization -/

/-- Paper, c:pisot-lower-elimination (proof): the normalization of the ordinary weight from the
individual test (b). -/
theorem clowF_ord_Z (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ α : Fin (dimP β) → ℝ,
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ ((β : ℝ) ^ W) ^ (200 * dimP β) →
        ((β : ℝ) ^ W) ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ dZ (dotR k α)) →
      ((β : ℝ) ^ W) ^ ((csampF2 β : ℝ) / 2 - 2 * dimP β) / 2 ≤
        clowZ (clowFDo β W) (clowFro β) (clowLad (β := β) (clowFJ W)) α (clowFm β W + 1) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  obtain ⟨Cn, hCn, hnorm⟩ := clow_lad_norm_bound hP
  obtain ⟨W₁, hW₁⟩ := clowF_ord_size hP hd Cn hCn.le
  obtain ⟨W₂, hW₂⟩ := clowF_absorb_const hβ 5 (show (0 : ℝ) < 69 / 100 by norm_num)
  refine ⟨max W₁ W₂, fun W hW α htest => ?_⟩
  set Q := (β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := clowF_Q_ge_one hβ W
  have hQ0 : 0 < Q := by linarith
  have h5 := hW₂ W (le_trans (le_max_right _ _) hW)
  obtain ⟨-, hX⟩ := hW₁ W (le_trans (le_max_left _ _) hW)
  set D := clowFDo β W
  set r := clowFro β
  set J := clowFJ W
  set X : ℝ := (r : ℝ) * ((J + 1) * dimP β) * D * Cn * β ^ J with hXdef
  have hX' : X ≤ Q ^ (131 / 100 : ℝ) :=
    hX.trans (clowF_rpow_mono hQ1 (by linarith))
  set B : ℕ := ⌈X⌉₊ with hBdef
  have hX0 : 0 ≤ X := by positivity
  have hBX : (B : ℝ) < X + 1 := Nat.ceil_lt_add_one hX0
  have hB2 : 2 * (B : ℝ) + 1 ≤ Q ^ (2 : ℝ) := by
    have h131 : (1 : ℝ) ≤ Q ^ (131 / 100 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
    calc 2 * (B : ℝ) + 1 ≤ 5 * Q ^ (131 / 100 : ℝ) := by linarith
      _ ≤ Q ^ (69 / 100 : ℝ) * Q ^ (131 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hQ0.le _)
      _ = Q ^ (2 : ℝ) := by rw [clowF_rpow_mul hQ0]; norm_num
  have hgap : 0 < Q ^ (-(10 * (dimP β : ℝ) * csampF1 β)) := Real.rpow_pos_of_pos hQ0 _
  have hBb : ∀ (a : (Fin (J + 1) × Fin (dimP β)) × Fin r → Fin D) i,
      |clowFreq (clowLad (β := β) J) a i| ≤ B := by
    intro a i
    have h1 := hnorm D r J a i
    have h2 : |(clowFreq (clowLad (β := β) J) a i : ℝ)| ≤ (B : ℝ) := h1.trans (Nat.le_ceil X)
    exact_mod_cast h2
  have htest' : ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ 2 * (B : ℤ)) →
      Q ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ dZ (dotR k α) := by
    intro k hk hki
    refine htest k hk ?_
    have hk2 : (‖k‖ : ℝ) ≤ 2 * B := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Int.norm_eq_abs]
      exact_mod_cast hki i
    calc (‖k‖ : ℝ) ≤ 2 * B := hk2
      _ ≤ Q ^ (2 : ℝ) := by linarith
      _ = Q ^ (2 : ℕ) := by norm_cast
      _ ≤ Q ^ (200 * dimP β) := pow_le_pow_right₀ hQ1 (by omega)
  have hZ := clow_lad_Z_lower D r J (by
      unfold D clowFDo; exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos hQ0 _)) α
    (clowFm β W + 1) B hgap hBb htest'
  -- the size of the main term
  obtain ⟨hM1, -⟩ := clowFm_bounds hβ W
  have hBd : (2 * (B : ℝ) + 1) ^ dimP β ≤ Q ^ (2 * (dimP β : ℝ)) := by
    calc (2 * (B : ℝ) + 1) ^ dimP β ≤ (Q ^ (2 : ℝ)) ^ dimP β :=
          pow_le_pow_left₀ (by positivity) hB2 _
      _ = Q ^ (2 * (dimP β : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
  have hmain : Q ^ ((csampF2 β : ℝ) / 2 - 2 * dimP β) ≤
      ((clowFm β W + 1 : ℕ) : ℝ) / (2 * B + 1) ^ dimP β := by
    rw [le_div_iff₀ (by positivity)]
    calc Q ^ ((csampF2 β : ℝ) / 2 - 2 * dimP β) * (2 * B + 1) ^ dimP β
        ≤ Q ^ ((csampF2 β : ℝ) / 2 - 2 * dimP β) * Q ^ (2 * (dimP β : ℝ)) :=
          mul_le_mul_of_nonneg_left hBd (Real.rpow_nonneg hQ0.le _)
      _ = Q ^ ((csampF2 β : ℝ) / 2) := by rw [clowF_rpow_mul hQ0]; ring_nf
      _ ≤ _ := by push_cast; exact hM1
  have hinv : 1 / (2 * Q ^ (-(10 * (dimP β : ℝ) * csampF1 β))) ≤
      Q ^ ((csampF2 β : ℝ) / 2 - 2 * dimP β) / 2 := by
    rw [Real.rpow_neg hQ0.le, one_div, mul_inv, inv_inv]
    have : Q ^ (10 * (dimP β : ℝ) * csampF1 β) ≤ Q ^ ((csampF2 β : ℝ) / 2 - 2 * dimP β) := by
      refine clowF_rpow_mono hQ1 ?_
      rw [hF2]
      have hF1p : (1 : ℝ) ≤ csampF1 β := by
        rw [hF1, hB1]; nlinarith
      nlinarith
    linarith
  linarith

/-! ### Localization -/

open Classical in
/-- Paper, c:pisot-lower-elimination (proof): the ordinary pair law misses the ladder box with
probability `O(Q^{-2})`. -/
theorem clowF_ord_loc (hP : IsPisot β) (hd : 2 ≤ dimP β) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ α : Fin (dimP β) → ℝ,
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ ((β : ℝ) ^ W) ^ (200 * dimP β) →
        ((β : ℝ) ^ W) ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ dZ (dotR k α)) →
      ((clowFOrdLaw β W α).prod (clowFOrdLaw β W α)).real
          (fun x => if x ∈ clowFOrdLoc c₀ W α then 0 else 1) ≤
        8 * (1 / (2 * c₀)) ^ (2 * clowFro β) * ((β : ℝ) ^ W) ^ (-2 : ℝ) := by
  classical
  have hβ : 1 < β := hP.2.1
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  obtain ⟨W₀, hW₀⟩ := clowF_ord_Z hP hd
  refine ⟨W₀, fun W hW α htest => ?_⟩
  set Q := (β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := clowF_Q_ge_one hβ W
  have hQ0 : 0 < Q := by linarith
  set e : ℝ := (csampF2 β : ℝ) / 2 - 2 * dimP β with he
  have hZ := hW₀ W hW α htest
  have hZ0 : 0 < clowZ (clowFDo β W) (clowFro β) (clowLad (β := β) (clowFJ W)) α
      (clowFm β W + 1) := lt_of_lt_of_le (by positivity) hZ
  have hlaw : clowFOrdLaw β W α = clowLaw (clowFDo β W) (clowFro β) (clowLad (β := β) (clowFJ W))
      α (clowFm β W + 1) hZ0 := clowFLaw_eq _ _ _ _ _ hZ0
  obtain ⟨hD1, -⟩ := clowF_Do_bounds hβ W hη
  have hD0 : 0 < clowFDo β W := by
    have : (0 : ℝ) < clowFDo β W := lt_of_lt_of_le (Real.rpow_pos_of_pos hQ0 _) hD1
    exact_mod_cast this
  have hpb := clow_lad_pair_bad (clowFDo β W) (clowFro β) (clowFJ W) hD0 α (clowFm β W + 1)
    hZ0 hc₀
  rw [hlaw]
  refine le_trans ?_ (hpb.trans ?_)
  · refine FiniteLaw.real_mono _ fun x => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · norm_num
    · exact (h1 h2).elim
    · exact le_rfl
  -- numerics
  obtain ⟨-, hM2⟩ := clowFm_bounds hβ W
  have hrη := clowF_ro_mul (β := β) hη
  have hc2 : (0 : ℝ) ≤ 1 / (2 * c₀) := by positivity
  have hDpos : (0 : ℝ) < clowFDo β W := by exact_mod_cast hD0
  have hQη : 0 < Q ^ csampEtaStar β := Real.rpow_pos_of_pos hQ0 _
  have h1 : 1 / (2 * clowFDo β W * c₀) ≤ 1 / (2 * c₀) * Q ^ (-csampEtaStar β) := by
    rw [Real.rpow_neg hQ0.le, show 1 / (2 * c₀) * (Q ^ csampEtaStar β)⁻¹ =
      1 / (2 * c₀ * Q ^ csampEtaStar β) by field_simp]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have := mul_le_mul_of_nonneg_left hD1 (show (0 : ℝ) ≤ 2 * c₀ by positivity)
    linarith
  have hpowQ : (Q ^ (-csampEtaStar β)) ^ (2 * clowFro β) = Q ^ (-csampEtaStar β * ((2 * clowFro β : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (Q ^ (-csampEtaStar β)) (2 * clowFro β), ← Real.rpow_mul hQ0.le]
  have hexp : -csampEtaStar β * ((2 * clowFro β : ℕ) : ℝ) ≤ -(2 * ((dimP β : ℝ) + 1)) := by
    push_cast; linarith
  have hfac : (1 / (2 * clowFDo β W * c₀)) ^ (2 * clowFro β) ≤
      (1 / (2 * c₀)) ^ (2 * clowFro β) * Q ^ (-(2 * ((dimP β : ℝ) + 1))) := by
    calc (1 / (2 * clowFDo β W * c₀)) ^ (2 * clowFro β) ≤ (1 / (2 * c₀) * Q ^ (-csampEtaStar β)) ^ (2 * clowFro β) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = (1 / (2 * c₀)) ^ (2 * clowFro β) * (Q ^ (-csampEtaStar β)) ^ (2 * clowFro β) := mul_pow _ _ _
      _ ≤ _ := by
          rw [hpowQ]
          exact mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 hexp) (pow_nonneg hc2 _)
  have hMZ : ((clowFm β W + 1 : ℕ) : ℝ) / clowZ (clowFDo β W) (clowFro β)
      (clowLad (β := β) (clowFJ W)) α (clowFm β W + 1) ≤ 4 * Q ^ (2 * (dimP β : ℝ)) := by
    rw [div_le_iff₀ hZ0]
    calc ((clowFm β W + 1 : ℕ) : ℝ) ≤ 2 * Q ^ ((csampF2 β : ℝ) / 2) := by push_cast; exact hM2
      _ = 4 * Q ^ (2 * (dimP β : ℝ)) * (Q ^ e / 2) := by
          rw [show 4 * Q ^ (2 * (dimP β : ℝ)) * (Q ^ e / 2) = 2 * (Q ^ (2 * (dimP β : ℝ)) * Q ^ e)
            by ring, clowF_rpow_mul hQ0, he]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)
  calc 2 * (((clowFm β W + 1 : ℕ) : ℝ) * (1 / (2 * clowFDo β W * c₀)) ^ (2 * clowFro β) /
        clowZ (clowFDo β W) (clowFro β) (clowLad (β := β) (clowFJ W)) α (clowFm β W + 1))
      = 2 * (((clowFm β W + 1 : ℕ) : ℝ) / clowZ (clowFDo β W) (clowFro β)
          (clowLad (β := β) (clowFJ W)) α (clowFm β W + 1)) *
          (1 / (2 * clowFDo β W * c₀)) ^ (2 * clowFro β) := by ring
    _ ≤ 2 * (4 * Q ^ (2 * (dimP β : ℝ))) * ((1 / (2 * c₀)) ^ (2 * clowFro β) *
          Q ^ (-(2 * ((dimP β : ℝ) + 1)))) := by gcongr
    _ = 8 * (1 / (2 * c₀)) ^ (2 * clowFro β) * (Q ^ (2 * (dimP β : ℝ)) *
          Q ^ (-(2 * ((dimP β : ℝ) + 1)))) := by ring
    _ = 8 * (1 / (2 * c₀)) ^ (2 * clowFro β) * Q ^ (-2 : ℝ) := by
        rw [clowF_rpow_mul hQ0]; ring_nf

/-! ### Target means -/

/-- Paper, c:pisot-lower-elimination (proof): the target-character means of the ordinary law
are `≤ Q^{-3}`, from the individual test at `R_*` and the mixed test (d). -/
theorem clowF_ord_target (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW β ε N → ∀ α : Fin (dimP β) → ℝ,
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ β ε N ^ (200 * dimP β) →
        csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ dZ (dotR k α)) →
      ∀ y : ℝ, csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ dZ y →
      (∀ k : Fin (dimP β) → ℤ, CSampSepRange (β := β) ε N k →
        csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ dZ (dotR k α + y)) →
      ‖(clowFOrdLaw β (csampW β ε N) α).complex (fun p => ePhase ((drawStep p : ℝ) * y))‖ ≤
        csampQ β ε N ^ (-3 : ℝ) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  obtain ⟨W₁, hW₁⟩ := clowF_ord_Z hP hd
  obtain ⟨Cξ, hCξ, hsep⟩ := clow_lad_sepRange hP
  obtain ⟨W₂, hW₂⟩ := clowF_ord_size hP hd Cξ hCξ.le
  refine ⟨max W₁ W₂, fun ε N hW α htest y h0 hmix => ?_⟩
  set W := csampW β ε N
  set Q := csampQ β ε N with hQ
  have hQW : Q = (β : ℝ) ^ W := rfl
  have hQ1 : 1 ≤ Q := clowF_Q_ge_one hβ W
  have hQ0 : 0 < Q := by linarith
  set e : ℝ := (csampF2 β : ℝ) / 2 - 2 * dimP β with he
  have hZ := hW₁ W (le_trans (le_max_left _ _) hW) α htest
  have hZ0 : 0 < clowZ (clowFDo β W) (clowFro β) (clowLad (β := β) (clowFJ W)) α
      (clowFm β W + 1) := lt_of_lt_of_le (by rw [← hQW]; positivity) hZ
  have hlaw : clowFOrdLaw β W α = clowLaw (clowFDo β W) (clowFro β) (clowLad (β := β) (clowFJ W))
      α (clowFm β W + 1) hZ0 := clowFLaw_eq _ _ _ _ _ hZ0
  obtain ⟨hs1, hs2⟩ := hW₂ W (le_trans (le_max_right _ _) hW)
  have hgap : 0 < Q ^ (-(10 * (dimP β : ℝ) * csampF1 β)) := Real.rpow_pos_of_pos hQ0 _
  rw [hlaw]
  refine (clowLaw_char _ _ _ _ _ hZ0 y hgap fun a b => ?_).trans ?_
  · by_cases hab : clowFreq (clowLad (β := β) (clowFJ W)) a = clowFreq (clowLad (clowFJ W)) b
    · rw [hab, sub_self]
      have : dotR (0 : Fin (dimP β) → ℤ) α = 0 := by unfold dotR; simp
      rw [this, zero_add]; exact h0
    · refine hmix _ (hsep ε N _ _ _ a b hab ?_ ?_)
      · refine hs2.trans (clowF_rpow_mono hQ1 ?_)
        linarith
      · exact hs1
  · rw [← hQW] at hZ
    rw [div_le_iff₀ hZ0, Real.rpow_neg hQ0.le (10 * _ * _), one_div, mul_inv, inv_inv]
    calc 2⁻¹ * Q ^ (10 * (dimP β : ℝ) * csampF1 β) ≤ Q ^ (-3 : ℝ) * (Q ^ e / 2) := by
          rw [show Q ^ (-3 : ℝ) * (Q ^ e / 2) = 2⁻¹ * Q ^ (-3 + e) by
            rw [← clowF_rpow_mul hQ0]; ring]
          refine mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 ?_) (by norm_num)
          rw [he, hF2]
          have hF1p : (1 : ℝ) ≤ csampF1 β := by rw [hF1, hB1]; nlinarith
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (Real.rpow_nonneg hQ0.le _)

end GelfondSarnak.PisotNumeration
