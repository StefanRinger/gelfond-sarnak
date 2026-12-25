import GelfondSarnak.PisotNumeration.CLowFBase
import GelfondSarnak.PisotNumeration.CLowCentLaw

/-!
# The central direction law, numerically

Paper, c:pisot-lower-elimination (proof): "For the central slot of group `i` use the same
construction on the `d−1` coordinates of `x = t w_c v_i` with Fejér degree `Q^{B_1+1}`; the
tests (a), (e) give the normalization and the target means, and the pair displacement satisfies
`‖(p − p') w_c v_i‖ ≤ Q^{-B_1}` (mod `ℤ^{d−1}`) outside probability `O(Q^{-2})`."

The central law is the Fejér-power weight on the coordinate rows of `ℤ^{d−1}` at the velocity
`α = n_c v_i` (`n_c = N_β^{M_0 − b_0}`), with degree `D = ⌈Q^{B_1+1}⌉` and power
`r = d (B_1 + 2) + 1` (`clowFCentLaw`). For large `W`:

* `clowF_cent_Z`: the normalization `Z ≥ Q^{F_2/2 − (B_1+2) d}/2` from test (a);
* `clowF_cent_loc`: the pair law misses the central box of size `Q^{-B_1}` with probability
  `≤ 8 Q^{-2}`;
* `clowF_cent_target`: the target-character means are `≤ Q^{-3}` (tests (b) at `R_*`, (e)).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- The Fejér degree `D = ⌈Q^{B_1+1}⌉` of the central law. -/
def clowFDc (W : ℕ) : ℕ := ⌈((β : ℝ) ^ W) ^ ((csampB1 β : ℝ) + 1)⌉₊

variable (β) in
/-- The Fejér power `r = d (B_1 + 2) + 1` of the central law. -/
def clowFrc : ℕ := dimP β * (csampB1 β + 2) + 1

variable (β) in
/-- The central direction law at the velocity `α = n_c v_i`. -/
def clowFCentLaw (W : ℕ) (α : Fin (dimP β - 1) → ℝ) : FiniteLaw (Fin (clowFm β W + 1)) :=
  clowFLaw (clowFDc β W) (clowFrc β) (clowCentRow (dimP β - 1)) α (clowFm β W)

/-- The central box: `‖p α_m‖ ≤ c₀` for all coordinates. -/
def clowFCentBox {n : ℕ} (c₀ : ℝ) (α : Fin n → ℝ) {M : ℕ} (p : Fin M) : Prop :=
  ∀ m, dZ ((drawStep p : ℝ) * dotR (clowCentRow n m) α) ≤ c₀

/-- The localization event of the central slot: both draws in the central box. -/
def clowFCentLoc {n : ℕ} (c₀ : ℝ) (α : Fin n → ℝ) {M : ℕ} : Set (Fin M × Fin M) :=
  {x | clowFCentBox c₀ α x.1 ∧ clowFCentBox c₀ α x.2}

/-! ### Sizes -/

theorem clowF_Dc_bounds (hβ : 1 < β) (W : ℕ) :
    ((β : ℝ) ^ W) ^ ((csampB1 β : ℝ) + 1) ≤ clowFDc β W ∧
      (clowFDc β W : ℝ) ≤ 2 * ((β : ℝ) ^ W) ^ ((csampB1 β : ℝ) + 1) := by
  have h1 : (1 : ℝ) ≤ ((β : ℝ) ^ W) ^ ((csampB1 β : ℝ) + 1) :=
    Real.one_le_rpow (clowF_Q_ge_one hβ W) (by positivity)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ ((β : ℝ) ^ W) ^ ((csampB1 β : ℝ) + 1) by linarith)
  unfold clowFDc
  exact ⟨Nat.le_ceil _, by linarith⟩

theorem clowF_Dc_pos (hβ : 1 < β) (W : ℕ) : 0 < clowFDc β W := by
  have h := (clowF_Dc_bounds hβ W).1
  have h1 : (0 : ℝ) < ((β : ℝ) ^ W) ^ ((csampB1 β : ℝ) + 1) :=
    Real.rpow_pos_of_pos (by linarith [clowF_Q_ge_one hβ W]) _
  have : (0 : ℝ) < clowFDc β W := lt_of_lt_of_le h1 h
  exact_mod_cast this

/-- The central frequencies are bounded by `B = r D` with `2B + 1 ≤ Q^{B_1+2}` for large `W`. -/
theorem clowF_cent_size (hP : IsPisot β) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
      2 * ((clowFrc β * clowFDc β W : ℕ) : ℝ) + 1 ≤ ((β : ℝ) ^ W) ^ ((csampB1 β : ℝ) + 2) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨W₁, hW₁⟩ := clowF_absorb_const hβ (5 * clowFrc β + 1) (show (0 : ℝ) < 1 by norm_num)
  refine ⟨W₁, fun W hW => ?_⟩
  have hab := hW₁ W hW
  rw [Real.rpow_one] at hab
  obtain ⟨-, hD2⟩ := clowF_Dc_bounds hβ W
  set Q := (β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := clowF_Q_ge_one hβ W
  have hQ0 : 0 < Q := by linarith
  have hr0 : (0 : ℝ) ≤ clowFrc β := Nat.cast_nonneg _
  have hQB : (1 : ℝ) ≤ Q ^ ((csampB1 β : ℝ) + 1) := Real.one_le_rpow hQ1 (by positivity)
  push_cast
  calc 2 * ((clowFrc β : ℝ) * clowFDc β W) + 1
      ≤ 2 * ((clowFrc β : ℝ) * (2 * Q ^ ((csampB1 β : ℝ) + 1))) + Q ^ ((csampB1 β : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left hD2 hr0
        linarith
    _ ≤ (5 * clowFrc β + 1) * Q ^ ((csampB1 β : ℝ) + 1) := by nlinarith
    _ ≤ Q * Q ^ ((csampB1 β : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg hQ0.le _)
    _ = Q ^ ((csampB1 β : ℝ) + 2) := by
        rw [← Real.rpow_one_add' hQ0.le (by positivity)]; ring_nf

/-! ### The normalization -/

/-- Paper, c:pisot-lower-elimination (proof): the normalization of the central weight from the
individual test (a). -/
theorem clowF_cent_Z (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ α : Fin (dimP β - 1) → ℝ,
      (∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ ((β : ℝ) ^ W) ^ csampF1 β →
        ((β : ℝ) ^ W) ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ dZ (dotR k α)) →
      ((β : ℝ) ^ W) ^ ((csampF2 β : ℝ) / 2 - ((csampB1 β : ℝ) + 2) * dimP β) / 2 ≤
        clowZ (clowFDc β W) (clowFrc β) (clowCentRow (dimP β - 1)) α (clowFm β W + 1) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  obtain ⟨W₁, hW₁⟩ := clowF_cent_size hP
  refine ⟨W₁, fun W hW α htest => ?_⟩
  set Q := (β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := clowF_Q_ge_one hβ W
  have hQ0 : 0 < Q := by linarith
  have hB1p : (1 : ℝ) ≤ csampB1 β := by rw [hB1]; nlinarith
  have hF1B : (csampB1 β : ℝ) + 2 ≤ csampF1 β := by rw [hF1]; nlinarith
  have hF1p : (1 : ℝ) ≤ csampF1 β := by linarith
  set B : ℕ := clowFrc β * clowFDc β W with hBdef
  have hB2 : 2 * (B : ℝ) + 1 ≤ Q ^ ((csampB1 β : ℝ) + 2) := hW₁ W hW
  have hgap : 0 < Q ^ (-(10 * (dimP β : ℝ) * csampF1 β)) := Real.rpow_pos_of_pos hQ0 _
  have hBb : ∀ (a : Fin (dimP β - 1) × Fin (clowFrc β) → Fin (clowFDc β W)) i,
      |clowFreq (clowCentRow (dimP β - 1)) a i| ≤ B := by
    intro a i
    have h1 := clow_cent_freq_bound a i
    have h2 : |(clowFreq (clowCentRow (dimP β - 1)) a i : ℝ)| ≤ (B : ℝ) := by
      rw [hBdef]; push_cast; exact h1
    exact_mod_cast h2
  have hZ := clow_weight_norm_lower (clowFDc β W) (clowFrc β) (clowF_Dc_pos hβ W)
    (clowCentRow (dimP β - 1)) α (clowFm β W + 1) hgap B hBb fun a b hab => by
      refine htest _ (sub_ne_zero.2 hab) ?_
      have hk2 : (‖clowFreq (clowCentRow (dimP β - 1)) a - clowFreq (clowCentRow _) b‖ : ℝ) ≤
          2 * B := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        rw [Int.norm_eq_abs]
        have h1 := hBb a i
        have h2 := hBb b i
        have : |(clowFreq (clowCentRow (dimP β - 1)) a - clowFreq (clowCentRow _) b) i| ≤
            2 * (B : ℤ) := by
          simp only [Pi.sub_apply]
          rw [abs_le] at h1 h2 ⊢
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        exact_mod_cast this
      calc _ ≤ 2 * (B : ℝ) := hk2
        _ ≤ Q ^ ((csampB1 β : ℝ) + 2) := by linarith
        _ ≤ Q ^ (csampF1 β : ℝ) := clowF_rpow_mono hQ1 hF1B
        _ = Q ^ csampF1 β := Real.rpow_natCast _ _
  -- the size of the main term
  obtain ⟨hM1, -⟩ := clowFm_bounds hβ W
  have hn : ((dimP β - 1 : ℕ) : ℝ) ≤ dimP β := by
    have : dimP β - 1 ≤ dimP β := Nat.sub_le _ _
    exact_mod_cast this
  have hBd : (2 * (B : ℝ) + 1) ^ (dimP β - 1) ≤ Q ^ (((csampB1 β : ℝ) + 2) * dimP β) := by
    calc (2 * (B : ℝ) + 1) ^ (dimP β - 1) ≤ (Q ^ ((csampB1 β : ℝ) + 2)) ^ (dimP β - 1) :=
          pow_le_pow_left₀ (by positivity) hB2 _
      _ = Q ^ (((csampB1 β : ℝ) + 2) * ((dimP β - 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
      _ ≤ _ := clowF_rpow_mono hQ1 (mul_le_mul_of_nonneg_left hn (by positivity))
  have hmain : Q ^ ((csampF2 β : ℝ) / 2 - ((csampB1 β : ℝ) + 2) * dimP β) ≤
      ((clowFm β W + 1 : ℕ) : ℝ) / (2 * B + 1) ^ (dimP β - 1) := by
    rw [le_div_iff₀ (by positivity)]
    calc Q ^ ((csampF2 β : ℝ) / 2 - ((csampB1 β : ℝ) + 2) * dimP β) * (2 * B + 1) ^ (dimP β - 1)
        ≤ Q ^ ((csampF2 β : ℝ) / 2 - ((csampB1 β : ℝ) + 2) * dimP β) *
            Q ^ (((csampB1 β : ℝ) + 2) * dimP β) :=
          mul_le_mul_of_nonneg_left hBd (Real.rpow_nonneg hQ0.le _)
      _ = Q ^ ((csampF2 β : ℝ) / 2) := by rw [clowF_rpow_mul hQ0]; ring_nf
      _ ≤ _ := by push_cast; exact hM1
  have hinv : 1 / (2 * Q ^ (-(10 * (dimP β : ℝ) * csampF1 β))) ≤
      Q ^ ((csampF2 β : ℝ) / 2 - ((csampB1 β : ℝ) + 2) * dimP β) / 2 := by
    rw [Real.rpow_neg hQ0.le, one_div, mul_inv, inv_inv]
    have : Q ^ (10 * (dimP β : ℝ) * csampF1 β) ≤
        Q ^ ((csampF2 β : ℝ) / 2 - ((csampB1 β : ℝ) + 2) * dimP β) := by
      refine clowF_rpow_mono hQ1 ?_
      rw [hF2]
      nlinarith [mul_le_mul_of_nonneg_left hF1B (show (0 : ℝ) ≤ dimP β by linarith)]
    linarith
  have hZ' : (((clowFm β W + 1 : ℕ) : ℝ) / (2 * B + 1) ^ (dimP β - 1) -
      1 / (2 * Q ^ (-(10 * (dimP β : ℝ) * csampF1 β)))) ≤
      clowZ (clowFDc β W) (clowFrc β) (clowCentRow (dimP β - 1)) α (clowFm β W + 1) := hZ
  linarith

/-! ### Localization -/

open Classical in
/-- Paper, c:pisot-lower-elimination (proof): the central pair law misses the central box of
size `Q^{-B_1}` with probability `O(Q^{-2})`. -/
theorem clowF_cent_loc (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ α : Fin (dimP β - 1) → ℝ,
      (∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ ((β : ℝ) ^ W) ^ csampF1 β →
        ((β : ℝ) ^ W) ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ dZ (dotR k α)) →
      ((clowFCentLaw β W α).prod (clowFCentLaw β W α)).real
          (fun x => if x ∈ clowFCentLoc (((β : ℝ) ^ W) ^ (-(csampB1 β : ℝ))) α then 0 else 1) ≤
        8 * ((β : ℝ) ^ W) ^ (-2 : ℝ) := by
  classical
  have hβ : 1 < β := hP.2.1
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  obtain ⟨W₀, hW₀⟩ := clowF_cent_Z hP hd
  refine ⟨W₀, fun W hW α htest => ?_⟩
  set Q := (β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := clowF_Q_ge_one hβ W
  have hQ0 : 0 < Q := by linarith
  set e : ℝ := (csampF2 β : ℝ) / 2 - ((csampB1 β : ℝ) + 2) * dimP β with he
  have hZ := hW₀ W hW α htest
  have hZ0 : 0 < clowZ (clowFDc β W) (clowFrc β) (clowCentRow (dimP β - 1)) α
      (clowFm β W + 1) := lt_of_lt_of_le (by positivity) hZ
  have hlaw : clowFCentLaw β W α = clowLaw (clowFDc β W) (clowFrc β) (clowCentRow (dimP β - 1))
      α (clowFm β W + 1) hZ0 := clowFLaw_eq _ _ _ _ _ hZ0
  have hc₀ : 0 < Q ^ (-(csampB1 β : ℝ)) := Real.rpow_pos_of_pos hQ0 _
  have hpb := @clowLaw_pair_far _ _ _ (fun _ => Fintype.decidableForallFintype) _
    (clowLaw_far (clowFDc β W) (clowFrc β) (clowF_Dc_pos hβ W)
      (clowCentRow (dimP β - 1)) α (clowFm β W + 1) hZ0 hc₀)
  rw [hlaw]
  refine le_trans ?_ (hpb.trans ?_)
  · refine FiniteLaw.real_mono _ fun x => ?_
    by_cases h1 : x ∈ clowFCentLoc (Q ^ (-(csampB1 β : ℝ))) α
    · rw [if_pos h1]
      split_ifs <;> norm_num
    · rw [if_neg h1]
      split_ifs with h2
      · exact absurd h2 h1
      · exact le_rfl
  -- numerics
  obtain ⟨-, hM2⟩ := clowFm_bounds hβ W
  obtain ⟨hD1, -⟩ := clowF_Dc_bounds hβ W
  have hDpos : (0 : ℝ) < clowFDc β W := by exact_mod_cast clowF_Dc_pos hβ W
  have h2Q : Q ≤ 2 * clowFDc β W * Q ^ (-(csampB1 β : ℝ)) := by
    have h1 : Q = Q ^ ((csampB1 β : ℝ) + 1) * Q ^ (-(csampB1 β : ℝ)) := by
      rw [clowF_rpow_mul hQ0]; ring_nf; rw [Real.rpow_one]
    have h2 := mul_le_mul_of_nonneg_right hD1 hc₀.le
    nlinarith
  have h1 : 1 / (2 * clowFDc β W * Q ^ (-(csampB1 β : ℝ))) ≤ Q ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le hQ0 h2Q
  have hpowQ : (Q ^ (-1 : ℝ)) ^ (2 * clowFrc β) = Q ^ (-1 * ((2 * clowFrc β : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (Q ^ (-1 : ℝ)) (2 * clowFrc β), ← Real.rpow_mul hQ0.le]
  have hexp : -1 * ((2 * clowFrc β : ℕ) : ℝ) ≤ -(((csampB1 β : ℝ) + 2) * dimP β) - 2 := by
    unfold clowFrc; push_cast; nlinarith
  have hfac : (1 / (2 * clowFDc β W * Q ^ (-(csampB1 β : ℝ)))) ^ (2 * clowFrc β) ≤
      Q ^ (-(((csampB1 β : ℝ) + 2) * dimP β) - 2) := by
    calc (1 / (2 * clowFDc β W * Q ^ (-(csampB1 β : ℝ)))) ^ (2 * clowFrc β)
        ≤ (Q ^ (-1 : ℝ)) ^ (2 * clowFrc β) := pow_le_pow_left₀ (by positivity) h1 _
      _ ≤ _ := by rw [hpowQ]; exact clowF_rpow_mono hQ1 hexp
  have hMZ : ((clowFm β W + 1 : ℕ) : ℝ) / clowZ (clowFDc β W) (clowFrc β)
      (clowCentRow (dimP β - 1)) α (clowFm β W + 1) ≤
        4 * Q ^ (((csampB1 β : ℝ) + 2) * dimP β) := by
    rw [div_le_iff₀ hZ0]
    calc ((clowFm β W + 1 : ℕ) : ℝ) ≤ 2 * Q ^ ((csampF2 β : ℝ) / 2) := by push_cast; exact hM2
      _ = 4 * Q ^ (((csampB1 β : ℝ) + 2) * dimP β) * (Q ^ e / 2) := by
          rw [show 4 * Q ^ (((csampB1 β : ℝ) + 2) * dimP β) * (Q ^ e / 2) =
            2 * (Q ^ (((csampB1 β : ℝ) + 2) * dimP β) * Q ^ e) by ring, clowF_rpow_mul hQ0, he]
          ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)
  calc 2 * (((clowFm β W + 1 : ℕ) : ℝ) *
        (1 / (2 * clowFDc β W * Q ^ (-(csampB1 β : ℝ)))) ^ (2 * clowFrc β) /
        clowZ (clowFDc β W) (clowFrc β) (clowCentRow (dimP β - 1)) α (clowFm β W + 1))
      = 2 * (((clowFm β W + 1 : ℕ) : ℝ) / clowZ (clowFDc β W) (clowFrc β)
          (clowCentRow (dimP β - 1)) α (clowFm β W + 1)) *
          (1 / (2 * clowFDc β W * Q ^ (-(csampB1 β : ℝ)))) ^ (2 * clowFrc β) := by ring
    _ ≤ 2 * (4 * Q ^ (((csampB1 β : ℝ) + 2) * dimP β)) *
          Q ^ (-(((csampB1 β : ℝ) + 2) * dimP β) - 2) := by gcongr
    _ = 8 * (Q ^ (((csampB1 β : ℝ) + 2) * dimP β) *
          Q ^ (-(((csampB1 β : ℝ) + 2) * dimP β) - 2)) := by ring
    _ = 8 * Q ^ (-2 : ℝ) := by rw [clowF_rpow_mul hQ0]; ring_nf

/-! ### Target means -/

/-- Paper, c:pisot-lower-elimination (proof): the target-character means of the central law
are `≤ Q^{-3}`, from the individual test at `R_*` and the mixed test (e). -/
theorem clowF_cent_target (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ α : Fin (dimP β - 1) → ℝ,
      (∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ ((β : ℝ) ^ W) ^ csampF1 β →
        ((β : ℝ) ^ W) ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ dZ (dotR k α)) →
      ∀ y : ℝ, ((β : ℝ) ^ W) ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ dZ y →
      (∀ k : Fin (dimP β - 1) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ ((β : ℝ) ^ W) ^ csampF1 β →
        ((β : ℝ) ^ W) ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤ dZ (dotR k α + y)) →
      ‖(clowFCentLaw β W α).complex (fun p => ePhase ((drawStep p : ℝ) * y))‖ ≤
        ((β : ℝ) ^ W) ^ (-3 : ℝ) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  obtain ⟨W₁, hW₁⟩ := clowF_cent_Z hP hd
  obtain ⟨W₂, hW₂⟩ := clowF_cent_size hP
  refine ⟨max W₁ W₂, fun W hW α htest y h0 hmix => ?_⟩
  set Q := (β : ℝ) ^ W with hQ
  have hQ1 : 1 ≤ Q := clowF_Q_ge_one hβ W
  have hQ0 : 0 < Q := by linarith
  have hB1p : (1 : ℝ) ≤ csampB1 β := by rw [hB1]; nlinarith
  have hF1B : (csampB1 β : ℝ) + 2 ≤ csampF1 β := by rw [hF1]; nlinarith
  set e : ℝ := (csampF2 β : ℝ) / 2 - ((csampB1 β : ℝ) + 2) * dimP β with he
  have hZ := hW₁ W (le_trans (le_max_left _ _) hW) α htest
  have hZ0 : 0 < clowZ (clowFDc β W) (clowFrc β) (clowCentRow (dimP β - 1)) α
      (clowFm β W + 1) := lt_of_lt_of_le (by positivity) hZ
  have hlaw : clowFCentLaw β W α = clowLaw (clowFDc β W) (clowFrc β) (clowCentRow (dimP β - 1))
      α (clowFm β W + 1) hZ0 := clowFLaw_eq _ _ _ _ _ hZ0
  have hB2 := hW₂ W (le_trans (le_max_right _ _) hW)
  have hgap : 0 < Q ^ (-(10 * (dimP β : ℝ) * csampF1 β)) := Real.rpow_pos_of_pos hQ0 _
  rw [hlaw]
  refine (clowLaw_char _ _ _ _ _ hZ0 y hgap fun a b => ?_).trans ?_
  · by_cases hab : clowFreq (clowCentRow (dimP β - 1)) a = clowFreq (clowCentRow _) b
    · rw [hab, sub_self]
      have : dotR (0 : Fin (dimP β - 1) → ℤ) α = 0 := by unfold dotR; simp
      rw [this, zero_add]; exact h0
    · refine hmix _ (sub_ne_zero.2 hab) ?_
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Int.norm_eq_abs]
      have h1 := clow_cent_freq_bound a i
      have h2 := clow_cent_freq_bound b i
      have h3 : |((clowFreq (clowCentRow (dimP β - 1)) a - clowFreq (clowCentRow _) b) i : ℝ)| ≤
          2 * ((clowFrc β * clowFDc β W : ℕ) : ℝ) := by
        simp only [Pi.sub_apply]
        push_cast
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      calc _ ≤ 2 * ((clowFrc β * clowFDc β W : ℕ) : ℝ) := h3
        _ ≤ Q ^ ((csampB1 β : ℝ) + 2) := by linarith
        _ ≤ Q ^ (csampF1 β : ℝ) := clowF_rpow_mono hQ1 hF1B
        _ = Q ^ csampF1 β := Real.rpow_natCast _ _
  · rw [div_le_iff₀ hZ0, Real.rpow_neg hQ0.le (10 * _ * _), one_div, mul_inv, inv_inv]
    calc 2⁻¹ * Q ^ (10 * (dimP β : ℝ) * csampF1 β) ≤ Q ^ (-3 : ℝ) * (Q ^ e / 2) := by
          rw [show Q ^ (-3 : ℝ) * (Q ^ e / 2) = 2⁻¹ * Q ^ (-3 + e) by
            rw [← clowF_rpow_mul hQ0]; ring]
          refine mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 ?_) (by norm_num)
          rw [he, hF2]
          nlinarith [mul_le_mul_of_nonneg_left hF1B (show (0 : ℝ) ≤ dimP β by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (Real.rpow_nonneg hQ0.le _)

end GelfondSarnak.PisotNumeration
