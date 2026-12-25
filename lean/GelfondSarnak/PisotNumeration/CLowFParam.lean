import GelfondSarnak.PisotNumeration.CLowFDatum
import GelfondSarnak.PisotNumeration.CLowFCube
import GelfondSarnak.PisotNumeration.CLocScale

/-!
# Parameters, uniform constants and the final root

Bookkeeping for the assembly of c:pisot-lower-elimination (unit form):

* `clowF_card_slots`: `1 ≤ a ≤ n_g (H + 1)` vdC slots;
* `clowF_scale`: for `ε < ε₀` and `N` large all scale relations used by the slot laws, the
  Haar replacement and c:cube hold (`N^{-5} ≤ Q^{-F_2}`, `b_0 ≤ M_0`, `R ≤ M_0`, `H ≤ ⌈2/ε⌉`, `Q`
  large);
* `clowF_aM_le`, `clowF_vdError_le`: the differencing range and the vdC error;
* `clowF_uniform_cube`: c:cube with constants uniform over the bounded number of directions;
* `clowF_root`: the `2^a`-th root of the Hölder bound.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory ProbabilityTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The number of vdC slots: `1 ≤ a ≤ n_g (H + 1)`. -/
theorem clowF_card_slots {ng : ℕ} (g₀ : Fin ng) (ε N : ℝ) :
    1 ≤ Fintype.card (CLowSlot β g₀ ε N) ∧
      Fintype.card (CLowSlot β g₀ ε N) ≤ ng * (csampH β ε N + 1) := by
  classical
  constructor
  · exact Fintype.card_pos_iff.2 ⟨⟨g₀, none⟩⟩
  · rw [Fintype.card_sigma]
    have h : ∀ i : Fin ng, Fintype.card (Option (clocDiscSet β g₀ ε N i)) ≤
        csampH β ε N + 1 := fun i => by
      rw [Fintype.card_option, Fintype.card_coe]
      have h1 : (clocDiscSet β g₀ ε N i).card ≤ (Finset.Ioc (csampA1 β) (csampH β ε N)).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Ioc] at h1
      omega
    calc ∑ i : Fin ng, Fintype.card (Option (clocDiscSet β g₀ ε N i))
        ≤ ∑ _i : Fin ng, (csampH β ε N + 1) := Finset.sum_le_sum fun i _ => h i
      _ = ng * (csampH β ε N + 1) := by rw [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]

/-- The scale relations for `ε < min(5/F_2, 1/(A_1+1))` and `N` large. -/
theorem clowF_scale (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε)
    (hεF : ε * csampF2 β ≤ 5) (hεA : ε * ((csampA1 β : ℝ) + 1) < 1) (W₀ : ℕ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      1 ≤ N ∧ W₀ ≤ csampW β ε N ∧ N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ)) ∧
      csampB0 β ε N ≤ csampM0 β ε N ∧ csampR β ε N ≤ csampM0 β ε N ∧
      csampH β ε N ≤ ⌈2 / ε⌉₊ ∧ 4 / ε + 8 ≤ csampQ β ε N := by
  have hβ : 1 < β := hP.2.1
  set X₀ : ℝ := max ((β : ℝ) ^ W₀) (4 / ε + 8) with hX₀
  have h4ε : 0 < 4 / ε := by positivity
  have hX₀1 : 1 ≤ X₀ := le_trans (by linarith : (1 : ℝ) ≤ 4 / ε + 8) (le_max_right _ _)
  obtain ⟨N₀, -, hN₀⟩ := cloc_scale hP hε X₀ hX₀1
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN1, hW1, -, -, hQX, hQN, -, hlog1, hlog2⟩ := hN₀ N hN
  have hQ0 : 0 < csampQ β ε N := clowF_Q_pos hβ _
  have hlog0 : 0 ≤ Real.logb (csampQ β ε N) N := le_trans (by positivity) hlog1
  refine ⟨hN1, ?_, ?_, ?_, ?_, ?_, le_trans (le_max_right _ _) hQX⟩
  · by_contra h
    push_neg at h
    have h1 : (β : ℝ) ^ csampW β ε N < β ^ W₀ := pow_lt_pow_right₀ hβ h
    have h2 : (β : ℝ) ^ W₀ ≤ csampQ β ε N := le_trans (le_max_left _ _) hQX
    exact absurd (lt_of_le_of_lt h2 h1) (lt_irrefl _)
  · have h1 : csampQ β ε N ^ (csampF2 β : ℝ) ≤ N ^ (5 : ℝ) := by
      calc csampQ β ε N ^ (csampF2 β : ℝ) ≤ (N ^ ε) ^ (csampF2 β : ℝ) :=
            Real.rpow_le_rpow hQ0.le hQN (by positivity)
        _ = N ^ (ε * csampF2 β) := by rw [← Real.rpow_mul (by linarith)]
        _ ≤ N ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hεF
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hQ0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hQ0 _) h1
  · unfold csampB0 csampM0
    refine Nat.mul_le_mul_right _ ?_
    have h1 : (csampA1 β : ℝ) + 1 < 1 / ε := by rw [lt_div_iff₀ hε]; linarith
    have h2 : Real.logb (csampQ β ε N) N ≤ (csampH β ε N : ℝ) := Nat.le_ceil _
    have h3 : (csampA1 β : ℝ) + 1 < csampH β ε N := by linarith
    have h4 : csampA1 β + 1 < csampH β ε N := by exact_mod_cast h3
    omega
  · unfold csampR csampM0 csampK
    have h1 : ⌈Real.logb (csampQ β ε N) N / 5⌉₊ ≤ csampH β ε N :=
      Nat.ceil_mono (by linarith)
    have h2 := Nat.mul_le_mul_left (csampW β ε N) h1
    nlinarith
  · exact Nat.ceil_mono hlog2

/-- The differencing range: `a M + M + 1 ≤ 2T` once `a + 2 ≤ Q`. -/
theorem clowF_aM_le (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε N : ℝ} {a : ℕ}
    (ha : (a : ℝ) + 2 ≤ csampQ β ε N) :
    (a : ℝ) * ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) +
      ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) + 1 ≤ 2 * (csampT β ε N : ℝ) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨-, -, -, hF2, -, -, -⟩ := clowF_exps hP hd
  have hF2p : (2 : ℝ) ≤ csampF2 β := by
    obtain ⟨hA, hB1, hF1, -, -, -, hd2⟩ := clowF_exps hP hd
    rw [hF2, hF1, hB1]; nlinarith
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  obtain ⟨-, hM⟩ := clowFm_bounds hβ (csampW β ε N)
  obtain ⟨hT, -⟩ := clowF_T_bounds hβ ε N
  set X : ℝ := csampQ β ε N ^ ((csampF2 β : ℝ) / 2) with hX
  have hXQ : csampQ β ε N ≤ X := by
    calc csampQ β ε N = csampQ β ε N ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ X := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hXX : X * X = csampQ β ε N ^ (csampF2 β : ℝ) := by
    rw [hX, clowF_rpow_mul (by linarith)]; ring_nf
  have hM' : ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) ≤ 2 * X := by push_cast; exact hM
  have hM0 : (0 : ℝ) ≤ ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  nlinarith

/-- The vdC error: `vdError a M T ≤ 12 · 2^a Q^{-1}`. -/
theorem clowF_vdError_le (hP : IsPisot β) (hd : 2 ≤ dimP β) (ε N : ℝ) (a : ℕ) :
    vdError a (clowFm β (csampW β ε N) + 1) (csampT β ε N) ≤
      12 * 2 ^ a * csampQ β ε N ^ (-1 : ℝ) := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨hA, hB1, hF1, hF2, -, -, hd2⟩ := clowF_exps hP hd
  have hF2p : (2 : ℝ) ≤ csampF2 β := by rw [hF2, hF1, hB1]; nlinarith
  have hQ1 : 1 ≤ csampQ β ε N := clowF_Q_ge_one hβ _
  have hQ0 : 0 < csampQ β ε N := by linarith
  obtain ⟨-, hM⟩ := clowFm_bounds hβ (csampW β ε N)
  obtain ⟨hT, -⟩ := clowF_T_bounds hβ ε N
  have hQF : 0 < csampQ β ε N ^ (csampF2 β : ℝ) := Real.rpow_pos_of_pos hQ0 _
  have hpow : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  unfold vdError
  have h1 : 6 * ((2 : ℝ) ^ a - 1) * ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) ≤
      6 * 2 ^ a * (2 * csampQ β ε N ^ ((csampF2 β : ℝ) / 2)) := by
    push_cast
    have h0 : (0 : ℝ) ≤ (clowFm β (csampW β ε N) : ℝ) + 1 := by positivity
    calc 6 * ((2 : ℝ) ^ a - 1) * ((clowFm β (csampW β ε N) : ℝ) + 1)
        ≤ 6 * 2 ^ a * ((clowFm β (csampW β ε N) : ℝ) + 1) := by nlinarith
      _ ≤ 6 * 2 ^ a * (2 * csampQ β ε N ^ ((csampF2 β : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
  have h2 : csampQ β ε N ^ ((csampF2 β : ℝ) / 2) / csampQ β ε N ^ (csampF2 β : ℝ) ≤
      csampQ β ε N ^ (-1 : ℝ) := by
    rw [← Real.rpow_sub hQ0]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  calc 6 * ((2 : ℝ) ^ a - 1) * ((clowFm β (csampW β ε N) + 1 : ℕ) : ℝ) / (csampT β ε N : ℝ)
      ≤ 6 * 2 ^ a * (2 * csampQ β ε N ^ ((csampF2 β : ℝ) / 2)) /
          csampQ β ε N ^ (csampF2 β : ℝ) := by
        refine div_le_div₀ (by positivity) h1 hQF hT
    _ = 12 * 2 ^ a * (csampQ β ε N ^ ((csampF2 β : ℝ) / 2) /
          csampQ β ε N ^ (csampF2 β : ℝ)) := by ring
    _ ≤ 12 * 2 ^ a * csampQ β ε N ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- c:cube with constants uniform over at most `J_max` directions. -/
theorem clowF_uniform_cube (hP : IsPisot β) (hZs : CCubeStatementZs β) (r Jmax : ℕ) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1 / 100) (Cdom C₁ CF M : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ J : ℕ, 1 ≤ J → J ≤ Jmax →
      ∀ (W : ℕ) (θ : Fin (r + 1) → ℝ) (μ : Measure (Fin (r + 1) → CTorV β))
        (ν : Fin J → Kernel (Fin (r + 1) → CTorV β) (CTorV β)),
        CCubeOffsetLaw β (r + 1) W η Cdom C₁ CF M μ → CCubeDirectionLaw β (r + 1) J W η CF ν →
        ∫ c, ∫ y, ‖∫ x, ccubeProd (ccubeZs W) θ c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
          C * ((β : ℝ) ^ W) ^ (-(c * distZ ((resonanceD β : ℝ) * θ ⟨0, by omega⟩) ^ 2)) := by
  have hβ : 1 < β := hP.2.1
  have h : ∀ J : Fin (Jmax + 1), ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ (1 ≤ J.val →
      ∀ (W : ℕ) (θ : Fin (r + 1) → ℝ) (μ : Measure (Fin (r + 1) → CTorV β))
        (ν : Fin J.val → Kernel (Fin (r + 1) → CTorV β) (CTorV β)),
        CCubeOffsetLaw β (r + 1) W η Cdom C₁ CF M μ →
        CCubeDirectionLaw β (r + 1) J.val W η CF ν →
        ∫ c, ∫ y, ‖∫ x, ccubeProd (ccubeZs W) θ c y x‖ ∂(Measure.pi fun i => ν i c) ∂μ ≤
          C * ((β : ℝ) ^ W) ^ (-(c * distZ ((resonanceD β : ℝ) * θ ⟨0, by omega⟩) ^ 2))) := by
    intro J
    by_cases hJ : 1 ≤ J.val
    · obtain ⟨c, C, hc, H⟩ := hZs (r + 1) J.val (by omega) hJ η hη hη1 Cdom C₁ CF M
      refine ⟨c, max C 0, hc, le_max_right _ _, fun _ W θ μ ν h1 h2 => ?_⟩
      exact (H W θ μ ν h1 h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (clowF_Q_pos hβ W).le _))
    · exact ⟨1, 0, one_pos, le_rfl, fun h => absurd h hJ⟩
  choose cf Cf hcf hCf hbd using h
  have hne : (Finset.univ : Finset (Fin (Jmax + 1))).Nonempty := Finset.univ_nonempty
  refine ⟨Finset.univ.inf' hne cf, ∑ J, Cf J, (Finset.lt_inf'_iff hne).2 fun J _ => hcf J,
    Finset.sum_nonneg fun J _ => hCf J, fun J hJ1 hJm W θ μ ν h1 h2 => ?_⟩
  have hb := hbd ⟨J, by omega⟩ hJ1 W θ μ ν h1 h2
  refine hb.trans ?_
  have hQ1 : 1 ≤ (β : ℝ) ^ W := clowF_Q_ge_one hβ W
  have hc : Finset.univ.inf' hne cf ≤ cf ⟨J, by omega⟩ := Finset.inf'_le _ (Finset.mem_univ _)
  have hC : Cf ⟨J, by omega⟩ ≤ ∑ J, Cf J :=
    Finset.single_le_sum (fun J _ => hCf J) (Finset.mem_univ _)
  have hd2 : 0 ≤ distZ ((resonanceD β : ℝ) * θ ⟨0, by omega⟩) ^ 2 := sq_nonneg _
  have hpow : ((β : ℝ) ^ W) ^ (-(cf ⟨J, by omega⟩ *
        distZ ((resonanceD β : ℝ) * θ ⟨0, by omega⟩) ^ 2)) ≤
      ((β : ℝ) ^ W) ^ (-(Finset.univ.inf' hne cf *
        distZ ((resonanceD β : ℝ) * θ ⟨0, by omega⟩) ^ 2)) :=
    clowF_rpow_mono hQ1 (neg_le_neg (mul_le_mul_of_nonneg_right hc hd2))
  exact mul_le_mul hC hpow (Real.rpow_nonneg (by linarith) _)
    (le_trans (hCf _) hC)

/-- The `p`-th root of the Hölder bound. -/
theorem clowF_root {Sm Y C' Q s MB : ℝ} {p P : ℕ} (hp : 1 ≤ p) (hpP : p ≤ P) (hSm0 : 0 ≤ Sm)
    (hSm : Sm ≤ MB) (hY0 : 0 ≤ Y) (hY : Y ≤ C' * Q ^ (-s)) (hQ : 1 ≤ Q) (hs : 0 ≤ s) :
    (Sm ^ (p - 1) * Y) ^ (1 / (p : ℝ)) ≤ (max 1 MB * max 1 C') * Q ^ (-(s / P)) := by
  have hQ0 : 0 < Q := by linarith
  set K₀ := max 1 MB with hK₀
  set C₀ := max 1 C' with hC₀
  have hK1 : 1 ≤ K₀ := le_max_left _ _
  have hC1 : 1 ≤ C₀ := le_max_left _ _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hQs : 0 ≤ Q ^ (-s) := Real.rpow_nonneg hQ0.le _
  have h1 : Sm ^ (p - 1) ≤ K₀ ^ p := by
    calc Sm ^ (p - 1) ≤ K₀ ^ (p - 1) :=
          pow_le_pow_left₀ hSm0 (hSm.trans (le_max_right _ _)) _
      _ ≤ K₀ ^ p := pow_le_pow_right₀ hK1 (Nat.sub_le _ _)
  have h2 : Y ≤ C₀ ^ p * Q ^ (-s) := by
    refine hY.trans (mul_le_mul_of_nonneg_right ?_ hQs)
    calc C' ≤ C₀ := le_max_right _ _
      _ = C₀ ^ 1 := (pow_one _).symm
      _ ≤ C₀ ^ p := pow_le_pow_right₀ hC1 hp
  have h3 : Sm ^ (p - 1) * Y ≤ (K₀ * C₀) ^ p * Q ^ (-s) := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul h1 h2 hY0 (by positivity)
  have h4 : ((K₀ * C₀) ^ p * Q ^ (-s)) ^ (1 / (p : ℝ)) = K₀ * C₀ * Q ^ (-(s / p)) := by
    rw [Real.mul_rpow (by positivity) hQs, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hQ0.le]
    rw [mul_one_div_cancel hp0.ne', Real.rpow_one]
    congr 2
    ring
  calc (Sm ^ (p - 1) * Y) ^ (1 / (p : ℝ)) ≤ ((K₀ * C₀) ^ p * Q ^ (-s)) ^ (1 / (p : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h3 (by positivity)
    _ = K₀ * C₀ * Q ^ (-(s / p)) := h4
    _ ≤ K₀ * C₀ * Q ^ (-(s / P)) := by
        refine mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ (neg_le_neg ?_)) (by positivity)
        have hPp : (p : ℝ) ≤ P := by exact_mod_cast hpP
        exact div_le_div_of_nonneg_left hs hp0 hPp

end GelfondSarnak.PisotNumeration
