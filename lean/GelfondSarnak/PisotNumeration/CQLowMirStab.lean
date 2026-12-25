import GelfondSarnak.PisotNumeration.CQLowMirNum

/-!
# Paired lower elimination: stability of a mirror word, numerically

Paper, proof of Proposition `c:quadratic-local`: the mirror word of a discarded window changes
under the ordinary slot law (`clowFOrdLaw`, localized in the ladder box of size `c₀`) for at most
a proportion `O(Q^{-κ})` of `t ∈ [T]`, uniformly in the datum, for every sufficiently small ladder
box `c₀ ≤ c₁`.

The ladder box gives `|(A^j z)_m| ≤ 2c₀` for `j ≤ J = W + 2u_0`; the mirror map
`T = (−1)^{e+n} M^{−n} 𝓡` (`n = J + 1`) swaps the components: the physical coordinate of `T z` is
`∓ z'/β^n` (`|z'| ≤ 4c₀`, so the strip width at depth `u_0 + W` is `O(β^{−u_0})`), and the
conjugate coordinate of `A^j T z` is `∓ β^{n−j} phys(z)` (`O(c₀)`, the marker margin). The
resonances of the reflected flow are the individual rows `kT` (`|kT| ≪ Q^{6/5} |k|`), so test (b)
through `Q^{200d}` covers the rows through `Q^{190d}`.

* `CQuadData.cqlow_mir_stab` (with the mirror numerics of `CQLowMirNum`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory Matrix Finset

namespace CQuadData

variable (q : CQuadData)

set_option maxHeartbeats 2000000 in
/-- Paper, c:quadratic-local (proof): stability of the mirror word of a discarded window along
the affine arguments, for draws in a sufficiently small ladder box. -/
theorem cqlow_mir_stab (h : q.σ = -1) (mk : CLowMarker q.β) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₁ →
    ∃ κ C : ℝ, 0 < κ ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW q.β ε N → 1 ≤ N →
      N ^ (-5 : ℝ) ≤ csampQ q.β ε N ^ (-(csampF2 q.β : ℝ)) →
      ∀ (vel : Fin (dimP q.β - 1) → ℝ) (arg : ℤ → ℝ), CLocAffine (1 : Fld q.β) ε N vel arg →
      ∀ r : ℕ, 2 ≤ r → r * csampW q.β ε N + csampU0 q.β ε N ≤ csampM0 q.β ε N →
      (∀ k : Fin (dimP q.β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ csampQ q.β ε N ^ (200 * dimP q.β) →
        csampQ q.β ε N ^ (-(10 * (dimP q.β : ℝ) * csampF1 q.β)) ≤
          dZ (dotR k (csampWv q.β 1 (csampM0 q.β ε N)
            (r * csampW q.β ε N + csampU0 q.β ε N) vel))) →
      ∀ σ : ℤ, |(σ : ℝ)| + ((clowFm q.β (csampW q.β ε N) + 1 : ℕ) : ℝ) + 1 ≤
        2 * (csampT q.β ε N : ℝ) →
      ∀ x : Fin (clowFm q.β (csampW q.β ε N) + 1) × Fin (clowFm q.β (csampW q.β ε N) + 1),
        x ∈ clowFOrdLoc c₀ (csampW q.β ε N)
          (csampWv q.β 1 (csampM0 q.β ε N) (r * csampW q.β ε N + csampU0 q.β ε N) vel) →
        (csampT q.β ε N : ℝ)⁻¹ * ((range (csampT q.β ε N)).filter fun n : ℕ =>
          cqlocMirWord q.β (arg (1 + n + σ)) r (csampW q.β ε N) ≠
          cqlocMirWord q.β (arg (1 + n + σ + drawDifference x)) r (csampW q.β ε N)).card ≤
          C * csampQ q.β ε N ^ (-κ) := by
  classical
  have hP := q.isPisot
  have hd : 2 ≤ dimP q.β := by rw [q.dimP_eq_two]
  have hβ : 1 < q.β := hP.2.1
  have hβ0 : 0 < q.β := by linarith
  have hbg := q.cqloc_beta_sub_gamma h
  obtain ⟨hA, hB1, hF1, hF2, hη, hη1, hd2⟩ := clowF_exps hP hd
  have hF1p : (1 : ℝ) ≤ csampF1 q.β := by rw [hF1, hB1]; nlinarith
  have hF2ge : (25 : ℝ) ≤ csampF2 q.β := by rw [hF2]; nlinarith
  obtain ⟨C₁, hC₁, hlad⟩ := clow_pair_ladder hP
  obtain ⟨CA, hCA, hAb⟩ := ctorTor_Amul_iter_bound hP
  obtain ⟨G, hG1, cb, Cb, Cs, hcb, hCb, hCs, ub, hbad⟩ := clow_bad_volume hP mk
  obtain ⟨Sβ, hSβ⟩ : ∃ S : ℝ, (∑ k : Fin (dimP q.β), q.β ^ (k : ℕ)) = S := ⟨_, rfl⟩
  have hSβ0 : 0 < Sβ := hSβ ▸ Finset.sum_pos (fun k _ => pow_pos hβ0 _)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
  have hε0 := mk.ε_pos
  have hε4 := mk.ε_le
  set Km : ℝ := 2 * q.β ^ 2 * Sβ + 4 with hKm
  have hKm0 : 0 < Km := by positivity
  refine ⟨min (1 / (8 * C₁)) (min (mk.ε / 16) (mk.ε * (q.β - q.γ) / (16 * Km))),
    lt_min (by positivity) (lt_min (by linarith) (by positivity)), fun c₀ hc₀0 hc₀ => ?_⟩
  have hc₀a : c₀ ≤ 1 / (8 * C₁) := hc₀.trans (min_le_left _ _)
  have hc₀b : c₀ ≤ mk.ε / 16 := hc₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc₀c : c₀ ≤ mk.ε * (q.β - q.γ) / (16 * Km) :=
    hc₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc₀1 : C₁ * (2 * c₀) < 1 / 2 := by
    have : C₁ * c₀ ≤ 1 / 8 := by
      calc C₁ * c₀ ≤ C₁ * (1 / (8 * C₁)) := mul_le_mul_of_nonneg_left hc₀a hC₁.le
        _ = 1 / 8 := by field_simp
    linarith
  have hc₀2 : 2 * c₀ < 1 / 2 := by linarith
  have hc₀K : (2 * q.β ^ 2 * Sβ + 4) * c₀ / (q.β - q.γ) ≤ mk.ε / 16 := by
    rw [← hKm]
    rw [div_le_iff₀ hbg]
    rw [le_div_iff₀ (by positivity)] at hc₀c
    nlinarith
  have hd0 : (0 : ℝ) < dimP q.β := by linarith
  have hdn : (1 : ℕ) ≤ dimP q.β := by omega
  obtain ⟨W₁, hW₁⟩ := clowF_grid_cost hβ 5 (190 * dimP q.β) (dimP q.β)
    (10 * (dimP q.β : ℝ) * csampF1 q.β) (csampF2 q.β) hdn (by push_cast; nlinarith)
    (by rw [hF2]; push_cast; nlinarith)
  obtain ⟨W₂, hW₂⟩ := clowF_absorb_const hβ (16 * dimP q.β * CA / mk.ε)
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨W₃, hW₃⟩ := clowF_absorb hβ (Cs * (6 + Sβ)) 1 (show (0 : ℝ) < 1 / 40 by norm_num)
  obtain ⟨W₄, hW₄⟩ := clowF_absorb_const hβ (dimP q.β * q.cqlocLip * q.β)
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨W₅, hW₅⟩ := clowF_absorb_const hβ (16 * (q.β ^ 2 * Sβ + 2) / ((q.β - q.γ) * mk.ε))
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨min (cb / 20) (1 / 40), Cb + 3, lt_min (by positivity) (by norm_num),
    max (max (max W₁ W₂) (max W₃ W₄)) (max W₅ (max (10 * ub) (20 * mk.J₀ + 20))), ?_⟩
  intro ε N hW hN1 hN5 vel arg haff r hr hlev htest σ hσ x hx
  have hWa : W₁ ≤ csampW q.β ε N := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_left _ _)) (le_max_left _ _)) hW
  have hWb : W₂ ≤ csampW q.β ε N := le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_left _ _)) (le_max_left _ _)) hW
  have hWc : W₃ ≤ csampW q.β ε N := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_left _ _)) hW
  have hWc' : W₄ ≤ csampW q.β ε N := le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_left _ _)) hW
  have hWc'' : W₅ ≤ csampW q.β ε N := le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) hW
  have hWd : 10 * ub ≤ csampW q.β ε N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hW
  have hWe : 20 * mk.J₀ + 20 ≤ csampW q.β ε N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hW
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, csampQ q.β ε N = Q := ⟨_, rfl⟩
  have hQW : (q.β : ℝ) ^ csampW q.β ε N = Q := hQdef
  rw [hQdef] at htest hN5 ⊢
  have hQ1 : 1 ≤ Q := hQW ▸ clowF_Q_ge_one hβ _
  have hQ0 : 0 < Q := by linarith
  obtain ⟨u₀, hu₀⟩ : ∃ u : ℕ, csampU0 q.β ε N = u := ⟨_, rfl⟩
  rw [hu₀] at hlev htest hx
  have hu₀W : u₀ = csampW q.β ε N / 10 := hu₀.symm
  have hu₀ub : ub ≤ u₀ := by rw [hu₀W]; omega
  have hu₀r : (csampW q.β ε N : ℝ) / 20 ≤ u₀ := by
    have : (csampW q.β ε N : ℝ) ≤ 10 * u₀ + 9 := by
      rw [hu₀W]; exact_mod_cast (by omega : csampW q.β ε N ≤ 10 * (csampW q.β ε N / 10) + 9)
    have hW20 : (20 : ℝ) ≤ csampW q.β ε N := by exact_mod_cast (by omega : 20 ≤ csampW q.β ε N)
    linarith
  have hu₀le : (u₀ : ℝ) ≤ csampW q.β ε N / 10 := by
    rw [hu₀W]
    have := Nat.div_mul_le_self (csampW q.β ε N) 10
    have : ((csampW q.β ε N / 10 : ℕ) : ℝ) * 10 ≤ csampW q.β ε N := by exact_mod_cast this
    linarith
  have hr' : u₀ + csampW q.β ε N + 1 ≤ r * csampW q.β ε N := by
    have : 2 * csampW q.β ε N ≤ r * csampW q.β ε N := Nat.mul_le_mul_right _ hr
    rw [hu₀W]; omega
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, clowFJ (csampW q.β ε N) = J := ⟨_, rfl⟩
  have hJu : J = (u₀ + csampW q.β ε N) + u₀ := by rw [← hJdef, clowFJ, hu₀W]; ring
  have hbJ : (q.β : ℝ) ^ J ≤ Q ^ (6 / 5 : ℝ) := by
    rw [← hJdef, ← hQW]; exact clowF_beta_J_le hβ _
  obtain ⟨α, hα⟩ : ∃ α : Fin (dimP q.β) → ℝ,
      csampWv q.β 1 (csampM0 q.β ε N) (r * csampW q.β ε N + u₀) vel = α := ⟨_, rfl⟩
  rw [hα] at htest hx
  set Tm := q.cqlowTm r (csampW q.β ε N) u₀ with hTm
  obtain ⟨Ng, hNg⟩ : ∃ n : ℕ, ⌈((q.β : ℝ) ^ csampW q.β ε N) ^ 5⌉₊ = n := ⟨_, rfl⟩
  have hNgQ : Q ^ 5 ≤ (Ng : ℝ) := by rw [← hNg, ← hQW]; exact Nat.le_ceil _
  have hQ5 : 0 < Q ^ 5 := pow_pos hQ0 _
  have hNgr : (0 : ℝ) < Ng := lt_of_lt_of_le hQ5 hNgQ
  have hNg0 : 0 < Ng := by exact_mod_cast hNgr
  have hNg5 : 1 / (Ng : ℝ) ≤ Q ^ (-5 : ℝ) := by
    rw [Real.rpow_neg hQ0.le, one_div, show Q ^ (5 : ℝ) = Q ^ (5 : ℕ) by norm_cast]
    exact inv_anti₀ hQ5 hNgQ
  obtain ⟨K, hK⟩ : ∃ n : ℕ, ⌊((q.β : ℝ) ^ csampW q.β ε N) ^ (190 * dimP q.β)⌋₊ = n := ⟨_, rfl⟩
  obtain ⟨δr, hδr⟩ : ∃ t : ℝ, Q ^ (-(10 * (dimP q.β : ℝ) * csampF1 q.β)) = t := ⟨_, rfl⟩
  rw [hδr] at htest
  have hδr0 : 0 < δr := hδr ▸ Real.rpow_pos_of_pos hQ0 _
  have hN50 : 0 ≤ N ^ (-5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hN5Q : N ^ (-5 : ℝ) ≤ Q ^ (-(csampF2 q.β : ℝ)) := hN5
  have hbuWp : (0 : ℝ) ≤ q.β ^ (u₀ + csampW q.β ε N) := pow_nonneg hβ0.le _
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ : ℝ, τ = 6 / q.β ^ u₀ := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ : ℝ, τ = τ₁ + q.β ^ (u₀ + csampW q.β ε N) * (1 / Ng * Sβ) :=
    ⟨_, rfl⟩
  have hτ₁0 : 0 ≤ τ₁ := by rw [hτ₁]; positivity
  have hτ₂0 : 0 ≤ τ₂ := by
    rw [hτ₂]
    exact add_nonneg hτ₁0 (mul_nonneg hbuWp (mul_nonneg (div_nonneg zero_le_one hNgr.le)
      hSβ0.le))
  -- the trials
  obtain ⟨Lt, e, he⟩ : ∃ (Lt : ℕ) (e : Fin Lt → ℕ), (∀ j, 2 * e j ≤ u₀) ∧
      ∀ τ : ℝ, 0 ≤ τ → ∀ D : ℕ, volume {q' : CTorV q.β | ¬ clowGood mk D e (mk.ε / 2) τ q'} ≤
        ENNReal.ofReal (Cb * ((q.β : ℝ) ^ u₀) ^ (-cb) + Cs * u₀ * τ) :=
    ⟨_, clowTrials G u₀, fun j => clow_trials_le G u₀ j, fun τ hτ D => hbad u₀ hu₀ub D τ hτ⟩
  obtain ⟨he2, hvolb⟩ := he
  have hu₀J : 2 * mk.J₀ ≤ u₀ := by rw [hu₀W]; omega
  have heJ0 : ∀ j, e j + mk.J₀ ≤ u₀ := fun j => by have := he2 j; omega
  have heW : ∀ j, (e j : ℝ) ≤ 1 / 20 * csampW q.β ε N := fun j => by
    have h1 : ((2 * e j : ℕ) : ℝ) ≤ u₀ := by exact_mod_cast he2 j
    push_cast at h1; linarith
  have hen : ∀ j, e j ≤ 2 * u₀ + csampW q.β ε N + 1 := fun j => by have := he2 j; omega
  -- powers of `β`
  have hbe : ∀ j, (q.β : ℝ) ^ e j ≤ Q ^ (1 / 20 : ℝ) := fun j =>
    hQW ▸ clowF_beta_pow_le hβ (heW j)
  have hbuW : (q.β : ℝ) ^ (u₀ + csampW q.β ε N) ≤ Q ^ (11 / 10 : ℝ) :=
    hQW ▸ clowF_beta_pow_le hβ (by push_cast; linarith)
  have hbu : Q ^ (1 / 20 : ℝ) ≤ (q.β : ℝ) ^ u₀ := hQW ▸ clowF_rpow_le_beta_pow hβ (by linarith)
  have hab2 := hW₂ _ hWb
  rw [Real.rpow_one, hQW] at hab2
  have hab2e : (dimP q.β : ℝ) * CA * Q ^ (-1 : ℝ) ≤ mk.ε / 16 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hQ0]
    calc (dimP q.β : ℝ) * CA = (16 * dimP q.β * CA / mk.ε) * (mk.ε / 16) := by field_simp
      _ ≤ Q * (mk.ε / 16) := mul_le_mul_of_nonneg_right hab2 (by positivity)
      _ = mk.ε / 16 * Q := by ring
  -- resonances of the reflected flow (test (b))
  have hres : ∀ k : Fin (dimP q.β) → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (K : ℤ)) →
      δr ≤ dZ (dotR k (cqnAct q Tm α)) := by
    have hbn : q.β ^ (2 * u₀ + csampW q.β ε N + 1) ≤ q.β * Q ^ (6 / 5 : ℝ) := by
      rw [show 2 * u₀ + csampW q.β ε N + 1 = J + 1 by rw [hJu]; ring, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left hbJ hβ0.le
    have hab4 := hW₄ _ hWc'
    rw [Real.rpow_one, hQW] at hab4
    have hKQ : (K : ℝ) ≤ Q ^ (190 * dimP q.β) := by
      rw [← hK, hQW]; exact Nat.floor_le (pow_nonneg hQ0.le _)
    exact q.cqlow_mir_res h r (csampW q.β ε N) u₀ hQ1 hd2 hbn hab4 htest hKQ
  -- the grid relaxation
  have hgrid : ∀ δ : Fin (dimP q.β) → ℝ, (∀ i, |δ i| < 1 / Ng) →
      (∀ j i, |(Amul^[e j] δ) i| ≤ mk.ε / 4) ∧
        q.β ^ (u₀ + csampW q.β ε N) * |phys q.β δ| ≤ τ₂ - τ₁ := by
    intro δ hδ
    refine ⟨fun j i => ?_, ?_⟩
    · refine (hAb (e j) δ (1 / Ng) (fun k => (hδ k).le) i).trans ?_
      have h1 : (dimP q.β : ℝ) * (CA * q.β ^ e j) * (1 / Ng) ≤
          (dimP q.β : ℝ) * (CA * Q ^ (1 / 20 : ℝ)) * Q ^ (-5 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbe j) hCA.le) hd0.le)
          hNg5 (div_nonneg zero_le_one hNgr.le) (by positivity)
      have h2 : (dimP q.β : ℝ) * (CA * Q ^ (1 / 20 : ℝ)) * Q ^ (-5 : ℝ) =
          (dimP q.β : ℝ) * CA * Q ^ ((1 / 20 : ℝ) + -5) := by
        rw [← clowF_rpow_mul hQ0]; ring
      have h3 : (dimP q.β : ℝ) * CA * Q ^ ((1 / 20 : ℝ) + -5) ≤
          (dimP q.β : ℝ) * CA * Q ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 (by norm_num)) (by positivity)
      linarith
    · rw [hτ₂, add_sub_cancel_left]
      refine mul_le_mul_of_nonneg_left ?_ hbuWp
      have := abs_phys_le hβ0 (fun k => (hδ k).le)
      rwa [hSβ] at this
  -- the draw difference and its ladder displacement
  have hδM : |((drawDifference x : ℤ) : ℝ)| ≤ ((clowFm q.β (csampW q.β ε N) + 1 : ℕ) : ℝ) :=
    clow_abs_drawDifference_le x
  have hσδ : |(σ : ℝ)| + |((drawDifference x : ℤ) : ℝ)| + 1 ≤ 2 * (csampT q.β ε N : ℝ) := by
    linarith
  obtain ⟨nz, hnz⟩ := hlad c₀ hc₀0.le hc₀1 hc₀2 J (clowFm q.β (csampW q.β ε N) + 1) α x
    (hJdef ▸ hx.1) (hJdef ▸ hx.2)
  obtain ⟨z, hz⟩ : ∃ z : Fin (dimP q.β) → ℝ,
      z = (((drawDifference x : ℤ) : ℝ) • α - fun k => (nz k : ℝ)) := ⟨_, rfl⟩
  have hzeq : ∀ m, ((drawDifference x : ℤ) : ℝ) * α m = z m + nz m := by
    intro m; rw [hz]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hzA : ∀ j ≤ J, ∀ m, |(Amul^[j] z) m| ≤ 2 * c₀ := fun j hj m => hz ▸ hnz j hj m
  have hzphys : |phys q.β z| ≤ 2 * c₀ * Sβ / q.β ^ J := by
    have := clow_ladder_phys hβ (hzA J le_rfl)
    rwa [hSβ] at this
  have hzC : |cqnC q z| ≤ 2 * (2 * c₀) := q.cqlow_cqnC_le h (fun m => by
    have := hzA 0 (Nat.zero_le _) m; simpa using this)
  -- the mirror images of the displacements
  have hab5 := hW₅ _ hWc''
  rw [Real.rpow_one, hQW] at hab5
  have hN1' : N ^ (-5 : ℝ) ≤ 1 := hN5Q.trans (Real.rpow_le_one_of_one_le_of_nonpos hQ1
    (by linarith))
  have ht : (q.β ^ 2 * Sβ * q.β ^ J + 2) * N ^ (-5 : ℝ) / (q.β - q.γ) ≤ mk.ε / 16 := by
    have h1 : Q ^ (6 / 5 : ℝ) * N ^ (-5 : ℝ) ≤ Q ^ (-1 : ℝ) := by
      calc Q ^ (6 / 5 : ℝ) * N ^ (-5 : ℝ) ≤ Q ^ (6 / 5 : ℝ) * Q ^ (-(csampF2 q.β : ℝ)) :=
            mul_le_mul_of_nonneg_left hN5Q (Real.rpow_nonneg hQ0.le _)
        _ = Q ^ ((6 / 5 : ℝ) + -(csampF2 q.β : ℝ)) := clowF_rpow_mul hQ0 _ _
        _ ≤ Q ^ (-1 : ℝ) := clowF_rpow_mono hQ1 (by linarith)
    have h2 : N ^ (-5 : ℝ) ≤ Q ^ (-1 : ℝ) := hN5Q.trans (clowF_rpow_mono hQ1 (by linarith))
    have ha0 : 0 ≤ q.β ^ 2 * Sβ := by positivity
    have hNt : (q.β ^ 2 * Sβ * q.β ^ J + 2) * N ^ (-5 : ℝ) ≤
        (q.β ^ 2 * Sβ + 2) * Q ^ (-1 : ℝ) := by
      have e1 : (q.β ^ 2 * Sβ * q.β ^ J + 2) * N ^ (-5 : ℝ) =
          q.β ^ 2 * Sβ * (q.β ^ J * N ^ (-5 : ℝ)) + 2 * N ^ (-5 : ℝ) := by ring
      have e2 : (q.β ^ 2 * Sβ + 2) * Q ^ (-1 : ℝ) =
          q.β ^ 2 * Sβ * Q ^ (-1 : ℝ) + 2 * Q ^ (-1 : ℝ) := by ring
      rw [e1, e2]
      have h3 : q.β ^ J * N ^ (-5 : ℝ) ≤ Q ^ (-1 : ℝ) :=
        (mul_le_mul_of_nonneg_right hbJ hN50).trans h1
      exact add_le_add (mul_le_mul_of_nonneg_left h3 ha0) (mul_le_mul_of_nonneg_left h2
        (by norm_num))
    have hNe : (q.β ^ 2 * Sβ + 2) * Q ^ (-1 : ℝ) / (q.β - q.γ) ≤ mk.ε / 16 := by
      rw [div_le_iff₀ hbg, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hQ0]
      calc q.β ^ 2 * Sβ + 2 = 16 * (q.β ^ 2 * Sβ + 2) / ((q.β - q.γ) * mk.ε) *
            (mk.ε / 16 * (q.β - q.γ)) := by field_simp
        _ ≤ Q * (mk.ε / 16 * (q.β - q.γ)) :=
            mul_le_mul_of_nonneg_right hab5 (by positivity)
        _ = _ := by ring
    exact (div_le_div_of_nonneg_right hNt hbg.le).trans hNe
  have hsmall : ∀ w : Fin (dimP q.β) → ℝ, w = 0 ∨ w = z → ∀ ν : Fin (dimP q.β) → ℝ,
      (∀ m, |ν m| ≤ N ^ (-5 : ℝ)) →
      (∀ j i, |(Amul^[e j] (cqnAct q Tm (w + ν))) i| < mk.ε / 4) ∧
        q.β ^ (u₀ + csampW q.β ε N) * |phys q.β (cqnAct q Tm (w + ν))| ≤ τ₁ := by
    intro w hw ν hν
    have hwp : |phys q.β w| ≤ 2 * c₀ * Sβ / q.β ^ J := by
      rcases hw with rfl | rfl
      · have : phys q.β (0 : Fin (dimP q.β) → ℝ) = 0 := by unfold phys; simp
        rw [this, abs_zero]; positivity
      · exact hzphys
    have hwC : |cqnC q w| ≤ 4 * c₀ := by
      rcases hw with rfl | rfl
      · have : cqnC q (0 : Fin (dimP q.β) → ℝ) = 0 := by unfold cqnC; simp
        rw [this, abs_zero]; positivity
      · linarith
    rw [hτ₁]
    exact q.cqlow_mir_small h r (csampW q.β ε N) u₀ J hJu hSβ (by linarith) hc₀K
      hN1' ht mk.ε_pos e hen w hwp hwC ν hν
  rw [← hα] at hres hzeq
  have hstab := q.cqlow_mir_stable h mk haff hr' hlev heJ0 hNg0 hδr0 hres hgrid σ
    (drawDifference x) hσδ z nz hzeq hsmall
  -- the measure of the points without a good trial
  have hvolR : (volume {x : CTorV q.β | ¬ clowGood mk (u₀ + csampW q.β ε N) e (mk.ε / 2) τ₂ x}).toReal
      ≤ Cb * ((q.β : ℝ) ^ u₀) ^ (-cb) + Cs * u₀ * τ₂ :=
    ENNReal.toReal_le_of_le_ofReal (add_nonneg
      (mul_nonneg hCb (Real.rpow_nonneg (pow_nonneg hβ0.le _) _))
      (mul_nonneg (mul_nonneg hCs (Nat.cast_nonneg _)) hτ₂0)) (hvolb τ₂ hτ₂0 _)
  have hgridc := hW₁ _ hWa (csampT q.β ε N) (clowF_T_bounds hβ ε N).1
  rw [hK, hNg, hQW] at hgridc
  -- numerics
  have hbu0 : 0 < Q ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hQ0 _
  have hv1 : ((q.β : ℝ) ^ u₀) ^ (-cb) ≤ Q ^ (-(cb / 20)) := by
    calc ((q.β : ℝ) ^ u₀) ^ (-cb) ≤ (Q ^ (1 / 20 : ℝ)) ^ (-cb) :=
          Real.rpow_le_rpow_of_nonpos hbu0 hbu (by linarith)
      _ = Q ^ (-(cb / 20)) := by rw [← Real.rpow_mul hQ0.le]; ring_nf
  have hτb : τ₂ ≤ (6 + Sβ) * Q ^ (-(1 / 20) : ℝ) := by
    have hA1 : 6 / q.β ^ u₀ ≤ 6 * Q ^ (-(1 / 20) : ℝ) := by
      rw [Real.rpow_neg hQ0.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) hbu0 hbu
    have hA3 : (q.β : ℝ) ^ (u₀ + csampW q.β ε N) * (1 / Ng * Sβ) ≤ Sβ * Q ^ (-(1 / 20) : ℝ) := by
      have h1 : (q.β : ℝ) ^ (u₀ + csampW q.β ε N) * (1 / Ng * Sβ) ≤
          Q ^ (11 / 10 : ℝ) * (Q ^ (-5 : ℝ) * Sβ) :=
        mul_le_mul hbuW (mul_le_mul_of_nonneg_right hNg5 hSβ0.le)
          (mul_nonneg (div_nonneg zero_le_one hNgr.le) hSβ0.le) (Real.rpow_nonneg hQ0.le _)
      have h2 : Q ^ (11 / 10 : ℝ) * (Q ^ (-5 : ℝ) * Sβ) = Sβ * Q ^ ((11 / 10 : ℝ) + -5) := by
        rw [← clowF_rpow_mul hQ0]; ring
      have h3 : Sβ * Q ^ ((11 / 10 : ℝ) + -5) ≤ Sβ * Q ^ (-(1 / 20) : ℝ) :=
        mul_le_mul_of_nonneg_left (clowF_rpow_mono hQ1 (by norm_num)) hSβ0.le
      linarith
    rw [hτ₂, hτ₁]
    linarith
  have hW3 := hW₃ _ hWc
  rw [pow_one, hQW] at hW3
  have hv2 : Cs * u₀ * τ₂ ≤ Q ^ (-(1 / 40) : ℝ) := by
    have hu₀W' : (u₀ : ℝ) ≤ csampW q.β ε N := by
      have : u₀ ≤ csampW q.β ε N := by rw [hu₀W]; exact Nat.div_le_self _ _
      exact_mod_cast this
    have h1 : Cs * u₀ * τ₂ ≤ Cs * csampW q.β ε N * ((6 + Sβ) * Q ^ (-(1 / 20) : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu₀W' hCs) hτb hτ₂0
        (mul_nonneg hCs (Nat.cast_nonneg _))
    have h2 : Cs * csampW q.β ε N * ((6 + Sβ) * Q ^ (-(1 / 20) : ℝ)) =
        Cs * (6 + Sβ) * csampW q.β ε N * Q ^ (-(1 / 20) : ℝ) := by ring
    have h3 : Cs * (6 + Sβ) * csampW q.β ε N * Q ^ (-(1 / 20) : ℝ) ≤
        Q ^ (1 / 40 : ℝ) * Q ^ (-(1 / 20) : ℝ) :=
      mul_le_mul_of_nonneg_right hW3 (Real.rpow_nonneg hQ0.le _)
    have h4 : Q ^ (1 / 40 : ℝ) * Q ^ (-(1 / 20) : ℝ) = Q ^ (-(1 / 40) : ℝ) := by
      rw [clowF_rpow_mul hQ0]; norm_num
    linarith
  have hκ1 : Q ^ (-(cb / 20)) ≤ Q ^ (-min (cb / 20) (1 / 40)) :=
    clowF_rpow_mono hQ1 (neg_le_neg (min_le_left _ _))
  have hκ2 : Q ^ (-(1 / 40) : ℝ) ≤ Q ^ (-min (cb / 20) (1 / 40)) :=
    clowF_rpow_mono hQ1 (neg_le_neg (min_le_right _ _))
  have hκ3 : Q ^ (-1 : ℝ) ≤ Q ^ (-min (cb / 20) (1 / 40)) :=
    clowF_rpow_mono hQ1 (by
      have : min (cb / 20) (1 / 40 : ℝ) ≤ 1 / 40 := min_le_right _ _
      linarith)
  rw [hδr] at hgridc
  rw [inv_mul_eq_div]
  refine hstab.trans ?_
  have hb1 : Cb * ((q.β : ℝ) ^ u₀) ^ (-cb) ≤ Cb * Q ^ (-min (cb / 20) (1 / 40)) :=
    mul_le_mul_of_nonneg_left (hv1.trans hκ1) hCb
  calc _ ≤ (Cb * ((q.β : ℝ) ^ u₀) ^ (-cb) + Cs * u₀ * τ₂) + 2 * Q ^ (-1 : ℝ) :=
        add_le_add hvolR hgridc
    _ ≤ (Cb * Q ^ (-min (cb / 20) (1 / 40)) + Q ^ (-min (cb / 20) (1 / 40))) +
          2 * Q ^ (-min (cb / 20) (1 / 40)) :=
        add_le_add (add_le_add hb1 (hv2.trans hκ2)) (mul_le_mul_of_nonneg_left hκ3 zero_le_two)
    _ = (Cb + 3) * Q ^ (-min (cb / 20) (1 / 40)) := by ring

end CQuadData

end GelfondSarnak.PisotNumeration
