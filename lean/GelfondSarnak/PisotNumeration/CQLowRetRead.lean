import GelfondSarnak.PisotNumeration.CQLowSlots
import GelfondSarnak.PisotNumeration.CQLocMir
import GelfondSarnak.PisotNumeration.CQNegKMain
import GelfondSarnak.PisotNumeration.CLowFRet
import GelfondSarnak.PisotNumeration.CLowCentRead
import GelfondSarnak.PisotNumeration.CQLocAct

/-!
# Paired lower elimination: reading the retained pair

Paper, proof of Proposition `c:quadratic-local`, retained group: "the retained word is
`∑_{K≤i<K+W} B_i = Z(x) + Z(Φ x)` with `Φ = (−1)^K M^{−(3W+1)} 𝓡`" (`c:quadratic-cube`).

At the retained point `x = π p_R(v)`, `R = K + 2W`, the word of `[K, K+W)` is the word after `W`
places of a coding of depth `2W` of `x` (`clowF_ret_word`), and the mirror word of
`[1−K−W, 1−K)` is the word after `W` places of a coding of depth `2W` of `Φ x`
(`cqlow_ret_mir_word`), since `Φ = T_{K−W−1, 3W+1}` (`cqlow_phi_eq`) and
`T_{e,n} p_{e+n}(v) = p_0(v β^e)` (`cqloc_T_point`). `K ≥ 2W` because `N^{-5} ≤ Q^{-F_2}`
(`cqlow_K_ge`).

* `cqlow_K_ge`, `cqlow_phi_eq`, `cqlow_ret_mir_word`, `cqlow_phi_add_proj`,
  `cqlow_ret_tol`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak GelfondSarnak.Pisot MeasureTheory Matrix Finset

/-- `K ≥ 2W` (`K = W ⌈log_Q N / 5⌉` and `log_Q N ≥ F_2/5`). -/
theorem cqlow_K_ge {β : ℝ} [Fact (IsIntegral ℤ β)] (hβ : 1 < β) {ε N : ℝ}
    (hW : 1 ≤ csampW β ε N) (hN1 : 1 ≤ N)
    (hN5 : N ^ (-5 : ℝ) ≤ csampQ β ε N ^ (-(csampF2 β : ℝ))) (hF : (50 : ℝ) ≤ csampF2 β) :
    2 * csampW β ε N ≤ csampK β ε N := by
  have hQ1 : 1 < csampQ β ε N := one_lt_pow₀ hβ (by omega)
  have hlogQ : 0 < Real.log (csampQ β ε N) := Real.log_pos hQ1
  have hN0 : 0 < N := by linarith
  have h1 : Real.log (N ^ (-5 : ℝ)) ≤ Real.log (csampQ β ε N ^ (-(csampF2 β : ℝ))) :=
    Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hN5
  rw [Real.log_rpow hN0, Real.log_rpow (by linarith)] at h1
  have h2 : (csampF2 β : ℝ) / 5 ≤ Real.logb (csampQ β ε N) N := by
    rw [Real.logb, le_div_iff₀ hlogQ]; nlinarith
  have h3 : (2 : ℝ) ≤ Real.logb (csampQ β ε N) N / 5 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
    have : (10 : ℝ) ≤ (csampF2 β : ℝ) / 5 := by linarith
    linarith
  have h4 : 2 ≤ ⌈Real.logb (csampQ β ε N) N / 5⌉₊ := by
    have h5 := Nat.le_ceil (Real.logb (csampQ β ε N) N / 5)
    exact_mod_cast h3.trans h5
  unfold csampK
  calc 2 * csampW β ε N = csampW β ε N * 2 := mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h4

namespace CQuadData

variable (q : CQuadData)

/-- `Φ = (−1)^K M^{−(3W+1)} 𝓡 = T_{K−W−1, 3W+1}`. -/
theorem cqlow_phi_eq (W K : ℕ) (hK : W + 1 ≤ K) :
    cqnPhi q W ((-1) ^ K) = ctorEndo (q.cqlocT (K - W - 1) (3 * W + 1)) := by
  have hs : ((-1 : ℤ) ^ (K - W - 1 + (3 * W + 1))) = (-1) ^ K := by
    rw [show K - W - 1 + (3 * W + 1) = K + 2 * W by omega, pow_add, pow_mul]
    norm_num
  unfold cqnPhi cqlocT
  rw [hs]

theorem cqlow_phi_add_proj (W K : ℕ) (hK : W + 1 ≤ K) (x : CTorV q.β)
    (z : Fin (dimP q.β) → ℝ) :
    cqnPhi q W ((-1) ^ K) (x + ctorProj z) = cqnPhi q W ((-1) ^ K) x +
      ctorProj (cqnAct q (q.cqlocT (K - W - 1) (3 * W + 1)) z) := by
  rw [q.cqlow_phi_eq W K hK, ctorEndo_add, cqn_endo_proj]

/-- The mirror word of the retained window is read at `Φ π p_R(v)`. -/
theorem cqlow_ret_mir_word (h : q.σ = -1) (ε N : ℝ) (hW : 1 ≤ csampW q.β ε N)
    (hK : 2 * csampW q.β ε N ≤ csampK q.β ε N) (m : ℕ) :
    ∃ κ : CTorCoding q.β (cqnPhi q (csampW q.β ε N) ((-1) ^ csampK q.β ε N)
        (ctorProj (csampPt q.β ((1 : Fld q.β) : ℝ) (csampR q.β ε N) m)))
        (2 * csampW q.β ε N),
      κ.word.drop (csampW q.β ε N) = cqlocMirWord q.β m
        ((csampK q.β ε N + csampW q.β ε N) / csampW q.β ε N) (csampW q.β ε N) := by
  have hb0 := q.beta_pos
  obtain ⟨W, hWd⟩ : ∃ W, csampW q.β ε N = W := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K, csampK q.β ε N = K := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, K = W * m₁ := ⟨⌈Real.logb (csampQ q.β ε N) N / 5⌉₊, by
    rw [← hKd, ← hWd]; rfl⟩
  have hR : csampR q.β ε N = K + 2 * W := by unfold csampR; rw [hKd, hWd]
  rw [hWd, hKd] at hK ⊢
  rw [hWd] at hW
  rw [q.cqlow_phi_eq W K (by omega), hR]
  set e := K - W - 1 with he
  set n := 3 * W + 1 with hn
  have hen : e + n = K + 2 * W := by omega
  have hpt : csampPt q.β ((1 : Fld q.β) : ℝ) (K + 2 * W) m =
      physPoint q.β (-((m : ℝ) / q.β ^ (e + n))) := by
    unfold csampPt
    rw [hen]
    simp [neg_div]
  rw [hpt, q.cqloc_T_point h m e n]
  set x : ℝ := (m : ℝ) * q.β ^ (K + W - 1) with hx
  have hx0 : 0 ≤ x := by positivity
  obtain ⟨κ, hκ, -⟩ := (ctor_code_statement q.isPisot).1 x hx0 (2 * W) (2 * W) le_rfl
  have hxe : x / q.β ^ (2 * W) = (m : ℝ) * q.β ^ e := by
    rw [hx, show K + W - 1 = e + 2 * W by omega, pow_add]
    field_simp
  have hq : ctorProj (physPoint q.β (-(x / q.β ^ (2 * W)))) =
      ctorProj (physPoint q.β (-((m : ℝ) * q.β ^ e))) := by rw [hxe]
  obtain ⟨κ', -, hκ'⟩ := CTorCoding.castPt hq κ
  refine ⟨κ', ?_⟩
  rw [hκ', hκ, clow_word_drop x le_rfl (by omega), show 2 * W - W = W by omega]
  have hdiv : (K + W) / W * W - 1 = K + W - 1 := by
    rw [hm₁, show W * m₁ + W = W * (m₁ + 1) by ring, Nat.mul_div_cancel_left _ (by omega)]
    rw [mul_comm]
  unfold cqlocMirWord
  rw [hdiv]

/-- The tolerances of the retained readings: a displacement of size `2Q^{-14}` and its mirror
image are within the tolerance `2Q^{-10}` of `c:window-reading`. -/
theorem cqlow_ret_tol (h : q.σ = -1) {W K : ℕ} {Q : ℝ} (hQ : q.β ^ W = Q) (hQ1 : 1 ≤ Q)
    (hab : q.cqlocLip * q.β ≤ Q) (z : Fin (dimP q.β) → ℝ)
    (hz : ∀ i, |z i| ≤ 2 * Q ^ (-14 : ℝ)) :
    (∀ i, |z i| ≤ 2 * Q ^ (-10 : ℝ)) ∧
      ∀ i, |cqnAct q (q.cqlocT (K - W - 1) (3 * W + 1)) z i| ≤ 2 * Q ^ (-10 : ℝ) := by
  have hQ0 : 0 < Q := by linarith
  have hb0 := q.beta_pos
  have hLip := q.cqloc_Lip_pos h
  refine ⟨fun i => (hz i).trans (by
    have := clowF_rpow_mono hQ1 (show (-14 : ℝ) ≤ -10 by norm_num)
    linarith), fun i => ?_⟩
  refine (q.cqloc_T_lip h _ _ hz i).trans ?_
  have hbn : q.β ^ (3 * W + 1) = q.β * Q ^ (3 : ℝ) := by
    rw [pow_succ, mul_comm 3 W, pow_mul, hQ, mul_comm]
    norm_cast
  rw [hbn]
  have e1 : q.cqlocLip * (q.β * Q ^ (3 : ℝ)) * (2 * Q ^ (-14 : ℝ)) =
      2 * (q.cqlocLip * q.β) * (Q ^ (3 : ℝ) * Q ^ (-14 : ℝ)) := by ring
  rw [e1, clowF_rpow_mul hQ0]
  calc 2 * (q.cqlocLip * q.β) * Q ^ ((3 : ℝ) + -14) ≤ 2 * Q * Q ^ ((3 : ℝ) + -14) := by
        gcongr
    _ = 2 * (Q ^ (1 : ℝ) * Q ^ ((3 : ℝ) + -14)) := by rw [Real.rpow_one]; ring
    _ = 2 * Q ^ (-10 : ℝ) := by rw [clowF_rpow_mul hQ0]; norm_num

end CQuadData

end GelfondSarnak.PisotNumeration
