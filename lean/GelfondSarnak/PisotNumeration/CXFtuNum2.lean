import GelfondSarnak.PisotNumeration.CXFtuNum
import GelfondSarnak.PisotNumeration.CFOrbOrbit

/-!
# Small numerical facts of the quantitative table law

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables":
the power savings `XH^{−c}`, `Y·Y^{−c}` against `X^{1−η}` on the blocks `√X ≤ Y ≤ X`, the lower
bound `ρ^w ≥ Y^{−2εν}` for `β^w ≤ X^ε`, the monotonicity and the size of `v(n) = P(n) + b`, the
residue of `v(n)` modulo `D₋` on a progression modulo `s!·D₋`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

theorem cxftu_ZH {X H Z ε c η : ℝ} (hX : 1 ≤ X) (hc : 0 ≤ c) (hH : X ^ (ε / 2) ≤ H)
    (hη : η ≤ c * ε / 2) (_hZ0 : 0 ≤ Z) (hZ : Z ≤ X) : Z * H ^ (-c) ≤ X ^ (1 - η) := by
  have hX0 : 0 < X := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) hH
  calc Z * H ^ (-c) ≤ X * H ^ (-c) := mul_le_mul_of_nonneg_right hZ (by positivity)
    _ ≤ X ^ (1 - c * ε / 2) := cxftu_mul_neg hX hc hH
    _ ≤ X ^ (1 - η) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)

theorem cxftu_YY {X Y c η : ℝ} (hX : 1 ≤ X) (hc : 0 ≤ c) (hY : Real.sqrt X ≤ Y)
    (hYX : Y ≤ X) (hη : η ≤ c / 2) : Y * Y ^ (-c) ≤ X ^ (1 - η) := by
  have hY' : X ^ (1 / 2 : ℝ) ≤ Y := by rwa [← Real.sqrt_eq_rpow]
  have h := cxftu_ZH (ε := 1) hX hc (by simpa using hY') (by linarith : η ≤ c * 1 / 2)
    (by linarith [Real.sqrt_nonneg X]) hYX
  exact h

theorem cxftu_le_pow {X Z η : ℝ} (hX : 1 ≤ X) (hη : η ≤ 1) (hZ : Z ≤ 1) :
    Z ≤ X ^ (1 - η) :=
  hZ.trans (Real.one_le_rpow hX (by linarith))

/-- `ρ^w ≥ Y^{−2εν}` from `ρ^{−1} < β^ν`, `β^w ≤ X^ε` and `X ≤ Y²`. -/
theorem cxftu_rho_pow {β ρ X Y ε : ℝ} {ν w : ℕ} (hρ0 : 0 < ρ) (hβ : 1 < β)
    (hν : 1 / ρ < β ^ ν) (hH : β ^ w ≤ X ^ ε) (hX : 1 ≤ X) (hXY : X ≤ Y ^ 2) (hY : 1 ≤ Y)
    (hε : 0 ≤ ε) : Y ^ (-(2 * ε * ν)) ≤ ρ ^ w := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have h1 : (1 / ρ) ^ w ≤ (β ^ ν) ^ w := pow_le_pow_left₀ (by positivity) hν.le w
  have h2 : (β ^ ν) ^ w = (β ^ w) ^ ν := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h3 : (β ^ w) ^ ν ≤ (X ^ ε) ^ ν := pow_le_pow_left₀ (by positivity) hH ν
  have h4 : (X ^ ε) ^ ν ≤ Y ^ (2 * ε * ν) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    calc X ^ (ε * ν) ≤ (Y ^ 2) ^ (ε * ν) := Real.rpow_le_rpow hX0.le hXY (by positivity)
      _ = Y ^ (2 * ε * ν) := by
          rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY0.le]; push_cast; ring_nf
  have h5 : (1 / ρ) ^ w ≤ Y ^ (2 * ε * ν) := h1.trans (h2 ▸ h3.trans h4)
  rw [Real.rpow_neg hY0.le]
  rw [one_div, inv_pow] at h5
  have hρw : 0 < ρ ^ w := pow_pos hρ0 w
  calc (Y ^ (2 * ε * ν))⁻¹ ≤ ((ρ ^ w)⁻¹)⁻¹ := inv_anti₀ (by positivity) h5
    _ = ρ ^ w := inv_inv _

/-- For `c > 0`, `Y^c` eventually exceeds any constant. -/
theorem cxftu_eventually_rpow {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → K < Y ^ c := by
  have h := (tendsto_rpow_atTop hc).eventually (Filter.eventually_gt_atTop K)
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.1 h
  exact ⟨max Y₁ 1, le_max_right _ _, fun Y hY => hY₁ Y ((le_max_left _ _).trans hY)⟩

/-- Monotonicity of `v(n) = P(n) + b` above `x₁`. -/
theorem cxftu_v_mono {P : Polynomial ℚ} {x1 : ℝ}
    (hmono : MonotoneOn (fun x => (ctermPR P).eval x) (Set.Ici x1)) (b : ℕ) {n n' : ℕ}
    (hn : x1 ≤ n) (hnn' : n ≤ n') :
    (intEval P n).toNat + b ≤ (intEval P n').toNat + b := by
  have h : (ctermPR P).eval (n : ℝ) ≤ (ctermPR P).eval (n' : ℝ) :=
    hmono (Set.mem_Ici.2 hn) (Set.mem_Ici.2 (hn.trans (by exact_mod_cast hnn')))
      (by exact_mod_cast hnn')
  rw [cterm_PR_eval_nat, cterm_PR_eval_nat] at h
  have h' : P.eval (n : ℚ) ≤ P.eval (n' : ℚ) := by exact_mod_cast h
  have : intEval P n ≤ intEval P n' := Int.floor_mono h'
  have := Int.toNat_le_toNat this
  omega

/-- The size of `v(n) = P(n) + b`: `k₀ n^s ≤ v(n) − b ≤ k₃ n^s` above `x₁`. -/
theorem cxftu_v_size {P : Polynomial ℚ} (hint : IntegerValued P)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) {x1 k0 k3 : ℝ}
    (hPR : ∀ x, x1 ≤ x → k0 * x ^ P.natDegree ≤ (ctermPR P).eval x ∧
      (ctermPR P).eval x ≤ k3 * x ^ P.natDegree) (b : ℕ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : x1 ≤ n) :
    k0 * (n : ℝ) ^ P.natDegree + b ≤ (((intEval P n).toNat + b : ℕ) : ℝ) ∧
      (((intEval P n).toNat + b : ℕ) : ℝ) ≤ k3 * (n : ℝ) ^ P.natDegree + b := by
  have hc := cfOrb_cast_eval hnn hn1 b
  rw [← hc]
  obtain ⟨m, hm⟩ := hint n
  have hfl : intEval P n = m := by unfold intEval; rw [hm, Int.floor_intCast]
  have hev : ((intEval P n : ℤ) : ℝ) = (ctermPR P).eval (n : ℝ) := by
    rw [cterm_PR_eval_nat, hfl, hm]; push_cast; rfl
  push_cast
  rw [hev]
  obtain ⟨h1, h2⟩ := hPR n hn
  constructor <;> linarith

/-- The residue of `v(n)` modulo `D₋` on a progression modulo `s!·D₋`. -/
theorem cxftu_cls {P : Polynomial ℚ} (hint : IntegerValued P)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) {D : ℕ} (hD : 0 < D) (b : ℕ) (r : ℤ) :
    ∃ cls : ℕ, ∀ n : ℕ, 1 ≤ n → Int.ModEq ((P.natDegree.factorial * D : ℕ) : ℤ) n r →
      (D : ℤ) ∣ (((intEval P n).toNat + b : ℕ) : ℤ) - cls := by
  set q := P.natDegree.factorial * D with hq
  have hq0 : 0 < q := Nat.mul_pos (Nat.factorial_pos _) hD
  set r' : ℕ := (r % (q : ℤ)).toNat + q with hr'
  have hr'1 : 1 ≤ r' := by omega
  have hrr : Int.ModEq (q : ℤ) (r' : ℤ) r := by
    have h0 : 0 ≤ r % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq0.ne')
    have e : ((r' : ℕ) : ℤ) = r % (q : ℤ) + q := by
      rw [hr']; push_cast; rw [Int.toNat_of_nonneg h0]
    rw [e]
    calc r % (q : ℤ) + q ≡ r % (q : ℤ) + 0 [ZMOD (q : ℤ)] :=
          Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.2 dvd_rfl)
      _ = r % (q : ℤ) := add_zero _
      _ ≡ r [ZMOD (q : ℤ)] := Int.mod_modEq r _
  refine ⟨(intEval P r').toNat + b, fun n hn1 hn => ?_⟩
  have hnr : n ≡ r' [MOD q] := by
    have := hn.trans hrr.symm
    exact Int.natCast_modEq_iff.mp this
  have hdv := cterm_intEval_modEq P hint 0 D (n := n) (u := r') hnr
  simp only [Nat.add_zero] at hdv
  have h1 := Int.toNat_of_nonneg (cfOrb_intEval_nonneg hnn hn1)
  have h2 := Int.toNat_of_nonneg (cfOrb_intEval_nonneg hnn hr'1)
  have e : (((intEval P n).toNat + b : ℕ) : ℤ) - (((intEval P r').toNat + b : ℕ) : ℤ) =
      intEval P n - intEval P r' := by push_cast; rw [h1, h2]; ring
  rw [e]
  exact hdv

/-- Paper: c:full-automata (quantitative evaluation): the main term of a block,
`#(deep pieces)·#(positive pieces)·T·H^{E}·X^{1−c₀}` against `X^{1−η}`. -/
theorem cxftu_main_term {X H Y ε δ c0 η Cℓ Cm T₀ Kc L₀ T mP : ℝ} {κ EM : ℕ} (hX : 1 ≤ X)
    (hH0 : 0 < H) (hHX : H ≤ X ^ ε) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hδ : 0 ≤ δ)
    (hδc : δ ≤ c0 / 8) (hεM : ε * (11 + (κ : ℝ) + EM) ≤ c0 / 8) (hη : η ≤ c0 / 4)
    (hc0 : 0 < c0) (hCℓ : 0 ≤ Cℓ) (hCm : 0 ≤ Cm) (hT₀ : 0 ≤ T₀) (hKc : 0 ≤ Kc) (hL₀ : 0 ≤ L₀)
    (_hmP0 : 0 ≤ mP) (hmP : mP ≤ Cm * H) (hT0 : 0 ≤ T) (hT : T ≤ T₀ * H ^ κ) :
    Cℓ * (H ^ 10 * Y ^ (4 * δ)) * (mP * (T * (H ^ EM * (Kc * (2 * X) ^ (1 - c0) * L₀)))) ≤
      2 * Cℓ * Cm * T₀ * Kc * X ^ (1 - η) * L₀ := by
  have hX0 : 0 < X := by linarith
  have h1 : H ^ 10 * H * H ^ κ * H ^ EM ≤ X ^ (c0 / 8) := by
    have e : H ^ 10 * H * H ^ κ * H ^ EM = H ^ (11 + κ + EM) := by
      rw [pow_add, pow_add]; ring
    rw [e]
    refine (cfOrb_pow_le_rpow hX0.le hH0.le hHX _).trans
      (Real.rpow_le_rpow_of_exponent_le hX ?_)
    push_cast; linarith
  have h2 : Y ^ (4 * δ) ≤ X ^ (c0 / 2) :=
    (Real.rpow_le_rpow hY0 hYX (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
  have h3 : (2 * X) ^ (1 - c0) ≤ 2 * X ^ (1 - c0) := by
    rw [Real.mul_rpow (by norm_num) hX0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 : ℝ) ^ (1 - c0) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have h4 : X ^ (c0 / 8) * X ^ (c0 / 2) * X ^ (1 - c0) ≤ X ^ (1 - η) := by
    rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hYp : 0 ≤ Y ^ (4 * δ) := Real.rpow_nonneg hY0 _
  calc Cℓ * (H ^ 10 * Y ^ (4 * δ)) * (mP * (T * (H ^ EM * (Kc * (2 * X) ^ (1 - c0) * L₀))))
      ≤ Cℓ * (H ^ 10 * Y ^ (4 * δ)) * ((Cm * H) * ((T₀ * H ^ κ) *
          (H ^ EM * (Kc * (2 * X ^ (1 - c0)) * L₀)))) := by
        gcongr
    _ = 2 * Cℓ * Cm * T₀ * Kc * L₀ * (H ^ 10 * H * H ^ κ * H ^ EM) * Y ^ (4 * δ) *
          X ^ (1 - c0) := by ring
    _ ≤ 2 * Cℓ * Cm * T₀ * Kc * L₀ * X ^ (c0 / 8) * X ^ (c0 / 2) * X ^ (1 - c0) := by
        gcongr
    _ = 2 * Cℓ * Cm * T₀ * Kc * L₀ * (X ^ (c0 / 8) * X ^ (c0 / 2) * X ^ (1 - c0)) := by ring
    _ ≤ 2 * Cℓ * Cm * T₀ * Kc * L₀ * X ^ (1 - η) := by gcongr
    _ = 2 * Cℓ * Cm * T₀ * Kc * X ^ (1 - η) * L₀ := by ring

end GelfondSarnak.PisotNumeration
