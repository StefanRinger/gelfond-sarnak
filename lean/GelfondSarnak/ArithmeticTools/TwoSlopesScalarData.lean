import GelfondSarnak.ArithmeticTools.TwoSlopesScalarParams

/-!
# The scalar gap data

Paper, proof of Lemma `b:two-slopes`, scalar case. For an active reference character the carry
family with the parameters of `TwoSlopesScalarParams.lean` gives the strict scalar block gap on
every block whose offsets of the reference slope avoid their bad sets. The threshold
`p₀ = J'` (the number of labels of the other slope) is chosen before `c, d` and the weights.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata

/-- The ceiling of the carry family is at most `q^ℓ`. -/
theorem ts_scalar_e₀_le {c Z A k h e₀ : ℕ} (hA : A ≤ Z) (hk : k < c) (hh : h < c)
    (he₀ : c * e₀ = A + Z * k + h) : e₀ ≤ Z := by
  have h1 : Z * k + Z ≤ Z * c := by
    have := Nat.mul_le_mul_left Z (show k + 1 ≤ c by omega)
    rw [mul_add, mul_one] at this
    exact this
  have h2 : c * e₀ < c * (Z + 1) := by
    rw [mul_add, mul_one]
    have : Z * c = c * Z := mul_comm _ _
    omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h2)

/-- The leading input of the carry family is a block digit. -/
theorem ts_scalar_lead_lt {q ell len R b v e₀ U c : ℕ} (hq : 2 ≤ q)
    (hb : b = ell + (len + 1) + R) (hv : v < q ^ R) (he₀ : e₀ ≤ q ^ ell) (hU : U < q ^ len) :
    v * (q ^ ell * q ^ (len + 1)) + e₀ + q ^ ell * (U / c) < q ^ b := by
  have hq0 : 0 < q := by omega
  have hUc : U / c + 1 ≤ q ^ len := by
    have := Nat.div_le_self U c
    omega
  have h1 : e₀ + q ^ ell * (U / c) ≤ q ^ ell * q ^ len := by
    have := Nat.mul_le_mul_left (q ^ ell) hUc
    rw [mul_add, mul_one] at this
    omega
  have h2 : q ^ ell * q ^ len < q ^ ell * q ^ (len + 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) (by omega)) (pow_pos hq0 ell)
  have h3 : v * (q ^ ell * q ^ (len + 1)) + q ^ ell * q ^ (len + 1) ≤
      q ^ R * (q ^ ell * q ^ (len + 1)) := by
    have := Nat.mul_le_mul_right (q ^ ell * q ^ (len + 1)) (show v + 1 ≤ q ^ R by omega)
    rw [add_mul, one_mul] at this
    exact this
  have hbpow : q ^ b = q ^ R * (q ^ ell * q ^ (len + 1)) := by
    rw [hb, pow_add, pow_add]
    ring
  omega

/-- The control values of the carry family are below `q^(c+2)`. -/
theorem ts_scalar_control_lt {q c j N : ℕ} (hq : 2 ≤ q) (hj : j < q) (hN : N < c) :
    j + q ^ 2 * N < q ^ (c + 2) := by
  have hq2 : q ≤ q ^ 2 := by nlinarith
  have h1 : q ^ 2 * (N + 1) ≤ q ^ 2 * c := Nat.mul_le_mul_left _ hN
  have h2 : c < q ^ c := Nat.lt_pow_self (by omega)
  have h3 : q ^ 2 * c < q ^ 2 * q ^ c := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
  have h4 : q ^ (c + 2) = q ^ 2 * q ^ c := by rw [pow_add]; ring
  rw [mul_add, mul_one] at h1
  omega

/-- Paper, proof of `b:two-slopes`, scalar case: the threshold `p₀ = J'` and, for admissible
slopes and an active reference character, the data of a strict scalar block gap. -/
theorem exists_tsScalarGapData {q s : ℕ} {O' : Type*} [Fintype O'] (j₀ : Fin s) (hq : 2 ≤ q)
    {a : ℕ} (ha : 1 ≤ a) :
    ∃ p₀ : ℕ, ∀ c d : ℕ, ∀ hdc : d ≤ c, d < c → 1 ≤ d → Nat.Coprime c q → Nat.Coprime d q →
      Nat.Coprime c d → (∀ l : ℕ, l.Prime → l ∣ c → p₀ < l) →
      ∀ (w : ℕ → ℝ) (wf : ({j : Fin s // j ≠ j₀} ⊕ O') → ℕ → ℝ), w 0 = 0 →
        (∀ o, wf o 0 = 0) → 0 < carryDefect q w →
        Nonempty (TSScalarGapData j₀ (tsTwoProfile j₀ O' c d hdc) hq w wf a) := by
  refine ⟨Fintype.card O', ?_⟩
  intro c d hdc hdlt hd1 hcq hdq hcd hfac w wf hw hwf hact
  have hq0 : 0 < q := by omega
  have hq1 : 1 < q := by omega
  have hc1 : 1 < c := by omega
  have hcO : Fintype.card O' < c := by
    obtain ⟨l, hl, hlc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
    have h1 := hfac l hl hlc
    have h2 := Nat.le_of_dvd (by omega) hlc
    omega
  have hs : 1 ≤ s := by
    have := j₀.isLt
    omega
  -- the active digit
  obtain ⟨j, _hj1, hjq, hjloss⟩ := carryDefect_attained_as_pairLoss hq w
  have hjne : e (defectIncrement q w j) ≠ 1 := by
    intro h1
    rw [h1] at hjloss
    have h2 : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
    rw [h2] at hjloss
    linarith
  -- parameters
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = slopeCarryBound a c := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = c * (a + 3) * a := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = X + C₀ := ⟨_, rfl⟩
  obtain ⟨len, hlen⟩ : ∃ len, len = c + 2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = s + Fintype.card O' := ⟨_, rfl⟩
  obtain ⟨ell, hell⟩ : ∃ ell, ell = 8 * s * (X + c + lam) + c * (lam + d) + 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ell + (len + 1) + R := ⟨_, rfl⟩
  have hZ : ell < q ^ ell := Nat.lt_pow_self hq1
  have hZpos : 0 < q ^ ell := pow_pos hq0 ell
  have hbig : X + c + lam ≤ 8 * s * (X + c + lam) := Nat.le_mul_of_pos_left _ (by omega)
  have hlamd : c * lam + d * c = c * (lam + d) := by ring
  have hXZ : X ≤ q ^ ell := by omega
  have hroomC : c + C₀ < q ^ ell := by omega
  have hmesh : c * lam + d * c < q ^ ell := by omega
  have hXa : a + 3 ≤ X := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ c by omega) (le_refl (a + 3))) ha
    rw [hX]
    simpa using this
  have hbpowle : q ^ ell ≤ q ^ b := Nat.pow_le_pow_right hq0 (by omega)
  have hinc : a + 3 < q ^ b := by omega
  -- the bad sets
  obtain ⟨bad, hbad⟩ : ∃ bad : Fin s → Finset (Fin (q ^ b)), bad = fun _ =>
      Finset.univ.filter fun D : Fin (q ^ b) =>
        D.val % q ^ ell < X ∨ q ^ ell ≤ D.val % q ^ ell + (c + lam) := ⟨_, rfl⟩
  have hbpow : q ^ b = q ^ ell * q ^ ((len + 1) + R) := by rw [hb, ← pow_add, Nat.add_assoc]
  have hcard (i : Fin s) : (bad i).card ≤ q ^ ((len + 1) + R) * (X + (c + lam)) := by
    have h := card_fin_mod_filter hZpos hbpow
      (fun r => r < X ∨ q ^ ell ≤ r + (c + lam))
    have h' : (bad i).card =
        q ^ ((len + 1) + R) * (Finset.univ.filter fun r : Fin (q ^ ell) =>
          r.val < X ∨ q ^ ell ≤ r.val + (c + lam)).card := by
      rw [hbad]
      exact h
    rw [h']
    exact Nat.mul_le_mul_left _ (card_scalar_bad_residues (q ^ ell) X (c + lam))
  have hfraction (i : Fin s) :
      ((bad i).card : ℝ) / (q ^ b : ℕ) ≤ 1 / (8 * (s : ℝ)) := by
    have hnat : (bad i).card * (8 * s) ≤ 1 * q ^ b := by
      have h1 : 8 * s * (X + (c + lam)) ≤ q ^ ell := by rw [← Nat.add_assoc]; omega
      calc (bad i).card * (8 * s) ≤ q ^ ((len + 1) + R) * (X + (c + lam)) * (8 * s) :=
            Nat.mul_le_mul_right _ (hcard i)
        _ = q ^ ((len + 1) + R) * (8 * s * (X + (c + lam))) := by ring
        _ ≤ q ^ ((len + 1) + R) * q ^ ell := Nat.mul_le_mul_left _ h1
        _ = 1 * q ^ b := by rw [hbpow]; ring
    have hpos : (0 : ℝ) < (q ^ b : ℕ) := by exact_mod_cast pow_pos hq0 b
    have hspos : (0 : ℝ) < 8 * (s : ℝ) := by
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    rw [div_le_div_iff₀ hpos hspos]
    exact_mod_cast hnat
  refine ⟨⟨b, (by omega), bad, fun i _ => hfraction i, ?_⟩⟩
  -- the gap on good blocks
  intro D hD state
  obtain ⟨A, hA⟩ : ∃ A, A = q ^ ell - X := ⟨_, rfl⟩
  have hAX : A + X = q ^ ell := by omega
  obtain ⟨k, hk, hkgood⟩ := exists_scalar_residue (O := O') hZpos (by omega : 0 < c) hcd.symm A
    lam hmesh hcO (fun o => (D (Sum.inr o)).val)
  obtain ⟨e₀, he₀def⟩ : ∃ e₀, e₀ = tsCeil (q ^ ell) c A k := ⟨_, rfl⟩
  obtain ⟨h, hh, he₀⟩ := tsCeil_spec (Z := q ^ ell) (by omega : 0 < c) A k
  rw [← he₀def] at he₀ hkgood
  let σ := tsTwoProfile j₀ O' c d hdc
  have hσmain : σ.main = c := rfl
  have hmargin : ∀ o, ((D o).val + σ.foreign o * e₀) % q ^ ell +
      (σ.main * (a + 3) * a + slopeCarryBound a σ.main) < q ^ ell := by
    have hlam' : σ.main * (a + 3) * a + slopeCarryBound a σ.main = lam := by
      rw [hσmain, hlam, hX, hC₀]
    rw [hlam']
    rintro (i | o)
    · have hnot := hD i
      rw [hbad] at hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt, not_le] at hnot
      exact ts_scalar_margin_of_good hAX he₀ hh hnot.1 hnot.2
    · exact hkgood o
  -- the control values
  obtain ⟨N₁, hN₁, hU₁⟩ := ts_exists_residue_word hc1 hcq.symm j k hk
  obtain ⟨N₀, hN₀, hU₀⟩ := ts_exists_residue_word hc1 hcq.symm 0 k hk
  have hU₁' : c * ((j + q ^ 2 * N₁) / c) + k = j + q ^ 2 * N₁ := by
    have := Nat.div_add_mod (j + q ^ 2 * N₁) c
    omega
  have hU₀' : c * ((0 + q ^ 2 * N₀) / c) + k = 0 + q ^ 2 * N₀ := by
    have := Nat.div_add_mod (0 + q ^ 2 * N₀) c
    omega
  have hU₁lt : j + q ^ 2 * N₁ < q ^ len := by rw [hlen]; exact ts_scalar_control_lt hq hjq hN₁
  have hU₀lt : 0 + q ^ 2 * N₀ < q ^ len := by rw [hlen]; exact ts_scalar_control_lt hq hq0 hN₀
  -- the top choice
  have hlabels : Fintype.card ({i : Fin s // i ≠ j₀} ⊕ O') < q ^ R := by
    rw [Fintype.card_sum]
    have h1 := Fintype.card_subtype_le (fun i : Fin s => i ≠ j₀)
    rw [Fintype.card_fin] at h1
    have h2 : R < q ^ R := Nat.lt_pow_self hq1
    omega
  have hcopR : ∀ o, Nat.Coprime (σ.foreign o) (q ^ R) := by
    rintro (i | o)
    · exact Nat.Coprime.pow_right R hcq
    · exact Nat.Coprime.pow_right R hdq
  obtain ⟨v, hv, htop⟩ := exists_scalar_top (pow_pos hq0 R) σ.foreign hcopR
    (fun o => ((D o).val + σ.foreign o * e₀) / q ^ ell / q ^ (len + 1)) hlabels
  -- the two inputs
  have he₀le : e₀ ≤ q ^ ell := ts_scalar_e₀_le (by omega) hk hh he₀
  let ν : (U : ℕ) → U < q ^ len → CarryInput (a) (q ^ b) := fun U hU =>
    (⟨v * (q ^ ell * q ^ (len + 1)) + e₀ + q ^ ell * (U / c),
      ts_scalar_lead_lt hq hb hv he₀le hU⟩, fun _ => ⟨a + 3, hinc⟩)
  obtain ⟨hstep, hphase⟩ := ts_scalar_pair σ hq ha w wf hw hwf hb (k := k) (h := h) (A := A)
    (e₀ := e₀) (by rw [hσmain, ← hX]; exact hAX) he₀ hh (by rw [hσmain, ← hC₀]; exact hroomC)
    hU₀' hU₁' hU₀lt hU₁lt v D state hmargin htop (ν _ hU₀lt) (ν _ hU₁lt) rfl rfl
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨ν _ hU₁lt, ν _ hU₀lt, hstep, ?_⟩
  apply ts_scalar_phase_ne w hjne
  rw [hphase]
  congr 1
  have hinc₁ := ts_weight_increment hq w hw hjq N₁
  have hinc₀ := ts_weight_increment hq w hw hq0 N₀
  rw [hinc₁, hinc₀, zero_add, extendedWeight_of_lt w hq1, hw]
  unfold defectIncrement
  ring

end GelfondSarnak.ArithmeticTools
