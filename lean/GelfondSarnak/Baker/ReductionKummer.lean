import GelfondSarnak.Baker.ReductionCriterion
import Mathlib.NumberTheory.Height.NumberField

/-!
# Kummer reduction of `log γ` to a Kummer triple

Paper: `cllt:sparse`, eq. `cllt:jointbaker`. Replaces Cijsouw–Waldschmidt, Compositio Math. 34
(1977), Proposition 2 (§5). Starting from `δ₀ = γ`, while some `√(u^{e₁} v^{e₂} δ_k) ∈ K`, put
`δ_{k+1} = √(u^{e₁} v^{e₂} δ_k)`. Then
* `log γ = 2^k log δ_k + α_k log u + β_k log v` with `|α_k|, |β_k| < 2^k`;
* `2^k h(δ_k) ≤ h(γ) + 2^k (h(u) + h(v))` (Weil height, `h(δ²) = 2 h(δ)`).
After `k₀ = log₂ ⌈h(γ)⌉ + 1` steps the `δ_k` lie in the finite set `h ≤ h(u) + h(v) + 1`
(Northcott). Either the process stops within `n₀` further steps (Kummer triple, via
`kummerTripleCriterion`), or two `δ`'s coincide and `log γ` depends on `log u, log v`.
Proves `KummerReductionStatement`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.Baker

open LambertDigits.Transcendence.LinearForms Height

/-- The radicand `u^{e₁} v^{e₂} δ`. -/
def kummerRadicand (b : BakerPair) (e : Fin 2 × Fin 2) (δ : b.K) : ℝ :=
  (b.u : ℝ) ^ (e.1 : ℕ) * (b.v : ℝ) ^ (e.2 : ℕ) * (δ : ℝ)

/-- Some square root `√(u^{e₁} v^{e₂} δ)` lies in `K`. -/
def KummerActive (b : BakerPair) (δ : b.K) : Prop :=
  ∃ e : Fin 2 × Fin 2, Real.sqrt (kummerRadicand b e δ) ∈ b.K

open scoped Classical in
/-- The Kummer descent `(δ_k, α_k, β_k)`. -/
def kummerSeq (b : BakerPair) (γ : b.K) : ℕ → b.K × ℤ × ℤ
  | 0 => (γ, 0, 0)
  | k + 1 =>
    if h : KummerActive b (kummerSeq b γ k).1 then
      (⟨Real.sqrt (kummerRadicand b (Classical.choose h) (kummerSeq b γ k).1),
          Classical.choose_spec h⟩,
        (kummerSeq b γ k).2.1 - 2 ^ k * (((Classical.choose h).1 : ℕ) : ℤ),
        (kummerSeq b γ k).2.2 - 2 ^ k * (((Classical.choose h).2 : ℕ) : ℤ))
    else kummerSeq b γ k

theorem kummerRadicand_pos (b : BakerPair) (e : Fin 2 × Fin 2) {δ : b.K} (hδ : 0 < (δ : ℝ)) :
    0 < kummerRadicand b e δ := by
  unfold kummerRadicand
  have hu : (0 : ℝ) < (b.u : ℝ) := by linarith [b.u_gt_one]
  have hv : (0 : ℝ) < (b.v : ℝ) := by linarith [b.v_gt_one]
  positivity

theorem kummerSeq_pos (b : BakerPair) {γ : b.K} (hγ : 0 < (γ : ℝ)) :
    ∀ k, 0 < ((kummerSeq b γ k).1 : ℝ) := by
  intro k
  induction k with
  | zero => exact hγ
  | succ k ih =>
    rw [kummerSeq]
    split_ifs with h
    · exact Real.sqrt_pos.mpr (kummerRadicand_pos b _ ih)
    · exact ih

theorem kummerSeq_succ_of_active (b : BakerPair) (γ : b.K) (k : ℕ)
    (h : KummerActive b (kummerSeq b γ k).1) :
    ∃ e : Fin 2 × Fin 2,
      ((kummerSeq b γ (k + 1)).1 : ℝ) = Real.sqrt (kummerRadicand b e (kummerSeq b γ k).1) ∧
      (kummerSeq b γ (k + 1)).2.1 = (kummerSeq b γ k).2.1 - 2 ^ k * ((e.1 : ℕ) : ℤ) ∧
      (kummerSeq b γ (k + 1)).2.2 = (kummerSeq b γ k).2.2 - 2 ^ k * ((e.2 : ℕ) : ℤ) := by
  refine ⟨Classical.choose h, ?_⟩
  rw [kummerSeq, dite_eq_left h]
  exact ⟨rfl, rfl, rfl⟩

/-- The first `k` steps are active. -/
def KummerSeqActive (b : BakerPair) (γ : b.K) (k : ℕ) : Prop :=
  ∀ i < k, KummerActive b (kummerSeq b γ i).1

theorem fin_two_val_le_one (e : Fin 2) : ((e : ℕ) : ℝ) ≤ 1 := by
  have := e.isLt
  exact_mod_cast (show (e : ℕ) ≤ 1 by omega)

/-- One step of the descent: logarithm and height. -/
theorem kummer_step_facts (b : BakerPair) (e : Fin 2 × Fin 2) (δ δ' : b.K)
    (hδ : 0 < (δ : ℝ)) (hδ' : (δ' : ℝ) = Real.sqrt (kummerRadicand b e δ)) :
    Real.log (δ : ℝ) = 2 * Real.log (δ' : ℝ) - ((e.1 : ℕ) : ℝ) * Real.log (b.u : ℝ) -
        ((e.2 : ℕ) : ℝ) * Real.log (b.v : ℝ) ∧
      2 * logHeight₁ δ' ≤ logHeight₁ δ + (logHeight₁ b.u + logHeight₁ b.v) := by
  have hu : (0 : ℝ) < (b.u : ℝ) := by linarith [b.u_gt_one]
  have hv : (0 : ℝ) < (b.v : ℝ) := by linarith [b.v_gt_one]
  have hR := kummerRadicand_pos b e hδ
  constructor
  · rw [hδ', Real.log_sqrt hR.le]
    unfold kummerRadicand
    rw [Real.log_mul (by positivity) hδ.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    ring
  · have hsq : δ' ^ 2 = b.u ^ (e.1 : ℕ) * b.v ^ (e.2 : ℕ) * δ := by
      apply Subtype.ext
      have : ((δ' ^ 2 : b.K) : ℝ) = (δ' : ℝ) ^ 2 := by push_cast; rfl
      rw [this, hδ', Real.sq_sqrt hR.le]
      unfold kummerRadicand
      push_cast
      rfl
    have h1 : logHeight₁ (δ' ^ 2) = 2 * logHeight₁ δ' := by
      rw [logHeight₁_pow]; push_cast; ring
    have h2 : logHeight₁ (b.u ^ (e.1 : ℕ) * b.v ^ (e.2 : ℕ) * δ) ≤
        ((e.1 : ℕ) : ℝ) * logHeight₁ b.u + ((e.2 : ℕ) : ℝ) * logHeight₁ b.v +
          logHeight₁ δ := by
      calc logHeight₁ (b.u ^ (e.1 : ℕ) * b.v ^ (e.2 : ℕ) * δ)
          ≤ logHeight₁ (b.u ^ (e.1 : ℕ) * b.v ^ (e.2 : ℕ)) + logHeight₁ δ :=
            logHeight₁_mul_le _ _
        _ ≤ logHeight₁ (b.u ^ (e.1 : ℕ)) + logHeight₁ (b.v ^ (e.2 : ℕ)) + logHeight₁ δ := by
            have := logHeight₁_mul_le (b.u ^ (e.1 : ℕ)) (b.v ^ (e.2 : ℕ))
            linarith
        _ = _ := by rw [logHeight₁_pow, logHeight₁_pow]
    have he1 := fin_two_val_le_one e.1
    have he2 := fin_two_val_le_one e.2
    have hu0 := zero_le_logHeight₁ b.u
    have hv0 := zero_le_logHeight₁ b.v
    have h3 : ((e.1 : ℕ) : ℝ) * logHeight₁ b.u ≤ logHeight₁ b.u := by nlinarith
    have h4 : ((e.2 : ℕ) : ℝ) * logHeight₁ b.v ≤ logHeight₁ b.v := by nlinarith
    rw [← h1, hsq]
    linarith

/-- The invariants of the descent while it is active. -/
theorem kummerSeq_invariant (b : BakerPair) {γ : b.K} (hγ : 0 < (γ : ℝ)) :
    ∀ k, KummerSeqActive b γ k →
      Real.log (γ : ℝ) = (2 : ℝ) ^ k * Real.log ((kummerSeq b γ k).1 : ℝ) +
          ((kummerSeq b γ k).2.1 : ℝ) * Real.log (b.u : ℝ) +
          ((kummerSeq b γ k).2.2 : ℝ) * Real.log (b.v : ℝ) ∧
        |((kummerSeq b γ k).2.1 : ℝ)| ≤ (2 : ℝ) ^ k - 1 ∧
        |((kummerSeq b γ k).2.2 : ℝ)| ≤ (2 : ℝ) ^ k - 1 ∧
        (2 : ℝ) ^ k * logHeight₁ (kummerSeq b γ k).1 ≤
          logHeight₁ γ + (2 : ℝ) ^ k * (logHeight₁ b.u + logHeight₁ b.v) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [kummerSeq, pow_zero, one_mul, Int.cast_zero, zero_mul, add_zero, abs_zero,
      sub_self, le_refl, true_and]
    linarith [zero_le_logHeight₁ b.u, zero_le_logHeight₁ b.v]
  | succ k ih =>
    intro hact
    have hactk : KummerSeqActive b γ k := fun i hi => hact i (by omega)
    obtain ⟨hlog, hα, hβ, hh⟩ := ih hactk
    obtain ⟨e, hδ', hα', hβ'⟩ := kummerSeq_succ_of_active b γ k (hact k (by omega))
    have hpos := kummerSeq_pos b hγ k
    obtain ⟨hstep, hheight⟩ := kummer_step_facts b e _ _ hpos hδ'
    have he1 := fin_two_val_le_one e.1
    have he2 := fin_two_val_le_one e.2
    have he1' : (0 : ℝ) ≤ ((e.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have he2' : (0 : ℝ) ≤ ((e.2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [hα', hβ']
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hlog, hstep]
      ring
    · calc |((kummerSeq b γ k).2.1 : ℝ) - (2 : ℝ) ^ k * ((e.1 : ℕ) : ℝ)|
          ≤ |((kummerSeq b γ k).2.1 : ℝ)| + |(2 : ℝ) ^ k * ((e.1 : ℕ) : ℝ)| := abs_sub _ _
        _ ≤ ((2 : ℝ) ^ k - 1) + (2 : ℝ) ^ k := by
            rw [abs_of_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ k * ((e.1 : ℕ) : ℝ) by positivity)]
            nlinarith
        _ = (2 : ℝ) ^ (k + 1) - 1 := by ring
    · calc |((kummerSeq b γ k).2.2 : ℝ) - (2 : ℝ) ^ k * ((e.2 : ℕ) : ℝ)|
          ≤ |((kummerSeq b γ k).2.2 : ℝ)| + |(2 : ℝ) ^ k * ((e.2 : ℕ) : ℝ)| := abs_sub _ _
        _ ≤ ((2 : ℝ) ^ k - 1) + (2 : ℝ) ^ k := by
            rw [abs_of_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ k * ((e.2 : ℕ) : ℝ) by positivity)]
            nlinarith
        _ = (2 : ℝ) ^ (k + 1) - 1 := by ring
    · have := mul_le_mul_of_nonneg_left hheight h2k.le
      calc (2 : ℝ) ^ (k + 1) * logHeight₁ (kummerSeq b γ (k + 1)).1
          = (2 : ℝ) ^ k * (2 * logHeight₁ (kummerSeq b γ (k + 1)).1) := by ring
        _ ≤ (2 : ℝ) ^ k * (logHeight₁ (kummerSeq b γ k).1 +
              (logHeight₁ b.u + logHeight₁ b.v)) := this
        _ ≤ logHeight₁ γ + (2 : ℝ) ^ (k + 1) * (logHeight₁ b.u + logHeight₁ b.v) := by
            rw [pow_succ]
            nlinarith

/-- `⌈h⌉ < 2^{k₀}` and `2^{k₀} ≤ 2 (h + 1)` for `k₀ = log₂ ⌈h⌉ + 1`. -/
theorem kummer_start_bounds {h : ℝ} (hh : 0 ≤ h) :
    h < (2 : ℝ) ^ (Nat.log 2 ⌈h⌉₊ + 1) ∧ (2 : ℝ) ^ (Nat.log 2 ⌈h⌉₊ + 1) ≤ 2 * (h + 1) := by
  set n := ⌈h⌉₊ with hn
  have hlt : n < 2 ^ (Nat.log 2 n).succ := Nat.lt_pow_succ_log_self (by norm_num) n
  have hceil : (n : ℝ) < h + 1 := Nat.ceil_lt_add_one hh
  have hle : h ≤ (n : ℝ) := Nat.le_ceil h
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ h + 1 := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, Nat.log_zero_right, pow_zero]; linarith
    · have : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast this
      linarith
  constructor
  · have : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt
    linarith
  · rw [pow_succ]
    linarith

/-- **Kummer reduction** (proof of `KummerReductionStatement`). -/
theorem kummerReduction : KummerReductionStatement := by
  classical
  intro b
  set c₀ := logHeight₁ b.u + logHeight₁ b.v with hc₀
  have hc₀0 : 0 ≤ c₀ := by
    have := zero_le_logHeight₁ b.u; have := zero_le_logHeight₁ b.v; linarith
  have hfin := NumberField.finite_setOfPred_logHeight₁_le b.K (c₀ + 1)
  set S₀ := hfin.toFinset with hS₀
  set n₀ := S₀.card with hn₀
  refine ⟨3 * 4 ^ (n₀ + 1) + c₀ + 1, by positivity, ?_⟩
  intro γ hγ
  set h := logHeight₁ γ with hhdef
  have hh0 : 0 ≤ h := zero_le_logHeight₁ γ
  set k₀ := Nat.log 2 ⌈h⌉₊ + 1 with hk₀
  obtain ⟨hk₀lt, hk₀le⟩ := kummer_start_bounds hh0
  rw [← hk₀] at hk₀lt hk₀le
  have h4 : (2 : ℝ) ^ (n₀ + 1) ≤ 4 ^ (n₀ + 1) := by
    apply pow_le_pow_left₀ (by norm_num) (by norm_num)
  have h4pos : (0 : ℝ) ≤ 4 ^ (n₀ + 1) := by positivity
  -- `2^k ≤ 2^{n₀+1} (h + 1)` for `k ≤ k₀ + n₀`
  have hpowk : ∀ k, k ≤ k₀ + n₀ → (2 : ℝ) ^ k ≤ 2 ^ (n₀ + 1) * (h + 1) := by
    intro k hk
    calc (2 : ℝ) ^ k ≤ 2 ^ (k₀ + n₀) := pow_le_pow_right₀ (by norm_num) hk
      _ = 2 ^ k₀ * 2 ^ n₀ := pow_add _ _ _
      _ ≤ 2 * (h + 1) * 2 ^ n₀ := mul_le_mul_of_nonneg_right hk₀le (by positivity)
      _ = 2 ^ (n₀ + 1) * (h + 1) := by ring
  have hinv := kummerSeq_invariant b hγ
  by_cases hall : KummerSeqActive b γ (k₀ + n₀)
  · -- dependent case: two equal `δ` among `k₀, …, k₀ + n₀`
    left
    have hmaps : ∀ i ∈ Finset.range (n₀ + 1), (kummerSeq b γ (k₀ + i)).1 ∈ S₀ := by
      intro i hi
      have hi' : i ≤ n₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hS₀, Set.Finite.mem_toFinset]
      obtain ⟨-, -, -, hht⟩ := hinv (k₀ + i) (fun j hj => hall j (by omega))
      have hpos : (0 : ℝ) < 2 ^ (k₀ + i) := by positivity
      have hge : h ≤ (2 : ℝ) ^ (k₀ + i) := by
        have : (2 : ℝ) ^ k₀ ≤ 2 ^ (k₀ + i) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      show logHeight₁ (kummerSeq b γ (k₀ + i)).1 ≤ c₀ + 1
      by_contra hcon
      push Not at hcon
      have := mul_lt_mul_of_pos_left hcon hpos
      nlinarith
    obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by rw [Finset.card_range]; omega) hmaps
    -- order the two indices
    obtain ⟨I, J, hIJ, hJ, hδ⟩ : ∃ I J, I < J ∧ J ≤ k₀ + n₀ ∧
        (kummerSeq b γ I).1 = (kummerSeq b γ J).1 := by
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact ⟨k₀ + i, k₀ + j, by omega, by omega, heq⟩
      · exact ⟨k₀ + j, k₀ + i, by omega, by omega, heq.symm⟩
    obtain ⟨hlI, hαI, hβI, -⟩ := hinv I (fun m hm => hall m (by omega))
    obtain ⟨hlJ, hαJ, hβJ, -⟩ := hinv J (fun m hm => hall m (by omega))
    set αI := (kummerSeq b γ I).2.1
    set βI := (kummerSeq b γ I).2.2
    set αJ := (kummerSeq b γ J).2.1
    set βJ := (kummerSeq b γ J).2.2
    set L := Real.log ((kummerSeq b γ J).1 : ℝ) with hL
    rw [hδ, ← hL] at hlI
    have h2I : 2 ^ I < 2 ^ J := Nat.pow_lt_pow_right (by norm_num) hIJ
    set cN : ℕ := 2 ^ J - 2 ^ I with hcN
    have hcNr : (cN : ℝ) = (2 : ℝ) ^ J - 2 ^ I := by
      rw [hcN, Nat.cast_sub h2I.le]; push_cast; ring
    refine ⟨cN, (2 : ℤ) ^ I * (αI - αJ) + (cN : ℤ) * αI, (2 : ℤ) ^ I * (βI - βJ) + (cN : ℤ) * βI,
      ?_, ?_, ?_, ?_, ?_⟩
    · have : 1 ≤ 2 ^ I := Nat.one_le_two_pow
      omega
    · have hJ2 : (2 : ℝ) ^ I ≥ 0 := by positivity
      have hJb := hpowk J hJ
      have hh1 : (1 : ℝ) ≤ h + 1 := by linarith
      have hsq : h + 1 ≤ (h + 1) ^ 2 := by nlinarith
      rw [hcNr]
      calc (2 : ℝ) ^ J - 2 ^ I ≤ 2 ^ J := by linarith
        _ ≤ 2 ^ (n₀ + 1) * (h + 1) := hJb
        _ ≤ (3 * 4 ^ (n₀ + 1) + c₀ + 1) * (h + 1) ^ 2 := by
            apply mul_le_mul (by linarith) hsq (by linarith) (by positivity)
    · -- the coefficient bounds
      have hI : (2 : ℝ) ^ I ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hIJ.le
      have hJb := hpowk J hJ
      have hc0 : (0 : ℝ) ≤ (cN : ℝ) := Nat.cast_nonneg _
      have hcJ : (cN : ℝ) ≤ 2 ^ J := by rw [hcNr]; linarith [pow_pos (two_pos : (0:ℝ) < 2) I]
      have hpI : (0 : ℝ) ≤ 2 ^ I := by positivity
      have hdiff : |(αI : ℝ) - αJ| ≤ 2 * 2 ^ J := by
        calc |(αI : ℝ) - αJ| ≤ |(αI : ℝ)| + |(αJ : ℝ)| := abs_sub _ _
          _ ≤ 2 * 2 ^ J := by linarith
      have key : |((((2 : ℤ) ^ I * (αI - αJ) + (cN : ℤ) * αI : ℤ)) : ℝ)| ≤
          3 * ((2 : ℝ) ^ J) ^ 2 := by
        push_cast
        calc |(2 : ℝ) ^ I * ((αI : ℝ) - αJ) + (cN : ℝ) * αI|
            ≤ |(2 : ℝ) ^ I * ((αI : ℝ) - αJ)| + |(cN : ℝ) * αI| := abs_add_le _ _
          _ = 2 ^ I * |(αI : ℝ) - αJ| + (cN : ℝ) * |(αI : ℝ)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hpI, abs_of_nonneg hc0]
          _ ≤ 2 ^ J * (2 * 2 ^ J) + 2 ^ J * 2 ^ J := by
              apply add_le_add
              · exact mul_le_mul hI hdiff (abs_nonneg _) (by positivity)
              · exact mul_le_mul hcJ (by linarith) (abs_nonneg _) (by positivity)
          _ = 3 * (2 ^ J) ^ 2 := by ring
      refine key.trans ?_
      have hsq : ((2 : ℝ) ^ J) ^ 2 ≤ (2 ^ (n₀ + 1) * (h + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hJb 2
      have h44 : ((2 : ℝ) ^ (n₀ + 1)) ^ 2 = 4 ^ (n₀ + 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc 3 * ((2 : ℝ) ^ J) ^ 2 ≤ 3 * (2 ^ (n₀ + 1) * (h + 1)) ^ 2 := by linarith
        _ = 3 * 4 ^ (n₀ + 1) * (h + 1) ^ 2 := by rw [mul_pow, h44]; ring
        _ ≤ (3 * 4 ^ (n₀ + 1) + c₀ + 1) * (h + 1) ^ 2 := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hI : (2 : ℝ) ^ I ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hIJ.le
      have hJb := hpowk J hJ
      have hc0 : (0 : ℝ) ≤ (cN : ℝ) := Nat.cast_nonneg _
      have hcJ : (cN : ℝ) ≤ 2 ^ J := by rw [hcNr]; linarith [pow_pos (two_pos : (0:ℝ) < 2) I]
      have hpI : (0 : ℝ) ≤ 2 ^ I := by positivity
      have hdiff : |(βI : ℝ) - βJ| ≤ 2 * 2 ^ J := by
        calc |(βI : ℝ) - βJ| ≤ |(βI : ℝ)| + |(βJ : ℝ)| := abs_sub _ _
          _ ≤ 2 * 2 ^ J := by linarith
      have key : |((((2 : ℤ) ^ I * (βI - βJ) + (cN : ℤ) * βI : ℤ)) : ℝ)| ≤
          3 * ((2 : ℝ) ^ J) ^ 2 := by
        push_cast
        calc |(2 : ℝ) ^ I * ((βI : ℝ) - βJ) + (cN : ℝ) * βI|
            ≤ |(2 : ℝ) ^ I * ((βI : ℝ) - βJ)| + |(cN : ℝ) * βI| := abs_add_le _ _
          _ = 2 ^ I * |(βI : ℝ) - βJ| + (cN : ℝ) * |(βI : ℝ)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hpI, abs_of_nonneg hc0]
          _ ≤ 2 ^ J * (2 * 2 ^ J) + 2 ^ J * 2 ^ J := by
              apply add_le_add
              · exact mul_le_mul hI hdiff (abs_nonneg _) (by positivity)
              · exact mul_le_mul hcJ (by linarith) (abs_nonneg _) (by positivity)
          _ = 3 * (2 ^ J) ^ 2 := by ring
      refine key.trans ?_
      have hsq : ((2 : ℝ) ^ J) ^ 2 ≤ (2 ^ (n₀ + 1) * (h + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hJb 2
      have h44 : ((2 : ℝ) ^ (n₀ + 1)) ^ 2 = 4 ^ (n₀ + 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc 3 * ((2 : ℝ) ^ J) ^ 2 ≤ 3 * (2 ^ (n₀ + 1) * (h + 1)) ^ 2 := by linarith
        _ = 3 * 4 ^ (n₀ + 1) * (h + 1) ^ 2 := by rw [mul_pow, h44]; ring
        _ ≤ (3 * 4 ^ (n₀ + 1) + c₀ + 1) * (h + 1) ^ 2 := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · -- the relation `c log γ = a₁ log u + a₂ log v`
      have hrel : (cN : ℝ) * L = ((αI : ℝ) - αJ) * Real.log (b.u : ℝ) +
          ((βI : ℝ) - βJ) * Real.log (b.v : ℝ) := by
        rw [hcNr]; linarith
      push_cast
      rw [hlI]
      linear_combination (2 : ℝ) ^ I * hrel
  · -- independent case: the first stuck step
    right
    have hex : ∃ i, i < k₀ + n₀ ∧ ¬ KummerActive b (kummerSeq b γ i).1 := by
      by_contra hno
      push Not at hno
      exact hall hno
    let i := Nat.find hex
    have hi : i < k₀ + n₀ ∧ ¬ KummerActive b (kummerSeq b γ i).1 := Nat.find_spec hex
    have hacti : KummerSeqActive b γ i := by
      intro m hm
      by_contra hcon
      exact Nat.find_min hex hm ⟨by omega, hcon⟩
    obtain ⟨hl, hα, hβ, hht⟩ := hinv i hacti
    have hw := kummerSeq_pos b hγ i
    have hstuck : ∀ e₁ e₂ : Fin 2, Real.sqrt ((b.u : ℝ) ^ (e₁ : ℕ) * (b.v : ℝ) ^ (e₂ : ℕ) *
        ((kummerSeq b γ i).1 : ℝ)) ∉ b.K := by
      intro e₁ e₂ hmem
      exact hi.2 ⟨(e₁, e₂), hmem⟩
    have hKum := kummerTripleCriterion b _ hw hstuck
    have hpi := hpowk i hi.1.le
    have hpos : (0 : ℝ) < 2 ^ i := by positivity
    have hone : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hC : (2 : ℝ) ^ (n₀ + 1) * (h + 1) ≤ (3 * 4 ^ (n₀ + 1) + c₀ + 1) * (h + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    refine ⟨(kummerSeq b γ i).1, 2 ^ i, (kummerSeq b γ i).2.1, (kummerSeq b γ i).2.2, hw,
      Nat.one_le_two_pow, ?_, ?_, ?_, ?_, hKum, ?_⟩
    · push_cast; linarith
    · linarith
    · linarith
    · -- height: `h(δ_i) ≤ h(γ)/2^i + c₀ ≤ h(γ) + C`
      have h1 : logHeight₁ (kummerSeq b γ i).1 ≤ h + c₀ := by
        by_contra hcon
        push Not at hcon
        have := mul_lt_mul_of_pos_left hcon hpos
        nlinarith
      linarith
    · rw [hl]
      push_cast
      ring

end GelfondSarnak.Baker
