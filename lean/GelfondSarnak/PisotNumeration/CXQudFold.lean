import GelfondSarnak.PisotNumeration.CXQudDefs

/-!
# The folded digit transition `ccost:fold-transition`

Paper, `appendices/shared-cost-tools.tex`, Section `ccost:fold-section`, Lemma `ccost:fold`:
for `β² = aβ + 1`, `a ≥ 1`, write the positive digits of `t` as pairs `(u_k, v_k) = (d_{2k},
d_{2k+1})`. "Reading `(u_k, v_{k−1})` in decreasing `k`, starting with `h_k = 0` above the
support, gives (ccost:fold-transition)
`h_{k−1} = 1{v_{k−1} > 0 ∨ (u_k = 0 ∧ h_k = 1)}`, `U_k = u_k + h_{k−1} − h_k`,
`V_{k−1} = a h_{k−1} − v_{k−1}`."

This file contains the combinatorial part, for an arbitrary digit function `d : ℕ → ℕ` with
digits `≤ a`, each digit `a` followed by `0` (towards lower places) and `d i = 0` for `i ≥ 2K`
(`CXQudFoldHyp`):

* `cxqudT`: the transition, `cxqudH d K k = h_k` (from `h_K = 0` downwards);
* `cxqudE a d K i`: the emitted digit at the input index `i`, `U_{k+1}` for `i = 2k + 1` and
  `V_k` for `i = 2k` (the candidate for `e_{−i−1}`);
* `cxqudE_le`, `cxqudE_legal`, `cxqudE_ge`: the emitted digits are digits, every emitted `a` is
  followed by `0`, and they vanish from the index `2K` on;
* `cxqud_fold_value`: the telescoping identity behind (ccost:fold-form),
  `∑_{i<2K} E_i ρ^{i+1} = ∑_{i<2K} d_{i+1}(−ρ)^{i+1} + h_0` whenever `aρ + ρ² = 1`
  (`ρ = β^{−1}`, `−ρ = γ`): the emitted negative word has the value of the conjugate positive
  word without `d_0`, plus the final carry.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open Finset

/-- Paper: ccost:fold-transition. The new carry `h_{k−1} = 1{v > 0 ∨ (u = 0 ∧ h = 1)}` from
`(u, v) = (u_k, v_{k−1})` and `h = h_k`. -/
def cxqudT (u v : ℕ) (h : Bool) : Bool := decide (0 < v) || (decide (u = 0) && h)

theorem cxqudT_eq_true {u v : ℕ} {h : Bool} :
    cxqudT u v h = true ↔ 0 < v ∨ (u = 0 ∧ h = true) := by
  simp [cxqudT]

/-- Paper: ccost:fold. The carries `h_k`, computed by (ccost:fold-transition) from `h_K = 0`
downwards, with `u_{k+1} = d(2k + 2)`, `v_k = d(2k + 1)`. -/
def cxqudH (d : ℕ → ℕ) (K : ℕ) (k : ℕ) : Bool :=
  if hk : K ≤ k then false else cxqudT (d (2 * k + 2)) (d (2 * k + 1)) (cxqudH d K (k + 1))
termination_by K - k

theorem cxqudH_ge {d : ℕ → ℕ} {K k : ℕ} (hk : K ≤ k) : cxqudH d K k = false := by
  rw [cxqudH]; simp [hk]

theorem cxqudH_lt {d : ℕ → ℕ} {K k : ℕ} (hk : k < K) :
    cxqudH d K k = cxqudT (d (2 * k + 2)) (d (2 * k + 1)) (cxqudH d K (k + 1)) := by
  rw [cxqudH]; simp [not_le.2 hk]

/-- Paper: ccost:fold-transition. The digit emitted at the input index `i`: `U_{k+1}` for
`i = 2k + 1` and `V_k` for `i = 2k`. -/
def cxqudE (a : ℕ) (d : ℕ → ℕ) (K i : ℕ) : ℕ :=
  if i % 2 = 1 then d (i + 1) + (cxqudH d K (i / 2)).toNat - (cxqudH d K (i / 2 + 1)).toNat
  else a * (cxqudH d K (i / 2)).toNat - d (i + 1)

section Fold

variable {a : ℕ} {d : ℕ → ℕ} {K : ℕ}

theorem cxqudE_even (k : ℕ) :
    cxqudE a d K (2 * k) = a * (cxqudH d K k).toNat - d (2 * k + 1) := by
  unfold cxqudE
  have h1 : ¬ 2 * k % 2 = 1 := by omega
  simp only [h1, ↓reduceIte, show 2 * k / 2 = k by omega]

theorem cxqudE_odd (k : ℕ) :
    cxqudE a d K (2 * k + 1) =
      d (2 * k + 2) + (cxqudH d K k).toNat - (cxqudH d K (k + 1)).toNat := by
  unfold cxqudE
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  simp only [h1, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]

/-- The hypotheses on the positive digits in negative norm: digits `≤ a` (`a ≥ 1`), every digit
`a` followed by `0` towards lower places, and no digit at the places `≥ 2K`. -/
structure CXQudFoldHyp (a : ℕ) (d : ℕ → ℕ) (K : ℕ) : Prop where
  one_le : 1 ≤ a
  le : ∀ i, d i ≤ a
  legal : ∀ i, d (i + 1) = a → d i = 0
  top : ∀ i, 2 * K ≤ i → d i = 0

variable (hd : CXQudFoldHyp a d K)
include hd

omit hd in
theorem cxqudH_true_lt {k : ℕ} (h : cxqudH d K k = true) : k < K := by
  by_contra hk
  rw [cxqudH_ge (not_lt.1 hk)] at h
  exact Bool.false_ne_true h

theorem cxqudH_false_d {k : ℕ} (h : cxqudH d K k = false) : d (2 * k + 1) = 0 := by
  rcases lt_or_ge k K with hk | hk
  · rw [cxqudH_lt hk] at h
    have : ¬ (0 < d (2 * k + 1) ∨ (d (2 * k + 2) = 0 ∧ cxqudH d K (k + 1) = true)) := by
      rw [← cxqudT_eq_true, h]; exact Bool.false_ne_true
    omega
  · exact hd.top _ (by omega)

/-- The emitted digits vanish from the index `2K` on. -/
theorem cxqudE_ge {i : ℕ} (hi : 2 * K ≤ i) : cxqudE a d K i = 0 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
  · rw [cxqudE_even, cxqudH_ge (by omega)]; simp
  · rw [cxqudE_odd, cxqudH_ge (by omega), cxqudH_ge (by omega), hd.top _ (by omega)]; simp

/-- The emitted words are digits: `E_i ≤ a`. -/
theorem cxqudE_le (i : ℕ) : cxqudE a d K i ≤ a := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
  · rw [cxqudE_even]
    cases cxqudH d K k <;> simp
  · rw [cxqudE_odd]
    have hle := hd.le (2 * k + 2)
    rcases hk : cxqudH d K k with _ | _ <;> rcases hk1 : cxqudH d K (k + 1) with _ | _ <;>
      simp only [Bool.toNat_false, Bool.toNat_true] <;> try omega
    -- `h_k = 1`, `h_{k+1} = 0`: then `v_k > 0`, so `u_{k+1} ≠ a`
    have hlt := cxqudH_true_lt hk
    rw [cxqudH_lt hlt, hk1, cxqudT_eq_true] at hk
    have hv : 0 < d (2 * k + 1) := by simpa using hk
    have hu : d (2 * k + 2) ≠ a := fun h => by
      have := hd.legal (2 * k + 1) h; omega
    omega

/-- Legality of the emitted negative word: every emitted `a` is followed by an emitted `0`
(towards lower places, i.e. at the next input index). -/
theorem cxqudE_legal {i : ℕ} (hi : cxqudE a d K i = a) : cxqudE a d K (i + 1) = 0 := by
  have ha := hd.one_le
  rcases le_or_gt (2 * K) (i + 1) with hK | hK
  · exact cxqudE_ge hd hK
  obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
  · -- `V_k = a` forces `v_k = 0`, `h_k = 1`, hence `u_{k+1} = 0`, `h_{k+1} = 1`, `U_{k+1} = 0`
    rw [cxqudE_even] at hi
    rw [cxqudE_odd]
    rcases hk : cxqudH d K k with _ | _
    · rw [hk] at hi; simp at hi; omega
    · rw [hk] at hi
      simp only [Bool.toNat_true, mul_one] at hi
      have hv : d (2 * k + 1) = 0 := by have := hd.le (2 * k + 1); omega
      rw [cxqudH_lt (by omega), cxqudT_eq_true] at hk
      rcases hk with hk | ⟨hu, hh⟩
      · omega
      · rw [hu, hh]; simp
  · -- `U_{k+1} = a` forces `h_{k+1} = 0`, hence `V_{k+1} = 0`
    rw [cxqudE_odd] at hi
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, cxqudE_even]
    rcases hk1 : cxqudH d K (k + 1) with _ | _
    · simp
    · exfalso
      rw [hk1] at hi
      have hle := hd.le (2 * k + 2)
      rcases hk : cxqudH d K k with _ | _
      · rw [hk] at hi; simp at hi; omega
      · rw [hk] at hi
        simp only [Bool.toNat_true] at hi
        have hu : d (2 * k + 2) = a := by omega
        have hv : d (2 * k + 1) = 0 := hd.legal (2 * k + 1) hu
        rw [cxqudH_lt (by omega), cxqudT_eq_true] at hk
        rcases hk with hk | ⟨hu', -⟩ <;> omega

theorem cxqudE_even_cast (k : ℕ) :
    (cxqudE a d K (2 * k) : ℝ) = a * ((cxqudH d K k).toNat : ℝ) - d (2 * k + 1) := by
  rw [cxqudE_even]
  rcases hk : cxqudH d K k with _ | _
  · rw [cxqudH_false_d hd hk]; simp
  · have := hd.le (2 * k + 1)
    simp only [Bool.toNat_true, mul_one, Nat.cast_one]
    rw [Nat.cast_sub this]

omit hd in
theorem cxqudE_odd_cast (k : ℕ) :
    (cxqudE a d K (2 * k + 1) : ℝ) =
      d (2 * k + 2) + ((cxqudH d K k).toNat : ℝ) - ((cxqudH d K (k + 1)).toNat : ℝ) := by
  rw [cxqudE_odd]
  have hle : (cxqudH d K (k + 1)).toNat ≤ d (2 * k + 2) + (cxqudH d K k).toNat := by
    rcases hk1 : cxqudH d K (k + 1) with _ | _
    · simp
    · rcases hk : cxqudH d K k with _ | _
      · rw [cxqudH_lt (by have := cxqudH_true_lt hk1; omega), hk1] at hk
        have : ¬ d (2 * k + 2) = 0 := by
          intro h0; rw [h0] at hk; simp [cxqudT] at hk
        simp only [Bool.toNat_true, Bool.toNat_false]; omega
      · simp
  rw [Nat.cast_sub hle]; push_cast; ring

omit hd in
/-- Splitting a sum over `[0, 2K)` into consecutive pairs. -/
theorem cxqud_sum_pairs (f : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ range (2 * K), f i = ∑ k ∈ range K, (f (2 * k) + f (2 * k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- Paper: ccost:fold (the telescoping identity behind (ccost:fold-form)). If
`aρ + ρ² = 1`, the emitted digits satisfy
`∑_{i<2K} E_i ρ^{i+1} = ∑_{i<2K} d_{i+1}(−ρ)^{i+1} + h_0`. -/
theorem cxqud_fold_value (ρ : ℝ) (hρ : (a : ℝ) * ρ + ρ ^ 2 = 1) :
    ∑ i ∈ range (2 * K), (cxqudE a d K i : ℝ) * ρ ^ (i + 1) =
      ∑ i ∈ range (2 * K), (d (i + 1) : ℝ) * (-ρ) ^ (i + 1) + ((cxqudH d K 0).toNat : ℝ) := by
  rw [cxqud_sum_pairs (fun i => (cxqudE a d K i : ℝ) * ρ ^ (i + 1)),
    cxqud_sum_pairs (fun i => (d (i + 1) : ℝ) * (-ρ) ^ (i + 1))]
  set F : ℕ → ℝ := fun k => ((cxqudH d K k).toNat : ℝ) * ρ ^ (2 * k) with hFdef
  have hF : ∀ k, (cxqudE a d K (2 * k) : ℝ) * ρ ^ (2 * k + 1) +
      (cxqudE a d K (2 * k + 1) : ℝ) * ρ ^ (2 * k + 1 + 1) =
      ((d (2 * k + 1) : ℝ) * (-ρ) ^ (2 * k + 1) + (d (2 * k + 1 + 1) : ℝ) * (-ρ) ^ (2 * k + 1 + 1))
        + (F k - F (k + 1)) := by
    intro k
    rw [cxqudE_even_cast hd, cxqudE_odd_cast, Odd.neg_pow ⟨k, rfl⟩,
      Even.neg_pow ⟨k + 1, by ring⟩]
    simp only [hFdef]
    linear_combination ((cxqudH d K k).toNat : ℝ) * ρ ^ (2 * k) * hρ
  rw [sum_congr rfl fun k _ => hF k, sum_add_distrib, sum_range_sub']
  simp only [hFdef, cxqudH_ge (le_refl K), Bool.toNat_false, Nat.cast_zero, zero_mul, sub_zero,
    mul_zero, pow_zero, mul_one]

end Fold

end GelfondSarnak.PisotNumeration
