import GelfondSarnak.Pisot.GridCount
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sharp Fejér tails (for c:ostrowski-directions)

Paper, Appendix `pisot.tex`, proof of Lemma `c:ostrowski-directions`: "Fejér approximation
gives discrepancy `O(Q^{-300})` … using cutoff `Q^{600}`". The library form `visits_le` of the
Fejér approximation bounds the mass of the Fejér kernel `F_K` at distance `≥ ρ` pointwise, which
gives discrepancy `K^{-1/3}`. Here the tail is summed over dyadic shells:
`∑_{c : ‖x − c/G‖ ≥ ρ} F_K(x − c/G) ≤ (12 G/ρ + 3/ρ²)/(K + 1)` (`costc_fejer_far_sum`), whence
the tail proportion `O(1/(Kρ))` and discrepancy `O(K^{-1/2})`.

* `costc_fejerD_far_sum`: the product kernel version;
* `costc_visits_le`: `visits_le` with an arbitrary tail bound `τ` as hypothesis.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration.COst

open Finset GelfondSarnak.Pisot

noncomputable section

/-- Dyadic shells: for `ρ ≤ d < 2^J ρ`, `1/d² ≤ ∑_{j<J} 1_{d < 2^{j+1}ρ} /(4^j ρ²)`. -/
theorem costc_inv_sq_le_shells {ρ d : ℝ} (hρ : 0 < ρ) (hd : ρ ≤ d) {J : ℕ}
    (hJ : d < 2 ^ J * ρ) :
    1 / d ^ 2 ≤ ∑ j ∈ range J, (if d < 2 ^ (j + 1) * ρ then 1 / (4 ^ j * ρ ^ 2) else 0) := by
  classical
  have hex : ∃ j, d < 2 ^ (j + 1) * ρ := by
    rcases J with _ | J
    · simp at hJ; linarith
    · exact ⟨J, hJ⟩
  set j₀ := Nat.find hex with hj₀
  have hj₀P : d < 2 ^ (j₀ + 1) * ρ := Nat.find_spec hex
  have hj₀J : j₀ < J := by
    by_contra hc
    push Not at hc
    rcases J with _ | J
    · simp at hJ; linarith
    · have := Nat.find_min' hex hJ
      omega
  have hlow : 2 ^ j₀ * ρ ≤ d := by
    rcases Nat.eq_zero_or_pos j₀ with h0 | hpos
    · rw [h0]; simpa using hd
    · have hmin := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
      push Not at hmin
      rwa [show j₀ - 1 + 1 = j₀ by omega] at hmin
  have hd0 : 0 < d := lt_of_lt_of_le hρ hd
  have h1 : 1 / d ^ 2 ≤ 1 / (4 ^ j₀ * ρ ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (4 : ℝ) ^ j₀ * ρ ^ 2 = (2 ^ j₀ * ρ) ^ 2 := by
      rw [mul_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 j₀]
    rw [this]
    exact pow_le_pow_left₀ (by positivity) hlow 2
  refine h1.trans ?_
  have := Finset.single_le_sum (f := fun j => (if d < 2 ^ (j + 1) * ρ then 1 / (4 ^ j * ρ ^ 2)
    else 0)) (fun j _ => by split_ifs <;> positivity) (Finset.mem_range.2 hj₀J)
  simpa [hj₀P] using this

/-- The sharp tail of the grid translates of `F_K`. -/
theorem costc_fejer_far_sum {K G : ℕ} (hG : 0 < G) {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    ∑ c : Fin G, (if ρ ≤ dZ (x - ((c : ℕ) : ℝ) / G) then fejer K (x - ((c : ℕ) : ℝ) / G)
      else 0) ≤ (12 * G / ρ + 3 / ρ ^ 2) / (K + 1) := by
  classical
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (1 / (2 * ρ)) (by norm_num : (1 : ℝ) < 2)
  have hJ' : (1 : ℝ) / 2 < 2 ^ J * ρ := by
    rw [div_lt_iff₀ (by positivity)] at hJ; linarith
  set w : ℕ → ℝ := fun j => 1 / (4 ^ j * ρ ^ 2) with hw
  -- pointwise bound by the shells
  have hpt : ∀ c : Fin G, (if ρ ≤ dZ (x - ((c : ℕ) : ℝ) / G) then
      fejer K (x - ((c : ℕ) : ℝ) / G) else 0) ≤
      1 / (4 * (K + 1)) * ∑ j ∈ range J,
        (if dZ (x - ((c : ℕ) : ℝ) / G) < 2 ^ (j + 1) * ρ then w j else 0) := by
    intro c
    split_ifs with hc
    · set d := dZ (x - ((c : ℕ) : ℝ) / G)
      have hd0 : 0 < d := lt_of_lt_of_le hρ hc
      have hF := fejer_le_far K hd0
      have hsh := costc_inv_sq_le_shells hρ hc (J := J)
        (lt_of_le_of_lt (dZ_le_half _) hJ')
      calc fejer K (x - ((c : ℕ) : ℝ) / G) ≤ 1 / (4 * (K + 1) * d ^ 2) := hF
        _ = 1 / (4 * (K + 1)) * (1 / d ^ 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hsh (by positivity)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by
        split_ifs <;> positivity)
  refine (Finset.sum_le_sum fun c _ => hpt c).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hcount : ∀ j ∈ range J, ∑ c : Fin G,
      (if dZ (x - ((c : ℕ) : ℝ) / G) < 2 ^ (j + 1) * ρ then w j else 0) ≤
      w j * (6 * (2 * (2 ^ (j + 1) * ρ) * G + 1)) := by
    intro j _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := card_near_scaled_le (D := 1) hG one_pos x (δ := 2 ^ (j + 1) * ρ) (by positivity)
    have e : ((univ : Finset (Fin G)).filter
        fun g : Fin G => dZ (((1 : ℕ) : ℝ) * ((g : ℕ) : ℝ) / G - x) < 2 ^ (j + 1) * ρ) =
        (univ : Finset (Fin G)).filter
        fun c : Fin G => dZ (x - ((c : ℕ) : ℝ) / G) < 2 ^ (j + 1) * ρ := by
      ext c; simp only [mem_filter, mem_univ, true_and, Nat.cast_one, one_mul]
      rw [dZ_sub_comm]
    rw [e] at h
    calc _ ≤ ((1 : ℕ) + 5 : ℝ) * (2 * (2 ^ (j + 1) * ρ) * G + 1) := h
      _ = _ := by norm_num
  have hsum : ∑ j ∈ range J, w j * (6 * (2 * (2 ^ (j + 1) * ρ) * G + 1)) ≤
      48 * G / ρ + 12 / ρ ^ 2 := by
    have e : ∀ j, w j * (6 * (2 * (2 ^ (j + 1) * ρ) * G + 1)) =
        24 * G / ρ * (1 / 2) ^ j + 6 / ρ ^ 2 * (1 / 4) ^ j := by
      intro j
      have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
      rw [hw]
      simp only [one_div_pow]
      rw [h4, pow_succ]
      field_simp
      ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have g2 := sum_geometric_two_le J
    have g4 : ∑ i ∈ range J, (1 / 4 : ℝ) ^ i ≤ 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) g2
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
    have hG0 : (0 : ℝ) ≤ G := by positivity
    have h1 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ 24 * (G : ℝ) / ρ by positivity)
    have h2 := mul_le_mul_of_nonneg_left g4 (show 0 ≤ 6 / ρ ^ 2 by positivity)
    have e1 : 24 * (G : ℝ) / ρ * 2 = 48 * G / ρ := by ring
    have e2 : 6 / ρ ^ 2 * 2 = 12 / ρ ^ 2 := by ring
    linarith
  calc 1 / (4 * ((K : ℝ) + 1)) * ∑ j ∈ range J, ∑ c : Fin G,
        (if dZ (x - ((c : ℕ) : ℝ) / G) < 2 ^ (j + 1) * ρ then w j else 0)
      ≤ 1 / (4 * ((K : ℝ) + 1)) * (48 * G / ρ + 12 / ρ ^ 2) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hcount).trans hsum) (by positivity)
    _ = _ := by field_simp; ring

/-! ### Product kernels -/

variable {X : Type} [Fintype X] [DecidableEq X]


open Classical in
theorem costc_fejerD_far_sum {K G : ℕ} (hKG : K < G) {ρ : ℝ} (hρ : 0 < ρ) (y : X → ℝ) :
    ∑ c : X → Fin G, (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) ≤
      (Fintype.card X : ℝ) * ((G : ℝ) ^ Fintype.card X * ((12 / ρ + 3 / (G * ρ ^ 2)) / (K + 1))) := by
  classical
  have hG : 0 < G := by omega
  set f : X → Fin G → ℝ := fun i j => fejer K (y i - ((j : ℕ) : ℝ) / G) with hf
  -- union bound over the coordinates
  have h1 : ∀ c : X → Fin G, (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) ≤
      ∑ i, ∏ k, (if k = i then (if ρ ≤ dZ (y i - ((c i : ℕ) : ℝ) / G) then f i (c i) else 0)
        else f k (c k)) := by
    intro c
    split_ifs with hn
    · exact Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun k _ => by
        split_ifs <;> first | exact le_rfl | exact fejer_nonneg _ _
    · unfold Near at hn
      push Not at hn
      obtain ⟨i, hi⟩ := hn
      have hprod : fejerD K (y - gridPt G c) = ∏ k, (if k = i then
          (if ρ ≤ dZ (y i - ((c i : ℕ) : ℝ) / G) then f i (c i) else 0) else f k (c k)) := by
        unfold fejerD
        refine Finset.prod_congr rfl fun k _ => ?_
        split_ifs with hk hk'
        · subst hk; rfl
        · exact absurd (by simpa [gridPt] using hi) hk'
        · rfl
      rw [hprod]
      exact Finset.single_le_sum (f := fun i' => ∏ k, (if k = i' then
          (if ρ ≤ dZ (y i' - ((c i' : ℕ) : ℝ) / G) then f i' (c i') else 0) else f k (c k)))
        (fun i' _ => Finset.prod_nonneg fun k _ => by
          split_ifs <;> first | exact le_rfl | exact fejer_nonneg _ _) (Finset.mem_univ i)
  refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ i : X, ∑ c : X → Fin G, ∏ k, (if k = i then
      (if ρ ≤ dZ (y i - ((c i : ℕ) : ℝ) / G) then f i (c i) else 0) else f k (c k)) ≤
        (G : ℝ) ^ Fintype.card X * ((12 / ρ + 3 / (G * ρ ^ 2)) / (K + 1)) := by
    intro i
    have e : ∀ c : X → Fin G, ∏ k, (if k = i then
        (if ρ ≤ dZ (y i - ((c i : ℕ) : ℝ) / G) then f i (c i) else 0) else f k (c k)) =
        ∏ k, (fun k (j : Fin G) => if k = i then
          (if ρ ≤ dZ (y k - ((j : ℕ) : ℝ) / G) then f k j else 0) else f k j) k (c k) := by
      intro c
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    simp_rw [e]
    rw [← Fintype.prod_sum (fun k (j : Fin G) => if k = i then
          (if ρ ≤ dZ (y k - ((j : ℕ) : ℝ) / G) then f k j else 0) else f k j)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [if_true]
    have hrest : ∏ k ∈ Finset.univ.erase i, ∑ j : Fin G, (if k = i then
        (if ρ ≤ dZ (y k - ((j : ℕ) : ℝ) / G) then f k j else 0) else f k j) = (G : ℝ) ^ (Fintype.card X - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => (G : ℝ)) fun k hk => by
        have hk' := Finset.ne_of_mem_erase hk
        simp only [hk', ↓reduceIte]
        exact fejer_grid_sum hKG (y k)]
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [hrest]
    have hfar := costc_fejer_far_sum (K := K) hG hρ (y i)
    have hm : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨i⟩
    have hGm : (G : ℝ) ^ Fintype.card X = G * (G : ℝ) ^ (Fintype.card X - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hGm]
    calc (∑ j : Fin G, (if ρ ≤ dZ (y i - ((j : ℕ) : ℝ) / G) then f i j else 0)) *
          (G : ℝ) ^ (Fintype.card X - 1) ≤ (12 * G / ρ + 3 / ρ ^ 2) / (K + 1) *
            (G : ℝ) ^ (Fintype.card X - 1) :=
          mul_le_mul_of_nonneg_right hfar (by positivity)
      _ = _ := by field_simp
  calc _ ≤ ∑ _i : X, (G : ℝ) ^ Fintype.card X * ((12 / ρ + 3 / (G * ρ ^ 2)) / (K + 1)) :=
        Finset.sum_le_sum fun i _ => h2 i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Expansion into characters -/


open Classical in
theorem costc_visits_le {K G : ℕ} (hKG : K < G) {ρ τ : ℝ} (θ : X → ℝ)
    (hfarH : ∀ y : X → ℝ, ∑ c : X → Fin G,
      (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) ≤
        (G : ℝ) ^ Fintype.card X * τ)
    (hres : ∀ ι : X → Fin (K + 1) × Fin (K + 1), freqF ι ≠ 0 →
      ePhase (dotR (freqF ι) θ) ≠ 1)
    (E : Set (X → ℝ)) (γ : X → ℝ) (N : ℕ) :
    (1 - τ) *
        (((range N).filter (fun n : ℕ => (n : ℝ) • θ + γ ∈ E)).card : ℝ) ≤
      N * ((((univ : Finset (X → Fin G)).filter
        (fun c => ∃ e ∈ E, Near ρ e (gridPt G c))).card : ℝ) / (G : ℝ) ^ Fintype.card X) + Cres K θ := by
  classical
  have hG : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  set S := (univ : Finset (X → Fin G)).filter (fun c => ∃ e ∈ E, Near ρ e (gridPt G c)) with hS
  -- the majorant
  set Mf : (X → ℝ) → ℝ := fun y => ((G : ℝ) ^ Fintype.card X)⁻¹ * ∑ c ∈ S, fejerD K (y - gridPt G c) with hMf
  have hM0 : ∀ y, 0 ≤ Mf y := fun y =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => fejerD_nonneg _ _)
  have hMge : ∀ y ∈ E, 1 - τ ≤ Mf y := by
    intro y hy
    have hsum := fejerD_grid_sum hKG y
    have hfar := hfarH y
    have hsplit : ∑ c : X → Fin G, fejerD K (y - gridPt G c) ≤
        ∑ c ∈ S, fejerD K (y - gridPt G c) +
          ∑ c : X → Fin G, (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun c => Near ρ y (gridPt G c))]
      refine add_le_add ?_ ?_
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ => fejerD_nonneg _ _
        intro c hc
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, (Finset.mem_filter.1 hc).2⟩
      · rw [← Finset.sum_filter_add_sum_filter_not univ (fun c => Near ρ y (gridPt G c))
          (fun c => if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c))]
        have h0 : ∑ c ∈ univ.filter (fun c => Near ρ y (gridPt G c)),
            (if Near ρ y (gridPt G c) then 0 else fejerD K (y - gridPt G c)) = 0 :=
          Finset.sum_eq_zero fun c hc => by rw [if_pos (Finset.mem_filter.1 hc).2]
        rw [h0, zero_add]
        exact le_of_eq (Finset.sum_congr rfl fun c hc => by
          rw [if_neg (Finset.mem_filter.1 hc).2])
    rw [hsum] at hsplit
    rw [hMf]
    simp only
    rw [le_inv_mul_iff₀ (by positivity)]
    rw [mul_sub, mul_one]; linarith
  -- counting visits
  have hcount : (1 - τ) * (((range N).filter (fun n : ℕ => (n : ℝ) • θ + γ ∈ E)).card : ℝ) ≤
      ∑ n ∈ range N, Mf ((n : ℝ) • θ + γ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with h
    · rw [mul_one]; exact hMge _ h
    · exact hM0 _
  -- the majorant along the flow is a trigonometric sum
  set b : (X → Fin (K + 1) × Fin (K + 1)) → ℂ := fun ι => ((G : ℂ) ^ Fintype.card X)⁻¹ * ((K : ℂ) + 1)⁻¹ ^ Fintype.card X *
    ∑ c ∈ S, ePhase (dotR (freqF ι) (γ - gridPt G c)) with hb
  have hexp : ∀ n : ℕ, (Mf ((n : ℝ) • θ + γ) : ℂ) =
      ∑ ι, b ι * ePhase (n * dotR (freqF ι) θ) := by
    intro n
    rw [hMf]
    push_cast
    simp_rw [fejerD_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [hb]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : dotR (freqF ι) ((n : ℝ) • θ + γ - gridPt G c) =
        dotR (freqF ι) (γ - gridPt G c) + n * dotR (freqF ι) θ := by
      rw [add_sub_assoc, dotR_add, dotR_smul]; ring
    rw [e, ePhase_add]
    ring
  have hweyl := sum_trig_sub_le univ b (fun ι => dotR (freqF ι) θ) N
  have hconst : ∑ ι ∈ univ.filter (fun ι => ePhase (dotR (freqF ι) θ) = 1), b ι =
      ((S.card : ℂ) / (G : ℂ) ^ Fintype.card X) := by
    have hfil : univ.filter (fun ι : X → Fin (K + 1) × Fin (K + 1) =>
        ePhase (dotR (freqF ι) θ) = 1) = univ.filter (fun ι => freqF ι = 0) := by
      ext ι
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; by_contra h'; exact hres ι h' h
      · intro h; rw [h, dotR_zero_left, ePhase_zero]
    rw [hfil, Finset.sum_filter]
    have e : ∀ ι : X → Fin (K + 1) × Fin (K + 1), (if freqF ι = 0 then b ι else 0) =
        ((G : ℂ) ^ Fintype.card X)⁻¹ * ((K : ℂ) + 1)⁻¹ ^ Fintype.card X * (S.card : ℂ) * (if freqF ι = 0 then 1 else 0) := by
      intro ι
      split_ifs with h
      · rw [hb]; simp only [h, dotR_zero_left, ePhase_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      · rw [mul_zero]
    simp_rw [e]
    rw [← Finset.mul_sum, card_freqF_zero]
    have hK : ((K : ℂ) + 1) ≠ 0 := by
      rw [show (K : ℂ) + 1 = ((K + 1 : ℕ) : ℂ) by push_cast; ring]; exact_mod_cast K.succ_ne_zero
    have h1 : ((K : ℂ) + 1)⁻¹ ^ Fintype.card X * ((K : ℂ) + 1) ^ Fintype.card X = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hK, one_pow]
    calc ((G : ℂ) ^ Fintype.card X)⁻¹ * ((K : ℂ) + 1)⁻¹ ^ Fintype.card X * (S.card : ℂ) * ((K : ℂ) + 1) ^ Fintype.card X =
        (((K : ℂ) + 1)⁻¹ ^ Fintype.card X * ((K : ℂ) + 1) ^ Fintype.card X) * ((S.card : ℂ) / (G : ℂ) ^ Fintype.card X) := by ring
      _ = _ := by rw [h1, one_mul]
  have herr : ∑ ι ∈ univ.filter (fun ι => ePhase (dotR (freqF ι) θ) ≠ 1),
      2 * ‖b ι‖ / ‖ePhase (dotR (freqF ι) θ) - 1‖ ≤ Cres K θ := by
    have hC : Cres K θ = ∑ ι ∈ univ.filter (fun ι : X → Fin (K + 1) × Fin (K + 1) =>
        ePhase (dotR (freqF ι) θ) ≠ 1), 2 / ‖ePhase (dotR (freqF ι) θ) - 1‖ := by
      unfold Cres
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ι _ => ?_
      by_cases h : ePhase (dotR (freqF ι) θ) = 1 <;> simp [h]
    rw [hC]
    refine Finset.sum_le_sum fun ι hι => ?_
    have hne := (Finset.mem_filter.1 hι).2
    have hbι : ‖b ι‖ ≤ 1 := by
      rw [hb, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_pow, norm_inv]
      have hK : ‖(K : ℂ) + 1‖ = K + 1 := by
        rw [show (K : ℂ) + 1 = ((K + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      rw [hK]
      have h1 : ‖∑ c ∈ S, ePhase (dotR (freqF ι) (γ - gridPt G c))‖ ≤ (G : ℝ) ^ Fintype.card X := by
        refine (norm_sum_le _ _).trans ?_
        simp_rw [norm_ePhase]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have : S.card ≤ (univ : Finset (X → Fin G)).card := Finset.card_filter_le _ _
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at this
        exact_mod_cast this
      have h2 : ((K : ℝ) + 1)⁻¹ ^ Fintype.card X ≤ 1 := by
        apply pow_le_one₀ (by positivity)
        rw [inv_le_one₀ (by positivity)]; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
      calc ((G : ℝ) ^ Fintype.card X)⁻¹ * ((K : ℝ) + 1)⁻¹ ^ Fintype.card X *
            ‖∑ c ∈ S, ePhase (dotR (freqF ι) (γ - gridPt G c))‖
          ≤ ((G : ℝ) ^ Fintype.card X)⁻¹ * 1 * (G : ℝ) ^ Fintype.card X := by gcongr
        _ = 1 := by field_simp
    have hpos : 0 < ‖ePhase (dotR (freqF ι) θ) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [div_le_div_iff_of_pos_right hpos]
    linarith
  -- assemble
  have hreal : ∑ n ∈ range N, Mf ((n : ℝ) • θ + γ) ≤
      N * ((S.card : ℝ) / (G : ℝ) ^ Fintype.card X) + Cres K θ := by
    have h1 : ((∑ n ∈ range N, Mf ((n : ℝ) • θ + γ) : ℝ) : ℂ) =
        ∑ n ∈ range N, ∑ ι, b ι * ePhase (n * dotR (freqF ι) θ) := by
      push_cast; exact Finset.sum_congr rfl fun n _ => hexp n
    rw [hconst] at hweyl
    have h2 : ‖((∑ n ∈ range N, Mf ((n : ℝ) • θ + γ) : ℝ) : ℂ) -
        ((N * ((S.card : ℝ) / (G : ℝ) ^ Fintype.card X) : ℝ) : ℂ)‖ ≤ Cres K θ := by
      rw [h1]
      push_cast
      exact hweyl.trans herr
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith [(abs_le.1 h2).2]
  linarith [hcount, hreal]

end

end GelfondSarnak.PisotNumeration.COst
