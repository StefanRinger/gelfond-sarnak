import GelfondSarnak.Morphic.CenteredGlue

/-!
# The core estimate of the centred approximation for observables of norm at most one

Paper, proof of Lemma d:integral-pair, last two paragraphs, for fixed `D, p, q` and
continuous `F, G` with `‖F‖, ‖G‖ ≤ 1`, from d:integral-centering for the composed-transition
machine (`centered_core`).

Parameters: cylinder accuracy `ε = δ/15`, widths `H_F, H_G`, block length `L₀ = k^l` with
`2(a + a')(H_F + H_G)/κ < L₀` (`κ = min(δ, δ²)/100`), two-ends depth `T` with
`L₀ ρ_T (k+1) C₁ ≤ κ/2`, cells: `k^T` top-digit intervals times residues modulo
`L₀ D₁ k^T`.
-/

set_option autoImplicit false

open Filter ComplexConjugate Topology

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

/-- Arguments of the classes stay in `[0, C' L]`. -/
theorem class_arg_le (a b N L0 C₀ H j : ℕ) (hL0 : 1 ≤ L0) (hN : L0 ≤ N) (hj : j < L0)
    (hb : b ≤ C₀ * (a * N + H)) :
    a * cellLen N L0 j + (b + a * j) / L0 ≤
      (a * (1 + 2 * C₀ * L0 + L0) + C₀ * H) * cellLen N L0 j := by
  set Lj := cellLen N L0 j with hLj
  have hge : N / L0 ≤ Lj := cellLen_ge N L0 j hj
  have hN1 : 1 ≤ N / L0 := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hLj1 : 1 ≤ Lj := le_trans hN1 hge
  have hNle : N ≤ 2 * L0 * Lj := by
    have h1 := Nat.lt_div_mul_add (a := N) (show 0 < L0 by omega)
    have h2 : N / L0 * L0 ≤ Lj * L0 := Nat.mul_le_mul_right _ hge
    nlinarith
  have hdiv : (b + a * j) / L0 ≤ b + a * L0 := by
    have := Nat.div_le_self (b + a * j) L0
    have : a * j ≤ a * L0 := Nat.mul_le_mul_left _ hj.le
    omega
  have hbN : b ≤ C₀ * a * (2 * L0 * Lj) + C₀ * H := by
    have : C₀ * (a * N) ≤ C₀ * (a * (2 * L0 * Lj)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hNle)
    nlinarith
  have h3 : C₀ * H ≤ C₀ * H * Lj := Nat.le_mul_of_pos_right _ hLj1
  have h4 : a * L0 ≤ a * L0 * Lj := Nat.le_mul_of_pos_right _ hLj1
  nlinarith

theorem clog_facts (k H : ℕ) (hk : 2 ≤ k) (hH : 1 ≤ H) :
    H ≤ k ^ Nat.clog k H ∧ k ^ Nat.clog k H ≤ k * H := by
  refine ⟨Nat.le_pow_clog (by omega) _, ?_⟩
  rcases Nat.lt_or_ge 1 H with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by omega : 1 < k) h
    rcases Nat.eq_zero_or_pos (Nat.clog k H) with hW0 | hW0
    · rw [hW0, pow_zero]; nlinarith
    · have e : k ^ Nat.clog k H = k * k ^ (Nat.clog k H).pred := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos hW0]
        rw [pow_succ']
      rw [e]; exact Nat.mul_le_mul_left _ h1.le
  · have h1 : H = 1 := by omega
    rw [h1, Nat.clog_one_right, pow_zero]; omega

theorem hmax_le (bY a' N L0 C₀ HG : ℕ) (hN : 1 ≤ N) (hb : bY ≤ C₀ * (a' * N + HG)) :
    (bY + a' * N) / L0 + 1 ≤ (C₀ * a' + C₀ * HG + a' + 1) * N := by
  have h1 : (bY + a' * N) / L0 ≤ bY + a' * N := Nat.div_le_self _ _
  have h2 : C₀ * HG ≤ C₀ * HG * N := Nat.le_mul_of_pos_right _ hN
  have e : (C₀ * a' + C₀ * HG + a' + 1) * N = C₀ * (a' * N) + C₀ * HG * N + a' * N + N := by ring
  have e2 : C₀ * (a' * N + HG) = C₀ * (a' * N) + C₀ * HG := by ring
  omega

theorem two_T_le (k L0 T N bY a' : ℕ) (hk : 2 ≤ k) (hL0 : 1 ≤ L0) (ha' : 1 ≤ a')
    (hN : L0 * k ^ (T + T) ≤ N) : T + T ≤ Nat.clog k ((bY + a' * N) / L0 + 1) := by
  have h1 : k ^ (T + T) ≤ (bY + a' * N) / L0 + 1 := by
    have e1 : k ^ (T + T) ≤ N / L0 :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hN)
    have e2 : N / L0 ≤ (bY + a' * N) / L0 :=
      Nat.div_le_div_right (by have := Nat.le_mul_of_pos_left N ha'; omega)
    generalize (bY + a' * N) / L0 = Q at e2 ⊢
    generalize N / L0 = R at e1 e2
    omega
  exact (Nat.pow_le_pow_iff_right (by omega)).1
    (h1.trans (clog_facts k _ hk (Nat.le_add_left 1 _)).1)

theorem exists_cuts (k a' bY L0 W T N : ℕ) (hk : 2 ≤ k) (ha' : 1 ≤ a') (hL0 : 1 ≤ L0)
    (hTW : T ≤ W) (hWn : ∀ n < N, (bY + a' * n) / L0 < k ^ W) :
    ∃ c : ℕ → ℕ, Monotone c ∧ c 0 = 0 ∧ c (k ^ T) = N ∧
      ∀ i n, n < N → c i ≤ n → n < c (i + 1) → (bY + a' * n) / L0 / k ^ (W - T) = i := by
  set g : ℕ → ℕ := fun n => (bY + a' * n) / L0 / k ^ (W - T) with hgdef
  have hgm : Monotone g := fun n n' h =>
    Nat.div_le_div_right (Nat.div_le_div_right (by have := Nat.mul_le_mul_left a' h; omega))
  have hg : ∀ i, ∃ n, i ≤ g n := by
    intro i
    refine ⟨i * L0 * k ^ (W - T), ?_⟩
    have hK' : 0 < k ^ (W - T) := pow_pos (by omega) _
    show i ≤ (bY + a' * (i * L0 * k ^ (W - T))) / L0 / k ^ (W - T)
    rw [Nat.le_div_iff_mul_le hK', Nat.le_div_iff_mul_le (by omega)]
    have : i * L0 * k ^ (W - T) ≤ a' * (i * L0 * k ^ (W - T)) := Nat.le_mul_of_pos_left _ ha'
    have e : i * k ^ (W - T) * L0 = i * L0 * k ^ (W - T) := by ring
    omega
  refine ⟨topCut g hg N, topCut_mono g hg N, topCut_zero g hg N, ?_, ?_⟩
  · exact topCut_eq g hg N _ (fun n hn => high_quotient_lt (by omega) W T _ hTW (hWn n hn))
  · exact fun i n hn h1 h2 => eq_of_mem_topCut g hgm hg N i n hn h1 h2

section Pointwise

variable {K : ℕ} (hK : 2 ≤ K) {S' : Type} [Fintype S'] [DecidableEq S'] (A : Automaton K S')

theorem centered_X_bound (ΨG : ℕ → S' → ℂ) (hΨb : ∀ e s, ‖ΨG e s‖ ≤ 1)
    (a' bY L0 HG T W n : ℕ) (g : ℂ) (hg : ‖g‖ ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (hR : (bY + a' * n) % L0 + HG ≤ L0 →
      ‖A.lsdOutput hK (ΨG ((bY + a' * n) % L0)) ((bY + a' * n) / L0) - g‖ ≤ ε) :
    ‖g - twoEndsApprox hK A ΨG a' bY L0 HG T W n - centeredY hK A ΨG a' bY L0 HG n‖ ≤
      ε + 3 * (if ¬ ((bY + a' * n) % L0 + HG ≤ L0) ∨ EndsBad hK A T W ((bY + a' * n) / L0)
        then (1 : ℝ) else 0) := by
  have hY := norm_centeredY_le hK A ΨG hΨb a' bY L0 HG n
  by_cases hgG : (bY + a' * n) % L0 + HG ≤ L0
  · by_cases hE : EndsBad hK A T W ((bY + a' * n) / L0)
    · rw [if_pos (Or.inr hE)]
      have hV0 : twoEndsApprox hK A ΨG a' bY L0 HG T W n = 0 := by
        unfold twoEndsApprox
        rw [if_neg (fun h => h.2 hE)]
      rw [hV0, sub_zero]
      have := norm_sub_le g (centeredY hK A ΨG a' bY L0 HG n)
      linarith
    · have hb : ¬ (¬ ((bY + a' * n) % L0 + HG ≤ L0) ∨ EndsBad hK A T W ((bY + a' * n) / L0)) := by
        rintro (h | h)
        · exact h hgG
        · exact hE h
      rw [if_neg hb]
      have e : g - twoEndsApprox hK A ΨG a' bY L0 HG T W n - centeredY hK A ΨG a' bY L0 HG n =
          -(A.lsdOutput hK (ΨG ((bY + a' * n) % L0)) ((bY + a' * n) / L0) - g) := by
        unfold twoEndsApprox centeredY
        rw [if_pos ⟨hgG, hE⟩, if_pos hgG]
        ring
      rw [e, norm_neg]
      linarith [hR hgG]
  · rw [if_pos (Or.inl hgG)]
    have hV0 : twoEndsApprox hK A ΨG a' bY L0 HG T W n = 0 := by
      unfold twoEndsApprox
      rw [if_neg (fun h => hgG h.1)]
    have hY0 : centeredY hK A ΨG a' bY L0 HG n = 0 := by
      unfold centeredY
      rw [if_neg hgG]
    rw [hV0, hY0, sub_zero, sub_zero]
    linarith

theorem centered_E_bound (ΦF ΨG : ℕ → S' → ℂ) (hΨb : ∀ e s, ‖ΨG e s‖ ≤ 1)
    (a a' bx bY L0 HF HG n : ℕ) (f : ℂ) (hf : ‖f‖ ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (hR : (bx + a * n) % L0 + HF ≤ L0 →
      ‖A.lsdOutput hK (ΦF ((bx + a * n) % L0)) ((bx + a * n) / L0) - f‖ ≤ ε) :
    ‖f * conj (centeredY hK A ΨG a' bY L0 HG n) -
        (if (bx + a * n) % L0 + HF ≤ L0 ∧ (bY + a' * n) % L0 + HG ≤ L0 then
          A.lsdOutput hK (ΦF ((bx + a * n) % L0)) ((bx + a * n) / L0) *
            conj (A.lsdOutput hK (ΨG ((bY + a' * n) % L0)) ((bY + a' * n) / L0) -
              rowMean hK A (ΨG ((bY + a' * n) % L0)) ((bY + a' * n) / L0))
        else 0)‖ ≤
      2 * ε + 2 * (if ¬ ((bx + a * n) % L0 + HF ≤ L0) then (1 : ℝ) else 0) := by
  have hY := norm_centeredY_le hK A ΨG hΨb a' bY L0 HG n
  by_cases hgG : (bY + a' * n) % L0 + HG ≤ L0
  · have hYn : centeredY hK A ΨG a' bY L0 HG n =
        A.lsdOutput hK (ΨG ((bY + a' * n) % L0)) ((bY + a' * n) / L0) -
          rowMean hK A (ΨG ((bY + a' * n) % L0)) ((bY + a' * n) / L0) := by
      unfold centeredY; rw [if_pos hgG]
    by_cases hgF : (bx + a * n) % L0 + HF ≤ L0
    · rw [if_pos ⟨hgF, hgG⟩, if_neg (not_not.2 hgF), ← hYn, ← sub_mul, norm_mul,
        Complex.norm_conj, norm_sub_rev]
      have := mul_le_mul (hR hgF) hY (norm_nonneg _) hε
      linarith
    · rw [if_neg (fun h => hgF h.1), if_pos hgF, sub_zero, norm_mul, Complex.norm_conj]
      have := mul_le_mul hf hY (norm_nonneg _) zero_le_one
      linarith
  · have hY0 : centeredY hK A ΨG a' bY L0 HG n = 0 := by
      unfold centeredY; rw [if_neg hgG]
    rw [hY0, if_neg (fun h => hgG h.2), map_zero, mul_zero, sub_zero, norm_zero]
    have : (0 : ℝ) ≤ (if ¬ ((bx + a * n) % L0 + HF ≤ L0) then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    linarith

end Pointwise

/-- The first target from its three pieces. -/
theorem target_one (Fn Gn V' X Y SIC E : ℕ → ℂ) (N : ℕ)
    (hsplitX : ∀ n, Gn n - V' n = X n + Y n) (hsplitY : ∀ n, Fn n * conj (Y n) = SIC n + E n)
    (hFb : ∀ n, ‖Fn n‖ ≤ 1) (bX bS bE : ℝ)
    (hX : ∑ n ∈ Finset.range N, ‖X n‖ ≤ bX) (hS : ‖∑ n ∈ Finset.range N, SIC n‖ ≤ bS)
    (hE : ∑ n ∈ Finset.range N, ‖E n‖ ≤ bE) :
    ‖∑ n ∈ Finset.range N, Fn n * conj (Gn n - V' n)‖ ≤ bX + bS + bE := by
  have e : ∑ n ∈ Finset.range N, Fn n * conj (Gn n - V' n) =
      ∑ n ∈ Finset.range N, Fn n * conj (X n) + ∑ n ∈ Finset.range N, SIC n +
        ∑ n ∈ Finset.range N, E n := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hsplitX, map_add, mul_add, hsplitY]
    ring
  rw [e]
  have h1 : ‖∑ n ∈ Finset.range N, Fn n * conj (X n)‖ ≤ bX := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) hX)
    rw [norm_mul, Complex.norm_conj]
    have := mul_le_mul_of_nonneg_right (hFb n) (norm_nonneg (X n))
    linarith
  have h3 : ‖∑ n ∈ Finset.range N, E n‖ ≤ bE := (norm_sum_le _ _).trans hE
  calc _ ≤ ‖∑ n ∈ Finset.range N, Fn n * conj (X n) + ∑ n ∈ Finset.range N, SIC n‖ +
        ‖∑ n ∈ Finset.range N, E n‖ := norm_add_le _ _
    _ ≤ ‖∑ n ∈ Finset.range N, Fn n * conj (X n)‖ + ‖∑ n ∈ Finset.range N, SIC n‖ +
        ‖∑ n ∈ Finset.range N, E n‖ := by gcongr; exact norm_add_le _ _
    _ ≤ bX + bS + bE := by linarith

/-- The second target from the split and the cell sums. -/
theorem target_two (g v X Y : ℕ → ℂ) (c : ℕ → ℕ) (hc : Monotone c) (h0 : c 0 = 0)
    (B₁ B₂ : ℕ) (hB₂ : 1 ≤ B₂) (V : ℕ → ℕ → ℂ)
    (hV : ∀ i < B₁, ∀ t < B₂, ∀ m < cellLen (c (i + 1) - c i) B₂ t,
      v (c i + t + B₂ * m) = V i t)
    (hsplit : ∀ n < c B₁, g n - v n = X n + Y n) (hY2 : ∀ n, ‖Y n‖ ≤ 2) (Ξ : ℝ)
    (hcell : ∀ i < B₁, ∀ t < B₂, ‖cellSum Y (c i) (c (i + 1) - c i) B₂ t‖ ≤ Ξ) :
    ∑ i ∈ Finset.range B₁, ∑ t ∈ Finset.range B₂,
        (cellLen (c (i + 1) - c i) B₂ t : ℝ) *
          ‖V i t - cellSum g (c i) (c (i + 1) - c i) B₂ t / cellLen (c (i + 1) - c i) B₂ t‖ ^ 2 ≤
      2 * ∑ n ∈ Finset.range (c B₁), ‖X n‖ ^ 2 + 4 * (B₁ * B₂ * Ξ) := by
  have h1 := cell_bound g v X Y c hc h0 B₁ B₂ hB₂ V hV hsplit
  have h2 := projSq_le_two_mul Y hY2 c B₁ B₂
  have h3 : ∑ i ∈ Finset.range B₁, ∑ t ∈ Finset.range B₂,
      2 * ‖cellSum Y (c i) (c (i + 1) - c i) B₂ t‖ ≤ 2 * (B₁ * B₂ * Ξ) := by
    calc _ ≤ ∑ i ∈ Finset.range B₁, ∑ t ∈ Finset.range B₂, 2 * Ξ :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun t ht =>
            by have := hcell i (Finset.mem_range.mp hi) t (Finset.mem_range.mp ht); linarith
      _ = 2 * (B₁ * B₂ * Ξ) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  linarith

theorem sum_le_of_pointwise (u : ℕ → ℝ) (N : ℕ) (a b : ℝ) (Pr : ℕ → Prop) [DecidablePred Pr]
    (h : ∀ n < N, u n ≤ a + b * (if Pr n then (1 : ℝ) else 0)) :
    ∑ n ∈ Finset.range N, u n ≤ a * N + b * ((Finset.range N).filter Pr).card := by
  calc ∑ n ∈ Finset.range N, u n ≤ ∑ n ∈ Finset.range N, (a + b * (if Pr n then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun n hn => h n (Finset.mem_range.mp hn)
    _ = a * N + b * ((Finset.range N).filter Pr).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
        simp [mul_comm]

theorem sq_le_of_le_ind (x ε : ℝ) (P : Prop) [Decidable P] (hx : 0 ≤ x) (hε : 0 ≤ ε)
    (h : x ≤ ε + 3 * (if P then (1 : ℝ) else 0)) :
    x ^ 2 ≤ 2 * ε ^ 2 + 18 * (if P then (1 : ℝ) else 0) := by
  split_ifs at h ⊢
  · have := mul_le_mul h h hx (by linarith)
    nlinarith [sq_nonneg (ε - 3)]
  · have := mul_le_mul h h hx (by linarith)
    nlinarith

theorem count_badClass_real (a b L0 H N : ℕ) (κ : ℝ) (ha : 1 ≤ a) (hL0 : 1 ≤ L0)
    (hclass : ((a : ℕ) : ℝ) * H / L0 ≤ κ / 2) :
    (((Finset.range N).filter fun n => ¬ ((b + a * n) % L0 + H ≤ L0)).card : ℝ) ≤
      κ / 2 * N + 2 * H := by
  have hL0R : (0 : ℝ) < L0 := by exact_mod_cast hL0
  have h := card_badClass_le a b L0 H N ha hL0
  have h' : (((Finset.range N).filter fun n => ¬ ((b + a * n) % L0 + H ≤ L0)).card : ℝ) ≤
      ((a * N / L0 : ℕ) + 2) * H := by exact_mod_cast h
  have hdiv : ((a * N / L0 : ℕ) : ℝ) ≤ ((a * N : ℕ) : ℝ) / L0 := Nat.cast_div_le
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have e : ((a * N : ℕ) : ℝ) / L0 * H = ((a : ℕ) : ℝ) * H / L0 * N := by
    push_cast; ring
  calc _ ≤ ((a * N / L0 : ℕ) + 2) * (H : ℝ) := h'
    _ ≤ (((a * N : ℕ) : ℝ) / L0 + 2) * H := mul_le_mul_of_nonneg_right (by linarith) hH0
    _ = ((a : ℕ) : ℝ) * H / L0 * N + 2 * H := by rw [add_mul, e]
    _ ≤ κ / 2 * N + 2 * H := by
        have := mul_le_mul_of_nonneg_right hclass (Nat.cast_nonneg N)
        linarith

theorem centered_count_bad {K : ℕ} (hK : 2 ≤ K) {S' : Type} [Fintype S'] [DecidableEq S']
    (A : Automaton K S') (a' bY L0 HG T W N C₁ : ℕ) (κ : ℝ) (ha' : 1 ≤ a') (hL0 : 1 ≤ L0)
    (hTW : T ≤ W) (hWle : K ^ W ≤ K * ((bY + a' * N) / L0 + 1))
    (hHC : (bY + a' * N) / L0 + 1 ≤ C₁ * N)
    (hclassG : ((a' : ℕ) : ℝ) * HG / L0 ≤ κ / 2)
    (hT : (L0 : ℝ) * resetProbability K (A.resetFrame (by omega)).word.length T * (K + 1) * C₁ ≤
      κ / 2)
    (h4 : (2 * HG + 2 * L0 * K ^ T : ℝ) ≤ κ / 2 * N) :
    (((Finset.range N).filter fun n => ¬ ((bY + a' * n) % L0 + HG ≤ L0) ∨
        EndsBad hK A T W ((bY + a' * n) / L0)).card : ℝ) ≤ 2 * κ * N := by
  have hL0R : (0 : ℝ) < L0 := by exact_mod_cast hL0
  have hG := count_badClass_real a' bY L0 HG N κ ha' hL0 hclassG
  have hBd : ((frameBad hK A T).card : ℝ) ≤
      (K : ℝ) ^ T * resetProbability K (A.resetFrame (by omega)).word.length T :=
    card_resetBad_le (by omega) _ T
  have hρ0 : 0 ≤ resetProbability K (A.resetFrame (by omega)).word.length T :=
    resetProbability_nonneg (by omega) _ _
  have hρ1 : resetProbability K (A.resetFrame (by omega)).word.length T ≤ 1 :=
    resetProbability_le_one (by omega) _ _
  have hExc : (((Finset.range N).filter fun n => EndsBad hK A T W ((bY + a' * n) / L0)).card : ℝ) ≤
      κ / 2 * N + 2 * L0 * K ^ T := by
    have h := card_ends_le hK A a' bY L0 T W N ha' hL0
    set Hmax := (bY + a' * N) / L0 + 1 with hHmax
    set Bd := frameBad hK A T
    set ρ := resetProbability K (A.resetFrame (by omega)).word.length T
    have hQ1 : (Hmax / K ^ T + 2) * K ^ T ≤ Hmax + 2 * K ^ T := by
      have := Nat.div_mul_le_self Hmax (K ^ T)
      rw [add_mul]; omega
    have hQ2 : K ^ (W - T) * K ^ T = K ^ W := by rw [← pow_add, Nat.sub_add_cancel hTW]
    have h' : (((Finset.range N).filter fun n => EndsBad hK A T W ((bY + a' * n) / L0)).card : ℝ) ≤
        L0 * ((Hmax / K ^ T + 2 : ℕ) : ℝ) * Bd.card + L0 * ((K ^ (W - T) : ℕ) * (Bd.card : ℝ)) := by
      exact_mod_cast h
    have hQ1R : ((Hmax / K ^ T + 2 : ℕ) : ℝ) * (K : ℝ) ^ T ≤ Hmax + 2 * (K : ℝ) ^ T := by
      exact_mod_cast hQ1
    have hQ2R : ((K ^ (W - T) : ℕ) : ℝ) * (K : ℝ) ^ T ≤ K * Hmax := by
      have h5 : K ^ (W - T) * K ^ T ≤ K * Hmax := hQ2 ▸ hWle
      have : ((K ^ (W - T) * K ^ T : ℕ) : ℝ) ≤ ((K * Hmax : ℕ) : ℝ) := by exact_mod_cast h5
      push_cast at this ⊢; exact this
    have hHC' : (Hmax : ℝ) ≤ C₁ * N := by exact_mod_cast hHC
    have hA1 : (L0 : ℝ) * ((Hmax / K ^ T + 2 : ℕ) : ℝ) * Bd.card ≤
        L0 * ρ * (Hmax + 2 * (K : ℝ) ^ T) := by
      calc (L0 : ℝ) * ((Hmax / K ^ T + 2 : ℕ) : ℝ) * Bd.card
          ≤ L0 * ((Hmax / K ^ T + 2 : ℕ) : ℝ) * ((K : ℝ) ^ T * ρ) :=
            mul_le_mul_of_nonneg_left hBd (by positivity)
        _ = L0 * ρ * (((Hmax / K ^ T + 2 : ℕ) : ℝ) * (K : ℝ) ^ T) := by ring
        _ ≤ L0 * ρ * (Hmax + 2 * (K : ℝ) ^ T) :=
            mul_le_mul_of_nonneg_left hQ1R (by positivity)
    have hA2 : (L0 : ℝ) * ((K ^ (W - T) : ℕ) * (Bd.card : ℝ)) ≤ L0 * ρ * (K * Hmax) := by
      calc (L0 : ℝ) * ((K ^ (W - T) : ℕ) * (Bd.card : ℝ))
          ≤ L0 * ((K ^ (W - T) : ℕ) * ((K : ℝ) ^ T * ρ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBd (Nat.cast_nonneg _)) hL0R.le
        _ = L0 * ρ * (((K ^ (W - T) : ℕ) : ℝ) * (K : ℝ) ^ T) := by ring
        _ ≤ L0 * ρ * (K * Hmax) := mul_le_mul_of_nonneg_left hQ2R (by positivity)
    have hB : (L0 : ℝ) * ρ * ((K + 1) * Hmax) ≤ κ / 2 * N := by
      calc (L0 : ℝ) * ρ * ((K + 1) * Hmax) ≤ L0 * ρ * ((K + 1) * (C₁ * N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHC' (by positivity))
              (by positivity)
        _ = (L0 * ρ * (K + 1) * C₁) * N := by ring
        _ ≤ κ / 2 * N := mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg N)
    have hC2 : (L0 : ℝ) * ρ * (2 * (K : ℝ) ^ T) ≤ 2 * L0 * K ^ T := by
      have : (L0 : ℝ) * ρ * (2 * (K : ℝ) ^ T) ≤ L0 * 1 * (2 * (K : ℝ) ^ T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ1 hL0R.le) (by positivity)
      linarith
    calc _ ≤ _ := h'
      _ ≤ L0 * ρ * (Hmax + 2 * (K : ℝ) ^ T) + L0 * ρ * (K * Hmax) := add_le_add hA1 hA2
      _ = L0 * ρ * ((K + 1) * Hmax) + L0 * ρ * (2 * (K : ℝ) ^ T) := by ring
      _ ≤ κ / 2 * N + 2 * L0 * K ^ T := add_le_add hB hC2
  have hsub : ((Finset.range N).filter fun n => ¬ ((bY + a' * n) % L0 + HG ≤ L0) ∨
        EndsBad hK A T W ((bY + a' * n) / L0)) ⊆
      ((Finset.range N).filter fun n => ¬ ((bY + a' * n) % L0 + HG ≤ L0)) ∪
        ((Finset.range N).filter fun n => EndsBad hK A T W ((bY + a' * n) / L0)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hn.2 with h | h
    · exact Or.inl ⟨hn.1, h⟩
    · exact Or.inr ⟨hn.1, h⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1R : (((Finset.range N).filter fun n => ¬ ((bY + a' * n) % L0 + HG ≤ L0) ∨
        EndsBad hK A T W ((bY + a' * n) / L0)).card : ℝ) ≤
      (((Finset.range N).filter fun n => ¬ ((bY + a' * n) % L0 + HG ≤ L0)).card : ℝ) +
      (((Finset.range N).filter fun n => EndsBad hK A T W ((bY + a' * n) / L0)).card : ℝ) := by
    exact_mod_cast h1
  linarith

end

end GelfondSarnak.Morphic
