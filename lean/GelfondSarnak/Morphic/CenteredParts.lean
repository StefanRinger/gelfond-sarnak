import GelfondSarnak.Morphic.TwoEndsCells

/-!
# The pieces of the centred approximation in `d:integral-pair`

Paper, proof of Lemma d:integral-pair, last two paragraphs:
* `readout_close`: on a kept class the sampled cylinder is the bounded row of the composed
  transition machine at the high argument ("the cylinder is a bounded row at the high-first
  state after reading the high argument `am + ⌊(aj + r_x)/L₀⌋`");
* `centered_classes_bound`: summing d:integral-centering over the residue classes modulo `L₀`
  gives `⟨F', G' − V⟩ = o(1)`;
* `twoEndsApprox`, `twoEndsApprox_cell`: the two-ends approximation `V'` of `V`, constant on the
  cells of top-digit intervals and residues modulo `L₀ D₁ K^t`;
* on each cell the sum of `G' − V` is a progression sum of a row minus its orbit average
  (Corollary b:aut-progressions);
* the discarded classes and the two-ends exceptions are counted in `CenteredBounds.lean`
  (`card_badClass_le`).
-/

set_option autoImplicit false

open Filter ComplexConjugate

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

/-! ### Readout of cylinders -/

theorem readout_close (P : MorphicPresentation) {k : ℕ} (hk : 2 ≤ k) {S : Type} [Fintype S]
    [DecidableEq S] (M : Automaton k S) (o : S → ℂ)
    (hpad : ∀ w : List (Fin k), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) = o (M.run w M.initial))
    (hword : ∀ n : ℕ, P.word n = M.lsdOutput hk o n)
    (F : C(P.OrbitClosure, ℂ)) (ε : ℝ) (H : ℕ)
    (hH : ∀ (x : P.OrbitClosure) (u : ℕ → ℂ), (∀ i < H, x.1 i = u i) → ‖P.cylEval F H u - F x‖ ≤ ε)
    (l a b N : ℕ) (x : P.OrbitClosure) (hb : ∀ i < a * N + H, x.1 i = P.word (b + i))
    (n : ℕ) (hn : n < N) (hgood : (b + a * n) % k ^ l + H ≤ k ^ l) :
    ‖(transAut M.reachablePart).lsdOutput hk (cylRow hk M o P F H l ((b + a * n) % k ^ l))
        ((b + a * n) / k ^ l) - F (P.orbitShift^[a * n] x)‖ ≤ ε := by
  have hval : ∀ i, (P.orbitShift^[a * n] x).1 i = x.1 (i + a * n) := by
    intro i
    rw [MorphicPresentation.orbitShift_iterate_val, MorphicPresentation.seqShift_iterate]
  have han : a * n ≤ a * N := Nat.mul_le_mul_left a hn.le
  rw [← cylEval_eq_cylRow hk M o P F H l _ _ hpad hgood (P.orbitShift^[a * n] x).1 ?_]
  · exact hH _ _ (fun i _ => rfl)
  · intro i hi
    rw [hval i, hb (i + a * n) (by omega), hword]
    congr 1
    have := Nat.div_add_mod (b + a * n) (k ^ l)
    omega

/-! ### The kept classes and the centred comparison -/

theorem cellLen_le_self (N L j : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) : cellLen N L j ≤ N := by
  unfold cellLen
  apply Nat.div_le_of_le_mul
  have : N + (L - 1) ≤ N * L := by
    have h1 : (N - 1) * (L - 1) + N + (L - 1) = N * L := by
      zify [hN, hL]
      ring
    omega
  calc N + (L - 1) - j ≤ N + (L - 1) := Nat.sub_le _ _
    _ ≤ N * L := this
    _ = L * N := mul_comm _ _

theorem centered_classes_bound {K : ℕ} (hK : 2 ≤ K) {S' : Type} [Fintype S'] [DecidableEq S']
    (A : Automaton K S') (D p q C' : ℕ) (γ Cic : ℝ) (hγ1 : γ ≤ 1) (hC : 0 ≤ Cic)
    (hIC : ∀ (L r r' : ℕ) (Φ Φ' : S' → ℂ), (∀ s, ‖Φ s‖ ≤ 1) → (∀ s, ‖Φ' s‖ ≤ 1) →
      (∀ s, Φ (A.step ⟨0, by omega⟩ s) = Φ s) → (∀ s, Φ' (A.step ⟨0, by omega⟩ s) = Φ' s) →
      D * q * L + r ≤ C' * L → D * p * L + r' ≤ C' * L →
      ‖∑ m ∈ Finset.range L,
          (A.lsdOutput hK Φ (D * q * m + r) - rowMean hK A Φ (D * q * m + r)) *
            conj (A.lsdOutput hK Φ' (D * p * m + r'))‖ ≤ Cic * (L : ℝ) ^ (1 - γ))
    (ΦF ΨG : ℕ → S' → ℂ) (hΦb : ∀ e s, ‖ΦF e s‖ ≤ 1) (hΨb : ∀ e s, ‖ΨG e s‖ ≤ 1)
    (hΦz : ∀ e s, ΦF e (A.step ⟨0, by omega⟩ s) = ΦF e s)
    (hΨz : ∀ e s, ΨG e (A.step ⟨0, by omega⟩ s) = ΨG e s)
    (L0 bx bY N HF HG : ℕ) (hL0 : 1 ≤ L0) (hN : 1 ≤ N)
    (hargF : ∀ j < L0, D * p * cellLen N L0 j + (bx + D * p * j) / L0 ≤ C' * cellLen N L0 j)
    (hargG : ∀ j < L0, D * q * cellLen N L0 j + (bY + D * q * j) / L0 ≤ C' * cellLen N L0 j) :
    ‖∑ n ∈ Finset.range N,
        (if (bx + D * p * n) % L0 + HF ≤ L0 ∧ (bY + D * q * n) % L0 + HG ≤ L0 then
          A.lsdOutput hK (ΦF ((bx + D * p * n) % L0)) ((bx + D * p * n) / L0) *
            conj (A.lsdOutput hK (ΨG ((bY + D * q * n) % L0)) ((bY + D * q * n) / L0) -
              rowMean hK A (ΨG ((bY + D * q * n) % L0)) ((bY + D * q * n) / L0))
        else 0)‖ ≤ L0 * Cic * (N : ℝ) ^ (1 - γ) := by
  set f : ℕ → ℂ := fun n =>
    if (bx + D * p * n) % L0 + HF ≤ L0 ∧ (bY + D * q * n) % L0 + HG ≤ L0 then
      A.lsdOutput hK (ΦF ((bx + D * p * n) % L0)) ((bx + D * p * n) / L0) *
        conj (A.lsdOutput hK (ΨG ((bY + D * q * n) % L0)) ((bY + D * q * n) / L0) -
          rowMean hK A (ΨG ((bY + D * q * n) % L0)) ((bY + D * q * n) / L0))
    else 0 with hf
  have hsplit : ∑ n ∈ Finset.range N, f n =
      ∑ j ∈ Finset.range L0, ∑ m ∈ Finset.range (cellLen N L0 j), f (j + L0 * m) := by
    have := sum_cells f 0 N L0 hL0
    simpa only [zero_add] using this
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  have hL0pos : 0 < L0 := hL0
  have key : ∀ j ∈ Finset.range L0, ‖∑ m ∈ Finset.range (cellLen N L0 j), f (j + L0 * m)‖ ≤
      Cic * (N : ℝ) ^ (1 - γ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e1 : ∀ m, bx + D * p * (j + L0 * m) = (bx + D * p * j) + L0 * (D * p * m) := by
      intro m; ring
    have e2 : ∀ m, bY + D * q * (j + L0 * m) = (bY + D * q * j) + L0 * (D * q * m) := by
      intro m; ring
    have hfm : ∀ m, f (j + L0 * m) =
        if (bx + D * p * j) % L0 + HF ≤ L0 ∧ (bY + D * q * j) % L0 + HG ≤ L0 then
          A.lsdOutput hK (ΦF ((bx + D * p * j) % L0)) (D * p * m + (bx + D * p * j) / L0) *
            conj (A.lsdOutput hK (ΨG ((bY + D * q * j) % L0)) (D * q * m + (bY + D * q * j) / L0) -
              rowMean hK A (ΨG ((bY + D * q * j) % L0)) (D * q * m + (bY + D * q * j) / L0))
        else 0 := by
      intro m
      rw [hf]
      simp only
      rw [e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ hL0pos, Nat.add_mul_div_left _ _ hL0pos,
        add_comm ((bx + D * p * j) / L0), add_comm ((bY + D * q * j) / L0)]
    rw [Finset.sum_congr rfl fun m _ => hfm m]
    have hLj : (cellLen N L0 j : ℝ) ^ (1 - γ) ≤ (N : ℝ) ^ (1 - γ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast cellLen_le_self N L0 j hN hL0) (by linarith)
    split_ifs with hgood
    · set Φ' := ΦF ((bx + D * p * j) % L0)
      set Ψ := ΨG ((bY + D * q * j) % L0)
      have hconj : ∑ m ∈ Finset.range (cellLen N L0 j),
          A.lsdOutput hK Φ' (D * p * m + (bx + D * p * j) / L0) *
            conj (A.lsdOutput hK Ψ (D * q * m + (bY + D * q * j) / L0) -
              rowMean hK A Ψ (D * q * m + (bY + D * q * j) / L0)) =
          conj (∑ m ∈ Finset.range (cellLen N L0 j),
            (A.lsdOutput hK Ψ (D * q * m + (bY + D * q * j) / L0) -
              rowMean hK A Ψ (D * q * m + (bY + D * q * j) / L0)) *
              conj (A.lsdOutput hK Φ' (D * p * m + (bx + D * p * j) / L0))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [hconj, Complex.norm_conj]
      refine (hIC _ _ _ Ψ Φ' (hΨb _) (hΦb _) (hΨz _) (hΦz _) (hargG j hj) (hargF j hj)).trans ?_
      exact mul_le_mul_of_nonneg_left hLj hC
    · simp only [Finset.sum_const_zero, norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc _ ≤ ∑ j ∈ Finset.range L0, Cic * (N : ℝ) ^ (1 - γ) := Finset.sum_le_sum key
    _ = L0 * Cic * (N : ℝ) ^ (1 - γ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ### The two-ends approximation -/

section TwoEnds

variable {K : ℕ} (hK : 2 ≤ K) {S' : Type} [Fintype S'] [DecidableEq S'] (A : Automaton K S')

/-- The reset-avoiding residues of the canonical reset frame of `A`. -/
def frameBad (T : ℕ) : Finset ℕ :=
  resetBad (by omega) (A.resetFrame (by omega)).resetDigits T

/-- The low or high end of the `W`-digit word of `h` lacks the reset. -/
abbrev EndsBad (T W h : ℕ) : Prop :=
  h % K ^ T ∈ frameBad hK A T ∨ h / K ^ (W - T) ∈ frameBad hK A T

open Classical in
/-- Paper, proof of d:integral-pair: the approximation `V'` of the orbit average `V` of the
row in `G'`, zero on omitted classes and on the two-ends exceptions. -/
def twoEndsApprox (ΨG : ℕ → S' → ℂ) (a' bY L0 HG T W : ℕ) (n : ℕ) : ℂ :=
  if (bY + a' * n) % L0 + HG ≤ L0 ∧ ¬ EndsBad hK A T W ((bY + a' * n) / L0) then
    rowMean hK A (ΨG ((bY + a' * n) % L0)) ((bY + a' * n) / L0)
  else 0

/-- `V'` is constant on the cells: intervals on which the top `T` digits of the high argument
are constant, and residues modulo `L₀ D₁ K^T`. -/
theorem twoEndsApprox_cell (ΨG : ℕ → S' → ℂ)
    (hΨz : ∀ e s, ΨG e (A.step ⟨0, by omega⟩ s) = ΨG e s)
    (a' bY L0 HG T W N B₁ : ℕ) (hL0 : 1 ≤ L0) (hTW : T + T ≤ W)
    (hW : ∀ n < N, (bY + a' * n) / L0 < K ^ W)
    (c : ℕ → ℕ) (hc : Monotone c) (hcB : c B₁ = N)
    (hcmem : ∀ i n, n < N → c i ≤ n → n < c (i + 1) → (bY + a' * n) / L0 / K ^ (W - T) = i) :
    ∀ i < B₁, ∀ t < L0 * ((A.resetFrame (by omega)).incrementOrder hK * K ^ T),
      ∀ m < cellLen (c (i + 1) - c i) (L0 * ((A.resetFrame (by omega)).incrementOrder hK * K ^ T)) t,
      twoEndsApprox hK A ΨG a' bY L0 HG T W
          (c i + t + L0 * ((A.resetFrame (by omega)).incrementOrder hK * K ^ T) * m) =
        twoEndsApprox hK A ΨG a' bY L0 HG T W (c i + t) := by
  classical
  intro i hi t ht m hm
  set D1 := (A.resetFrame (by omega)).incrementOrder hK
  set B₂ := L0 * (D1 * K ^ T) with hB₂
  have hB₂pos : 1 ≤ B₂ := by
    have : 0 < D1 := (A.resetFrame (by omega)).incrementOrder_pos hK
    have : 0 < K ^ T := pow_pos (by omega) T
    have : 0 < D1 * K ^ T := Nat.mul_pos ‹_› ‹_›
    exact Nat.mul_pos hL0 this
  have hm' := (lt_cellLen_iff hB₂pos ht).1 hm
  have hci : c i ≤ c (i + 1) := hc (Nat.le_add_right i 1)
  have hcN : c (i + 1) ≤ N := hcB ▸ hc (by omega)
  set n₀ := c i + t with hn₀
  set n := c i + t + B₂ * m with hn
  have hn₀N : n₀ < N := by
    have : B₂ * m ≥ 0 := Nat.zero_le _
    omega
  have hnN : n < N := by omega
  have hg₀ := hcmem i n₀ hn₀N (by omega) (by omega)
  have hg := hcmem i n hnN (by omega) (by omega)
  have e1 : bY + a' * n = (bY + a' * n₀) + L0 * (a' * (D1 * K ^ T) * m) := by
    rw [hn, hn₀, hB₂]; ring
  have hmod : (bY + a' * n) % L0 = (bY + a' * n₀) % L0 := by
    rw [e1, Nat.add_mul_mod_self_left]
  have hdiv : (bY + a' * n) / L0 = (bY + a' * n₀) / L0 + K ^ T * (a' * D1 * m) := by
    rw [e1, Nat.add_mul_div_left _ _ (by omega)]
    ring
  have hlow : (bY + a' * n) / L0 % K ^ T = (bY + a' * n₀) / L0 % K ^ T := by
    rw [hdiv, Nat.add_mul_mod_self_left]
  have htop : (bY + a' * n) / L0 / K ^ (W - T) = (bY + a' * n₀) / L0 / K ^ (W - T) := by
    rw [hg, hg₀]
  have hends : EndsBad hK A T W ((bY + a' * n) / L0) ↔ EndsBad hK A T W ((bY + a' * n₀) / L0) := by
    unfold EndsBad
    rw [hlow, htop]
  show twoEndsApprox hK A ΨG a' bY L0 HG T W n = twoEndsApprox hK A ΨG a' bY L0 HG T W n₀
  unfold twoEndsApprox
  by_cases hgood : (bY + a' * n₀) % L0 + HG ≤ L0 ∧ ¬ EndsBad hK A T W ((bY + a' * n₀) / L0)
  · have hgood' : (bY + a' * n) % L0 + HG ≤ L0 ∧ ¬ EndsBad hK A T W ((bY + a' * n) / L0) := by
      rw [hmod, hends]; exact hgood
    rw [if_pos hgood', if_pos hgood, hmod]
    apply rowMean_eq_of_two_ends hK A _ (hΨz _) W T _ _ hTW (hW n hnN) (hW n₀ hn₀N)
    · unfold Nat.ModEq
      rw [hdiv, show K ^ T * (a' * D1 * m) = D1 * K ^ T * (a' * m) by ring,
        Nat.add_mul_mod_self_left]
    · exact htop
    · intro hx
      rw [hlow] at hx
      exact hgood.2 (Or.inl hx)
    · intro hx
      rw [htop] at hx
      exact hgood.2 (Or.inr hx)
  · have hgood' : ¬ ((bY + a' * n) % L0 + HG ≤ L0 ∧ ¬ EndsBad hK A T W ((bY + a' * n) / L0)) := by
      rw [hmod, hends]; exact hgood
    rw [if_neg hgood', if_neg hgood]

end TwoEnds

end

end GelfondSarnak.Morphic
