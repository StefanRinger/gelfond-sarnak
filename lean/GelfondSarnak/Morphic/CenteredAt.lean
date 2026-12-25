import GelfondSarnak.Morphic.CenteredCore

/-!
# The centred approximation at a fixed scale `N`

Paper, proof of Lemma d:integral-pair: for fixed parameters and points `x, y` whose
sampled segments occur in the word at `b_x, b_y = O(a'N + H)`, the partition, the
approximation `V'` and the two estimates (`centered_at`).
-/

set_option autoImplicit false

open Filter ComplexConjugate Topology

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

theorem centered_at (P : MorphicPresentation) {k : ℕ} (hk : 2 ≤ k) {S : Type} [Fintype S]
    [DecidableEq S] (M : Automaton k S) (o : S → ℂ)
    (hpad : ∀ w : List (Fin k), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) = o (M.run w M.initial))
    (hword : ∀ n : ℕ, P.word n = M.lsdOutput hk o n) [Fintype (Reach M)]
    (D p q : ℕ) (ha : 1 ≤ D * p) (ha' : 1 ≤ D * q)
    (F G : C(P.OrbitClosure, ℂ)) (hF : ‖F‖ ≤ 1) (hG : ‖G‖ ≤ 1)
    (ε κ δ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) (hεδ : ε = δ / 15) (hκδ : κ ≤ δ / 100)
    (hκδ2 : κ ≤ δ ^ 2 / 100)
    (HF HG l : ℕ)
    (hHF : ∀ (x : P.OrbitClosure) (u : ℕ → ℂ), (∀ i < HF, x.1 i = u i) →
      ‖P.cylEval F HF u - F x‖ ≤ ε)
    (hHG : ∀ (x : P.OrbitClosure) (u : ℕ → ℂ), (∀ i < HG, x.1 i = u i) →
      ‖P.cylEval G HG u - G x‖ ≤ ε)
    (hclassF : ((D * p : ℕ) : ℝ) * HF / (k ^ l : ℕ) ≤ κ / 2)
    (hclassG : ((D * q : ℕ) : ℝ) * HG / (k ^ l : ℕ) ≤ κ / 2)
    (C₀ C' C₁ : ℕ) (hC₁ : C₁ = C₀ * (D * q) + C₀ * HG + D * q + 1)
    (hC'F : D * p * (1 + 2 * C₀ * k ^ l + k ^ l) + C₀ * HF ≤ C')
    (hC'G : D * q * (1 + 2 * C₀ * k ^ l + k ^ l) + C₀ * HG ≤ C')
    (γ Cic : ℝ) (hγ1 : γ ≤ 1) (hCic : 0 ≤ Cic)
    (hIC : ∀ (L r r' : ℕ) (Φ Φ' : (Reach M → Reach M) → ℂ),
      (∀ s, ‖Φ s‖ ≤ 1) → (∀ s, ‖Φ' s‖ ≤ 1) →
      (∀ s, Φ ((transAut M.reachablePart).step ⟨0, by omega⟩ s) = Φ s) →
      (∀ s, Φ' ((transAut M.reachablePart).step ⟨0, by omega⟩ s) = Φ' s) →
      D * q * L + r ≤ C' * L → D * p * L + r' ≤ C' * L →
      ‖∑ m ∈ Finset.range L,
          ((transAut M.reachablePart).lsdOutput hk Φ (D * q * m + r) -
            rowMean hk (transAut M.reachablePart) Φ (D * q * m + r)) *
            conj ((transAut M.reachablePart).lsdOutput hk Φ' (D * p * m + r'))‖ ≤
        Cic * (L : ℝ) ^ (1 - γ))
    (T : ℕ)
    (hT : ((k ^ l : ℕ) : ℝ) * resetProbability k
      ((transAut M.reachablePart).resetFrame (by omega)).word.length T * (k + 1) * C₁ ≤ κ / 2)
    (B₂ : ℕ) (hB₂ : B₂ = k ^ l *
      (((transAut M.reachablePart).resetFrame (by omega)).incrementOrder hk * k ^ T))
    (CR s' : ℕ → ℝ) (hCR : ∀ e, 0 ≤ CR e) (hs'h : ∀ e, s' e ≤ 1 / 2)
    (hrow : ∀ e (W start step len : ℕ), 0 < step → (∀ m < len, start + step * m < k ^ W) →
      ‖∑ m ∈ Finset.range len,
        ((transAut M.reachablePart).lsdOutput hk (cylRow hk M o P G HG l e) (start + step * m) -
          rowMean hk (transAut M.reachablePart) (cylRow hk M o P G HG l e) (start + step * m))‖ ≤
        CR e * ((k : ℝ) ^ W) ^ (1 - s' e))
    (N : ℕ) (hN1 : 1 ≤ N) (hNL0 : k ^ l * k ^ (T + T) ≤ N)
    (h1 : ((k ^ l : ℕ) : ℝ) * Cic * (N : ℝ) ^ (1 - γ) ≤ δ / 5 * N)
    (h2 : ∀ e ∈ Finset.range (k ^ l), CR e * (((k * C₁ : ℕ) : ℝ) * N) ^ (1 - s' e) ≤
      δ ^ 2 / (20 * (k ^ T : ℕ) * B₂ * (k ^ l : ℕ)) * N)
    (h4 : (2 * (HF + HG) + 2 * (k ^ l : ℕ) * (k ^ T : ℕ) : ℝ) ≤ κ / 2 * N)
    (x y : P.OrbitClosure) (bx bY : ℕ) (hbx : bx ≤ C₀ * (D * p * N + HF))
    (hxw : ∀ i < D * p * N + HF, x.1 i = P.word (bx + i))
    (hbY : bY ≤ C₀ * (D * q * N + HG))
    (hyw : ∀ i < D * q * N + HG, y.1 i = P.word (bY + i)) :
    ∃ (c : ℕ → ℕ) (V' : ℕ → ℂ) (V : ℕ → ℕ → ℂ), Monotone c ∧ c 0 = 0 ∧ c (k ^ T) = N ∧
      (∀ i < k ^ T, ∀ t < B₂, ∀ m < cellLen (c (i + 1) - c i) B₂ t,
        V' (c i + t + B₂ * m) = V i t) ∧
      ‖∑ n ∈ Finset.range N, F (P.orbitShift^[D * p * n] x) *
          conj (G (P.orbitShift^[D * q * n] y) - V' n)‖ ≤ δ * N ∧
      ∑ i ∈ Finset.range (k ^ T), ∑ t ∈ Finset.range B₂,
        (cellLen (c (i + 1) - c i) B₂ t : ℝ) *
          ‖V i t - cellSum (fun n => G (P.orbitShift^[D * q * n] y)) (c i)
              (c (i + 1) - c i) B₂ t / cellLen (c (i + 1) - c i) B₂ t‖ ^ 2 ≤ δ ^ 2 * N := by
  classical
  have hL0 : 1 ≤ k ^ l := Nat.one_le_pow _ _ (by omega)
  have hNL : k ^ l ≤ N := le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))) hNL0
  -- the input length of the two-ends construction
  obtain ⟨W, hW⟩ : ∃ W, W = Nat.clog k ((bY + D * q * N) / k ^ l + 1) := ⟨_, rfl⟩
  obtain ⟨-, hWle⟩ := clog_facts k ((bY + D * q * N) / k ^ l + 1) hk (Nat.le_add_left 1 _)
  rw [← hW] at hWle
  have hHW : (bY + D * q * N) / k ^ l + 1 ≤ k ^ W :=
    hW ▸ (clog_facts k ((bY + D * q * N) / k ^ l + 1) hk (Nat.le_add_left 1 _)).1
  have hTW : T + T ≤ W := hW ▸ two_T_le k (k ^ l) T N bY (D * q) hk hL0 ha' hNL0
  have hWn : ∀ n < N, (bY + D * q * n) / k ^ l < k ^ W := by
    intro n hn
    have : (bY + D * q * n) / k ^ l ≤ (bY + D * q * N) / k ^ l :=
      Nat.div_le_div_right (by have := Nat.mul_le_mul_left (D * q) hn.le; omega)
    omega
  have hHC : (bY + D * q * N) / k ^ l + 1 ≤ C₁ * N := hC₁ ▸ hmax_le bY (D * q) N (k ^ l) C₀ HG hN1 hbY
  obtain ⟨c, hc, hc0, hcB, hcmem⟩ := exists_cuts k (D * q) bY (k ^ l) W T N hk ha' hL0 (by omega) hWn
  -- rows and sequences
  have hΦb : ∀ e s, ‖cylRow hk M o P F HF l e s‖ ≤ 1 :=
    fun e s => (norm_cylRow_le hk M o P F HF l e s).trans hF
  have hΨb : ∀ e s, ‖cylRow hk M o P G HG l e s‖ ≤ 1 :=
    fun e s => (norm_cylRow_le hk M o P G HG l e s).trans hG
  have hΦz : ∀ e s, cylRow hk M o P F HF l e ((transAut M.reachablePart).step ⟨0, by omega⟩ s) =
      cylRow hk M o P F HF l e s := fun e s => cylRow_step_zero hk M o P F HF l e hpad s
  have hΨz : ∀ e s, cylRow hk M o P G HG l e ((transAut M.reachablePart).step ⟨0, by omega⟩ s) =
      cylRow hk M o P G HG l e s := fun e s => cylRow_step_zero hk M o P G HG l e hpad s
  set A := transAut M.reachablePart with hA
  set ΦF : ℕ → (Reach M → Reach M) → ℂ := fun e => cylRow hk M o P F HF l e with hΦF
  set ΨG : ℕ → (Reach M → Reach M) → ℂ := fun e => cylRow hk M o P G HG l e with hΨG
  set V' : ℕ → ℂ := twoEndsApprox hk A ΨG (D * q) bY (k ^ l) HG T W with hV'
  set Y : ℕ → ℂ := centeredY hk A ΨG (D * q) bY (k ^ l) HG with hY
  set Fn : ℕ → ℂ := fun n => F (P.orbitShift^[D * p * n] x) with hFn
  set Gn : ℕ → ℂ := fun n => G (P.orbitShift^[D * q * n] y) with hGn
  set X : ℕ → ℂ := fun n => Gn n - V' n - Y n with hX
  set SIC : ℕ → ℂ := fun n =>
    if (bx + D * p * n) % k ^ l + HF ≤ k ^ l ∧ (bY + D * q * n) % k ^ l + HG ≤ k ^ l then
      A.lsdOutput hk (ΦF ((bx + D * p * n) % k ^ l)) ((bx + D * p * n) / k ^ l) *
        conj (A.lsdOutput hk (ΨG ((bY + D * q * n) % k ^ l)) ((bY + D * q * n) / k ^ l) -
          rowMean hk A (ΨG ((bY + D * q * n) % k ^ l)) ((bY + D * q * n) / k ^ l))
    else 0 with hSIC
  set E : ℕ → ℂ := fun n => Fn n * conj (Y n) - SIC n with hE
  have hFb : ∀ n, ‖Fn n‖ ≤ 1 := fun n => (F.norm_coe_le_norm _).trans hF
  have hGb : ∀ n, ‖Gn n‖ ≤ 1 := fun n => (G.norm_coe_le_norm _).trans hG
  have hYb : ∀ n, ‖Y n‖ ≤ 2 := norm_centeredY_le hk A ΨG hΨb (D * q) bY (k ^ l) HG
  -- pointwise bounds
  have hXpt : ∀ n < N, ‖X n‖ ≤ ε + 3 * (if ¬ ((bY + D * q * n) % k ^ l + HG ≤ k ^ l) ∨
      EndsBad hk A T W ((bY + D * q * n) / k ^ l) then (1 : ℝ) else 0) := by
    intro n hn
    exact centered_X_bound hk A ΨG hΨb (D * q) bY (k ^ l) HG T W n (Gn n) (hGb n) ε hε.le
      (fun hgood => readout_close P hk M o hpad hword G ε HG hHG l (D * q) bY N y hyw n hn hgood)
  have hEpt : ∀ n < N, ‖E n‖ ≤ 2 * ε + 2 * (if ¬ ((bx + D * p * n) % k ^ l + HF ≤ k ^ l)
      then (1 : ℝ) else 0) := by
    intro n hn
    exact centered_E_bound hk A ΦF ΨG hΨb (D * p) (D * q) bx bY (k ^ l) HF HG n (Fn n) (hFb n) ε
      hε.le (fun hgood => readout_close P hk M o hpad hword F ε HF hHF l (D * p) bx N x hxw n hn hgood)
  -- counts
  have hbad := centered_count_bad hk A (D * q) bY (k ^ l) HG T W N C₁ κ ha' hL0 (by omega) hWle hHC
    hclassG hT (by have : (0 : ℝ) ≤ HF := Nat.cast_nonneg _; push_cast at h4 ⊢; linarith)
  have hbadF := count_badClass_real (D * p) bx (k ^ l) HF N κ ha hL0 hclassF
  have hHF4 : (2 * HF : ℝ) ≤ κ / 2 * N := by
    have : (0 : ℝ) ≤ HG := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ 2 * ((k ^ l : ℕ) : ℝ) * ((k ^ T : ℕ) : ℝ) := by positivity
    linarith
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨c, V', fun i t => V' (c i + t), hc, hc0, hcB, ?_, ?_, ?_⟩
  · intro i hi t ht m hm
    rw [hB₂] at ht hm ⊢
    exact twoEndsApprox_cell hk A ΨG hΨz (D * q) bY (k ^ l) HG T W N (k ^ T) hL0 hTW hWn c hc hcB
      hcmem i hi t ht m hm
  · -- the first estimate
    have hsX : ∑ n ∈ Finset.range N, ‖X n‖ ≤ ε * N + 3 * (2 * κ * N) := by
      have := sum_le_of_pointwise (fun n => ‖X n‖) N ε 3 _ hXpt
      linarith
    have hsE : ∑ n ∈ Finset.range N, ‖E n‖ ≤ 2 * ε * N + 2 * (κ * N) := by
      have := sum_le_of_pointwise (fun n => ‖E n‖) N (2 * ε) 2 _ hEpt
      linarith
    have hsS : ‖∑ n ∈ Finset.range N, SIC n‖ ≤ (k ^ l : ℕ) * Cic * (N : ℝ) ^ (1 - γ) := by
      have := centered_classes_bound hk A D p q C' γ Cic hγ1 hCic hIC ΦF ΨG hΦb hΨb hΦz hΨz
        (k ^ l) bx bY N HF HG hL0 hN1
        (fun j hj => (class_arg_le (D * p) bx N (k ^ l) C₀ HF j hL0 hNL hj hbx).trans
          (Nat.mul_le_mul_right _ hC'F))
        (fun j hj => (class_arg_le (D * q) bY N (k ^ l) C₀ HG j hL0 hNL hj hbY).trans
          (Nat.mul_le_mul_right _ hC'G))
      exact this
    have ht1 := target_one Fn Gn V' X Y SIC E N (fun n => by simp only [hX]; ring)
      (fun n => by simp only [hE]; ring) hFb _ _ _ hsX hsS hsE
    calc _ ≤ ε * N + 3 * (2 * κ * N) + (k ^ l : ℕ) * Cic * (N : ℝ) ^ (1 - γ) +
          (2 * ε * N + 2 * (κ * N)) := ht1
      _ ≤ δ * N := by
          rw [hεδ] at *
          have : κ * N ≤ δ / 100 * N := mul_le_mul_of_nonneg_right hκδ hNR
          nlinarith
  · -- the second estimate
    set Ξ : ℝ := ∑ e ∈ Finset.range (k ^ l), CR e * ((k : ℝ) ^ W) ^ (1 - s' e) with hΞ
    have hcell : ∀ i < k ^ T, ∀ t < B₂, ‖cellSum Y (c i) (c (i + 1) - c i) B₂ t‖ ≤ Ξ := by
      intro i hi t ht
      unfold cellSum
      have hQ : 1 ≤ ((transAut M.reachablePart).resetFrame (by omega)).incrementOrder hk * k ^ T :=
        Nat.mul_pos (((transAut M.reachablePart).resetFrame (by omega)).incrementOrder_pos hk)
          (Nat.one_le_pow _ _ (by omega))
      have hB₂1 : 1 ≤ B₂ := hB₂ ▸ Nat.mul_pos hL0 hQ
      rw [hB₂]
      refine cellSum_centeredY_le hk A ΨG CR s' hCR hrow (D * q) bY (k ^ l) HG W N _ ha' hL0 hQ
        hWn (c i) t _ ?_
      intro m hm
      rw [← hB₂] at hm
      have hm' := (lt_cellLen_iff hB₂1 ht).1 hm
      have hci : c i ≤ c (i + 1) := hc (Nat.le_add_right i 1)
      have hcN : c (i + 1) ≤ N := hcB ▸ hc (by omega)
      rw [← hB₂]
      omega
    have hB₂1 : 1 ≤ B₂ := hB₂ ▸ Nat.mul_pos hL0 (Nat.mul_pos
      (((transAut M.reachablePart).resetFrame (by omega)).incrementOrder_pos hk)
      (Nat.one_le_pow _ _ (by omega)))
    have ht2 := target_two Gn V' X Y c hc hc0 (k ^ T) B₂ hB₂1 (fun i t => V' (c i + t))
      (fun i hi t ht m hm => by
        rw [hB₂] at ht hm ⊢
        exact twoEndsApprox_cell hk A ΨG hΨz (D * q) bY (k ^ l) HG T W N (k ^ T) hL0 hTW hWn c hc
          hcB hcmem i hi t ht m hm)
      (fun n _ => by simp only [hX]; ring) hYb Ξ hcell
    rw [hcB] at ht2
    have hsX2 : ∑ n ∈ Finset.range N, ‖X n‖ ^ 2 ≤ 2 * ε ^ 2 * N + 18 * (2 * κ * N) := by
      have := sum_le_of_pointwise (fun n => ‖X n‖ ^ 2) N (2 * ε ^ 2) 18 _
        (fun n hn => sq_le_of_le_ind _ ε _ (norm_nonneg _) hε.le (hXpt n hn))
      linarith
    have hΞle : Ξ ≤ δ ^ 2 / (20 * (k ^ T : ℕ) * B₂) * N := by
      have hkW : ((k : ℝ) ^ W) ≤ ((k * C₁ : ℕ) : ℝ) * N := by
        have h5 : k ^ W ≤ k * C₁ * N := hWle.trans (by
          have := Nat.mul_le_mul_left k hHC; rw [← mul_assoc] at this; exact this)
        have : ((k ^ W : ℕ) : ℝ) ≤ ((k * C₁ * N : ℕ) : ℝ) := by exact_mod_cast h5
        push_cast at this ⊢; linarith
      calc Ξ ≤ ∑ e ∈ Finset.range (k ^ l), δ ^ 2 / (20 * (k ^ T : ℕ) * B₂ * (k ^ l : ℕ)) * N := by
            refine Finset.sum_le_sum fun e he => le_trans ?_ (h2 e he)
            apply mul_le_mul_of_nonneg_left _ (hCR e)
            exact Real.rpow_le_rpow (by positivity) hkW (by linarith [hs'h e])
        _ = δ ^ 2 / (20 * (k ^ T : ℕ) * B₂) * N := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have : ((k ^ l : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
    have hB : 4 * (((k ^ T : ℕ) : ℝ) * B₂ * Ξ) ≤ δ ^ 2 / 5 * N := by
      have hpos : (0 : ℝ) < ((k ^ T : ℕ) : ℝ) * B₂ := by
        have : (1 : ℝ) ≤ B₂ := by exact_mod_cast hB₂1
        have : (1 : ℝ) ≤ ((k ^ T : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
        positivity
      calc 4 * (((k ^ T : ℕ) : ℝ) * B₂ * Ξ) ≤
            4 * (((k ^ T : ℕ) : ℝ) * B₂ * (δ ^ 2 / (20 * (k ^ T : ℕ) * B₂) * N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΞle hpos.le) (by norm_num)
        _ = δ ^ 2 / 5 * N := by field_simp; ring
    calc _ ≤ 2 * ∑ n ∈ Finset.range N, ‖X n‖ ^ 2 + 4 * (((k ^ T : ℕ) : ℝ) * B₂ * Ξ) := by
          exact_mod_cast ht2
      _ ≤ δ ^ 2 * N := by
          rw [hεδ] at hsX2
          have : κ * N ≤ δ ^ 2 / 100 * N := mul_le_mul_of_nonneg_right hκδ2 hNR
          nlinarith

end

end GelfondSarnak.Morphic
