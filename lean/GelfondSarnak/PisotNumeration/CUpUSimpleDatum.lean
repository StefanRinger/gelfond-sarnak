import GelfondSarnak.PisotNumeration.CUpTSimple
import GelfondSarnak.PisotNumeration.CUpDegreeOne
import GelfondSarnak.PisotNumeration.CUpUNum

/-!
# The numerics of the branch with one leaf, for one datum

Paper: c:upper-tree, the branch `s = 1` (and the degenerate case `d = 0`). For one datum,
given the scale conditions on `N` and `Q` (all of the form "a constant is below a small power
of `N`"), the degree-one laws of c:upper-draw-character and the bounds
`R_b^6 R₀ ⌊N⌋ ≤ ⌊N²⌋`, `(A + 2) N^{1.76} ≤ N²/2`, `σ ≤ (1/c_grid + 4)/Q`,
`vdError ≤ 12 · 2^{A_max} K_q / Q` give `UpperTreeConclusion` with `c = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators
open Classical Polynomial

/-- The degree-one draw of c:upper-draw-character at a fixed `Q` (the body of
`cup_degree_one_draw`). -/
def CUpUDrawAt (d dstar : ℕ) (Q : ℝ) : Prop :=
  ∀ (N υ : ℝ) (R₀ : ℕ), 1 ≤ N →
      Q ^ (200 * d) ≤ N ^ υ → Q ^ 6 ≤ N ^ υ → Q ^ (25 * d + 21) ≤ N ^ (1 / 2 : ℝ) →
      ∀ (qC : Fin d → ℝ) (αC : Fin dstar → ℝ), CUpRootTest 1 R₀ N υ qC αC →
      ∃ law : FiniteLaw (Fin ⌊N⌋₊),
        (∀ p p' : Fin ⌊N⌋₊, 0 < law.weight p → 0 < law.weight p' → ∀ m,
          circleNorm (((p.val : ℝ) - p'.val) * ((R₀ : ℝ) * qC m)) ≤ 2 * (Q ^ 24)⁻¹) ∧
        ∀ a' : Fin dstar → ℤ, a' ≠ 0 → (∀ m, |(a' m : ℝ)| ≤ Q ^ 6) →
        ∀ H : ℝ[X], H.natDegree ≤ 1 → H.coeff 1 = cupRow a' αC * (R₀ : ℝ) →
          ‖law.complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤ Q ^ (-(20 : ℝ))

theorem cupU_drawAt_eventually {d dstar : ℕ} (hd : 1 ≤ d) :
    ∃ Q₁ : ℝ, ∀ Q, Q₁ ≤ Q → CUpUDrawAt d dstar Q :=
  Filter.eventually_atTop.mp (cup_degree_one_draw (dstar := dstar) hd)

/-- The leaf laws of the branch with one leaf, per label. -/
theorem cupU_simple_law {d dstar : ℕ} (s : ℕ) (N Q C υ : ℝ) (R₀ : ℕ) (qC : Fin d → ℝ)
    (αC : Fin dstar → ℝ) (hsd : s = 1 ∨ d = 0) (hdstar : dstar ≤ d) (hC : 1 ≤ C)
    (hQ : 0 < Q) (hN : 1 ≤ N) (hq200 : Q ^ (200 * d) ≤ N ^ υ) (hq6 : Q ^ 6 ≤ N ^ υ)
    (hq25 : Q ^ (25 * d + 21) ≤ N ^ (1 / 2 : ℝ)) (hdraw : 1 ≤ d → CUpUDrawAt d dstar Q)
    (hroot : CUpRootTest s R₀ N υ qC αC) :
    ∃ lw : FiniteLaw (Fin ⌊N⌋₊),
      (s = 1 → ∀ p p' : Fin ⌊N⌋₊, 0 < lw.weight p → 0 < lw.weight p' → ∀ m,
        circleNorm (((p.val : ℝ) - p'.val) * ((R₀ : ℝ) * qC m)) ≤ 2 * (Q ^ 24)⁻¹) ∧
      CUpTLeaf.CharProp s Q (C * Q ^ (-20 : ℝ)) αC lw (1 * R₀) := by
  have hNN : 0 < ⌊N⌋₊ := Nat.floor_pos.mpr hN
  have : Nonempty (Fin ⌊N⌋₊) := ⟨⟨0, hNN⟩⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hds : dstar = 0 := by omega
    subst hds
    refine ⟨FiniteLaw.uniform _, fun _ _ _ _ _ m => m.elim0, ?_⟩
    intro a' ha'
    exact absurd (_root_.funext fun m : Fin 0 => Fin.elim0 m) ha'
  · have hs1 : s = 1 := by rcases hsd with h | h <;> omega
    subst hs1
    obtain ⟨law, hret, hch⟩ := hdraw hd N υ R₀ hN hq200 hq6 hq25 qC αC hroot
    refine ⟨law, fun _ => hret, ?_⟩
    intro a' ha' ha'b H hH hcoeff
    have h := hch a' ha' ha'b H hH (by rw [hcoeff]; push_cast; ring)
    have hQ20 : 0 ≤ Q ^ (-(20 : ℝ)) := Real.rpow_nonneg hQ.le _
    calc _ ≤ Q ^ (-(20 : ℝ)) := h
      _ = 1 * Q ^ (-(20 : ℝ)) := (one_mul _).symm
      _ ≤ C * Q ^ (-20 : ℝ) := by
          rw [show (-20 : ℝ) = -(20 : ℝ) by norm_num]
          exact mul_le_mul_of_nonneg_right hC hQ20

/-- The leaf parameter is at most `(1/c_grid + 4)/Q`. -/
theorem cupU_sigma_le {Q cgrid : ℝ} {Rb : ℕ} (hQ : 1 ≤ Q) (hcg : 0 < cgrid)
    (hlo : cgrid * Q ≤ Rb) (hhi : (Rb : ℝ) ≤ 2 * Q ^ 10) :
    cupTSimpleSigma Q Rb ≤ (1 / cgrid + 4) / Q := by
  unfold cupTSimpleSigma
  have hQpos : 0 < Q := by linarith
  have h1 : 1 / (Rb : ℝ) ≤ 1 / (cgrid * Q) :=
    one_div_le_one_div_of_le (by positivity) hlo
  have h2 : 2 * (Q ^ 24)⁻¹ * (Rb : ℝ) ≤ 2 * (Q ^ 24)⁻¹ * (2 * Q ^ 10) := by gcongr
  have h3 : 2 * (Q ^ 24)⁻¹ * (2 * Q ^ 10) = 4 / Q ^ 14 := by
    field_simp; ring
  have h4 : 4 / Q ^ 14 ≤ 4 / Q := by
    apply div_le_div_of_nonneg_left (by norm_num) hQpos
    simpa using pow_le_pow_right₀ hQ (show 1 ≤ 14 by norm_num)
  have h5 : 1 / (cgrid * Q) + 4 / Q = (1 / cgrid + 4) / Q := by field_simp
  linarith

/-- The endpoint cost of the van der Corput iteration in the branch with one leaf. -/
theorem cupU_vd_le {A Amax : ℕ} {N Q Kq W ε : ℝ} (B L : ℕ) (hA : A ≤ Amax) (hN1 : 1 ≤ N)
    (hQ : 0 < Q) (hB : (B : ℝ) ≤ W) (hL : N ^ 2 / 2 ≤ L) (hWN : W * N ^ (24 / 100 : ℝ) = N ^ 2)
    (hQhi : Q ≤ Kq * N ^ ε) (hε : ε ≤ 24 / 100) (hKq : 0 ≤ Kq) :
    vdError A B L ≤ 12 * 2 ^ Amax * Kq / Q := by
  unfold vdError
  have hNpos : 0 < N := by linarith
  have hpow : (2 : ℝ) ^ A ≤ 2 ^ Amax := pow_le_pow_right₀ (by norm_num) hA
  have hNpow : 0 < N ^ (24 / 100 : ℝ) := by positivity
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have h0 : 0 ≤ (2 : ℝ) ^ A - 1 := by
    linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := A) (by norm_num)]
  have h1 : 6 * ((2 : ℝ) ^ A - 1) * (B : ℝ) ≤ 6 * 2 ^ Amax * W := by
    have : (2 : ℝ) ^ A - 1 ≤ 2 ^ Amax := by linarith
    have := mul_le_mul this hB hB0 (by positivity)
    linarith
  have hN2 : 0 < N ^ 2 / 2 := by positivity
  have h2 : 6 * ((2 : ℝ) ^ A - 1) * (B : ℝ) / (L : ℝ) ≤ 6 * 2 ^ Amax * W / (N ^ 2 / 2) := by
    calc _ ≤ 6 * 2 ^ Amax * W / (L : ℝ) := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (by nlinarith [hB0]) hN2 hL
  have h3 : 6 * (2 : ℝ) ^ Amax * W / (N ^ 2 / 2) = 12 * 2 ^ Amax / N ^ (24 / 100 : ℝ) := by
    rw [← hWN]
    have hW : 0 < W := by
      by_contra hW
      push Not at hW
      have : W * N ^ (24 / 100 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hW hNpow.le
      rw [hWN] at this; nlinarith
    field_simp; norm_num
  have h4 : Q ≤ Kq * N ^ (24 / 100 : ℝ) := hQhi.trans (by gcongr)
  have h5 : 12 * (2 : ℝ) ^ Amax / N ^ (24 / 100 : ℝ) ≤ 12 * 2 ^ Amax * Kq / Q := by
    rw [div_le_div_iff₀ hNpow hQ]
    have : (0 : ℝ) ≤ 12 * 2 ^ Amax := by positivity
    have := mul_le_mul_of_nonneg_left h4 this
    linarith
  rw [h3] at h2
  linarith

/-- Paper: c:upper-tree, the branch with one leaf (`s = 1` or `d = 0`), for one datum, with
the scale conditions as hypotheses and `c = 1`. -/
theorem cupU_simple_datum {ι : Type} [Fintype ι] [Nonempty ι] {ng nS d dstar : ℕ}
    (s d₀ : ℕ) (N Q C ε Kq cgrid υ : ℝ) (Mι Amax : ℕ) (Dt : CUpTData ι ng nS d) (R : ι → ℕ)
    (Cl : Fin ng → ℝ) (R₀ : ℕ) (αC : Fin dstar → ℝ)
    (hsd : s = 1 ∨ d = 0) (hs : 1 ≤ s) (hdstar : dstar ≤ d)
    (hN : 2 ≤ N) (hQ2 : 2 ≤ Q) (hcg : 0 < cgrid) (hQg : 4 / cgrid ≤ Q) (hKq : 1 ≤ Kq)
    (hε : 0 < ε) (hε1 : ε < 1 / 1000) (hQhi : Q ≤ Kq * N ^ ε)
    (hK60 : Kq ^ 60 ≤ N ^ (6 / 100 : ℝ)) (h128 : 128 ≤ N ^ (12 / 100 : ℝ))
    (hAm : 2 * ((Amax : ℝ) + 2) ≤ N ^ (24 / 100 : ℝ))
    (hq200 : Q ^ (200 * d) ≤ N ^ υ) (hq6 : Q ^ 6 ≤ N ^ υ)
    (hq25 : Q ^ (25 * d + 21) ≤ N ^ (1 / 2 : ℝ)) (hdraw : 1 ≤ d → CUpUDrawAt d dstar Q)
    (hAmax : Amax = Mι * nS + d₀ + 1) (hcard : Fintype.card ι ≤ Mι)
    (hC1 : 1 ≤ C)
    (hCE : (2 : ℝ) ^ Amax * 2 ^ (2 ^ Amax) * (nS * Mι * 2 ^ Amax * 2 * d * 80 * ((s : ℝ) + 1) *
      (1 / cgrid + 4) + 12 * 2 ^ Amax * Kq) ≤ C)
    (hT : 0 < Dt.T) (htw : Dt.tw.totalDegree ≤ d₀)
    (hP : ∀ i j, (Dt.P i j).natDegree ≤ s ∧ (Dt.P i j).coeff s = Cl i)
    (hf : ∀ b j y, ‖Dt.f b j y‖ ≤ 1) (hgrid : ∀ b j, CUpGridFunction d (R b) (Dt.f b j))
    (hR : ∀ b, cgrid * Q ≤ R b ∧ (R b : ℝ) ≤ 2 * Q ^ 10)
    (hR₀ : 1 ≤ R₀) (hR₀N : (R₀ : ℝ) ≤ N ^ (76 / 100 : ℝ))
    (hroot : ∀ b, CUpRootTest s R₀ N υ (fun m => Cl (Dt.grp b) * Dt.v b m) αC) :
    ∃ (A B : ℕ), A ≤ Amax ∧
      UpperTreeConclusion s A B N Q C 1 Dt.T Dt.dst R₀ Dt.tw Dt.P Dt.grp Dt.v Dt.f αC := by
  obtain ⟨A, hAdef⟩ : ∃ A, cupTA (Fintype.card ι * nS) d₀ 0 = A := ⟨_, rfl⟩
  have hAval : A = Fintype.card ι * nS + d₀ + 1 := by rw [← hAdef]; simp [cupTA]
  have hA : A ≤ Amax := by
    rw [hAval, hAmax]
    have := Nat.mul_le_mul_right nS hcard
    omega
  refine ⟨A, ⌊N⌋₊, hA, ?_⟩
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hQpos : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hNN : 0 < ⌊N⌋₊ := Nat.floor_pos.mpr hN1
  have hNNle : ((⌊N⌋₊ : ℕ) : ℝ) ≤ N := Nat.floor_le hNpos.le
  have hN2sq : (2 : ℝ) ≤ N ^ 2 := by nlinarith
  have hN2lo : N ^ 2 / 2 ≤ ((⌊N ^ 2⌋₊ : ℕ) : ℝ) := Parameters.half_le_floor hN2sq
  have hN2 : 0 < ⌊N ^ 2⌋₊ := Nat.floor_pos.mpr (by linarith)
  set W : ℝ := N ^ (176 / 100 : ℝ) with hWdef
  have hW1 : 1 ≤ W := Real.one_le_rpow hN1 (by norm_num)
  have hWN : W * N ^ (24 / 100 : ℝ) = N ^ 2 := cupU_rpow_176_24 hNpos
  have hR0NN : (((R₀ * ⌊N⌋₊ : ℕ) : ℝ)) ≤ W := by
    push_cast
    rw [hWdef, ← cupU_rpow_76_one hNpos]
    exact mul_le_mul hR₀N hNNle (Nat.cast_nonneg _) (by positivity)
  have hAmR : ((Amax : ℝ) + 2) * W ≤ N ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hAm (by linarith : (0 : ℝ) ≤ W)
    nlinarith
  have hAR : (A : ℝ) ≤ Amax := by exact_mod_cast hA
  have hR0NN0 : (0 : ℝ) ≤ ((R₀ * ⌊N⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the margins
  have hmargin : 1 + ((A : ℝ) + 1) * ((R₀ * ⌊N⌋₊ : ℕ) : ℝ) ≤ ⌊N ^ 2⌋₊ := by
    have h1 : ((A : ℝ) + 1) * ((R₀ * ⌊N⌋₊ : ℕ) : ℝ) ≤ ((Amax : ℝ) + 1) * W :=
      mul_le_mul (by linarith) hR0NN hR0NN0 (by positivity)
    linarith
  have hshift : R₀ * A * ⌊N⌋₊ ≤ ⌊N ^ 2⌋₊ := by
    have h1 : ((R₀ * A * ⌊N⌋₊ : ℕ) : ℝ) = (A : ℝ) * ((R₀ * ⌊N⌋₊ : ℕ) : ℝ) := by
      push_cast; ring
    have h2 : (A : ℝ) * ((R₀ * ⌊N⌋₊ : ℕ) : ℝ) ≤ (Amax : ℝ) * W :=
      mul_le_mul hAR hR0NN hR0NN0 (by positivity)
    have h3 : ((R₀ * A * ⌊N⌋₊ : ℕ) : ℝ) ≤ ((⌊N ^ 2⌋₊ : ℕ) : ℝ) := by rw [h1]; linarith
    exact_mod_cast h3
  have hRL : ∀ b, R b ^ 6 * (R₀ * ⌊N⌋₊) ≤ ⌊N ^ 2⌋₊ := by
    intro b
    have hQ60 : Q ^ 60 ≤ N ^ (12 / 100 : ℝ) :=
      cupU_pow_le 60 hN1 hQpos.le hQhi hK60 (by push_cast; linarith)
    have hR6 : ((R b : ℕ) : ℝ) ^ 6 ≤ 64 * Q ^ 60 := by
      calc ((R b : ℕ) : ℝ) ^ 6 ≤ (2 * Q ^ 10) ^ 6 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hR b).2 6
        _ = 64 * Q ^ 60 := by ring
    set a : ℝ := N ^ (12 / 100 : ℝ)
    have ha : a * a * W = N ^ 2 := cupU_rpow_12_12_176 hNpos
    have h1 : ((R b : ℕ) : ℝ) ^ 6 * ((R₀ * ⌊N⌋₊ : ℕ) : ℝ) ≤ 64 * a * W := by
      calc ((R b : ℕ) : ℝ) ^ 6 * ((R₀ * ⌊N⌋₊ : ℕ) : ℝ) ≤ (64 * Q ^ 60) * W :=
            mul_le_mul hR6 hR0NN hR0NN0 (by positivity)
        _ ≤ (64 * a) * W := by gcongr
        _ = 64 * a * W := rfl
    have h3 : 128 * (a * W) ≤ a * (a * W) :=
      mul_le_mul_of_nonneg_right h128 (by positivity)
    have h4 : ((R b ^ 6 * (R₀ * ⌊N⌋₊) : ℕ) : ℝ) ≤ ((⌊N ^ 2⌋₊ : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow]
      have ha' : a * (a * W) = N ^ 2 := by rw [← ha]; ring
      linarith only [h1, h3, ha', hN2lo]
    exact_mod_cast h4
  -- the laws
  have hlaws : ∀ b, ∃ lw : FiniteLaw (Fin ⌊N⌋₊),
      (s = 1 → ∀ p p' : Fin ⌊N⌋₊, 0 < lw.weight p → 0 < lw.weight p' → ∀ m,
        circleNorm (((p.val : ℝ) - p'.val) * ((R₀ : ℝ) * (Cl (Dt.grp b) * Dt.v b m))) ≤
          2 * (Q ^ 24)⁻¹) ∧
      CUpTLeaf.CharProp s Q (C * Q ^ (-20 : ℝ)) αC lw (1 * R₀) := fun b =>
    cupU_simple_law s N Q C υ R₀ _ αC hsd hdstar hC1 hQpos hN1 hq200 hq6 hq25 hdraw (hroot b)
  choose lw hlw hchar using hlaws
  -- the error
  have hσ : ∀ b, cupTSimpleSigma Q (R b) ≤ (1 / cgrid + 4) / Q := fun b =>
    cupU_sigma_le hQ1 hcg (hR b).1 (hR b).2
  have hvd : vdError A (R₀ * ⌊N⌋₊) ⌊N ^ 2⌋₊ ≤ 12 * 2 ^ Amax * Kq / Q :=
    cupU_vd_le _ _ hA hN1 hQpos hR0NN hN2lo hWN hQhi (by linarith) (by linarith)
  have hcardR : (Fintype.card ι : ℝ) ≤ Mι := by exact_mod_cast hcard
  set E : ℝ := nS * Mι * 2 ^ Amax * 2 * d * 80 * ((s : ℝ) + 1) * (1 / cgrid + 4) +
    12 * 2 ^ Amax * Kq with hE
  have hsum : ∑ b, (2 : ℝ) ^ (A - 1) * (2 * (d * (80 * ((s : ℝ) + 1) *
      cupTSimpleSigma Q (R b)))) ≤
      Mι * (2 ^ Amax * (2 * (d * (80 * ((s : ℝ) + 1) * ((1 / cgrid + 4) / Q))))) := by
    have hterm : ∀ b, (2 : ℝ) ^ (A - 1) * (2 * (d * (80 * ((s : ℝ) + 1) *
        cupTSimpleSigma Q (R b)))) ≤
        2 ^ Amax * (2 * (d * (80 * ((s : ℝ) + 1) * ((1 / cgrid + 4) / Q)))) := by
      intro b
      have hp : (2 : ℝ) ^ (A - 1) ≤ 2 ^ Amax := pow_le_pow_right₀ (by norm_num) (by omega)
      have hσ0 : 0 ≤ cupTSimpleSigma Q (R b) := by unfold cupTSimpleSigma; positivity
      gcongr
      exact hσ b
    calc _ ≤ ∑ _b : ι, (2 : ℝ) ^ Amax * (2 * (d * (80 * ((s : ℝ) + 1) *
          ((1 / cgrid + 4) / Q)))) := Finset.sum_le_sum fun b _ => hterm b
      _ = (Fintype.card ι : ℝ) * (2 ^ Amax * (2 * (d * (80 * ((s : ℝ) + 1) *
          ((1 / cgrid + 4) / Q))))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hE0 : 0 ≤ E := by positivity
  have herrL : ((2 : ℝ) ^ 0 * nS) * ∑ b, (2 : ℝ) ^ (A - 1) *
      (2 * (d * (80 * ((s : ℝ) + 1) * cupTSimpleSigma Q (R b)))) +
      vdError A (R₀ * ⌊N⌋₊) ⌊N ^ 2⌋₊ ≤ E / Q := by
    have h1 : ((2 : ℝ) ^ 0 * nS) * ∑ b, (2 : ℝ) ^ (A - 1) *
        (2 * (d * (80 * ((s : ℝ) + 1) * cupTSimpleSigma Q (R b)))) ≤
        ((2 : ℝ) ^ 0 * nS) * (Mι * (2 ^ Amax * (2 * (d * (80 * ((s : ℝ) + 1) *
          ((1 / cgrid + 4) / Q)))))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 : ((2 : ℝ) ^ 0 * nS) * (Mι * (2 ^ Amax * (2 * (d * (80 * ((s : ℝ) + 1) *
        ((1 / cgrid + 4) / Q)))))) + 12 * 2 ^ Amax * Kq / Q = E / Q := by
      rw [hE]; ring
    linarith
  have herr : (2 : ℝ) ^ A * 2 ^ (2 ^ A) *
      (((2 : ℝ) ^ 0 * nS) * ∑ b, (2 : ℝ) ^ (A - 1) *
        (2 * (d * (80 * ((s : ℝ) + 1) * cupTSimpleSigma Q (R b)))) +
        vdError A (R₀ * ⌊N⌋₊) ⌊N ^ 2⌋₊) ≤ C * Q ^ (-(1 : ℝ)) := by
    have hp1 : (2 : ℝ) ^ A ≤ 2 ^ Amax := pow_le_pow_right₀ (by norm_num) hA
    have hp2 : (2 : ℝ) ^ (2 ^ A) ≤ 2 ^ (2 ^ Amax) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hA)
    have hEQ : 0 ≤ E / Q := by positivity
    rw [Real.rpow_neg_one]
    calc _ ≤ (2 : ℝ) ^ A * 2 ^ (2 ^ A) * (E / Q) :=
          mul_le_mul_of_nonneg_left herrL (by positivity)
      _ ≤ (2 : ℝ) ^ Amax * 2 ^ (2 ^ Amax) * (E / Q) := by gcongr
      _ = ((2 : ℝ) ^ Amax * 2 ^ (2 ^ Amax) * E) / Q := by ring
      _ ≤ C / Q := div_le_div_of_nonneg_right hCE hQpos.le
      _ = C * Q⁻¹ := div_eq_mul_inv _ _
  subst hAdef
  exact cupT_simple_conclusion s d₀ N Q C 1 Dt R Cl R₀ αC hsd hs hN2 hNN hQ2 (by omega)
    (by linarith) hT htw hP hf hgrid
    (fun b => by
      have : (4 : ℝ) ≤ R b := by
        have h := (hR b).1
        have : 4 ≤ cgrid * Q := by
          rw [div_le_iff₀ hcg] at hQg; linarith
        linarith
      exact_mod_cast this)
    (fun b => (hR b).2) hRL hmargin hshift lw (fun h1 b => hlw b h1) hchar herr

end GelfondSarnak.PisotNumeration
