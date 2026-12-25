import GelfondSarnak.PisotNumeration.CNegTSep
import GelfondSarnak.PisotNumeration.CNegTAff
import GelfondSarnak.PisotNumeration.CSmp3Slope
import GelfondSarnak.PisotNumeration.CSmp3AffDis
import GelfondSarnak.PisotNumeration.CSepMain
import GelfondSarnak.PisotNumeration.CLocScale

/-!
# Case (B) sampling: the slope mass of the negative slope tests

Paper, proof of Proposition `c:arithmetic-sampling`, case (B), "The affine and slope tests":
the slope tests of the negative discarded windows (`CNegSlopeTests`) are, as in case (P),
`u ∑_i a_i R_i^*(y)` for the finitely many nonzero integral forms `cnegTSlopeForms`, and the
reserved row law bounds the weighted measure of their failures by `Q^{-1}`.

* `cnegU4_card_cand`: at most `4 ng H_- 9^d Q^{2dF_1}` candidate forms;
* `cnegU4_form_entry`: their entries have size at most `N^{10A_1}`
  (`β^{H_- W} ≤ N^{1/ν} Q^4`, `β^{M_0} ≤ N Q^3`);
* `cnegU4_Hm_le`: `H_- ≤ 2/(εν) + 4`;
* `cnegU4_slope_reduction`: the case-(B) analogue of `csep_slope_reduction`, at every scale where
  part 2 of `c:pisot-separation` (case (B)) holds (`CNegSepTwoAtScale`);
* `cnegU4_slope_test`: the analogue of `csmp3_slope_test`: outside a data set of mass
  `slopeBound · Q^{-1}` every atom passes `CNegSlopeTests`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Parameters Filter Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The number of candidate negative slope forms is at most `4 ng H_- 9^d Q^{2dF_1}`. -/
theorem cnegU4_card_cand (hP : IsPisot β) (sh : CSampLocalShape β) (ε N : ℝ) :
    ((cnegTSlopeCand sh ε N).card : ℝ) ≤
      4 * sh.ng * (cnegHm β ε N : ℝ) * 9 ^ dimP β *
        csampQ β ε N ^ (2 * dimP β * csampF1 β) := by
  have hQ1 : 1 ≤ csampQ β ε N := one_le_pow₀ hP.2.1.le
  set x := csampQ β ε N ^ csampF1 β with hx
  have hx1 : 1 ≤ x := one_le_pow₀ hQ1
  set Y := 3 * x with hY
  have hY1 : 1 ≤ Y := by linarith
  set X := ((csepBox (dimP β) (csepBq β ε N)).card : ℝ) with hX
  have hXb : X ≤ Y ^ dimP β := csep_card_box _ hx1
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hXY : X ≤ Y ^ (2 * dimP β) := hXb.trans (pow_le_pow_right₀ hY1 (by omega))
  have hXX : X * X ≤ Y ^ (2 * dimP β) := by
    calc X * X ≤ Y ^ dimP β * Y ^ dimP β := mul_le_mul hXb hXb hX0 (by positivity)
      _ = Y ^ (2 * dimP β) := by rw [← pow_add]; ring_nf
  set H : ℝ := ((cnegNegSet β ε N).card : ℝ) with hH
  have hH0 : 0 ≤ H := Nat.cast_nonneg _
  have hHm : H ≤ (cnegHm β ε N : ℝ) := by
    rw [hH, cnegNegSet, Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
  have hcard : ((cnegTSlopeCand sh ε N).card : ℝ) ≤
      sh.ng * (H * X) + sh.ng * (H * (X * X)) := by
    unfold cnegTSlopeCand
    refine (Nat.cast_le.2 (Finset.card_union_le _ _)).trans ?_
    push_cast
    refine add_le_add ?_ ?_
    · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
      rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
        Fintype.card_fin]
      push_cast; rfl
  refine hcard.trans ?_
  have hYp : Y ^ (2 * dimP β) = 9 ^ dimP β * csampQ β ε N ^ (2 * dimP β * csampF1 β) := by
    rw [hY, mul_pow, hx, ← pow_mul, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num]
    ring_nf
  have hR : 4 * (sh.ng : ℝ) * (cnegHm β ε N : ℝ) * 9 ^ dimP β *
      csampQ β ε N ^ (2 * dimP β * csampF1 β) =
      4 * sh.ng * (cnegHm β ε N : ℝ) * Y ^ (2 * dimP β) := by rw [hYp]; ring
  rw [hR]
  have hng : (0 : ℝ) ≤ sh.ng := Nat.cast_nonneg _
  have hY0 : 0 ≤ Y ^ (2 * dimP β) := by positivity
  have e1 : sh.ng * (H * X) ≤ sh.ng * ((cnegHm β ε N : ℝ) * Y ^ (2 * dimP β)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hHm hXY hX0 (by positivity)) hng
  have e2 : sh.ng * (H * (X * X)) ≤ sh.ng * ((cnegHm β ε N : ℝ) * Y ^ (2 * dimP β)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hHm hXX (by positivity) (by positivity)) hng
  have e3 : 0 ≤ sh.ng * ((cnegHm β ε N : ℝ) * Y ^ (2 * dimP β)) := by positivity
  nlinarith

/-- The entries of the candidate negative slope forms have size at most `N^{10A_1}`. -/
theorem cnegU4_form_entry (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hεF : ε * ((csampF1 β : ℝ) + 7) ≤ 1) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (sh : CSampLocalShape β),
      ∀ f ∈ cnegTSlopeCand sh ε N, ∀ i, (‖f i‖ : ℝ) ≤ N ^ (10 * csampA1 β) := by
  have hβ1 : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hν := csep_nu_pos hP hd
  obtain ⟨C, hC1, hpowA⟩ := csep_vecMul_pow_le hP
  obtain ⟨CW, hCW, hWb⟩ := csmp3_calgW_bound hP hd (1 : Fld β)
  obtain ⟨N₁, hN₁1, hpow⟩ := csmp3_pow_facts hP hε 0
  obtain ⟨N₂, -, hHW⟩ := cnegT_beta_HmW hP hd hε
  obtain ⟨hνA, -⟩ := csep_A1_ge hP hd
  have hpq : 2 + 1 / csampNu β < ((10 * csampA1 β : ℕ) : ℝ) := by
    have hd' : (2 : ℝ) ≤ dimP β := by exact_mod_cast hd
    have h1 : (10 : ℝ) ^ 5 * ((dimP β : ℝ) + 1) ^ 2 ≥ 9 * 10 ^ 5 := by nlinarith
    have h2 : 9 * 10 ^ 5 ≤ csampNu β * csampA1 β := by linarith
    have hν1 := csep_nu_le_one hP hd
    have h3 : 1 / csampNu β ≤ csampA1 β / (9 * 10 ^ 5) := by
      rw [div_le_div_iff₀ hν (by norm_num)]; linarith
    have h4 : (3 : ℝ) ≤ csampA1 β := by nlinarith
    push_cast
    linarith
  have ev := (eventually_ge_atTop (max N₁ N₂)).and
    (csamp_ev_mul_le (2 * (dimP β : ℝ) * CW * C) hpq)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN sh f hf i => ?_⟩
  obtain ⟨hNm, e1⟩ := hN₀ N hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNm
  have hNN₂ : N₂ ≤ N := le_trans (le_max_right _ _) hNm
  have hN1 : 1 ≤ N := le_trans hN₁1 hNN₁
  have hN0 : 0 < N := by linarith
  obtain ⟨-, -, -, -, -, hQ1, hQN, hM0⟩ := hpow N hNN₁
  have hRs : csampRstar β ε N ≤ csampM0 β ε N := by
    have hx0 : 0 ≤ Real.logb (csampQ β ε N) N := Real.logb_nonneg hQ1 hN1
    have hc : ⌈Real.logb (csampQ β ε N) N / 5⌉₊ ≤ ⌈Real.logb (csampQ β ε N) N⌉₊ :=
      Nat.ceil_mono (by linarith)
    have h2 : csampW β ε N / 2 ≤ 2 * csampW β ε N := by omega
    have h3 := Nat.mul_le_mul_left (csampW β ε N) hc
    show csampW β ε N * ⌈Real.logb (csampQ β ε N) N / 5⌉₊ + csampW β ε N / 2 ≤
      (⌈Real.logb (csampQ β ε N) N⌉₊ + 2) * csampW β ε N
    nlinarith
  set Q := csampQ β ε N with hQ
  set M₀ := csampM0 β ε N with hM₀
  set W := csampW β ε N with hW
  have hQ0 : 0 < Q := by linarith
  have hF0 : 0 ≤ Q ^ csampF1 β := by positivity
  -- the entries of `w_0` and `w_{R_*}`
  have hent : ∀ b, b ≤ M₀ → ∀ m n, |(calgW (1 : Fld β) M₀ b m n : ℝ)| ≤ CW * β ^ M₀ := by
    intro b hb m n
    refine le_trans ?_ (hWb M₀ b hb m)
    exact Finset.single_le_sum (f := fun n => |(calgW (1 : Fld β) M₀ b m n : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ n)
  have hE0 : 0 ≤ CW * β ^ M₀ := by positivity
  -- the common bound `B`
  set B : ℝ := (dimP β : ℝ) * CW * C * (N * Q ^ 3) * (N ^ (1 / csampNu β) * Q ^ 4) *
    Q ^ csampF1 β with hB
  have hNQ1 : 1 ≤ N ^ (1 / csampNu β) * Q ^ 4 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hN1 (by positivity))
      (one_le_pow₀ hQ1.le)
  have hβM : β ^ M₀ ≤ N * Q ^ 3 := hM0
  have hB0 : 0 ≤ B := by positivity
  have hkbox : ∀ {k : Fin (dimP β) → ℤ}, k ∈ csepBox (dimP β) (csepBq β ε N) →
      (‖k‖ : ℝ) ≤ Q ^ csampF1 β := fun h => csep_norm_le_of_mem_box hF0 h
  have hneg : ∀ r ∈ cnegNegSet β ε N, ∀ k ∈ csepBox (dimP β) (csepBq β ε N),
      (‖k ᵥ* cnegW β M₀ (r * W - csampU0 β ε N)‖ : ℝ) ≤ B := by
    intro r hr k hk
    have hrH : r < cnegHm β ε N := (Finset.mem_Ico.1 hr).2
    set j := r * W - csampU0 β ε N with hj
    have hjH : j ≤ cnegHm β ε N * W := by
      have : r * W ≤ cnegHm β ε N * W := Nat.mul_le_mul_right _ hrH.le
      omega
    rw [cnegT_cnegW_eq, ← Matrix.vecMul_vecMul]
    have h1 := csep_norm_vecMul_le (k ᵥ* calgA β ^ j) (calgW (1 : Fld β) M₀ 0) hE0
      (hent 0 (Nat.zero_le _))
    have h2 := (hpowA j k).1
    have h3 : β ^ j ≤ N ^ (1 / csampNu β) * Q ^ 4 :=
      (pow_le_pow_right₀ hβ1.le hjH).trans (hHW N hNN₂)
    refine h1.trans ?_
    calc (dimP β : ℝ) * (CW * β ^ M₀) * ‖k ᵥ* calgA β ^ j‖
        ≤ (dimP β : ℝ) * (CW * (N * Q ^ 3)) * (C * (N ^ (1 / csampNu β) * Q ^ 4) *
            Q ^ csampF1 β) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hβM hCW.le) (Nat.cast_nonneg _)) (h2.trans ?_)
            (norm_nonneg _) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by linarith)) (hkbox hk)
            (norm_nonneg _) (by positivity)
      _ = B := by rw [hB]; ring
  have hstar : ∀ ℓ ∈ csepBox (dimP β) (csepBq β ε N),
      (‖ℓ ᵥ* calgW (1 : Fld β) M₀ (csampRstar β ε N)‖ : ℝ) ≤ B := by
    intro ℓ hℓ
    have h1 := csep_norm_vecMul_le ℓ (calgW (1 : Fld β) M₀ (csampRstar β ε N)) hE0
      (hent _ hRs)
    refine h1.trans ?_
    calc (dimP β : ℝ) * (CW * β ^ M₀) * ‖ℓ‖
        ≤ (dimP β : ℝ) * (CW * (N * Q ^ 3)) * (C * (N ^ (1 / csampNu β) * Q ^ 4) *
            Q ^ csampF1 β) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hβM hCW.le) (Nat.cast_nonneg _)) ((hkbox hℓ).trans ?_)
            (norm_nonneg _) (by positivity)
          have : 1 ≤ C * (N ^ (1 / csampNu β) * Q ^ 4) := one_le_mul_of_one_le_of_one_le hC1 hNQ1
          nlinarith
      _ = B := by rw [hB]; ring
  -- `2B ≤ N^{10A_1}`
  have hQe : ∀ n : ℕ, Q ^ n ≤ N ^ ((n : ℝ) * ε) := fun n => by
    calc Q ^ n ≤ (N ^ ε) ^ n := pow_le_pow_left₀ hQ0.le hQN n
      _ = N ^ ((n : ℝ) * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  have h2B : 2 * B ≤ N ^ (10 * csampA1 β) := by
    have hQ7 : Q ^ 3 * Q ^ 4 * Q ^ csampF1 β ≤ N := by
      have e : Q ^ 3 * Q ^ 4 * Q ^ csampF1 β = Q ^ (csampF1 β + 7) := by ring
      rw [e]
      refine (hQe _).trans ?_
      calc N ^ (((csampF1 β + 7 : ℕ) : ℝ) * ε) ≤ N ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
        _ = N := Real.rpow_one N
    have hB' : B ≤ (dimP β : ℝ) * CW * C * N ^ (2 + 1 / csampNu β) := by
      have e : B = (dimP β : ℝ) * CW * C * (N * N ^ (1 / csampNu β)) *
          (Q ^ 3 * Q ^ 4 * Q ^ csampF1 β) := by rw [hB]; ring
      rw [e]
      have e2 : N ^ (2 + 1 / csampNu β) = (N * N ^ (1 / csampNu β)) * N := by
        rw [Real.rpow_add hN0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      rw [e2]
      have : 0 ≤ (dimP β : ℝ) * CW * C * (N * N ^ (1 / csampNu β)) := by positivity
      calc (dimP β : ℝ) * CW * C * (N * N ^ (1 / csampNu β)) * (Q ^ 3 * Q ^ 4 * Q ^ csampF1 β)
          ≤ (dimP β : ℝ) * CW * C * (N * N ^ (1 / csampNu β)) * N :=
            mul_le_mul_of_nonneg_left hQ7 this
        _ = _ := by ring
    have e1' : 2 * (dimP β : ℝ) * CW * C * N ^ (2 + 1 / csampNu β) ≤
        N ^ (((10 * csampA1 β : ℕ) : ℝ)) := e1
    rw [Real.rpow_natCast] at e1'
    linarith
  -- the forms
  simp only [cnegTSlopeCand, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and] at hf
  rcases hf with ⟨⟨g, r, k⟩, ⟨hr, hk⟩, rfl⟩ | ⟨⟨g, r, k, ℓ⟩, ⟨hr, hk, hℓ⟩, rfl⟩
  · rw [Pi.single_apply]
    split_ifs
    · exact (hneg r hr k hk).trans (by linarith)
    · simp only [norm_zero]; positivity
  · rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
    have h1 := hneg r hr k hk
    have h2 := hstar ℓ hℓ
    split_ifs
    · exact (norm_add_le _ _).trans (by linarith)
    · rw [add_zero]; exact h1.trans (by linarith)
    · rw [zero_add]; exact h2.trans (by linarith)
    · simp only [add_zero, norm_zero]; positivity

/-- `H_- ≤ 2/(εν) + 4` for large `N`. -/
theorem cnegU4_Hm_le (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → (cnegHm β ε N : ℝ) ≤ 2 / (ε * csampNu β) + 4 := by
  obtain ⟨N₀, -, h⟩ := cloc_scale hP hε 1 le_rfl
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN1, -, -, -, -, -, -, hlo, hup⟩ := h N hN
  have hν := csep_nu_pos hP hd
  have hx0 : 0 ≤ Real.logb (csampQ β ε N) N / csampNu β :=
    div_nonneg (le_trans (by positivity) hlo) hν.le
  have h1 := Nat.ceil_lt_add_one hx0
  have h2 : Real.logb (csampQ β ε N) N / csampNu β ≤ 2 / (ε * csampNu β) := by
    rw [div_le_div_iff₀ hν (by positivity)]
    have := mul_le_mul_of_nonneg_right hup (le_of_lt (mul_pos hε hν))
    calc Real.logb (csampQ β ε N) N * (ε * csampNu β) ≤ 2 / ε * (ε * csampNu β) := this
      _ = 2 * csampNu β := by field_simp
  have e : (cnegHm β ε N : ℝ) =
      (⌈Real.logb (csampQ β ε N) N / csampNu β⌉₊ : ℝ) + 3 := by
    unfold cnegHm; push_cast; ring
  rw [e]; linarith

/-- Paper: the negative slope tests after c:pisot-separation, case (B). For small `ε`, large
`N` and every shape, at every scale where part 2 of `c:pisot-separation` (case (B)) holds: the
forms `cnegTSlopeForms` are nonzero with entries at most `N^{10A_1}`, there are at most
`4 ng H_- 9^d Q^{2dF_1}` of them, and `CNegSlopeTests` holds for every datum whose velocities
give every one of these forms a value at distance at least `Q^{−10dF_1}` from `ℤ`. -/
theorem cnegU4_slope_reduction (hP : IsPisot β) (hd : 2 ≤ dimP β) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      CNegSepTwoAtScale β ε N → ∀ sh : CSampLocalShape β,
        (∀ f ∈ cnegTSlopeForms sh ε N, f ≠ 0 ∧
          ∀ i, (‖f i‖ : ℝ) ≤ N ^ (10 * csampA1 β)) ∧
        ((cnegTSlopeForms sh ε N).card : ℝ) ≤
          4 * sh.ng * (cnegHm β ε N : ℝ) * 9 ^ dimP β *
            csampQ β ε N ^ (2 * dimP β * csampF1 β) ∧
        ∀ D : CSampLocalDatum sh,
          (∀ f ∈ cnegTSlopeForms sh ε N,
            csampQ β ε N ^ (-(10 * (dimP β : ℝ) * csampF1 β)) ≤
              distZ (csepFormVal f D.vel)) →
          CNegSlopeTests sh ε N D := by
  obtain ⟨ε₀, hε₀, hsep⟩ := csep_separation hP hd (1 : Fld β) one_ne_zero
  obtain ⟨-, -, -, -, -, -, -, -, -, hA1n, -⟩ := csep_exponents hP hd
  have hA1F := csep_A1_le_F1 (β := β)
  have hF : 200 * dimP β ≤ csampF1 β := by
    have e : 200 * dimP β * dimP β = 200 * (dimP β * dimP β) := by ring
    have : dimP β ≤ dimP β * dimP β := Nat.le_mul_of_pos_right _ (by omega)
    rw [e] at hA1n
    omega
  have hF2 : 2 ≤ csampF1 β := by omega
  have hη1 : csampEtaStar β ≤ 1 := by
    have := csep_d_etaStar_le hP hd
    have h0 := (csep_etaStar_pos hP hd).le
    have : (2 : ℝ) ≤ dimP β := by exact_mod_cast hd
    nlinarith
  have hF0 : (0 : ℝ) ≤ csampF1 β := Nat.cast_nonneg _
  refine ⟨min ε₀ (1 / ((csampF1 β : ℝ) + 7)), lt_min hε₀ (by positivity),
    fun ε hε hεle => ?_⟩
  have hεF : ε * ((csampF1 β : ℝ) + 7) ≤ 1 := by
    have := hεle.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨N₀, hN₀⟩ := hsep ε hε (hεle.trans (min_le_left _ _))
  obtain ⟨N₁, hN₁⟩ := cnegT_sep_part1 hP hd hε
  obtain ⟨N₂, hN₂⟩ := cnegU4_form_entry hP hd hε hεF
  refine ⟨max (max N₀ N₁) N₂, fun N hN h2 sh => ?_⟩
  have hsc := hN₀ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have h1 := hN₁ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hent := hN₂ N (le_trans (le_max_right _ _) hN) sh
  refine ⟨fun f hf => ⟨(Finset.mem_filter.1 hf).2, hent f (Finset.mem_filter.1 hf).1⟩, ?_,
    fun D hD => cnegT_slopeTests_of_forms hP sh h1 h2
      (fun ℓ hℓ hℓQ => hsc.1 _ (Or.inr (Or.inl rfl)) ℓ hℓ hℓQ) hsc.2.2.2.1 hF hF2 hη1 D hD⟩
  exact (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (cnegU4_card_cand hP sh ε N)

end GelfondSarnak.PisotNumeration
