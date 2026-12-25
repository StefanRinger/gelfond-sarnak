import GelfondSarnak.PisotNumeration.CXFnbSepScale
import GelfondSarnak.PisotNumeration.CNegUSlope

/-!
# The slope-test forms of the negative retained window

Paper, proof of Lemma `c:negative-window`, "Arithmetic root and slope tests": as in case (P),
the slope tests `CXFnwSlopeTests` are `‖∑_i R_i(v_i)‖ ≥ Q^{−10dF_1}` for finitely many integral
forms. The eight families of candidates (`cxfnbF1`, …, `cxfnbF8`) are

* (a) `N_β^{M₀−b₀} k'` (central rows); (b) `k w_{rW+u_0}`; (b') `k w_{-(rW−u_0)}`;
* (c) `k w_{R_-}` and `k w_{R_{*,-}}` of the distinguished group;
* (d) `k w_{rW+u_0} + ℓ w_{R_{*,-}}` (opposite side); (e) `k w_{-(rW−u_0)} + ℓ w_{R_{*,-}}`
  (same side); (f) `N_β^{M₀−b₀} k' + ℓ w_{R_{*,-}}` (central).

`cxfnbForms` are the nonzero candidates. We bound their number by
`(4H + 4H_- + 10) 9^d Q^{2dF_1}` (`cxfnb_card_cand`) and their entries by `2N^{10A_1}`
(`cxfnb_form_entry`), and show that the slope tests follow from the forms
(`cxfnb_slopeTests_of_forms`), using `c:pisot-separation` (positive side), the negative rows
(`cnegT_sep_part1`, `cxfnw_rows_ne_zero`), the opposite-side rows (`CXFnwSepOppAtScale`) and the
new same-side and central rows (`cxfnb_same_holds`, `cxfnb_cent_holds`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

section Forms

variable (sh : CSampLocalShape β) (ε N : ℝ)

/-- (a) The central rows. -/
def cxfnbF1 : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  ((Finset.univ ×ˢ csepBox (dimP β - 1) (csepBq β ε N)).image
    fun p : Fin sh.ng × (Fin (dimP β - 1) → ℤ) =>
      (Pi.single p.1 (((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) • p.2) :
        Fin sh.ng → Fin (dimP β - 1) → ℤ))

/-- (b) The rows of the positive discarded windows. -/
def cxfnbF2 : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  ((Finset.univ ×ˢ (Finset.range (csampH β ε N + 1) ×ˢ csepBox (dimP β) (csepBq β ε N))).image
    fun p : Fin sh.ng × (ℕ × (Fin (dimP β) → ℤ)) =>
      (Pi.single p.1 (p.2.2 ᵥ* calgW (1 : Fld β) (csampM0 β ε N)
        (p.2.1 * csampW β ε N + csampU0 β ε N)) : Fin sh.ng → Fin (dimP β - 1) → ℤ))

/-- (b') The rows of the negative discarded windows. -/
def cxfnbF3 : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  ((Finset.univ ×ˢ (cnegNegSet β ε N ×ˢ csepBox (dimP β) (csepBq β ε N))).image
    fun p : Fin sh.ng × (ℕ × (Fin (dimP β) → ℤ)) =>
      (Pi.single p.1 (p.2.2 ᵥ* cnegW β (csampM0 β ε N)
        (p.2.1 * csampW β ε N - csampU0 β ε N)) : Fin sh.ng → Fin (dimP β - 1) → ℤ))

/-- (c) The rows at the top level `R_-`. -/
def cxfnbF4 : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  (csepBox (dimP β) (csepBq β ε N)).image fun k : Fin (dimP β) → ℤ =>
    (Pi.single sh.g₀ (k ᵥ* cnegW β (csampM0 β ε N) (cxfnwTop β ε N)) :
      Fin sh.ng → Fin (dimP β - 1) → ℤ)

/-- (c) The rows at the target level `R_{*,-}`. -/
def cxfnbF5 : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  (csepBox (dimP β) (csepBq β ε N)).image fun k : Fin (dimP β) → ℤ =>
    (Pi.single sh.g₀ (k ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N)) :
      Fin sh.ng → Fin (dimP β - 1) → ℤ)

/-- (d) The opposite-side mixed rows. -/
def cxfnbF6 : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  ((Finset.univ ×ˢ (Finset.range (csampH β ε N + 1) ×ˢ
      (csepBox (dimP β) (csepBq β ε N) ×ˢ csepBox (dimP β) (csepBq β ε N)))).image
    fun p : Fin sh.ng × (ℕ × ((Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ))) =>
      (Pi.single p.1 (p.2.2.1 ᵥ* calgW (1 : Fld β) (csampM0 β ε N)
          (p.2.1 * csampW β ε N + csampU0 β ε N)) +
        Pi.single sh.g₀ (p.2.2.2 ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N)) :
        Fin sh.ng → Fin (dimP β - 1) → ℤ))

/-- (e) The same-side mixed rows. -/
def cxfnbF7 : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  ((Finset.univ ×ˢ (cnegNegSet β ε N ×ˢ
      (csepBox (dimP β) (csepBq β ε N) ×ˢ csepBox (dimP β) (csepBq β ε N)))).image
    fun p : Fin sh.ng × (ℕ × ((Fin (dimP β) → ℤ) × (Fin (dimP β) → ℤ))) =>
      (Pi.single p.1 (p.2.2.1 ᵥ* cnegW β (csampM0 β ε N)
          (p.2.1 * csampW β ε N - csampU0 β ε N)) +
        Pi.single sh.g₀ (p.2.2.2 ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N)) :
        Fin sh.ng → Fin (dimP β - 1) → ℤ))

/-- (f) The central mixed rows. -/
def cxfnbF8 : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  ((Finset.univ ×ˢ (csepBox (dimP β - 1) (csepBq β ε N) ×ˢ
      csepBox (dimP β) (csepBq β ε N))).image
    fun p : Fin sh.ng × ((Fin (dimP β - 1) → ℤ) × (Fin (dimP β) → ℤ)) =>
      (Pi.single p.1 (((calgNβ β : ℤ) ^ (csampM0 β ε N - csampB0 β ε N)) • p.2.1) +
        Pi.single sh.g₀ (p.2.2 ᵥ* cnegW β (csampM0 β ε N) (cxfnwStar β ε N)) :
        Fin sh.ng → Fin (dimP β - 1) → ℤ))

/-- The candidate forms of the slope tests with the negative target. -/
def cxfnbCand : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  cxfnbF1 sh ε N ∪ cxfnbF2 sh ε N ∪ cxfnbF3 sh ε N ∪ cxfnbF4 sh ε N ∪ cxfnbF5 sh ε N ∪
    cxfnbF6 sh ε N ∪ cxfnbF7 sh ε N ∪ cxfnbF8 sh ε N

/-- The nonzero slope-test forms with the negative target. -/
def cxfnbForms : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ) :=
  (cxfnbCand sh ε N).filter (· ≠ 0)

end Forms

/-- The number of candidate forms is at most `(4H + 4H_- + 10) 9^d Q^{2dF_1}`. -/
theorem cxfnb_card_cand (hP : IsPisot β) (sh : CSampLocalShape β) (ε N : ℝ) :
    ((cxfnbCand sh ε N).card : ℝ) ≤
      (4 * (csampH β ε N : ℝ) + 4 * (cnegHm β ε N : ℝ) + 10) * 9 ^ dimP β *
        csampQ β ε N ^ (2 * dimP β * csampF1 β) := by
  have hQ1 : 1 ≤ csampQ β ε N := one_le_pow₀ hP.2.1.le
  set x := csampQ β ε N ^ csampF1 β with hx
  have hx1 : 1 ≤ x := one_le_pow₀ hQ1
  set Y := 3 * x with hY
  have hY1 : 1 ≤ Y := by linarith
  set X := ((csepBox (dimP β) (csepBq β ε N)).card : ℝ) with hX
  set X' := ((csepBox (dimP β - 1) (csepBq β ε N)).card : ℝ) with hX'
  have hXb : X ≤ Y ^ dimP β := csep_card_box _ hx1
  have hX'b : X' ≤ Y ^ dimP β :=
    (csep_card_box _ hx1).trans (pow_le_pow_right₀ hY1 (Nat.sub_le _ _))
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hX'0 : 0 ≤ X' := Nat.cast_nonneg _
  set Z := Y ^ (2 * dimP β) with hZ
  have hYZ : Y ^ dimP β ≤ Z := pow_le_pow_right₀ hY1 (by omega)
  have hYY : Y ^ dimP β * Y ^ dimP β = Z := by rw [hZ, ← pow_add, two_mul]
  have hYd0 : 0 ≤ Y ^ dimP β := by positivity
  have hXX : X * X ≤ Z := hYY ▸ mul_le_mul hXb hXb hX0 hYd0
  have hX'X : X' * X ≤ Z := hYY ▸ mul_le_mul hX'b hXb hX0 hYd0
  set H : ℝ := (csampH β ε N : ℝ) with hH
  set Hm : ℝ := ((cnegNegSet β ε N).card : ℝ) with hHm
  have hHm' : Hm ≤ (cnegHm β ε N : ℝ) := by
    rw [hHm, cnegNegSet, Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
  have hng : (sh.ng : ℝ) ≤ 2 := by rcases sh.ng_mem with h | h <;> rw [h] <;> norm_num
  have hng0 : (0 : ℝ) ≤ sh.ng := Nat.cast_nonneg _
  have hH0 : 0 ≤ H := Nat.cast_nonneg _
  have hHm0 : 0 ≤ Hm := Nat.cast_nonneg _
  have hU : ∀ s t : Finset (Fin sh.ng → Fin (dimP β - 1) → ℤ),
      ((s ∪ t).card : ℝ) ≤ s.card + t.card := fun s t => by
    exact_mod_cast Finset.card_union_le s t
  have c1 : ((cxfnbF1 sh ε N).card : ℝ) ≤ sh.ng * X' := by
    refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; push_cast; rfl
  have c2 : ((cxfnbF2 sh ε N).card : ℝ) ≤ sh.ng * ((H + 1) * X) := by
    refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Finset.card_range]; push_cast; rfl
  have c3 : ((cxfnbF3 sh ε N).card : ℝ) ≤ sh.ng * (Hm * X) := by
    refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  have c4 : ((cxfnbF4 sh ε N).card : ℝ) ≤ X := Nat.cast_le.2 Finset.card_image_le
  have c5 : ((cxfnbF5 sh ε N).card : ℝ) ≤ X := Nat.cast_le.2 Finset.card_image_le
  have c6 : ((cxfnbF6 sh ε N).card : ℝ) ≤ sh.ng * ((H + 1) * (X * X)) := by
    refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, Finset.card_range]; push_cast; rfl
  have c7 : ((cxfnbF7 sh ε N).card : ℝ) ≤ sh.ng * (Hm * (X * X)) := by
    refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
      Fintype.card_fin]; push_cast; rfl
  have c8 : ((cxfnbF8 sh ε N).card : ℝ) ≤ sh.ng * (X' * X) := by
    refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  have hcard : ((cxfnbCand sh ε N).card : ℝ) ≤
      sh.ng * X' + sh.ng * ((H + 1) * X) + sh.ng * (Hm * X) + X + X +
        sh.ng * ((H + 1) * (X * X)) + sh.ng * (Hm * (X * X)) + sh.ng * (X' * X) := by
    unfold cxfnbCand
    refine (hU _ _).trans (add_le_add ?_ c8)
    refine (hU _ _).trans (add_le_add ?_ c7)
    refine (hU _ _).trans (add_le_add ?_ c6)
    refine (hU _ _).trans (add_le_add ?_ c5)
    refine (hU _ _).trans (add_le_add ?_ c4)
    refine (hU _ _).trans (add_le_add ?_ c3)
    exact (hU _ _).trans (add_le_add c1 c2)
  refine hcard.trans ?_
  have hZp : Z = 9 ^ dimP β * csampQ β ε N ^ (2 * dimP β * csampF1 β) := by
    rw [hZ, hY, mul_pow, hx, ← pow_mul, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num]
    ring_nf
  have hR : (4 * H + 4 * (cnegHm β ε N : ℝ) + 10) * 9 ^ dimP β *
      csampQ β ε N ^ (2 * dimP β * csampF1 β) = (4 * H + 4 * (cnegHm β ε N : ℝ) + 10) * Z := by
    rw [hZp]; ring
  rw [hR]
  have hZ0 : 0 ≤ Z := le_trans hYd0 hYZ
  have e1 : sh.ng * X' ≤ 2 * Z := mul_le_mul hng (hX'b.trans hYZ) hX'0 (by norm_num)

  have hH1 : 0 ≤ H + 1 := by linarith
  have hHmc : (0 : ℝ) ≤ (cnegHm β ε N : ℝ) := Nat.cast_nonneg _
  have e2 : sh.ng * ((H + 1) * X) ≤ 2 * ((H + 1) * Z) :=
    mul_le_mul hng (mul_le_mul_of_nonneg_left (hXb.trans hYZ) hH1) (mul_nonneg hH1 hX0)
      (by norm_num)
  have e3 : sh.ng * (Hm * X) ≤ 2 * ((cnegHm β ε N : ℝ) * Z) :=
    mul_le_mul hng (mul_le_mul hHm' (hXb.trans hYZ) hX0 hHmc) (mul_nonneg hHm0 hX0)
      (by norm_num)
  have e4 : X ≤ Z := hXb.trans hYZ
  have hXX0 : 0 ≤ X * X := mul_nonneg hX0 hX0
  have e6 : sh.ng * ((H + 1) * (X * X)) ≤ 2 * ((H + 1) * Z) :=
    mul_le_mul hng (mul_le_mul_of_nonneg_left hXX hH1) (mul_nonneg hH1 hXX0) (by norm_num)
  have e7 : sh.ng * (Hm * (X * X)) ≤ 2 * ((cnegHm β ε N : ℝ) * Z) :=
    mul_le_mul hng (mul_le_mul hHm' hXX hXX0 hHmc) (mul_nonneg hHm0 hXX0) (by norm_num)
  have e8 : sh.ng * (X' * X) ≤ 2 * Z := mul_le_mul hng hX'X (mul_nonneg hX'0 hX0) (by norm_num)
  linarith

/-- The rows `k w_{-j}`, `j ≤ H_- W`, `|k| ≤ Q^{F_1}`, have size at most `N^{10A_1}`. -/
theorem cxfnb_cnegW_entry (hP : IsPisot β) (hd : 2 ≤ dimP β) {ε : ℝ} (hε : 0 < ε)
    (hεF : ε * ((csampF1 β : ℝ) + 7) ≤ 1) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ j : ℕ, j ≤ cnegHm β ε N * csampW β ε N →
      ∀ k : Fin (dimP β) → ℤ, (‖k‖ : ℝ) ≤ csampQ β ε N ^ csampF1 β →
        (‖k ᵥ* cnegW β (csampM0 β ε N) j‖ : ℝ) ≤ N ^ (10 * csampA1 β) := by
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
    (csamp_ev_mul_le ((dimP β : ℝ) * CW * C) hpq)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN j hjH k hk => ?_⟩
  obtain ⟨hNm, e1⟩ := hN₀ N hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hNm
  have hNN₂ : N₂ ≤ N := le_trans (le_max_right _ _) hNm
  have hN1 : 1 ≤ N := le_trans hN₁1 hNN₁
  have hN0 : 0 < N := by linarith
  obtain ⟨-, -, -, -, -, hQ1, hQN, hM0⟩ := hpow N hNN₁
  set Q := csampQ β ε N with hQ
  set M₀ := csampM0 β ε N with hM₀
  have hQ0 : 0 < Q := by linarith
  have hent : ∀ m n, |(calgW (1 : Fld β) M₀ 0 m n : ℝ)| ≤ CW * β ^ M₀ := by
    intro m n
    refine le_trans ?_ (hWb M₀ 0 (Nat.zero_le _) m)
    exact Finset.single_le_sum (f := fun n => |(calgW (1 : Fld β) M₀ 0 m n : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ n)
  have hE0 : 0 ≤ CW * β ^ M₀ := by positivity
  rw [cnegT_cnegW_eq, ← Matrix.vecMul_vecMul]
  have h1 := csep_norm_vecMul_le (k ᵥ* calgA β ^ j) (calgW (1 : Fld β) M₀ 0) hE0 hent
  have h2 := (hpowA j k).1
  have h3 : β ^ j ≤ N ^ (1 / csampNu β) * Q ^ 4 :=
    (pow_le_pow_right₀ hβ1.le hjH).trans (hHW N hNN₂)
  have hQe : ∀ n : ℕ, Q ^ n ≤ N ^ ((n : ℝ) * ε) := fun n => by
    calc Q ^ n ≤ (N ^ ε) ^ n := pow_le_pow_left₀ hQ0.le hQN n
      _ = N ^ ((n : ℝ) * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  have hQ7 : Q ^ 3 * Q ^ 4 * Q ^ csampF1 β ≤ N := by
    have e : Q ^ 3 * Q ^ 4 * Q ^ csampF1 β = Q ^ (csampF1 β + 7) := by ring
    rw [e]
    refine (hQe _).trans ?_
    calc N ^ (((csampF1 β + 7 : ℕ) : ℝ) * ε) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
      _ = N := Real.rpow_one N
  have e1' : (dimP β : ℝ) * CW * C * N ^ (2 + 1 / csampNu β) ≤
      N ^ (((10 * csampA1 β : ℕ) : ℝ)) := e1
  rw [Real.rpow_natCast] at e1'
  have e2 : N ^ (2 + 1 / csampNu β) = (N * N ^ (1 / csampNu β)) * N := by
    rw [Real.rpow_add hN0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  refine h1.trans ?_
  calc (dimP β : ℝ) * (CW * β ^ M₀) * ‖k ᵥ* calgA β ^ j‖
      ≤ (dimP β : ℝ) * (CW * (N * Q ^ 3)) * (C * (N ^ (1 / csampNu β) * Q ^ 4) *
          Q ^ csampF1 β) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hM0 hCW.le) (Nat.cast_nonneg _)) (h2.trans ?_)
          (norm_nonneg _) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by linarith)) hk
          (norm_nonneg _) (by positivity)
    _ = (dimP β : ℝ) * CW * C * (N * N ^ (1 / csampNu β)) * (Q ^ 3 * Q ^ 4 * Q ^ csampF1 β) := by
        ring
    _ ≤ (dimP β : ℝ) * CW * C * (N * N ^ (1 / csampNu β)) * N :=
        mul_le_mul_of_nonneg_left hQ7 (by positivity)
    _ = (dimP β : ℝ) * CW * C * N ^ (2 + 1 / csampNu β) := by rw [e2]; ring
    _ ≤ N ^ (10 * csampA1 β) := e1'

end GelfondSarnak.PisotNumeration
