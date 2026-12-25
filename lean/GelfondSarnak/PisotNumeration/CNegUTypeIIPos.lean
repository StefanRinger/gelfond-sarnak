import GelfondSarnak.PisotNumeration.CNegUTypeIIAux

/-!
# Case (B) sampling, Type II: the terminal label and the positive grid-bad error

Paper, Proposition `c:arithmetic-sampling`, case (B), Type II (`Λ = MY`, `N = Y^ζ`): the
terminal label `J_t` with `β^{(J_t+1)W} ≤ Λ^{s−δ} ≤ β^{(J_t+2)W}` (`cnegU4_JtII`), and the
averaged grid-bad error at the positive coordinates (`cnegU4_posPairs`): the bad `w = m y` are
counted by the cell count of case (P) on `[MY, 4MY)` (`csmp4_E_count`) and each `w` has at
most `C_ξ (4Λ)^ξ` representations (`csmp4_pairs_GB`, `csmp4_T2II`). These are the steps of
`csmp4_typeII` at one scale, with `c = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:arithmetic-sampling, Type II: the terminal label at the scale `Λ = MY`. -/
theorem cnegU4_JtII (hP : IsPisot β) {ε ζ Lstar Aexp δ Y Λ : ℝ} {s : ℕ} (hs1 : (1 : ℝ) ≤ s)
    (hY1 : 1 ≤ Y) (hYΛ : Y ≤ Λ) (hΛA : Λ ≤ Y ^ Aexp) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1 / 100)
    (hε1 : ε ≤ 1 / 100) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 800) (hLs0 : 0 < Lstar)
    (hsA : (s : ℝ) * Aexp ≤ Lstar * ζ) (hW1 : 1 ≤ csampW β ε (Y ^ ζ))
    (hWle : (csampW β ε (Y ^ ζ) : ℝ) ≤ ε * Real.logb β (Y ^ ζ))
    (hHWlt : (csampH β ε (Y ^ ζ) : ℝ) * csampW β ε (Y ^ ζ) <
      Real.logb β (Y ^ ζ) + csampW β ε (Y ^ ζ)) :
    ∃ Jt : ℕ, csampH β ε (Y ^ ζ) ≤ Jt ∧ Jt ≤ csampUpperCount β Lstar ε (Y ^ ζ) ∧
      β ^ ((Jt + 1) * csampW β ε (Y ^ ζ)) ≤ Λ ^ ((s : ℝ) - δ) ∧
      Λ ^ ((s : ℝ) - δ) ≤ β ^ ((Jt + 2) * csampW β ε (Y ^ ζ)) := by
  have hβ : 1 < β := hP.2.1
  have hY0 : 0 < Y := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hlogN : Real.logb β (Y ^ ζ) = ζ * Real.logb β Y := Real.logb_rpow_eq_mul_logb_of_pos hY0
  have hlogY0 : 0 ≤ Real.logb β Y := Real.logb_nonneg hβ hY1
  have hlogYΛ : Real.logb β Y ≤ Real.logb β Λ := Real.logb_le_logb_of_le hβ hY0 hYΛ
  have hlogΛA : Real.logb β Λ ≤ Aexp * Real.logb β Y := by
    have h1 := Real.logb_le_logb_of_le hβ hΛ0 hΛA
    rwa [Real.logb_rpow_eq_mul_logb_of_pos hY0] at h1
  have hHW : (((csampH β ε (Y ^ ζ) + 1) * csampW β ε (Y ^ ζ) : ℕ) : ℝ) ≤
      ((s : ℝ) - δ) * Real.logb β Λ := by
    have e1 : (((csampH β ε (Y ^ ζ) + 1) * csampW β ε (Y ^ ζ) : ℕ) : ℝ) =
        (csampH β ε (Y ^ ζ) : ℝ) * csampW β ε (Y ^ ζ) + csampW β ε (Y ^ ζ) := by
      push_cast; ring
    rw [e1]
    have h0 : (1 + 2 * ε) * ζ ≤ 2 * ζ := mul_le_mul_of_nonneg_right
      (by linarith only [hε1]) hζ0.le
    have h1 : ((1 + 2 * ε) * ζ) * Real.logb β Y ≤ ((s : ℝ) - δ) * Real.logb β Y :=
      mul_le_mul_of_nonneg_right (by linarith only [h0, hζ1, hδ1, hs1]) hlogY0
    have h2 : ((s : ℝ) - δ) * Real.logb β Y ≤ ((s : ℝ) - δ) * Real.logb β Λ :=
      mul_le_mul_of_nonneg_left hlogYΛ (by linarith only [hs1, hδ1])
    rw [hlogN] at hHWlt hWle
    linarith only [hHWlt, hWle, h1, h2]
  have hUW : ((s : ℝ) - δ) * Real.logb β Λ ≤
      ((csampUpperCount β Lstar ε (Y ^ ζ) * csampW β ε (Y ^ ζ) : ℕ) : ℝ) := by
    have hW0r : (0 : ℝ) < csampW β ε (Y ^ ζ) := by exact_mod_cast hW1
    have hU : Lstar * Real.logb (csampQ β ε (Y ^ ζ)) (Y ^ ζ) ≤
        (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) := Nat.le_ceil _
    rw [csmp3_logb_Q hP hW1, hlogN] at hU
    have e1 : ((csampUpperCount β Lstar ε (Y ^ ζ) * csampW β ε (Y ^ ζ) : ℕ) : ℝ) =
        (csampUpperCount β Lstar ε (Y ^ ζ) : ℝ) * csampW β ε (Y ^ ζ) := by push_cast; ring
    rw [e1]
    have h1 : Lstar * (ζ * Real.logb β Y / csampW β ε (Y ^ ζ)) * csampW β ε (Y ^ ζ) =
        Lstar * ζ * Real.logb β Y := by field_simp
    have h2 := mul_le_mul_of_nonneg_right hU hW0r.le
    have h3 : (s : ℝ) * Aexp * Real.logb β Y ≤ Lstar * ζ * Real.logb β Y :=
      mul_le_mul_of_nonneg_right hsA hlogY0
    have h4 : (s : ℝ) * Real.logb β Λ ≤ s * (Aexp * Real.logb β Y) :=
      mul_le_mul_of_nonneg_left hlogΛA (by linarith only [hs1])
    have h5 : δ * Real.logb β Λ ≥ 0 := mul_nonneg hδ0 (le_trans hlogY0 hlogYΛ)
    linarith only [h1, h2, h3, h4, h5]
  exact csmp4_Jt hβ hΛ0 hW1 hHW hUW

open Classical in
/-- Paper: c:arithmetic-sampling, Type II: the averaged grid-bad error at the positive
coordinates, at one scale `Λ = MY`, `N = Y^ζ`. -/
theorem cnegU4_posPairs (hP : IsPisot β) (sh : CSampLocalShape β) (a : ℕ → ℤ) (Bp : ℕ)
    (hBp : 0 < Bp) (has : 0 < a sh.s) (jj : Fin sh.nS → ℕ) (bsh : ℕ → ℕ) {c : ℝ}
    (hc : 0 < c) {ε ζ δ : ℝ} (Y : ℕ) (hζ0 : 0 < ζ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hR0 : 0 < ⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊)
    (hR16 : 16 ≤ ⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊)
    (hRle : (⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊ : ℝ) ≤ 2 * csampQ β ε ((Y : ℝ) ^ ζ) ^ 10)
    (cellBad : Set (Fin (dimP β) → Fin ⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊))
    {Cw' cw : ℝ} (hCw' : 0 ≤ Cw') (hcw : 0 ≤ cw)
    (hvol : volume (⋃ g ∈ cellBad, ctorCell ⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (Cw' * csampQ β ε ((Y : ℝ) ^ ζ) ^ (-cw)))
    {η κ L₀ cξ Cξ : ℝ} (hκ : 0 < κ) (hcξ : 0 < cξ) (hCξ : 0 < Cξ)
    (hcell : ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : Polynomial ℝ), V.natDegree ≤ sh.s →
      ∀ (c : ℝ) (B : ℕ),
      |(1 / c) / β ^ B * V.coeff sh.s| * Cξ * R ≤ (L : ℝ) ^ (-η) →
      (L : ℝ) ^ (η - sh.s) * (R : ℝ) ^ (dimP β - 1) ≤
        |(1 / c) / β ^ B * V.coeff sh.s| * cξ →
      (((Finset.range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B))) ∈ cellBad)).card
          : ℝ) ≤ 64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)))
    (Jt M : ℕ) (hM : 1 ≤ M) (hY : 1 ≤ Y) (hL₀ : L₀ ≤ (Y : ℝ))
    (hNHW : (Y : ℝ) ^ ζ ≤ β ^ (csampH β ε ((Y : ℝ) ^ ζ) * csampW β ε ((Y : ℝ) ^ ζ)))
    (hJt1 : β ^ ((Jt + 1) * csampW β ε ((Y : ℝ) ^ ζ)) ≤ ((M : ℝ) * Y) ^ ((sh.s : ℝ) - δ))
    (hQ1 : 1 ≤ csampQ β ε ((Y : ℝ) ^ ζ))
    (hQN : csampQ β ε ((Y : ℝ) ^ ζ) ≤ ((Y : ℝ) ^ ζ) ^ ε)
    (hNQ : ((Y : ℝ) ^ ζ) ^ ε ≤ β * csampQ β ε ((Y : ℝ) ^ ζ))
    {A : ℝ} (hAη : A * η = ζ / 4) (hη0 : 0 < η) (hη1 : η ≤ 1) (hηs : η ≤ sh.s)
    (hηδ : 2 * η + 10 * ε * (dimP β : ℝ) * ζ ≤ δ)
    (hYb1 : (16 * ((a sh.s : ℝ) / (Bp * c)) * Cξ) ^ (1 / η) ≤ Y)
    (hYb2 : (2 ^ dimP β / ((a sh.s : ℝ) / (Bp * c) * cξ)) ^ (1 / η) ≤ Y)
    {ξ Cdiv Ccnt : ℝ} (hξ0 : 0 < ξ) (hCdiv1 : 1 ≤ Cdiv)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ ξ)
    (hεκ : 10 * ε * (dimP β : ℝ) * ζ ≤ min κ 1 / 4)
    (hΛA : 4 * ((M : ℝ) * Y) ≤ (Y : ℝ) ^ A)
    (hξ1 : A * ξ ≤ ζ * ε * cw / 2) (hξ2 : A * ξ ≤ min κ 1 / 4)
    (hcnt : (clocUpperCount sh ε ((Y : ℝ) ^ ζ) : ℝ) ≤ Ccnt) :
    2 * (2 * (M : ℝ) * (∑ m ∈ Finset.Ico M (2 * M),
      (((Finset.Ico Y (2 * Y)).filter (fun y : ℕ =>
        csmp4GB sh a Bp jj bsh c ε ((Y : ℝ) ^ ζ) hR0 cellBad Jt ((m : ℝ) * y))).card : ℝ))) /
        Y ≤
      12 * (M : ℝ) ^ 2 * ((sh.nS : ℝ) * Ccnt * 64 ^ dimP β * Cw' * Cdiv *
        (β ^ cw + 2 ^ dimP β)) * ((Y : ℝ) ^ (-(ζ * ε * cw / 2)) + (Y : ℝ) ^ (-(min κ 1 / 2))) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) < Y := by linarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : 1 ≤ (Y : ℝ) ^ ζ := Real.one_le_rpow hY1 hζ0.le
  have hQ0 : 0 < csampQ β ε ((Y : ℝ) ^ ζ) := by linarith
  have hYΛ : (Y : ℝ) ≤ (M : ℝ) * Y := le_mul_of_one_le_left hY0.le hMr
  have hΛ1 : 1 ≤ (M : ℝ) * Y := le_trans hY1 hYΛ
  have hΛ0 : 0 < (M : ℝ) * Y := by linarith
  have hΛA' : (M : ℝ) * Y ≤ (Y : ℝ) ^ A := by linarith
  have hlc0 : 0 < (a sh.s : ℝ) / (Bp * c) := by
    have : (0 : ℝ) < a sh.s := by exact_mod_cast has
    have : (0 : ℝ) < Bp := by exact_mod_cast hBp
    positivity
  -- the used upper windows
  have hβB : ∀ kk : Fin (clocUpperCount sh ε ((Y : ℝ) ^ ζ)),
      csampH β ε ((Y : ℝ) ^ ζ) + 1 + (kk : ℕ) ≤ Jt →
      (Y : ℝ) ^ ζ * csampQ β ε ((Y : ℝ) ^ ζ) ^ 2 ≤
          β ^ (clocUpperB (β := β) ε ((Y : ℝ) ^ ζ) kk) ∧
        β ^ (clocUpperB (β := β) ε ((Y : ℝ) ^ ζ) kk) ≤ ((M : ℝ) * Y) ^ ((sh.s : ℝ) - δ) := by
    intro kk hkk
    have hB : clocUpperB (β := β) ε ((Y : ℝ) ^ ζ) kk =
        (csampH β ε ((Y : ℝ) ^ ζ) + 1 + kk + 1) * csampW β ε ((Y : ℝ) ^ ζ) := rfl
    constructor
    · have h1 : β ^ ((csampH β ε ((Y : ℝ) ^ ζ) + 2) * csampW β ε ((Y : ℝ) ^ ζ)) ≤
          β ^ (clocUpperB (β := β) ε ((Y : ℝ) ^ ζ) kk) :=
        pow_le_pow_right₀ hβ.le (by rw [hB]; apply Nat.mul_le_mul_right; omega)
      have h2 : β ^ ((csampH β ε ((Y : ℝ) ^ ζ) + 2) * csampW β ε ((Y : ℝ) ^ ζ)) =
          β ^ (csampH β ε ((Y : ℝ) ^ ζ) * csampW β ε ((Y : ℝ) ^ ζ)) *
            csampQ β ε ((Y : ℝ) ^ ζ) ^ 2 := by
        rw [csampQ, ← pow_mul, ← pow_add]; congr 1; ring
      have h3 : (Y : ℝ) ^ ζ * csampQ β ε ((Y : ℝ) ^ ζ) ^ 2 ≤
          β ^ (csampH β ε ((Y : ℝ) ^ ζ) * csampW β ε ((Y : ℝ) ^ ζ)) *
            csampQ β ε ((Y : ℝ) ^ ζ) ^ 2 :=
        mul_le_mul_of_nonneg_right hNHW (by positivity)
      linarith only [h1, h2, h3]
    · have h1 : β ^ (clocUpperB (β := β) ε ((Y : ℝ) ^ ζ) kk) ≤
          β ^ ((Jt + 1) * csampW β ε ((Y : ℝ) ^ ζ)) :=
        pow_le_pow_right₀ hβ.le (by rw [hB]; apply Nat.mul_le_mul_right; omega)
      exact h1.trans hJt1
  -- the Weyl range on the scale `Λ`
  have hNΛ : ((M : ℝ) * Y) ^ (2 * η) ≤ ((Y : ℝ) ^ ζ) ^ (1 / 2 : ℝ) := by
    have h1 : ((M : ℝ) * Y) ^ (2 * η) ≤ ((Y : ℝ) ^ A) ^ (2 * η) :=
      Real.rpow_le_rpow hΛ0.le hΛA' (by positivity)
    have h2 : ((Y : ℝ) ^ A) ^ (2 * η) = ((Y : ℝ) ^ ζ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hY0.le, ← Real.rpow_mul hY0.le]; congr 1; linarith
    linarith only [h1, h2]
  have hlow : ((M : ℝ) * Y) ^ (2 * η) * ((Y : ℝ) ^ ζ) ^ (10 * ε * (dimP β : ℝ)) ≤
      ((M : ℝ) * Y) ^ δ := by
    have h1 : ((Y : ℝ) ^ ζ) ^ (10 * ε * (dimP β : ℝ)) ≤
        ((M : ℝ) * Y) ^ (10 * ε * (dimP β : ℝ) * ζ) := by
      rw [← Real.rpow_mul hY0.le]
      rw [show ζ * (10 * ε * (dimP β : ℝ)) = 10 * ε * (dimP β : ℝ) * ζ by ring]
      exact Real.rpow_le_rpow hY0.le hYΛ (by positivity)
    calc ((M : ℝ) * Y) ^ (2 * η) * ((Y : ℝ) ^ ζ) ^ (10 * ε * (dimP β : ℝ))
        ≤ ((M : ℝ) * Y) ^ (2 * η) * ((M : ℝ) * Y) ^ (10 * ε * (dimP β : ℝ) * ζ) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hΛ0.le _)
      _ = ((M : ℝ) * Y) ^ (2 * η + 10 * ε * (dimP β : ℝ) * ζ) := (Real.rpow_add hΛ0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hΛ1 hηδ
  have hΛη : (Y : ℝ) ^ η ≤ ((M : ℝ) * Y) ^ η := Real.rpow_le_rpow hY0.le hYΛ hη0.le
  have hbig1 : 8 * (2 * ((a sh.s : ℝ) / (Bp * c))) * Cξ ≤ ((M : ℝ) * Y) ^ η := by
    have h := csmp4_le_rpow_of (mul_nonneg (mul_nonneg (by norm_num) hlc0.le) hCξ.le)
      hη0 hYb1
    have e : 8 * (2 * ((a sh.s : ℝ) / (Bp * c))) * Cξ = 16 * ((a sh.s : ℝ) / (Bp * c)) * Cξ := by
      ring
    rw [e]; exact h.trans hΛη
  have hbig2 : 1 ≤ (a sh.s : ℝ) / (Bp * c) / 2 ^ dimP β * cξ * ((M : ℝ) * Y) ^ η := by
    have h := csmp4_le_rpow_of (div_nonneg (by positivity) (mul_pos hlc0 hcξ).le) hη0 hYb2
    have hp : 0 < (a sh.s : ℝ) / (Bp * c) / 2 ^ dimP β * cξ :=
      mul_pos (div_pos hlc0 (by positivity)) hcξ
    calc (1 : ℝ) = (a sh.s : ℝ) / (Bp * c) / 2 ^ dimP β * cξ *
          (2 ^ dimP β / ((a sh.s : ℝ) / (Bp * c) * cξ)) := by field_simp
      _ ≤ (a sh.s : ℝ) / (Bp * c) / 2 ^ dimP β * cξ * ((M : ℝ) * Y) ^ η :=
          mul_le_mul_of_nonneg_left (h.trans hΛη) hp.le
  have hL₀' : L₀ ≤ ((3 * M * Y : ℕ) : ℝ) := by
    have : (Y : ℝ) ≤ ((3 * M * Y : ℕ) : ℝ) := by
      push_cast
      have h0 : 0 ≤ (M : ℝ) * Y := hΛ0.le
      have : (M : ℝ) * Y ≤ 3 * M * Y := by linarith only [h0]
      linarith only [this, hYΛ]
    linarith only [this, hL₀]
  -- the bad `w` and the products `m y`
  have hE := csmp4_E_count sh a Bp hBp has jj bsh c hc ε ((Y : ℝ) ^ ζ) hR0 hR16
    cellBad (mul_nonneg hCw' (Real.rpow_nonneg hQ0.le _)) hvol hcell hCξ hcξ Jt M Y
    hβB hΛ1 hN1 hQ1 hQN hε1 hRle hNΛ hlow hη0 hη1 hηs hbig1 hbig2 hL₀'
  have hpairs := csmp4_pairs_GB (fun w => csmp4GB sh a Bp jj bsh c ε ((Y : ℝ) ^ ζ) hR0
    cellBad Jt w) M Y hM hY hξ0 hCdiv
  have e4 : ((4 * M * Y : ℕ) : ℝ) = 4 * ((M : ℝ) * Y) := by push_cast; ring
  have e3 : ((3 * M * Y : ℕ) : ℝ) = 3 * ((M : ℝ) * Y) := by push_cast; ring
  rw [e4] at hpairs
  rw [e3] at hE
  have hT := csmp4_T2II (d := dimP β) (M := (M : ℝ)) (Y := (Y : ℝ)) (Λ := (M : ℝ) * Y)
    (Q := csampQ β ε ((Y : ℝ) ^ ζ)) (R := (⌈csampQ β ε ((Y : ℝ) ^ ζ) ^ (10 : ℕ)⌉₊ : ℝ))
    (cnt := ((clocUpperCount sh ε ((Y : ℝ) ^ ζ) : ℕ) : ℝ)) (Ccnt := Ccnt) (Cw := Cw')
    (cw := cw) (κ := κ) (ε := ε) (ζ := ζ) (nS := (sh.nS : ℝ)) (bβ := β ^ cw) (ξ := ξ)
    (Cdiv := Cdiv) (A := A) hY1 hMr rfl hQ1 hcw (Real.rpow_nonneg hβ0.le cw)
    (csmp4_Qneg hY1 rfl hζ0.le hε.le hQ0 hNQ hβ0 hcw) (Nat.cast_nonneg _)
    (csmp4_Rpow (Nat.cast_nonneg _) hRle hQ0.le hQN hY0.le rfl) hκ hεκ hξ0.le hΛA hξ1 hξ2
    (Nat.cast_nonneg _) hcnt (Nat.cast_nonneg _) hCw' (by linarith only [hCdiv1]) hpairs hE
  refine hT.trans (le_of_eq ?_)
  ring

end GelfondSarnak.PisotNumeration
