import GelfondSarnak.PisotNumeration.CSmp4Par
import GelfondSarnak.PisotNumeration.CSmp4Asym
import GelfondSarnak.PisotNumeration.CSmp4BoxI

/-!
# The Type I local representations

Paper, Proposition `c:arithmetic-sampling`, Type I: for `m₁ ≤ X^{2b}` and every interval
`J ⊆ [Y, 2Y)`, `Y = X/m₁`, the normalized sum of `f(m₁ y)` over `J` admits the local
representation with `N = Y^{ζ_1}` and error `≪ Y^{−c}`.

The interval is cut to a box `[A, A+L)`, `L ≤ Y`, plus at most one point; short boxes use the
empty data measure. On a long box, `csmp4_typeI_box` gives the four tests and the translation
error, and `csmp4_rep_boxJ` the representation with the grid-bad and terminal-change errors,
estimated by `csmp4_cell_count` (Fejér + Weyl, coefficient conditions from `csmp4_weylI`) and
`csmp4_termchange_card` (`csmp4_T3`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem csmp4_K0_facts (hP : IsPisot β) (hd : 2 ≤ dimP β) (s : ℕ) :
    0 < csmp3Zeta1 β s ∧ csmp3Zeta1 β s * ((csmp3K0 β s : ℝ) + 5) ≤ csmp3Tau s ∧
      csmp3Zeta1 β s * (csmp3K0 β s : ℝ) ^ 11 ≤ csmp3Tau s ∧ (2 : ℝ) ≤ csmp3K0 β s := by
  obtain ⟨hz, hzK⟩ := csmp3_zeta_chain hP hd s (le_refl (csmp3Zeta1 β s))
  obtain ⟨-, -, hK⟩ := csmp3_chain_AK hP hd s
  have hK2 : 2 ≤ csmp3K0 β s := csmp4_two_le_K hK
  have hK2' : (2 : ℝ) ≤ csmp3K0 β s := by exact_mod_cast hK2
  refine ⟨hz, le_trans (mul_le_mul_of_nonneg_left ?_ hz.le) hzK, hzK, hK2'⟩
  have h10 : (2 : ℝ) ^ 10 ≤ (csmp3K0 β s : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hK2' 10
  have : (csmp3K0 β s : ℝ) ^ 11 = (csmp3K0 β s : ℝ) * (csmp3K0 β s : ℝ) ^ 10 := by ring
  rw [this]
  nlinarith

open Classical in
/-- Paper: c:arithmetic-sampling, Type I: the grid-bad points of a box, via the cell count
with the coefficient conditions of `csmp4_weylI`. -/
theorem csmp4_gridI {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (c : Fld β)
    (hc : 0 < (c : ℝ)) {ε N Y X ζ m κ L₀ cξ Cξ Cw' cw : ℝ} {R : ℕ} (hR0 : 0 < R)
    (hR16 : 16 ≤ R) (cellBad : Set (Fin (dimP β) → Fin R)) (hCw' : 0 ≤ Cw')
    (hvol : volume (⋃ g ∈ cellBad, ctorCell R g) ≤
      ENNReal.ofReal (Cw' * csampQ β ε N ^ (-cw)))
    (hcell : ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : Polynomial ℝ), V.natDegree ≤ sh.s →
      ∀ (c : ℝ) (B : ℕ),
      |(1 / c) / β ^ B * V.coeff sh.s| * Cξ * R ≤ (L : ℝ) ^ (-(ζ / 4)) →
      (L : ℝ) ^ (ζ / 4 - sh.s) * (R : ℝ) ^ (dimP β - 1) ≤
        |(1 / c) / β ^ B * V.coeff sh.s| * cξ →
      (((Finset.range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B))) ∈ cellBad)).card
          : ℝ) ≤ 64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)))
    (hCξ : 0 < Cξ) (hcξ : 0 < cξ) (Jt : ℕ) (A₀ : ℤ) (L : ℕ)
    (hm : ∀ i, (pp.mm i : ℝ) = m) (hm1 : 1 ≤ m) (hY1 : 1 ≤ Y) (hN : N = Y ^ ζ) (hζ : 0 < ζ)
    (hζ1 : ζ ≤ 1 / 100) (hX : X = m * Y) (hms : m ^ sh.s ≤ N ^ (1 / 1000 : ℝ))
    (hQ1 : 1 ≤ csampQ β ε N) (hQ : csampQ β ε N ≤ N ^ ε) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hexp : ζ / 2 + 10 * ε * (dimP β : ℝ) * ζ ≤ 1 / 100)
    (hR : (R : ℝ) ≤ 2 * csampQ β ε N ^ 10)
    (hβB : ∀ k : Fin (clocUpperCount sh ε N), csampH β ε N + 1 + (k : ℕ) ≤ Jt →
      N * csampQ β ε N ^ 2 ≤ β ^ (clocUpperB (β := β) ε N k) ∧
        β ^ (clocUpperB (β := β) ε N k) ≤ X ^ ((sh.s : ℝ) - 1 / 100))
    (hL₀ : L₀ ≤ ((⌊Y⌋₊ + 1 : ℕ) : ℝ)) (hLL : L ≤ ⌊Y⌋₊ + 1)
    (hbig1 : 8 * (2 * ((pp.a sh.s : ℝ) / (pp.Bp * (c : ℝ)))) * Cξ ≤ Y ^ (ζ / 4))
    (hbig2 : 1 ≤ (pp.a sh.s : ℝ) / (pp.Bp * (c : ℝ)) / 2 ^ dimP β * cξ * Y ^ (ζ / 4))
    (has : 0 < pp.a sh.s) :
    (((Finset.range L).filter (fun n : ℕ => csmp4GridBad pp c ε N hR0 cellBad Jt (A₀ + n))).card
      : ℝ) ≤ sh.ng * sh.nS * clocUpperCount sh ε N *
        (64 ^ dimP β * (Cw' * csampQ β ε N ^ (-cw)) *
          (((⌊Y⌋₊ + 1 : ℕ) : ℝ) + (R : ℝ) ^ dimP β * ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ^ (1 - κ))) := by
  set Q := csampQ β ε N with hQdef
  set Lc : ℕ := ⌊Y⌋₊ + 1 with hLc
  have hY0 : 0 < Y := by linarith
  have hLcY : Y ≤ (Lc : ℝ) := by
    rw [hLc]; push_cast; exact (Nat.lt_floor_add_one Y).le
  have hLcY2 : (Lc : ℝ) ≤ 8 * Y := by
    rw [hLc]; push_cast; linarith [Nat.floor_le hY0.le]
  have hQ0 : 0 < Q := by linarith
  have hVb0 : 0 ≤ Cw' * Q ^ (-cw) := mul_nonneg hCw' (Real.rpow_nonneg hQ0.le _)
  have hBnd0 : 0 ≤ 64 ^ dimP β * (Cw' * Q ^ (-cw)) *
      ((Lc : ℝ) + (R : ℝ) ^ dimP β * (Lc : ℝ) ^ (1 - κ)) := by
    have : 0 ≤ (Lc : ℝ) ^ (1 - κ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  have hBp0 : (0 : ℝ) < pp.Bp := by exact_mod_cast Nat.pos_of_ne_zero pp.Bp_pos
  have has' : (0 : ℝ) < pp.a sh.s := by exact_mod_cast has
  set lc0 : ℝ := (pp.a sh.s : ℝ) / (pp.Bp * (c : ℝ)) with hlc0
  have hlc0p : 0 < lc0 := div_pos has' (mul_pos hBp0 hc)
  refine csmp4_gridbad_card pp c ε N hR0 cellBad Jt A₀ L hBnd0 fun i j k hk => ?_
  obtain ⟨hVe, hVd, hVc⟩ := csmp4V_poly pp i j
  set V := csmp2PolyX sh.s pp.a pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) 0 with hV
  set B := clocUpperB (β := β) ε N k with hB
  obtain ⟨hB1, hB2⟩ := hβB k hk
  have hN0 : 0 < N := by rw [hN]; exact Real.rpow_pos_of_pos hY0 _
  have hβB0 : 0 < β ^ B := lt_of_lt_of_le (mul_pos hN0 (pow_pos hQ0 2)) hB1
  have hm0 : 0 < m := by linarith
  have hApos : 0 < (1 / (c : ℝ)) / β ^ B * ((pp.a sh.s : ℝ) / pp.Bp * m ^ sh.s) :=
    mul_pos (div_pos (one_div_pos.mpr hc) hβB0) (mul_pos (div_pos has' hBp0) (pow_pos hm0 _))
  have hA : |(1 / (c : ℝ)) / β ^ B * V.coeff sh.s| = lc0 * m ^ sh.s / β ^ B := by
    rw [hVc, hm i, abs_of_pos hApos, hlc0]
    field_simp
  obtain ⟨hup, hlow⟩ := csmp4_weylI (d := dimP β) hY1 hN hζ hX hm1 hms hQ1 hQ hε hε1
    (by norm_num : (0 : ℝ) < 1 / 100)
    (by have : (1 : ℝ) ≤ sh.s := by exact_mod_cast sh.s_pos
        linarith) hexp (Nat.cast_nonneg R) hR hB1 hB2 hlc0p
  obtain ⟨hc1, hc2⟩ := csmp4_weyl_ok (d := dimP β) hY1 hLcY hLcY2 (by positivity : 0 < ζ / 4)
    (by linarith) (by have : (1 : ℝ) ≤ sh.s := by exact_mod_cast sh.s_pos
                      linarith) (Nat.cast_nonneg R)
    (div_nonneg (mul_nonneg hlc0p.le (pow_nonneg hm0.le _)) hβB0.le) hCξ hcξ hup hlow
    hbig1 hbig2
  have hcount := hcell R hR0 hR16 cellBad _ hVb0 hvol Lc hL₀ A₀ V hVd.le (c : ℝ) B
    (by rw [hA]; exact hc1) (by rw [hA]; exact hc2)
  refine le_trans ?_ hcount
  have hsub : (Finset.range L).filter (fun n : ℕ => csmp4GridIdx R hR0 (physPoint β
        (-((csmp4V pp i j ((A₀ + (n : ℤ) : ℤ) : ℝ) / (c : ℝ)) / β ^ B))) ∈ cellBad) ⊆
      (Finset.range Lc).filter (fun n : ℕ => csmp4GridIdx R hR0
        (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / (c : ℝ)) / β ^ B))) ∈ cellBad) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨by omega, ?_⟩
    rw [hVe]; exact hn.2
  exact_mod_cast Finset.card_le_card hsub

/-- The Type I polynomial data: `R(x) = ∑ a_l x^l / B_p` from `P`, copies `ccharEnum S`,
shifts `b`, one group with multiplier `m₁`. -/
def csmp4PPI (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (jstar : Fin S.card) (υ Lstar : ℝ) (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar) (b : ℕ → ℕ) (m₁ : ℕ) (hm : 1 ≤ m₁) (Dst : ℕ)
    (hDst : 1 ≤ Dst) :
    CSmp2Poly (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL)
    where
  a := csmp4A P
  Bp := csmp4Bp P
  Bp_pos := (csmp4Bp_pos P).ne'
  lead_ne := (csmp4_A_pos hlead).ne'
  jj := ccharEnum S
  bsh := b
  mm := fun _ => (m₁ : ℤ)
  mm_ne := fun _ => by exact_mod_cast (show m₁ ≠ 0 by omega)
  Dst := Dst
  Dst_pos := hDst

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper: c:arithmetic-sampling, Type I: one long box represented on `J`. -/
theorem csmp4_typeI_long (hP : IsPisot β) (hcode : CTorCodeStatement β) (c : Fld β)
    (hc : 0 < (c : ℝ)) (P : Polynomial ℚ) (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (S : Finset ℕ) (k : ℕ) {υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 + 1 / csampNu β < Lstar) (jstar : Fin S.card)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k) (m₁ : ℕ)
    (hm₁ : 1 ≤ m₁) {ε X Y N : ℝ} (hN : N = Y ^ csmp3Zeta1 β P.natDegree) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hXY : X = m₁ * Y)
    (hY1 : 1 ≤ Y) (hXY2 : X ≤ Y ^ 2)
    (J : Finset ℕ) (Anat L : ℕ) (hAY : Y ≤ Anat) (hLY : (L : ℝ) ≤ Y)
    (hAL : (Anat : ℝ) + L ≤ 2 * Y + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (hDst1 : 1 ≤ csmp4Bp P * (calgL0 c * calgNβ β ^
      csampM0 β ε (N)))
    (bad : Finset ℤ) {Cbox : ℝ}
    (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum (Anat : ℤ) L F - (Y : ℂ)⁻¹ *
          ∑ n ∈ (Finset.range L).filter (fun n : ℕ => (Anat : ℤ) + (n : ℤ) ∉ bad),
            csampLocalMean ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊
              ⌊(N) ^ 2⌋₊
              (csampT β ε (N))
              (csmp4Bp P * (calgL0 c * calgNβ β ^
                csampM0 β ε (N)))
              (csmp4WI β P.natDegree (N) ((Anat : ℤ) + n)) F
              ((Anat : ℤ) + n)‖ ≤
        Cbox * (N) ^ (-2 : ℝ))
    (hYnn : 0 ≤ Y)
    (hw : ∀ y u, 0 ≤ csmp4WI β P.natDegree (N) y u)
    (hPLH : PisotLocalHypotheses c
      (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε
      (N)
      (csmp2Data (csmp4PPI P hP1 hlead S jstar υ Lstar hυ hL b m₁ hm₁ _ hDst1)
        (csmp3Jg (Anat : ℤ) L bad) ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊ Y hYnn
        (csmp4WI β P.natDegree (N)) hw))
    {Cw' cw : ℝ} (hCw' : 0 ≤ Cw') (hcw : 0 < cw)
    (read : (Fin (dimP β) → Fin ⌈csampQ β ε (N) ^ (10 : ℕ)⌉₊) →
      List ℕ)
    (cellBad : Set (Fin (dimP β) →
      Fin ⌈csampQ β ε (N) ^ (10 : ℕ)⌉₊))
    (hvol : volume (⋃ g ∈ cellBad,
        ctorCell ⌈csampQ β ε (N) ^ (10 : ℕ)⌉₊ g) ≤
      ENNReal.ofReal (Cw' * csampQ β ε (N) ^ (-cw)))
    (hread : ∀ g ∉ cellBad,
      ∀ q ∈ ctorCell ⌈csampQ β ε (N) ^ (10 : ℕ)⌉₊ g,
      ∀ κ : CTorCoding β q (2 * csampW β ε (N)),
        κ.word.drop (csampW β ε (N)) = read g)
    {κ L₀ cξ Cξ : ℝ} (hκ : 0 < κ) (hcξ : 0 < cξ) (hCξ : 0 < Cξ)
    (hcell : ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : Polynomial ℝ), V.natDegree ≤ P.natDegree →
      ∀ (c : ℝ) (B : ℕ),
      |(1 / c) / β ^ B * V.coeff P.natDegree| * Cξ * R ≤
        (L : ℝ) ^ (-(csmp3Zeta1 β P.natDegree / 4)) →
      (L : ℝ) ^ (csmp3Zeta1 β P.natDegree / 4 - P.natDegree) * (R : ℝ) ^ (dimP β - 1) ≤
        |(1 / c) / β ^ B * V.coeff P.natDegree| * cξ →
      (((Finset.range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B))) ∈ cellBad)).card
          : ℝ) ≤ 64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)))
    {δsp : ℝ} (hδsp : 0 < δsp)
    (hsp : ∀ l l' : List ℕ, (∀ d ∈ l, d ≤ ⌊β⌋₊) → (∀ d ∈ l', d ≤ ⌊β⌋₊) →
      hornerR β l ≠ hornerR β l' → δsp ≤ |hornerR β l - hornerR β l'|)
    {x₀ : ℝ} (hRmono : ∀ x x', x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
          csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hx₀Y : x₀ ≤ Y) {CR : ℝ} (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    {JS : ℝ} (hjjJ : ∀ j, (ccharEnum S j : ℝ) ≤ JS) (hJSY : JS ≤ Y)
    (hT1 : 1 ≤ csampT β ε (N))
    (hTN : (csampT β ε (N) : ℝ) ≤ N)
    (hDstN : ((csmp4Bp P * (calgL0 c * calgNβ β ^
      csampM0 β ε (N)) : ℕ) : ℝ) ≤
        (N) ^ 2)
    (hA1H : csampA1 β ≤ csampH β ε (N))
    (hW0 : 0 < csampW β ε (N))
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε (N) ∧
      r₀ * csampW β ε (N) =
        csampK β ε (N) + csampW β ε (N))
    (hQ2 : 2 ≤ csampQ β ε (N))
    (hQN : csampQ β ε (N) ≤ (N) ^ ε)
    (hNQ : (N) ^ ε ≤ β * csampQ β ε (N))
    (hNHW : N ≤ β ^ (csampH β ε (N) *
      csampW β ε (N)))
    (hHW : (((csampH β ε (N) + 1) *
      csampW β ε (N) : ℕ) : ℝ) ≤
        ((P.natDegree : ℝ) - 1 / 100) * Real.logb β X)
    (hUW : ((P.natDegree : ℝ) - 1 / 100) * Real.logb β X ≤
      ((csampUpperCount β Lstar ε (N) *
        csampW β ε (N) : ℕ) : ℝ))
    {Ccnt : ℝ} (hcnt : (clocUpperCount
      (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε
        (N) : ℝ) ≤ Ccnt)
    (hL₀ : L₀ ≤ Y)
    (hbig1 : 8 * (2 * ((csmp4A P P.natDegree : ℝ) / (csmp4Bp P * (c : ℝ)))) * Cξ ≤
      Y ^ (csmp3Zeta1 β P.natDegree / 4))
    (hbig2 : 1 ≤ (csmp4A P P.natDegree : ℝ) / (csmp4Bp P * (c : ℝ)) / 2 ^ dimP β * cξ *
      Y ^ (csmp3Zeta1 β P.natDegree / 4))
    (hwmY : 3 * (N) ^ (3 : ℝ) * Y ^ (2 * csmp3Tau P.natDegree) ≤ Y)
    (hζ0 : 0 < csmp3Zeta1 β P.natDegree) (hζ1 : csmp3Zeta1 β P.natDegree ≤ 1 / 100)
    (hζK : csmp3Zeta1 β P.natDegree * ((csmp3K0 β P.natDegree : ℝ) + 5) ≤ csmp3Tau P.natDegree)
    (hτ : csmp3Tau P.natDegree ≤ 1 / 200)
    (hεd : 10 * ε * (dimP β : ℝ) * csmp3Zeta1 β P.natDegree ≤ csmp3Zeta1 β P.natDegree / 100)
    (hεκ : 10 * ε * (dimP β : ℝ) * csmp3Zeta1 β P.natDegree ≤ min κ 1 / 2)
    (hms : (m₁ : ℝ) ^ P.natDegree ≤ (N) ^ (1 / 1000 : ℝ)) :
    CCharLocalRep c (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε (N) k θ (ccharEnum S) Y
      (fun y => ccharF β c P S b θ Q₀ (m₁ * y)) J
      (Cbox * (N) ^ (-2 : ℝ) +
        2 * (S.card : ℝ) * Ccnt * 64 ^ dimP β * Cw' * (2 * β ^ cw + 2 ^ (dimP β + 1)) *
          (Y ^ (-(csmp3Zeta1 β P.natDegree * ε * cw)) + Y ^ (-(min κ 1 / 2))) +
        3 * (S.card : ℝ) * ((2 * CR * 5 ^ P.natDegree / (c : ℝ) + 1 + δsp) / δsp) *
          Y ^ (-(1 / 2 : ℝ)) + 1 / Y) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set s := P.natDegree with hs_def
  set ζ := csmp3Zeta1 β s with hζ_def
  set τ := csmp3Tau s with hτ_def
  set W := csampW β ε N with hW_def
  set H := csampH β ε N with hH_def
  set sh := ccharShape β s hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL with hsh
  set Dst := csmp4Bp P * (calgL0 c * calgNβ β ^ csampM0 β ε N) with hDst_def
  set pp := csmp4PPI P hP1 hlead S jstar υ Lstar hυ hL b m₁ hm₁ Dst hDst1 with hpp
  have hY0 : 0 < Y := by linarith
  have hN1 : 1 ≤ N := by rw [hN]; exact Real.one_le_rpow hY1 hζ0.le
  have hN0 : 0 < N := by linarith
  have hX0 : 0 < X := by rw [hXY]; have : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
                         positivity
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hW1 : 1 ≤ W := hW0
  have hQ1 : 1 ≤ csampQ β ε N := by linarith
  have hQ0 : 0 < csampQ β ε N := by linarith
  -- the last upper window
  obtain ⟨Jt, hHJ, hJU, hJt1, hJt2⟩ := csmp4_Jt hβ hX0 hW1 hHW hUW
  -- the grid denominator
  have hQ10 : (1024 : ℝ) ≤ csampQ β ε N ^ (10 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ2 10
    norm_num at this ⊢; linarith
  have hR16 : 16 ≤ ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ := by
    have : (16 : ℝ) ≤ ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ := le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast this
  have hR0 : 0 < ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ := by omega
  have hRle : (⌈csampQ β ε N ^ (10 : ℕ)⌉₊ : ℝ) ≤ 2 * csampQ β ε N ^ 10 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ csampQ β ε N ^ (10 : ℕ) by positivity)
    linarith
  -- the copies
  have hVeq : ∀ i j (z : ℝ), csmp4V pp i j z = csmp2PolyR s (csmp4A P) (csmp4Bp P)
      ((m₁ : ℝ) * z + (ccharEnum S j : ℝ)) + (b (ccharEnum S j) : ℝ) := fun i j z => by
    simp only [csmp4V, hpp, csmp4PPI, Int.cast_natCast]
    rfl
  have htoNat : ∀ n : ℕ, ((Anat : ℤ) + n).toNat = Anat + n := fun n => by
    rw [show ((Anat : ℤ) + n) = ((Anat + n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hGact : ∀ n < L, (fun y => ccharF β c P S b θ Q₀ (m₁ * y)) ((Anat : ℤ) + n).toNat =
      csmp4Act c sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp)
        (((Anat : ℤ) + n : ℤ) : ℝ) := by
    intro n _
    have h := csmp4_act_one (sh := sh) rfl c P hPI S b θ Q₀ pp rfl rfl (fun j => rfl) rfl rfl
      rfl m₁ (Anat + n) rfl (fun j _ => (hRmono _ _ (by
        have : (Anat : ℝ) ≤ ((m₁ * (Anat + n) : ℕ) : ℝ) := by
          have : Anat ≤ m₁ * (Anat + n) := le_trans (Nat.le_add_right _ _)
            (Nat.le_mul_of_pos_left _ hm₁)
          exact_mod_cast this
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith) le_rfl).1)
    simp only
    rw [htoNat, show (((Anat : ℤ) + n : ℤ) : ℝ) = ((Anat + n : ℕ) : ℝ) by push_cast; ring, h]
  have hmono : ∀ i j (z z' : ℤ), (Anat : ℤ) ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) / (c : ℝ) ∧
        csmp4V pp i j (z : ℝ) / (c : ℝ) ≤ csmp4V pp i j (z' : ℝ) / (c : ℝ) := by
    intro i j z z' hz hzz'
    rw [hVeq, hVeq]
    have hz' : (Anat : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hzz : (z : ℝ) ≤ (z' : ℝ) := by exact_mod_cast hzz'
    have hj : (0 : ℝ) ≤ ccharEnum S j := Nat.cast_nonneg _
    have hz0 : (0 : ℝ) ≤ z := by linarith
    have hmz : (z : ℝ) ≤ (m₁ : ℝ) * z := le_mul_of_one_le_left hz0 hm₁r
    have hx : x₀ ≤ (m₁ : ℝ) * z + ccharEnum S j := by linarith
    have hxx : (m₁ : ℝ) * z + ccharEnum S j ≤ (m₁ : ℝ) * z' + ccharEnum S j := by
      have := mul_le_mul_of_nonneg_left hzz (show (0 : ℝ) ≤ m₁ by linarith)
      linarith
    obtain ⟨h0, h1⟩ := hRmono _ _ hx hxx
    have hb0 : (0 : ℝ) ≤ b (ccharEnum S j) := Nat.cast_nonneg _
    exact ⟨div_nonneg (by linarith) hc.le, div_le_div_of_nonneg_right (by linarith) hc.le⟩
  -- the translates
  set U := ⌊Y ^ (2 * τ)⌋₊ with hU_def
  set T := csampT β ε N with hT_def
  set wm := ⌊N ^ 2⌋₊ + Dst * U * T with hwm_def
  have hY2τ : 1 ≤ Y ^ (2 * τ) := Real.one_le_rpow hY1 (by linarith [csmp3Tau_pos s])
  have hN3 : N ^ (3 : ℝ) = N ^ 3 := Real.rpow_natCast N 3
  have hwm : (wm : ℝ) + 1 ≤ 3 * N ^ (3 : ℝ) * Y ^ (2 * τ) := by
    have h1 : ((⌊N ^ 2⌋₊ : ℕ) : ℝ) ≤ N ^ 2 := Nat.floor_le (by positivity)
    have h2 : (U : ℝ) ≤ Y ^ (2 * τ) := Nat.floor_le (by positivity)
    have h3 : (wm : ℝ) = (⌊N ^ 2⌋₊ : ℝ) + (Dst : ℝ) * U * T := by rw [hwm_def]; push_cast; ring
    have hD : (Dst : ℝ) ≤ N ^ 2 := hDstN
    have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ Dst := Nat.cast_nonneg _
    have h4 : (Dst : ℝ) * U * T ≤ N ^ 2 * Y ^ (2 * τ) * N := by
      apply mul_le_mul (mul_le_mul hD h2 hU0 (by positivity)) hTN hT0 (by positivity)
    have h5 : N ^ 2 ≤ N ^ 3 * Y ^ (2 * τ) := by
      have : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
      exact le_trans this (le_mul_of_one_le_right (by positivity) hY2τ)
    have h6 : 1 ≤ N ^ 3 * Y ^ (2 * τ) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) hY2τ
    have h7 : N ^ 2 * Y ^ (2 * τ) * N = N ^ 3 * Y ^ (2 * τ) := by ring
    rw [h3, hN3]
    linarith
  have hwmY' : (wm : ℝ) ≤ Y := by linarith
  have hGb : ∀ i j, csmp4V pp i j (((Anat : ℤ) + ((L + wm : ℕ) : ℤ) : ℤ) : ℝ) / (c : ℝ) -
      csmp4V pp i j ((Anat : ℤ) : ℝ) / (c : ℝ) ≤ 2 * CR * (5 * X) ^ s / (c : ℝ) := by
    intro i j
    rw [hVeq, hVeq, ← sub_div]
    apply div_le_div_of_nonneg_right _ hc.le
    set x1 : ℝ := (m₁ : ℝ) * (((Anat : ℤ) + ((L + wm : ℕ) : ℤ) : ℤ) : ℝ) + ccharEnum S j
    set x2 : ℝ := (m₁ : ℝ) * (((Anat : ℤ) : ℤ) : ℝ) + ccharEnum S j
    have hj : (0 : ℝ) ≤ ccharEnum S j := Nat.cast_nonneg _
    have hA1 : (1 : ℝ) ≤ Anat := le_trans hY1 hAY
    have hx2 : 1 ≤ x2 := by
      simp only [x2]; push_cast
      have : (1 : ℝ) ≤ m₁ * Anat := one_le_mul_of_one_le_of_one_le hm₁r hA1
      linarith
    have hLw : (0 : ℝ) ≤ L + wm := by positivity
    have hx12 : x2 ≤ x1 := by
      simp only [x1, x2]; push_cast
      have : (m₁ : ℝ) * Anat ≤ m₁ * (Anat + (L + wm)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hx1 : x1 ≤ 5 * X := by
      simp only [x1]; push_cast
      have h0 := hjjJ j
      have h1 : (Anat : ℝ) + (L + wm) ≤ 4 * Y := by linarith
      have h2 : (m₁ : ℝ) * (Anat + (L + wm)) ≤ m₁ * (4 * Y) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : Y ≤ m₁ * Y := le_mul_of_one_le_left hY0.le hm₁r
      rw [hXY]; linarith
    have hp1 : x1 ^ s ≤ (5 * X) ^ s := pow_le_pow_left₀ (by linarith) hx1 s
    have hp2 : x2 ^ s ≤ x1 ^ s := pow_le_pow_left₀ (by linarith) hx12 s
    have e1 := hCR x1 (by linarith)
    have e2 := hCR x2 hx2
    have e1' := (abs_le.mp e1).2
    have e2' := (abs_le.mp e2).1
    have f1 := mul_le_mul_of_nonneg_left hp1 hCR0
    have f2 := mul_le_mul_of_nonneg_left hp2 hCR0
    linarith
  -- the representation
  have hG : ∀ n, ‖(fun y => ccharF β c P S b θ Q₀ (m₁ * y)) n‖ ≤ 1 := fun n =>
    le_of_eq (by simp only [ccharF, eR_eq_e, norm_e])
  have hJ' : Jt ≤ H + clocUpperCount sh ε N := by
    show Jt ≤ H + (csampUpperCount β Lstar ε N - H)
    omega
  have hrep := csmp4_rep_boxJ (k := k) (θ := θ) hβ hcode hδsp hsp hYnn hY0 pp Q₀ hQ₀
    (Anat : ℤ) (by positivity) L bad U (csmp4WI β s N) hw (Wmax := N ^ (csmp3K0 β s : ℝ))
    (fun y u => csmp4_WI_le hN1 y u) hPLH htr hR0 read cellBad hread Jt hA1H hW0 hr₀ hHJ hJ'
    hmono hGb _ hG hGact J hsub
  refine csmp4_rep_mono hrep ?_
  -- the grid-bad error
  have hng : ((sh.ng : ℕ) : ℝ) = 1 := by simp [hsh, ccharShape]
  have hnS : ((sh.nS : ℕ) : ℝ) = S.card := by simp [hsh, ccharShape]
  have hLc1 : (1 : ℝ) ≤ ((⌊Y⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊Y⌋₊]
  have hLc2 : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Y := by push_cast; linarith [Nat.floor_le hY0.le]
  have hβB : ∀ kk : Fin (clocUpperCount sh ε N), H + 1 + (kk : ℕ) ≤ Jt →
      N * csampQ β ε N ^ 2 ≤ β ^ (clocUpperB (β := β) ε N kk) ∧
        β ^ (clocUpperB (β := β) ε N kk) ≤ X ^ ((sh.s : ℝ) - 1 / 100) := by
    intro kk hkk
    have hB : clocUpperB (β := β) ε N kk = (H + 1 + kk + 1) * W := rfl
    constructor
    · have h1 : β ^ ((H + 2) * W) ≤ β ^ (clocUpperB (β := β) ε N kk) :=
        pow_le_pow_right₀ hβ.le (by rw [hB]; apply Nat.mul_le_mul_right; omega)
      have h2 : β ^ ((H + 2) * W) = β ^ (H * W) * csampQ β ε N ^ 2 := by
        rw [csampQ, ← pow_mul, ← pow_add]; congr 1; ring
      have h3 : N * csampQ β ε N ^ 2 ≤ β ^ (H * W) * csampQ β ε N ^ 2 :=
        mul_le_mul_of_nonneg_right hNHW (by positivity)
      linarith
    · have h1 : β ^ (clocUpperB (β := β) ε N kk) ≤ β ^ ((Jt + 1) * W) :=
        pow_le_pow_right₀ hβ.le (by rw [hB]; apply Nat.mul_le_mul_right; omega)
      exact h1.trans hJt1
  have hgb := csmp4_gridI pp c hc hR0 hR16 cellBad hCw' hvol hcell hCξ hcξ Jt (Anat : ℤ) L
    (m := (m₁ : ℝ)) (fun i => by simp [hpp, csmp4PPI]) hm₁r hY1 hN hζ0 hζ1 hXY hms hQ1 hQN hε
    hε1 (by linarith) hRle hβB (by push_cast; linarith [Nat.lt_floor_add_one Y])
    (by have : L ≤ ⌊Y⌋₊ := Nat.le_floor hLY
        omega) hbig1 hbig2 (csmp4_A_pos hlead)
  rw [hng, hnS] at hgb
  have hT2 := csmp4_T2 (d := dimP β) (nS := (S.card : ℝ)) hY1 hQ1 hcw (Real.rpow_nonneg hβ0.le cw)
    (csmp4_Qneg hY1 hN hζ0.le hε.le hQ0 hNQ hβ0 hcw.le) (Nat.cast_nonneg ⌈csampQ β ε N ^ (10 : ℕ)⌉₊)
    (csmp4_Rpow (Nat.cast_nonneg ⌈csampQ β ε N ^ (10 : ℕ)⌉₊) hRle hQ0.le hQN hY0.le hN) hLc1 hLc2 hκ hεκ
    (Nat.cast_nonneg _) hcnt (Nat.cast_nonneg S.card) hCw'
  have hE1 : 2 * (((Finset.range L).filter
      (fun n : ℕ => csmp4GridBad pp c ε N hR0 cellBad Jt ((Anat : ℤ) + n))).card : ℝ) / Y ≤
      2 * (S.card : ℝ) * Ccnt * 64 ^ dimP β * Cw' * (2 * β ^ cw + 2 ^ (dimP β + 1)) *
        (Y ^ (-(ζ * ε * cw)) + Y ^ (-(min κ 1 / 2))) := by
    refine le_trans ?_ hT2
    apply div_le_div_of_nonneg_right _ hY0.le
    linarith
  -- the terminal error
  have hβJ0 : 0 < β ^ (Jt * W) := pow_pos hβ0 _
  have hβJ : X ^ ((s : ℝ) - 1 / 100) ≤ β ^ (Jt * W) * csampQ β ε N ^ 2 := by
    have : β ^ ((Jt + 2) * W) = β ^ (Jt * W) * csampQ β ε N ^ 2 := by
      rw [csampQ, ← pow_mul, ← pow_add]; congr 1; ring
    rw [← this]; exact hJt2
  have hXd : X ^ s = X ^ ((s : ℝ) - 1 / 100) * X ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hX0]; congr 1; ring
  have hXs : X ^ s / β ^ (Jt * W) ≤ csampQ β ε N ^ 2 * X ^ (1 / 100 : ℝ) := by
    rw [div_le_iff₀ hβJ0, hXd]
    calc X ^ ((s : ℝ) - 1 / 100) * X ^ (1 / 100 : ℝ)
        ≤ (β ^ (Jt * W) * csampQ β ε N ^ 2) * X ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hβJ (Real.rpow_nonneg hX0.le _)
      _ = csampQ β ε N ^ 2 * X ^ (1 / 100 : ℝ) * β ^ (Jt * W) := by ring
  have hQ2N : csampQ β ε N ^ 2 ≤ N ^ (2 * ε) := by
    have h1 : csampQ β ε N ^ 2 ≤ (N ^ ε) ^ 2 := pow_le_pow_left₀ hQ0.le hQN 2
    have h2 : (N ^ ε) ^ 2 = N ^ (2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
    linarith
  have hXY' : X ^ (1 / 100 : ℝ) ≤ Y ^ (2 * (1 / 100 : ℝ)) := by
    have h1 : X ^ (1 / 100 : ℝ) ≤ (Y ^ 2) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow hX0.le hXY2 (by norm_num)
    have h2 : (Y ^ 2) ^ (1 / 100 : ℝ) = Y ^ (2 * (1 / 100 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    linarith
  set CG : ℝ := 2 * CR * 5 ^ s / (c : ℝ) with hCG
  have hCG0 : 0 ≤ CG := div_nonneg (by positivity) hc.le
  set Gh : ℝ := 2 * CR * (5 * X) ^ s / (c : ℝ) / β ^ (Jt * W) with hGh_def
  have hGh_eq : Gh = CG * (X ^ s / β ^ (Jt * W)) := by
    rw [hGh_def, hCG, mul_pow]; ring
  have hGh0 : 0 ≤ Gh := by
    rw [hGh_eq]; exact mul_nonneg hCG0 (div_nonneg (pow_nonneg hX0.le _) hβJ0.le)
  have hGh : Gh ≤ CG * Y ^ (2 * (1 / 100 : ℝ)) * N ^ (2 * ε) := by
    rw [hGh_eq]
    have h1 : X ^ s / β ^ (Jt * W) ≤ N ^ (2 * ε) * Y ^ (2 * (1 / 100 : ℝ)) :=
      hXs.trans (mul_le_mul hQ2N hXY' (Real.rpow_nonneg hX0.le _)
        (Real.rpow_nonneg hN0.le _))
    calc CG * (X ^ s / β ^ (Jt * W)) ≤ CG * (N ^ (2 * ε) * Y ^ (2 * (1 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hCG0
      _ = _ := by ring
  have hexp3 : ζ * ((csmp3K0 β s : ℝ) + 3 + 2 * ε) + 2 * τ + 2 * (1 / 100 : ℝ) ≤ 1 / 2 := by
    have : ζ * ((csmp3K0 β s : ℝ) + 3 + 2 * ε) ≤ ζ * ((csmp3K0 β s : ℝ) + 5) :=
      mul_le_mul_of_nonneg_left (by linarith) hζ0.le
    linarith
  have hT3 := csmp4_T3 (wm := (wm : ℝ)) (nS := (S.card : ℝ)) (K0 := (csmp3K0 β s : ℝ))
    hY1 hN hζ0.le (Nat.cast_nonneg _) hwm hGh0 hGh hδsp (Nat.cast_nonneg _) hCG0 hε.le
    (by norm_num) (Nat.cast_nonneg _) hexp3
  have hE3 : ((J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card : ℝ) / Y
      ≤ 1 / Y := by
    apply div_le_div_of_nonneg_right _ hY0.le
    exact_mod_cast hdiff
  have hppD : pp.Dst = Dst := rfl
  rw [hng, hnS]
  simp only [hppD]
  linarith

/-- Paper: c:arithmetic-sampling, Type I: short intervals (empty data measure). -/
theorem csmp4_typeI_short (c : Fld β) (P : Polynomial ℚ) (hP1 : 1 ≤ P.natDegree)
    (S : Finset ℕ) (k : ℕ) {υ Lstar : ℝ} (hυ : 0 < υ ∧ υ ≤ 1 / 10)
    (hL : 2 + 1 / csampNu β < Lstar) (jstar : Fin S.card) (b : ℕ → ℕ) (θ : ℕ → ℝ)
    (Q₀ : Polynomial ℝ) (m₁ : ℕ) {ε Y N C cerr : ℝ} (hN : N = Y ^ csmp3Zeta1 β P.natDegree)
    (hY1 : 1 ≤ Y) (hQ : 0 < csampQ β ε N) (Jf : Finset ℕ)
    (hcard : (Jf.card : ℝ) ≤ N ^ ((csmp3K0 β P.natDegree : ℝ) ^ 11) + 1)
    (hζ0 : 0 ≤ csmp3Zeta1 β P.natDegree)
    (hζK : csmp3Zeta1 β P.natDegree * (csmp3K0 β P.natDegree : ℝ) ^ 11 ≤ 1 / 2)
    (hC : 2 ≤ C) (hcerr : cerr ≤ 1 / 2) :
    CCharLocalRep c (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1
        hυ hL) ε N k θ (ccharEnum S) Y (fun y => ccharF β c P S b θ Q₀ (m₁ * y)) Jf
      (C * Y ^ (-cerr)) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hG : ∀ n, ‖(fun y => ccharF β c P S b θ Q₀ (m₁ * y)) n‖ ≤ 1 := fun n =>
    le_of_eq (by simp only [ccharF, eR_eq_e, norm_e])
  have hplh := csmp4_plh_empty c
    (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N
    (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) ≤ 1 by norm_num) hQ
  have h0 : CCharLocalRep c
      (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card jstar υ Lstar 1 2 1 1 hυ hL) ε N k θ
      (ccharEnum S) Y (fun y => ccharF β c P S b θ Q₀ (m₁ * y)) Jf (Jf.card / Y) :=
    csmp4_rep_empty hplh hY0 hG
  refine csmp4_rep_mono h0 ?_
  have h1 := csmp4_short hY1 hN hζ0 (by positivity) hcard hζK
  have h2 : (2 : ℝ) * Y ^ (-cerr) ≤ C * Y ^ (-cerr) :=
    mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hY0.le _)
  have h3 : Y ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 hcerr
  linarith only [h1, h2, h3]

/-- The final Type I error inequality. -/
theorem csmp4_final_I {Y N Cbox C2 C3 cerr a b ζ : ℝ} (hY1 : 1 ≤ Y) (hN : N = Y ^ ζ)
    (hCbox : 0 ≤ Cbox) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (h1 : cerr ≤ 2 * ζ) (h2 : cerr ≤ a)
    (h3 : cerr ≤ b) (h4 : cerr ≤ 1 / 2) :
    Cbox * N ^ (-2 : ℝ) + C2 * (Y ^ (-a) + Y ^ (-b)) + C3 * Y ^ (-(1 / 2 : ℝ)) + 1 / Y ≤
      (Cbox + 2 * C2 + C3 + 3) * Y ^ (-cerr) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have e1 : N ^ (-2 : ℝ) ≤ Y ^ (-cerr) := by
    rw [hN, ← Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have e2 : Y ^ (-a) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 h2
  have e3 : Y ^ (-b) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 h3
  have e4 : Y ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-cerr) := csmp4_rpow_le_rpow_neg hY1 h4
  have e5 : 1 / Y ≤ Y ^ (-cerr) := by
    have : 1 / Y = Y ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
    rw [this]; exact csmp4_rpow_le_rpow_neg hY1 (by linarith)
  have hp : 0 ≤ Y ^ (-cerr) := Real.rpow_nonneg hY0.le _
  have f1 := mul_le_mul_of_nonneg_left e1 hCbox
  have f2 := mul_le_mul_of_nonneg_left (add_le_add e2 e3) hC2
  have f3 := mul_le_mul_of_nonneg_left e4 hC3
  nlinarith

end GelfondSarnak.PisotNumeration
