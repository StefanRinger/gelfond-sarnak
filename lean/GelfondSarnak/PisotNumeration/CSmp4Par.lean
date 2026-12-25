import GelfondSarnak.PisotNumeration.CSmp4Err
import GelfondSarnak.PisotNumeration.CLocScale
import GelfondSarnak.PisotNumeration.CSmp3Params

/-!
# The window parameters of the boxes

* `csmp4_Jt`: the last upper window `J_+` with `β^{(J_+ + 1)W} ≤ X^r ≤ β^{(J_+ + 2)W}`;
* `csmp4_window_r0`: the retained lower window `K + W = r₀ W`, `A_1 < r₀ ≤ H`;
* `csmp4_window`: the window statement (b) with denominator `⌈Q^{10}⌉`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
/-- The last upper window `J_+ = ⌊r log_β X / W⌋ − 1`. -/
theorem csmp4_Jt (hβ : 1 < β) {X r : ℝ} (hX : 0 < X) {W H U : ℕ} (hW : 1 ≤ W)
    (hH : (((H + 1) * W : ℕ) : ℝ) ≤ r * Real.logb β X)
    (hU : r * Real.logb β X ≤ ((U * W : ℕ) : ℝ)) :
    ∃ Jt : ℕ, H ≤ Jt ∧ Jt ≤ U ∧ β ^ ((Jt + 1) * W) ≤ X ^ r ∧ X ^ r ≤ β ^ ((Jt + 2) * W) := by
  have hW0 : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hβ0 : 0 < β := by linarith
  set t : ℝ := r * Real.logb β X / W with ht
  have htH : ((H + 1 : ℕ) : ℝ) ≤ t := by
    rw [ht, le_div_iff₀ hW0]; push_cast at hH ⊢; linarith
  have htU : t ≤ (U : ℝ) := by
    rw [ht, div_le_iff₀ hW0]; push_cast at hU ⊢; linarith
  have hfl : H + 1 ≤ ⌊t⌋₊ := Nat.le_floor htH
  have hXr : X ^ r = β ^ (r * Real.logb β X) := by
    rw [mul_comm, Real.rpow_mul hβ0.le, Real.rpow_logb hβ0 hβ.ne' hX]
  refine ⟨⌊t⌋₊ - 1, by omega, ?_, ?_, ?_⟩
  · have : ⌊t⌋₊ ≤ U := Nat.floor_le_of_le htU
    omega
  · have h1 : ((⌊t⌋₊ - 1 + 1 : ℕ) : ℝ) ≤ t := by
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.floor_le (le_trans (by positivity) htH)
    have h2 : (((⌊t⌋₊ - 1 + 1) * W : ℕ) : ℝ) ≤ r * Real.logb β X := by
      have := mul_le_mul_of_nonneg_right h1 hW0.le
      rw [ht, div_mul_cancel₀ _ hW0.ne'] at this
      push_cast at this ⊢; linarith
    rw [← Real.rpow_natCast, hXr]
    exact Real.rpow_le_rpow_of_exponent_le hβ.le (by linarith)
  · have h1 : t ≤ ((⌊t⌋₊ - 1 + 2 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one t
      have e : ⌊t⌋₊ - 1 + 2 = ⌊t⌋₊ + 1 := by omega
      rw [e]; push_cast; linarith
    have h2 : r * Real.logb β X ≤ (((⌊t⌋₊ - 1 + 2) * W : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 hW0.le
      rw [ht, div_mul_cancel₀ _ hW0.ne'] at this
      push_cast at this ⊢; linarith
    rw [← Real.rpow_natCast, hXr]
    exact Real.rpow_le_rpow_of_exponent_le hβ.le (by linarith)

/-- The retained lower window: for small `ε` and large `N`, `A_1 ≤ H`, `W ≥ 1` and
`K + W = r₀ W` with `A_1 < r₀ ≤ H`. -/
theorem csmp4_window_r0 (hP : IsPisot β) {ε : ℝ} (hε : 0 < ε)
    (hεA : ε * (10 * ((csampA1 β : ℝ) + 1)) ≤ 1) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      csampA1 β ≤ csampH β ε N ∧ 0 < csampW β ε N ∧
      ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
        r₀ * csampW β ε N = csampK β ε N + csampW β ε N := by
  obtain ⟨N₀, hN₀, h⟩ := cloc_scale hP hε 1 le_rfl
  refine ⟨N₀, hN₀, fun N hN => ?_⟩
  obtain ⟨-, hW1, -, -, -, -, -, hlo, -⟩ := h N hN
  set x := Real.logb (csampQ β ε N) N with hx
  have hA : (csampA1 β : ℝ) + 1 ≤ 1 / (10 * ε) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hx10 : 10 * ((csampA1 β : ℝ) + 1) ≤ x := by
    have : 1 / ε = 10 * (1 / (10 * ε)) := by field_simp
    nlinarith
  have hH : csampH β ε N = ⌈x⌉₊ := rfl
  have hK : csampK β ε N = csampW β ε N * ⌈x / 5⌉₊ := rfl
  have hc5 : (⌈x / 5⌉₊ : ℝ) < x / 5 + 1 := Nat.ceil_lt_add_one (by
    have : (0 : ℝ) ≤ csampA1 β := Nat.cast_nonneg _
    linarith)
  have hc5' : x / 5 ≤ (⌈x / 5⌉₊ : ℝ) := Nat.le_ceil _
  have hcx : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil _
  have hA0 : (0 : ℝ) ≤ csampA1 β := Nat.cast_nonneg _
  refine ⟨?_, by omega, ⌈x / 5⌉₊ + 1, ?_, ?_, ?_⟩
  · rw [hH]
    have : (csampA1 β : ℝ) ≤ ⌈x⌉₊ := by linarith
    exact_mod_cast this
  · have : (csampA1 β : ℝ) < ⌈x / 5⌉₊ + 1 := by linarith
    exact_mod_cast this
  · rw [hH]
    have : ((⌈x / 5⌉₊ + 1 : ℕ) : ℝ) ≤ ⌈x⌉₊ := by push_cast; linarith
    exact_mod_cast this
  · rw [hK]; ring

/-- The window statement (b), with the denominator `⌈Q^{10}⌉`. -/
theorem csmp4_window (hwin : CTorWindowStatement β) :
    ∃ cw Cw : ℝ, 0 < cw ∧ ∃ W₀ : ℕ, ∀ ε N : ℝ, W₀ ≤ csampW β ε N →
      ∃ (read : (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
        (bad : Set (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊)),
        volume (⋃ g ∈ bad, ctorCell ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ g) ≤
          ENNReal.ofReal (Cw * csampQ β ε N ^ (-cw)) ∧
        ∀ g ∉ bad, ∀ q ∈ ctorCell ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ g,
          ∀ κ : CTorCoding β q (2 * csampW β ε N), κ.word.drop (csampW β ε N) = read g := by
  obtain ⟨cw, Cw, hcw, W₀, h⟩ := hwin.2.1
  refine ⟨cw, Cw, hcw, W₀, fun ε N hW => ?_⟩
  obtain ⟨read, bad, hvol, hread⟩ := h (csampW β ε N) hW
  have hAB : ⌈((β : ℝ) ^ csampW β ε N) ^ (10 : ℝ)⌉₊ = ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; rfl
  rw [← hAB]
  exact ⟨read, bad, hvol, hread⟩

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper: c:arithmetic-sampling, one box represented on an interval `J` containing it:
error `e₀ + 2 #{grid-bad}/Y + W_max #{terminal changes}/Y + #(J ∖ box)/Y`, with the terminal
changes counted by `csmp4_termchange_card`. -/
theorem csmp4_rep_boxJ (hβ : 1 < β) (hcode : CTorCodeStatement β) {δsp : ℝ} (hδ : 0 < δsp)
    (hsp : ∀ l l' : List ℕ, (∀ d ∈ l, d ≤ ⌊β⌋₊) → (∀ d ∈ l', d ≤ ⌊β⌋₊) →
      hornerR β l ≠ hornerR β l' → δsp ≤ |hornerR β l - hornerR β l'|)
    {c : Fld β} {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ} {Y : ℝ}
    (hY : 0 ≤ Y) (hY1 : 0 < Y) (pp : CSmp2Poly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hPLH : PisotLocalHypotheses c sh ε N (csmp2Data pp (csmp3Jg A₀ L bad) U Y hY w hw))
    {e₀ : ℝ} (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (csampT β ε N) pp.Dst (w (A₀ + n)) F (A₀ + n)‖ ≤ e₀)
    (hR : 0 < ⌈csampQ β ε N ^ (10 : ℕ)⌉₊)
    (read : (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (cellBad : Set (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊))
    (hread : ∀ g ∉ cellBad, ∀ q ∈ ctorCell ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ g,
      ∀ κ : CTorCoding β q (2 * csampW β ε N), κ.word.drop (csampW β ε N) = read g)
    (Jt : ℕ) (hA : csampA1 β ≤ csampH β ε N) (hW0 : 0 < csampW β ε N)
    (hr₀ : ∃ r₀, csampA1 β < r₀ ∧ r₀ ≤ csampH β ε N ∧
      r₀ * csampW β ε N = csampK β ε N + csampW β ε N)
    (hHJ : csampH β ε N ≤ Jt) (hJ : Jt ≤ csampH β ε N + clocUpperCount sh ε N)
    {Gb : ℝ}
    (hmono : ∀ i j (z z' : ℤ), A₀ ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) / (c : ℝ) ∧
        csmp4V pp i j (z : ℝ) / (c : ℝ) ≤ csmp4V pp i j (z' : ℝ) / (c : ℝ))
    (hGb : ∀ i j, csmp4V pp i j ((A₀ + ((L + (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) : ℕ) :
        ℤ) : ℤ) : ℝ) / (c : ℝ) - csmp4V pp i j (A₀ : ℝ) / (c : ℝ) ≤ Gb)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat =
      csmp4Act c sh θ pp.jj Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) ((A₀ + n : ℤ) : ℝ))
    (Jset : Finset ℕ) (hsub : (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat) ⊆ Jset) :
    CCharLocalRep c sh ε N k θ pp.jj Y G Jset
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp c ε N hR cellBad Jt (A₀ + n))).card : ℝ) / Y +
        Wmax * (sh.ng * sh.nS * (((⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N : ℕ) + 1 : ℝ) *
          ((Gb / β ^ (Jt * csampW β ε N) + 1) / δsp + 1))) / Y +
        ((Jset \ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat)).card : ℝ) / Y) := by
  have h1 := csmp4_box_rep (k := k) (θ := θ) hβ hcode hY hY1 pp Q₀ hQ₀ A₀ hA₀ L bad U w hw
    hWmax hPLH htr hR read cellBad hread Jt hA hW0 hr₀ hHJ hJ
    (fun i j z hz => (hmono i j z z hz le_rfl).1) G hG hGact
  have h2 := csmp4_rep_insert h1 hsub hY1 hG
  refine csmp4_rep_mono h2 ?_
  have htc := csmp4_termchange_card hβ hδ hsp pp (c : ℝ) (Jt * csampW β ε N)
    (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) A₀ L hmono hGb
  have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
  have : Wmax * (((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp (c : ℝ)
      (Jt * csampW β ε N) (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) (A₀ + n))).card : ℝ) / Y ≤
      Wmax * (sh.ng * sh.nS * (((⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N : ℕ) + 1 : ℝ) *
          ((Gb / β ^ (Jt * csampW β ε N) + 1) / δsp + 1))) / Y := by
    apply div_le_div_of_nonneg_right _ hY
    exact mul_le_mul_of_nonneg_left htc hWm
  linarith

end GelfondSarnak.PisotNumeration
