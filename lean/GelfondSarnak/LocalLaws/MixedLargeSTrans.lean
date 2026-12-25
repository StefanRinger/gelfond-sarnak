import GelfondSarnak.LocalLaws.MixedLargeSWeight
import GelfondSarnak.LocalLaws.MixedLargeLocalZ
import GelfondSarnak.PisotNumeration.CSampTranslate
import GelfondSarnak.PisotNumeration.CSmp2TypeII
import GelfondSarnak.PisotNumeration.COstSData

/-!
# The mixed translation (case Z, eq. `cllt:jointtrans`)

Paper, Appendix `pisot-laws.tex`, Section `cllt:mixed-translation`, paragraph "Translation":
"Take `x ∈ [Z]`, `t ∈ [T_*^{time}]` uniformly and set `w = x + dt`. … On the support of either
`𝒲(y,u)` or `𝒲(y+w,u)`, every constrained coordinate satisfies
`‖(R'(y+w) − R'(y))d^k‖ ≪_s N^{-10} ρ_{R'}`. … For a bounded function `G_1` of modulus at most
one on the enlarged range and interval `J ⊂ [Y, 2Y)` this yields (`cllt:jointtrans`)
`(1/Y) ∑_{y ∈ J} G_1(y) = (1/Y) ∑_{y ∈ J, (R)} 𝔼_u 𝒲(y,u) 𝔼_{x,t} G_1(y + x + dt) + O(N^{-2})`."

The step is `d = B_p D₀ u` (`B_p` the common denominator of `P`, `D₀ = ∏_a Q_a^{H_a}`). The
weight of the step parameter `u` is the tent product at the row coordinates `R'(y)(D₀u)^k` with
radii `N^{-100(s+5) j_{R'}}` (`mixedsW`): it is `mixedRowWeight` with `D' = D₀`
(`mixeds_weight_bridge`), so its mean is `mixedWeightMean_holds` (eq. `cllt:jointweight`).
Deviation (as in `COstSData`): the rows are `α m_i^l y^v` (row vector `α`, not `α/B_0`) and the
factor `B_p` of the step stays outside the tent coordinates; the movement bound is then
`PisotNumeration.csamp_rowWeight_move` at the integer `D₀u` (with `D = B_p ≤ N²`), and the translation
itself is a copy of `PisotNumeration.csamp_weighted_translation` (file `PisotNumeration/CSampTranslate.lean`) with
the mean law replaced by `cllt:jointweight`.

* `mixedsW`: the weight; `mixeds_weight_bridge`, `mixeds_mean`;
* `mixeds_translation`: `cllt:jointtrans` with exceptional set;
* `mixeds_translation_of_count`, `mixeds_typeI_translation`, `mixeds_typeII_translation`:
  with the row-independence exceptions of `c:row-independence` for the Zeckendorf row `1/φ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Transfer
  GelfondSarnak.Parameters Filter

/-! ## The weight -/

/-- The size facts of `K = mixedK r s` used by the translation: the weight bound
`100(s+5) · s · s · 2(s+1)² ≤ K`, `1 ≤ K` and the bound needed for the row independence. -/
theorem mixeds_K_facts (r s : ℕ) :
    100 * (s + 5) * s * (s * (2 * 1 * (s + 1) ^ 2)) ≤ mixedK r s ∧ 1 ≤ mixedK r s ∧
      10 ^ 6 * (1 + 1) * (s + 1) ^ 3 * 4 ^ s ≤ mixedK r s := by
  set X := s + r + 1 with hX
  have h1 : s + 5 ≤ 5 * X := by omega
  have h2 : s ≤ X := by omega
  have h3 : s + 1 ≤ X := by omega
  have h4 : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
  have h5 : 1 ≤ X := by omega
  have hK : mixedK r s = 10 ^ 8 * X ^ 6 * 4 ^ s := rfl
  have h56 : X ^ 5 ≤ X ^ 6 := Nat.pow_le_pow_right h5 (by norm_num)
  have h36 : X ^ 3 ≤ X ^ 6 := Nat.pow_le_pow_right h5 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · calc 100 * (s + 5) * s * (s * (2 * 1 * (s + 1) ^ 2))
        ≤ 100 * (5 * X) * X * (X * (2 * 1 * X ^ 2)) := by gcongr
      _ = 1000 * X ^ 5 := by ring
      _ ≤ 10 ^ 8 * X ^ 6 * 1 := by
          have := Nat.mul_le_mul (show 1000 ≤ 10 ^ 8 by norm_num) h56
          linarith
      _ ≤ 10 ^ 8 * X ^ 6 * 4 ^ s := Nat.mul_le_mul_left _ h4
      _ = mixedK r s := hK.symm
  · rw [hK]
    have : 1 ≤ X ^ 6 := Nat.one_le_pow _ _ h5
    have h8 : 1 ≤ 10 ^ 8 * X ^ 6 := le_trans this (Nat.le_mul_of_pos_left _ (by norm_num))
    exact le_trans h8 (Nat.le_mul_of_pos_right _ (by positivity))
  · rw [hK]
    calc 10 ^ 6 * (1 + 1) * (s + 1) ^ 3 * 4 ^ s ≤ 10 ^ 8 * X ^ 3 * 4 ^ s := by
          gcongr
          norm_num
      _ ≤ 10 ^ 8 * X ^ 6 * 4 ^ s := by gcongr

/-- Paper: `cllt:mixed-translation`, "The mixed weight": the tent product at the row
coordinates `R'(y)(D₀u)^k` (`1 ≤ k ≤ j_{R'}`) of the constrained rows `R'` of `CSampRows`, with
radii `cw N^{-100(s+5) j_{R'}}`. -/
def mixedsW (g s : ℕ) (lset : Finset ℕ) (cw N : ℝ) (D₀ : ℕ) (α : Fin 1 → ℝ) (mm : Fin g → ℤ)
    (y : ℝ) (u : ℤ) : ℝ :=
  csampRowWeight g 1 s lset cw N (100 * (s + 5)) α mm y ((D₀ : ℤ) * u)

/-- The weight at the progression `D₀ u` is `mixedRowWeight` with `D' = D₀`. -/
theorem mixeds_weight_bridge {κ : Type} [Fintype κ] (cw N : ℝ) (s : ℕ) (order : κ → ℕ)
    (value : κ → ℝ) (D₀ : ℕ) (hD : 1 ≤ D₀) (u : ℤ) :
    csampWeight cw N (100 * (s + 5)) order value ((D₀ : ℤ) * u) =
      mixedRowWeight cw N s order value D₀ u := by
  rw [mixedRowWeight_eq cw N s order value D₀ hD u]
  unfold csampWeight RowCoordinates.weight
  congr 1
  funext i
  simp only [RowCoordinates.coordinate, csampRows, mixedwRows]
  push_cast
  ring_nf

theorem mixedsW_nonneg {g s : ℕ} {lset : Finset ℕ} {cw N : ℝ} (hcw : 0 < cw) (hN : 0 < N)
    (D₀ : ℕ) (α : Fin 1 → ℝ) (mm : Fin g → ℤ) (y : ℝ) (u : ℤ) :
    0 ≤ mixedsW g s lset cw N D₀ α mm y u :=
  csampWeight_nonneg hcw hN _ _ _ _

/-- The weight is at most `N^K`, `K = mixedK r s` (at most `2(s+1)²` rows, `s` tents each). -/
theorem mixedsW_le {g : ℕ} (hg : g ≤ 2) (r s : ℕ) (lset : Finset ℕ) {cw N : ℝ} (hcw : 1 ≤ cw)
    (hN : 1 ≤ N) (D₀ : ℕ) (α : Fin 1 → ℝ) (mm : Fin g → ℤ) (y : ℝ) (u : ℤ) :
    mixedsW g s lset cw N D₀ α mm y u ≤ N ^ (mixedK r s : ℝ) := by
  unfold mixedsW csampRowWeight
  set ordC := csampConstrOrder (g := g) (r := 1) (s := s) (lset := lset) with hordC
  have hord : ∀ R, ordC R ≤ s := fun R => csampRowOrder_le R.1
  refine (csampWeight_le hcw hN _ s ordC hord _ _).trans
    (Real.rpow_le_rpow_of_exponent_le hN ?_)
  have hcard := (csamp_card_tent_le s ordC hord).trans
    (Nat.mul_le_mul_left s (csamp_card_constr_le (g := g) (r := 1) (s := s) (lset := lset) hg))
  have hK := (mixeds_K_facts r s).1
  have h1 : ((100 * (s + 5) : ℕ) : ℝ) * s * (Fintype.card (CSampTent ordC) : ℝ) ≤
      ((100 * (s + 5) * s * (s * (2 * 1 * (s + 1) ^ 2)) : ℕ) : ℝ) := by
    have : (Fintype.card (CSampTent ordC) : ℝ) ≤ ((s * (2 * 1 * (s + 1) ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have h0 : (0 : ℝ) ≤ ((100 * (s + 5) : ℕ) : ℝ) * s := by positivity
    calc ((100 * (s + 5) : ℕ) : ℝ) * s * (Fintype.card (CSampTent ordC) : ℝ)
        ≤ ((100 * (s + 5) : ℕ) : ℝ) * s * ((s * (2 * 1 * (s + 1) ^ 2) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by push_cast; ring
  exact h1.trans (by exact_mod_cast hK)

set_option maxHeartbeats 1000000 in
/-- Paper: eq. `cllt:jointweight` for the weight `mixedsW` at a point `y` of row
independence (`c:row-independence` with `K = mixedK r s`), `β = 0` (case Z): for
`1 ≤ D₀ ≤ N^{2r+s+3}`, `U ≥ N^{K^{11}}`, `cw ∈ {1, 2}` and integral reserved coefficients
`|a_i| ≤ N^{4+2r}`, `𝔼_{u∈[U]} 𝒲(y,u) e(u ∑_i a_i R_i^*(y)) = 1_{a=0} + O(N^{-20K})`. -/
theorem mixeds_mean (r s : ℕ) (hs : 1 ≤ s) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin 1 → ℝ)
      (mm : Fin g → ℤ) (y : ℝ), CSampRowIndep g 1 s lset α mm N (mixedK r s) y →
      ∀ D₀ : ℕ, 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * r + s + 3 : ℕ) : ℝ) →
      ∀ U : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ U → ∀ cw : ℝ, cw = 1 ∨ cw = 2 →
      ∀ a : CSampResv g 1 s lset → ℤ, (∀ i, |(a i : ℝ)| ≤ N ^ ((4 + 2 * r : ℕ) : ℝ)) →
        ‖intervalMean 1 U (fun u => (mixedsW g s lset cw N D₀ α mm y u : ℂ) *
            eR ((u : ℝ) * ∑ i, (a i : ℝ) * csampRowValue α mm i.1 y)) -
          (if a = 0 then 1 else 0)‖ ≤ N ^ (-(20 * (mixedK r s : ℝ))) := by
  obtain ⟨N₀, hN₀⟩ := mixedWeightMean_holds r s hs
  refine ⟨max N₀ 1, fun N hN' g hg lset α mm y hind D₀ hD1 hD U hU cw hcw a ha => ?_⟩
  have hN : N₀ ≤ N := le_of_max_le_left hN'
  have hN1 : (1 : ℝ) ≤ N := le_of_max_le_right hN'
  have hrow := csamp_rowIndep_sum _ hind
  have hcard : Fintype.card (CSampConstr g 1 s lset) + Fintype.card (CSampResv g 1 s lset) ≤
      2 * (s + 1) ^ 2 := by
    have h1 : Fintype.card (CSampConstr g 1 s lset) + Fintype.card (CSampResv g 1 s lset) =
        Fintype.card (CSampRowIdx g 1 s lset) := by
      rw [Fintype.card_subtype_compl, Nat.sub_add_cancel (Fintype.card_subtype_le _)]
    rw [h1]
    refine csamp_card_rows_le.trans ?_
    have : g * 1 ≤ 2 := by omega
    exact Nat.mul_le_mul_right _ this
  have h := hN₀ N hN (CSampConstr g 1 s lset) (CSampResv g 1 s lset) hcard
    (csampConstrOrder (g := g) (r := 1) (s := s) (lset := lset))
    (fun R => ⟨csampRowOrder_pos R.1, csampRowOrder_le R.1⟩)
    (csampConstrValue α mm y) (fun R => csampRowValue α mm R.1 y) hrow D₀ 1 hD1 hD le_rfl
    (by rw [Nat.cast_one]; exact Real.one_le_rpow hN1 (by positivity))
    U hU cw hcw 0 (by simp) a ha
  have e1 : (if (0 : ℚ).den = 1 ∧ a = 0 then (1 : ℂ) else 0) = if a = 0 then 1 else 0 := by
    simp
  rw [e1] at h
  refine le_trans (le_of_eq ?_) h
  congr 3
  funext u
  rw [Rat.cast_zero, zero_add]
  unfold mixedsW csampRowWeight
  rw [mixeds_weight_bridge cw N s _ _ D₀ hD1 u]

/-! ## The weighted translation -/

set_option maxHeartbeats 1000000 in
/-- Paper: eq. `cllt:jointtrans` (with the positive measure of total mass at most two) for the
weight `mixedsW` and the step `d = B_p D₀ u`: for `|F| ≤ 1` and an interval `[A₀, A₀ + L)`,
`L ≤ Y`, `(1/Y) ∑_y F(y) = (1/Y) ∑*_y 𝔼_u 𝒲(y,u) 𝔼_{x,t} F(y + x + B_p D₀ u t) + O(N^{-2})`
when the exceptional `y` (those failing row independence) number `O(Y N^{-10K})`, under
`B_p ≤ N²`, `T ≤ N`, `D₀ ≤ N^{2r+s+3}`, `U ≥ N^{K^{11}}` and
`N^K(N² + B_p D₀ U T) ≤ C_t N^{-2} Y`. Copy of `PisotNumeration.csamp_weighted_translation`. -/
theorem mixeds_translation (r s : ℕ) (hs : 1 ≤ s) {Cb Ct : ℝ} (hCb : 0 ≤ Cb) (hCt : 0 ≤ Ct) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin 1 → ℝ) (mm : Fin g → ℤ)
        (Y : ℝ) (A₀ : ℤ) (L : ℕ), (L : ℝ) ≤ Y →
      ∀ U T Bp D₀ : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ U → 1 ≤ T → (Bp : ℝ) ≤ N ^ 2 →
        (T : ℝ) ≤ N → 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * r + s + 3 : ℕ) : ℝ) →
        N ^ (mixedK r s : ℝ) * (N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * T) ≤ Ct * N ^ (-2 : ℝ) * Y →
      ∀ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Cb * Y * N ^ (-(10 * (mixedK r s : ℝ))) →
        (∀ n < L, A₀ + n ∉ bad →
          CSampRowIndep g 1 s lset α mm N (mixedK r s) ((A₀ + n : ℤ) : ℝ)) →
      ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
        ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
            ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
              csampLocalMean U ⌊N ^ 2⌋₊ T (Bp * D₀)
                (fun u => mixedsW g s lset 1 N D₀ α mm ((A₀ + n : ℤ) : ℝ) u) F
                (A₀ + n)‖ ≤ C * N ^ (-2 : ℝ) ∧
        Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          cupRealMean U (fun u => mixedsW g s lset 1 N D₀ α mm ((A₀ + n : ℤ) : ℝ) u)
          ≤ 2 := by
  obtain ⟨N₁, hres⟩ := mixeds_mean r s hs
  obtain ⟨-, hk5, -⟩ := mixeds_K_facts r s
  set K : ℕ := mixedK r s with hKdef
  set A : ℕ := 100 * (s + 5) with hAdef
  set nT : ℕ := s * (2 * 1 * (s + 1) ^ 2) with hnT
  set cm : ℝ := (s * (s + 1) : ℝ) * 4 ^ s with hcm
  set cE : ℝ := (nT : ℝ) * 6 ^ nT * cm with hcE
  have hA500 : (500 : ℝ) ≤ A := by
    have : 500 ≤ A := by rw [hAdef]; omega
    exact_mod_cast this
  have hA' : (3 : ℝ) - A < 0 := by linarith
  have hA'' : (3 : ℝ) - A < -2 := by linarith
  have ev := (eventually_ge_atTop (4 : ℝ)).and <| (eventually_ge_atTop N₁).and <|
    (csamp_ev_mul_le (3 * cm) (p := 3 - (A : ℝ)) (q := 0) hA').and <|
    csamp_ev_mul_le cE hA''
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ev
  refine ⟨3 + 4 * Cb + 2 * Ct, N₀, by positivity, fun N hN g hg lset α mm Y A₀ L hLY U T Bp D₀
    hU hT1 hBpN hTN hD1 hD hbudget bad hbad hindep F hF => ?_⟩
  obtain ⟨hN4, hNN₁, hε3, hεE⟩ := hN₀ N hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  rw [Real.rpow_zero] at hε3
  have hεm : cm * N ^ (3 - (A : ℝ)) ≤ 1 / 3 := by linarith
  have hA3 : 3 ≤ A := by rw [hAdef]; omega
  -- sizes
  set N2 : ℕ := ⌊N ^ 2⌋₊ with hN2
  have hN2le : (N2 : ℝ) ≤ N ^ 2 := Nat.floor_le (by positivity)
  have hN2pos : 1 ≤ N2 := by
    have : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN1
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have := Nat.floor_eq_zero.mp h0; linarith
  have hU1' : (1 : ℝ) ≤ U := (Real.one_le_rpow hN1 (by positivity)).trans hU
  have hU1 : 1 ≤ U := by exact_mod_cast hU1'
  have : Nonempty (Fin U) := ⟨⟨0, hU1⟩⟩
  have : Nonempty (Fin N2) := ⟨⟨0, hN2pos⟩⟩
  have : Nonempty (Fin T) := ⟨⟨0, hT1⟩⟩
  -- the weights
  set p := (FiniteLaw.uniform (Fin U)).prod ((FiniteLaw.uniform (Fin N2)).prod
    (FiniteLaw.uniform (Fin T))) with hp
  let W : ℤ → Fin U × Fin N2 × Fin T → ℝ := fun n i =>
    mixedsW g s lset 1 N D₀ α mm (n : ℝ) ((i.1 : ℕ) + 1 : ℤ)
  let W₂ : ℤ → Fin U × Fin N2 × Fin T → ℝ := fun n i =>
    mixedsW g s lset 2 N D₀ α mm (n : ℝ) ((i.1 : ℕ) + 1 : ℤ)
  let shift : Fin U × Fin N2 × Fin T → ℤ := fun i =>
    ((i.2.1 : ℕ) + 1 : ℤ) + ((Bp * D₀ : ℕ) : ℤ) * ((i.1 : ℕ) + 1 : ℤ) * ((i.2.2 : ℕ) + 1 : ℤ)
  set M : ℝ := N ^ (K : ℝ) with hM
  set ordC := csampConstrOrder (g := g) (r := 1) (s := s) (lset := lset) with hordC
  have hord : ∀ R, ordC R ≤ s := fun R => csampRowOrder_le R.1
  have hcardT : Fintype.card (CSampTent ordC) ≤ nT :=
    (csamp_card_tent_le s ordC hord).trans (Nat.mul_le_mul_left s (csamp_card_constr_le hg))
  have hWle : ∀ cw : ℝ, 1 ≤ cw → ∀ y : ℝ, ∀ u : ℤ,
      mixedsW g s lset cw N D₀ α mm y u ≤ M := fun cw hcw y u =>
    mixedsW_le hg r s lset hcw hN1 D₀ α mm y u
  have hW0 : ∀ cw : ℝ, 1 ≤ cw → ∀ y : ℝ, ∀ u : ℤ,
      0 ≤ mixedsW g s lset cw N D₀ α mm y u := fun cw hcw y u =>
    mixedsW_nonneg (by linarith) hN0 D₀ α mm y u
  -- the movement constant
  set ε : ℝ := (Fintype.card (CSampTent ordC) : ℝ) * 6 ^ Fintype.card (CSampTent ordC) *
    (cm * N ^ (3 - (A : ℝ))) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hεN : ε ≤ N ^ (-2 : ℝ) := by
    refine le_trans ?_ hεE
    rw [hεdef, hcE]
    have h6 : (6 : ℝ) ^ Fintype.card (CSampTent ordC) ≤ 6 ^ nT :=
      pow_le_pow_right₀ (by norm_num) hcardT
    have hc : (Fintype.card (CSampTent ordC) : ℝ) ≤ nT := by exact_mod_cast hcardT
    have hpos : 0 ≤ cm * N ^ (3 - (A : ℝ)) := by positivity
    calc (Fintype.card (CSampTent ordC) : ℝ) * 6 ^ Fintype.card (CSampTent ordC) *
          (cm * N ^ (3 - (A : ℝ)))
        ≤ (nT : ℝ) * 6 ^ nT * (cm * N ^ (3 - (A : ℝ))) := by gcongr
      _ = (nT : ℝ) * 6 ^ nT * cm * N ^ (3 - (A : ℝ)) := by ring
  -- the shift bound
  set Rs : ℝ := N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * T with hRs
  have hshift : ∀ i, ((shift i).natAbs : ℝ) ≤ Rs := by
    intro i
    have hx : ((i.2.1 : ℕ) + 1 : ℝ) ≤ N ^ 2 := by
      have : (i.2.1 : ℕ) + 1 ≤ N2 := i.2.1.2
      exact (by exact_mod_cast this : ((i.2.1 : ℕ) + 1 : ℝ) ≤ N2).trans hN2le
    have hu : ((i.1 : ℕ) + 1 : ℝ) ≤ U := by exact_mod_cast i.1.2
    have ht : ((i.2.2 : ℕ) + 1 : ℝ) ≤ T := by exact_mod_cast i.2.2.2
    have hnn : 0 ≤ shift i := by positivity
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast hnn)]
    simp only [shift]
    push_cast
    have : ((Bp : ℝ) * D₀) * ((i.1 : ℕ) + 1) * ((i.2.2 : ℕ) + 1) ≤ ((Bp : ℝ) * D₀) * U * T := by
      gcongr
    push_cast at hRs
    linarith
  -- the movement hypothesis
  have hmove : ∀ n i, |W (n + shift i) i - W n i| ≤ ε * W₂ n i := by
    intro n i
    have hx : |(((i.2.1 : ℕ) + 1 : ℤ) : ℝ)| ≤ N ^ 2 := by
      have : (i.2.1 : ℕ) + 1 ≤ N2 := i.2.1.2
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact (by exact_mod_cast this : ((i.2.1 : ℕ) + 1 : ℝ) ≤ N2).trans hN2le
    have hDt : |(((Bp : ℤ) * ((i.2.2 : ℕ) + 1 : ℤ) : ℤ) : ℝ)| ≤ N ^ 3 := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      have ht : ((i.2.2 : ℕ) + 1 : ℝ) ≤ N :=
        (by exact_mod_cast i.2.2.2 : ((i.2.2 : ℕ) + 1 : ℝ) ≤ T).trans hTN
      calc (Bp : ℝ) * ((i.2.2 : ℕ) + 1) ≤ N ^ 2 * N := by gcongr
        _ = N ^ 3 := by ring
    have h := csamp_rowWeight_move (lset := lset) hN1 hA3 α mm (n : ℝ)
      ((i.2.1 : ℕ) + 1 : ℤ) (Bp : ℤ) ((i.2.2 : ℕ) + 1 : ℤ) ((D₀ : ℤ) * ((i.1 : ℕ) + 1 : ℤ))
      hx hDt hεm
    have hcast : ((n + shift i : ℤ) : ℝ) = (n : ℝ) + ((((i.2.1 : ℕ) + 1 : ℤ) + (Bp : ℤ) *
        ((D₀ : ℤ) * ((i.1 : ℕ) + 1 : ℤ)) * ((i.2.2 : ℕ) + 1 : ℤ) : ℤ) : ℝ) := by
      simp only [shift]; push_cast; ring
    simp only [W, W₂, mixedsW]
    rw [hcast]
    exact h
  -- the weight means at good points
  set η : ℝ := N ^ (-(20 * (K : ℝ))) with hη
  have hη0 : 0 ≤ η := by positivity
  have hmeanW : ∀ cw : ℝ, cw = 1 ∨ cw = 2 → ∀ n < L, A₀ + n ∉ bad →
      |cupRealMean U (fun u => mixedsW g s lset cw N D₀ α mm ((A₀ + n : ℤ) : ℝ) u) - 1|
        ≤ η := by
    intro cw hcw n hn hgood
    have h := hres N hNN₁ g hg lset α mm ((A₀ + n : ℤ) : ℝ) (hindep n hn hgood) D₀ hD1 hD U hU
      cw hcw 0 (fun i => by simp only [Pi.zero_apply, Int.cast_zero, abs_zero]; positivity)
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
      eR_eq_e, e_zero, mul_one, ite_true] at h
    rw [csamp_intervalMean_one, csamp_cupMean_ofReal, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  set badN := (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad) with hbadN
  have hmean : ∀ n ∈ Finset.range L, n ∉ badN → |p.real (W (A₀ + n)) - 1| ≤ η := by
    intro n hn hnb
    have hgood : A₀ + n ∉ bad := fun h => hnb (Finset.mem_filter.mpr ⟨hn, h⟩)
    rw [csamp_prod_real_fst U N2 T (fun u => mixedsW g s lset 1 N D₀ α mm
      ((A₀ + n : ℤ) : ℝ) u)]
    exact hmeanW 1 (Or.inl rfl) n (Finset.mem_range.mp hn) hgood
  have hmean₂ : ∀ n ∈ Finset.range L, n ∉ badN → p.real (W₂ (A₀ + n)) ≤ 1 + η := by
    intro n hn hnb
    have hgood : A₀ + n ∉ bad := fun h => hnb (Finset.mem_filter.mpr ⟨hn, h⟩)
    rw [csamp_prod_real_fst U N2 T (fun u => mixedsW g s lset 2 N D₀ α mm
      ((A₀ + n : ℤ) : ℝ) u)]
    have := hmeanW 2 (Or.inr rfl) n (Finset.mem_range.mp hn) hgood
    linarith [le_abs_self (cupRealMean U (fun u => mixedsW g s lset 2 N D₀ α mm
      ((A₀ + n : ℤ) : ℝ) u) - 1)]
  have hMpos : 0 ≤ M := by positivity
  have hE := weighted_translation_with_exceptions p A₀ L W W₂ F shift badN hMpos hε0 hη0
    (fun n i => hW0 1 le_rfl _ _) (fun n i => hWle 1 le_rfl _ _)
    (fun n i => hWle 2 (by norm_num) _ _) hF hshift hmove hmean hmean₂
  rw [show Finset.range L ∩ badN = badN from Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    at hE
  -- the local means
  have hLM : ∀ m : ℕ, p.complex (fun i => (W (A₀ + m) i : ℂ) * F (A₀ + m + shift i)) =
      csampLocalMean U N2 T (Bp * D₀)
        (fun u => mixedsW g s lset 1 N D₀ α mm ((A₀ + m : ℤ) : ℝ) u) F (A₀ + m) :=
    fun m => csamp_prod_complex_localMean U N2 T (Bp * D₀) _ F (A₀ + m)
  have hLMb : ∀ m : ℕ, ‖csampLocalMean U N2 T (Bp * D₀)
      (fun u => mixedsW g s lset 1 N D₀ α mm ((A₀ + m : ℤ) : ℝ) u) F (A₀ + m)‖ ≤ M := by
    intro m
    rw [← hLM m]
    refine p.norm_complex_le_const _ M fun i => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 1 le_rfl _ _)]
    calc W (A₀ + m) i * ‖F (A₀ + m + shift i)‖ ≤ M * 1 :=
          mul_le_mul (hWle 1 le_rfl _ _) (hF _) (norm_nonneg _) hMpos
      _ = M := mul_one M
  set good := (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad) with hgood
  set LMf : ℕ → ℂ := fun m => csampLocalMean U N2 T (Bp * D₀)
    (fun u => mixedsW g s lset 1 N D₀ α mm ((A₀ + m : ℤ) : ℝ) u) F (A₀ + m) with hLMf
  have hSall : intervalSum A₀ L (fun n => p.complex (fun i => (W n i : ℂ) * F (n + shift i))) =
      ∑ m ∈ good, LMf m + ∑ m ∈ badN, LMf m := by
    unfold intervalSum
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
    exact Finset.sum_congr rfl fun m _ => hLM m
  have hSbad : ‖∑ m ∈ badN, LMf m‖ ≤ (badN.card : ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ badN, ‖LMf m‖ ≤ ∑ _m ∈ badN, M := Finset.sum_le_sum fun m _ => hLMb m
      _ = (badN.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the case of an empty interval
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · subst hL0
    refine ⟨?_, ?_⟩
    · simp only [intervalSum, Finset.range_zero, Finset.sum_empty, Finset.filter_empty, good,
        mul_zero, sub_zero, norm_zero]
      positivity
    · simp [good]
  have hYpos : 0 < Y := lt_of_lt_of_le (by exact_mod_cast hLpos) hLY
  set b : ℝ := (badN.card : ℝ) with hbdef
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  -- powers of `N`
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hk5
  have hq2 : N ^ (-(10 * (K : ℝ))) ≤ N ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hη2 : η ≤ N ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hqM : N ^ (-(10 * (K : ℝ))) * M ≤ N ^ (-2 : ℝ) := by
    rw [hM, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hN2' : N ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hη1 : η ≤ 1 := hη2.trans hN2'
  have hq0 : 0 ≤ N ^ (-(10 * (K : ℝ))) := by positivity
  have hN20 : 0 ≤ N ^ (-2 : ℝ) := by positivity
  -- the error terms
  have f1 : (L : ℝ) * η ≤ Y * N ^ (-2 : ℝ) := mul_le_mul hLY hη2 hη0 hYpos.le
  have f3 : b ≤ Cb * Y * N ^ (-2 : ℝ) := hbad.trans (mul_le_mul_of_nonneg_left hq2 (by positivity))
  have f2 : b * M ≤ Cb * Y * N ^ (-2 : ℝ) := by
    calc b * M ≤ Cb * Y * N ^ (-(10 * (K : ℝ))) * M := mul_le_mul_of_nonneg_right hbad hMpos
      _ = Cb * Y * (N ^ (-(10 * (K : ℝ))) * M) := by ring
      _ ≤ Cb * Y * N ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hqM (by positivity)
  have f4 : 2 * Rs * M ≤ 2 * (Ct * N ^ (-2 : ℝ) * Y) := by
    have : M * Rs ≤ Ct * N ^ (-2 : ℝ) * Y := by
      calc M * Rs = N ^ (K : ℝ) * (N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * T) := by rw [hM, hRs]
        _ ≤ _ := hbudget
    calc 2 * Rs * M = 2 * (M * Rs) := by ring
      _ ≤ 2 * (Ct * N ^ (-2 : ℝ) * Y) := mul_le_mul_of_nonneg_left this (by norm_num)
  have f5 : ε * ((L : ℝ) * (1 + η)) ≤ N ^ (-2 : ℝ) * (Y * 2) :=
    mul_le_mul hεN (mul_le_mul hLY (by linarith) (by positivity) hYpos.le)
      (by positivity) hN20
  have f6 : ε * (b * M) ≤ Cb * Y * N ^ (-2 : ℝ) := by
    have hε1 : ε ≤ 1 := hεN.trans hN2'
    calc ε * (b * M) ≤ 1 * (b * M) := mul_le_mul_of_nonneg_right hε1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact f2
  refine ⟨?_, ?_⟩
  · -- the translation identity
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYpos]
    have hsplit : intervalSum A₀ L F - ∑ m ∈ good, LMf m =
        (intervalSum A₀ L F - intervalSum A₀ L
          (fun n => p.complex (fun i => (W n i : ℂ) * F (n + shift i)))) +
        ∑ m ∈ badN, LMf m := by
      rw [hSall]; ring
    rw [hsplit]
    rw [inv_mul_le_iff₀ hYpos]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add hE hSbad).trans ?_
    have hE' : (L : ℝ) * η + b * (M + 1) + 2 * Rs * M + ε * ((L : ℝ) * (1 + η) + b * M) + b * M ≤
        Y * ((3 + 4 * Cb + 2 * Ct) * N ^ (-2 : ℝ)) := by
      have e1 : (L : ℝ) * η + b * (M + 1) + 2 * Rs * M + ε * ((L : ℝ) * (1 + η) + b * M) + b * M =
          (L : ℝ) * η + b * M + b + 2 * Rs * M + ε * ((L : ℝ) * (1 + η)) + ε * (b * M) + b * M := by
        ring
      rw [e1]
      have h := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add f1 f2) f3) f4) f5) f6) f2
      refine h.trans (le_of_eq ?_)
      ring
    exact hE'
  · -- the total mass
    rw [inv_mul_le_iff₀ hYpos]
    calc ∑ n ∈ good, cupRealMean U
          (fun u => mixedsW g s lset 1 N D₀ α mm ((A₀ + n : ℤ) : ℝ) u)
        ≤ ∑ _n ∈ good, (1 + η) := Finset.sum_le_sum fun n hn => by
          have hn' := Finset.mem_filter.mp hn
          have := hmeanW 1 (Or.inl rfl) n (Finset.mem_range.mp hn'.1) hn'.2
          linarith [le_abs_self (cupRealMean U (fun u => mixedsW g s lset 1 N D₀ α mm
            ((A₀ + n : ℤ) : ℝ) u) - 1)]
      _ = (good.card : ℝ) * (1 + η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * 2 := by
          have hc : (good.card : ℝ) ≤ L := by
            have := Finset.card_filter_le (Finset.range L) (fun n : ℕ => A₀ + (n : ℤ) ∉ bad)
            rw [Finset.card_range] at this
            exact_mod_cast this
          exact mul_le_mul hc (by linarith) (by positivity) (Nat.cast_nonneg _)
      _ ≤ Y * 2 := by linarith

open Classical in
/-- Paper: `cllt:jointtrans` from a row-independence count: if at most `L N^{−10K}` of the
`y ∈ [A₀, A₀ + L)` fail `c:row-independence`, the weighted translation holds with the failures as
exceptional set. Copy of `PisotNumeration.csmp2_translation_of_count`. -/
theorem mixeds_translation_of_count (r s : ℕ) (hs : 1 ≤ s) {Ct : ℝ} (hCt : 0 ≤ Ct) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin 1 → ℝ) (mm : Fin g → ℤ)
        (Y : ℝ) (A₀ : ℤ) (L : ℕ), (L : ℝ) ≤ Y →
        (((Finset.range L).filter (fun n : ℕ =>
          ¬ CSampRowIndep g 1 s lset α mm N (mixedK r s) ((A₀ + n : ℤ) : ℝ))).card : ℝ) ≤
            L * N ^ (-(10 * (mixedK r s : ℝ))) →
      ∀ U T Bp D₀ : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ U → 1 ≤ T → (Bp : ℝ) ≤ N ^ 2 →
        (T : ℝ) ≤ N → 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * r + s + 3 : ℕ) : ℝ) →
        N ^ (mixedK r s : ℝ) * (N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * T) ≤ Ct * N ^ (-2 : ℝ) * Y →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * N ^ (-(10 * (mixedK r s : ℝ))) ∧
        (∀ n < L, A₀ + n ∉ bad →
          CSampRowIndep g 1 s lset α mm N (mixedK r s) ((A₀ + n : ℤ) : ℝ)) ∧
        ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
                csampLocalMean U ⌊N ^ 2⌋₊ T (Bp * D₀)
                  (fun u => mixedsW g s lset 1 N D₀ α mm ((A₀ + n : ℤ) : ℝ) u) F
                  (A₀ + n)‖ ≤ C * N ^ (-2 : ℝ) ∧
          Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
            cupRealMean U (fun u => mixedsW g s lset 1 N D₀ α mm ((A₀ + n : ℤ) : ℝ) u) ≤ 2 := by
  classical
  obtain ⟨C, N₁, hC, hwt⟩ := mixeds_translation r s hs (Cb := 1) zero_le_one hCt
  refine ⟨C, max N₁ 1, hC, le_max_right _ _, fun N hN' g hg lset α mm Y A₀ L hLY hcount U T Bp D₀
    hU hT hBpN hTN hD1 hD hbud => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := le_of_max_le_right hN'
  set badn := (Finset.range L).filter (fun n : ℕ =>
    ¬ CSampRowIndep g 1 s lset α mm N (mixedK r s) ((A₀ + n : ℤ) : ℝ)) with hbadn
  have hfil : (Finset.range L).filter (fun n : ℕ =>
      A₀ + (n : ℤ) ∈ badn.image (fun n : ℕ => A₀ + (n : ℤ))) = badn := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hn, m, hm, hmn⟩
      have : m = n := by exact_mod_cast add_left_cancel hmn
      subst this
      exact hm
    · intro hn
      exact ⟨(Finset.mem_range.mp (Finset.mem_filter.mp hn).1), n, hn, rfl⟩
  have hcnt : (((Finset.range L).filter (fun n : ℕ =>
      A₀ + (n : ℤ) ∈ badn.image (fun n : ℕ => A₀ + (n : ℤ)))).card : ℝ) ≤
      Y * N ^ (-(10 * (mixedK r s : ℝ))) := by
    rw [hfil]
    refine hcount.trans ?_
    exact mul_le_mul_of_nonneg_right hLY (Real.rpow_nonneg (by linarith) _)
  have hindep : ∀ n < L, A₀ + n ∉ badn.image (fun n : ℕ => A₀ + (n : ℤ)) →
      CSampRowIndep g 1 s lset α mm N (mixedK r s) ((A₀ + n : ℤ) : ℝ) := by
    intro n hnL hn
    by_contra h
    exact hn (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnL, h⟩, rfl⟩)
  refine ⟨badn.image (fun n : ℕ => A₀ + (n : ℤ)), hcnt, hindep, fun F hF => ?_⟩
  exact hwt N (le_of_max_le_left hN') g hg lset α mm Y A₀ L hLY U T Bp D₀ hU hT hBpN hTN hD1 hD
    hbud _ (by rw [one_mul]; exact hcnt) hindep F hF

/-- The Liouville bound of the Zeckendorf row `1/φ` (`a ≡ 1`, bounded by `A = 1`). -/
theorem mixeds_liouville :
    ∀ k : Fin 1 → ℤ, k ≠ 0 →
      1 / (4 * ((1 : ℕ) + 1 : ℝ)) ≤
        circleNorm (∑ c, (k c : ℝ) * costsAlpha mixedZeckA c) * ‖k‖ ^ 1 :=
  costs_liouville mixedZeckA_bounded

open Classical in
/-- Paper: `c:row-independence` and `cllt:jointtrans` combined, Type I, Zeckendorf row. -/
theorem mixeds_typeI_translation (r s : ℕ) (hs : 1 ≤ s) {Ct : ℝ} (hCt : 0 ≤ Ct) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ N : ℝ, N₀ ≤ N → ∀ (Y : ℝ) (A₀ : ℤ) (L : ℕ),
      N ^ ((mixedK r s : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
      ∀ U T Bp D₀ : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ U → 1 ≤ T → (Bp : ℝ) ≤ N ^ 2 →
        (T : ℝ) ≤ N → 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * r + s + 3 : ℕ) : ℝ) →
        N ^ (mixedK r s : ℝ) * (N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * T) ≤ Ct * N ^ (-2 : ℝ) * Y →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * N ^ (-(10 * (mixedK r s : ℝ))) ∧
        (∀ n < L, A₀ + n ∉ bad → CSampRowIndep 1 1 s {s} (costsAlpha mixedZeckA)
          (fun _ => (1 : ℤ)) N (mixedK r s) ((A₀ + n : ℤ) : ℝ)) ∧
        ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
                csampLocalMean U ⌊N ^ 2⌋₊ T (Bp * D₀)
                  (fun u => mixedsW 1 s {s} 1 N D₀ (costsAlpha mixedZeckA) (fun _ => (1 : ℤ))
                    ((A₀ + n : ℤ) : ℝ) u) F (A₀ + n)‖ ≤ C * N ^ (-2 : ℝ) ∧
          Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
            cupRealMean U (fun u => mixedsW 1 s {s} 1 N D₀ (costsAlpha mixedZeckA)
              (fun _ => (1 : ℤ)) ((A₀ + n : ℤ) : ℝ) u) ≤ 2 := by
  obtain ⟨C, N₁, hC, -, htr⟩ := mixeds_translation_of_count r s hs hCt
  obtain ⟨N₂, hind⟩ := csamp_row_independence_typeI 1 s (mixedK r s) hs (mixeds_K_facts r s).2.2
    (costsAlpha mixedZeckA) (by positivity : (0 : ℝ) < 1 / (4 * ((1 : ℕ) + 1 : ℝ)))
    mixeds_liouville
  refine ⟨C, max N₁ N₂, hC, fun N hN Y A₀ L hLN hLY U T Bp D₀ hU hT hBpN hTN hD1 hD hbud => ?_⟩
  have hcount := hind N (le_of_max_le_right hN) L hLN A₀
  exact htr N (le_of_max_le_left hN) 1 (by norm_num) {s} (costsAlpha mixedZeckA)
    (fun _ => (1 : ℤ)) Y A₀ L hLY hcount U T Bp D₀ hU hT hBpN hTN hD1 hD hbud

open Classical in
/-- Paper: `c:row-independence` and `cllt:jointtrans` combined, Type II, Zeckendorf row: for
`M ≥ N^{K^{11}}` all but `M² N^{−10K}` of the pairs `(n₁, n₂) ∈ [0, M)²` (multipliers
`m_i = B_m + n_i`) are good, and at a good pair every interval `[A₀, A₀ + L)` with
`N^{K^{11}} ≤ L ≤ Y` has an exceptional set of at most `Y N^{−10K}` integers off which the rows
`ℬ_2` are independent and the weighted translation holds. -/
theorem mixeds_typeII_translation (r s : ℕ) (hs : 1 ≤ s) {Ct : ℝ} (hCt : 0 ≤ Ct) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ N : ℝ, N₀ ≤ N → ∀ M : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ M →
      ∀ Bm : ℤ,
      ∃ good : Finset (ℕ × ℕ), good ⊆ Finset.range M ×ˢ Finset.range M ∧
        (((Finset.range M ×ˢ Finset.range M) \ good).card : ℝ) ≤
          (M : ℝ) ^ 2 * N ^ (-(10 * (mixedK r s : ℝ))) ∧
      ∀ n ∈ good, ∀ (Y : ℝ) (A₀ : ℤ) (L : ℕ), N ^ ((mixedK r s : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
      ∀ U T Bp D₀ : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ U → 1 ≤ T → (Bp : ℝ) ≤ N ^ 2 →
        (T : ℝ) ≤ N → 1 ≤ D₀ → (D₀ : ℝ) ≤ N ^ ((2 * r + s + 3 : ℕ) : ℝ) →
        N ^ (mixedK r s : ℝ) * (N ^ 2 + ((Bp * D₀ : ℕ) : ℝ) * U * T) ≤ Ct * N ^ (-2 : ℝ) * Y →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Y * N ^ (-(10 * (mixedK r s : ℝ))) ∧
        (∀ n' < L, A₀ + n' ∉ bad →
          CSampRowIndep 2 1 s (Finset.Icc 1 s) (costsAlpha mixedZeckA) (csmp2Mult Bm n) N
            (mixedK r s) ((A₀ + n' : ℤ) : ℝ)) ∧
        ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
          ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
              ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
                csampLocalMean U ⌊N ^ 2⌋₊ T (Bp * D₀)
                  (fun u => mixedsW 2 s (Finset.Icc 1 s) 1 N D₀ (costsAlpha mixedZeckA)
                    (csmp2Mult Bm n) ((A₀ + n' : ℤ) : ℝ) u) F (A₀ + n')‖ ≤
                C * N ^ (-2 : ℝ) ∧
          Y⁻¹ * ∑ n' ∈ (Finset.range L).filter (fun n' : ℕ => A₀ + (n' : ℤ) ∉ bad),
            cupRealMean U (fun u => mixedsW 2 s (Finset.Icc 1 s) 1 N D₀ (costsAlpha mixedZeckA)
              (csmp2Mult Bm n) ((A₀ + n' : ℤ) : ℝ) u) ≤ 2 := by
  obtain ⟨C, N₁, hC, -, htr⟩ := mixeds_translation_of_count r s hs hCt
  obtain ⟨N₂, hind⟩ := csmp2_row_independence_typeII 1 s (mixedK r s) hs
    (mixeds_K_facts r s).2.2 (costsAlpha mixedZeckA)
    (by positivity : (0 : ℝ) < 1 / (4 * ((1 : ℕ) + 1 : ℝ))) mixeds_liouville
  refine ⟨C, max N₁ N₂, hC, fun N hN M hM Bm => ?_⟩
  set sq := Finset.range M ×ˢ Finset.range M
  refine ⟨sq.filter (fun n => ∀ L : ℕ, N ^ ((mixedK r s : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
      (((Finset.range L).filter (fun n' : ℕ =>
        ¬ CSampRowIndep 2 1 s (Finset.Icc 1 s) (costsAlpha mixedZeckA)
          (csmp2Mult Bm n) N (mixedK r s) ((A₀ + n' : ℤ) : ℝ))).card : ℝ) ≤
        L * N ^ (-(10 * (mixedK r s : ℝ)))), Finset.filter_subset _ _, ?_, ?_⟩
  · rw [← Finset.filter_not]
    exact hind N (le_of_max_le_right hN) M hM Bm
  · intro n hn Y A₀ L hLN hLY U T Bp D₀ hU hT hBpN hTN hD1 hD hbud
    have hcount := (Finset.mem_filter.mp hn).2 L hLN A₀
    exact htr N (le_of_max_le_left hN) 2 le_rfl (Finset.Icc 1 s) (costsAlpha mixedZeckA)
      (csmp2Mult Bm n) Y A₀ L hLY hcount U T Bp D₀ hU hT hBpN hTN hD1 hD hbud

end GelfondSarnak.LocalLaws
