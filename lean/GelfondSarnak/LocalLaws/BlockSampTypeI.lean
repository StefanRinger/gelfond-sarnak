import GelfondSarnak.LocalLaws.BlockSampTC
import GelfondSarnak.PisotNumeration.COstSTypeIm

/-!
# Block sampling: Type I

Paper, proof of Proposition `c:ostrowski-sampling`, Type I (`g = 1`, `1 ≤ m_1 ≤ X^{2b}`,
`Y = X/m_1`, `N = Y^{ζ_1}`), for `a ≡ 1`, `S = {0}` and the block score, with the prescription
expansion of Section `cllt:block-transfer`. Copy of `PisotNumeration.COst.costs_typeI_long` and
`PisotNumeration.COst.costs_typeI` (files `PisotNumeration/COstSTypeI.lean`, `PisotNumeration/COstSTypeIm.lean`); the
boxes, the translation, the four tests and the counts of the grid-bad points and of the high-word
changes are imported unchanged.

New ingredients:

* `bsamp_copy_F`: one group of the product is `f(m_i y)` for `f = cnegF (blockScore m F) P {0}`
  (copy of `costs_copy_F`);
* `bsamp_top_of_value`: the high words have length at least `m`: the values at the box points
  are `≥ X^s/(2B)` (lower polynomial bound `bsamp_polyR_ge`, copy of `cnegT_polyR_ge`), and
  `F_{h_{J_t} + m} ≤ 2^{m+1} Q^{J_t} ≤ 2^{m+1} X^s Y^{-1/100}`;
* `bsamp_card_le`: at most `16^{m(M+1)}` prescriptions;
* `bsamp_typeI_long`, `bsamp_typeI`: the error is `(K + 1)` times the error of
  `costs_typeI_long`, with `K = 16^{m(M+1)}` independent of `X`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic Finset Filter

/-! ### Auxiliary lemmas -/

/-- Copy of `LocalLaws.bc_top_ge` (file `LocalLaws/BlockCentralC.lean`). -/
theorem bsamp_top_ge {y h : ℕ} (hy : Nat.fib h ≤ y) : h ≤ fibTop y := by
  by_contra hc
  push Not at hc
  have hlt : y < Nat.fib (fibTop y + 1) := (fib_lt_fib_iff (by omega)).2 fun i hi => by
    rw [fibDigit_eq_zero]; intro hm; have := fib_zeck_le_top hm; omega
  have := Nat.fib_mono (show fibTop y + 1 ≤ h by omega)
  omega

/-- Copy of `PisotNumeration.cnegT_polyR_ge` (file `PisotNumeration/CNegTCell.lean`): a lower bound for
`csmp2PolyR` with positive integral leading coefficient. -/
theorem bsamp_polyR_ge {s : ℕ} (hs : 1 ≤ s) {a : ℕ → ℤ} {Bp : ℕ} (hBp : 0 < Bp) {Ca : ℝ}
    (ha : ∀ l ≤ s, |(a l : ℝ)| ≤ Ca) (has : 0 < a s) {x : ℝ} (hx : 1 + 2 * s * Ca ≤ x) :
    x ^ s / (2 * Bp) ≤ csmp2PolyR s a Bp x := by
  unfold csmp2PolyR
  have hB : (0 : ℝ) < Bp := by exact_mod_cast hBp
  have hCa : 0 ≤ Ca := (abs_nonneg _).trans (ha 0 (Nat.zero_le _))
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hx1 : 1 ≤ x := by nlinarith
  have hx0 : 0 ≤ x := by linarith
  rw [Finset.sum_range_succ, div_le_div_iff₀ (by positivity) hB]
  have hlow : -(s * Ca * x ^ (s - 1)) ≤ ∑ l ∈ Finset.range s, (a l : ℝ) * x ^ l := by
    have : ∀ l ∈ Finset.range s, -(Ca * x ^ (s - 1)) ≤ (a l : ℝ) * x ^ l := by
      intro l hl
      have hl' : l < s := Finset.mem_range.mp hl
      have h1 : |(a l : ℝ) * x ^ l| ≤ Ca * x ^ (s - 1) := by
        rw [abs_mul, abs_pow, abs_of_nonneg hx0]
        exact mul_le_mul (ha l hl'.le) (pow_le_pow_right₀ hx1 (by omega)) (by positivity) hCa
      linarith [neg_abs_le ((a l : ℝ) * x ^ l)]
    have h2 := Finset.sum_le_sum this
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    linarith
  have has1 : (1 : ℝ) ≤ a s := by exact_mod_cast has
  have hxs : x ^ s = x * x ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hxs0 : 0 ≤ x ^ (s - 1) := by positivity
  have h1 : 2 * s * Ca * x ^ (s - 1) ≤ x ^ s := by
    rw [hxs]; exact mul_le_mul_of_nonneg_right (by linarith) hxs0
  have h2 : x ^ s ≤ (a s : ℝ) * x ^ s := le_mul_of_one_le_left (by positivity) has1
  nlinarith

theorem bsamp_blockF_zero (m : ℕ) (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) : blockF m F 0 = 0 := by
  have h0 : fibTop 0 = 1 := by unfold fibTop; simp
  unfold blockF
  rw [h0]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  omega

theorem bsamp_blockScore_eq (m : ℕ) (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (w : ℤ) :
    blockScore m F w = blockF m F w.toNat := by
  unfold blockScore
  split_ifs with h
  · rfl
  · rw [Int.toNat_of_nonpos (by omega), bsamp_blockF_zero m hm F]

theorem bsamp_ccharEnum_zero (j : Fin ({0} : Finset ℕ).card) : ccharEnum ({0} : Finset ℕ) j = 0 := by
  have := csmp4_ccharEnum_mem ({0} : Finset ℕ) j
  simpa using this

/-- Paper: c:ostrowski-sampling. Copy of `PisotNumeration.COst.costs_copy_F` for the block score at
`S = {0}`: one group of the product is `f(m_i y)`. -/
theorem bsamp_copy_F (m : ℕ) (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) {P : Polynomial ℚ}
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) {ng : ℕ}
    (hng : ng = 1 ∨ ng = 2) (jstar : Fin ({0} : Finset ℕ).card) {υ Lstar sB C₁ : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar) (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ)
    (mm : Fin ng → ℤ) (hmm : ∀ i, mm i ≠ 0) {x₀ : ℝ}
    (hx₀ : ∀ x : ℝ, x₀ ≤ x → 0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (i : Fin ng) (hmi : 0 ≤ mm i) (y : ℤ) (hy : 0 ≤ y) (hyx : x₀ ≤ (mm i : ℝ) * y)
    (j : Fin ({0} : Finset ℕ).card) :
    GelfondSarnak.e (Q₀.eval ((mm i : ℝ) * y) + θ 0 *
      (blockF m F (costsVN (costsPP P hP1 hlead {0} ng hng jstar υ Lstar sB C₁ hυ hL b mm hmm)
        i j y) : ℝ)) =
      cnegF (blockScore m F) P {0} b θ Q₀ ((mm i).toNat * y.toNat) := by
  set pp := costsPP P hP1 hlead {0} ng hng jstar υ Lstar sB C₁ hυ hL b mm hmm with hpp
  unfold cnegF
  rw [eR_eq_e, Finset.sum_singleton]
  have hcast : (((mm i).toNat * y.toNat : ℕ) : ℝ) = (mm i : ℝ) * y := by
    have e1 : (((mm i).toNat : ℕ) : ℝ) = (mm i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hmi
    have e2 : ((y.toNat : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy
    push_cast
    rw [e1, e2]
  have hj0 : pp.jj j = 0 := bsamp_ccharEnum_zero j
  have hz : 0 ≤ pp.mm i * y + pp.jj j :=
    add_nonneg (mul_nonneg hmi hy) (Nat.cast_nonneg _)
  have hzx : x₀ ≤ (pp.mm i : ℝ) * y + pp.jj j := by
    have : (0 : ℝ) ≤ pp.jj j := Nat.cast_nonneg _
    change x₀ ≤ (mm i : ℝ) * y + pp.jj j
    linarith
  obtain ⟨-, -, hVN⟩ := costs_VN_spec pp rfl rfl rfl hPI hx₀ i j y hz hzx
  have hnat : pp.mm i * y + (pp.jj j : ℤ) = (((mm i).toNat * y.toNat + 0 : ℕ) : ℤ) := by
    rw [hj0]
    push_cast
    rw [Int.toNat_of_nonneg hmi, Int.toNat_of_nonneg hy]
    rfl
  have key : blockF m F (costsVN pp i j y) =
      blockScore m F (intEval P ((mm i).toNat * y.toNat + 0) + (b 0 : ℤ)) := by
    rw [bsamp_blockScore_eq m hm F, hVN, hnat, Int.toNat_natCast, hj0]
    rfl
  rw [hcast, key]

/-- `F_{h_J + m} ≤ 2^{m+1} Q^J` for `a ≡ 1`. -/
theorem bsamp_fib_top_le {ε N : ℝ} (hQ1 : 1 < costlQ ε N) {J : ℕ} (hJ : 1 ≤ J) (m : ℕ) :
    (Nat.fib (costlh fibOneA ε N J + m) : ℝ) ≤ 2 ^ (m + 1) * costlQ ε N ^ J := by
  have h1 : Nat.fib (costlh fibOneA ε N J + m) ≤ q fibOneA (costlh fibOneA ε N J + m) := by
    rw [fib_q]; exact Nat.fib_mono (Nat.le_succ _)
  have h1' : (Nat.fib (costlh fibOneA ε N J + m) : ℝ) ≤
      q fibOneA (costlh fibOneA ε N J + m) := by exact_mod_cast h1
  have h2 := bsamp_q_add fibOneA fibOneA_bounded (costlh fibOneA ε N J) m
  have h3 : (q fibOneA (costlh fibOneA ε N J) : ℝ) ≤ (((1 : ℕ) : ℝ) + 1) * costlQ ε N ^ J :=
    (costl_first_bounds fibOneA_bounded (one_lt_pow₀ hQ1 (by omega))).2.2
  norm_num at h2 h3
  have h4 : (2 : ℝ) ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have h5 : (0 : ℝ) ≤ 2 ^ m := by positivity
  calc (Nat.fib (costlh fibOneA ε N J + m) : ℝ) ≤ 2 ^ m * q fibOneA (costlh fibOneA ε N J) :=
        h1'.trans h2
    _ ≤ 2 ^ m * (2 * costlQ ε N ^ J) := mul_le_mul_of_nonneg_left h3 h5
    _ = 2 ^ (m + 1) * costlQ ε N ^ J := by rw [h4]; ring

/-- The high words have length at least `m`: a value `v ≥ X^s/(2B) ≥ 2^{m+1} T ≥ 2^{m+1} Q^J`
has top index at least `h_J + m`. -/
theorem bsamp_top_of_value {ε N : ℝ} (hQ1 : 1 < costlQ ε N) {Jt : ℕ} (hJt1 : 1 ≤ Jt) (m : ℕ)
    {Tstar : ℝ} (hQJ : costlQ ε N ^ Jt ≤ Tstar) {s : ℕ} {cf : ℕ → ℤ} {Bp : ℕ} {x₁ X w c : ℝ}
    (hRlow : ∀ x : ℝ, x₁ ≤ x → x ^ s / (2 * Bp) ≤ csmp2PolyR s cf Bp x) (hx₁ : x₁ ≤ X)
    (hX0 : 0 ≤ X) (hXw : X ≤ w) (hc : 0 ≤ c) {v : ℕ}
    (hv : (v : ℝ) = csmp2PolyR s cf Bp w + c) (hT : 2 ^ (m + 1) * Tstar ≤ X ^ s / (2 * Bp)) :
    costlh fibOneA ε N Jt + m ≤ fibTop v := by
  apply bsamp_top_ge
  have h1 := bsamp_fib_top_le hQ1 hJt1 m
  have h2 : X ^ s / (2 * Bp) ≤ w ^ s / (2 * Bp) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hX0 hXw s) (by positivity)
  have h3 := hRlow w (hx₁.trans hXw)
  have h4 : (2 : ℝ) ^ (m + 1) * costlQ ε N ^ Jt ≤ 2 ^ (m + 1) * Tstar :=
    mul_le_mul_of_nonneg_left hQJ (by positivity)
  have : (Nat.fib (costlh fibOneA ε N Jt + m) : ℝ) ≤ v := by
    rw [hv]; linarith
  exact_mod_cast this

theorem bsamp_tstar_le {m Bp s : ℕ} {X Y : ℝ} (hY0 : 0 < Y) (hX0 : 0 ≤ X) (hBp : 0 < Bp)
    (etop : (2 : ℝ) ^ (m + 2) * Bp ≤ Y ^ (1 / 100 : ℝ)) :
    2 ^ (m + 1) * (X ^ s * Y ^ (-(1 / 100 : ℝ))) ≤ X ^ s / (2 * Bp) := by
  have hu : 0 < Y ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hB : (0 : ℝ) < Bp := by exact_mod_cast hBp
  rw [Real.rpow_neg hY0.le]
  have key : (2 : ℝ) ^ (m + 1) * (Y ^ (1 / 100 : ℝ))⁻¹ ≤ 1 / (2 * Bp) := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hu (by positivity)]
    have : (2 : ℝ) ^ (m + 2) = 2 ^ (m + 1) * 2 := pow_succ 2 (m + 1)
    nlinarith
  have hXs : 0 ≤ X ^ s := pow_nonneg hX0 s
  calc 2 ^ (m + 1) * (X ^ s * (Y ^ (1 / 100 : ℝ))⁻¹) =
        X ^ s * (2 ^ (m + 1) * (Y ^ (1 / 100 : ℝ))⁻¹) := by ring
    _ ≤ X ^ s * (1 / (2 * Bp)) := mul_le_mul_of_nonneg_left key hXs
    _ = X ^ s / (2 * Bp) := by ring

/-- At most `16^{m(M+1)}` prescriptions for at most two groups and `J_t ≤ M`. -/
theorem bsamp_card_le (m : ℕ) {ng Jt M : ℕ} (hng : ng ≤ 2) (hJ : Jt ≤ M) :
    Fintype.card (BsampP ng Jt m) ≤ 16 ^ (m * (M + 1)) := by
  have hc : Fintype.card (BsampP ng Jt m) = 4 ^ (m * (Jt + 1) * ng) := by
    simp only [BsampP, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    rw [← mul_pow, ← pow_mul, ← pow_mul]
    ring
  rw [hc, show (16 : ℕ) = 4 ^ 2 from rfl, ← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  calc m * (Jt + 1) * ng ≤ m * (M + 1) * 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hng
    _ = 2 * (m * (M + 1)) := by ring

/-! ### One long box -/

set_option maxHeartbeats 1600000 in
open Classical in
/-- Paper: c:ostrowski-sampling and Section `cllt:block-transfer`, Type I: one long box
represented on `J`. Copy of `PisotNumeration.COst.costs_typeI_long` with the prescription expansion. -/
theorem bsamp_typeI_long {A : ℕ} (hb : Bounded fibOneA A) (m : ℕ) (hm : 1 ≤ m)
    (F : (Fin m → ℕ) → ℤ) (P : Polynomial ℚ) (hPI : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (k : ℕ) {υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar)
    (hLs : 2 * (P.natDegree : ℝ) ≤ Lstar * costsZeta1 P.natDegree)
    (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (jstar : Fin ({0} : Finset ℕ).card)
    (m₁ : ℕ) (hm₁ : 1 ≤ m₁) {ε : ℝ} (hε : 0 < ε) (hεE : ε ≤ costsEps0 P.natDegree)
    {κ κ' L₀ : ℝ}
    (hgb : ∀ (ε N : ℝ), (A : ℝ) + 1 < costlQ ε N → 4 ≤ costlH ε →
      ∀ {sh : COstLShape} (pp : COstSPoly sh), sh.s = P.natDegree → ∀ (Jt R : ℕ), 16 ≤ R →
      (R : ℝ) ≤ 2 * costlQ ε N ^ (5 : ℕ) → ∀ L : ℕ, L₀ ≤ L → ∀ A₀ : ℤ,
      (∀ i j (z : ℤ), A₀ ≤ z → ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z) →
      ∀ Λ : ℝ, (∀ i, |(pp.cf sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| ≤ Λ) →
      (R : ℝ) * Λ ≤ 4 * costlQ ε N ^ (costlH ε + 1) * (L : ℝ) ^ (-(costsZeta1 P.natDegree / 2)) →
      ((A : ℝ) + 1) ^ 2 * costlQ ε N ^ Jt * R * pp.Bp ≤
        (L : ℝ) ^ ((P.natDegree : ℝ) - costsZeta1 P.natDegree / 2) →
      (((range L).filter (fun n : ℕ => costsGridBad fibOneA pp ε N R Jt (A₀ + n))).card : ℝ) ≤
        (sh.ng * sh.nS * costlUpperCount sh ε : ℕ) *
          (costsCA A * (((A : ℝ) + 1) * costlQ ε N) * (L / R + R * (L : ℝ) ^ (1 - κ))))
    (hκ' : κ' ≤ κ) (hκ'0 : 0 < κ') (hκ'1 : κ' ≤ 1 / 2)
    (h7 : 7 * (costsZeta1 P.natDegree * ε) ≤ κ')
    {C Y₀b Ca JS : ℝ}
    (hbox : ∀ Y : ℝ, Y₀b ≤ Y →
      ∀ (sh : COstLShape), sh.s = P.natDegree → sh.ng = 1 → (P.natDegree = 1 → sh.nS = 1) →
        2 ≤ sh.massBound → 1 ≤ sh.slopeBound → 20 ≤ sh.C₁ →
      ∀ pp : COstSPoly sh, pp.Bp = csmp4Bp P → (∀ l ≤ sh.s, |(pp.cf l : ℝ)| ≤ Ca) →
        (∀ j, (pp.jj j : ℝ) ≤ JS) → Function.Injective pp.jj → (∀ i, 1 ≤ pp.mm i) →
        (∀ i, |(pp.mm i : ℝ)| ^ P.natDegree ≤ (Y ^ costsZeta1 P.natDegree) ^ (1 / 1000 : ℝ)) →
      ∀ (A₀ : ℤ) (L : ℕ), Y / 2 ≤ A₀ →
        (Y ^ costsZeta1 P.natDegree) ^ ((costsK P.natDegree : ℝ) ^ 11) ≤ L → (L : ℝ) ≤ Y →
      ∃ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
            Y * (Y ^ costsZeta1 P.natDegree) ^ (-(10 * (costsK P.natDegree : ℝ))) ∧
        (∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
            ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
                ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
                  csampLocalMean ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊
                    ⌊(Y ^ costsZeta1 P.natDegree) ^ 2⌋₊ (costlT ε (Y ^ costsZeta1 P.natDegree))
                    pp.Bp (costsWI fibOneA P.natDegree (Y ^ costsZeta1 P.natDegree) (A₀ + n)) F
                    (A₀ + n)‖ ≤
              C * (Y ^ costsZeta1 P.natDegree) ^ (-2 : ℝ)) ∧
        ∃ (hY : 0 ≤ Y) (hw : ∀ y u, 0 ≤ costsWI fibOneA P.natDegree (Y ^ costsZeta1 P.natDegree) y u),
          OstrowskiLocalHypotheses fibOneA sh ε (Y ^ costsZeta1 P.natDegree)
            (costsData fibOneA pp (csmp3Jg A₀ L bad) ⌊Y ^ (2 * csmp3Tau P.natDegree)⌋₊ Y hY
              (costsWI fibOneA P.natDegree (Y ^ costsZeta1 P.natDegree)) hw))
    (hC : 0 ≤ C) {x₀ CR : ℝ} (hCa : ∀ l ≤ P.natDegree, |(csmp4A P l : ℝ)| ≤ Ca)
    (hx₀ : 0 ≤ x₀)
    (hRmono : ∀ x x' : ℝ, x₀ ≤ x → x ≤ x' →
      0 ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ∧
      csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x ≤
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x')
    (hCR0 : 0 ≤ CR)
    (hCR : ∀ x : ℝ, 1 ≤ x → |csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x| ≤
      CR * x ^ P.natDegree)
    (hJS1 : 1 ≤ JS) (hjjJ : ∀ j, (ccharEnum ({0} : Finset ℕ) j : ℝ) ≤ JS)

    {X Y : ℝ} (hXY : X = m₁ * Y) (hY1 : 1 ≤ Y)
    {x₁ : ℝ} (hRlow : ∀ x : ℝ, x₁ ≤ x →
      x ^ P.natDegree / (2 * csmp4Bp P) ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (hx₁Y : x₁ ≤ Y)
    (hms : (m₁ : ℝ) ^ P.natDegree ≤ (Y ^ costsZeta1 P.natDegree) ^ (1 / 1000 : ℝ))
    (hYb : Y₀b ≤ Y)
    (eQ : ((A : ℝ) + 2) * Y ^ (0 : ℝ) ≤ Y ^ (costsZeta1 P.natDegree * ε))
    (eL₀ : L₀ * Y ^ (0 : ℝ) ≤ Y ^ (1 - costsCut P.natDegree))
    (ex₀ : 2 * (x₀ + JS + 2) * Y ^ (0 : ℝ) ≤ Y ^ (1 : ℝ))
    (eup : Ca * Y ^ (costsZeta1 P.natDegree * (5 * ε + 1 / 1000)) ≤
      Y ^ (costsZeta1 P.natDegree / 2))
    (elow : 2 * ((A : ℝ) + 1) ^ 2 * csmp4Bp P *
        Y ^ (costsZeta1 P.natDegree * (5 * ε + 1 / 1000) + P.natDegree - 1 / 100) ≤
      Y ^ ((1 - costsCut P.natDegree) * (P.natDegree - costsZeta1 P.natDegree / 2)))
    (eZ : (1 + csmp4Bp P) * Y ^ (2 * csmp3Tau P.natDegree + 2 * costsZeta1 P.natDegree) ≤
      Y ^ (1 : ℝ))
    (eT : 2 * Y ^ (costsZeta1 P.natDegree / 10) ≤ Y ^ costsZeta1 P.natDegree)
    (eQm : (2 : ℝ) ^ (m + 2) * Y ^ (0 : ℝ) ≤ Y ^ (costsZeta1 P.natDegree * ε))
    (etop : (2 : ℝ) ^ (m + 2) * csmp4Bp P * Y ^ (0 : ℝ) ≤ Y ^ (1 / 100 : ℝ))
    {K : ℕ} (hK : 16 ^ (m * (costlM Lstar ε + 1)) ≤ K)
    (J : Finset ℕ) (Anat L : ℕ) (hAY : Y ≤ Anat) (hLY : (L : ℝ) ≤ Y)
    (hAL : (Anat : ℝ) + L ≤ 2 * Y + 1)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J)
    (hdiff : (J \ (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat)).card ≤ 1)
    (hLlong : Y ^ (1 - costsCut P.natDegree) ≤ L) :
    BlockLocalRep
      (costsShape P.natDegree hP1 1 (Or.inl rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 20 hυ hL)
      ε (Y ^ costsZeta1 P.natDegree) k m F (θ 0) K Y
      (fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y)) J
      (((K : ℝ) + 1) * ((C + costsCGB A 1 (costlM Lstar ε - costlH ε) +
        costsCTC A 1 (csmp4Bp P) P.natDegree CR + 1) *
          Y ^ (-(costsZeta1 P.natDegree * ε)))) := by
  -- notation
  set s := P.natDegree with hs_def
  set ζ := costsZeta1 s with hζ_def
  set τ := csmp3Tau s with hτ_def
  set c' := costsCut s with hc'_def
  set N : ℝ := Y ^ ζ with hN_def
  set Q : ℝ := costlQ ε N with hQ_def
  set H := costlH ε with hH_def
  set M := costlM Lstar ε with hM_def
  have hm₁0 : (m₁ : ℤ) ≠ 0 := by exact_mod_cast (show m₁ ≠ 0 by omega)
  set sh := costsShape s hP1 1 (Or.inl rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 20 hυ hL
    with hsh
  set pp := costsPP P hP1 hlead {0} 1 (Or.inl rfl) jstar υ Lstar 1 20 hυ hL b
    (fun _ => (m₁ : ℤ)) (fun _ => hm₁0) with hpp
  -- basic facts
  have hζ0 : 0 < ζ := costsZeta1_pos s
  obtain ⟨hζKw, hζτ⟩ := costs_zeta_facts s
  have hτ1 : τ ≤ 1 / 200 := csmp3Tau_le hP1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hP1
  have hε1 : ε ≤ 1 / 100000 := hεE.trans (min_le_left _ _)
  have hY0 : 0 < Y := by linarith only [hY1]
  have hN1 : 1 ≤ N := Real.one_le_rpow hY1 hζ0.le
  have hN0 : 0 < N := by linarith
  have hQY : Q = Y ^ (ζ * ε) := by rw [hQ_def, costlQ, hN_def, ← Real.rpow_mul hY0.le]
  rw [Real.rpow_zero, mul_one] at eQ eL₀ ex₀ eQm etop
  rw [Real.rpow_one] at ex₀ eZ
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hQA : (A : ℝ) + 1 < Q := by rw [hQY]; linarith
  have hQ2 : 2 ≤ Q := by rw [hQY]; linarith
  have hQ1 : 1 < Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hH1ε : 1 / ε ≤ H := Nat.le_ceil _
  have hH4 : 4 ≤ H := by
    have : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    exact_mod_cast this.trans hH1ε
  have hHM : H ≤ M := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hε.le)
  have hεH : ε * H ≤ 2 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / ε by positivity)
    have : ε * H < ε * (1 / ε + 1) := mul_lt_mul_of_pos_left h hε
    rw [mul_add, mul_one_div_cancel hε.ne', mul_one] at this
    linarith
  have hεM : Lstar ≤ ε * M := by
    have h := Nat.le_ceil (Lstar / ε)
    have : ε * (Lstar / ε) ≤ ε * M := mul_le_mul_of_nonneg_left h hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hUC : costlUpperCount sh ε = M - H := rfl
  -- `X`
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hYX : Y ≤ X := by rw [hXY]; exact le_mul_of_one_le_left hY0.le hm₁r
  have hX1 : 1 ≤ X := le_trans hY1 hYX
  have hX0 : 0 < X := by linarith
  -- facts on `rpow`
  have hYp : ∀ p q : ℝ, p ≤ q → Y ^ p ≤ Y ^ q := fun p q h => costs_rpow_le hY1 h
  have hNp : ∀ p : ℝ, N ^ p = Y ^ (ζ * p) := fun p => by rw [hN_def, ← Real.rpow_mul hY0.le]
  have hQn : ∀ n : ℕ, Q ^ n = Y ^ (ζ * ε * n) := fun n => by
    rw [hQY, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
  -- the box
  have hA₀ : Y / 2 ≤ ((Anat : ℤ) : ℝ) := by push_cast; linarith
  have hL1 : (1 : ℝ) ≤ L := by
    refine le_trans ?_ hLlong
    exact Real.one_le_rpow hY1 (by have := costsCut_le s; linarith)
  have hLK : N ^ ((costsK s : ℝ) ^ 11) ≤ L := by
    rw [hNp]
    refine le_trans (hYp _ _ ?_) hLlong
    have := costs_zetaK hζ0 (le_refl ζ)
    have := costsCut_le s
    linarith
  have hmms : ∀ i, |(pp.mm i : ℝ)| ^ s ≤ N ^ (1 / 1000 : ℝ) := fun i => by
    show |((m₁ : ℤ) : ℝ)| ^ s ≤ _
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact hms
  obtain ⟨bad, -, htr, hYnn, hw, hOLH⟩ := hbox Y hYb sh rfl rfl (fun _ => rfl) le_rfl le_rfl
    le_rfl pp rfl (fun l hl => hCa l hl) hjjJ (csmp4_ccharEnum_injective {0})
    (fun i => by show (1 : ℤ) ≤ m₁; exact_mod_cast hm₁) hmms (Anat : ℤ) L hA₀ hLK hLY
  clear hbox
  -- the window `J_t`
  set UC := costlUpperCount sh ε with hUC_def
  have hHUC : H + UC = M := by show H + (M - H) = M; omega
  set Tstar : ℝ := X ^ s * Y ^ (-(1 / 100 : ℝ)) with hTstar
  have hYs : Y ^ (s : ℝ) ≤ X ^ s := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hY0.le hYX s
  have hXs : X ^ s ≤ Y ^ (ζ / 1000 + s) := by
    rw [hXY, mul_pow, Real.rpow_add hY0, Real.rpow_natCast]
    have : (m₁ : ℝ) ^ s ≤ Y ^ (ζ / 1000) := by
      rw [show ζ / 1000 = ζ * (1 / 1000) by ring, Real.rpow_mul hY0.le]; exact hms
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hYm : Y ^ (-(1 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by norm_num)
  have hTlo : Y ^ ((s : ℝ) + -(1 / 100)) ≤ Tstar := by
    rw [Real.rpow_add hY0]
    exact mul_le_mul_of_nonneg_right hYs (by positivity)
  have hThi : Tstar ≤ Y ^ (ζ / 1000 + s) := by
    have : Tstar ≤ X ^ s := by
      rw [hTstar]
      calc X ^ s * Y ^ (-(1 / 100 : ℝ)) ≤ X ^ s * 1 :=
            mul_le_mul_of_nonneg_left hYm (by positivity)
        _ = X ^ s := mul_one _
    exact this.trans hXs
  have hJspec := costs_Jt_spec (ε := ε) (N := N) (Tstar := Tstar) (H := H) (M := H + UC)
    hQ1.le (by
      rw [hQn]
      refine le_trans (hYp _ _ ?_) hTlo
      have : ζ * ε * H ≤ 2 * ζ := by
        have := mul_le_mul_of_nonneg_left hεH hζ0.le; linarith only [this]
      linarith only [this, hζτ, hτ1, hs1])
    (Nat.le_add_right _ _) (by
      rw [hHUC, hQn]
      refine hThi.trans (hYp _ _ ?_)
      have h1 : ζ * Lstar ≤ ζ * ε * M := by
        have := mul_le_mul_of_nonneg_left hεM hζ0.le; linarith only [this]
      have h2 : ζ ≤ 1 := hζτ.trans (by linarith only [hτ1])
      linarith only [h1, h2, hLs, hs1])
  set Jt := costsJt ε N Tstar (H + UC) with hJt_def
  obtain ⟨hHJ, hJM, hQJ, hTQJ⟩ := hJspec
  -- integrality of the readings
  have hjj0 : ∀ j, (0 : ℝ) ≤ (pp.jj j : ℝ) := fun j => Nat.cast_nonneg _
  have hJSY : JS ≤ Y / 2 := by linarith only [ex₀, hx₀, hJS1]
  have hpos : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z →
      Y ≤ (pp.mm i : ℝ) * z + pp.jj j ∧ 0 ≤ pp.mm i * z + pp.jj j := by
    intro i j z hz
    have hzr : Y ≤ (z : ℝ) := hAY.trans (by exact_mod_cast hz)
    have hmi : (pp.mm i : ℝ) = m₁ := by show ((m₁ : ℤ) : ℝ) = m₁; push_cast; rfl
    constructor
    · rw [hmi]
      have : (z : ℝ) ≤ m₁ * z := le_mul_of_one_le_left (by linarith only [hzr, hY0]) hm₁r
      have := hjj0 j
      linarith
    · have hm : pp.mm i = (m₁ : ℤ) := rfl
      have hz0 : (0 : ℤ) ≤ z := le_trans (Int.natCast_nonneg _) hz
      rw [hm]; positivity
  have hx₀Y : x₀ ≤ Y := by linarith only [ex₀, hx₀, hJS1]
  have hVN : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z →
      ((costsVN pp i j z : ℕ) : ℝ) = costsVR pp i j z := fun i j z hz =>
    (costs_VN_spec pp rfl rfl rfl hPI (fun x hx => (hRmono x x hx le_rfl).1) i j z
      (hpos i j z hz).2 (hx₀Y.trans (hpos i j z hz).1)).2.1
  -- the grid-bad count
  set R := ⌈Q ^ (5 : ℕ)⌉₊ with hR_def
  have hQ5 : (32 : ℝ) ≤ Q ^ (5 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ2 5
    norm_num at this; linarith only [this]
  have hR5 : Q ^ (5 : ℕ) ≤ (R : ℝ) := Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ 2 * Q ^ (5 : ℕ) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Q ^ (5 : ℕ) by positivity)
    linarith only [this, hQ5]
  have hR16 : 16 ≤ R := by
    have : (16 : ℝ) ≤ R := by linarith only [hR5, hQ5]
    exact_mod_cast this
  have hRpos : 0 < R := by omega
  have hLL₀ : L₀ ≤ (L : ℝ) := eL₀.trans hLlong
  have hB1 : (1 : ℝ) ≤ csmp4Bp P := by exact_mod_cast csmp4Bp_pos P
  have hCa0 : 0 ≤ Ca := (abs_nonneg _).trans (hCa 0 (Nat.zero_le _))
  have hΛ : ∀ i, |(pp.cf sh.s : ℝ) / pp.Bp * (pp.mm i : ℝ) ^ sh.s| ≤
      Ca * N ^ (1 / 1000 : ℝ) := by
    intro i
    show |((csmp4A P s : ℤ) : ℝ) / (csmp4Bp P : ℝ) * (((m₁ : ℤ) : ℝ)) ^ s| ≤ _
    rw [abs_mul, abs_div, Int.cast_natCast, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have h1 : |(csmp4A P s : ℝ)| / csmp4Bp P ≤ Ca :=
      (div_le_self (abs_nonneg _) hB1).trans (hCa s le_rfl)
    exact mul_le_mul h1 hms (by positivity) hCa0
  have hεH : 1 ≤ ε * H := by
    have := (div_le_iff₀ hε).mp hH1ε; linarith only [this]
  have hζ1 : ζ ≤ 1 := hζτ.trans (by linarith only [hτ1])
  have hup := costs_up_bound (H := H) hY1 hL1 hLY hζ0 hε hεH (Nat.cast_nonneg R)
    (by rw [← hQY]; exact hR2) hCa0 eup
  have hT2 : Tstar ≤ Y ^ (ζ / 1000 + s + -(1 / 100)) := by
    rw [Real.rpow_add hY0]; exact mul_le_mul_of_nonneg_right hXs (by positivity)
  have hlow := costs_low_bound (s := s) (Ap := ((A : ℝ) + 1) ^ 2) (Bp := (csmp4Bp P : ℝ))
    hY1 hLlong (by have := costsCut_le s; linarith only [this]) (by linarith only [hζ1, hs1])
    (Nat.cast_nonneg R) (by rw [← hQY]; exact hR2) (by positivity) hQJ hT2 (by positivity)
    (by positivity) elow
  have hup' : (R : ℝ) * (Ca * N ^ (1 / 1000 : ℝ)) ≤ 4 * Q ^ (H + 1) * (L : ℝ) ^ (-(ζ / 2)) := by
    rw [hQY]; exact hup
  have hGB := hgb ε N hQA hH4 pp rfl Jt R hR16 hR2 L hLL₀ (Anat : ℤ) hVN _ hΛ hup' hlow
  clear hgb
  have hGBerr := costs_gb_err (A := A)
    (B := ((sh.ng * sh.nS * costlUpperCount sh ε : ℕ) : ℝ)) hY1 hL1 hLY hQY
    (by positivity : 0 < ζ * ε) hR5 hR2 hκ' hκ'0 hκ'1 h7 (Nat.cast_nonneg _)
  -- the summands
  set G : ℕ → ℂ := fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y) with hG_def
  have hGn : ∀ n, ‖G n‖ ≤ 1 := fun n => by
    simp only [hG_def, cnegF]; rw [eR_eq_e, GelfondSarnak.norm_e]
  have hng1 : sh.ng = 1 := rfl
  have hnS : sh.nS = 1 := rfl
  have hGact : ∀ n < L, G ((Anat : ℤ) + n).toNat = bsampAct pp m F (θ 0) Q₀ ((Anat : ℤ) + n) := by
    intro n _
    unfold bsampAct
    rw [costs_act_one (sh := sh) hng1, bsamp_sum_one hnS]
    have hzr : Y ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by
      push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith only [this, hAY]
    have hmz : x₀ ≤ (((m₁ : ℤ)) : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) := by
      have h0 : (0 : ℝ) ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by linarith only [hzr, hY0]
      have : (((Anat : ℤ) + n : ℤ) : ℝ) ≤ (((m₁ : ℤ)) : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) := by
        exact le_mul_of_one_le_left h0 (by exact_mod_cast hm₁r)
      linarith only [this, hzr, hx₀Y]
    have h := bsamp_copy_F m hm F hPI hP1 hlead (Or.inl rfl) jstar hυ hL b θ Q₀
      (fun _ => (m₁ : ℤ)) (fun _ => hm₁0) (sB := 1) (C₁ := 20)
      (fun x hx => (hRmono x x hx le_rfl).1) ⟨0, Nat.one_pos⟩ (Int.natCast_nonneg _)
      ((Anat : ℤ) + n) (by positivity) hmz ⟨0, Nat.one_pos⟩
    refine Eq.trans ?_ h.symm
    simp only [hG_def]
    congr 1
  -- the high words
  set U := ⌊Y ^ (2 * τ)⌋₊ with hU_def
  have hJt1 : 1 ≤ Jt := by omega
  have hW : ∀ y u, costsWI fibOneA s N y u ≤ N ^ ((costsKw s : ℕ) : ℝ) := fun y u =>
    costs_weight_le (g := 1) (by norm_num) {s} hN1 _ (y : ℝ) u
  have hup5 : ∀ i j (z : ℤ), (Anat : ℤ) ≤ z → (z : ℝ) ≤ 4 * Y →
      (pp.mm i : ℝ) * z + pp.jj j ≤ 5 * X := by
    intro i j z _ hz4
    have hmi : (pp.mm i : ℝ) = m₁ := by show ((m₁ : ℤ) : ℝ) = m₁; push_cast; rfl
    have hjj : (pp.jj j : ℝ) ≤ JS := hjjJ j
    rw [hmi, hXY]
    have := mul_le_mul_of_nonneg_left hz4 (show (0 : ℝ) ≤ m₁ by positivity)
    have h5 : Y ≤ (m₁ : ℝ) * Y := le_mul_of_one_le_left hY0.le hm₁r
    linarith only [this, hjj, hJSY, h5, hY0]
  obtain ⟨TC, hTCc, hTCerr⟩ := bsamp_tc hb pp P hP1 rfl rfl rfl hRmono hCR0 hCR hε hε1 hζ0 hζKw
    hY1 (by norm_num : (0 : ℝ) ≤ 5) hX0.le eZ eT Anat L hAL (fun i j z hz => (hpos i j z hz).1)
    (fun _ => Int.natCast_nonneg m₁) hx₀Y hVN hup5 hQ1 hQY hJt1 hTQJ
  replace hTCerr : N ^ ((costsKw s : ℕ) : ℝ) * TC / Y ≤ ((sh.ng * sh.nS : ℕ) : ℝ) *
      (1 + (csmp4Bp P : ℝ)) * (2 * CR * 5 ^ s * ((A : ℝ) + 1) + A + 2) * Y ^ (-(ζ * ε)) :=
    hTCerr
  -- the top condition and the number of prescriptions
  have hQm : (2 : ℝ) ^ (m + 1) < Q := by
    have : (2 : ℝ) ^ (m + 1) < 2 ^ (m + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [hQY]; linarith only [this, eQm]
  have htop : ∀ i j (n : ℕ), n < L →
      costlh fibOneA ε N Jt + m ≤ fibTop (costsVN pp i j ((Anat : ℤ) + n)) := by
    intro i j n _
    have hz := hpos i j ((Anat : ℤ) + n) (by omega)
    have hzr : Y ≤ (((Anat : ℤ) + n : ℤ) : ℝ) := by
      push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith only [this, hAY]
    have hmi : (pp.mm i : ℝ) = m₁ := by show ((m₁ : ℤ) : ℝ) = m₁; push_cast; rfl
    have hXz : X ≤ (pp.mm i : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) + pp.jj j := by
      rw [hmi, hXY]
      have := mul_le_mul_of_nonneg_left hzr (show (0 : ℝ) ≤ m₁ by positivity)
      linarith only [this, hjj0 j]
    have hv : ((costsVN pp i j ((Anat : ℤ) + n) : ℕ) : ℝ) =
        csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P)
          ((pp.mm i : ℝ) * (((Anat : ℤ) + n : ℤ) : ℝ) + pp.jj j) + (pp.bsh (pp.jj j) : ℝ) :=
      hVN i j _ (by omega)
    exact bsamp_top_of_value hQ1 hJt1 m hQJ hRlow (hx₁Y.trans hYX) hX0.le hXz (Nat.cast_nonneg _)
      hv (by rw [hTstar]; exact bsamp_tstar_le hY0 hX0.le (csmp4Bp_pos P) etop)
  have hKc : Fintype.card (BsampP sh.ng Jt m) ≤ K :=
    (bsamp_card_le m (by show 1 ≤ 2; norm_num) (by omega : Jt ≤ M)).trans hK
  -- the representation
  have hrep := bsamp_rep_counted (sh := sh) (k := k) m hm F (θ 0) hQm hnS (by omega) hHJ hJM
    hY0 pp Q₀ hQ₀ (Anat : ℤ) (Int.natCast_nonneg _) L bad U (costsWI fibOneA s N) hw hW hOLH
    htr hRpos hVN htop hKc G hGn hGact J hsub hdiff hGB hTCc
  have hrep' : BlockLocalRep sh ε N k m F (θ 0) K Y G J (((K : ℝ) + 1) * (C * N ^ (-2 : ℝ) +
      2 * (((sh.ng * sh.nS * costlUpperCount sh ε : ℕ) : ℝ) * (costsCA A *
        (((A : ℝ) + 1) * Q) * ((L : ℝ) / R + R * (L : ℝ) ^ (1 - κ)))) / Y +
      N ^ ((costsKw s : ℕ) : ℝ) * TC / Y + 1 / Y)) :=
    hrep
  refine bsamp_rep_mono hrep' ?_
  obtain ⟨hsm1, hsm2⟩ := costs_small_pows hY1 hζ0 hζ1 hε (by linarith only [hε1])
  have hnS' : ((sh.ng * sh.nS : ℕ) : ℝ) = 1 := by
    show ((1 * 1 : ℕ) : ℝ) = _; norm_num
  have hCGB : costsCGB A 1 (costlM Lstar ε - costlH ε) =
      6 * ((sh.ng * sh.nS * costlUpperCount sh ε : ℕ) : ℝ) * costsCA A * ((A : ℝ) + 1) := rfl
  have hCTC : costsCTC A 1 (csmp4Bp P) s CR = ((sh.ng * sh.nS : ℕ) : ℝ) *
      (1 + (csmp4Bp P : ℝ)) * (2 * CR * 5 ^ s * ((A : ℝ) + 1) + A + 2) := by
    rw [hnS']; unfold costsCTC; norm_num
  have hCN : C * N ^ (-2 : ℝ) ≤ C * Y ^ (-(ζ * ε)) := mul_le_mul_of_nonneg_left hsm1 hC
  have hfin : (C + costsCGB A 1 (costlM Lstar ε - costlH ε) +
      costsCTC A 1 (csmp4Bp P) s CR + 1) * Y ^ (-(ζ * ε)) =
      C * Y ^ (-(ζ * ε)) +
      6 * ((sh.ng * sh.nS * costlUpperCount sh ε : ℕ) : ℝ) * costsCA A * ((A : ℝ) + 1) *
        Y ^ (-(ζ * ε)) +
      ((sh.ng * sh.nS : ℕ) : ℝ) * (1 + (csmp4Bp P : ℝ)) *
        (2 * CR * 5 ^ s * ((A : ℝ) + 1) + A + 2) * Y ^ (-(ζ * ε)) + Y ^ (-(ζ * ε)) := by
    rw [hCGB, hCTC]; ring
  rw [hfin]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e1 : 2 * (((sh.ng * sh.nS * costlUpperCount sh ε : ℕ) : ℝ) * (costsCA A *
      (((A : ℝ) + 1) * Q) * ((L : ℝ) / R + R * (L : ℝ) ^ (1 - κ)))) / Y ≤
      6 * ((sh.ng * sh.nS * costlUpperCount sh ε : ℕ) : ℝ) * costsCA A * ((A : ℝ) + 1) *
        Y ^ (-(ζ * ε)) := hGBerr
  linarith only [hCN, e1, hTCerr, hsm2]


/-- The additional eventual scale conditions: `Q ≥ 2^{m+2}`, `2^{m+2} B ≤ Y^{1/100}` and
`x₁ ≤ Y`. -/
theorem bsamp_ev2 (m Bp : ℕ) (x₁ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ Y₂ : ℝ, 1 ≤ Y₂ ∧ ∀ Y : ℝ, Y₂ ≤ Y →
      (2 : ℝ) ^ (m + 2) * Y ^ (0 : ℝ) ≤ Y ^ c ∧
      (2 : ℝ) ^ (m + 2) * Bp * Y ^ (0 : ℝ) ≤ Y ^ (1 / 100 : ℝ) ∧ x₁ ≤ Y := by
  have e1 := csamp_ev_mul_le ((2 : ℝ) ^ (m + 2)) hc
  have e2 := csamp_ev_mul_le ((2 : ℝ) ^ (m + 2) * Bp) (show (0 : ℝ) < 1 / 100 by norm_num)
  have e3 := eventually_ge_atTop x₁
  obtain ⟨Y₂, hY₂⟩ := eventually_atTop.mp (e1.and (e2.and e3))
  exact ⟨max Y₂ 1, le_max_right _ _, fun Y hY => hY₂ Y (le_trans (le_max_left _ _) hY)⟩

/-! ### Type I -/

set_option maxHeartbeats 1600000 in
open Classical in
/-- Paper: c:ostrowski-sampling and Section `cllt:block-transfer`, Type I (`g = 1`): for
`1 ≤ m_1 ≤ X^{2b}` every summation interval `J ⊆ [Y, 2Y)`, `Y = X/m_1`, admits the block local
representation at `N = Y^{ζ_1}` with at most `K = 16^{m(M+1)}` prescriptions and error
`O(Y^{-c})`. Copy of `PisotNumeration.COst.costs_typeI` for `a ≡ 1`, `S = {0}` and the block score. -/
theorem bsamp_typeI (m : ℕ) (hm : 1 ≤ m) (F : (Fin m → ℕ) → ℤ) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (k : ℕ) {bexp υ Lstar : ℝ}
    (hυ : 0 < υ ∧ υ ≤ 1 / 10) (hL : 2 < Lstar) (hb4 : bexp ≤ 1 / 4)
    (hbζ : 4000 * (P.natDegree : ℝ) * bexp ≤ costsZeta1 P.natDegree)
    (hLs : 2 * (P.natDegree : ℝ) ≤ Lstar * costsZeta1 P.natDegree) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
    ∃ Cerr cerr X₀ : ℝ, 0 ≤ Cerr ∧ 0 < cerr ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ (b : ℕ → ℕ) (θ : ℕ → ℝ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
    ∀ jstar : Fin ({0} : Finset ℕ).card,
    ∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      BlockLocalRep
        (costsShape P.natDegree hP1 1 (Or.inl rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 20 hυ hL)
        ε ((X / m₁) ^ costsZeta1 P.natDegree) k m F (θ 0) (16 ^ (m * (costlM Lstar ε + 1)))
        (X / m₁) (fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y)) J.indices
        (Cerr * (X / m₁) ^ (-cerr)) := by
  have hb := fibOneA_bounded
  have hζ0 : 0 < costsZeta1 P.natDegree := costsZeta1_pos _
  obtain ⟨-, hζτ⟩ := costs_zeta_facts P.natDegree
  have hτ1 := csmp3Tau_le hP1
  have hζ1 : costsZeta1 P.natDegree ≤ 1 := hζτ.trans (by linarith only [hτ1])
  -- polynomial data
  have hBp := csmp4Bp_pos P
  have has := csmp4_A_pos hlead
  obtain ⟨Ca, hCa⟩ := csmp4_A_abs_le P
  obtain ⟨x₀, hx₀, hRmono⟩ := csmp4_polyR_mono hP1 hBp has
  obtain ⟨CR, hCR0, hCR⟩ := csmp4_polyR_le P.natDegree (csmp4A P) hBp
  set JS : ℝ := 1 with hJS_def
  have hJS1 : 1 ≤ JS := le_rfl
  have hjjJ : ∀ j, (ccharEnum ({0} : Finset ℕ) j : ℝ) ≤ JS := fun j => by
    rw [bsamp_ccharEnum_zero j]; norm_num
  have hRlow : ∀ x : ℝ, 1 + 2 * P.natDegree * Ca ≤ x →
      x ^ P.natDegree / (2 * csmp4Bp P) ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x :=
    fun x hx => bsamp_polyR_ge hP1 hBp hCa has hx
  -- the grid count
  obtain ⟨κ, L₀, hκ, hgb⟩ := costs_gridbad_card hb hP1 (η := costsZeta1 P.natDegree / 2)
    (by positivity) (by linarith only [hζ1])
  set κ' := min κ (1 / 2) with hκ'_def
  have hκ'0 : 0 < κ' := lt_min hκ (by norm_num)
  have hE0 : 0 < costsEps0 P.natDegree := lt_min (by norm_num) (costsEpsOff_pos hP1)
  refine ⟨min (costsEps0 P.natDegree) (κ' / (7 * costsZeta1 P.natDegree)),
    lt_min hE0 (by positivity), fun ε hε hεε₁ => ?_⟩
  rw [lt_min_iff] at hεε₁
  obtain ⟨hεE, hεκ⟩ := hεε₁
  have hε1 : ε ≤ 1 / 100000 := hεE.le.trans (min_le_left _ _)
  have h7 : 7 * (costsZeta1 P.natDegree * ε) ≤ κ' := by
    rw [lt_div_iff₀ (by positivity)] at hεκ; linarith only [hεκ]
  obtain ⟨C, Y₀b, hC, hY₀b, hbox⟩ := costs_typeI_box hb hP1 (csmp4Bp P) hBp (Ca := Ca) hJS1
    ε hε hεE.le (costsZeta1 P.natDegree) hζ0 le_rfl
  obtain ⟨Y₁, hY₁, hev⟩ := costs_typeI_ev hP1 1 (csmp4Bp P) L₀ x₀ JS Ca hε hε1
  obtain ⟨Y₂, hY₂, hev2⟩ := bsamp_ev2 m (csmp4Bp P) (1 + 2 * P.natDegree * Ca)
    (show 0 < costsZeta1 P.natDegree * ε by positivity)
  set ζ := costsZeta1 P.natDegree with hζ_def
  set c' := costsCut P.natDegree with hc'_def
  have hc'0 : 0 < c' := costsCut_pos _
  have hc'1 : c' ≤ 1 / 200 := costsCut_le _
  set cerr := min (ζ * ε) c' with hcerr_def
  have hcerr0 : 0 < cerr := lt_min (by positivity) hc'0
  set C0 := C + costsCGB 1 1 (costlM Lstar ε - costlH ε) +
    costsCTC 1 1 (csmp4Bp P) P.natDegree CR + 1 with hC0_def
  have hC0 : 0 ≤ C0 := by
    have h1 : 0 ≤ costsCGB 1 1 (costlM Lstar ε - costlH ε) := by
      unfold costsCGB costsCA; positivity
    have h2 : 0 ≤ costsCTC 1 1 (csmp4Bp P) P.natDegree CR := by
      unfold costsCTC; positivity
    linarith only [h1, h2, hC]
  set K := 16 ^ (m * (costlM Lstar ε + 1)) with hK_def
  have hK0 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  set Y₀ := max (max Y₀b Y₁) Y₂ with hY₀_def
  have hY₀1 : 1 ≤ Y₀ := le_trans hY₁ (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨((K : ℝ) + 1) * (C0 + 2), cerr, Y₀ ^ 2, by positivity, hcerr0, one_le_pow₀ hY₀1,
    fun X hX b θ Q₀ hQ₀ jstar m₁ hm₁ hm₁X J => ?_⟩
  have hm₁r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hY₀1) hX
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX1
  suffices key : ∀ Y : ℝ, Y = X / m₁ → ∀ Jf : Finset ℕ, Set.OrdConnected (Jf : Set ℕ) →
      (∀ n ∈ Jf, Y ≤ n) → (∀ n ∈ Jf, (n : ℝ) < 2 * Y) →
      BlockLocalRep
        (costsShape P.natDegree hP1 1 (Or.inl rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 20 hυ hL)
        ε (Y ^ ζ) k m F (θ 0) K Y (fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y)) Jf
        (((K : ℝ) + 1) * (C0 + 2) * Y ^ (-cerr)) by
    exact key _ rfl J.indices J.orderConnected J.lower J.upper
  intro Y hYdef Jf hJo hJl hJu
  have hm₁0 : (0 : ℝ) < m₁ := lt_of_lt_of_le one_pos hm₁r
  have hXY : X = m₁ * Y := by rw [hYdef]; field_simp
  have hYX12 : X ^ (1 / 2 : ℝ) ≤ Y := by
    have h1 : X / X ^ (2 * bexp) ≤ Y := by
      rw [hYdef]; exact div_le_div_of_nonneg_left hX0.le hm₁0 hm₁X
    have h2 : X / X ^ (2 * bexp) = X ^ (1 - 2 * bexp) := by
      rw [Real.rpow_sub hX0, Real.rpow_one]
    have h3 : X ^ (1 / 2 : ℝ) ≤ X ^ (1 - 2 * bexp) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hb4])
    rw [h2] at h1; exact h3.trans h1
  have hY₀Y : Y₀ ≤ Y := by
    refine le_trans ?_ hYX12
    refine csmp4_le_rpow_of (by linarith only [hY₀1]) (by norm_num) ?_
    rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hX
  have hY1 : 1 ≤ Y := le_trans hY₀1 hY₀Y
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hms : (m₁ : ℝ) ^ P.natDegree ≤ (Y ^ ζ) ^ (1 / 1000 : ℝ) := by
    have h1 : (m₁ : ℝ) ^ P.natDegree ≤ (X ^ (2 * bexp)) ^ P.natDegree :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hm₁X _
    have h2 : (X ^ (2 * bexp)) ^ P.natDegree = X ^ (2 * bexp * P.natDegree) := by
      rw [← Real.rpow_mul_natCast hX0.le]
    have h3 : X ^ (2 * bexp * P.natDegree) ≤ X ^ ((1 / 2 : ℝ) * (ζ / 1000)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hbζ])
    have h4 : X ^ ((1 / 2 : ℝ) * (ζ / 1000)) = (X ^ (1 / 2 : ℝ)) ^ (ζ / 1000) :=
      Real.rpow_mul hX0.le _ _
    have h5 : (X ^ (1 / 2 : ℝ)) ^ (ζ / 1000) ≤ Y ^ (ζ / 1000) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hYX12 (by positivity)
    have h6 : (Y ^ ζ) ^ (1 / 1000 : ℝ) = Y ^ (ζ / 1000) := by
      rw [← Real.rpow_mul hY0.le]; ring_nf
    rw [h6]; rw [h2] at h1; rw [h4] at h3; exact h1.trans (h3.trans h5)
  have hYb : Y₀b ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY₀Y
  obtain ⟨eQ, eL₀, ex₀, eup, elow, eZ, eT⟩ :=
    hev Y (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY₀Y)
  obtain ⟨eQm, etop, ex₁⟩ := hev2 Y (le_trans (le_max_right _ _) hY₀Y)
  have hG : ∀ n, ‖(fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y)) n‖ ≤ 1 := fun n => by
    simp only [cnegF]; rw [eR_eq_e, GelfondSarnak.norm_e]
  have hYc : ∀ x : ℝ, cerr ≤ x → Y ^ (-x) ≤ Y ^ (-cerr) := fun x hx =>
    csmp4_rpow_le_rpow_neg hY1 hx
  have hYpos : 0 ≤ Y ^ (-cerr) := Real.rpow_nonneg hY0.le _
  have hshort : (Jf.card : ℝ) ≤ Y ^ (1 - c') + 1 →
      BlockLocalRep
        (costsShape P.natDegree hP1 1 (Or.inl rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 20 hυ hL)
        ε (Y ^ ζ) k m F (θ 0) K Y (fun y => cnegF (blockScore m F) P {0} b θ Q₀ (m₁ * y)) Jf
        (((K : ℝ) + 1) * (C0 + 2) * Y ^ (-cerr)) := fun hcard => by
    refine bsamp_rep_mono (bsamp_rep_empty hY0 hG) ?_
    have e1 : (Y ^ (1 - c') + 1) / Y = Y ^ (-c') + 1 / Y := by
      rw [add_div, Real.rpow_sub hY0, Real.rpow_one, Real.rpow_neg hY0.le]
      field_simp
    have h1 : (Jf.card : ℝ) / Y ≤ (Y ^ (1 - c') + 1) / Y :=
      div_le_div_of_nonneg_right hcard hY0.le
    have h2 : Y ^ (-c') ≤ Y ^ (-cerr) := hYc _ (min_le_right _ _)
    have h3 : 1 / Y ≤ Y ^ (-cerr) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact hYc _ (le_trans (min_le_right _ _) (by linarith only [hc'1]))
    have h4 : 2 * Y ^ (-cerr) ≤ ((K : ℝ) + 1) * (C0 + 2) * Y ^ (-cerr) := by
      refine mul_le_mul_of_nonneg_right ?_ hYpos
      have : (1 : ℝ) ≤ (K : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) K; linarith only [this]
      nlinarith only [this, hC0]
    linarith only [e1, h1, h2, h3, h4]
  by_cases hne : Jf.Nonempty
  swap
  · apply hshort
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ Y ^ (1 - c') := Real.rpow_nonneg hY0.le _
    linarith only [this]
  obtain ⟨Anat, L, hAY, hLY, hAL, hJcard, hsub, hdiff⟩ := csmp4_Jbox Jf hJo hJl hJu hne
  by_cases hlong : Y ^ (1 - c') ≤ L
  swap
  · apply hshort
    have : (Jf.card : ℝ) ≤ L + 1 := by exact_mod_cast hJcard
    linarith only [this, not_le.mp hlong]
  have hrep := bsamp_typeI_long hb m hm F P hPI hP1 hlead k hυ hL hLs b θ Q₀ hQ₀ jstar m₁ hm₁
    hε hεE.le hgb (min_le_left _ _) hκ'0 (min_le_right _ _) h7 hbox hC hCa hx₀ hRmono hCR0
    hCR hJS1 hjjJ hXY hY1 hRlow ex₁ hms hYb eQ eL₀ ex₀ eup elow eZ eT eQm etop (le_refl K)
    Jf Anat L hAY hLY hAL hsub hdiff hlong
  refine bsamp_rep_mono hrep ?_
  have h1 : Y ^ (-(ζ * ε)) ≤ Y ^ (-cerr) := hYc _ (min_le_left _ _)
  have h2 : C0 * Y ^ (-(ζ * ε)) ≤ (C0 + 2) * Y ^ (-cerr) :=
    mul_le_mul (by linarith only) h1 (Real.rpow_nonneg hY0.le _) (by linarith only [hC0])
  have h3 := mul_le_mul_of_nonneg_left h2 hK0
  exact h3.trans (le_of_eq (by ring))

end GelfondSarnak.LocalLaws
