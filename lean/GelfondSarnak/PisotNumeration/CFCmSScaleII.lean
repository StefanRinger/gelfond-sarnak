import GelfondSarnak.PisotNumeration.CFCmSScaleI
import GelfondSarnak.PisotNumeration.CFCmpFromBox

/-!
# The averaged Type II bound at one scale

Paper, proof of Proposition `c:finite-state-comparison`, Type II: from the Type II statement
of c:arithmetic-sampling for window systems (`cfcmS_typeII`, in the form `hII`) and the
centred local saving (`hB`), the averaged Type II sums of the halved summand at the scale `Z`
are `≤ C_b M² Y Z^{-κ}` (`cfcmS_branchII`); the bad pairs are bounded trivially.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Automata
  GelfondSarnak.Transfer Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

set_option maxHeartbeats 1000000 in
/-- Paper: proof of c:finite-state-comparison, the averaged Type II bound at the scale `Z`. -/
theorem cfcmS_branchII (hP : IsPisot β) (hA1 : 1 ≤ csampA1 β) (c : Fld β) (hc : 0 < (c : ℝ))
    (Fr : PisotFrame Nm β) (hfin : (caps β).Finite) (P : Polynomial ℚ) (hPI : IntegerValued P)
    (k : ℕ) {nτ : ℕ} (τ : Fin nτ → ℕ) (D₁ : ℕ) (sh : CSampLocalShape β) (hng : sh.ng = 2)
    (hnS : sh.nS = 1) (en : Fin sh.nS → ℕ) (hen : ∀ j, en j = 0)
    {ε ζ₂ bexp X₀ C c₄ N₀ Cerr cerr x1 k0 ζb Pm Cb κ : ℝ} (n₁ : ℕ) (hζ₂ : 0 < ζ₂)
    (hε : 0 < ε) (hb0 : 0 < bexp) (hc₄ : 0 < c₄) (hCerr : 0 ≤ Cerr) (hcerr : 0 < cerr)
    (hk0 : 0 < k0)
    (hII : ∀ X : ℝ, X₀ ≤ X → ∀ (b : ℕ → ℕ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
      ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ Jt : ℕ, CFCmSWin sh ε ((Y : ℝ) ^ ζ₂) Jt ∧
        β ^ ((Jt + 1) * csampW β ε ((Y : ℝ) ^ ζ₂)) ≤
          ((M : ℝ) * Y) ^ ((P.natDegree : ℝ) - bexp / 200) ∧
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ), ∀ Sy : CFCmSSys sh, Sy.Bounded →
          Sy.TermOK (c : ℝ) (cfcmSV P b (cfcmSMM m₁ m₂) en) (Y : ℝ)
            (Jt * csampW β ε ((Y : ℝ) ^ ζ₂)) →
            CFCmpLocalRep c sh ε ((Y : ℝ) ^ ζ₂) k Sy.Fl Y
              (fun y => cfcmSAct c ε ((Y : ℝ) ^ ζ₂) Sy Q₀ (cfcmSMM m₁ m₂)
                (cfcmSV P b (cfcmSMM m₁ m₂) en) Jt (y : ℝ))
              J.indices (e m₁ m₂))
    (hB : ∀ N : ℝ, N₀ ≤ N → ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
      ∀ F : Fin sh.ng → Fin sh.nS → CFLocFactors (nτ + 1) Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) →
      ∀ E₀ : CMatEntry Q, (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true →
      ∀ (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ), 0 < Y →
        CFCmpLocalRep c sh ε N k
          (fun i j => cflocLowerValue c Fr sh.g₀ ε N (cfcmSTau τ) D₁ L i (F i j)) Y G J err →
        ‖∑ y ∈ J, G y‖ ≤ Y * (C * csampQ β ε N ^ (-c₄) + err))
    (hx1 : ∀ x, x1 ≤ x →
      k0 * x ^ P.natDegree ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (hn₁ : sh.Lstar * (2 / ε) + 2 ≤ n₁)
    (hPm : (Fintype.card Q : ℝ) * (((cfcmpTriples (Q := Q) hfin).card : ℝ) + 1) ^ n₁ ≤ Pm)
    (hζb : ζb ≤ ε * ζ₂ * bexp / 4) (hκ : κ ≤ bexp * min (ζ₂ * (ε * c₄)) cerr)
    (hCb : (Cerr + Pm ^ 2 * (max C 0 * β ^ c₄ + Cerr)) * 2 ^ (min (ζ₂ * (ε * c₄)) cerr) ≤ Cb)
    (Z : ℝ) (hZX : X₀ ≤ Z) (hZ1 : 1 ≤ Z) (hZx : x1 ≤ Z / 4)
    (hZc : (c : ℝ) / k0 ≤ (Z / 4) ^ (bexp / 200)) (hZN : N₀ ≤ (Z ^ bexp / 2) ^ ζ₂)
    (hZ4 : 4 ≤ Z ^ bexp) (L : ℕ) (hL : (L : ℝ) ≤ ζb * Real.logb β Z) (b : ℕ)
    (R : CFCmpRule nτ Q) (hR : R.Bounded) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (interval : SummationInterval Z) (M Y : ℕ) (hM : 1 ≤ M) (hY : 1 ≤ Y)
    (hMX : Z ^ bexp / 2 < (M : ℝ)) (hYX : Z ^ bexp / 2 < (Y : ℝ)) (hMY1 : Z / 4 < (M : ℝ) * Y)
    (hMY2 : (M : ℝ) * Y < 2 * Z) :
    ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
        (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₁ * n) *
          conj ((1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₂ * n))‖ ≤
      Cb * (M : ℝ) ^ 2 * Y * Z ^ (-κ) := by
  classical
  have hβ := hP.2.1
  obtain ⟨Jt, hwin, hJt1, bad, hbad, e, he0, hesum, hrep⟩ :=
    hII Z hZX (fun _ => b) Q₀ hQ₀ M Y hM hY hMX hYX hMY1 hMY2
  obtain ⟨-, hW1, hWlo, ⟨r₀, hAr, hrH, hK⟩, hHJ, hJU, hJtc⟩ := hwin
  set N := (Y : ℝ) ^ ζ₂ with hNdef
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) < Y := by linarith
  have hZ0 : 0 < Z := by linarith
  have hZb : 0 < Z ^ bexp / 2 := by have : 0 < Z ^ bexp := by positivity
                                    linarith
  have hN₀ : N₀ ≤ N := hZN.trans (Real.rpow_le_rpow hZb.le hYX.le hζ₂.le)
  have hN0 : 0 < N := by positivity
  have hLA : L ≤ csampA1 β * csampW β ε N := by
    have hlogN : Real.logb β N = ζ₂ * Real.logb β Y := Real.logb_rpow_eq_mul_logb_of_pos hY0
    have hl4 : Real.logb β 2 ≤ bexp * Real.logb β Z / 2 := by
      have h1 := Real.logb_le_logb_of_le hβ (by norm_num) hZ4
      rw [Real.logb_rpow_eq_mul_logb_of_pos hZ0, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.logb_pow] at h1
      push_cast at h1
      linarith
    have hlogY : bexp * Real.logb β Z / 2 ≤ Real.logb β Y := by
      have h1 := Real.logb_le_logb_of_le hβ hZb hYX.le
      rw [Real.logb_div (by positivity) (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos hZ0]
        at h1
      linarith
    have hlZ : 0 ≤ Real.logb β Z := Real.logb_nonneg hβ hZ1
    have i1 : ζb * Real.logb β Z ≤ ε * ζ₂ * bexp / 4 * Real.logb β Z :=
      mul_le_mul_of_nonneg_right hζb hlZ
    have i2 : ε * ζ₂ * bexp / 4 * Real.logb β Z ≤ ε * ζ₂ / 2 * Real.logb β Y := by
      have := mul_le_mul_of_nonneg_left hlogY (by positivity : 0 ≤ ε * ζ₂ / 2)
      linarith
    have hLW : (L : ℝ) ≤ csampW β ε N := by
      have : ε * Real.logb β N / 2 = ε * ζ₂ / 2 * Real.logb β Y := by rw [hlogN]; ring
      linarith
    have hLW' : L ≤ csampW β ε N := by exact_mod_cast hLW
    calc L ≤ csampW β ε N := hLW'
      _ ≤ csampA1 β * csampW β ε N := Nat.le_mul_of_pos_left _ hA1
  have hlow : ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), ∀ i j (z : ℤ),
      (Y : ℝ) ≤ (z : ℝ) → β ^ (Jt * csampW β ε N) ≤
        cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en i j (z : ℝ) / (c : ℝ) := by
    intro m₁ hm₁ m₂ hm₂ i j z hz
    simp only [cfcmSV, hen, Nat.cast_zero, add_zero]
    have hmmi : (M : ℝ) ≤ cfcmSMM (ng := sh.ng) m₁ m₂ i := by
      unfold cfcmSMM
      split_ifs
      · exact_mod_cast (Finset.mem_Ico.1 hm₁).1
      · exact_mod_cast (Finset.mem_Ico.1 hm₂).1
    have hMYz : (M : ℝ) * Y ≤ cfcmSMM (ng := sh.ng) m₁ m₂ i * z :=
      mul_le_mul hmmi hz hY0.le (by linarith)
    have hMY1' : (1 : ℝ) ≤ (M : ℝ) * Y := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      nlinarith
    refine cfcmS_low_aux hc hk0 hMY1' hMYz (hx1 _ ((hZx.trans hMY1.le).trans hMYz))
      (Nat.cast_nonneg b) ((pow_le_pow_right₀ hβ.le (Nat.mul_le_mul_right _
        (Nat.le_succ Jt))).trans hJt1)
      (hZc.trans (Real.rpow_le_rpow (by positivity) hMY1.le (by positivity)))
  have hQpos : 0 < csampQ β ε N := pow_pos (by linarith) _
  have hJt1' : Jt + 1 ≤ n₁ := by
    have : (Jt : ℝ) + 1 ≤ n₁ := by linarith
    exact_mod_cast this
  set Pc : ℝ := (Fintype.card (CFCmSOPath Q hfin (Jt - csampA1 β) ×
    CFCmSCPath Q hfin (r₀ - csampA1 β - 1) (Jt - r₀)) : ℝ) with hPc
  have hcard : Pc ≤ Pm ^ 2 := by
    have h1 := (cfcmS_card_O (Q := Q) hfin (Jt - csampA1 β) n₁ (by omega)).trans hPm
    have h2 := (cfcmS_card_C (Q := Q) hfin (r₀ - csampA1 β - 1) (Jt - r₀) n₁
      (by omega)).trans hPm
    rw [hPc, Fintype.card_prod, Nat.cast_mul, sq]
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
  set A := max C 0 * csampQ β ε N ^ (-c₄) with hAdef
  have hPc0 : 0 ≤ Pc := Nat.cast_nonneg _
  have hA0 : 0 ≤ A := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hQpos.le _)
  have hpair : ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M),
      ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
        (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₁ * n) *
          conj ((1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₂ * n))‖ ≤
        (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) + (Y : ℝ) * (Pc * A + Pc * e m₁ m₂) := by
    intro m₁ hm₁ m₂ hm₂
    by_cases hb : (m₁, m₂) ∈ bad
    · rw [ite_eq_left hb]
      have hnn : 0 ≤ (Y : ℝ) * (Pc * A + Pc * e m₁ m₂) :=
        mul_nonneg hY0.le (add_nonneg (mul_nonneg hPc0 hA0) (mul_nonneg hPc0 (he0 m₁ m₂)))
      refine le_trans ?_ (le_add_of_nonneg_right hnn)
      have hterm : ∀ n : ℕ, ‖(1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₁ * n) *
          conj ((1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₂ * n))‖ ≤ 1 := by
        intro n
        rw [norm_mul, Complex.norm_conj]
        have h1 := cfcmp_half_summand_norm c Fr R hR τ D₁ L P b Q₀ (m₁ * n)
        have h2 := cfcmp_half_summand_norm c Fr R hR τ D₁ L P b Q₀ (m₂ * n)
        nlinarith [norm_nonneg ((1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₁ * n)),
          norm_nonneg ((1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₂ * n))]
      have hsub : (pairCutoffInterval interval Y m₁ m₂).indices ⊆ Finset.Ico Y (2 * Y) :=
        Finset.filter_subset _ _
      have hc1 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hc1
      have hc2 : ((pairCutoffInterval interval Y m₁ m₂).indices.card : ℝ) ≤ (Y : ℝ) := by
        exact_mod_cast hc1.trans (by omega)
      calc _ ≤ ∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
            ‖(1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₁ * n) *
              conj ((1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₂ * n))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => hterm n
        _ ≤ (Y : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hc2
    · rw [ite_eq_right hb, zero_add]
      have h := cfcmS_boxII_paths hP c Fr hfin sh hng hnS ε N R hR τ D₁ L P hPI b Q₀ m₁ m₂ en
        hen r₀ Jt hW1 hAr hrH hK hHJ hJU hLA k (Y := (Y : ℝ)) (A := A) (err := e m₁ m₂) hY0
        hA0 (he0 m₁ m₂) (pairCutoffInterval interval Y m₁ m₂).indices
        (fun n hn => (pairCutoffInterval interval Y m₁ m₂).lower n hn) (hlow m₁ hm₁ m₂ hm₂)
        (hrep m₁ hm₁ m₂ hm₂ hb (pairCutoffInterval interval Y m₁ m₂))
        (fun F hF hok E₀ hE₀ hc' G hG =>
          (hB N hN₀ L hLA F hF hok E₀ hE₀ hc' Y G _ _ hY0 hG).trans
            (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right
              (le_max_left _ _) (Real.rpow_nonneg hQpos.le _)) _) hY0.le))
      exact h
  have hsum1 : ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) ≤ (Y : ℝ) * bad.card := by
    rw [← Finset.sum_product' (f := fun a b => if (a, b) ∈ bad then (Y : ℝ) else 0)]
    simp only [Prod.mk.eta]
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hY0.le
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hsum2 : ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      (Y : ℝ) * (Pc * A + Pc * e m₁ m₂) = (M : ℝ) ^ 2 * ((Y : ℝ) * (Pc * A)) +
        (Y : ℝ) * (Pc * ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Finset.mul_sum]
    rw [show 2 * M - M = M by omega]
    ring
  have hS : ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
        (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₁ * n) *
          conj ((1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₂ * n))‖ ≤
      (Y : ℝ) * bad.card + (M : ℝ) ^ 2 * ((Y : ℝ) * (Pc * A)) +
        (Y : ℝ) * (Pc * ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) := by
    calc _ ≤ ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
          ((if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) + (Y : ℝ) * (Pc * A + Pc * e m₁ m₂)) :=
          Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ => hpair m₁ hm₁ m₂ hm₂
      _ = (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
            (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0)) +
          ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
            (Y : ℝ) * (Pc * A + Pc * e m₁ m₂) := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := by rw [hsum2]; linarith
  have hnum := cfcmS_numII (a := min (ζ₂ * (ε * c₄)) cerr) hβ hZ1 hY1 hYX hNdef
    (cfcmS_NQ hβ hN0) hc₄.le hCerr (le_min (mul_pos hζ₂ (mul_pos hε hc₄)).le hcerr.le)
    (min_le_left _ _) (min_le_right _ _) hκ hPc0 hcard (sq_nonneg _) hbad
    hesum hS
  calc _ ≤ (Cerr + Pm ^ 2 * (max C 0 * β ^ c₄ + Cerr)) * 2 ^ (min (ζ₂ * (ε * c₄)) cerr) *
        (M : ℝ) ^ 2 * Y * Z ^ (-κ) := hnum
    _ ≤ Cb * (M : ℝ) ^ 2 * Y * Z ^ (-κ) := by
      have : 0 ≤ (M : ℝ) ^ 2 * Y * Z ^ (-κ) := by positivity
      have h := mul_le_mul_of_nonneg_right hCb this
      linarith [show (Cerr + Pm ^ 2 * (max C 0 * β ^ c₄ + Cerr)) *
          2 ^ (min (ζ₂ * (ε * c₄)) cerr) * (M : ℝ) ^ 2 * Y * Z ^ (-κ) =
        (Cerr + Pm ^ 2 * (max C 0 * β ^ c₄ + Cerr)) * 2 ^ (min (ζ₂ * (ε * c₄)) cerr) *
          ((M : ℝ) ^ 2 * Y * Z ^ (-κ)) by ring,
        show Cb * (M : ℝ) ^ 2 * Y * Z ^ (-κ) = Cb * ((M : ℝ) ^ 2 * Y * Z ^ (-κ)) by ring]

end GelfondSarnak.PisotNumeration
