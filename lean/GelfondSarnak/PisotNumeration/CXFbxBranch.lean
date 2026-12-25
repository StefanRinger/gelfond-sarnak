import GelfondSarnak.PisotNumeration.CXFbxBox
import GelfondSarnak.PisotNumeration.CFCmSScaleII

/-!
# The Type I and averaged Type II box bounds of a centred half at one scale

Paper, proof of Theorem `c:full-automata` ("Theorem `c:matrix-cube` and weight transfer
give [...]"), the analogue of `cfcmS_branchI`, `cfcmS_branchII` for the two centred halves of
case (B): from the case-(B) sampling for window systems (`CXFcmSampI`, `CXFcmSampII` at a fixed
`ε`, in the forms `hI`, `hII`), the local saving of every representation with centred lower
values (`hB`) and the box bound of one box from path expansions (`CXFbxPathI`, `CXFbxPathII`),
the box sums of the halved summand `½ e(Q₀(n)) D((P(n))_+ + b)` at the scale `Z` are
`≤ C_b (Z/m) Z^{-κ}` (Type I) and `≤ C_b M² Y Z^{-κ}` (averaged Type II).

The statements are generic in the representation predicate `Rep` and the lower values `LV`,
so that they serve both halves (`cxfcmRepP` with `cxfcmPLowerValue`, `cxfcmRepN` with
`cxfnwLowerValue`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Automata
  GelfondSarnak.Transfer Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The box bound of one Type I box from the representations of the window systems and the local
saving, with at most `Pm` paths (the form produced by `cxfbx_boxI`). -/
def CXFbxPathI (sh : CSampLocalShape β) (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ}
    (Rep : ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (LV : ℝ → ℝ → Fin sh.ng → CXFnwFactors nτ Q → ℝ → ℂ) (D : ℕ → ℂ) (P : Polynomial ℚ)
    (en : Fin sh.nS → ℕ) (ε Pm : ℝ) : Prop :=
  ∀ (N : ℝ) (Jt Jm : ℕ), CXFcmWin sh ε N Jt Jm →
  ∀ (b : ℕ) (Q₀ : Polynomial ℝ) (m : ℕ), 1 ≤ m →
  ∀ (Y A err : ℝ) (J : Finset ℕ), 0 < Y → 0 ≤ A → 0 ≤ err → (∀ y ∈ J, Y ≤ (y : ℝ)) →
    (∀ i j (z : ℤ), Y ≤ (z : ℝ) → β ^ (Jt * csampW β ε N) ≤
      cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en i j (z : ℝ)) →
    (∀ i j (z : ℤ), Y ≤ (z : ℝ) → Jm * csampW β ε N ≤
      ccharEntryIndex β (cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en i j (z : ℝ))) →
    (∀ Sy : CXFcmSys sh, Sy.Bounded →
      Sy.TermOK (cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en) Y
        (Jt * csampW β ε N) →
      Rep ε N Sy.Fl Y (fun y => cxfcmSAct ε N Sy Q₀ (fun _ : Fin sh.ng => (m : ℝ))
        (cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en) Jt Jm (y : ℝ)) J err) →
    (∀ F : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) → ∀ E₀ : CMatEntry Q,
      (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true → ∀ G : ℕ → ℂ,
      Rep ε N (fun i j => LV ε N i (F i j)) Y G J err → ‖∑ y ∈ J, G y‖ ≤ Y * (A + err)) →
    ‖∑ y ∈ J, cxfcmHalf D P b Q₀ (m * y)‖ ≤ Y * (Pm * A + Pm * err)

/-- The bound of one Type II pair (the form produced by `cxfbx_boxII`). -/
def CXFbxPathII (sh : CSampLocalShape β) (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ}
    (Rep : ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (LV : ℝ → ℝ → Fin sh.ng → CXFnwFactors nτ Q → ℝ → ℂ) (D : ℕ → ℂ) (P : Polynomial ℚ)
    (en : Fin sh.nS → ℕ) (ε Pm : ℝ) : Prop :=
  ∀ (N : ℝ) (Jt Jm : ℕ), CXFcmWin sh ε N Jt Jm →
  ∀ (b : ℕ) (Q₀ : Polynomial ℝ) (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ →
  ∀ (Y A err : ℝ) (J : Finset ℕ), 0 < Y → 0 ≤ A → 0 ≤ err → (∀ y ∈ J, Y ≤ (y : ℝ)) →
    (∀ i j (z : ℤ), Y ≤ (z : ℝ) → β ^ (Jt * csampW β ε N) ≤
      cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en i j (z : ℝ)) →
    (∀ i j (z : ℤ), Y ≤ (z : ℝ) → Jm * csampW β ε N ≤
      ccharEntryIndex β (cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en i j (z : ℝ))) →
    (∀ Sy : CXFcmSys sh, Sy.Bounded →
      Sy.TermOK (cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en) Y
        (Jt * csampW β ε N) →
      Rep ε N Sy.Fl Y (fun y => cxfcmSAct ε N Sy Q₀ (cfcmSMM (ng := sh.ng) m₁ m₂)
        (cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en) Jt Jm (y : ℝ)) J err) →
    (∀ F : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) → ∀ E₀ : CMatEntry Q,
      (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true → ∀ G : ℕ → ℂ,
      Rep ε N (fun i j => LV ε N i (F i j)) Y G J err → ‖∑ y ∈ J, G y‖ ≤ Y * (A + err)) →
    ‖∑ y ∈ J, cxfcmHalf D P b Q₀ (m₁ * y) * conj (cxfcmHalf D P b Q₀ (m₂ * y))‖ ≤
      Y * (Pm * A + Pm * err)

/-- The lower bound of the arguments of a box (`c = 1`). -/
theorem cxfbx_low (P : Polynomial ℚ) (b : ℕ) {ng nS : ℕ} (mm : Fin ng → ℝ) (en : Fin nS → ℕ)
    (hen : ∀ j, en j = 0) {k0 x1 X B δ : ℝ} (hk0 : 0 < k0) (hX : 1 ≤ X)
    (hx1 : ∀ x, x1 ≤ x → k0 * x ^ P.natDegree ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (hB : B ≤ X ^ ((P.natDegree : ℝ) - δ)) (hδ : 1 / k0 ≤ X ^ δ) (i : Fin ng)
    (j : Fin nS) (z : ℝ) (hXz : X ≤ mm i * z) (hx1X : x1 ≤ X) :
    B ≤ cfcmSV P (fun _ => b) mm en i j z := by
  simp only [cfcmSV, hen, Nat.cast_zero, add_zero]
  have h := cfcmS_low_aux (c := 1) (b := (b : ℝ))
    (p := csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) (mm i * z)) one_pos hk0 hX hXz
    (hx1 _ (hx1X.trans hXz)) (Nat.cast_nonneg b) hB hδ
  rwa [div_one] at h

set_option maxHeartbeats 1000000 in
/-- Paper: proof of c:full-automata, the Type I box bound of a centred half at the scale `Z`. -/
theorem cxfbx_branchI (hP : IsPisot β) (sh : CSampLocalShape β) (Nm : Automaton (⌊β⌋₊ + 1) Q)
    {nτ : ℕ}
    (Rep : ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (LV : ℝ → ℝ → Fin sh.ng → CXFnwFactors nτ Q → ℝ → ℂ) (D : ℕ → ℂ) (P : Polynomial ℚ)
    (k : ℕ) (en : Fin sh.nS → ℕ) (hen : ∀ j, en j = 0)
    {ε ζ₁ bexp X₀ C c₄ N₀ Cerr cerr x1 k0 Pm Cb κ : ℝ} (hζ₁ : 0 < ζ₁) (hε : 0 < ε)
    (hb4 : bexp ≤ 1 / 4) (hc₄ : 0 < c₄) (hCerr : 0 ≤ Cerr) (hcerr : 0 < cerr) (hk0 : 0 < k0) (hPm0 : 0 ≤ Pm)
    (hI : ∀ X : ℝ, X₀ ≤ X → ∀ (b : ℕ → ℕ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
      ∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      ∃ Jt Jm : ℕ, CXFcmWin sh ε ((X / m₁) ^ ζ₁) Jt Jm ∧
        β ^ ((Jt + 1) * csampW β ε ((X / m₁) ^ ζ₁)) ≤ X ^ ((P.natDegree : ℝ) - 1 / 100) ∧
        (∀ i j (z : ℤ), X / m₁ ≤ (z : ℝ) → Jm * csampW β ε ((X / m₁) ^ ζ₁) ≤
          ccharEntryIndex β (cfcmSV P b (fun _ : Fin sh.ng => (m₁ : ℝ)) en i j (z : ℝ))) ∧
        ∀ Sy : CXFcmSys sh, Sy.Bounded →
          Sy.TermOK (cfcmSV P b (fun _ => (m₁ : ℝ)) en) (X / m₁)
            (Jt * csampW β ε ((X / m₁) ^ ζ₁)) →
          Rep ε ((X / m₁) ^ ζ₁) Sy.Fl (X / m₁)
            (fun y => cxfcmSAct ε ((X / m₁) ^ ζ₁) Sy Q₀ (fun _ => (m₁ : ℝ))
              (cfcmSV P b (fun _ => (m₁ : ℝ)) en) Jt Jm (y : ℝ))
            J.indices (Cerr * (X / m₁) ^ (-cerr)))
    (hB : ∀ N : ℝ, N₀ ≤ N →
      ∀ F : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) →
      ∀ E₀ : CMatEntry Q, (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true →
      ∀ (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ), 0 < Y →
        Rep ε N (fun i j => LV ε N i (F i j)) Y G J err →
        ‖∑ y ∈ J, G y‖ ≤ Y * (C * csampQ β ε N ^ (-c₄) + err))
    (hpath : CXFbxPathI sh Nm Rep LV D P en ε Pm)
    (hx1 : ∀ x, x1 ≤ x →
      k0 * x ^ P.natDegree ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (hκ : κ ≤ min (ζ₁ * (ε * c₄)) cerr / 2)
    (hCb : Pm * (max C 0 * β ^ c₄ + Cerr) ≤ Cb)
    (Z : ℝ) (hZX : X₀ ≤ Z) (hZ1 : 1 ≤ Z) (hZx : x1 ≤ Z) (hZc : 1 / k0 ≤ Z ^ (1 / 100 : ℝ))
    (hZN : N₀ ≤ Z ^ (ζ₁ / 2)) (b : ℕ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (m : ℕ) (hm : 1 ≤ m) (hmZ : (m : ℝ) ≤ Z ^ (2 * bexp)) (J : SummationInterval (Z / m)) :
    ‖∑ y ∈ J.indices, cxfcmHalf D P b Q₀ (m * y)‖ ≤ Cb * (Z / m) * Z ^ (-κ) := by
  have hβ := hP.2.1
  obtain ⟨Jt, Jm, hwin, hJt1, hdep, hrep⟩ := hI Z hZX (fun _ => b) Q₀ hQ₀ m hm hmZ J
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hZ0 : 0 < Z := by linarith
  have hYZ : Z ^ (1 / 2 : ℝ) ≤ Z / m := by
    rw [le_div_iff₀ hm0]
    have h1 : (m : ℝ) ≤ Z ^ (1 / 2 : ℝ) :=
      hmZ.trans (Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith))
    have h2 : Z ^ (1 / 2 : ℝ) * Z ^ (1 / 2 : ℝ) = Z := by
      rw [← Real.rpow_add hZ0]; norm_num
    nlinarith [Real.rpow_nonneg hZ0.le (1 / 2 : ℝ)]
  have hY1 : 1 ≤ Z / m := (Real.one_le_rpow hZ1 (by norm_num)).trans hYZ
  have hY0 : 0 < Z / m := by linarith
  set N := (Z / m) ^ ζ₁ with hNdef
  have hNZ : Z ^ (ζ₁ / 2) ≤ N := by
    calc Z ^ (ζ₁ / 2) = (Z ^ (1 / 2 : ℝ)) ^ ζ₁ := by rw [← Real.rpow_mul hZ0.le]; ring_nf
      _ ≤ N := Real.rpow_le_rpow (by positivity) hYZ hζ₁.le
  have hN₀ : N₀ ≤ N := hZN.trans hNZ
  have hN0 : 0 < N := by positivity
  have hlow : ∀ i j (z : ℤ), Z / m ≤ (z : ℝ) → β ^ (Jt * csampW β ε N) ≤
      cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en i j (z : ℝ) := by
    intro i j z hz
    have hmz : Z ≤ (m : ℝ) * z := by
      rw [div_le_iff₀ hm0] at hz
      linarith
    refine cxfbx_low P b _ en hen hk0 hZ1 hx1 ?_ hZc i j _ hmz hZx
    refine (pow_le_pow_right₀ hβ.le ?_).trans hJt1
    exact Nat.mul_le_mul_right _ (Nat.le_succ Jt)
  have hQpos : 0 < csampQ β ε N := pow_pos (by linarith) _
  have hpaths := hpath N Jt Jm hwin b Q₀ m hm (Z / m) (max C 0 * csampQ β ε N ^ (-c₄))
    (Cerr * (Z / m) ^ (-cerr)) J.indices hY0
    (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hQpos.le _)) (by positivity)
    (fun y hy => J.lower y hy) hlow hdep hrep (fun F hF hok E₀ hE₀ hc' G hG =>
      (hB N hN₀ F hF hok E₀ hE₀ hc' (Z / m) G J.indices _ hY0 hG).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (Real.rpow_nonneg hQpos.le _)) _) hY0.le))
  have hnum := cfcmS_numI (a := min (ζ₁ * (ε * c₄)) cerr) hβ hZ1 hY1 hYZ hNdef
    (cfcmS_NQ hβ hN0) hc₄.le hCerr (le_min (mul_pos hζ₁ (mul_pos hε hc₄)).le hcerr.le)
    (min_le_left _ _) (min_le_right _ _) hκ hPm0 le_rfl hpaths
  calc _ ≤ Pm * (max C 0 * β ^ c₄ + Cerr) * (Z / m) * Z ^ (-κ) := hnum
    _ ≤ Cb * (Z / m) * Z ^ (-κ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hY0.le) (by positivity)

set_option maxHeartbeats 1000000 in
/-- Paper: proof of c:full-automata, the averaged Type II bound of a centred half at the
scale `Z`. -/
theorem cxfbx_branchII (hP : IsPisot β) (sh : CSampLocalShape β) (Nm : Automaton (⌊β⌋₊ + 1) Q)
    {nτ : ℕ}
    (Rep : ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (LV : ℝ → ℝ → Fin sh.ng → CXFnwFactors nτ Q → ℝ → ℂ) {D : ℕ → ℂ}
    (hD : ∀ v, ‖D v‖ ≤ 2) (P : Polynomial ℚ)
    (k : ℕ) (en : Fin sh.nS → ℕ) (hen : ∀ j, en j = 0)
    {ε ζ₂ bexp X₀ C c₄ N₀ Cerr cerr x1 k0 Pm Cb κ : ℝ} (hζ₂ : 0 < ζ₂) (hε : 0 < ε)
    (hb0 : 0 < bexp) (hc₄ : 0 < c₄) (hCerr : 0 ≤ Cerr) (hcerr : 0 < cerr) (hk0 : 0 < k0)
    (hPm0 : 0 ≤ Pm)
    (hII : ∀ X : ℝ, X₀ ≤ X → ∀ (b : ℕ → ℕ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
      ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
        X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ Jt Jm : ℕ, CXFcmWin sh ε ((Y : ℝ) ^ ζ₂) Jt Jm ∧
        β ^ ((Jt + 1) * csampW β ε ((Y : ℝ) ^ ζ₂)) ≤
          ((M : ℝ) * Y) ^ ((P.natDegree : ℝ) - bexp / 200) ∧
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
      ∃ err : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ err m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), err m₁ m₂) ≤
          Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          (∀ i j (z : ℤ), (Y : ℝ) ≤ (z : ℝ) → Jm * csampW β ε ((Y : ℝ) ^ ζ₂) ≤
            ccharEntryIndex β (cfcmSV P b (cfcmSMM (ng := sh.ng) m₁ m₂) en i j (z : ℝ))) ∧
          ∀ J : SummationInterval (Y : ℝ), ∀ Sy : CXFcmSys sh, Sy.Bounded →
          Sy.TermOK (cfcmSV P b (cfcmSMM m₁ m₂) en) (Y : ℝ) (Jt * csampW β ε ((Y : ℝ) ^ ζ₂)) →
            Rep ε ((Y : ℝ) ^ ζ₂) Sy.Fl Y
              (fun y => cxfcmSAct ε ((Y : ℝ) ^ ζ₂) Sy Q₀ (cfcmSMM m₁ m₂)
                (cfcmSV P b (cfcmSMM m₁ m₂) en) Jt Jm (y : ℝ))
              J.indices (err m₁ m₂))
    (hB : ∀ N : ℝ, N₀ ≤ N →
      ∀ F : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) →
      ∀ E₀ : CMatEntry Q, (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true →
      ∀ (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ), 0 < Y →
        Rep ε N (fun i j => LV ε N i (F i j)) Y G J err →
        ‖∑ y ∈ J, G y‖ ≤ Y * (C * csampQ β ε N ^ (-c₄) + err))
    (hpath : CXFbxPathII sh Nm Rep LV D P en ε Pm)
    (hx1 : ∀ x, x1 ≤ x →
      k0 * x ^ P.natDegree ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x)
    (hκ : κ ≤ bexp * min (ζ₂ * (ε * c₄)) cerr)
    (hCb : (Cerr + Pm * (max C 0 * β ^ c₄ + Cerr)) * 2 ^ (min (ζ₂ * (ε * c₄)) cerr) ≤ Cb)
    (Z : ℝ) (hZX : X₀ ≤ Z) (hZ1 : 1 ≤ Z) (hZx : x1 ≤ Z / 4)
    (hZc : 1 / k0 ≤ (Z / 4) ^ (bexp / 200)) (hZN : N₀ ≤ (Z ^ bexp / 2) ^ ζ₂)
    (b : ℕ) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (interval : SummationInterval Z) (M Y : ℕ) (hM : 1 ≤ M) (hY : 1 ≤ Y)
    (hMX : Z ^ bexp / 2 < (M : ℝ)) (hYX : Z ^ bexp / 2 < (Y : ℝ)) (hMY1 : Z / 4 < (M : ℝ) * Y)
    (hMY2 : (M : ℝ) * Y < 2 * Z) :
    ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
        cxfcmHalf D P b Q₀ (m₁ * n) * conj (cxfcmHalf D P b Q₀ (m₂ * n))‖ ≤
      Cb * (M : ℝ) ^ 2 * Y * Z ^ (-κ) := by
  classical
  have hβ := hP.2.1
  obtain ⟨Jt, Jm, hwin, hJt1, bad, hbad, e, he0, hesum, hrep⟩ :=
    hII Z hZX (fun _ => b) Q₀ hQ₀ M Y hM hY hMX hYX hMY1 hMY2
  set N := (Y : ℝ) ^ ζ₂ with hNdef
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0 : ℝ) < Y := by linarith
  have hZ0 : 0 < Z := by linarith
  have hZb : 0 < Z ^ bexp / 2 := by have : 0 < Z ^ bexp := by positivity
                                    linarith
  have hN₀ : N₀ ≤ N := hZN.trans (Real.rpow_le_rpow hZb.le hYX.le hζ₂.le)
  have hN0 : 0 < N := by positivity
  have hlow : ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), ∀ i j (z : ℤ),
      (Y : ℝ) ≤ (z : ℝ) → β ^ (Jt * csampW β ε N) ≤
        cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en i j (z : ℝ) := by
    intro m₁ hm₁ m₂ hm₂ i j z hz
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
    refine cxfbx_low (δ := bexp / 200) P b _ en hen hk0 hMY1' hx1
      ((pow_le_pow_right₀ hβ.le (Nat.mul_le_mul_right _ (Nat.le_succ Jt))).trans hJt1) ?_ i j _
      hMYz (hZx.trans hMY1.le)
    · exact hZc.trans (Real.rpow_le_rpow (by positivity) hMY1.le (by positivity))
  have hQpos : 0 < csampQ β ε N := pow_pos (by linarith) _
  set A := max C 0 * csampQ β ε N ^ (-c₄) with hAdef
  have hA0 : 0 ≤ A := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hQpos.le _)
  have hpair : ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M),
      ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
        cxfcmHalf D P b Q₀ (m₁ * n) * conj (cxfcmHalf D P b Q₀ (m₂ * n))‖ ≤
        (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) + (Y : ℝ) * (Pm * A + Pm * e m₁ m₂) := by
    intro m₁ hm₁ m₂ hm₂
    by_cases hb : (m₁, m₂) ∈ bad
    · rw [ite_eq_left hb]
      have hnn : 0 ≤ (Y : ℝ) * (Pm * A + Pm * e m₁ m₂) :=
        mul_nonneg hY0.le (add_nonneg (mul_nonneg hPm0 hA0) (mul_nonneg hPm0 (he0 m₁ m₂)))
      refine le_trans ?_ (le_add_of_nonneg_right hnn)
      have hterm : ∀ n : ℕ, ‖cxfcmHalf D P b Q₀ (m₁ * n) *
          conj (cxfcmHalf D P b Q₀ (m₂ * n))‖ ≤ 1 := by
        intro n
        rw [norm_mul, Complex.norm_conj]
        have h1 := cxfcm_half_norm_le hD P b Q₀ (m₁ * n)
        have h2 := cxfcm_half_norm_le hD P b Q₀ (m₂ * n)
        nlinarith [norm_nonneg (cxfcmHalf D P b Q₀ (m₁ * n)),
          norm_nonneg (cxfcmHalf D P b Q₀ (m₂ * n))]
      have hsub : (pairCutoffInterval interval Y m₁ m₂).indices ⊆ Finset.Ico Y (2 * Y) :=
        Finset.filter_subset _ _
      have hc1 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hc1
      have hc2 : ((pairCutoffInterval interval Y m₁ m₂).indices.card : ℝ) ≤ (Y : ℝ) := by
        exact_mod_cast hc1.trans (by omega)
      calc _ ≤ ∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
            ‖cxfcmHalf D P b Q₀ (m₁ * n) * conj (cxfcmHalf D P b Q₀ (m₂ * n))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => hterm n
        _ ≤ (Y : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hc2
    · rw [ite_eq_right hb, zero_add]
      obtain ⟨hdep, hrep'⟩ := hrep m₁ hm₁ m₂ hm₂ hb
      have hm₁1 : 1 ≤ m₁ := hM.trans (Finset.mem_Ico.1 hm₁).1
      have hm₂1 : 1 ≤ m₂ := hM.trans (Finset.mem_Ico.1 hm₂).1
      exact hpath N Jt Jm hwin b Q₀ m₁ m₂ hm₁1 hm₂1 (Y : ℝ) A (e m₁ m₂)
        (pairCutoffInterval interval Y m₁ m₂).indices hY0 hA0 (he0 m₁ m₂)
        (fun n hn => (pairCutoffInterval interval Y m₁ m₂).lower n hn) (hlow m₁ hm₁ m₂ hm₂)
        hdep (hrep' (pairCutoffInterval interval Y m₁ m₂))
        (fun F hF hok E₀ hE₀ hc' G hG =>
          (hB N hN₀ F hF hok E₀ hE₀ hc' Y G _ _ hY0 hG).trans
            (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right
              (le_max_left _ _) (Real.rpow_nonneg hQpos.le _)) _) hY0.le))
  have hsum1 : ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) ≤ (Y : ℝ) * bad.card := by
    rw [← Finset.sum_product' (f := fun a b => if (a, b) ∈ bad then (Y : ℝ) else 0)]
    simp only [Prod.mk.eta]
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hY0.le
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hsum2 : ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      (Y : ℝ) * (Pm * A + Pm * e m₁ m₂) = (M : ℝ) ^ 2 * ((Y : ℝ) * (Pm * A)) +
        (Y : ℝ) * (Pm * ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Finset.mul_sum]
    rw [show 2 * M - M = M by omega]
    ring
  have hS : ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
      ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
        cxfcmHalf D P b Q₀ (m₁ * n) * conj (cxfcmHalf D P b Q₀ (m₂ * n))‖ ≤
      (Y : ℝ) * bad.card + (M : ℝ) ^ 2 * ((Y : ℝ) * (Pm * A)) +
        (Y : ℝ) * (Pm * ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) := by
    calc _ ≤ ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
          ((if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) + (Y : ℝ) * (Pm * A + Pm * e m₁ m₂)) :=
          Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ => hpair m₁ hm₁ m₂ hm₂
      _ = (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
            (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0)) +
          ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
            (Y : ℝ) * (Pm * A + Pm * e m₁ m₂) := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := by rw [hsum2]; linarith
  have hnum := cfcmS_numII (a := min (ζ₂ * (ε * c₄)) cerr) hβ hZ1 hY1 hYX hNdef
    (cfcmS_NQ hβ hN0) hc₄.le hCerr (le_min (mul_pos hζ₂ (mul_pos hε hc₄)).le hcerr.le)
    (min_le_left _ _) (min_le_right _ _) hκ hPm0 le_rfl (sq_nonneg _) hbad hesum hS
  calc _ ≤ (Cerr + Pm * (max C 0 * β ^ c₄ + Cerr)) * 2 ^ (min (ζ₂ * (ε * c₄)) cerr) *
        (M : ℝ) ^ 2 * Y * Z ^ (-κ) := hnum
    _ ≤ Cb * (M : ℝ) ^ 2 * Y * Z ^ (-κ) := by
      have : 0 ≤ (M : ℝ) ^ 2 * Y * Z ^ (-κ) := by positivity
      have h := mul_le_mul_of_nonneg_right hCb this
      linarith [show (Cerr + Pm * (max C 0 * β ^ c₄ + Cerr)) *
          2 ^ (min (ζ₂ * (ε * c₄)) cerr) * (M : ℝ) ^ 2 * Y * Z ^ (-κ) =
        (Cerr + Pm * (max C 0 * β ^ c₄ + Cerr)) * 2 ^ (min (ζ₂ * (ε * c₄)) cerr) *
          ((M : ℝ) ^ 2 * Y * Z ^ (-κ)) by ring,
        show Cb * (M : ℝ) ^ 2 * Y * Z ^ (-κ) = Cb * ((M : ℝ) ^ 2 * Y * Z ^ (-κ)) by ring]

end GelfondSarnak.PisotNumeration
