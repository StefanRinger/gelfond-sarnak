import GelfondSarnak.PisotNumeration.CXFbxBranch
import GelfondSarnak.PisotNumeration.CFCmSFinal

/-!
# The box bounds of a centred half from sampling, paths and local savings

Paper, proof of Theorem `c:full-automata` ("Theorem `c:matrix-cube` and weight transfer give,
uniformly in shifts, intervals, progressions and twists, (c:full-centred)"), the analogue of
`cfcmS_box_assemble` for a centred half `D` of case (B):

* `cxfbx_box_assemble`: at a fixed `ε`, the Type I and Type II branches (`cxfbx_branchI`,
  `cxfbx_branchII`) give the box bounds `CXFcmBoxBounds D P k bexp κ Cb Z₀` with
  `κ = min(a₁/2, b a₂, 1/2)`;
* `cxfbx_box_of_samp`: the box bounds from the case-(B) sampling statement for window systems
  (`CXFcmSampStatement`), the local saving in one box for both shapes and the path bounds of
  one box for every small `ε`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Automata
  GelfondSarnak.Transfer Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1000000 in
/-- Paper: proof of c:full-automata, the box bounds of a centred half from the Type I and
Type II branches at a fixed `ε`. -/
theorem cxfbx_box_assemble (hP : IsPisot β) (sh₁ sh₂ : CSampLocalShape β)
    (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ}
    (Rep₁ : ℝ → ℝ → (Fin sh₁.ng → Fin sh₁.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (Rep₂ : ℝ → ℝ → (Fin sh₂.ng → Fin sh₂.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (LV₁ : ℝ → ℝ → Fin sh₁.ng → CXFnwFactors nτ Q → ℝ → ℂ)
    (LV₂ : ℝ → ℝ → Fin sh₂.ng → CXFnwFactors nτ Q → ℝ → ℂ) {D : ℕ → ℂ}
    (hD : ∀ v, ‖D v‖ ≤ 2) (P : Polynomial ℚ) (k : ℕ) (en₁ : Fin sh₁.nS → ℕ)
    (hen₁ : ∀ j, en₁ j = 0) (en₂ : Fin sh₂.nS → ℕ) (hen₂ : ∀ j, en₂ j = 0)
    {ε ζ₁ ζ₂ bexp X₁ X₂ C₁ C₂ c₄₁ c₄₂ N₀₁ N₀₂ Cerr₁ Cerr₂ cerr₁ cerr₂ x1 k0 Pm₁ Pm₂ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ₂ : 0 < ζ₂) (hε : 0 < ε) (hb0 : 0 < bexp)
    (hb4 : bexp ≤ 1 / 4) (hc₄₁ : 0 < c₄₁) (hc₄₂ : 0 < c₄₂) (hCerr₁ : 0 ≤ Cerr₁)
    (hCerr₂ : 0 ≤ Cerr₂) (hcerr₁ : 0 < cerr₁) (hcerr₂ : 0 < cerr₂) (hx10 : 0 ≤ x1)
    (hk0 : 0 < k0) (hPm₁ : 0 ≤ Pm₁) (hPm₂ : 0 ≤ Pm₂)
    (hI : ∀ X : ℝ, X₁ ≤ X → ∀ (b : ℕ → ℕ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
      ∀ m₁ : ℕ, 1 ≤ m₁ → (m₁ : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m₁),
      ∃ Jt Jm : ℕ, CXFcmWin sh₁ ε ((X / m₁) ^ ζ₁) Jt Jm ∧
        β ^ ((Jt + 1) * csampW β ε ((X / m₁) ^ ζ₁)) ≤ X ^ ((P.natDegree : ℝ) - 1 / 100) ∧
        (∀ i j (z : ℤ), X / m₁ ≤ (z : ℝ) → Jm * csampW β ε ((X / m₁) ^ ζ₁) ≤
          ccharEntryIndex β (cfcmSV P b (fun _ : Fin sh₁.ng => (m₁ : ℝ)) en₁ i j (z : ℝ))) ∧
        ∀ Sy : CXFcmSys sh₁, Sy.Bounded →
          Sy.TermOK (cfcmSV P b (fun _ => (m₁ : ℝ)) en₁) (X / m₁)
            (Jt * csampW β ε ((X / m₁) ^ ζ₁)) →
          Rep₁ ε ((X / m₁) ^ ζ₁) Sy.Fl (X / m₁)
            (fun y => cxfcmSAct ε ((X / m₁) ^ ζ₁) Sy Q₀ (fun _ => (m₁ : ℝ))
              (cfcmSV P b (fun _ => (m₁ : ℝ)) en₁) Jt Jm (y : ℝ))
            J.indices (Cerr₁ * (X / m₁) ^ (-cerr₁)))
    (hII : ∀ X : ℝ, X₂ ≤ X → ∀ (b : ℕ → ℕ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
      ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
        X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ Jt Jm : ℕ, CXFcmWin sh₂ ε ((Y : ℝ) ^ ζ₂) Jt Jm ∧
        β ^ ((Jt + 1) * csampW β ε ((Y : ℝ) ^ ζ₂)) ≤
          ((M : ℝ) * Y) ^ ((P.natDegree : ℝ) - bexp / 200) ∧
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr₂ * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr₂) ∧
      ∃ err : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ err m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), err m₁ m₂) ≤
          Cerr₂ * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr₂) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          (∀ i j (z : ℤ), (Y : ℝ) ≤ (z : ℝ) → Jm * csampW β ε ((Y : ℝ) ^ ζ₂) ≤
            ccharEntryIndex β (cfcmSV P b (cfcmSMM (ng := sh₂.ng) m₁ m₂) en₂ i j (z : ℝ))) ∧
          ∀ J : SummationInterval (Y : ℝ), ∀ Sy : CXFcmSys sh₂, Sy.Bounded →
          Sy.TermOK (cfcmSV P b (cfcmSMM m₁ m₂) en₂) (Y : ℝ) (Jt * csampW β ε ((Y : ℝ) ^ ζ₂)) →
            Rep₂ ε ((Y : ℝ) ^ ζ₂) Sy.Fl Y
              (fun y => cxfcmSAct ε ((Y : ℝ) ^ ζ₂) Sy Q₀ (cfcmSMM m₁ m₂)
                (cfcmSV P b (cfcmSMM m₁ m₂) en₂) Jt Jm (y : ℝ))
              J.indices (err m₁ m₂))
    (hB₁ : ∀ N : ℝ, N₀₁ ≤ N →
      ∀ F : Fin sh₁.ng → Fin sh₁.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh₁.g₀ j).ent) →
      ∀ E₀ : CMatEntry Q, (F sh₁.g₀ sh₁.jstar).ent = some E₀ → E₀.centred = true →
      ∀ (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ), 0 < Y →
        Rep₁ ε N (fun i j => LV₁ ε N i (F i j)) Y G J err →
        ‖∑ y ∈ J, G y‖ ≤ Y * (C₁ * csampQ β ε N ^ (-c₄₁) + err))
    (hB₂ : ∀ N : ℝ, N₀₂ ≤ N →
      ∀ F : Fin sh₂.ng → Fin sh₂.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh₂.g₀ j).ent) →
      ∀ E₀ : CMatEntry Q, (F sh₂.g₀ sh₂.jstar).ent = some E₀ → E₀.centred = true →
      ∀ (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ), 0 < Y →
        Rep₂ ε N (fun i j => LV₂ ε N i (F i j)) Y G J err →
        ‖∑ y ∈ J, G y‖ ≤ Y * (C₂ * csampQ β ε N ^ (-c₄₂) + err))
    (hpI : CXFbxPathI sh₁ Nm Rep₁ LV₁ D P en₁ ε Pm₁)
    (hpII : CXFbxPathII sh₂ Nm Rep₂ LV₂ D P en₂ ε Pm₂)
    (hx1 : ∀ x, x1 ≤ x →
      k0 * x ^ P.natDegree ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x) :
    ∃ κ Cb Z₀ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ CXFcmBoxBounds D P k bexp κ Cb Z₀ := by
  have hβ := hP.2.1
  obtain ⟨a₁, ha₁⟩ : ∃ a : ℝ, a = min (ζ₁ * (ε * c₄₁)) cerr₁ := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a : ℝ, a = min (ζ₂ * (ε * c₄₂)) cerr₂ := ⟨_, rfl⟩
  have ha₁0 : 0 < a₁ := by rw [ha₁]; exact lt_min (by positivity) hcerr₁
  have ha₂0 : 0 < a₂ := by rw [ha₂]; exact lt_min (by positivity) hcerr₂
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (min (a₁ / 2) (bexp * a₂)) (1 / 2) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]; exact lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hκ1 : κ ≤ a₁ / 2 := by rw [hκ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ bexp * a₂ := by rw [hκ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ 1 / 2 := by rw [hκ]; exact min_le_right _ _
  obtain ⟨Cb₁, hCb₁⟩ : ∃ C : ℝ, C = Pm₁ * (max C₁ 0 * β ^ c₄₁ + Cerr₁) := ⟨_, rfl⟩
  obtain ⟨Cb₂, hCb₂⟩ : ∃ C : ℝ,
      C = (Cerr₂ + Pm₂ * (max C₂ 0 * β ^ c₄₂ + Cerr₂)) * 2 ^ a₂ := ⟨_, rfl⟩
  have hCb₁0 : 0 ≤ Cb₁ := by
    have := le_max_right C₁ 0
    have : 0 ≤ β ^ c₄₁ := by positivity
    rw [hCb₁]; positivity
  have hCb₂0 : 0 ≤ Cb₂ := by
    have := le_max_right C₂ 0
    have : 0 ≤ β ^ c₄₂ := by positivity
    rw [hCb₂]; positivity
  obtain ⟨ck, hck⟩ : ∃ x : ℝ, x = 1 / k0 := ⟨_, rfl⟩
  have hck0 : 0 ≤ ck := by rw [hck]; positivity
  refine ⟨κ, Cb₁ + Cb₂, max (max (max X₁ X₂) (max 1 (4 * x1)))
    (max (max (ck ^ (1 / (1 / 100 : ℝ))) (4 * ck ^ (1 / (bexp / 200))))
      (max ((max N₀₁ 1) ^ (1 / (ζ₁ / 2)))
        (max ((2 * (max N₀₂ 1) ^ (1 / ζ₂)) ^ (1 / bexp)) ((4 : ℝ) ^ (1 / bexp))))),
    hκ0, hκ3, ?_⟩
  intro Z hZ b Q₀ hQ₀
  simp only [max_le_iff] at hZ
  obtain ⟨⟨⟨hZX₁, hZX₂⟩, hZ1, hZ4x⟩, ⟨hZc₁, hZc₂⟩, hZN₁, hZN₂, hZ4⟩ := hZ
  refine ⟨fun m hm hmZ J => ?_, fun interval M Y hM hY hMX hYX hMY1 hMY2 => ?_⟩
  · -- Type I
    refine cxfbx_branchI hP sh₁ Nm Rep₁ LV₁ D P k en₁ hen₁ hζ₁ hε hb4 hc₄₁ hCerr₁ hcerr₁ hk0
      hPm₁ hI hB₁ hpI hx1 (by rw [← ha₁]; exact hκ1) (by rw [hCb₁]; linarith) Z hZX₁ hZ1
      ((le_mul_of_one_le_left hx10 (by norm_num)).trans hZ4x)
      (by rw [← hck]; exact cfcmS_rpow_inv hck0 (by norm_num) hZc₁)
      ((le_max_left N₀₁ 1).trans (cfcmS_rpow_inv (le_trans zero_le_one (le_max_right _ _))
        (by positivity) hZN₁))
      b Q₀ hQ₀ m hm hmZ J
  · -- Type II
    have hN1 : 0 ≤ (max N₀₂ 1) ^ (1 / ζ₂) := by
      have : (0 : ℝ) ≤ max N₀₂ 1 := le_trans zero_le_one (le_max_right _ _)
      positivity
    have hZb : 2 * (max N₀₂ 1) ^ (1 / ζ₂) ≤ Z ^ bexp :=
      cfcmS_rpow_inv (by positivity) hb0 hZN₂
    have hZN' : N₀₂ ≤ (Z ^ bexp / 2) ^ ζ₂ :=
      (le_max_left N₀₂ 1).trans (cfcmS_rpow_inv (le_trans zero_le_one (le_max_right _ _))
        hζ₂ (by linarith))
    have hZc' : ck ^ (1 / (bexp / 200)) ≤ Z / 4 := by linarith
    refine cxfbx_branchII hP sh₂ Nm Rep₂ LV₂ hD P k en₂ hen₂ hζ₂ hε hb0 hc₄₂ hCerr₂ hcerr₂ hk0
      hPm₂ hII hB₂ hpII hx1 (by rw [← ha₂]; exact hκ2)
      (by rw [hCb₂] at hCb₂0 ⊢; rw [ha₂] at *; linarith) Z hZX₂ hZ1
      (by linarith) (by rw [← hck]; exact cfcmS_rpow_inv hck0 (by positivity) hZc')
      hZN' b Q₀ hQ₀ interval M Y hM hY hMX hYX hMY1 hMY2

set_option maxHeartbeats 1000000 in
/-- Paper: proof of c:full-automata ("Theorem `c:matrix-cube` and weight transfer give
[...]"), the box bounds of a centred half `D` from the case-(B) sampling for window systems
(`CXFcmSampStatement β Rep`), the local saving in one box for every shape (`hBR`) and the
path bounds of one box (`hpI`, `hpII`) for every small `ε > 0`. -/
theorem cxfbx_box_of_samp (hP : IsPisot β) (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ}
    (Rep : (sh : CSampLocalShape β) → ℕ →
      ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (LV : (sh : CSampLocalShape β) → ℝ → ℝ → Fin sh.ng → CXFnwFactors nτ Q → ℝ → ℂ)
    (hsamp : CXFcmSampStatement β Rep) {D : ℕ → ℂ} (hD : ∀ v, ‖D v‖ ≤ 2)
    (P : Polynomial ℚ) (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (hPpos : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (k : ℕ)
    (hBR : ∀ sh : CSampLocalShape β, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C c₄ N₀ : ℝ, 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ F : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
        (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) →
        ∀ E₀ : CMatEntry Q, (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true →
        ∀ (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ), 0 < Y →
          Rep sh k ε N (fun i j => LV sh ε N i (F i j)) Y G J err →
          ‖∑ y ∈ J, G y‖ ≤ Y * (C * csampQ β ε N ^ (-c₄) + err))
    (hpI : ∀ sh : CSampLocalShape β, sh.ng = 1 → sh.nS = 1 → ∃ ε₃ : ℝ, 0 < ε₃ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₃ →
      ∃ Pm : ℝ, 0 ≤ Pm ∧ CXFbxPathI sh Nm (Rep sh k) (LV sh) D P (fun _ => 0) ε Pm)
    (hpII : ∀ sh : CSampLocalShape β, sh.ng = 2 → sh.nS = 1 → ∃ ε₃ : ℝ, 0 < ε₃ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₃ →
      ∃ Pm : ℝ, 0 ≤ Pm ∧ CXFbxPathII sh Nm (Rep sh k) (LV sh) D P (fun _ => 0) ε Pm) :
    ∃ bexp κ Cb Z₀ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ 0 < κ ∧ κ ≤ 1 / 2 ∧
      CXFcmBoxBounds D P k bexp κ Cb Z₀ := by
  obtain ⟨bexp, ζ₁, ζ₂, hb0, hb4, hζ₂0, hζ₂₁, sh₁, sh₂, hng₁, hnS₁, hng₂, hnS₂, hI, hII⟩ :=
    hsamp P hPI hP1 hlead hPpos k
  have hζ₁0 : 0 < ζ₁ := hζ₂0.trans_le hζ₂₁
  obtain ⟨ε₀₁, hε₀₁, hrep₁⟩ := hBR sh₁
  obtain ⟨ε₀₂, hε₀₂, hrep₂⟩ := hBR sh₂
  obtain ⟨ε₁, hε₁, hI'⟩ := hI
  obtain ⟨ε₂, hε₂, hII'⟩ := hII
  obtain ⟨ε₃, hε₃, hp₁'⟩ := hpI sh₁ hng₁ hnS₁
  obtain ⟨ε₄, hε₄, hp₂'⟩ := hpII sh₂ hng₂ hnS₂
  obtain ⟨ε, hεdef⟩ : ∃ e : ℝ,
      e = min (min (min ε₀₁ ε₀₂) (min ε₁ ε₂)) (min ε₃ ε₄) / 2 := ⟨_, rfl⟩
  have hεpos : 0 < min (min (min ε₀₁ ε₀₂) (min ε₁ ε₂)) (min ε₃ ε₄) :=
    lt_min (lt_min (lt_min hε₀₁ hε₀₂) (lt_min hε₁ hε₂)) (lt_min hε₃ hε₄)
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεm' : ε < min (min (min ε₀₁ ε₀₂) (min ε₁ ε₂)) (min ε₃ ε₄) := by rw [hεdef]; linarith
  have hεm : ε < min (min ε₀₁ ε₀₂) (min ε₁ ε₂) := lt_of_lt_of_le hεm' (min_le_left _ _)
  have hεm₃ : ε < min ε₃ ε₄ := lt_of_lt_of_le hεm' (min_le_right _ _)
  obtain ⟨C₁, c₄₁, N₀₁, hc₄₁, hB₁⟩ := hrep₁ ε hε
    (lt_of_lt_of_le hεm ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨C₂, c₄₂, N₀₂, hc₄₂, hB₂⟩ := hrep₂ ε hε
    (lt_of_lt_of_le hεm ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨Cerr₁, cerr₁, X₁, hCerr₁, hcerr₁, -, hI''⟩ := hI' ε hε
    (lt_of_lt_of_le hεm ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨Cerr₂, cerr₂, X₂, hCerr₂, hcerr₂, -, hII''⟩ := hII' ε hε
    (lt_of_lt_of_le hεm ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Pm₁, hPm₁, hp₁⟩ := hp₁' ε hε (lt_of_lt_of_le hεm₃ (min_le_left _ _))
  obtain ⟨Pm₂, hPm₂, hp₂⟩ := hp₂' ε hε (lt_of_lt_of_le hεm₃ (min_le_right _ _))
  obtain ⟨x1, k0, hx1, hk0, hpoly⟩ := cfcmS_poly_low P hP1 hlead
  obtain ⟨κ, Cb, Z₀, hκ0, hκ1, hbox⟩ := cxfbx_box_assemble hP sh₁ sh₂ Nm (Rep sh₁ k)
    (Rep sh₂ k) (LV sh₁) (LV sh₂) hD P k (fun _ => 0) (fun _ => rfl) (fun _ => 0)
    (fun _ => rfl) hζ₁0 hζ₂0 hε hb0 hb4 hc₄₁ hc₄₂ hCerr₁ hCerr₂ hcerr₁ hcerr₂ (by linarith)
    hk0 hPm₁ hPm₂ hI'' hII'' hB₁ hB₂ hp₁ hp₂ hpoly
  exact ⟨bexp, κ, Cb, Z₀, hb0, hb4, hκ0, hκ1, hbox⟩

end GelfondSarnak.PisotNumeration
