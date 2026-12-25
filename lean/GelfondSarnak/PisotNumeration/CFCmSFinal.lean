import GelfondSarnak.PisotNumeration.CFCmSScaleII
import GelfondSarnak.PisotNumeration.CFCmSTypeII
import GelfondSarnak.PisotNumeration.CFCmQQual
import GelfondSarnak.PisotNumeration.CNegSlot

/-!
# Proposition `c:finite-state-comparison`

Paper, Proposition `c:finite-state-comparison`, assuming the weak finiteness property of
Barge (Theorem C (ii)/(iii)):

* `cfcmS_box_assemble`: the box bounds from the Type I and Type II branches at one scale
  (`cfcmS_branchI`, `cfcmS_branchII`), with explicit `κ, C_b, Z₀, ζ_b`;
* `cfcmS_box_bounds`: for every small `b` the Type I and averaged Type II box bounds of the
  halved summand `½ e(Q₀(n)) (F_L − F̄_L^{orb})(P(n) + b)` hold with a power saving
  (`CFCmpBoxBounds`), from c:arithmetic-sampling for window systems (`cfcmS_typeI`,
  `cfcmS_typeII`), the path expansion and the centred local theorem (`cfcmp_box_of_rep`);
* `cfcms_boxFamily`: the same in the form used for the `o(X)` clause;
* `cfcmp_comparison`: the power estimate `CFCmpStatement` (through `cfcmp_power_of_box`);
* `cfcmp_qual_holds`: the `o(X)` clause `CFCmpQualStatement` (through
  `cfcmq_qual_of_boxFamily`).

Parameters as in `csmp4_arith_sampling`: `ζ₁ = csmp3Zeta1 β s`, `b ≤ ζ₁ / (10⁴ (s + 1))`,
`ζ₂ = b ζ₁`, `υ = κ_s / (100 (d + 1))`, `L* = 3 + |1/ν| + 3s/(ζ₂ b) + 2s/ζ₁`, one polynomial
per group (`S = {0}`), `ε` below all thresholds.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

section Assemble

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Automata
  GelfondSarnak.Transfer Finset

open scoped ComplexConjugate

/-- `x^{1/a} ≤ Z` gives `x ≤ Z^a`. -/
theorem cfcmS_rpow_inv {x Z a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (h : x ^ (1 / a) ≤ Z) :
    x ≤ Z ^ a := by
  calc x = (x ^ (1 / a)) ^ a := by
        rw [← Real.rpow_mul hx, one_div, inv_mul_cancel₀ ha.ne', Real.rpow_one]
    _ ≤ Z ^ a := Real.rpow_le_rpow (by positivity) h ha.le

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

set_option maxHeartbeats 1000000 in
/-- Paper: proof of c:finite-state-comparison, the box bounds from the Type I and Type II
branches, with `κ = min(a₁/2, b a₂, 1/2)` and `ζ_b = ε ζ₂ b / 4`. -/
theorem cfcmS_box_assemble (hP : IsPisot β) (hA1 : 1 ≤ csampA1 β) (c : Fld β)
    (hc : 0 < (c : ℝ)) (Fr : PisotFrame Nm β) (hfin : (caps β).Finite) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (k : ℕ) {nτ : ℕ} (τ : Fin nτ → ℕ) (D₁ : ℕ)
    (sh₁ sh₂ : CSampLocalShape β) (hng₁ : sh₁.ng = 1) (hnS₁ : sh₁.nS = 1) (hng₂ : sh₂.ng = 2)
    (hnS₂ : sh₂.nS = 1) (en₁ : Fin sh₁.nS → ℕ) (hen₁ : ∀ j, en₁ j = 0)
    (en₂ : Fin sh₂.nS → ℕ) (hen₂ : ∀ j, en₂ j = 0)
    {ε ζ₁ ζ₂ bexp X₁ X₂ C₁ C₂ c₄₁ c₄₂ N₀₁ N₀₂ Cerr₁ Cerr₂ cerr₁ cerr₂ x1 k0 : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ₂ : 0 < ζ₂) (hζ₂₁ : ζ₂ ≤ ζ₁) (hε : 0 < ε) (hb0 : 0 < bexp)
    (hb4 : bexp ≤ 1 / 4) (hc₄₁ : 0 < c₄₁) (hc₄₂ : 0 < c₄₂) (hCerr₁ : 0 ≤ Cerr₁)
    (hCerr₂ : 0 ≤ Cerr₂) (hcerr₁ : 0 < cerr₁) (hcerr₂ : 0 < cerr₂) (hx10 : 0 ≤ x1)
    (hk0 : 0 < k0)
    (hI : ∀ X : ℝ, X₁ ≤ X → ∀ (b : ℕ → ℕ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ X ^ (2 * bexp) → ∀ J : SummationInterval (X / m),
      ∃ Jt : ℕ, CFCmSWin sh₁ ε ((X / m) ^ ζ₁) Jt ∧
        β ^ ((Jt + 1) * csampW β ε ((X / m) ^ ζ₁)) ≤ X ^ ((P.natDegree : ℝ) - 1 / 100) ∧
        ∀ Sy : CFCmSSys sh₁, Sy.Bounded →
          Sy.TermOK (c : ℝ) (cfcmSV P b (fun _ => (m : ℝ)) en₁) (X / m)
            (Jt * csampW β ε ((X / m) ^ ζ₁)) →
          CFCmpLocalRep c sh₁ ε ((X / m) ^ ζ₁) k Sy.Fl (X / m)
            (fun y => cfcmSAct c ε ((X / m) ^ ζ₁) Sy Q₀ (fun _ => (m : ℝ))
              (cfcmSV P b (fun _ => (m : ℝ)) en₁) Jt (y : ℝ))
            J.indices (Cerr₁ * (X / m) ^ (-cerr₁)))
    (hII : ∀ X : ℝ, X₂ ≤ X → ∀ (b : ℕ → ℕ) (Q₀ : Polynomial ℝ), Q₀.natDegree ≤ k →
      ∀ M Y : ℕ, 1 ≤ M → 1 ≤ Y → X ^ bexp / 2 < (M : ℝ) → X ^ bexp / 2 < (Y : ℝ) →
      X / 4 < (M : ℝ) * Y → (M : ℝ) * Y < 2 * X →
      ∃ Jt : ℕ, CFCmSWin sh₂ ε ((Y : ℝ) ^ ζ₂) Jt ∧
        β ^ ((Jt + 1) * csampW β ε ((Y : ℝ) ^ ζ₂)) ≤
          ((M : ℝ) * Y) ^ ((P.natDegree : ℝ) - bexp / 200) ∧
      ∃ bad : Finset (ℕ × ℕ), (bad.card : ℝ) ≤ Cerr₂ * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr₂) ∧
      ∃ e : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ e m₁ m₂) ∧
        (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Cerr₂ * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr₂) ∧
        ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M), (m₁, m₂) ∉ bad →
          ∀ J : SummationInterval (Y : ℝ), ∀ Sy : CFCmSSys sh₂, Sy.Bounded →
          Sy.TermOK (c : ℝ) (cfcmSV P b (cfcmSMM m₁ m₂) en₂) (Y : ℝ)
            (Jt * csampW β ε ((Y : ℝ) ^ ζ₂)) →
            CFCmpLocalRep c sh₂ ε ((Y : ℝ) ^ ζ₂) k Sy.Fl Y
              (fun y => cfcmSAct c ε ((Y : ℝ) ^ ζ₂) Sy Q₀ (cfcmSMM m₁ m₂)
                (cfcmSV P b (cfcmSMM m₁ m₂) en₂) Jt (y : ℝ))
              J.indices (e m₁ m₂))
    (hB₁ : ∀ N : ℝ, N₀₁ ≤ N → ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
      ∀ F : Fin sh₁.ng → Fin sh₁.nS → CFLocFactors (nτ + 1) Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh₁.g₀ j).ent) →
      ∀ E₀ : CMatEntry Q, (F sh₁.g₀ sh₁.jstar).ent = some E₀ → E₀.centred = true →
      ∀ (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ), 0 < Y →
        CFCmpLocalRep c sh₁ ε N k
          (fun i j => cflocLowerValue c Fr sh₁.g₀ ε N (cfcmSTau τ) D₁ L i (F i j)) Y G J err →
        ‖∑ y ∈ J, G y‖ ≤ Y * (C₁ * csampQ β ε N ^ (-c₄₁) + err))
    (hB₂ : ∀ N : ℝ, N₀₂ ≤ N → ∀ L : ℕ, L ≤ csampA1 β * csampW β ε N →
      ∀ F : Fin sh₂.ng → Fin sh₂.nS → CFLocFactors (nτ + 1) Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh₂.g₀ j).ent) →
      ∀ E₀ : CMatEntry Q, (F sh₂.g₀ sh₂.jstar).ent = some E₀ → E₀.centred = true →
      ∀ (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ), 0 < Y →
        CFCmpLocalRep c sh₂ ε N k
          (fun i j => cflocLowerValue c Fr sh₂.g₀ ε N (cfcmSTau τ) D₁ L i (F i j)) Y G J err →
        ‖∑ y ∈ J, G y‖ ≤ Y * (C₂ * csampQ β ε N ^ (-c₄₂) + err))
    (hx1 : ∀ x, x1 ≤ x →
      k0 * x ^ P.natDegree ≤ csmp2PolyR P.natDegree (csmp4A P) (csmp4Bp P) x) :
    ∃ κ Cb Z₀ ζb : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ 0 < ζb ∧
      CFCmpBoxBounds c Fr P k τ D₁ bexp κ Cb Z₀ ζb := by
  have hβ := hP.2.1
  obtain ⟨n₁, hn₁def⟩ : ∃ n : ℕ, n = ⌈max sh₁.Lstar sh₂.Lstar * (2 / ε)⌉₊ + 2 := ⟨_, rfl⟩
  have hn₁ : max sh₁.Lstar sh₂.Lstar * (2 / ε) + 2 ≤ n₁ := by
    rw [hn₁def]; push_cast; linarith [Nat.le_ceil (max sh₁.Lstar sh₂.Lstar * (2 / ε))]
  have h2ε : 0 ≤ 2 / ε := by positivity
  have hn₁₁ : sh₁.Lstar * (2 / ε) + 2 ≤ n₁ :=
    le_trans (by linarith [mul_le_mul_of_nonneg_right (le_max_left sh₁.Lstar sh₂.Lstar) h2ε])
      hn₁
  have hn₁₂ : sh₂.Lstar * (2 / ε) + 2 ≤ n₁ :=
    le_trans (by linarith [mul_le_mul_of_nonneg_right (le_max_right sh₁.Lstar sh₂.Lstar) h2ε])
      hn₁
  obtain ⟨Pm, hPm⟩ : ∃ Pm : ℝ,
      Pm = (Fintype.card Q : ℝ) * (((cfcmpTriples (Q := Q) hfin).card : ℝ) + 1) ^ n₁ :=
    ⟨_, rfl⟩
  have hPm0 : 0 ≤ Pm := by rw [hPm]; positivity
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
  obtain ⟨Cb₁, hCb₁⟩ : ∃ C : ℝ, C = Pm * (max C₁ 0 * β ^ c₄₁ + Cerr₁) := ⟨_, rfl⟩
  obtain ⟨Cb₂, hCb₂⟩ : ∃ C : ℝ,
      C = (Cerr₂ + Pm ^ 2 * (max C₂ 0 * β ^ c₄₂ + Cerr₂)) * 2 ^ a₂ := ⟨_, rfl⟩
  have hCb₁0 : 0 ≤ Cb₁ := by
    have := le_max_right C₁ 0
    have : 0 ≤ β ^ c₄₁ := by positivity
    rw [hCb₁]; positivity
  have hCb₂0 : 0 ≤ Cb₂ := by
    have := le_max_right C₂ 0
    have : 0 ≤ β ^ c₄₂ := by positivity
    rw [hCb₂]; positivity
  obtain ⟨ζb, hζb⟩ : ∃ z : ℝ, z = ε * ζ₂ * bexp / 4 := ⟨_, rfl⟩
  have hζb0 : 0 < ζb := by rw [hζb]; positivity
  have hζbI : ζb ≤ ε * ζ₁ / 4 := by
    rw [hζb]
    have h1 : ζ₂ * bexp ≤ ζ₁ := by nlinarith
    have h2 : ε * (ζ₂ * bexp) ≤ ε * ζ₁ := mul_le_mul_of_nonneg_left h1 hε.le
    linarith [show ε * ζ₂ * bexp = ε * (ζ₂ * bexp) by ring]
  obtain ⟨ck, hck⟩ : ∃ x : ℝ, x = (c : ℝ) / k0 := ⟨_, rfl⟩
  have hck0 : 0 ≤ ck := by rw [hck]; positivity
  refine ⟨κ, Cb₁ + Cb₂, max (max (max X₁ X₂) (max 1 (4 * x1)))
    (max (max (ck ^ (1 / (1 / 100 : ℝ))) (4 * ck ^ (1 / (bexp / 200))))
      (max ((max N₀₁ 1) ^ (1 / (ζ₁ / 2)))
        (max ((2 * (max N₀₂ 1) ^ (1 / ζ₂)) ^ (1 / bexp)) ((4 : ℝ) ^ (1 / bexp))))),
    ζb, hκ0, hκ3, hζb0, ?_⟩
  intro Z hZ L hL b R hR Q₀ hQ₀
  simp only [max_le_iff] at hZ
  obtain ⟨⟨⟨hZX₁, hZX₂⟩, hZ1, hZ4x⟩, ⟨hZc₁, hZc₂⟩, hZN₁, hZN₂, hZ4⟩ := hZ
  refine ⟨fun m hm hmZ J => ?_, fun interval M Y hM hY hMX hYX hMY1 hMY2 => ?_⟩
  · -- Type I
    refine cfcmS_branchI hP hA1 c hc Fr hfin P hPI k τ D₁ sh₁ hng₁ hnS₁ en₁ hen₁ n₁ hζ₁ hε
      hb4 hc₄₁ hCerr₁ hcerr₁ hk0 hI hB₁ hx1 hn₁₁ hPm.ge hζbI (by rw [← ha₁]; exact hκ1)
      (by rw [hCb₁]; linarith) Z hZX₁ hZ1 ((le_mul_of_one_le_left hx10 (by norm_num)).trans hZ4x)
      (by rw [← hck]; exact cfcmS_rpow_inv hck0 (by norm_num) hZc₁)
      ((le_max_left N₀₁ 1).trans (cfcmS_rpow_inv (le_trans zero_le_one (le_max_right _ _))
        (by positivity) hZN₁))
      L hL b R hR Q₀ hQ₀ m hm hmZ J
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
    refine cfcmS_branchII hP hA1 c hc Fr hfin P hPI k τ D₁ sh₂ hng₂ hnS₂ en₂ hen₂ n₁ hζ₂ hε
      hb0 hc₄₂ hCerr₂ hcerr₂ hk0 hII hB₂ hx1 hn₁₂ hPm.ge hζb.le (by rw [← ha₂]; exact hκ2)
      (by rw [hCb₂] at hCb₂0 ⊢; rw [hPm] at *; rw [ha₂] at *; linarith) Z hZX₂ hZ1
      (by linarith) (by rw [← hck]; exact cfcmS_rpow_inv hck0 (by positivity) hZc')
      hZN' (cfcmS_rpow_inv (by norm_num) hb0 hZ4) L hL b R hR Q₀ hQ₀ interval M Y hM hY hMX
      hYX hMY1 hMY2

end Assemble

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Automata Finset

section Bounds

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cfcmS_enum_zero (j : Fin ({0} : Finset ℕ).card) : ccharEnum ({0} : Finset ℕ) j = 0 :=
  Finset.mem_singleton.1 (({0} : Finset ℕ).equivFin.symm j).2

set_option maxHeartbeats 1000000 in
/-- Paper: proof of c:finite-state-comparison, the Type I and averaged Type II box bounds of
the halved summand, for every small `b`, assuming the weak finiteness property. -/
theorem cfcmS_box_bounds (hW : WeakFiniteness) (hP : IsPisot β) (hβZ : ∀ m : ℤ, β ≠ m)
    (c : Fld β) (hc : 0 < (c : ℝ)) (Q : Type) [Fintype Q] [DecidableEq Q]
    (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (k nτ : ℕ)
    (τ : Fin nτ → ℕ) (D₁ : ℕ) (hD₁ : 1 ≤ D₁) (hD₁c : IsIntegral ℤ ((D₁ : Fld β) * c)) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ ≤ 1 / 4 ∧ ∀ bexp : ℝ, 0 < bexp → bexp ≤ b₀ →
      ∃ κ Cb Z₀ ζb : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ 0 < ζb ∧
        CFCmpBoxBounds c Fr P k τ D₁ bexp κ Cb Z₀ ζb := by
  have hβ := hP.2.1
  have hint : ∀ n : ℤ, (n : ℝ) ≠ β := fun n h => hβZ n h.symm
  have hd := two_le_dimP (β := β) hint
  have hcode := ctor_code_statement hP
  have hwin := ctor_window hW hP
  have hA1 := cneg_A1_pos hP hd
  have hfin := caps_finite hP
  obtain ⟨hζ10, hζK5', -, -⟩ := csmp4_K0_facts hP hd P.natDegree
  have hκs0 := csmp3Kappa_pos hP1
  have hκs1 := csmp3Kappa_le hP1
  have hτ1 := csmp3Tau_le hP1
  have hs1 : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hP1
  have hζ₁τ : csmp3Zeta1 β P.natDegree ≤ csmp3Tau P.natDegree :=
    le_trans (le_mul_of_one_le_right hζ10.le (by linarith)) hζK5'
  have hζ₁1 : csmp3Zeta1 β P.natDegree ≤ 1 / 100 := by linarith
  have hb₀4 : csmp3Zeta1 β P.natDegree / (10000 * ((P.natDegree : ℝ) + 1)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨csmp3Zeta1 β P.natDegree / (10000 * ((P.natDegree : ℝ) + 1)), by positivity, hb₀4,
    fun bexp hb0 hbb => ?_⟩
  have hb4 : bexp ≤ 1 / 4 := hbb.trans hb₀4
  have hbζ : 4000 * (P.natDegree : ℝ) * bexp ≤ csmp3Zeta1 β P.natDegree := by
    have h1 : bexp * (10000 * ((P.natDegree : ℝ) + 1)) ≤ csmp3Zeta1 β P.natDegree :=
      (le_div_iff₀ (by positivity)).1 hbb
    nlinarith
  obtain ⟨ζ₂, hζ₂⟩ : ∃ z : ℝ, z = bexp * csmp3Zeta1 β P.natDegree := ⟨_, rfl⟩
  have hζ₂0 : 0 < ζ₂ := by rw [hζ₂]; positivity
  have hζ₂₁ : ζ₂ ≤ csmp3Zeta1 β P.natDegree := by rw [hζ₂]; nlinarith
  obtain ⟨υ, hυdef⟩ : ∃ u : ℝ, u = csmp3Kappa P.natDegree / (100 * ((dimP β : ℝ) + 1)) :=
    ⟨_, rfl⟩
  have hd0 : (0 : ℝ) ≤ dimP β := Nat.cast_nonneg _
  have hυ0 : 0 < υ := by rw [hυdef]; positivity
  have hdυ : (dimP β : ℝ) * υ ≤ csmp3Kappa P.natDegree / 100 := by
    rw [hυdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hυ : 0 < υ ∧ υ ≤ 1 / 10 := by
    refine ⟨hυ0, ?_⟩
    rw [hυdef, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨Lstar, hLstar⟩ : ∃ L : ℝ, L = 3 + |1 / csampNu β| +
      3 * (P.natDegree : ℝ) / (ζ₂ * bexp) + 2 * (P.natDegree : ℝ) / csmp3Zeta1 β P.natDegree :=
    ⟨_, rfl⟩
  have hL1 : 0 ≤ 3 * (P.natDegree : ℝ) / (ζ₂ * bexp) := by positivity
  have hL2 : 0 ≤ 2 * (P.natDegree : ℝ) / csmp3Zeta1 β P.natDegree := by positivity
  have hab := abs_nonneg (1 / csampNu β)
  have hL : 2 + 1 / csampNu β < Lstar := by
    have := le_abs_self (1 / csampNu β)
    rw [hLstar]; linarith
  have hLsI : 2 * (P.natDegree : ℝ) ≤ Lstar * csmp3Zeta1 β P.natDegree := by
    have h1 : 2 * (P.natDegree : ℝ) / csmp3Zeta1 β P.natDegree * csmp3Zeta1 β P.natDegree =
        2 * P.natDegree := by field_simp
    have h2 : (2 * (P.natDegree : ℝ) / csmp3Zeta1 β P.natDegree) * csmp3Zeta1 β P.natDegree ≤
        Lstar * csmp3Zeta1 β P.natDegree := by
      apply mul_le_mul_of_nonneg_right _ hζ10.le
      rw [hLstar]; linarith
    linarith
  have hLsII : 3 * (P.natDegree : ℝ) ≤ Lstar * ζ₂ * bexp := by
    have h1 : 3 * (P.natDegree : ℝ) / (ζ₂ * bexp) * (ζ₂ * bexp) = 3 * P.natDegree := by
      field_simp
    have h2 : (3 * (P.natDegree : ℝ) / (ζ₂ * bexp)) * (ζ₂ * bexp) ≤ Lstar * (ζ₂ * bexp) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hLstar]; linarith
    rw [mul_assoc]; linarith
  have hS : ({0} : Finset ℕ).Nonempty := Finset.singleton_nonempty 0
  have hS1 : P.natDegree = 1 → ({0} : Finset ℕ).card = 1 := fun _ => Finset.card_singleton 0
  have hnS : ({0} : Finset ℕ).card = 1 := Finset.card_singleton 0
  obtain ⟨jstar, -⟩ : ∃ j : Fin ({0} : Finset ℕ).card, j = ⟨0, by rw [hnS]; norm_num⟩ :=
    ⟨_, rfl⟩
  obtain ⟨ε₀₁, hε₀₁, hrep₁⟩ := cfcmp_box_of_rep hW hP hβZ c hc Q Nm Fr
    (ccharShape β P.natDegree hP1 1 (Or.inl rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 2 1 1
      hυ hL) k (nτ + 1) (cfcmSTau τ) D₁ hD₁ hD₁c
  obtain ⟨ε₀₂, hε₀₂, hrep₂⟩ := cfcmp_box_of_rep hW hP hβZ c hc Q Nm Fr
    (ccharShape β P.natDegree hP1 2 (Or.inr rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 2 1 1
      hυ hL) k (nτ + 1) (cfcmSTau τ) D₁ hD₁ hD₁c
  obtain ⟨ε₁, hε₁, hI⟩ := cfcmS_typeI hP hd hcode hwin c hc P hPI hP1 hlead {0} hS hS1 k hυ hL
    hb0 hb4 hbζ (by linarith only [hdυ, hκs1]) hLsI
  obtain ⟨ε₂, hε₂, hII⟩ := cfcmS_typeII hP hd hcode hwin c hc P hPI hP1 hlead {0} hS hS1 k
    (ζ := ζ₂) hυ hL hb0 hb4 hζ₂0 hζ₂.le (by linarith only [hdυ, hκs0]) hLsII
  obtain ⟨ε, hεdef⟩ : ∃ e : ℝ, e = min (min ε₀₁ ε₀₂) (min ε₁ ε₂) / 2 := ⟨_, rfl⟩
  have hεpos : 0 < min (min ε₀₁ ε₀₂) (min ε₁ ε₂) :=
    lt_min (lt_min hε₀₁ hε₀₂) (lt_min hε₁ hε₂)
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεm : ε < min (min ε₀₁ ε₀₂) (min ε₁ ε₂) := by rw [hεdef]; linarith
  obtain ⟨C₁, c₄₁, N₀₁, hc₄₁, hB₁⟩ := hrep₁ ε hε
    (lt_of_lt_of_le hεm ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨C₂, c₄₂, N₀₂, hc₄₂, hB₂⟩ := hrep₂ ε hε
    (lt_of_lt_of_le hεm ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨Cerr₁, cerr₁, X₁, hCerr₁, hcerr₁, -, hI'⟩ := hI ε hε
    (lt_of_lt_of_le hεm ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨Cerr₂, cerr₂, X₂, hCerr₂, hcerr₂, -, hII'⟩ := hII ε hε
    (lt_of_lt_of_le hεm ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨x1, k0, hx1, hk0, hpoly⟩ := cfcmS_poly_low P hP1 hlead
  exact cfcmS_box_assemble hP hA1 c hc Fr hfin P hPI k τ D₁
    (ccharShape β P.natDegree hP1 1 (Or.inl rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 2 1 1
      hυ hL)
    (ccharShape β P.natDegree hP1 2 (Or.inr rfl) ({0} : Finset ℕ).card jstar υ Lstar 1 2 1 1
      hυ hL) rfl hnS rfl hnS (ccharEnum {0}) cfcmS_enum_zero (ccharEnum {0}) cfcmS_enum_zero
    hζ10 hζ₂0 hζ₂₁ hε hb0 hb4 hc₄₁ hc₄₂ hCerr₁ hCerr₂ hcerr₁ hcerr₂ (by linarith) hk0
    (fun X hX b Q₀ hQ₀ => hI' X hX b Q₀ hQ₀ jstar) (fun X hX b Q₀ hQ₀ => hII' X hX b Q₀ hQ₀ jstar)
    hB₁ hB₂ hpoly

end Bounds

/-- Paper: c:finite-state-comparison (proof), the family of Type I and averaged Type II box
bounds of the halved summand, for every small `b`, assuming the weak finiteness property. -/
theorem cfcms_boxFamily : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
    (∀ m : ℤ, β ≠ m) → ∀ (c : Fld β), 0 < (c : ℝ) → ∀ (Q : Type) [Fintype Q] [DecidableEq Q]
    (Nm : Automaton (⌊β⌋₊ + 1) Q) (Fr : PisotFrame Nm β) (P : Polynomial ℚ), IntegerValued P →
    1 ≤ P.natDegree → 0 < P.leadingCoeff → ∀ (k nτ : ℕ) (τ : Fin nτ → ℕ) (D₁ : ℕ), 1 ≤ D₁ →
    IsIntegral ℤ ((D₁ : Fld β) * c) → CFCmQBoxFamily c Fr P (max k 1) τ D₁ := by
  intro hW β _ hP hβZ c hc Q _ _ Nm Fr P hPI hP1 hlead k nτ τ D₁ hD₁ hD₁c
  obtain ⟨b₀, hb₀, -, hfam⟩ := cfcmS_box_bounds hW hP hβZ c hc Q Nm Fr P hPI hP1 hlead
    (max k 1) nτ τ D₁ hD₁ hD₁c
  refine ⟨b₀, hb₀, fun bexp hb0 hbb => ?_⟩
  obtain ⟨κ, Cb, Z₀, ζb, hκ0, -, hζb, hbox⟩ := hfam bexp hb0 hbb
  exact ⟨κ, Cb, Z₀, ζb, hκ0, hζb, hbox⟩

/-- Paper: c:finite-state-comparison, the power estimate, assuming the weak finiteness
property (Theorem C (ii)/(iii)). -/
theorem cfcmp_comparison : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
    (∀ m : ℤ, β ≠ m) → CFCmpStatement β := by
  intro hW β _ hP hβZ c hc Q _ _ Nm Fr P hPI hP1 hlead k nτ τ D₁ hD₁ hD₁c
  obtain ⟨b₀, hb₀, hb₀4, hfam⟩ := cfcmS_box_bounds hW hP hβZ c hc Q Nm Fr P hPI hP1 hlead
    (max k 1) nτ τ D₁ hD₁ hD₁c
  obtain ⟨κ, Cb, Z₀, ζb, hκ0, hκ1, hζb, hbox⟩ := hfam b₀ hb₀ le_rfl
  exact cfcmp_power_of_box hP.2.1 c Fr P k τ D₁ hb₀ hb₀4 hκ0 hκ1 hζb hbox

/-- Paper: c:finite-state-comparison, the `o(X)` clause for bounded multiplicative weights,
assuming the weak finiteness property (Theorem C (ii)/(iii)). -/
theorem cfcmp_qual_holds : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
    (∀ m : ℤ, β ≠ m) → CFCmpQualStatement β :=
  cfcmq_qual_of_boxFamily cfcms_boxFamily

end GelfondSarnak.PisotNumeration
