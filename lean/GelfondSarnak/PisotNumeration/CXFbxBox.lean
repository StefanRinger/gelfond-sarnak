import GelfondSarnak.PisotNumeration.CXFbxSlot
import GelfondSarnak.PisotNumeration.CFCmSSysII

/-!
# The box bound of one box from path expansions

Paper, proof of Theorem `c:full-automata` ("The numbers of cuts and summation indices are
fixed"; "The two cases use the four tests of Proposition `c:arithmetic-sampling` and Lemma
`c:negative-window`"), the analogue of `cfcmS_boxI_paths`, `cfcmS_boxII_paths` for case (B):
given a centred (and, for Type II, an ordinary) path expansion of the halved value `½ D` of a
centred half into slots (`CXFbxCExp`, `CXFbxOExp`), the local representations of the window
systems of the paths on an interval (from c:arithmetic-sampling) and the local saving of every
representation with centred lower values (from the local theorem), the box sums of the halved
summand are at most `Y (#paths · A + #paths · err)`.

* `cxfbx_arg_eq`: the arguments `R(z) = P(mz) + b` of the copies are the arguments
  `(P(n))_+ + b` of the comparison;
* `cxfbx_boxI`: Type I;
* `cxfbx_boxII`: Type II (an ordinary path in the first group, a conjugated centred path in the
  distinguished group).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The argument of a copy is the argument `(P(n))_+ + b` of the comparison. -/
theorem cxfbx_arg_eq (P : Polynomial ℚ) (hPI : IntegerValued P)
    (hPpos : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (b : ℕ) {ng nS : ℕ} (mm : Fin ng → ℝ)
    (en : Fin nS → ℕ) (hen : ∀ j, en j = 0) (m y : ℕ) (hm : 1 ≤ m) (hy : 1 ≤ y) (i : Fin ng)
    (j : Fin nS) (hmi : mm i = m) :
    cfcmSV P (fun _ => b) mm en i j (y : ℝ) = ((cxfcmArg P b (m * y) : ℕ) : ℝ) := by
  rw [cfcmS_V_one P hPI b mm en hen m y i j hmi]
  have h0 : 0 ≤ intEval P (m * y) := by
    unfold intEval
    exact Int.floor_nonneg.2 (hPpos _ (Nat.one_le_iff_ne_zero.2 (by positivity)))
  unfold cxfcmArg
  push_cast
  rw [show (((intEval P (m * y)).toNat : ℕ) : ℝ) = ((intEval P (m * y) : ℤ) : ℝ) by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]]

/-- The halved summand at `m y` in terms of the halved value. -/
theorem cxfbx_half_eq (D : ℕ → ℂ) (P : Polynomial ℚ) (b : ℕ) (Q₀ : Polynomial ℝ) (n : ℕ) :
    cxfcmHalf D P b Q₀ n = e (Q₀.eval (n : ℝ)) * ((1 / 2 : ℂ) * D (cxfcmArg P b n)) := by
  unfold cxfcmHalf
  rw [cchar_eR_eq_e]
  ring

set_option maxHeartbeats 800000 in
/-- Paper: proof of c:full-automata, Type I ("The numbers of cuts and summation indices are
fixed"): from a centred path expansion of `½ D`, the representations of the window systems of
the paths and the local saving of every representation with centred lower values, the Type I
box sum of the halved summand is at most `Y (Pm A + Pm err)`. -/
theorem cxfbx_boxI (hβ : 1 < β) (sh : CSampLocalShape β) (hng : sh.ng = 1) (hnS : sh.nS = 1)
    (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ}
    (Rep : ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (LV : Fin sh.ng → CXFnwFactors nτ Q → ℝ → ℂ) (LVc : CXFnwFactors nτ Q → ℝ → ℂ)
    (hc : ∀ F x, LV sh.g₀ F x = LVc F x) (D : ℕ → ℂ) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hPpos : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (b : ℕ)
    (Q₀ : Polynomial ℝ) (m : ℕ) (hm : 1 ≤ m) (en : Fin sh.nS → ℕ) (hen : ∀ j, en j = 0)
    (ε N : ℝ) (Jt Jm : ℕ) {Pm : ℝ}
    (hexp : CXFbxCExp β Nm LVc ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
      (fun v => (1 / 2 : ℂ) * D v) Pm)
    {Y A err : ℝ} (hY : 0 < Y) (hA0 : 0 ≤ A) (herr : 0 ≤ err) (J : Finset ℕ)
    (hJ : ∀ y ∈ J, Y ≤ (y : ℝ))
    (hlow : ∀ i j (z : ℤ), Y ≤ (z : ℝ) → β ^ (Jt * csampW β ε N) ≤
      cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en i j (z : ℝ))
    (hdep : ∀ i j (z : ℤ), Y ≤ (z : ℝ) → Jm * csampW β ε N ≤
      ccharEntryIndex β (cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en i j (z : ℝ)))
    (hrep : ∀ Sy : CXFcmSys sh, Sy.Bounded →
      Sy.TermOK (cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en) Y
        (Jt * csampW β ε N) →
      Rep ε N Sy.Fl Y (fun y => cxfcmSAct ε N Sy Q₀ (fun _ : Fin sh.ng => (m : ℝ))
        (cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en) Jt Jm (y : ℝ)) J err)
    (hbox : ∀ F : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) → ∀ E₀ : CMatEntry Q,
      (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true → ∀ G : ℕ → ℂ,
      Rep ε N (fun i j => LV i (F i j)) Y G J err → ‖∑ y ∈ J, G y‖ ≤ Y * (A + err)) :
    ‖∑ y ∈ J, cxfcmHalf D P b Q₀ (m * y)‖ ≤ Y * (Pm * A + Pm * err) := by
  classical
  obtain ⟨n, hn, sl, F, hsl, hF, hFl, hTm, hent, hsum⟩ := hexp
  set V := cfcmSV P (fun _ => b) (fun _ : Fin sh.ng => (m : ℝ)) en with hV
  have hall : ∀ i : Fin sh.ng, i = sh.g₀ := fun i =>
    Fin.ext (by have := i.2; have := sh.g₀.2; omega)
  have hallj : ∀ j : Fin sh.nS, j = sh.jstar := fun j =>
    Fin.ext (by have := j.2; have := sh.jstar.2; omega)
  have hsign : ccharSign sh.g₀ = 1 := by
    unfold ccharSign
    rw [ite_eq_left (by have := sh.g₀.2; omega)]
  set Sys : Fin n → CXFcmSys sh := fun p => cxfbxSys sh (fun _ _ => sl p) with hSys
  have hy1 : ∀ y ∈ J, 1 ≤ y := fun y hy => by
    have := hY.trans_le (hJ y hy)
    exact Nat.one_le_iff_ne_zero.2 (fun h => by simp [h] at this)
  have hVy : ∀ y ∈ J, ∀ i j, V i j (y : ℝ) = ((cxfcmArg P b (m * y) : ℕ) : ℝ) := fun y hy i j =>
    cxfbx_arg_eq P hPI hPpos b _ en hen m y hm (hy1 y hy) i j rfl
  have hrange : ∀ y ∈ J, CXFbxRange β ε N Jt Jm ((cxfcmArg P b (m * y) : ℕ) : ℝ) := by
    intro y hy
    have h1 := hlow sh.g₀ sh.jstar (y : ℤ) (by exact_mod_cast hJ y hy)
    have h2 := hdep sh.g₀ sh.jstar (y : ℤ) (by exact_mod_cast hJ y hy)
    rw [Int.cast_natCast, hVy y hy] at h1 h2
    exact ⟨h1, h2⟩
  have hact : ∀ p, ∀ y ∈ J, cxfcmSAct ε N (Sys p) Q₀ (fun _ : Fin sh.ng => (m : ℝ)) V Jt Jm
      (y : ℝ) = e (Q₀.eval (((m * y : ℕ) : ℝ))) *
        cxfbxVal β ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm (sl p)
          ((cxfcmArg P b (m * y) : ℕ) : ℝ) := by
    intro p y hy
    rw [hSys, cxfbx_act_eq, Fintype.sum_eq_single sh.g₀ (fun i hi => absurd (hall i) hi),
      Fintype.prod_eq_single sh.g₀ (fun i hi => absurd (hall i) hi),
      Fintype.prod_eq_single sh.jstar (fun j hj => absurd (hallj j) hj), hsign, one_mul,
      hVy y hy]
    push_cast
    rfl
  have hpt : ∀ y ∈ J, cxfcmHalf D P b Q₀ (m * y) =
      ∑ p, cxfcmSAct ε N (Sys p) Q₀ (fun _ : Fin sh.ng => (m : ℝ)) V Jt Jm (y : ℝ) := by
    intro y hy
    have hs := hsum _ (hrange y hy)
    simp only at hs
    rw [cxfbx_half_eq, hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => (hact p y hy).symm
  rw [Finset.sum_congr rfl hpt]
  refine (cfcmp_box_of_paths (Y := Y) (A := A) _ J (fun _ => err) fun p => ?_).trans ?_
  · obtain ⟨E, hE, hEc, hok | hvan⟩ := hent p
    · have hSb : (Sys p).Bounded := cxfbx_sys_bounded sh fun _ _ => hsl p
      have hSt : (Sys p).TermOK V Y (Jt * csampW β ε N) :=
        cxfbx_sys_termOK hβ sh (fun _ _ x y hx hy hag => hTm p x y hx hy hag) hlow
      have hr := hrep (Sys p) hSb hSt
      have hFleq : (Sys p).Fl = fun i j => LV i ((fun _ _ => F p) i j) := by
        funext i j x
        simp only [hSys, cxfbxSys]
        rw [hFl, hall i, hc]
      rw [hFleq] at hr
      exact hbox (fun _ _ => F p) (fun _ _ => hF p)
        (fun _ => by simp only [hE]; exact hok) E hE hEc _ hr
    · have h0 : ∀ y ∈ J, cxfcmSAct ε N (Sys p) Q₀ (fun _ : Fin sh.ng => (m : ℝ)) V Jt Jm
          (y : ℝ) = 0 := fun y hy => by
        rw [hact p y hy, hvan _ (hrange y hy), mul_zero]
      rw [Finset.sum_eq_zero h0, norm_zero]
      positivity
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (n : ℝ) * A ≤ Pm * A := mul_le_mul_of_nonneg_right hn hA0
    have h2 : (n : ℝ) * err ≤ Pm * err := mul_le_mul_of_nonneg_right hn herr
    exact mul_le_mul_of_nonneg_left (by linarith) hY.le

set_option maxHeartbeats 1600000 in
/-- Paper: proof of c:full-automata, Type II: from an ordinary path expansion (first group) and
a centred path expansion (conjugated distinguished group) of `½ D`, the representations of the
window systems of the pairs of paths and the local saving, the pair sum
`∑_n g(m₁n) conj g(m₂n)` of the halved summand is at most `Y (Po Pc A + Po Pc err)`. -/
theorem cxfbx_boxII (hβ : 1 < β) (sh : CSampLocalShape β) (hng : sh.ng = 2) (hnS : sh.nS = 1)
    (Nm : Automaton (⌊β⌋₊ + 1) Q) {nτ : ℕ}
    (Rep : ℝ → ℝ → (Fin sh.ng → Fin sh.nS → ℝ → ℂ) → ℝ → (ℕ → ℂ) → Finset ℕ → ℝ → Prop)
    (LV : Fin sh.ng → CXFnwFactors nτ Q → ℝ → ℂ) (LVc LVo : CXFnwFactors nτ Q → ℝ → ℂ)
    (hc : ∀ F x, LV sh.g₀ F x = LVc F x) (ho : ∀ i, i ≠ sh.g₀ → ∀ F x, LV i F x = LVo F x)
    (hconj : ∀ F x, LVc (cxfbxConjF F) x = conj (LVc F x)) (D : ℕ → ℂ) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (hPpos : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (b : ℕ)
    (Q₀ : Polynomial ℝ) (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (en : Fin sh.nS → ℕ)
    (hen : ∀ j, en j = 0) (ε N : ℝ) (Jt Jm : ℕ) {Pc Po : ℝ}
    (hexpc : CXFbxCExp β Nm LVc ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
      (fun v => (1 / 2 : ℂ) * D v) Pc)
    (hexpo : CXFbxOExp β LVo ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm
      (fun v => (1 / 2 : ℂ) * D v) Po)
    {Y A err : ℝ} (hY : 0 < Y) (hA0 : 0 ≤ A) (herr : 0 ≤ err) (J : Finset ℕ)
    (hJ : ∀ y ∈ J, Y ≤ (y : ℝ))
    (hlow : ∀ i j (z : ℤ), Y ≤ (z : ℝ) → β ^ (Jt * csampW β ε N) ≤
      cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en i j (z : ℝ))
    (hdep : ∀ i j (z : ℤ), Y ≤ (z : ℝ) → Jm * csampW β ε N ≤
      ccharEntryIndex β (cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en i j (z : ℝ)))
    (hrep : ∀ Sy : CXFcmSys sh, Sy.Bounded →
      Sy.TermOK (cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en) Y
        (Jt * csampW β ε N) →
      Rep ε N Sy.Fl Y (fun y => cxfcmSAct ε N Sy Q₀ (cfcmSMM (ng := sh.ng) m₁ m₂)
        (cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en) Jt Jm (y : ℝ)) J err)
    (hbox : ∀ F : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) → ∀ E₀ : CMatEntry Q,
      (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true → ∀ G : ℕ → ℂ,
      Rep ε N (fun i j => LV i (F i j)) Y G J err → ‖∑ y ∈ J, G y‖ ≤ Y * (A + err)) :
    ‖∑ y ∈ J, cxfcmHalf D P b Q₀ (m₁ * y) * conj (cxfcmHalf D P b Q₀ (m₂ * y))‖ ≤
      Y * (Po * Pc * A + Po * Pc * err) := by
  classical
  obtain ⟨n₂, hn₂, slc, Fc, hslc, hFc, hFlc, hTmc, hent, hsumc⟩ := hexpc
  obtain ⟨n₁, hn₁, slo, Fo, hslo, hFo, hFlo, hTmo, hsumo⟩ := hexpo
  set V := cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en with hV
  set i0 : Fin sh.ng := ⟨0, by omega⟩ with hi0def
  have hg1 : (sh.g₀ : ℕ) = 1 := by have := sh.g₀_last; omega
  have hne : i0 ≠ sh.g₀ := fun h => by
    have := congrArg Fin.val h
    simp only [hi0def] at this
    omega
  have hall : ∀ x : Fin sh.ng, x = i0 ∨ x = sh.g₀ := fun x => by
    have := x.2
    rcases (by omega : (x : ℕ) = 0 ∨ (x : ℕ) = 1) with h | h
    · exact Or.inl (Fin.ext (by simp only [hi0def]; omega))
    · exact Or.inr (Fin.ext (by omega))
  have hallj : ∀ j : Fin sh.nS, j = sh.jstar := fun j =>
    Fin.ext (by have := j.2; have := sh.jstar.2; omega)
  have hmm0 : cfcmSMM (ng := sh.ng) m₁ m₂ i0 = (m₁ : ℝ) := by simp [cfcmSMM, hi0def]
  have hmm1 : cfcmSMM (ng := sh.ng) m₁ m₂ sh.g₀ = (m₂ : ℝ) := by simp [cfcmSMM, hg1]
  have hs0 : ccharSign i0 = 1 := by simp [ccharSign, hi0def]
  have hs1 : ccharSign sh.g₀ = -1 := by simp [ccharSign, hg1]
  have hsumF : ∀ f : Fin sh.ng → ℝ, ∑ i, f i = f i0 + f sh.g₀ := fun f =>
    Finset.sum_eq_add i0 sh.g₀ hne (fun x _ hx => absurd (hall x) (by tauto))
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)
  have hprodF : ∀ f : Fin sh.ng → ℂ, ∏ i, f i = f i0 * f sh.g₀ := fun f =>
    Finset.prod_eq_mul i0 sh.g₀ hne (fun x _ hx => absurd (hall x) (by tauto))
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)
  set slP : Fin n₁ × Fin n₂ → Fin sh.ng → Fin sh.nS → CXFbxSlot := fun p i _ =>
    if (i : ℕ) = 0 then slo p.1 else cxfbxConj (slc p.2) with hslP
  set Sys : Fin n₁ × Fin n₂ → CXFcmSys sh := fun p => cxfbxSys sh (slP p) with hSys
  have hy1 : ∀ y ∈ J, 1 ≤ y := fun y hy => by
    have := hY.trans_le (hJ y hy)
    exact Nat.one_le_iff_ne_zero.2 (fun h => by simp [h] at this)
  have hV0 : ∀ y ∈ J, ∀ j, V i0 j (y : ℝ) = ((cxfcmArg P b (m₁ * y) : ℕ) : ℝ) := fun y hy j =>
    cxfbx_arg_eq P hPI hPpos b _ en hen m₁ y hm₁ (hy1 y hy) i0 j hmm0
  have hV1 : ∀ y ∈ J, ∀ j, V sh.g₀ j (y : ℝ) = ((cxfcmArg P b (m₂ * y) : ℕ) : ℝ) :=
    fun y hy j => cxfbx_arg_eq P hPI hPpos b _ en hen m₂ y hm₂ (hy1 y hy) sh.g₀ j hmm1
  have hrange : ∀ y ∈ J, ∀ i, CXFbxRange β ε N Jt Jm (V i sh.jstar (y : ℝ)) := by
    intro y hy i
    have h1 := hlow i sh.jstar (y : ℤ) (by exact_mod_cast hJ y hy)
    have h2 := hdep i sh.jstar (y : ℤ) (by exact_mod_cast hJ y hy)
    rw [Int.cast_natCast] at h1 h2
    exact ⟨h1, h2⟩
  have hr0 : ∀ y ∈ J, CXFbxRange β ε N Jt Jm ((cxfcmArg P b (m₁ * y) : ℕ) : ℝ) :=
    fun y hy => by rw [← hV0 y hy sh.jstar]; exact hrange y hy i0
  have hr1 : ∀ y ∈ J, CXFbxRange β ε N Jt Jm ((cxfcmArg P b (m₂ * y) : ℕ) : ℝ) :=
    fun y hy => by rw [← hV1 y hy sh.jstar]; exact hrange y hy sh.g₀
  have hact : ∀ p, ∀ y ∈ J, cxfcmSAct ε N (Sys p) Q₀ (cfcmSMM (ng := sh.ng) m₁ m₂) V Jt Jm
      (y : ℝ) = e (1 * Q₀.eval (((m₁ * y : ℕ) : ℝ)) + -1 * Q₀.eval (((m₂ * y : ℕ) : ℝ))) *
        (cxfbxVal β ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm (slo p.1)
          ((cxfcmArg P b (m₁ * y) : ℕ) : ℝ) *
        conj (cxfbxVal β ε N (clocUpperCount sh ε N) (cnegUpperCount sh ε N) Jt Jm (slc p.2)
          ((cxfcmArg P b (m₂ * y) : ℕ) : ℝ))) := by
    intro p y hy
    rw [hSys, cxfbx_act_eq, hsumF, hprodF,
      Fintype.prod_eq_single sh.jstar (fun j hj => absurd (hallj j) hj),
      Fintype.prod_eq_single sh.jstar (fun j hj => absurd (hallj j) hj), hs0, hs1, hmm0, hmm1,
      hV0 y hy, hV1 y hy]
    simp only [hslP, hi0def, hg1, ↓reduceIte, one_ne_zero, cxfbx_val_conj]
    push_cast
    rfl
  have hpt : ∀ y ∈ J, cxfcmHalf D P b Q₀ (m₁ * y) * conj (cxfcmHalf D P b Q₀ (m₂ * y)) =
      ∑ p, cxfcmSAct ε N (Sys p) Q₀ (cfcmSMM (ng := sh.ng) m₁ m₂) V Jt Jm (y : ℝ) := by
    intro y hy
    have hs1' := hsumo _ (hr0 y hy)
    have hs2' := hsumc _ (hr1 y hy)
    simp only at hs1' hs2'
    unfold cxfcmHalf
    rw [show ∀ a b u w : ℂ, 1 / 2 * (a * u) * conj (1 / 2 * (b * w)) =
        a * conj b * ((1 / 2 * u) * conj (1 / 2 * w)) from fun a b u w => by
          simp only [map_mul, map_div₀, map_one, map_ofNat]; ring]
    rw [hs1', hs2', cfcmS_e_pair, map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => (hact p y hy).symm
  rw [Finset.sum_congr rfl hpt]
  refine (cfcmp_box_of_paths (Y := Y) (A := A) _ J (fun _ => err) fun p => ?_).trans ?_
  · obtain ⟨E, hE, hEc, hok | hvan⟩ := hent p.2
    · have hSb : (Sys p).Bounded := by
        refine cxfbx_sys_bounded sh fun i j => ?_
        simp only [hslP]
        split_ifs
        · exact hslo p.1
        · exact cxfbx_conj_bounded (hslc p.2)
      have hSt : (Sys p).TermOK V Y (Jt * csampW β ε N) := by
        refine cxfbx_sys_termOK hβ sh (fun i j x y hx hy hag => ?_) hlow
        simp only [hslP]
        split_ifs
        · exact hTmo p.1 x y hx hy hag
        · simp only [cxfbxConj]
          rw [hTmc p.2 x y hx hy hag]
      have hr := hrep (Sys p) hSb hSt
      set FF : Fin sh.ng → Fin sh.nS → CXFnwFactors nτ Q := fun i _ =>
        if (i : ℕ) = 0 then Fo p.1 else cxfbxConjF (Fc p.2) with hFF
      have hFleq : (Sys p).Fl = fun i j => LV i (FF i j) := by
        funext i j x
        simp only [hSys, cxfbxSys, hslP, hFF]
        rcases hall i with rfl | rfl
        · simp only [hi0def, ↓reduceIte]
          rw [hFlo, ho _ hne]
        · simp only [hg1, one_ne_zero, ↓reduceIte, cxfbxConj]
          rw [hc, hconj, hFlc]
      rw [hFleq] at hr
      refine hbox FF (fun i j => ?_) (fun j => ?_) E ?_ hEc _ hr
      · simp only [hFF]
        split_ifs
        · exact hFo p.1
        · exact cxfbx_conjF_bounded (hFc p.2)
      · simp only [hFF, hg1, one_ne_zero, ↓reduceIte, cxfbxConjF, hE]
        exact hok
      · simp only [hFF, hg1, one_ne_zero, ↓reduceIte, cxfbxConjF, hE]
    · have h0 : ∀ y ∈ J, cxfcmSAct ε N (Sys p) Q₀ (cfcmSMM (ng := sh.ng) m₁ m₂) V Jt Jm
          (y : ℝ) = 0 := fun y hy => by
        rw [hact p y hy, hvan _ (hr1 y hy), map_zero, mul_zero, mul_zero]
      rw [Finset.sum_eq_zero h0, norm_zero]
      positivity
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hn : (n₁ : ℝ) * n₂ ≤ Po * Pc :=
      mul_le_mul hn₁ hn₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hn₁)
    have h1 : (n₁ : ℝ) * n₂ * A ≤ Po * Pc * A := mul_le_mul_of_nonneg_right hn hA0
    have h2 : (n₁ : ℝ) * n₂ * err ≤ Po * Pc * err := mul_le_mul_of_nonneg_right hn herr
    exact mul_le_mul_of_nonneg_left (by linarith) hY.le

end GelfondSarnak.PisotNumeration
