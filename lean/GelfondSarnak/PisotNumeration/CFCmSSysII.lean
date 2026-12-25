import GelfondSarnak.PisotNumeration.CFCmSSysI
import GelfondSarnak.PisotNumeration.CFCmSRepII

/-!
# Window systems of paths, Type II

Paper, proof of Proposition `c:finite-state-comparison`, Type II: for a pair `(m₁, m₂)` the
product `g(m₁ n) conj g(m₂ n)` of the halved summands is the sum over the pairs of an ordinary
path (first group, multiplier `m₁`: there is no retained window in this group) and a centred
path (the distinguished conjugated group, multiplier `m₂`, retained window `r₀`) of the actual
summands `cfcmSAct` of window systems (`cfcmSSysII`); `cfcmS_boxII_paths` bounds the pair sum
as in Type I.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {Q : Type} [Fintype Q] [DecidableEq Q]
  {Nm : Automaton (⌊β⌋₊ + 1) Q}

/-- The window system of a pair of paths (Type II): the ordinary path `p.1` in the first group,
the conjugated centred path `p.2` in the distinguished group. -/
def cfcmSSysII (c : Fld β) (Fr : PisotFrame Nm β) (sh : CSampLocalShape β) (ε N : ℝ) {nτ : ℕ}
    (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) {hfin : (caps β).Finite} {n₀ i₀ m' : ℕ}
    (r₀ Jt : ℕ) (p : CFCmSOPath Q hfin n₀ × CFCmSCPath Q hfin i₀ m') : CFCmSSys sh :=
  cfcmSSysOf c Fr sh ε N τ D₁ L
    (fun i => if (i : ℕ) = 0 then
        cfcmSFac Nm R (csampA1 β * csampW β ε N - L) (csampA1 β) (cfcmSOTr (csampA1 β) p.1)
          p.1.2.2 none
      else cfcmSConj (cfcmSFacC Nm R ε N L r₀ (cfcmSCTr (csampA1 β) r₀ p.2) p.2.2.2.2.2))
    (fun i k w => if (i : ℕ) = 0 then
        cfcmSInd Nm (cfcmSOTr (csampA1 β) p.1) (csampH β ε N + 1 + k) (cmatLetters β w)
      else conj (cfcmSInd Nm (cfcmSCTr (csampA1 β) r₀ p.2) (csampH β ε N + 1 + k)
        (cmatLetters β w)))
    (fun i x => if (i : ℕ) = 0 then
        cfcmSTm Fr c L (Jt * csampW β ε N) p.1.2.2 False (cfcmSOTr (csampA1 β) p.1 Jt) x
      else conj (cfcmSTm Fr c L (Jt * csampW β ε N) p.2.2.2.2.2
        (CMatMinImage Fr (cfcmSCTr (csampA1 β) r₀ p.2 r₀).U) (cfcmSCTr (csampA1 β) r₀ p.2 Jt) x))

theorem cfcmS_slotII_zero (c : Fld β) (Fr : PisotFrame Nm β) (sh : CSampLocalShape β)
    (ε N : ℝ) {nτ : ℕ} (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ)
    {hfin : (caps β).Finite} {n₀ i₀ m' : ℕ} (r₀ Jt : ℕ)
    (p : CFCmSOPath Q hfin n₀ × CFCmSCPath Q hfin i₀ m') (i : Fin sh.ng) (hi0 : (i : ℕ) = 0)
    (hig : i ≠ sh.g₀) (j : Fin sh.nS) (x : ℝ) (hAH : csampA1 β ≤ csampH β ε N)
    (hHJ : csampH β ε N ≤ Jt) (hJU : Jt ≤ csampH β ε N + clocUpperCount sh ε N)
    (hLA : L ≤ csampA1 β * csampW β ε N) :
    (cfcmSSysII c Fr sh ε N R τ D₁ L r₀ Jt p).Fl i j x *
        (∏ k, cfcmSUpAct c ε N (cfcmSSysII c Fr sh ε N R τ D₁ L r₀ Jt p) Jt (i, k) j x) *
        (cfcmSSysII c Fr sh ε N R τ D₁ L r₀ Jt p).Tm i j x =
      cfcmSOVal Nm Fr c R τ D₁ L x (csampW β ε N) (csampA1 β) Jt (cfcmSOTr (csampA1 β) p.1)
        p.1.2.2 := by
  simp only [cfcmSSysII, cfcmSSysOf, cfcmSUpAct, hi0, ↓reduceIte]
  rw [cfcmS_up_reindex _ _ _ hJU (fun r => cfcmSInd Nm (cfcmSOTr (csampA1 β) p.1) r
    (cmatLetters β (clocWord β (x / (c : ℝ)) (r * csampW β ε N) (csampW β ε N))))]
  exact cfcmS_lower_ord c Fr sh.g₀ i hig ε N R τ D₁ L x _ _ Jt hAH hHJ hLA

theorem cfcmS_slotII_one (c : Fld β) (Fr : PisotFrame Nm β) (sh : CSampLocalShape β)
    (ε N : ℝ) {nτ : ℕ} (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ)
    {hfin : (caps β).Finite} {n₀ i₀ m' : ℕ} (r₀ Jt : ℕ)
    (p : CFCmSOPath Q hfin n₀ × CFCmSCPath Q hfin i₀ m') (hg1 : (sh.g₀ : ℕ) ≠ 0)
    (j : Fin sh.nS) (x : ℝ) (hW : 1 ≤ csampW β ε N) (hA : csampA1 β < r₀)
    (hrH : r₀ ≤ csampH β ε N) (hK : r₀ * csampW β ε N = csampK β ε N + csampW β ε N)
    (hHJ : csampH β ε N ≤ Jt) (hJU : Jt ≤ csampH β ε N + clocUpperCount sh ε N)
    (hLA : L ≤ csampA1 β * csampW β ε N) :
    (cfcmSSysII c Fr sh ε N R τ D₁ L r₀ Jt p).Fl sh.g₀ j x *
        (∏ k, cfcmSUpAct c ε N (cfcmSSysII c Fr sh ε N R τ D₁ L r₀ Jt p) Jt (sh.g₀, k) j x) *
        (cfcmSSysII c Fr sh ε N R τ D₁ L r₀ Jt p).Tm sh.g₀ j x =
      conj (cfcmSCVal Nm Fr c R τ D₁ L x (csampW β ε N) (csampA1 β) r₀ Jt
        (cfcmSCTr (csampA1 β) r₀ p.2) p.2.2.2.2.2) := by
  simp only [cfcmSSysII, cfcmSSysOf, cfcmSUpAct, hg1, ↓reduceIte]
  rw [cfcmS_lower_conj, ← cfcmS_slot_centred c Fr sh.g₀ sh.g₀ rfl ε N R τ D₁ L x _ _ r₀ Jt _
    hW hA hrH hK hHJ hJU hLA, map_mul, map_mul, map_prod]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

omit [Fact (IsIntegral ℤ β)] in
theorem cfcmS_e_pair (Q₀ : Polynomial ℝ) (a b : ℝ) :
    eR (Q₀.eval a) * conj (eR (Q₀.eval b)) = e (1 * Q₀.eval a + -1 * Q₀.eval b) := by
  rw [cchar_eR_eq_e, cchar_eR_eq_e, ← e_neg, ← e_add]
  congr 1
  ring

/-- Paper: proof of c:finite-state-comparison, Type II: `g(m₁ n) conj g(m₂ n)` is the sum over
the pairs of paths of the actual summands of their window systems. -/
theorem cfcmS_II_point (hP : IsPisot β) (c : Fld β) (Fr : PisotFrame Nm β)
    (hfin : (caps β).Finite) (sh : CSampLocalShape β) (hng : sh.ng = 2) (hnS : sh.nS = 1)
    (ε N : ℝ) {nτ : ℕ} (R : CFCmpRule nτ Q) (τ : Fin nτ → ℕ) (D₁ L : ℕ) (P : Polynomial ℚ)
    (hPI : IntegerValued P) (b : ℕ) (Q₀ : Polynomial ℝ) (m₁ m₂ n : ℕ) (en : Fin sh.nS → ℕ)
    (hen : ∀ j, en j = 0) (r₀ Jt : ℕ) (hW : 1 ≤ csampW β ε N) (hA : csampA1 β < r₀)
    (hrH : r₀ ≤ csampH β ε N) (hK : r₀ * csampW β ε N = csampK β ε N + csampW β ε N)
    (hHJ : csampH β ε N ≤ Jt) (hJU : Jt ≤ csampH β ε N + clocUpperCount sh ε N)
    (hLA : L ≤ csampA1 β * csampW β ε N)
    (hlow₁ : β ^ (Jt * csampW β ε N) ≤ ((intEval P (m₁ * n) + b : ℤ) : ℝ) / (c : ℝ))
    (hlow₂ : β ^ (Jt * csampW β ε N) ≤ ((intEval P (m₂ * n) + b : ℤ) : ℝ) / (c : ℝ)) :
    (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₁ * n) *
        conj ((1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₂ * n)) =
      ∑ p : CFCmSOPath Q hfin (Jt - csampA1 β) ×
          CFCmSCPath Q hfin (r₀ - csampA1 β - 1) (Jt - r₀),
        cfcmSAct c ε N (cfcmSSysII c Fr sh ε N R τ D₁ L r₀ Jt p) Q₀ (cfcmSMM m₁ m₂)
          (cfcmSV P (fun _ => b) (cfcmSMM m₁ m₂) en) Jt (n : ℝ) := by
  have hβ := hP.2.1
  set v₁ : ℝ := ((intEval P (m₁ * n) + b : ℤ) : ℝ) with hv₁
  set v₂ : ℝ := ((intEval P (m₂ * n) + b : ℤ) : ℝ) with hv₂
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
  have hmm0 : cfcmSMM m₁ m₂ i0 = (m₁ : ℝ) := by simp [cfcmSMM, hi0def]
  have hmm1 : cfcmSMM m₁ m₂ sh.g₀ = (m₂ : ℝ) := by simp [cfcmSMM, hg1]
  have hV0 : ∀ j, cfcmSV P (fun _ => b) (cfcmSMM m₁ m₂) en i0 j (n : ℝ) = v₁ := fun j =>
    cfcmS_V_one P hPI b _ en hen m₁ n i0 j hmm0
  have hV1 : ∀ j, cfcmSV P (fun _ => b) (cfcmSMM m₁ m₂) en sh.g₀ j (n : ℝ) = v₂ := fun j =>
    cfcmS_V_one P hPI b _ en hen m₂ n sh.g₀ j hmm1
  have hv₁0 : 0 ≤ v₁ / (c : ℝ) := (pow_pos (by linarith) _).le.trans hlow₁
  have hv₂0 : 0 ≤ v₂ / (c : ℝ) := (pow_pos (by linarith) _).le.trans hlow₂
  unfold cfcmpSummand
  rw [show ∀ a b u w : ℂ, 1 / 2 * (a * u) * conj (1 / 2 * (b * w)) =
      a * conj b * ((1 / 2 * u) * conj (1 / 2 * w)) from fun a b u w => by
        simp only [map_mul, map_div₀, map_one, map_ofNat]; ring]
  rw [cfcmS_half_ord_paths c Fr hfin R τ D₁ L v₁ (csampA1 β) (csampW β ε N) Jt
      (hA.le.trans (hrH.trans hHJ)) hLA (cfcmS_top_ge (Q := Q) L hβ hlow₁),
    cfcmS_half_centred_paths hP c Fr hfin R τ D₁ L v₂ hv₂0 (csampA1 β) (csampW β ε N) r₀ Jt hA
      (hrH.trans hHJ) hLA (cfcmS_top_ge (Q := Q) L hβ hlow₂),
    map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun p => ?_
  have hsum : ∀ f : Fin sh.ng → ℝ, ∑ i, f i = f i0 + f sh.g₀ := fun f =>
    Finset.sum_eq_add i0 sh.g₀ hne (fun x _ hx => absurd (hall x) (by tauto))
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)
  have hprod : ∀ f : Fin sh.ng → ℂ, ∏ i, f i = f i0 * f sh.g₀ := fun f =>
    Finset.prod_eq_mul i0 sh.g₀ hne (fun x _ hx => absurd (hall x) (by tauto))
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)
  have hs0 : ccharSign i0 = 1 := by simp [ccharSign, hi0def]
  have hs1 : ccharSign sh.g₀ = -1 := by simp [ccharSign, hg1]
  rw [cfcmS_act_eq, hsum, hprod, Fintype.prod_eq_single sh.jstar (fun j hj => absurd (hallj j) hj),
    Fintype.prod_eq_single sh.jstar (fun j hj => absurd (hallj j) hj), hV0, hV1, hs0, hs1, hmm0,
    hmm1, cfcmS_slotII_zero c Fr sh ε N R τ D₁ L r₀ Jt p i0 rfl hne _ v₁
      (hA.le.trans hrH) hHJ hJU hLA,
    cfcmS_slotII_one c Fr sh ε N R τ D₁ L r₀ Jt p (by omega) _ v₂ hW hA hrH hK hHJ hJU hLA,
    cfcmS_e_pair]
  push_cast
  ring

/-- Paper: proof of c:finite-state-comparison, Type II ("There are fixed many terms"): for a
good pair, the pair sum is at most `Y (#paths · A + #paths · err)`. -/
theorem cfcmS_boxII_paths (hP : IsPisot β) (c : Fld β) (Fr : PisotFrame Nm β)
    (hfin : (caps β).Finite) (sh : CSampLocalShape β) (hng : sh.ng = 2) (hnS : sh.nS = 1)
    (ε N : ℝ) {nτ : ℕ} (R : CFCmpRule nτ Q) (hR : R.Bounded) (τ : Fin nτ → ℕ) (D₁ L : ℕ)
    (P : Polynomial ℚ) (hPI : IntegerValued P) (b : ℕ) (Q₀ : Polynomial ℝ) (m₁ m₂ : ℕ)
    (en : Fin sh.nS → ℕ) (hen : ∀ j, en j = 0) (r₀ Jt : ℕ) (hW : 1 ≤ csampW β ε N)
    (hA : csampA1 β < r₀) (hrH : r₀ ≤ csampH β ε N)
    (hK : r₀ * csampW β ε N = csampK β ε N + csampW β ε N) (hHJ : csampH β ε N ≤ Jt)
    (hJU : Jt ≤ csampH β ε N + clocUpperCount sh ε N) (hLA : L ≤ csampA1 β * csampW β ε N)
    (k : ℕ) {Y A err : ℝ} (hY : 0 < Y) (hA0 : 0 ≤ A) (herr : 0 ≤ err) (J : Finset ℕ)
    (hJ : ∀ n ∈ J, Y ≤ (n : ℝ))
    (hlow : ∀ i j (z : ℤ), Y ≤ (z : ℝ) → β ^ (Jt * csampW β ε N) ≤
      cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en i j (z : ℝ) / (c : ℝ))
    (hrep : ∀ Sy : CFCmSSys sh, Sy.Bounded →
      Sy.TermOK (c : ℝ) (cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en) Y (Jt * csampW β ε N) →
      CFCmpLocalRep c sh ε N k Sy.Fl Y (fun y => cfcmSAct c ε N Sy Q₀ (cfcmSMM (ng := sh.ng) m₁ m₂)
        (cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en) Jt (y : ℝ)) J err)
    (hbox : ∀ F : Fin sh.ng → Fin sh.nS → CFLocFactors (nτ + 1) Q, (∀ i j, (F i j).Bounded) →
      (∀ j, CMatOptOK (β := β) Nm (F sh.g₀ j).ent) → ∀ E₀ : CMatEntry Q,
      (F sh.g₀ sh.jstar).ent = some E₀ → E₀.centred = true → ∀ G : ℕ → ℂ,
      CFCmpLocalRep c sh ε N k
        (fun i j => cflocLowerValue c Fr sh.g₀ ε N (cfcmSTau τ) D₁ L i (F i j)) Y G J err →
      ‖∑ y ∈ J, G y‖ ≤ Y * (A + err)) :
    ‖∑ n ∈ J, (1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₁ * n) *
        conj ((1 / 2 : ℂ) * cfcmpSummand c Fr R τ D₁ L P b Q₀ (m₂ * n))‖ ≤
      Y * (Fintype.card (CFCmSOPath Q hfin (Jt - csampA1 β) ×
          CFCmSCPath Q hfin (r₀ - csampA1 β - 1) (Jt - r₀)) * A +
        Fintype.card (CFCmSOPath Q hfin (Jt - csampA1 β) ×
          CFCmSCPath Q hfin (r₀ - csampA1 β - 1) (Jt - r₀)) * err) := by
  classical
  have hβ := hP.2.1
  set i0 : Fin sh.ng := ⟨0, by omega⟩ with hi0def
  have hg1 : (sh.g₀ : ℕ) = 1 := by have := sh.g₀_last; omega
  have hg1' : (sh.g₀ : ℕ) ≠ 0 := by omega
  have hmm0 : cfcmSMM m₁ m₂ i0 = (m₁ : ℝ) := by simp [cfcmSMM, hi0def]
  have hmm1 : cfcmSMM m₁ m₂ sh.g₀ = (m₂ : ℝ) := by simp [cfcmSMM, hg1]
  have hlowy : ∀ n ∈ J, β ^ (Jt * csampW β ε N) ≤ ((intEval P (m₁ * n) + b : ℤ) : ℝ) / (c : ℝ) ∧
      β ^ (Jt * csampW β ε N) ≤ ((intEval P (m₂ * n) + b : ℤ) : ℝ) / (c : ℝ) := by
    intro n hn
    have h1 := hlow i0 sh.jstar (n : ℤ) (by exact_mod_cast hJ n hn)
    have h2 := hlow sh.g₀ sh.jstar (n : ℤ) (by exact_mod_cast hJ n hn)
    rw [Int.cast_natCast, cfcmS_V_one P hPI b _ en hen m₁ n i0 _ hmm0] at h1
    rw [Int.cast_natCast, cfcmS_V_one P hPI b _ en hen m₂ n sh.g₀ _ hmm1] at h2
    exact ⟨h1, h2⟩
  rw [Finset.sum_congr rfl fun n hn => cfcmS_II_point hP c Fr hfin sh hng hnS ε N R τ D₁ L P hPI
    b Q₀ m₁ m₂ n en hen r₀ Jt hW hA hrH hK hHJ hJU hLA (hlowy n hn).1 (hlowy n hn).2]
  refine (cfcmp_box_of_paths (Y := Y) (A := A) _ J (fun _ => err) fun p => ?_).trans
    (le_of_eq ?_)
  swap
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set tr := cfcmSCTr (csampA1 β) r₀ p.2 with htr
  have hSb : (cfcmSSysII c Fr sh ε N R τ D₁ L r₀ Jt p).Bounded := by
    refine cfcmS_sysOf_bounded c Fr sh ε N τ D₁ L (fun i => ?_) (fun i k w => ?_)
      (fun i x => ?_)
    · split_ifs
      · exact cfcmS_fac_bounded hR _ _ _ _ _
      · exact cfcmS_conj_bounded (cfcmS_fac_bounded hR _ _ _ _ _)
    · split_ifs
      · exact cfcmS_ind_norm _ _ _
      · simpa using cfcmS_ind_norm (Nm := Nm) _ _ _
    · split_ifs
      · exact cfcmS_tm_norm Fr c L _ _ _ _ x
      · simpa using cfcmS_tm_norm Fr c L _ _ _ _ x
  have hSt : (cfcmSSysII c Fr sh ε N R τ D₁ L r₀ Jt p).TermOK (c : ℝ)
      (cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en) Y (Jt * csampW β ε N) := by
    refine cfcmS_sysOf_termOK hβ c Fr sh ε N τ D₁ L _ _ (fun i x y hx hy hag => ?_) hlow
    split_ifs
    · exact cfcmS_tm_agree hβ Fr c L _ _ _ _ hx hy hag
    · exact congrArg _ (cfcmS_tm_agree hβ Fr c L _ _ _ _ hx hy hag)
  by_cases hok : CMatEntryOK (β := β) Nm ⟨tr (r₀ - 1), tr r₀, true⟩
  · refine hbox (fun i _ => if (i : ℕ) = 0 then
        cfcmSFac Nm R (csampA1 β * csampW β ε N - L) (csampA1 β) (cfcmSOTr (csampA1 β) p.1)
          p.1.2.2 none
      else cfcmSConj (cfcmSFacC Nm R ε N L r₀ tr p.2.2.2.2.2)) (fun i _ => ?_) (fun _ => ?_)
      ⟨tr (r₀ - 1), tr r₀, true⟩ ?_ rfl _ (hrep _ hSb hSt)
    · split_ifs
      · exact cfcmS_fac_bounded hR _ _ _ _ _
      · exact cfcmS_conj_bounded (cfcmS_fac_bounded hR _ _ _ _ _)
    · simp only [hg1', ↓reduceIte]
      exact hok
    · simp only [hg1', ↓reduceIte]
      rfl
  · have hmem : tr r₀ ∈ cfcmpTriples (Q := Q) hfin := by
      rw [htr]
      unfold cfcmSCTr
      rw [cfcmS_trC_r]
      exact p.2.2.2.1.2
    have h0 : ∀ n ∈ J, cfcmSAct c ε N (cfcmSSysII c Fr sh ε N R τ D₁ L r₀ Jt p) Q₀
        (cfcmSMM (ng := sh.ng) m₁ m₂) (cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en) Jt (n : ℝ) = 0 := by
      intro n hn
      have hl := (hlowy n hn).2
      have hv0 : 0 ≤ ((intEval P (m₂ * n) + b : ℤ) : ℝ) / (c : ℝ) :=
        (pow_pos (by linarith) _).le.trans hl
      have hz : cflocLowerValue c Fr sh.g₀ ε N (cfcmSTau τ) D₁ L sh.g₀
          (cfcmSFacC Nm R ε N L r₀ tr p.2.2.2.2.2) ((intEval P (m₂ * n) + b : ℤ) : ℝ) = 0 := by
        by_contra hne
        exact hok (cfcmS_lower_centred_ok hβ c Fr hfin sh.g₀ sh.g₀ rfl ε N R τ D₁ L _ hv0 tr
          p.2.2.2.2.2 r₀ Jt hW hA hrH hK (hrH.trans hHJ) hLA (cfcmS_top_ge (Q := Q) L hβ hl)
          hmem hne)
      have hslot : (cfcmSSysII c Fr sh ε N R τ D₁ L r₀ Jt p).Fl sh.g₀ sh.jstar
          (cfcmSV P (fun _ => b) (cfcmSMM (ng := sh.ng) m₁ m₂) en sh.g₀ sh.jstar (n : ℝ)) = 0 := by
        rw [cfcmS_V_one P hPI b _ en hen m₂ n sh.g₀ _ hmm1]
        simp only [cfcmSSysII, cfcmSSysOf, hg1', ↓reduceIte]
        rw [cfcmS_lower_conj, hz, map_zero]
      rw [cfcmS_act_eq, Finset.prod_eq_zero (Finset.mem_univ sh.g₀)
        (Finset.prod_eq_zero (Finset.mem_univ sh.jstar) (by rw [hslot, zero_mul, zero_mul])),
        mul_zero]
    rw [Finset.sum_eq_zero h0, norm_zero]
    positivity

end GelfondSarnak.PisotNumeration
