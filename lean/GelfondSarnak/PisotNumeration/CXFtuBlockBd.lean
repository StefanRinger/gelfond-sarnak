import GelfondSarnak.PisotNumeration.CXFtuStruct
import GelfondSarnak.PisotNumeration.CXFtuBlockG
import GelfondSarnak.PisotNumeration.CXFtuNum2

/-!
# The bound on one dyadic block

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables",
one dyadic block `[⌈Y⌉, ⌈2Y⌉)`: the deep depth `K = JW` (`cxftu_depth`), the failure set
(the failures of scale `X`, the deep failures at `K` and the bad grid cells at `(J − 1)W`, the
exceptions of the positive partition), the deep pieces (`cxftu_block_struct`), the glue on each
deep piece (`cxftu_block_glue`) and the number of deep pieces (`cxftu_label_count`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper: c:full-automata (quantitative evaluation): the bound on one dyadic block. -/
theorem cxftu_block_bound (hW : WeakFiniteness) (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (hM0 : M.step 0 M.initial = M.initial) (FrP FrN : PisotFrame (lowFirst M) β)
    (rad : S → S) (o : S → ℝ → ℂ) (ho : ∀ s x, ‖o s x‖ ≤ 1) (B : CTermBox β) (t₀ : ℝ)
    (P : Polynomial ℚ) (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ)) (hdeg : 1 ≤ P.natDegree)
    {v₀ cmin : ℝ} (hv₀ : 0 < v₀) (hcmin : ∀ a ∈ caps β, cmin ≤ a) {Nn w : ℕ} (hw : 1 ≤ w)
    (hN : 2 / v₀ < β ^ Nn)
    (hwN : cTermL β P.natDegree w + w / 5 + g0 β + Nn ≤ cTermA3 β P.natDegree * w + 3 * w / 4)
    (hwh : ((1 : ℕ) : ℝ) / ((1 : ℝ) * β ^ w) < cmin - 2 * v₀)
    (hmark : ∀ v : ℕ, ∀ D : ℕ, 0 < D → ∀ l : ℕ, l + B.J₀ ≤ cTermR β P.natDegree w →
      cTermMarkerTest B D (cTermR β P.natDegree w) l
          (cTermPt β 1 D (cTermR β P.natDegree w) v) →
        Yh β ((v : ℝ) / 1) l = β ^ B.J₀ * (t₀ - ∑ k, (boxVec D B.P
          (Amul^[cTermR β P.natDegree w - l - B.J₀]
            (cTermPt β 1 D (cTermR β P.natDegree w) v)) k : ℝ) * β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / 1) l = chartRem β D B.P B.J₀ t₀
          (Amul^[cTermR β P.natDegree w - l - B.J₀]
            (cTermPt β 1 D (cTermR β P.natDegree w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / 1) l ∧ rh β ((v : ℝ) / 1) l < 2 * v₀ ∧
        ∀ i < l, digitAt β ((v : ℝ) / 1) i = dg β (chartRem β D B.P B.J₀ t₀
          (Amul^[cTermR β P.natDegree w - l - B.J₀]
            (cTermPt β 1 D (cTermR β P.natDegree w) v))) (l - 1 - i))
    (A₄ cls W₁ b : ℕ) {X Y δ x1 k0 k3 : ℝ} (hY : 1 < Y) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hx1 : x1 ≤ Y) (hk0 : 0 < k0) (hk3 : 0 < k3)
    (hPmono : MonotoneOn (fun x => (ctermPR P).eval x) (Set.Ici x1))
    (hPR : ∀ x, x1 ≤ x → k0 * x ^ P.natDegree ≤ (ctermPR P).eval x ∧
      (ctermPR P).eval x ≤ k3 * x ^ P.natDegree) (hint : IntegerValued P)
    (hρw : Y ^ (-δ) ≤ csampRho β ^ w)
    (hA : Y ^ (-(1 / 2 : ℝ)) < csampRho β ^ ((A₄ + 1) * w + (cTermRho FrN).length))
    (hE : 2 * (⌊β⌋₊ / (1 - csampRho β)) <
      k0 * csampRho β ^ (w + (cTermRho FrN).length) * Y ^ δ)
    (hcode : CTorCodeStatement β) {Rg : ℕ} (hRg : 0 < Rg)
    (hRgH : (Rg : ℝ) ≤ 2 * ((β : ℝ) ^ w) ^ (10 : ℝ))
    (read : (Fin (dimP β) → Fin Rg) → List ℕ) (bad : Set (Fin (dimP β) → Fin Rg))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell Rg g, ∀ κ : CTorCoding β q (2 * w),
      κ.word.drop w = read g)
    (hWc : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ w)
    (cut : ProgressionCut) (u : ArithmeticWeight) (Q₀ : Polynomial ℝ)
    (hcls : ∀ n ∈ cut.indices ⌊X⌋₊,
      (FrN.D0 (Nat.succ_pos _) : ℤ) ∣ (((intEval P n).toNat + b : ℕ) : ℤ) - cls)
    (hW₁ : ∀ n ∈ cut.indices ⌊X⌋₊, cfcmpTop β (S → S)
      ((((intEval P n).toNat + b : ℕ) : ℝ) / 1) (cTermL β P.natDegree w) ≤ W₁)
    (F0 : Finset ℕ) {cF0 : ℝ} (hF0c : (F0.card : ℝ) ≤ cF0)
    (hF0 : ∀ n ∈ cut.indices ⌊X⌋₊, n ∉ F0 →
      cTermLowSuccess β B (cTermRho FrP) 1 (FrP.D0 (Nat.succ_pos _)) P.natDegree w
        (((intEval P n).toNat + b : ℕ) : ℝ) ∧
      cTermLowSuccess β B (cTermRho FrN) 1 (FrN.D0 (Nat.succ_pos _)) P.natDegree w
        (((intEval P n).toNat + b : ℕ) : ℝ) ∧
      ∃ j ∈ Icc (A₄ * w) ((A₄ + 1) * w),
        cxftbNegLFAt β ((intEval P n).toNat + b) j (cTermRho FrN).length =
          toLetters β (cTermRho FrN))
    {cD cB : ℝ}
    (hDc : ∀ K : ℕ, Y ^ δ ≤ csampRho β ^ K * Y ^ P.natDegree →
      csampRho β ^ K * Y ^ P.natDegree ≤ Y ^ (2 * δ) →
      ((((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter fun n => ¬ ∃ m ∈ Icc K (K + w),
        cxftbNegLFAt β ((intEval P n).toNat + b) m (cTermRho FrN).length =
          toLetters β (cTermRho FrN)).card : ℕ) : ℝ) ≤ cD)
    (hBc : ∀ J : ℕ, 1 ≤ J → Y ^ δ ≤ csampRho β ^ ((J - 1) * w) * Y ^ P.natDegree →
      csampRho β ^ ((J - 1) * w) * Y ^ P.natDegree ≤ Y ^ (4 * δ) →
      ((((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).filter fun n => csmp4GridIdx Rg hRg (cnegPt β ((J - 1) * w)
        ((((intEval P n).toNat + b : ℕ)) : ℝ)) ∈ bad).card : ℕ) : ℝ) ≤ cB)
    (mP : ℕ) (aP : ℕ → ℕ) (EP : Finset ℕ) {cE : ℝ} (hEc : (EP.card : ℝ) ≤ cE)
    (haP : Monotone aP) (haP0 : aP 0 ≤ ⌈Y⌉₊) (haPm : ⌈2 * Y⌉₊ ≤ aP mP)
    (hUP : ∀ i < mP, ∀ n ∈ Ico (aP i) (aP (i + 1)), ∀ n' ∈ Ico (aP i) (aP (i + 1)),
      n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊ → n' ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊ → n ∉ EP → n' ∉ EP →
        cTermImage FrP P.natDegree w W₁ (((intEval P n + b : ℤ) : ℝ) / 1) =
          cTermImage FrP P.natDegree w W₁ (((intEval P n' + b : ℤ) : ℝ) / 1))
    {Esm Emain : ℝ} (hEm : 0 ≤ Emain)
    (hgl : ∀ (D : FrN.FQ × FrN.V0 × ℝ) (Fb : ℕ → ℂ), (∀ n, ‖Fb n‖ ≤ 1) →
      ∀ (lb hb m : ℕ) (a : ℕ → ℕ) (E Fail : Finset ℕ), 1 ≤ lb → hb ≤ ⌈2 * Y⌉₊ →
        Monotone a → a 0 ≤ lb → hb ≤ a m →
        (∀ j < m, ∀ n ∈ cfOrbPiece a lb hb j, ∀ n' ∈ cfOrbPiece a lb hb j, n ∉ E → n' ∉ E →
          cTermImage FrP P.natDegree w W₁ (((intEval P n + b : ℤ) : ℝ) / 1) =
            cTermImage FrP P.natDegree w W₁ (((intEval P n' + b : ℤ) : ℝ) / 1)) →
        (∀ n ∈ cut.indices ⌊X⌋₊, n ∉ Fail → Fb n =
          cxftuTbl FrP FrN B t₀ P.natDegree rad o A₄ w cls W₁ D
            (cTermImage FrP P.natDegree w W₁ (((intEval P n + b : ℤ) : ℝ) / 1))
            (cTermPt β 1 (FrP.D0 (Nat.succ_pos _) * FrN.D0 (Nat.succ_pos _))
              (cTermR β P.natDegree w) ((intEval P n + b : ℤ) : ℝ))) →
        ‖∑ n ∈ Ico lb hb, (if n ∈ cut.indices ⌊X⌋₊ then
            (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) * Fb n else 0)‖ ≤
          2 * ((Fail.card : ℝ) + E.card) + Esm * ((Ico lb hb).card : ℝ) + m * Emain) :
    ‖∑ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊, (if n ∈ cut.indices ⌊X⌋₊ then
        (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)) *
          cxftbProj FrP FrN rad o ((intEval P n).toNat + b) else 0)‖ ≤
      (Fintype.card S : ℝ) * (4 * (cF0 + cD + cB + cE) +
        Esm * ((Ico ⌈Y⌉₊ ⌈2 * Y⌉₊).card : ℝ) +
        ((2 * dimP β * (2 * cnegSDualM β * (k3 * 2 ^ P.natDegree) + 1) + 1) *
          (((β : ℝ) ^ w) ^ 10 * Y ^ (4 * δ))) * (mP * Emain)) := by
  set s := P.natDegree with hs
  set ρ := csampRho β with hρdef
  set vN : ℕ → ℕ := fun n => (intEval P n).toNat + b with hvN
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := hY.le
  obtain ⟨J, hJ1, hJlo, hJhi, hJlo', hJhi', hK, hent⟩ :=
    cxftu_depth hP hd hY hdeg hδ hδ1 hw hρw hA hE hk0
  set lb := ⌈Y⌉₊ with hlbdef
  set hb := ⌈2 * Y⌉₊ with hhbdef
  have hlb : 1 ≤ lb := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hY0).ne'
  have hlbY : Y ≤ lb := Nat.le_ceil Y
  have hlbhb : lb < hb := by
    have h1 : (lb : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY0.le
    have h2 : 2 * Y ≤ hb := Nat.le_ceil _
    exact_mod_cast (show (lb : ℝ) < hb by linarith)
  have hx1n : ∀ n, lb ≤ n → x1 ≤ n := fun n hn =>
    hx1.trans (hlbY.trans (by exact_mod_cast hn))
  have hmono : ∀ n n', lb ≤ n → n ≤ n' → n' < hb → vN n ≤ vN n' := fun n n' h1 h2 _ =>
    cxftu_v_mono hPmono b (hx1n n h1) h2
  -- the failure set
  set F4 := (Ico lb hb).filter fun n => ¬ ∃ m ∈ Icc (J * w) (J * w + w),
    cxftbNegLFAt β (vN n) m (cTermRho FrN).length = toLetters β (cTermRho FrN) with hF4
  set F5 := (Ico lb hb).filter fun n => csmp4GridIdx Rg hRg (cnegPt β ((J - 1) * w)
    ((vN n : ℕ) : ℝ)) ∈ bad with hF5
  set Fail := F0 ∪ F4 ∪ F5 ∪ EP with hFail
  have hFc : (((Fail.filter fun n => n ∈ Ico lb hb).card : ℕ) : ℝ) ≤ cF0 + cD + cB + cE := by
    have h1 : (Fail.filter fun n => n ∈ Ico lb hb).card ≤ Fail.card := card_filter_le _ _
    have h2 : Fail.card ≤ F0.card + F4.card + F5.card + EP.card := by
      refine (card_union_le _ _).trans ?_
      have := (card_union_le (F0 ∪ F4) F5).trans
        (Nat.add_le_add_right (card_union_le F0 F4) _)
      omega
    have h4 := hDc (J * w) hJlo hJhi
    have h5 := hBc J hJ1 hJlo' hJhi'
    have h3 : (((Fail.filter fun n => n ∈ Ico lb hb).card : ℕ) : ℝ) ≤
        (F0.card : ℝ) + F4.card + F5.card + EP.card := by exact_mod_cast h1.trans h2
    linarith
  -- the structure of the block
  have hbad : ∀ n ∈ Ico lb hb, n ∉ Fail →
      csmp4GridIdx Rg hRg (cnegPt β ((J - 1) * w) (vN n : ℝ)) ∉ bad := by
    intro n hn hnF h
    exact hnF (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hn, h⟩)))
  have hgn : ∀ n ∈ Ico lb hb, n ∈ cut.indices ⌊X⌋₊ → n ∉ Fail →
      cTermLowSuccess β B (cTermRho FrP) 1 (FrP.D0 (Nat.succ_pos _)) s w (vN n : ℝ) ∧
      cTermLowSuccess β B (cTermRho FrN) 1 (FrN.D0 (Nat.succ_pos _)) s w (vN n : ℝ) ∧
      cfcmpTop β (S → S) ((vN n : ℝ) / 1) (cTermL β s w) ≤ W₁ ∧
      (∃ j ∈ Icc (A₄ * w) ((A₄ + 1) * w),
        cxftbNegLFAt β (vN n) j (cTermRho FrN).length = toLetters β (cTermRho FrN)) ∧
      (∃ m ∈ Icc (J * w) (J * w + w),
        cxftbNegLFAt β (vN n) m (cTermRho FrN).length = toLetters β (cTermRho FrN)) ∧
      (A₄ + 1) * w + (cTermRho FrN).length ≤ J * w ∧
      J * w + w + (cTermRho FrN).length ≤ ccharEntryIndex β (vN n : ℝ) ∧
      (FrN.D0 (Nat.succ_pos _) : ℤ) ∣ (vN n : ℤ) - cls := by
    intro n hn hcut hnF
    have hn0 : n ∉ F0 := fun h => hnF (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    have hn4 : n ∉ F4 := fun h => hnF (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
    obtain ⟨hsP, hsN, hcen⟩ := hF0 n hcut hn0
    have hres : ∃ m ∈ Icc (J * w) (J * w + w),
        cxftbNegLFAt β (vN n) m (cTermRho FrN).length = toLetters β (cTermRho FrN) := by
      by_contra h
      exact hn4 (mem_filter.2 ⟨hn, h⟩)
    have hn1 : 1 ≤ n := hlb.trans (mem_Ico.1 hn).1
    have hsize := (cxftu_v_size hint hnn hPR b hn1 (hx1n n (mem_Ico.1 hn).1)).1
    have hYn : Y ^ s ≤ (n : ℝ) ^ s :=
      pow_le_pow_left₀ hY0.le (hlbY.trans (by exact_mod_cast (mem_Ico.1 hn).1)) s
    have hv : k0 * Y ^ s ≤ (vN n : ℝ) := by
      have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      nlinarith
    exact ⟨hsP, hsN, hW₁ n hcut, hcen, hres, hK, hent (vN n) hv, hcls n hcut⟩
  obtain ⟨mℓ, aℓ, haℓ, haℓ0, haℓm, hmℓ, hconst, hgood⟩ :=
    cxftu_block_struct hW hP hd hcode hM0 FrP FrN rad o B t₀ s hv₀ hcmin hN hwN hwh A₄ cls W₁
      J hJ1 hmark hRg read bad hread hWc vN hlb hlbhb hmono Fail
      (fun n => n ∈ cut.indices ⌊X⌋₊) hbad hgn
  -- the glue on the deep pieces
  have hcS : (1 : ℝ) ≤ Fintype.card S := by
    have : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨M.initial⟩
    exact_mod_cast this
  have hbg := cxftu_block_glue (Fintype.card S : ℝ) hcS cut
    (fun n => (u.value n : ℂ) * eR (Q₀.eval (n : ℝ)))
    (fun n => cxftbProj FrP FrN rad o (vN n)) (fun n => cxftb_norm_proj_le FrP FrN rad ho _)
    (fun n => cTermImage FrP s w W₁ (((intEval P n + b : ℤ) : ℝ) / 1))
    (fun n => cTermPt β 1 (FrP.D0 (Nat.succ_pos _) * FrN.D0 (Nat.succ_pos _)) (cTermR β s w)
      ((intEval P n + b : ℤ) : ℝ))
    (fun n => cxftuDeep FrN (J * w) w (ccharRemNeg β (vN n : ℝ) (J * w)))
    (fun D V y => cxftuTbl FrP FrN B t₀ s rad o A₄ w cls W₁ D V y)
    (fun D V y => cxftu_tbl_norm_le FrP FrN B t₀ s rad o ho A₄ w cls W₁ D V y) lb hb hlb Fail
    EP (fun n _ h => mem_union_right _ h) Esm Emain mP aP
    (fun D Fb lb' hb' E' Fl h1 h2 h3 h4 hU' hFb hgd =>
      hgl D Fb hFb lb' hb' mP aP E' Fl h1 h4 haP h2 h3 hU' hgd) haP0 haPm
    (fun j hj n hn n' hn' hnE hn'E => by
      rw [cfOrb_mem_piece hlb] at hn hn'
      exact hUP j hj n (mem_Ico.2 hn.1) n' (mem_Ico.2 hn'.1) (mem_Ico.2 hn.2)
        (mem_Ico.2 hn'.2) hnE hn'E)
    mℓ aℓ haℓ haℓ0 haℓm hconst (fun n hn hcut hnF => by
      have hn1 : 1 ≤ n := hlb.trans (mem_Ico.1 hn).1
      have h := hgood n hn hcut hnF
      rw [cfOrb_cast_eval hnn hn1 b, ← h]
      push_cast
      rfl)
  -- the number of deep pieces
  have hH1 : (1 : ℝ) ≤ (β : ℝ) ^ w := one_le_pow₀ hP.2.1.le
  have hRg1 : 1 ≤ Rg := hRg
  have hRgH' : (Rg : ℝ) ≤ 2 * ((β : ℝ) ^ w) ^ 10 := by
    have : ((β : ℝ) ^ w) ^ (10 : ℝ) = ((β : ℝ) ^ w) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [← this]; exact hRgH
  have hhb1 : lb ≤ hb - 1 := by omega
  have hΔ0 : (0 : ℝ) ≤ (vN (hb - 1) : ℝ) - vN lb := by
    have := hmono lb (hb - 1) le_rfl hhb1 (by omega)
    have : (vN lb : ℝ) ≤ vN (hb - 1) := by exact_mod_cast this
    linarith
  have hΔ : (vN (hb - 1) : ℝ) - vN lb ≤ (k3 * 2 ^ s) * Y ^ s := by
    have h1 := (cxftu_v_size hint hnn hPR b (hlb.trans hhb1) (hx1n _ hhb1)).2
    have h2 := (cxftu_v_size hint hnn hPR b hlb (hx1n _ le_rfl)).1
    have h3 : ((hb - 1 : ℕ) : ℝ) ≤ 2 * Y := by
      have : (hb : ℝ) < 2 * Y + 1 := Nat.ceil_lt_add_one (by linarith)
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have h4 : ((hb - 1 : ℕ) : ℝ) ^ s ≤ 2 ^ s * Y ^ s := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 s
    have h5 : 0 ≤ k0 * (lb : ℝ) ^ s := by positivity
    have : k3 * ((hb - 1 : ℕ) : ℝ) ^ s ≤ k3 * (2 ^ s * Y ^ s) :=
      mul_le_mul_of_nonneg_left h4 hk3.le
    simp only [hvN] at h1 h2 ⊢
    nlinarith
  have hmℓ' := hmℓ.trans (cxftu_label_count hP hd hRg1 hH1 hY1 hRgH' hΔ0 hΔ (by positivity)
    hδ.le hJhi')
  -- the bound
  refine hbg.trans ?_
  have hcS0 : (0 : ℝ) ≤ Fintype.card S := by linarith
  refine mul_le_mul_of_nonneg_left ?_ hcS0
  have hmE : 0 ≤ (mP : ℝ) * Emain := mul_nonneg (Nat.cast_nonneg _) hEm
  have := mul_le_mul_of_nonneg_right hmℓ' hmE
  linarith

end GelfondSarnak.PisotNumeration
