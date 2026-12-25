import GelfondSarnak.PisotNumeration.CFPrUPiece
import GelfondSarnak.PisotNumeration.CFPrUNum

/-!
# One dyadic block of the prime evaluation, concretely

Paper, Theorem `c:finite-state-primes`, proof: on a dyadic block `[Y, 2Y)` (cut down to the
interval `[m₁, m₂]`), with the pieces of Lemma `c:marker-failure` (3) for a common terminal cut
`W₁` above all inputs, the orbit expectations of the successful inputs off the exceptional set
are the tables `𝒯_{U,W₁,w}(x_{P(n)+b})` (Lemma `c:finite-tail`), and every piece is evaluated by
Lemmas `c:table-modes` and `a:grh-progression` (`cfprU_block_concrete`). The representatives
are the inputs `v = P(n) + b` of the pieces, and the class mode of a representative is
`cfprUMain` (the reduced-class average of the class laws of its table).

## The prime evaluation at a fixed size `w`

Paper, Theorem `c:finite-state-primes`, proof: at a fixed size `w` (with `H = β^w`), for an
interval `[m₁, m₂] ⊆ [1, X]` and a common terminal cut `W₁` above all inputs `P(n) + b`,
`n ≤ 2X`, the dyadic blocks (`cfprU_dyadic`) are evaluated by `cfprU_block_concrete`, with the
counts of Lemma `c:marker-failure` (1), (3) at the scale of the block, the smoothing of Lemma
`c:table-modes` at the scale `2Y` and Lemma `a:grh-progression` at the scale `X`
(`cfprU_eval_w`). The errors are the explicit expressions of `cfprU_num_err` and
`cfprU_num_count`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- The class mode of the table of the input `v`: `φ(T)⁻¹ ∑_{(u,T)=1} ∫ 𝒯_{U(v),W₁,w} dν_{P(u)+b}`.
-/
def cfprUMain (St : CTermSetup β M) (o : S → ℂ) (Φ : (Fin St.h₀ → ℂ) → ℂ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (x₁ : Fin (dimP β) → ℝ) (P : Polynomial ℚ)
    (b T W₁ w v : ℕ) : ℂ :=
  ((Nat.totient T : ℕ) : ℂ)⁻¹ * ∑ u ∈ (range T).filter (fun u => Nat.Coprime u T),
    cfprtLaw U (St.table (cylTable M o Φ) (cTermImage St.Fr St.s w W₁ ((v : ℝ) / St.c)) W₁ w)
      (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k)

/-- The representatives: successful inputs below the common terminal cut. -/
def cfprUGood (St : CTermSetup β M) (w W₁ v : ℕ) : Prop :=
  cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w (v : ℝ) ∧
    cfcmpTop β (S → S) ((v : ℝ) / St.c) (cTermL β St.s w) ≤ W₁

open Classical in
/-- Paper: c:finite-state-primes (proof), one dyadic block. -/
theorem cfprU_block_concrete (hW : WeakFiniteness) (hP : IsPisot β) (c : Fld β)
    (St : CTermSetup β M) (hSt : St.c = (c : ℝ)) (o : S → ℂ) (Φ : (Fin St.h₀ → ℂ) → ℂ)
    (hΦ : ∀ y, ‖Φ y‖ ≤ 1) (hM0 : M.step 0 M.initial = M.initial) (hc : 0 < St.c)
    (ht₀ : St.t₀ ∈ ZInv β) {v₀ cmin : ℝ} (hv₀ : 0 < v₀)
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) {N w : ℕ} (hN : 2 / v₀ < β ^ N)
    (hwN : cTermL β St.s w + w / 5 + g0 β + N ≤ cTermA3 β St.s * w + 3 * w / 4)
    (hwh : (St.h₀ : ℝ) / (St.c * β ^ w) < cmin - 2 * v₀)
    (hmark : ∀ v : ℕ, ∀ l : ℕ, l + St.B.J₀ ≤ cTermR β St.s w →
      cTermMarkerTest St.B St.D0 (cTermR β St.s w) l
          (cTermPt β St.c St.D0 (cTermR β St.s w) v) →
        Yh β ((v : ℝ) / St.c) l = β ^ St.B.J₀ * (St.t₀ - ∑ k, (boxVec St.D0 St.B.P
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)) k :
            ℝ) * β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / St.c) l = chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / St.c) l ∧ rh β ((v : ℝ) / St.c) l < 2 * v₀ ∧
        ∀ i < l, digitAt β ((v : ℝ) / St.c) i = dg β (chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)))
            (l - 1 - i))
    (hw1 : 1 ≤ w) (D₁ : ℕ) (P : Polynomial ℚ) (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    (b : ℕ) (x₁ : Fin (dimP β) → ℝ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) {M' : ℕ} (hM' : 0 < M')
    (hrep : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    (hxpt : ∀ (v : ℝ) k, cTermPt β St.c St.D0 (cTermR β St.s w) v k = v * x₁ k)
    (A : Fin St.s → ℤ) (l₀ : Fin St.s) (hA : A l₀ ≠ 0)
    (hct : ∀ u n : ℕ, n ≡ u [MOD St.s.factorial * M'] → ∃ z : Fin (dimP β) → ℤ, ∀ k,
      ((intEval P n + b : ℤ) : ℝ) * x₁ k =
        cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A
          (cTermParam β St.s (St.s.factorial * M') n) k + z k)
    {X : ℝ} (hX : 1 ≤ X) (W₁ : ℕ)
    (hW₁ : ∀ n : ℕ, (n : ℝ) ≤ X →
      cfcmpTop β (S → S) ((((intEval P n).toNat + b : ℕ) : ℝ) / St.c) (cTermL β St.s w) ≤ W₁)
    (Y : ℝ) (lb hb : ℕ) (hlb : 1 ≤ lb) (hYl : ⌈Y⌉₊ ≤ lb) (hbY : hb ≤ ⌈2 * Y⌉₊)
    (hbX : (hb : ℝ) ≤ X + 1)
    (m : ℕ) (a' : ℕ → ℕ) (E : Finset ℕ) (ha' : Monotone a') (ha0 : a' 0 ≤ ⌈Y⌉₊)
    (ham : ⌈2 * Y⌉₊ ≤ a' m)
    (hU3 : ∀ i < m, ∀ n ∈ Ico (a' i) (a' (i + 1)), ∀ n' ∈ Ico (a' i) (a' (i + 1)),
      n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊ → n' ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊ → n ∉ E → n' ∉ E →
        cTermImage St.Fr St.s w W₁ (((intEval P n + b : ℤ) : ℝ) / St.c) =
          cTermImage St.Fr St.s w W₁ (((intEval P n' + b : ℤ) : ℝ) / St.c))
    {E₁ E₂ : ℝ}
    (hTM : ∀ V lo hi, lb ≤ lo → hi ≤ hb - 1 → ∑ u ∈ range (St.s.factorial * M'),
      ‖∑ n ∈ (Icc lo hi).filter (fun n => n % (St.s.factorial * M') = u),
          ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ) *
            St.table (cylTable M o Φ) V W₁ w (cTermTorusPt a U M' (intEval P u + b)
              (intEval P 0 + b) A (cTermParam β St.s (St.s.factorial * M') n)) -
        cTermHaar (fun θ => St.table (cylTable M o Φ) V W₁ w
            (cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A θ)) *
          ∑ n ∈ (Icc lo hi).filter (fun n => n % (St.s.factorial * M') = u),
            ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ)‖ ≤ E₁)
    (hG : ∀ lo hi, lb ≤ lo → hi ≤ hb - 1 → ∀ residue : ZMod (St.s.factorial * M'),
      ‖GRH.progressionSum .vonMangoldt lo hi (St.s.factorial * M') residue -
        GRH.progressionMainTerm .vonMangoldt lo hi (St.s.factorial * M') residue‖ ≤ E₂) :
    ∃ (G : Finset ℕ) (len rep : ℕ → ℕ), (∀ j ∈ G, cfprUGood St w W₁ (rep j)) ∧
      ‖∑ n ∈ Ico lb hb, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfcmpOrb c St.Fr (cfOrbRule M o Φ) (cfOrbTau St.h₀) D₁ (cTermL β St.s w)
            (((intEval P n + b : ℤ) : ℝ)) -
        ∑ j ∈ G, (len j : ℂ) * cfprUMain St o Φ U x₁ P b (St.s.factorial * M') W₁ w (rep j)‖ ≤
        2 * Real.log X * ((E.card : ℝ) + ((Icc 1 ⌊2 * Y⌋₊).filter fun n =>
          ¬ cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w
            ((intEval P n + b : ℤ) : ℝ)).card) +
          m * (E₁ + (St.s.factorial * M' : ℕ) * E₂) ∧
      |((Ico lb hb).card : ℝ) - ∑ j ∈ G, (len j : ℝ)| ≤
        (E.card : ℝ) + ((Icc 1 ⌊2 * Y⌋₊).filter fun n =>
          ¬ cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w
            ((intEval P n + b : ℤ) : ℝ)).card := by
  have hβ : 1 < β := hP.2.1
  set Fail := (Icc 1 ⌊2 * Y⌋₊).filter fun n =>
    ¬ cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w ((intEval P n + b : ℤ) : ℝ)
    with hFail
  set good : ℕ → Prop := fun n => n ∉ E ∧
    cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w ((intEval P n + b : ℤ) : ℝ)
    with hgood
  set tbl : Finset (S → S) → (Fin (dimP β) → ℝ) → ℂ := fun V =>
    St.table (cylTable M o Φ) V W₁ w with htbl
  set img : ℕ → Finset (S → S) := fun n =>
    cTermImage St.Fr St.s w W₁ (((intEval P n + b : ℤ) : ℝ) / St.c) with himg
  set Fb : ℕ → ℂ := fun n => cfcmpOrb c St.Fr (cfOrbRule M o Φ) (cfOrbTau St.h₀) D₁
    (cTermL β St.s w) (((intEval P n + b : ℤ) : ℝ)) with hFb
  have hmemX : ∀ n ∈ Ico lb hb, 1 ≤ n ∧ (n : ℝ) ≤ X := by
    intro n hn
    have h := mem_Ico.1 hn
    refine ⟨hlb.trans h.1, ?_⟩
    have : ((n + 1 : ℕ) : ℝ) ≤ hb := by exact_mod_cast h.2
    push_cast at this
    linarith
  have hU : ∀ j < m, ∀ n ∈ cfOrbPiece a' lb hb j, ∀ n' ∈ cfOrbPiece a' lb hb j, good n →
      good n' → img n = img n' := by
    intro j hj n hn n' hn' hgn hgn'
    rw [cfOrb_mem_piece hlb] at hn hn'
    exact hU3 j hj n (mem_Ico.2 hn.1) n' (mem_Ico.2 hn'.1)
      (mem_Ico.2 ⟨hYl.trans hn.2.1, hn.2.2.trans_le hbY⟩)
      (mem_Ico.2 ⟨hYl.trans hn'.2.1, hn'.2.2.trans_le hbY⟩) hgn.1 hgn'.1
  have hFG : ∀ n ∈ Ico lb hb, good n →
      Fb n = tbl (img n) (fun k => ((intEval P n + b : ℤ) : ℝ) * x₁ k) := by
    intro n hn hgn
    obtain ⟨hn1, hnX⟩ := hmemX n hn
    have hcast := cfOrb_cast_eval hnn hn1 b
    have hsucc : cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w
        ((((intEval P n).toNat + b : ℕ) : ℝ)) := by rw [← hcast]; exact hgn.2
    have h := cfprU_good_eq hW hP c St hSt o Φ hM0 hc hv₀ hcmin hN hwN hwh hmark D₁
      ((intEval P n).toNat + b) W₁ hsucc (hW₁ n hnX)
    simp only [hFb, htbl, himg]
    rw [hcast, h]
    congr 1
    funext k
    rw [hxpt]
  have hBw : ∀ n ∈ Ico lb hb, ArithmeticFunction.vonMangoldt n ≤ Real.log X := by
    intro n hn
    obtain ⟨hn1, hnX⟩ := hmemX n hn
    refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ hnX)
    exact_mod_cast hn1
  obtain ⟨G, rep, h1, h2, h3, h4⟩ := cfprU_block_eval x₁ a U hM' hrep tbl
    (fun V y => cfOrb_table_norm_le St _ (cfOrb_cylTable_norm_le o hΦ) V W₁ w y)
    (fun V y z => St.cfOrb_table_add_int hW hP ht₀ _ V W₁ w y z)
    (fun V => cfprt_affPW_table St hβ hc _ V W₁ w hw1) P A l₀ hA (b : ℤ) hct Fb
    (fun n => cfOrb_norm_cfcmpOrb_le c M o St.Fr hΦ D₁ _ _) img good a' ha' m lb hb hlb
    (ha0.trans hYl) (hbY.trans ham) hU hFG (Real.log_nonneg hX) hBw hTM hG
  -- the bad inputs of the block
  have hbad : (((Ico lb hb).filter (fun n => ¬ good n)).card : ℝ) ≤
      (E.card : ℝ) + Fail.card := by
    have hsub : (Ico lb hb).filter (fun n => ¬ good n) ⊆ E ∪ Fail := by
      intro n hn
      rw [mem_filter] at hn
      rw [mem_union]
      by_contra hne
      push Not at hne
      apply hn.2
      refine ⟨hne.1, ?_⟩
      by_contra hs
      apply hne.2
      rw [hFail, mem_filter, mem_Icc]
      refine ⟨⟨hlb.trans (mem_Ico.1 hn.1).1, ?_⟩, hs⟩
      have h2Y : n < ⌈2 * Y⌉₊ := (mem_Ico.1 hn.1).2.trans_le hbY
      refine Nat.le_floor ?_
      have := Nat.lt_ceil.1 h2Y
      linarith
    have := (card_le_card hsub).trans (card_union_le E Fail)
    exact_mod_cast this
  set vin : ℕ → ℕ := fun n => (intEval P n).toNat + b with hvin
  refine ⟨G, fun j => (cfOrbPiece a' lb hb j).card, fun j => vin (rep j), fun j hj => ?_, ?_, ?_⟩
  · obtain ⟨hr1, hr2⟩ := h1 j hj
    obtain ⟨hn1, hnX⟩ := hmemX _ hr1
    have hcast := cfOrb_cast_eval hnn hn1 b
    exact ⟨by rw [← hcast]; exact hr2.2, hW₁ _ hnX⟩
  · have e : ∀ j ∈ G, ((cfOrbPiece a' lb hb j).card : ℂ) *
        (((Nat.totient (St.s.factorial * M') : ℕ) : ℂ)⁻¹ *
          ∑ u ∈ (range (St.s.factorial * M')).filter
              (fun u => Nat.Coprime u (St.s.factorial * M')),
            cfprtLaw U (tbl (img (rep j))) (fun k => ((intEval P u + b : ℤ) : ℝ) * x₁ k)) =
        ((cfOrbPiece a' lb hb j).card : ℂ) *
          cfprUMain St o Φ U x₁ P b (St.s.factorial * M') W₁ w (vin (rep j)) := by
      intro j hj
      obtain ⟨hn1, -⟩ := hmemX _ (h1 j hj).1
      have hcast := cfOrb_cast_eval hnn hn1 b
      simp only [cfprUMain, htbl, himg, hvin]
      rw [hcast]
    rw [← Finset.sum_congr rfl e]
    refine h2.trans ?_
    have : 0 ≤ Real.log X := Real.log_nonneg hX
    nlinarith
  · rw [abs_le]
    constructor <;> push_cast <;> linarith

end GelfondSarnak.PisotNumeration

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

open Classical in
/-- Paper: c:finite-state-primes (proof), the evaluation at a fixed size `w`. -/
theorem cfprU_eval_w (hW : WeakFiniteness) (hP : IsPisot β) (c : Fld β)
    (St : CTermSetup β M) (hSt : St.c = (c : ℝ)) (o : S → ℂ) (Φ : (Fin St.h₀ → ℂ) → ℂ)
    (hΦ : ∀ y, ‖Φ y‖ ≤ 1) (hM0 : M.step 0 M.initial = M.initial) (hc : 0 < St.c)
    (ht₀ : St.t₀ ∈ ZInv β) {v₀ cmin : ℝ} (hv₀ : 0 < v₀)
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) {N w : ℕ} (hN : 2 / v₀ < β ^ N)
    (hwN : cTermL β St.s w + w / 5 + g0 β + N ≤ cTermA3 β St.s * w + 3 * w / 4)
    (hwh : (St.h₀ : ℝ) / (St.c * β ^ w) < cmin - 2 * v₀)
    (hmark : ∀ v : ℕ, ∀ l : ℕ, l + St.B.J₀ ≤ cTermR β St.s w →
      cTermMarkerTest St.B St.D0 (cTermR β St.s w) l
          (cTermPt β St.c St.D0 (cTermR β St.s w) v) →
        Yh β ((v : ℝ) / St.c) l = β ^ St.B.J₀ * (St.t₀ - ∑ k, (boxVec St.D0 St.B.P
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)) k :
            ℝ) * β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / St.c) l = chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / St.c) l ∧ rh β ((v : ℝ) / St.c) l < 2 * v₀ ∧
        ∀ i < l, digitAt β ((v : ℝ) / St.c) i = dg β (chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)))
            (l - 1 - i))
    (hw1 : 1 ≤ w) (D₁ : ℕ) (P : Polynomial ℚ) (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ P.eval (n : ℚ))
    (b : ℕ) (x₁ : Fin (dimP β) → ℝ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) {M' : ℕ} (hM' : 0 < M')
    (hrep : ∀ k, x₁ k = ((a k : ℝ) + ∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) / M')
    (hxpt : ∀ (v : ℝ) k, cTermPt β St.c St.D0 (cTermR β St.s w) v k = v * x₁ k)
    (A : Fin St.s → ℤ) (l₀ : Fin St.s) (hA : A l₀ ≠ 0)
    (hct : ∀ u n : ℕ, n ≡ u [MOD St.s.factorial * M'] → ∃ z : Fin (dimP β) → ℤ, ∀ k,
      ((intEval P n + b : ℤ) : ℝ) * x₁ k =
        cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A
          (cTermParam β St.s (St.s.factorial * M') n) k + z k)
    {X : ℝ} (hX4 : 4 ≤ X) (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : (m₂ : ℝ) ≤ X)
    {H Cm c₀ c₁ : ℝ} (hH1 : 1 ≤ H) (hCm : 0 ≤ Cm)
    (hmf1 : ∀ Y : ℝ, Real.sqrt X ≤ Y → ((((Icc 1 ⌊2 * Y⌋₊).filter fun n =>
      ¬ cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w
        ((intEval P n + b : ℤ) : ℝ)).card : ℕ) : ℝ) ≤ Cm * Y * H ^ (-c₀))
    (hmf3 : ∀ Y : ℝ, Real.sqrt X ≤ Y → Y ≤ X → ∀ W₁ : ℕ, (∀ n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊,
          topPlace β (((intEval P n + b : ℤ) : ℝ) / St.c) ≤ W₁) →
        ∃ (m : ℕ) (a' : ℕ → ℕ) (E : Finset ℕ), (m : ℝ) ≤ Cm * H ∧ Monotone a' ∧
          a' 0 ≤ ⌈Y⌉₊ ∧ ⌈2 * Y⌉₊ ≤ a' m ∧ ((E.card : ℕ) : ℝ) ≤ Cm * (Y * H ^ (-c₁) + H) ∧
          ∀ i < m, ∀ n ∈ Ico (a' i) (a' (i + 1)), ∀ n' ∈ Ico (a' i) (a' (i + 1)),
            n ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊ → n' ∈ Ico ⌈Y⌉₊ ⌈2 * Y⌉₊ → n ∉ E → n' ∉ E →
              cTermImage St.Fr St.s w W₁ (((intEval P n + b : ℤ) : ℝ) / St.c) =
                cTermImage St.Fr St.s w W₁ (((intEval P n' + b : ℤ) : ℝ) / St.c))
    {KT η₀ : ℝ} {Cn C'' : ℕ} (hKT : 0 ≤ KT) (hη₀ : 0 < η₀)
    (hTM : ∀ Y : ℝ, Real.sqrt X ≤ Y →
      ∀ f : ℕ → (Fin St.s × Fin (dimP β - 1) → ℝ) → ℂ, (∀ u θ, ‖f u θ‖ ≤ 1) →
        (∀ u < St.s.factorial * M', CTermPiecewise (f u) (H ^ Cn)) →
        ∀ lower upper : ℕ, 1 ≤ lower → (upper : ℝ) ≤ 2 * Y →
          ∑ u ∈ range (St.s.factorial * M'),
            ‖∑ n ∈ (Icc lower upper).filter (fun n => n % (St.s.factorial * M') = u),
                ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ) *
                  f u (cTermParam β St.s (St.s.factorial * M') n) -
              cTermHaar (f u) *
                ∑ n ∈ (Icc lower upper).filter (fun n => n % (St.s.factorial * M') = u),
                  ((Targets.ArithmeticWeight.vonMangoldt.value n : ℝ) : ℂ)‖ ≤
            KT * (2 * Y) * Real.log (2 * (2 * Y)) *
              (H ^ (-(6 * Cn : ℝ)) + H ^ ((C'' : ℕ) : ℝ) * (2 * Y) ^ (-η₀)))
    {CG ρ : ℝ} (hCG : 0 ≤ CG)
    (hG : ∀ (residue : ZMod (St.s.factorial * M')) (lower upper : ℕ), 1 ≤ lower →
      (upper : ℝ) ≤ X →
        ‖GRH.progressionSum .vonMangoldt lower upper (St.s.factorial * M') residue -
          GRH.progressionMainTerm .vonMangoldt lower upper (St.s.factorial * M') residue‖ ≤
            CG * X ^ (1 - ρ))
    (hpw : ∀ (W₁ : ℕ) (V : Finset (S → S)) (u : ℕ), CTermPiecewise (fun θ =>
      St.table (cylTable M o Φ) V W₁ w
        (cTermTorusPt a U M' (intEval P u + b) (intEval P 0 + b) A θ)) (H ^ Cn)) :
    ∃ (W₁ m : ℕ) (lam : Fin m → ℝ) (vs : Fin m → ℕ),
      (∀ k, cfprUGood St w W₁ (vs k)) ∧ (∀ k, 0 ≤ lam k) ∧
      |∑ k, lam k - ((Icc m₁ m₂).card : ℝ)| ≤
        4 * Real.sqrt X + 1 + Cm * (H ^ (-c₀) + H ^ (-c₁)) * (2 * X) +
          ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * (Cm * H) ∧
      ‖∑ n ∈ Icc m₁ m₂, (ArithmeticFunction.vonMangoldt n : ℂ) *
          cfcmpOrb c St.Fr (cfOrbRule M o Φ) (cfOrbTau St.h₀) D₁ (cTermL β St.s w)
            (((intEval P n + b : ℤ) : ℝ)) -
        ∑ k, (lam k : ℂ) * cfprUMain St o Φ U x₁ P b (St.s.factorial * M') W₁ w (vs k)‖ ≤
        (4 * Real.sqrt X + 1) * Real.log X +
          (2 * Real.log X * Cm * (H ^ (-c₀) + H ^ (-c₁)) +
            2 * Cm * H * KT * Real.log (2 * (2 * X)) * H ^ (-(6 * Cn : ℝ))) * (2 * X) +
          ((Nat.log 2 ⌊Real.sqrt X⌋₊ + 1 : ℕ) : ℝ) * (2 * Real.log X * Cm * H +
            2 * Cm * H * KT * Real.log (2 * (2 * X)) * H ^ ((C'' : ℕ) : ℝ) *
              X ^ (1 - η₀ / 2) + Cm * H * (St.s.factorial * M' : ℕ) * (CG * X ^ (1 - ρ))) := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hH0 : 0 < H := by linarith
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX1
  set L := cTermL β St.s w with hL
  set vin : ℕ → ℕ := fun n => (intEval P n).toNat + b with hvin
  set W₁ := (range (⌈2 * X⌉₊ + 1)).sup (fun n =>
    max (cfcmpTop β (S → S) ((vin n : ℝ) / St.c) L)
      (topPlace β (((intEval P n + b : ℤ) : ℝ) / St.c))) with hW₁
  have hW₁le : ∀ n, n ≤ ⌈2 * X⌉₊ → cfcmpTop β (S → S) ((vin n : ℝ) / St.c) L ≤ W₁ ∧
      topPlace β (((intEval P n + b : ℤ) : ℝ) / St.c) ≤ W₁ := by
    intro n hn
    have h := Finset.le_sup (f := fun n => max (cfcmpTop β (S → S) ((vin n : ℝ) / St.c) L)
      (topPlace β (((intEval P n + b : ℤ) : ℝ) / St.c))) (mem_range.2 (Nat.lt_succ_of_le hn))
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  have hW₁X : ∀ n : ℕ, (n : ℝ) ≤ X →
      cfcmpTop β (S → S) ((vin n : ℝ) / St.c) L ≤ W₁ := by
    intro n hn
    refine (hW₁le n ?_).1
    have : (n : ℝ) ≤ ⌈2 * X⌉₊ := hn.trans ((by linarith : X ≤ 2 * X).trans (Nat.le_ceil _))
    exact_mod_cast this
  set F : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) *
    cfcmpOrb c St.Fr (cfOrbRule M o Φ) (cfOrbTau St.h₀) D₁ L (((intEval P n + b : ℤ) : ℝ))
    with hFdef
  have hF : ∀ n ∈ Icc m₁ m₂, ‖F n‖ ≤ Real.log X := by
    intro n hn
    have hn' := mem_Icc.1 hn
    simp only [hFdef]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 := cfOrb_norm_cfcmpOrb_le c M o St.Fr hΦ D₁ L (((intEval P n + b : ℤ) : ℝ))
    have h2 : ArithmeticFunction.vonMangoldt n ≤ Real.log X := by
      refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hm₁.trans hn'.1
        linarith
      · exact (Nat.cast_le.2 hn'.2).trans hm₂
    calc ArithmeticFunction.vonMangoldt n * ‖cfcmpOrb c St.Fr (cfOrbRule M o Φ)
          (cfOrbTau St.h₀) D₁ L (((intEval P n + b : ℤ) : ℝ))‖ ≤
        ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ Real.log X := by rw [mul_one]; exact h2
  have hHc0 : 0 ≤ H ^ (-c₀) + H ^ (-c₁) := by positivity
  have hα : 0 ≤ 2 * Real.log X * Cm * (H ^ (-c₀) + H ^ (-c₁)) +
      2 * Cm * H * KT * Real.log (2 * (2 * X)) * H ^ (-(6 * Cn : ℝ)) := by
    have h1 : 0 ≤ Real.log X * Cm * (H ^ (-c₀) + H ^ (-c₁)) :=
      mul_nonneg (mul_nonneg hlX hCm) hHc0
    have h2 : 0 ≤ Cm * H * KT * Real.log (2 * (2 * X)) * H ^ (-(6 * Cn : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCm hH0.le) hKT)
        (Real.log_nonneg (by linarith))) (by positivity)
    linarith
  have hα' : 0 ≤ Cm * (H ^ (-c₀) + H ^ (-c₁)) := mul_nonneg hCm hHc0
  obtain ⟨m, lam, vs, hgood, hlam, hcount, herr⟩ := cfprU_dyadic hX4 m₁ m₂ hm₂ F hF hlX
    (cfprUMain St o Φ U x₁ P b (St.s.factorial * M') W₁ w) (cfprUGood St w W₁) hα hα'
    (β₀' := Cm * H) (fun Y hY hYX lb hb hYl hbY hm₁l hbm₂ => by
      have hY0 : 0 < Y := lt_of_lt_of_le (Real.sqrt_pos.2 hX0) hY
      obtain ⟨mm, a', E, hmm, ha', ha0, ham, hE, hU3⟩ := hmf3 Y hY hYX W₁ (fun n hn =>
        (hW₁le n ((mem_Ico.1 hn).2.le.trans (Nat.ceil_mono (by linarith)))).2)
      have hlb : 1 ≤ lb := hm₁.trans hm₁l
      have hbX : (hb : ℝ) ≤ X + 1 := by
        have : (hb : ℝ) ≤ (m₂ : ℝ) + 1 := by exact_mod_cast hbm₂
        linarith
      have hhiY : ∀ hi : ℕ, hi ≤ hb - 1 → (hi : ℝ) ≤ 2 * Y := by
        intro hi hhi
        rcases Nat.eq_zero_or_pos hi with h0 | h0
        · rw [h0]; push_cast; linarith
        · have : hi < ⌈2 * Y⌉₊ := by omega
          exact (Nat.lt_ceil.1 this).le
      have hhiX : ∀ hi : ℕ, hi ≤ hb - 1 → (hi : ℝ) ≤ X := by
        intro hi hhi
        have : hi ≤ m₂ := by omega
        exact (Nat.cast_le.2 this).trans hm₂
      obtain ⟨G, len, rep, hG1, hG2, hG3⟩ := cfprU_block_concrete hW hP c St hSt o Φ hΦ hM0 hc
        ht₀ hv₀ hcmin hN hwN hwh hmark hw1 D₁ P hnn b x₁ a U hM' hrep hxpt A l₀ hA hct hX1 W₁
        hW₁X Y lb hb hlb hYl hbY hbX mm a' E ha' ha0 ham hU3
        (fun V lo hi hlo hhi => hTM Y hY _ (fun u θ => cfOrb_table_norm_le St _
          (cfOrb_cylTable_norm_le o hΦ) V W₁ w _) (fun u _ => hpw W₁ V u) lo hi
          (hlb.trans hlo) (hhiY hi hhi))
        (fun lo hi hlo hhi residue => hG residue lo hi (hlb.trans hlo) (hhiX hi hhi))
      refine ⟨G, len, rep, hG1, hG2.trans (cfprU_num_block hX4 hY hYX hH1 hCm hKT hη₀ hCG
        hmm hE (hmf1 Y hY)), hG3.trans ?_⟩
      have e : Cm * (Y * H ^ (-c₁) + H) + Cm * Y * H ^ (-c₀) =
          Cm * (H ^ (-c₀) + H ^ (-c₁)) * Y + Cm * H := by ring
      linarith [hmf1 Y hY])
  exact ⟨W₁, m, lam, vs, hgood, hlam, hcount, herr⟩

end GelfondSarnak.PisotNumeration
