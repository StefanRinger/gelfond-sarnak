import GelfondSarnak.LocalLaws.MixedLargeQLocE

/-!
# Mixed character bounds, case Q: the lower means on the upper tree

Paper, Appendix `pisot-laws.tex`, Section `cllt:jointtree`, case Q. For the histories of
Lemma `c:upper-tree` (properties 1, 3, 4, 6 of `UpperTreeConclusion`) the integrated lower means
are bounded by the lower selection: the pointwise comparison `mixedQ_lowerMean_le` (smoothed
Zeckendorf factor, exact lower windows), the offset marginals of the retained copies from the
draw characters (`mixedQ_vertex_char`, Fejér `mixedQ_arc_mass`), the slope tests
(`mixedQ_tests_of`) outside the bad event, and the lower contraction `mixedQ_lower_contraction`
(Lemma `b:sp-lowerdraw`, Lemma `a:grid-stability`, Lemma `b:lem-randomoffsets`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst Polynomial

/-- The bound `2^{A_max} n_g (s+2)⌈2/ε⌉` for the number of discarded copies. -/
def mixedQAdisc (sh : MixedQShape) (ε : ℝ) (Amax : ℕ) : ℕ :=
  2 ^ Amax * (sh.ng * ((sh.s + 2) * ⌈2 / ε⌉₊))

theorem mixedQ_card_bool (A : ℕ) : Fintype.card (Fin A → Bool) = 2 ^ A := by simp

theorem mixedQ_card_disc (sh : MixedQShape) {ε N : ℝ} (hε : 0 < ε) (h : MixedQScaleOK sh.q ε N)
    {A Amax : ℕ} (hA : A ≤ Amax) :
    Fintype.card ((Fin A → Bool) × ↥(mixedQDisc sh ε N)) ≤ mixedQAdisc sh ε Amax := by
  rw [Fintype.card_prod, Fintype.card_coe, mixedQ_card_bool]
  unfold mixedQAdisc
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hA) ?_
  refine (Finset.card_erase_le).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
  refine Nat.mul_le_mul_left _ ?_
  have := mixedQ_H1_le (s := sh.s) hε h
  omega

set_option maxHeartbeats 4000000 in
/-- Paper: Section `cllt:jointtree`, case Q, the lower selection on the upper tree: for the
data handled at `A ≤ A_max` directions (selection `sel`), with histories satisfying the
properties 1, 3, 4, 6 of Lemma `c:upper-tree`, the integrated lower means are
`≤ K Q^{-c ‖(q−1)α‖²} + M 2^A n_g · 2N^{-A_*}`. The constants depend only on the shape, `ε`,
`A_max`, the mass bound, the draw constant and the bad-mass constant. -/
theorem mixedQ_tree_lower (sh : MixedQShape) (ε : ℝ) (hε : 0 < ε) (Amax : ℕ) (MB CU SB : ℝ)
    (hMB : 0 ≤ MB) (hCU : 0 ≤ CU) (hSB : 0 ≤ SB) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ (N : ℝ), MixedQScaleOK sh.q ε N →
      mixedQAdisc sh ε Amax + 2 ≤ mixedQRadix sh.q ε N → 4 ≤ mixedQRadix sh.q ε N →
    ∀ (data : MixedQData sh), ∑ ι, data.mass ι ≤ MB →
    (∀ ι, 0 < data.mass ι → ∀ i j (z t : ℤ), |(z : ℝ)| ≤ 2 * N ^ 2 →
      |(t : ℝ)| ≤ 3 * (mixedQT sh.q ε N : ℝ) →
        distZ (mixedPhi * (((data.datum ι).P i j).eval ((z : ℝ) +
          ((data.datum ι).step : ℝ) * t) - ((data.datum ι).P i j).eval (z : ℝ))) ≤
          N ^ (-(2 * mixedAstar sh.s))) →
    (∀ ι, 0 < data.mass ι → ∀ x : ℤ, 1 ≤ x → x ≤ (⌊N ^ 2⌋₊ : ℤ) → ∀ i j (z : ℤ),
      |(z : ℝ)| ≤ 2 * N ^ 2 → z ≡ x [ZMOD (mixedQR0 sh.q sh.s ε N : ℤ)] →
      ∀ t : ℤ, |(t : ℝ)| ≤ 3 * (mixedQT sh.q ε N : ℝ) → ∃ k : ℤ,
        ((data.datum ι).P i j).eval ((z : ℝ) + ((data.datum ι).step : ℝ) * t) =
          ((data.datum ι).P i j).eval (z : ℝ) + ((data.datum ι).slope x i : ℝ) * t +
            (k : ℝ) * (mixedQMb sh.q sh.s ε N : ℝ)) →
    ∀ bad : Finset (Fin data.count × ℤ),
      mixedQEventMass data N bad ≤ SB * ((mixedQRadix sh.q ε N : ℝ))⁻¹ →
      (∀ ι, 0 < data.mass ι → ∀ x : ℤ, 1 ≤ x → x ≤ (⌊N ^ 2⌋₊ : ℤ) → (ι, x) ∉ bad →
        MixedQSlopeTests sh ε N ((data.datum ι).slope x)) →
    ∀ (A : ℕ), A ≤ Amax → ∀ (B : Fin data.count → ℕ) (hist : ∀ ι, CUpHistory A (B ι))
      (sel : Fin data.count → Prop) [DecidablePred sel], (∀ ι, sel ι → 0 < data.mass ι) →
      (∀ ι, sel ι → ∀ φ : ℤ → ℝ, (hist ι).base.real (fun b => φ ((hist ι).x b)) =
        cupRealMean ⌊N ^ 2⌋₊ φ) →
      (∀ ι, sel ι → ∀ b, (hist ι).base.weight b ≠ 0 →
        (hist ι).X b ≡ (hist ι).x b [ZMOD (mixedQR0 sh.q sh.s ε N : ℤ)] ∧
          ∀ k, (mixedQR0 sh.q sh.s ε N : ℤ) ∣ (hist ι).D b k) →
      (∀ ι, sel ι → (hist ι).AlmostSurely
        (fun b pairs => ∀ σ, |((hist ι).point b pairs σ : ℝ)| ≤ 2 * N ^ 2)) →
      (∀ ι, sel ι → ∀ b, (hist ι).base.weight b ≠ 0 → ∀ k : Fin A,
        ∀ pre : List (Fin (B ι) × Fin (B ι)), pre.length = k.val → ∀ a' : Fin 1 → ℤ, a' ≠ 0 →
        (∀ m, |(a' m : ℝ)| ≤ (mixedQRadix sh.q ε N : ℝ) ^ 6) →
        ∀ H : Polynomial ℝ, H.natDegree ≤ sh.s →
          H.coeff sh.s = cupRow a' (fun m => (data.datum ι).lead sh.g₀ *
            (fun _ : Fin 1 => 1 / (mixedQTstar sh.q sh.s ε N : ℝ)) m) *
              ((hist ι).D b k : ℝ) ^ sh.s →
          ‖((hist ι).law b pre).complex (fun p => e (H.eval (p.val : ℝ)))‖ ≤
            CU * (mixedQRadix sh.q ε N : ℝ) ^ (-20 : ℝ)) →
    ∀ (α : ℝ) (G : Fin sh.ng → ℝ → ℂ), MixedQZeckSmooth sh.s N G →
      ∑ ι, (if sel ι then data.mass ι else 0) * (hist ι).mean (fun b pairs =>
          cupLowerMean (mixedQT sh.q ε N) (data.datum ι).step (data.datum ι).P
            (mixedQLower sh ε N α G) ((hist ι).point b pairs)) ≤
        K * (mixedQRadix sh.q ε N : ℝ) ^ (-(c * distZ (((sh.q : ℝ) - 1) * α) ^ 2)) +
          MB * (((2 ^ A * sh.ng : ℕ) : ℝ) * (2 * N ^ (-mixedAstar sh.s))) := by
  classical
  obtain ⟨c, K, hc, hK, hb⟩ := mixedQ_lower_contraction (mixedQAdisc sh ε Amax) (2 ^ Amax) sh.q
    (by positivity) sh.q_ge MB (MB * (3 + CU)) SB hMB (by positivity) hSB
  refine ⟨4 * c, K, by positivity, hK, ?_⟩
  intro N hok hAQ hQ4 data hmass hzeck hcongr bad hbad htests A hA B hist sel _ hsel h1 h3 h4 h6
    α G hG
  set Q := mixedQRadix sh.q ε N with hQdef
  set T := mixedQT sh.q ε N with hTdef
  have hQ1 : 1 ≤ Q := by omega
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hN0 : 0 < N := by linarith [hok.N_gt]
  have hstar1 := mixedQ_hstar_pos sh.s_pos hε hok
  have hstarH := mixedQ_hstar_le (s := sh.s) hε hok
  set m := mixedQΩmass data B hist sel with hmdef
  have hm0 : ∀ ω, 0 ≤ m ω := mixedQΩmass_nonneg data B hist sel
  have hmsum : ∑ ω, m ω ≤ MB := by
    rw [hmdef, mixedQΩmass_sum]
    refine le_trans (Finset.sum_le_sum fun ι _ => ?_) hmass
    split_ifs
    · exact le_rfl
    · exact data.mass_nonneg ι
  let zOf : mixedQΩ data B hist → (Fin A → Bool) → ℤ :=
    fun ω σ => (hist ω.1).point ω.2.1 (List.ofFn ω.2.2) σ
  let lowOf : mixedQΩ data B hist →
      MixedQLowDatum ((Fin A → Bool) × ↥(mixedQDisc sh ε N)) (Fin A → Bool) :=
    fun ω => mixedQLowOf sh ε N (data.datum ω.1) (zOf ω) ((hist ω.1).x ω.2.1)
  let E : mixedQΩ data B hist → Prop := fun ω => 0 < m ω ∧ (ω.1, (hist ω.1).x ω.2.1) ∉ bad
  have hpos : ∀ ω, 0 < m ω → sel ω.1 ∧
      0 < (hist ω.1).base.weight ω.2.1 * clocSeqW A ((hist ω.1).law ω.2.1) ω.2.2 ∧
        (hist ω.1).base.weight ω.2.1 ≠ 0 := fun ω h => mixedQΩmass_pos data B hist sel h
  have hxr : ∀ ω, 0 < m ω →
      1 ≤ (hist ω.1).x ω.2.1 ∧ (hist ω.1).x ω.2.1 ≤ (⌊N ^ 2⌋₊ : ℤ) := fun ω h =>
    mixedQ_x_range (hist ω.1) N (h1 ω.1 (hpos ω h).1) ω.2.1 (hpos ω h).2.2
  -- the tests outside the bad event
  have htestE : ∀ ω, E ω → (lowOf ω).Tests Q := by
    intro ω hE
    obtain ⟨hx1, hx2⟩ := hxr ω hE.1
    exact mixedQ_tests_of sh ε N (data.datum ω.1) (zOf ω) _ hQ1 hstar1 hstarH
      (htests ω.1 (hsel ω.1 (hpos ω hE.1).1) _ hx1 hx2 hE.2)
  have hret0 : ∀ ω, (lowOf ω).retOff (fun _ => false) = 0 := fun ω => by
    simp [lowOf, mixedQLowOf]
  -- the bad mass
  have hbadE : ∑ ω, (if E ω then 0 else m ω) ≤ SB / Q := by
    have hle : ∀ ω, (if E ω then 0 else m ω) ≤
        m ω * (if (ω.1, (hist ω.1).x ω.2.1) ∈ bad then (1 : ℝ) else 0) := by
      intro ω
      by_cases hE : E ω
      · rw [if_pos hE]; exact mul_nonneg (hm0 ω) (by split_ifs <;> norm_num)
      · rw [if_neg hE]
        by_cases hb' : (ω.1, (hist ω.1).x ω.2.1) ∈ bad
        · rw [if_pos hb', mul_one]
        · have h0 : ¬ 0 < m ω := fun h => hE ⟨h, hb'⟩
          have : m ω = 0 := le_antisymm (not_lt.1 h0) (hm0 ω)
          rw [this, zero_mul]
    refine (Finset.sum_le_sum fun ω _ => hle ω).trans ?_
    have heq : ∑ ω : mixedQΩ data B hist,
        m ω * (if (ω.1, (hist ω.1).x ω.2.1) ∈ bad then (1 : ℝ) else 0) =
        ∑ ι, (if sel ι then data.mass ι else 0) *
          (hist ι).mean (fun b _ => if (ι, (hist ι).x b) ∈ bad then (1 : ℝ) else 0) :=
      mixedQΩmass_sum_eq data B hist sel
        (fun ι b _ => if (ι, (hist ι).x b) ∈ bad then (1 : ℝ) else 0)
    rw [heq]
    have hbad' : ∑ ι, data.mass ι * cupRealMean ⌊N ^ 2⌋₊
        (fun x => if (ι, x) ∈ bad then (1 : ℝ) else 0) ≤ SB * (Q : ℝ)⁻¹ := hbad
    refine le_trans (Finset.sum_le_sum fun ι _ => ?_) (hbad'.trans (le_of_eq (div_eq_mul_inv _ _).symm))
    rw [CUpHistory.cloc_mean_base]
    by_cases hs : sel ι
    · rw [if_pos hs, h1 ι hs (fun y => if (ι, y) ∈ bad then (1 : ℝ) else 0)]
    · rw [if_neg hs, zero_mul]
      exact mul_nonneg (data.mass_nonneg ι)
        (mixedQ_cupRealMean_nonneg _ fun y => by split_ifs <;> norm_num)
  -- the offset marginals of the retained copies
  have hmarg : ∀ j, j ≠ (fun _ => false) → ∀ d : ℕ,
      ∑ ω, (if E ω ∧ windowReadout Q ((lowOf ω).retOff j) = d then m ω else 0) ≤
        MB * (3 + CU) / Q := by
    intro σ hσ d
    have hσ' : ∃ k, σ k = true := by
      by_contra hc'
      push Not at hc'
      exact hσ (funext fun k => by simpa using hc' k)
    set g : ∀ ι, (hist ι).Base → List (Fin (B ι) × Fin (B ι)) → ℝ := fun ι b l =>
      if windowReadout Q ((((data.datum ι).P sh.g₀ 0).eval ((hist ι).point b l σ : ℝ) -
        ((data.datum ι).P sh.g₀ 0).eval ((hist ι).X b : ℝ)) /
          (mixedQTstar sh.q sh.s ε N : ℝ)) = d then 1 else 0 with hg
    have hle1 : ∀ ω, (if E ω ∧ windowReadout Q ((lowOf ω).retOff σ) = d then m ω else 0) ≤
        m ω * g ω.1 ω.2.1 (List.ofFn ω.2.2) := by
      intro ω
      have hro : (lowOf ω).retOff σ = (((data.datum ω.1).P sh.g₀ 0).eval
          ((hist ω.1).point ω.2.1 (List.ofFn ω.2.2) σ : ℝ) -
          ((data.datum ω.1).P sh.g₀ 0).eval ((hist ω.1).X ω.2.1 : ℝ)) /
            (mixedQTstar sh.q sh.s ε N : ℝ) := by
        simp only [lowOf, zOf, mixedQLowOf, CUpHistory.cloc_point_zero]
      rw [hro]
      simp only [hg]
      by_cases hr : windowReadout Q ((((data.datum ω.1).P sh.g₀ 0).eval
          ((hist ω.1).point ω.2.1 (List.ofFn ω.2.2) σ : ℝ) -
          ((data.datum ω.1).P sh.g₀ 0).eval ((hist ω.1).X ω.2.1 : ℝ)) /
            (mixedQTstar sh.q sh.s ε N : ℝ)) = d
      · rw [if_pos hr, mul_one]
        split_ifs
        · exact le_rfl
        · exact hm0 ω
      · rw [if_neg hr, mul_zero, if_neg (fun h => hr h.2)]
    refine (Finset.sum_le_sum fun ω _ => hle1 ω).trans ?_
    rw [mixedQΩmass_sum_eq data B hist sel g]
    have hmean : ∀ ι, sel ι → (hist ι).mean (g ι) ≤ (3 + CU) / Q := by
      intro ι hs
      rw [CUpHistory.cloc_mean_eq_sum]
      have hinner : ∀ b, ∑ s, (hist ι).base.weight b * clocSeqW A ((hist ι).law b) s *
          g ι b (List.ofFn s) ≤ (hist ι).base.weight b * ((3 + CU) / Q) := by
        intro b
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        by_cases hb0 : (hist ι).base.weight b = 0
        · rw [hb0, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ?_ ((hist ι).base.nonneg b)
        have hW0 : ∀ s, 0 ≤ clocSeqW A ((hist ι).law b) s := clocSeqW_nonneg _ _
        have hWs : ∑ s, clocSeqW A ((hist ι).law b) s = 1 := clocSeqW_sum _ _
        have hL : 0 < Q ^ 6 := by positivity
        have harc := mixedQ_arc_mass (clocSeqW A ((hist ι).law b)) hW0
          (fun s => (((data.datum ι).P sh.g₀ 0).eval ((hist ι).point b (List.ofFn s) σ : ℝ) -
            ((data.datum ι).P sh.g₀ 0).eval ((hist ι).X b : ℝ)) /
              (mixedQTstar sh.q sh.s ε N : ℝ)) (Q := Q) (L := Q ^ 6) (by omega) hL
          (δ := CU * (Q : ℝ) ^ (-20 : ℝ)) (mul_nonneg hCU (Real.rpow_nonneg hQ0.le _))
          (fun n hn hnL => by
            rw [hWs, mul_one]
            have hnQ : |(n : ℝ)| ≤ (Q : ℝ) ^ 6 := by
              have : |n| ≤ ((Q ^ 6 : ℕ) : ℤ) := hnL.le
              rw [← Int.cast_abs]
              exact_mod_cast this
            exact mixedQ_vertex_char sh.s_pos (hist ι) (Q : ℝ) CU
              (mixedQTstar sh.q sh.s ε N : ℝ) ((data.datum ι).lead sh.g₀) (h6 ι hs)
              ((data.datum ι).P sh.g₀ 0) ((data.datum ι).P sh.g₀ 0)
              ((data.datum ι).degree_eq _ _) ((data.datum ι).lead_eq _ _) b hb0 σ hσ' n hn hnQ)
          d
        rw [hWs, one_mul] at harc
        have hc' := mixedQ_arc_const hQr hCU
        push_cast at harc
        refine le_trans (le_of_eq ?_) (harc.trans hc')
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [hg]
        split_ifs <;> simp
      refine (Finset.sum_le_sum fun b _ => hinner b).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, (hist ι).base.total, one_mul]
    have hMQ : 0 ≤ (3 + CU) / Q := by positivity
    calc ∑ ι, (if sel ι then data.mass ι else 0) * (hist ι).mean (g ι)
        ≤ ∑ ι, (if sel ι then data.mass ι else 0) * ((3 + CU) / Q) := by
          refine Finset.sum_le_sum fun ι _ => ?_
          by_cases hs : sel ι
          · rw [if_pos hs]; exact mul_le_mul_of_nonneg_left (hmean ι hs) (data.mass_nonneg ι)
          · rw [if_neg hs, zero_mul, zero_mul]
      _ ≤ MB * ((3 + CU) / Q) := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right (le_trans (Finset.sum_le_sum fun ι _ => ?_) hmass) hMQ
          split_ifs
          · exact le_rfl
          · exact data.mass_nonneg ι
      _ = MB * (3 + CU) / Q := by ring
  -- the lower contraction
  have hcon := hb ((Fin A → Bool) × ↥(mixedQDisc sh ε N)) (Fin A → Bool)
    (mixedQ_card_disc sh hε hok hA) (by rw [mixedQ_card_bool]; positivity)
    (by rw [mixedQ_card_bool]; exact Nat.pow_le_pow_right (by norm_num) hA)
    (mixedQΩ data B hist) m hm0 hmsum E Q (Q ^ 100) T ⌊ε * Real.logb (sh.q : ℝ) N⌋₊ hQ4 rfl
    (by rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; exact le_rfl)
    (mixedQ_T_lengths hQ1 hAQ).1 (mixedQ_T_lengths hQ1 hAQ).2
    (mixedQRetW sh α) (fun j => by simp [mixedQRetW]) (fun _ => false) (mixedQDiscW sh ε N α) lowOf
    htestE hret0 hbadE hmarg
  -- the pointwise comparison
  set err : ℝ := ((2 ^ A * sh.ng : ℕ) : ℝ) * (2 * N ^ (-mixedAstar sh.s)) with herr
  have hptw : ∀ ω, m ω * cupLowerMean T (data.datum ω.1).step (data.datum ω.1).P
      (mixedQLower sh ε N α G) (zOf ω) ≤
      m ω * (mixedQLowQuantity sh.q Q T (mixedQRetW sh α) (mixedQDiscW sh ε N α) (lowOf ω) +
        err) := by
    intro ω
    rcases (hm0 ω).lt_or_eq with hmp | hmz
    · refine mul_le_mul_of_nonneg_left ?_ (hm0 ω)
      obtain ⟨hs', hw, hw0⟩ := hpos ω hmp
      obtain ⟨hx1, hx2⟩ := hxr ω hmp
      have hmass' := hsel ω.1 hs'
      have hz := (hist ω.1).cloc_of_almostSurely (h4 ω.1 hs') ω.2.1 ω.2.2 hw
      exact mixedQ_lowerMean_le sh ε N α hN0 (data.datum ω.1) (zOf ω) ((hist ω.1).x ω.2.1) G hG
        hstar1 hstarH (hzeck ω.1 hmass') (hcongr ω.1 hmass' _ hx1 hx2) hz
        (fun σ => mixedQ_point_modEq (hist ω.1) ω.2.1 _ σ _ (h3 ω.1 hs' ω.2.1 hw0).1
          (h3 ω.1 hs' ω.2.1 hw0).2)
    · rw [← hmz, zero_mul, zero_mul]
  have hsumeq : ∑ ι, (if sel ι then data.mass ι else 0) * (hist ι).mean (fun b pairs =>
      cupLowerMean T (data.datum ι).step (data.datum ι).P
        (mixedQLower sh ε N α G) ((hist ι).point b pairs)) =
      ∑ ω, m ω * cupLowerMean T (data.datum ω.1).step (data.datum ω.1).P
        (mixedQLower sh ε N α G) (zOf ω) :=
    (mixedQΩmass_sum_eq data B hist sel (fun ι b pairs => cupLowerMean T (data.datum ι).step
      (data.datum ι).P (mixedQLower sh ε N α G) ((hist ι).point b pairs))).symm
  rw [hsumeq]
  refine (Finset.sum_le_sum fun ω _ => hptw ω).trans ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have herr0 : 0 ≤ err := by positivity
  refine add_le_add (hcon.trans ?_) (mul_le_mul_of_nonneg_right hmsum herr0)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQr ?_) hK.le
  have hΓ := mixedQ_carryDefect_ge sh α A
  nlinarith

end GelfondSarnak.LocalLaws
