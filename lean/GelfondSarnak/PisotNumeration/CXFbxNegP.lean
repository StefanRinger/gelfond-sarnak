import GelfondSarnak.PisotNumeration.CXFbxNegC

/-!
# The flat centred path expansion of the negative difference

Paper, proof of Theorem `c:full-automata`, the second term of (c:full-centred), with the
negative retained window `R` (c:negative-window): half the negative difference
`T ↦ tab_v(T) − T̄_−[tab_v](T)` at a positive transformation `T` is the sum over the negative
centred paths (`CXFbxNCPath`: deep triple, triples after the windows `J_- > r > R`, the exit
triple of `R`, the triples after the windows `R > r ≥ A₁`, the triple after the central band) of
the deep indicator, the window indicators, the centred entry on `R`, the central indicator and the
terminal row `cxfbxNTerm` (`cxfbx_neg_centred_paths`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} {Q : Type} [Fintype Q] [DecidableEq Q]

variable (Q) in
/-- The negative centred paths. -/
abbrev CXFbxNCPath (hfin : (caps β).Finite) (n₁ n₂ : ℕ) : Type :=
  (cfcmpTriples (Q := Q) hfin) × (Fin n₁ → (cfcmpTriples (Q := Q) hfin)) ×
    (cfcmpTriples (Q := Q) hfin) × (Fin n₂ → (cfcmpTriples (Q := Q) hfin)) ×
      (cfcmpTriples (Q := Q) hfin)

/-- The triple sequence of a negative centred path: the deep part above `R`, the part from the
exit triple at `R` down to `A₁`. -/
def cxfbxNCTr {hfin : (caps β).Finite} {n₁ n₂ : ℕ} (Jm R : ℕ) (p : CXFbxNCPath Q hfin n₁ n₂) :
    ℕ → CMatTriple Q := fun r =>
  if R < r then cxfbxNSeq Jm (p.1 : CMatTriple Q) (fun i => (p.2.1 i : CMatTriple Q)) r
  else cxfbxNSeq R (p.2.2.1 : CMatTriple Q) (fun i => (p.2.2.2.1 i : CMatTriple Q)) r

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper: proof of c:full-automata ("expand paths over triples at the window cuts"), the
second term: half the negative difference is the sum over the negative centred paths. -/
theorem cxfbx_neg_centred_paths [Fact (IsIntegral ℤ β)] (hP : IsPisot β)
    (FrN : PisotFrame (lowFirst M) β) (hfin : (caps β).Finite) (rad : S → S) (o : S → ℝ → ℂ)
    (v : ℕ) (T : S → S) (A₁ R Jm W : ℕ) (hAR : A₁ ≤ R) (hRJ : R < Jm)
    (hJ : Jm * W ≤ ccharEntryIndex β (v : ℝ)) :
    (1 / 2 : ℂ) * cxfcmNDiff FrN rad o v T =
      ∑ p : CXFbxNCPath (S → S) hfin (Jm - (R + 1)) (R - A₁),
        (if cfcmpStart (lowFirst M)
            (cxfcmNegLFAt β v (Jm * W) (ccharEntryIndex β (v : ℝ) - Jm * W)) id =
          (p.1 : CMatTriple (S → S)) then (1 : ℂ) else 0) *
        (∏ r ∈ Ico (R + 1) Jm,
          cxfbxNInd (lowFirst M) (cxfbxNCTr Jm R p) r (cxfcmNegLFAt β v (r * W) W)) *
        (cmatEntryVal FrN ⟨cxfbxNCTr Jm R p (R + 1), cxfbxNCTr Jm R p R, true⟩
          (cxfcmNegLFAt β v (R * W) W) : ℂ) *
        (∏ r ∈ Ico A₁ R,
          cxfbxNInd (lowFirst M) (cxfbxNCTr Jm R p) r (cxfcmNegLFAt β v (r * W) W)) *
        (if cfcmpStep (lowFirst M) (cxfbxNCTr Jm R p A₁) (cxfcmNegLFAt β v 0 (A₁ * W)) =
          (p.2.2.2.2 : CMatTriple (S → S)) then (1 : ℂ) else 0) *
        cxfbxNTerm FrN rad o T (ccharEntryState β (v : ℝ))
          (CMatMinImage FrN (cxfbxNCTr Jm R p R).U) (p.2.2.2.2 : CMatTriple (S → S)) := by
  classical
  set wd := cxfcmNegLFAt β v (Jm * W) (ccharEntryIndex β (v : ℝ) - Jm * W) with hwd
  set wb := cxfcmNegLFAt β v 0 (A₁ * W) with hwb
  set wR := cxfcmNegLFAt β v (R * W) W with hwR
  set G : ℕ → List (Dig β) := fun r => cxfcmNegLFAt β v (r * W) W with hGd
  have hsplit : cxfcmNegLF β v = (wd ++ (List.ofFn fun i : Fin (Jm - (R + 1)) =>
      G (Jm - 1 - i)).flatten) ++ wR ++
        (List.ofFn (fun i : Fin (R - A₁) => G (R - 1 - i)) ++ [wb]).flatten := by
    rw [cxfcm_negLF_split β v (A := R + 1) (J := Jm) (W := W) (by omega) hJ, cfcmS_range_map]
    have h1 : cxfcmNegLFAt β v 0 ((R + 1) * W) = wR ++ cxfcmNegLFAt β v 0 (R * W) := by
      rw [show (R + 1) * W = W + R * W by ring, cxfcm_negLFAt_add, zero_add]
    have h2 : cxfcmNegLFAt β v 0 (R * W) =
        (List.ofFn fun i : Fin (R - A₁) => G (R - 1 - i)).flatten ++ wb := by
      rw [show R * W = (R - A₁) * W + A₁ * W by rw [← Nat.add_mul, Nat.sub_add_cancel hAR],
        cxfcm_negLFAt_add, zero_add, cxfcm_negLFAt_windows β v A₁ W (R - A₁), cfcmS_range_map]
      congr 3
      funext i
      rw [hGd]
      simp only
      rw [show A₁ + (R - A₁) - 1 - (i : ℕ) = R - 1 - i by omega]
    rw [h1, h2]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc]
    rfl
  rw [cxfbx_nDiff_half hP FrN hfin rad o v T _ hsplit, cxfbx_start_append]
  set Φ : CMatTriple (S → S) → CMatTriple (S → S) → ℂ := fun t' =>
    cxfbxNTerm FrN rad o T (ccharEntryState β (v : ℝ)) (CMatMinImage FrN t'.U) with hΦ
  set H : CMatTriple (S → S) → ℂ := fun t => ∑ t' ∈ cfcmpTriples (Q := S → S) hfin,
    (cmatEntryVal FrN ⟨t, t', true⟩ wR : ℂ) * cfcmpPathSum (lowFirst M) hfin
      (List.ofFn (fun i : Fin (R - A₁) => G (R - 1 - i)) ++ [wb]) (Φ t') t' with hH
  have hst := cfcmp_start_mem (Nm := lowFirst M) hfin wd id
  change H _ = _
  rw [← cfcmp_pathSum_eq (Nm := lowFirst M) hfin
      (List.ofFn fun i : Fin (Jm - (R + 1)) => G (Jm - 1 - i)) H hst,
    cfcmp_pathSum_flat hfin, cfcmS_insert_flat _ _ hst]
  simp only [hH, cxfbx_pathSum_append, cfcmp_pathSum_flat hfin]
  simp only [cfcmpPathSum, ← Finset.sum_coe_sort (cfcmpTriples (Q := S → S) hfin),
    Finset.mul_sum]
  conv_rhs => simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun td _ => Finset.sum_congr rfl fun πh _ =>
    Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun πl _ =>
      Finset.sum_congr rfl fun tc _ => ?_
  set p : CXFbxNCPath (S → S) hfin (Jm - (R + 1)) (R - A₁) := (td, πh, t', πl, tc) with hp
  have hhi := cxfbx_nChain_eq (Nm := lowFirst M) (R + 1) Jm (by omega) (td : CMatTriple (S → S))
    (fun i => (πh i : CMatTriple (S → S))) G
  have hlo := cxfbx_nChain_eq (Nm := lowFirst M) A₁ R hAR (t' : CMatTriple (S → S))
    (fun i => (πl i : CMatTriple (S → S))) G
  have hlh := cxfbx_nLast_eq (R + 1) Jm (by omega) (td : CMatTriple (S → S))
    (fun i => (πh i : CMatTriple (S → S)))
  have hll := cxfbx_nLast_eq A₁ R hAR (t' : CMatTriple (S → S))
    (fun i => (πl i : CMatTriple (S → S)))
  have hP1 : ∏ r ∈ Ico (R + 1) Jm, cxfbxNInd (lowFirst M)
      (cxfbxNSeq Jm (td : CMatTriple (S → S)) fun i => (πh i : CMatTriple (S → S))) r (G r) =
      ∏ r ∈ Ico (R + 1) Jm, cxfbxNInd (lowFirst M) (cxfbxNCTr Jm R p) r (G r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    have h1 : R < r + 1 := by omega
    have h2 : R < r := by omega
    simp only [cxfbxNInd, cxfbxNCTr, hp, h1, h2, ite_true]
  have hP2 : ∏ r ∈ Ico A₁ R, cxfbxNInd (lowFirst M)
      (cxfbxNSeq R (t' : CMatTriple (S → S)) fun i => (πl i : CMatTriple (S → S))) r (G r) =
      ∏ r ∈ Ico A₁ R, cxfbxNInd (lowFirst M) (cxfbxNCTr Jm R p) r (G r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    have h1 : ¬ R < r + 1 := by omega
    have h2 : ¬ R < r := by omega
    simp only [cxfbxNInd, cxfbxNCTr, hp, h1, h2, ite_false]
  have hR1 : cxfbxNCTr Jm R p (R + 1) =
      cxfbxNSeq Jm (td : CMatTriple (S → S)) (fun i => (πh i : CMatTriple (S → S))) (R + 1) := by
    simp only [cxfbxNCTr, hp, show R < R + 1 by omega, ite_true]
  have hR : cxfbxNCTr Jm R p R = (t' : CMatTriple (S → S)) := by
    simp only [cxfbxNCTr, hp, lt_irrefl, ite_false]
    exact cxfbx_nSeq_top R _ _
  have hA : cxfbxNCTr Jm R p A₁ =
      cxfbxNSeq R (t' : CMatTriple (S → S)) (fun i => (πl i : CMatTriple (S → S))) A₁ := by
    simp only [cxfbxNCTr, hp, show ¬ R < A₁ by omega, ite_false]
  rw [hhi, hlo, hlh, hll, hP1, hP2, ← hR1, ← hA, hR]
  simp only [hΦ, hGd]
  ring

end GelfondSarnak.PisotNumeration
