import GelfondSarnak.PisotNumeration.CXFscSound

/-!
# Soundness of the guessing machine (`c:full-shift-coding`)

Paper, proof of Lemma `c:full-shift-coding`: "Expanding the recurrence gives exactly that
identity." and "The paired relation, including the actual top and first entry, is regular and
has unique output by greedy uniqueness."

* `cxfsc_sound_run`: every state reached on the padded word of `v` satisfies `cxfscInvN`;
* `cxfsc_sound_out`: every accepting state outputs the reading of the complete word of
  `y = v + j` and its entry state `C(y)`: the bottom test gives `val(g) + ρ = yβ^N`, the legal
  tails make `g` the greedy word of `y` (`cxfsc_greedy_read`), the guessed entry is the first
  periodic remainder, and the skipping reading of the padded word is the reading of the
  complete word.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} {B : ℝ} {S : Type} (j : ℕ) (δ : CXFscLetter β → S → S) (s₀ : S)

/-- Every state reached on the padded word of `v` satisfies the soundness invariant. -/
theorem cxfsc_sound_run (hβ : 1 < β) (v L N : ℕ) :
    ∀ q ∈ cxfscRunSet (cxfscRel B j δ s₀)
        (cxfscLett β (cxfscDigs β (v : ℝ) L L) ++ none :: cxfscLett β (cxfscDigs β (v : ℝ) 0 N))
        (cxfscInit β B S),
      cxfscInvN j δ s₀ v L N q := by
  rw [cxfsc_lett_digs, cxfsc_lett_digs, cxfsc_runSet_append, cxfsc_runSet_cons]
  refine cxfsc_runSet_inv _ _ (cxfscInvN j δ s₀ v L) N _ ?_
    (fun k _ q q' hq hR => cxfsc_invN_step j δ s₀ hβ v L k hq hR)
  rintro q' ⟨q, hq, hR⟩
  refine cxfsc_invN_radix j δ s₀ hβ v L ?_ hR
  refine cxfsc_runSet_inv _ _ (cxfscInvP δ s₀ v L) L _ ?_
    (fun k _ q q' hq hR => cxfsc_invP_step j δ s₀ hβ v L k hq hR) q hq
  rintro q ⟨hz, ha, hrad, hent⟩
  refine ⟨hrad, hent, [], rfl, ?_, ha, fun x _ h1 _ => cxfsc_legalTail_nil h1⟩
  rw [hz]
  simp [cxfscDigs]

theorem cxfsc_vals_append (g h : List (Fin (⌊β⌋₊ + 1))) :
    cxfscVals (g ++ h) = cxfscVals g ++ cxfscVals h := List.map_append

theorem cxfsc_vals_length (g : List (Fin (⌊β⌋₊ + 1))) : (cxfscVals g).length = g.length :=
  List.length_map _

theorem cxfsc_map_digitLetter (g : List (Fin (⌊β⌋₊ + 1))) :
    (cxfscVals g).map (digitLetter ⌊β⌋₊) = g := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id g]
  apply List.map_congr_left
  intro f _
  exact cxfsc_digitLetter_val f

theorem cxfsc_map_some (g : List (Fin (⌊β⌋₊ + 1))) :
    g.map some = cxfscLett β (cxfscVals g) := by
  unfold cxfscLett
  conv_lhs => rw [← cxfsc_map_digitLetter g]
  rw [List.map_map]
  rfl

/-- Paper: c:full-shift-coding ("unique output by greedy uniqueness"): every accepting state
reached on the padded word of `v` outputs the reading of the complete word of `y = v + j` and
the entry state `C(y)`. -/
theorem cxfsc_sound_out (hβ : 1 < β) (v L N D' : ℕ) (hL : topPlace β (v : ℝ) ≤ L)
    (hN : N = ccharEntryIndex β (v : ℝ) + D') {q : CXFscQ β B S}
    (hq : cxfscInvN j δ s₀ v L N q) (hacc : cxfscAccept D' (ccharEntryState β (v : ℝ)) q) :
    cxfscOut s₀ q = (cxfscRead δ s₀ .highFirst (cxfscWord β (v + j)),
      ccharEntryState β ((v + j : ℕ) : ℝ)) := by
  have hb : 0 < β := by linarith
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  set y : ℕ := v + j with hy
  have hY : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  obtain ⟨s, ρ, hent, hzacc⟩ := hacc
  obtain ⟨-, gp, gn, hlp, hln, hz, hcase⟩ := hq
  rcases hcase with ⟨hent0, -⟩ | ⟨s₁, ρ₁, hent₁, g₁, g₂, hgn, ha, hleg, htail, hnp⟩
  · rw [hent] at hent0; exact absurd hent0 (by simp)
  rw [hent] at hent₁
  simp only [Option.some.injEq, Prod.mk.injEq] at hent₁
  obtain ⟨rfl, rfl⟩ := hent₁
  have hρ := cxfsc_ESet_mem01 hβ ρ.2
  -- the remainder of `v` at the bottom
  have hrv : (betaMap β)^[D'] (ccharEntryState β (v : ℝ)) = cqRem β (v : ℝ) (-(N : ℤ)) := by
    rw [cqRem_neg_eq hβ hx, hN, cxfsc_remNeg_add]; rfl
  -- the value identity for `v`
  have hvH := cxfsc_horner_digs hβ hx (L : ℤ) (L + N)
  rw [cxfsc_digs_add, sub_self, cxfsc_horner_append, cxfsc_digs_length,
    show (L : ℤ) - ((L + N : ℕ) : ℤ) = -(N : ℤ) by push_cast; ring,
    cqRem_high (show (topPlace β (v : ℝ) : ℤ) ≤ (L : ℤ) by exact_mod_cast hL)] at hvH
  set G := cxfscVals (gp ++ gn) with hG
  have hGlen : G.length = L + N := by simp [hG, hlp, hln]
  have hGH : hornerR β G = hornerR β (cxfscVals gp) * β ^ N + hornerR β (cxfscVals gn) := by
    rw [hG, cxfsc_vals_append, cxfsc_horner_append, cxfsc_vals_length, hln]
  have hpL : (β : ℝ) ^ (L : ℤ) = β ^ L := zpow_natCast β L
  have hval : hornerR β G + ρ = (y : ℝ) * β ^ N := by
    rw [hrv] at hzacc
    rw [hzacc] at hz
    rw [hpL, pow_add] at hvH
    have hpL0 : (β ^ L : ℝ) ≠ 0 := (pow_pos hb L).ne'
    have e1 : (v : ℝ) / β ^ L * (β ^ L * β ^ N) = v * β ^ N := by field_simp
    rw [e1] at hvH
    rw [hGH, hy]
    push_cast
    linarith
  -- the top place of `y`
  have hyL : topPlace β (y : ℝ) ≤ L := by
    have h0 := hleg 0 (by simp)
    rw [List.drop_zero, Nat.sub_zero, hGlen, hval, pow_add] at h0
    refine Nat.sInf_le ?_
    show (y : ℝ) < β ^ L
    exact lt_of_mul_lt_mul_right h0 (pow_pos hb N).le
  have htop : cqRem β (y : ℝ) (L : ℤ) * β ^ G.length = hornerR β G + ρ := by
    rw [cqRem_high (show (topPlace β (y : ℝ) : ℤ) ≤ (L : ℤ) by exact_mod_cast hyL), hpL, hGlen,
      hval, pow_add]
    field_simp
  obtain ⟨hdig, hrem⟩ := cxfsc_greedy_read hβ hY G (L : ℤ) hρ.1 hleg htop
  rw [hGlen, cxfsc_digs_add, sub_self, hG, cxfsc_vals_append] at hdig
  obtain ⟨hdp, hdn⟩ := List.append_inj hdig (by simp [cxfsc_digs_length, hlp])
  have hN12 : N = g₁.length + g₂.length := by rw [← hln, hgn, List.length_append]
  rw [hgn, cxfsc_vals_append, hN12, cxfsc_digs_add] at hdn
  obtain ⟨hd1, -⟩ := List.append_inj hdn (by simp [cxfsc_digs_length])
  -- the remainder of `y` at the guessed entry
  have hrem1 := hrem (L + g₁.length) (by rw [hGlen, hN12]; omega)
  have hdrop : G.drop (L + g₁.length) = cxfscVals g₂ := by
    rw [hG, hgn, ← List.append_assoc, cxfsc_vals_append]
    exact List.drop_left' (by rw [cxfsc_vals_append, List.length_append, cxfsc_vals_length,
      cxfsc_vals_length, hlp])
  rw [hdrop, htail, hGlen, hN12, show L + (g₁.length + g₂.length) - (L + g₁.length) =
    g₂.length by omega, show (L : ℤ) - ((L + g₁.length : ℕ) : ℤ) = -(g₁.length : ℤ) by
      push_cast; ring] at hrem1
  have hs : ccharRemNeg β (y : ℝ) g₁.length = s := by
    rw [← cqRem_neg_eq hβ hY]
    exact mul_right_cancel₀ (pow_pos hb _).ne' hrem1
  -- the guessed entry is the first periodic remainder
  have hJ : ccharEntryIndex β (y : ℝ) = g₁.length := by
    have hmem : g₁.length ∈ {k : ℕ | ∃ p : ℕ, 0 < p ∧
        (betaMap β)^[p] (ccharRemNeg β (y : ℝ) k) = ccharRemNeg β (y : ℝ) k} := by
      show CXFscPer β _
      rw [hs]; exact cxfsc_ESet_per s.2
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun k hk => ?_)
    by_contra hlt
    push Not at hlt
    obtain ⟨g₁', f, rfl⟩ : ∃ g₁' f, g₁ = g₁' ++ [f] := by
      rcases List.eq_nil_or_concat g₁ with h | ⟨g₁', f, h⟩
      · rw [h] at hlt; simp at hlt
      · exact ⟨g₁', f, by rw [h, List.concat_eq_append]⟩
    set m := g₁'.length
    have hlen1 : (g₁' ++ [f]).length = m + 1 := by simp [m]
    rw [hlen1, cxfsc_digs_succ, cxfsc_vals_snoc] at hd1
    have hf : cqDig β (y : ℝ) (0 - 1 - (m : ℤ)) = f := by
      have := (List.append_inj' hd1 rfl).2
      simpa using this
    have hpred : ccharRemNeg β (y : ℝ) m = ((f : ℕ) + (s : ℝ)) / β := by
      have h := cqRem_succ hβ hY (0 - 1 - (m : ℤ))
      rw [hf, show (0 : ℤ) - 1 - (m : ℤ) + 1 = -(m : ℤ) by ring, cqRem_neg_eq hβ hY,
        show (0 : ℤ) - 1 - (m : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
        cqRem_neg_eq hβ hY, ← hlen1, hs] at h
      field_simp
      linarith
    have hper : CXFscPer β (ccharRemNeg β (y : ℝ) m) := by
      have h := cxfsc_per_iterate (x := ccharRemNeg β (y : ℝ) k) hk (m - k)
      rwa [← cxfsc_remNeg_add, Nat.add_sub_cancel' (by rw [hlen1] at hlt; omega)] at h
    rw [hpred] at hper
    exact hnp g₁' f rfl hper
  have hC : ccharEntryState β (y : ℝ) = s := by
    unfold ccharEntryState; rw [hJ, hs]
  -- the reading of `y`
  have hread : q.a = some (cxfscRead δ s₀ .highFirst (cxfscWord β y)) := by
    rw [ha, cxfsc_map_some gp, cxfsc_map_some g₁, ← hdp, ← hd1, ← hJ]
    have := cxfsc_skipRun_word hβ δ s₀ y (L - topPlace β (y : ℝ))
    rwa [Nat.add_sub_cancel' hyL] at this
  unfold cxfscOut
  rw [hread, hent, hC]
  rfl

end GelfondSarnak.PisotNumeration
