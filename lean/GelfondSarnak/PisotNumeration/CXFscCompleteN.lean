import GelfondSarnak.PisotNumeration.CXFscComplete

/-!
# Completeness below the radix (`c:full-shift-coding`)

Paper, proof of Lemma `c:full-shift-coding`: "For positive entry depth, the predecessor
`(e_{−j(v+j)} + C(v+j))/β` must be nonperiodic [...] At depth zero require only that `r_0` is the
specified periodic state, with no condition above the radix." and "Insert the bounded padding
through finite initial and terminal transitions."

* `cxfsc_true_radix`: the radix step of the true run (entry at depth zero when `j(y) = 0`);
* `cxfsc_true_stepN`: the negative steps (ordinary, the first entry, and the forced periodic
  digits after it);
* `cxfsc_complete_run`, `cxfsc_complete_accept`: the true run on the padded word of `v` ends in
  an accepting state once the continuation reaches below the entry of `y`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} (j : ℕ) (δ : CXFscLetter β → S → S) (s₀ : S)

theorem cxfsc_true_radix (hP : IsPisot β) (hd : 2 ≤ dimP β) (v L : ℕ)
    (q : CXFscQ β (cxfscBnd β j) S) (hq : cxfscTP j v L L q) :
    ∃ q', cxfscRel (cxfscBnd β j) j δ s₀ none q q' ∧ cxfscTN j v 0 q' := by
  have hβ : 1 < β := hP.2.1
  have hρ := csep_rho_lt_one hP hd
  obtain ⟨hrad, hent, hz, hconj, hκ⟩ := hq
  set y : ℕ := v + j
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hY : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  rw [sub_self, Nat.sub_self, pow_zero, div_one] at hz
  rw [sub_self] at hκ
  set z' : Fld β := (q.z : Fld β) + (j : Fld β) with hz'def
  have hz'r : (z' : ℝ) = cqRem β (y : ℝ) 0 - cqRem β (v : ℝ) 0 := by
    rw [hz'def]; push_cast; rw [hz]; ring
  have hconj' : ∀ ψ : Emb β, ψ ≠ realEmb β → ‖ψ z'‖ ≤ (⌊β⌋₊ + j) / (1 - csampRho β) := by
    intro ψ hψ
    rw [hz'def, map_add, map_natCast]
    have h1 := hconj ψ hψ
    have h2 : (j : ℝ) ≤ j / (1 - csampRho β) :=
      le_div_self (Nat.cast_nonneg _) (by linarith [csep_rho_pos hP hd]) (by linarith [csep_rho_pos hP hd])
    have e : ((⌊β⌋₊ : ℝ) + j) / (1 - csampRho β) = ⌊β⌋₊ / (1 - csampRho β) + j / (1 - csampRho β) :=
      add_div _ _ _
    calc ‖ψ (q.z : Fld β) + (j : ℂ)‖ ≤ ‖ψ (q.z : Fld β)‖ + j := by
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_natCast]
      _ ≤ _ := by rw [e]; linarith
  have hmem : z' ∈ cxfscZSet β (cxfscBnd β j) := by
    refine cxfsc_zset_mem (q.z.2.1.add (isIntegral_natCast _)) ?_
      fun ψ hψ => (hconj' ψ hψ).trans (cxfsc_bnd_ge hP hd j).2.1
    rw [hz'r, abs_le]
    have h1 := cqRem_mem hβ hY 0
    have h2 := cqRem_mem hβ hx 0
    have := (cxfsc_bnd_ge hP hd j).1
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    constructor <;> linarith
  have hC0 : ccharEntryIndex β (y : ℝ) = 0 →
      ccharEntryState β (y : ℝ) = cqRem β (y : ℝ) 0 := by
    intro h0
    unfold ccharEntryState
    rw [h0, ← cqRem_neg_eq hβ hY]
    simp
  have hz'r0 : ((z' : Fld β) : ℝ) = cqRem β ((v + j : ℕ) : ℝ) (-((0 : ℕ) : ℤ)) -
      cqRem β (v : ℝ) (-((0 : ℕ) : ℤ)) := by
    rw [Nat.cast_zero, neg_zero]; exact hz'r
  by_cases hJ : ccharEntryIndex β (y : ℝ) = 0
  · have hm := cxfsc_entry_mem hP hd y
    set s : ↥(cxfscESet β) := ⟨_, hm⟩
    refine ⟨⟨⟨z', hmem⟩, q.κ, cxfscSkip δ s₀ none q.a, true, some (s, s)⟩,
      ⟨hent, hrad, rfl, rfl, rfl, rfl, Or.inr ⟨s, rfl, ?_⟩⟩, rfl, hz'r0, hconj',
        Or.inr ⟨le_of_eq hJ, s, s, rfl, rfl, ?_⟩⟩
    · rw [hκ]; show cxfscCell β (ccharEntryState β (y : ℝ)) = _; rw [hC0 hJ]
    · show ccharEntryState β (y : ℝ) = _; rw [hC0 hJ, Nat.cast_zero, neg_zero]
  · refine ⟨⟨⟨z', hmem⟩, q.κ, cxfscSkip δ s₀ none q.a, true, none⟩,
      ⟨hent, hrad, rfl, rfl, rfl, rfl, Or.inl rfl⟩, rfl, hz'r0, hconj',
        Or.inl ⟨Nat.pos_of_ne_zero hJ, rfl, ?_⟩⟩
    rw [hκ, Nat.cast_zero, neg_zero]

theorem cxfsc_true_stepN (hP : IsPisot β) (hd : 2 ≤ dimP β) (v k : ℕ)
    (q : CXFscQ β (cxfscBnd β j) S) (hq : cxfscTN j v k q) :
    ∃ q', cxfscRel (cxfscBnd β j) j δ s₀
      (some (digitLetter ⌊β⌋₊ (cqDig β (v : ℝ) (0 - 1 - (k : ℤ))))) q q' ∧
      cxfscTN j v (k + 1) q' := by
  have hβ : 1 < β := hP.2.1
  have hb : 0 < β := by linarith
  obtain ⟨hrad, hz, hconj, hcase⟩ := hq
  set y : ℕ := v + j
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hY : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  set l : ℤ := 0 - 1 - (k : ℤ) with hl
  have hl1 : l + 1 = -(k : ℤ) := by rw [hl]; ring
  have hlk : -((k + 1 : ℕ) : ℤ) = l := by rw [hl]; push_cast; ring
  have hdv := cqDig_le hβ hx l
  have hdy := cqDig_le hβ hY l
  set z' : Fld β := gen β * (q.z : Fld β) + (cqDig β (v : ℝ) l : Fld β) -
    (cqDig β (y : ℝ) l : Fld β) with hz'def
  have hsy := cqRem_succ hβ hY l
  have hsv := cqRem_succ hβ hx l
  rw [hl1] at hsy hsv
  have hz'r : (z' : ℝ) = cqRem β (y : ℝ) l - cqRem β (v : ℝ) l := by
    rw [hz'def, cxfsc_coe_step, hz]
    linarith
  have hconj' := cxfsc_zstep_conj hP hd hdv hdy hconj
    (cxfsc_geom_fix hP hd _ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
  have hmem : z' ∈ cxfscZSet β (cxfscBnd β j) := by
    refine cxfsc_zset_mem (((isIntegral_gen.mul q.z.2.1).add (isIntegral_natCast _)).sub
      (isIntegral_natCast _)) ?_ fun ψ hψ => (hconj' ψ hψ).trans (cxfsc_bnd_ge hP hd j).2.1
    rw [hz'r, abs_le]
    have h1 := cqRem_mem hβ hY l
    have h2 := cqRem_mem hβ hx l
    have := (cxfsc_bnd_ge hP hd j).1
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    constructor <;> linarith
  have hr := cqRem_mem hβ hY l
  have hyr := cqRem_mem hβ hY (-(k : ℤ))
  have hlt : (cqDig β (y : ℝ) l : ℝ) + cqRem β (y : ℝ) l < β := by
    have := mul_lt_mul_of_pos_left hyr.2 hb
    rw [mul_one] at this
    linarith
  have hpred : ((cqDig β (y : ℝ) l : ℝ) + cqRem β (y : ℝ) l) / β = cqRem β (y : ℝ) (-(k : ℤ)) := by
    field_simp; linarith
  have hzr : ((z' : Fld β) : ℝ) = cqRem β (y : ℝ) (-((k + 1 : ℕ) : ℤ)) -
      cqRem β (v : ℝ) (-((k + 1 : ℕ) : ℤ)) := by rw [hlk]; exact hz'r
  rcases hcase with ⟨hkJ, hent, hκ⟩ | ⟨hJk, s, ρ, hent, hs, hρ⟩
  · by_cases hk1 : k + 1 < ccharEntryIndex β (y : ℝ)
    · refine ⟨⟨⟨z', hmem⟩, cxfscCell β (cqRem β (y : ℝ) l),
        cxfscSkip δ s₀ (some (digitLetter ⌊β⌋₊ (cqDig β (y : ℝ) l))) q.a, true, none⟩,
        Or.inl ⟨hent, _, ?_, rfl, hrad.symm, Or.inl ⟨rfl, ?_, ?_⟩⟩, rfl, hzr, hconj',
          Or.inl ⟨hk1, rfl, by rw [hlk]⟩⟩
      · show z' = _
        rw [hz'def, cxfsc_letter_val hβ hx, cxfsc_letter_val hβ hY]
      · rw [cxfsc_letter_val hβ hY, ← cxfsc_cell_step hβ _ hr.1 hr.2, hκ, hpred]
      · rw [cxfsc_letter_val hβ hY, cxfsc_legal_iff hβ hdy hr.2]; exact hlt
    · have hJ : ccharEntryIndex β (y : ℝ) = k + 1 := by omega
      have hm := cxfsc_entry_mem hP hd y
      have hCs : ccharEntryState β (y : ℝ) = cqRem β (y : ℝ) l := by
        unfold ccharEntryState
        rw [hJ, ← cqRem_neg_eq hβ hY, hlk]
      set s : ↥(cxfscESet β) := ⟨_, hm⟩
      refine ⟨⟨⟨z', hmem⟩, q.κ,
        cxfscSkip δ s₀ (some (digitLetter ⌊β⌋₊ (cqDig β (y : ℝ) l))) q.a, true, some (s, s)⟩,
        Or.inl ⟨hent, _, ?_, rfl, hrad.symm, Or.inr ⟨hrad, s, rfl, ?_, ?_, ?_⟩⟩, rfl, hzr,
          hconj', Or.inr ⟨le_of_eq hJ, s, s, rfl, rfl, ?_⟩⟩
      · show z' = _
        rw [hz'def, cxfsc_letter_val hβ hx, cxfsc_letter_val hβ hY]
      · show cxfscPhi _ (cxfscCell β (ccharEntryState β (y : ℝ))) = _
        rw [cxfsc_letter_val hβ hY, hCs, ← cxfsc_cell_step hβ _ hr.1 hr.2, hκ, hpred]
      · show cxfscLegal _ (cxfscCell β (ccharEntryState β (y : ℝ)))
        rw [cxfsc_letter_val hβ hY, hCs, cxfsc_legal_iff hβ hdy hr.2]; exact hlt
      · show ¬ CXFscPer β (((digitLetter ⌊β⌋₊ (cqDig β (y : ℝ) l) : ℕ) +
          ccharEntryState β (y : ℝ)) / β)
        rw [cxfsc_letter_val hβ hY, hCs, hpred, cqRem_neg_eq hβ hY]
        exact cxfsc_not_per_lt hkJ
      · show ccharEntryState β (y : ℝ) = _
        rw [hCs, hlk]
  · have hfl : ⌊β * (ρ : ℝ)⌋₊ = cqDig β (y : ℝ) l := by
      rw [hρ]; unfold cqDig; rw [hl1]
    refine ⟨⟨⟨z', hmem⟩, q.κ, q.a, true, some (s, ⟨betaMap β ρ, cxfsc_ESet_map ρ.2⟩)⟩,
      Or.inr ⟨s, ρ, hent, ?_, rfl, hrad.symm, _, rfl, rfl⟩, rfl, hzr, hconj',
        Or.inr ⟨Nat.le_succ_of_le hJk, s, _, rfl, hs, ?_⟩⟩
    · show z' = _
      rw [hz'def, cxfsc_letter_val hβ hx, hfl]
    · show betaMap β ρ = _
      rw [hρ, hlk, cqRem_step hβ hY l, hl1]

/-- Paper: c:full-shift-coding (completeness): some run of the guessing machine on the padded
word of `v` reaches the true state below the radix. -/
theorem cxfsc_complete_run (hP : IsPisot β) (hd : 2 ≤ dimP β) (v L N : ℕ)
    (hL : topPlace β ((v + j : ℕ) : ℝ) ≤ L) (hLv : topPlace β (v : ℝ) ≤ L) :
    ∃ q ∈ cxfscRunSet (cxfscRel (cxfscBnd β j) j δ s₀)
        (cxfscLett β (cxfscDigs β (v : ℝ) L L) ++ none :: cxfscLett β (cxfscDigs β (v : ℝ) 0 N))
        (cxfscInit β (cxfscBnd β j) S),
      cxfscTN j v N q := by
  rw [cxfsc_lett_digs, cxfsc_lett_digs, cxfsc_runSet_append, cxfsc_runSet_cons]
  refine cxfsc_runSet_comp _ _ (cxfscTN j v) N _ ?_
    (fun k _ q hq => cxfsc_true_stepN j δ s₀ hP hd v k q hq)
  obtain ⟨q, hq, hTP⟩ := cxfsc_runSet_comp _ _ (cxfscTP j v L) L _
    (cxfsc_true_init j hP hd v L hL hLv)
    (fun k hk q hq => cxfsc_true_stepP j δ s₀ hP hd v L k hk q hq)
  obtain ⟨q', hR, hTN⟩ := cxfsc_true_radix j δ s₀ hP hd v L q hTP
  exact ⟨q', ⟨q, hq, hR⟩, hTN⟩

theorem cxfsc_complete_accept (hP : IsPisot β) (v N D' : ℕ)
    (hN : N = ccharEntryIndex β (v : ℝ) + D') (hJ : ccharEntryIndex β ((v + j : ℕ) : ℝ) ≤ N)
    {q : CXFscQ β (cxfscBnd β j) S} (hq : cxfscTN j v N q) :
    cxfscAccept D' (ccharEntryState β (v : ℝ)) q := by
  have hβ : 1 < β := hP.2.1
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  obtain ⟨-, hz, -, hcase⟩ := hq
  rcases hcase with ⟨hlt, -⟩ | ⟨-, s, ρ, hent, -, hρ⟩
  · omega
  refine ⟨s, ρ, hent, ?_⟩
  rw [hz, hρ]
  congr 1
  rw [cqRem_neg_eq hβ hx, hN, cxfsc_remNeg_add]
  rfl

end GelfondSarnak.PisotNumeration
