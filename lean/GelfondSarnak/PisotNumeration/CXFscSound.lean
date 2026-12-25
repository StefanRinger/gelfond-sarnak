import GelfondSarnak.PisotNumeration.CXFscNFA

/-!
# Soundness invariants of the guessing machine

Paper, proof of Lemma `c:full-shift-coding`: "Expanding the recurrence gives exactly that
identity." and "For exact backward legality [...] This tests each greedy step exactly."

Every state reached by the guessing machine on the padded word of `v` carries a guessed digit
list `g` (the digits of a candidate for `y = v + j`) such that

* the carry is the difference of the values read so far (`+ j` after the radix);
* the state of the reading is the skipping reading of the guessed letters;
* before the entry: every remainder in the current cell makes all tails of `g` legal; after
  the entry: the tails of `g` above the tracked periodic remainder are legal, the remainder at the
  guessed entry is the guessed entry state, and the remainder just above it is not periodic.

`cxfscInvP` (before the radix) and `cxfscInvN` (after the radix) are these invariants;
`cxfsc_invP_step`, `cxfsc_invN_radix`, `cxfsc_invN_step` are the transition steps.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} {B : ℝ} {S : Type}

/-- The values of a guessed letter list. -/
abbrev cxfscVals (g : List (Fin (⌊β⌋₊ + 1))) : List ℕ := g.map Fin.val

/-- The soundness invariant before the radix, after `k` digits of the padded positive word of
`v` (top `L`). -/
def cxfscInvP (δ : CXFscLetter β → S → S) (s₀ : S) (v L k : ℕ) (q : CXFscQ β B S) :
    Prop :=
  q.rad = false ∧ q.ent = none ∧ ∃ g : List (Fin (⌊β⌋₊ + 1)), g.length = k ∧
    (((q.z : Fld β) : ℝ) = hornerR β (cxfscDigs β (v : ℝ) L k) - hornerR β (cxfscVals g)) ∧
    q.a = cxfscSkipRun δ s₀ (g.map some) ∧
    ∀ x : ℝ, 0 ≤ x → x < 1 → cxfscCell β x = q.κ → CXFscLegalTail β (cxfscVals g) x

/-- The soundness invariant after the radix, after `k` negative digits of `v`. -/
def cxfscInvN (j : ℕ) (δ : CXFscLetter β → S → S) (s₀ : S) (v L k : ℕ) (q : CXFscQ β B S) :
    Prop :=
  q.rad = true ∧ ∃ gp gn : List (Fin (⌊β⌋₊ + 1)), gp.length = L ∧ gn.length = k ∧
    (((q.z : Fld β) : ℝ) = (hornerR β (cxfscDigs β (v : ℝ) L L) - hornerR β (cxfscVals gp) + j) *
        β ^ k + hornerR β (cxfscDigs β (v : ℝ) 0 k) - hornerR β (cxfscVals gn)) ∧
    ((q.ent = none ∧ q.a = cxfscSkipRun δ s₀ (gp.map some ++ none :: gn.map some) ∧
        ∀ x : ℝ, 0 ≤ x → x < 1 → cxfscCell β x = q.κ →
          CXFscLegalTail β (cxfscVals (gp ++ gn)) x) ∨
      (∃ s ρ : ↥(cxfscESet β), q.ent = some (s, ρ) ∧ ∃ g₁ g₂ : List (Fin (⌊β⌋₊ + 1)),
        gn = g₁ ++ g₂ ∧ q.a = cxfscSkipRun δ s₀ (gp.map some ++ none :: g₁.map some) ∧
        CXFscLegalTail β (cxfscVals (gp ++ gn)) ρ ∧
        hornerR β (cxfscVals g₂) + ρ = s * β ^ g₂.length ∧
        ∀ (g₁' : List (Fin (⌊β⌋₊ + 1))) (f : Fin (⌊β⌋₊ + 1)), g₁ = g₁' ++ [f] →
          ¬ CXFscPer β (((f : ℕ) + (s : ℝ)) / β)))

theorem cxfsc_coe_step (z : Fld β) (d f : ℕ) :
    (((gen β * z + (d : Fld β) - (f : Fld β) : Fld β)) : ℝ) = β * (z : ℝ) + d - f := by
  push_cast
  rw [coe_gen]

theorem cxfsc_vals_snoc (g : List (Fin (⌊β⌋₊ + 1))) (f : Fin (⌊β⌋₊ + 1)) :
    cxfscVals (g ++ [f]) = cxfscVals g ++ [(f : ℕ)] := by simp

theorem cxfsc_letter_val (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (l : ℤ) :
    ((digitLetter ⌊β⌋₊ (cqDig β x l) : Fin (⌊β⌋₊ + 1)) : ℕ) = cqDig β x l :=
  digitLetter_val (cqDig_le hβ hx l)

/-- The legality step: a new digit `f` with legal cell `κ'` mapping to the old cell. -/
theorem cxfsc_legal_step (hβ : 1 < β) {g : List ℕ} {f : Fin (⌊β⌋₊ + 1)}
    {κ κ' : CXFscPt β → Bool} (hΦ : cxfscPhi (f : ℕ) κ' = κ) (hleg : cxfscLegal (f : ℕ) κ')
    (hold : ∀ x : ℝ, 0 ≤ x → x < 1 → cxfscCell β x = κ → CXFscLegalTail β g x)
    (x' : ℝ) (h0 : 0 ≤ x') (h1 : x' < 1) (hc : cxfscCell β x' = κ') :
    CXFscLegalTail β (g ++ [(f : ℕ)]) x' := by
  have hb : 0 < β := by linarith
  subst hc
  have hlt := (cxfsc_legal_iff hβ (Nat.lt_succ_iff.mp f.2) h1).mp hleg
  refine cxfsc_legalTail_snoc hb h1 (hold _ (by positivity) ?_ ?_)
  · rw [div_lt_one hb]; exact hlt
  · rw [cxfsc_cell_step hβ _ h0 h1, hΦ]

section Steps

variable (j : ℕ) (δ : CXFscLetter β → S → S) (s₀ : S)

theorem cxfsc_invP_step (hβ : 1 < β) (v L k : ℕ) {q q' : CXFscQ β B S}
    (hI : cxfscInvP δ s₀ v L k q)
    (hR : cxfscRel B j δ s₀ (some (digitLetter ⌊β⌋₊ (cqDig β (v : ℝ) ((L : ℤ) - 1 - (k : ℤ)))))
      q q') :
    cxfscInvP δ s₀ v L (k + 1) q' := by
  obtain ⟨hrad, hent, g, hlen, hz, ha, hleg⟩ := hI
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  simp only [cxfscRel] at hR
  rcases hR with ⟨-, f, hz', ha', hrad', hcase⟩ | ⟨s, ρ, hent', -⟩
  · rcases hcase with ⟨hent'', hΦ, hlg⟩ | ⟨hr, -⟩
    · refine ⟨hrad'.trans hrad, hent'', g ++ [f], by simp [hlen], ?_, ?_, ?_⟩
      · rw [hz', cxfsc_coe_step, hz, cxfsc_letter_val hβ hx, cxfsc_digs_succ, hornerR_append,
          cxfsc_vals_snoc, hornerR_append]
        ring
      · rw [ha', List.map_append, List.map_singleton, cxfsc_skipRun_snoc, ha]
      · intro x' h0 h1 hc
        rw [cxfsc_vals_snoc]
        exact cxfsc_legal_step hβ hΦ hlg hleg x' h0 h1 hc
    · rw [hrad] at hr; exact absurd hr (by simp)
  · rw [hent] at hent'; exact absurd hent' (by simp)

theorem cxfsc_invN_radix (hβ : 1 < β) (v L : ℕ) {q q' : CXFscQ β B S}
    (hI : cxfscInvP δ s₀ v L L q) (hR : cxfscRel B j δ s₀ none q q') :
    cxfscInvN j δ s₀ v L 0 q' := by
  obtain ⟨-, -, g, hlen, hz, ha, hleg⟩ := hI
  obtain ⟨-, -, hz', ha', hrad', hκ, hcase⟩ := hR
  refine ⟨hrad', g, [], hlen, rfl, ?_, ?_⟩
  · rw [hz']
    push_cast
    rw [hz]
    simp [cxfscDigs]
  · rcases hcase with hent | ⟨s, hent, hcell⟩
    · refine Or.inl ⟨hent, ?_, fun x h0 h1 hc => ?_⟩
      · rw [ha', ha, ← cxfsc_skipRun_snoc]; rfl
      · rw [List.append_nil]; exact hleg x h0 h1 (hc.trans hκ)
    · refine Or.inr ⟨s, s, hent, [], [], rfl, ?_, ?_, by simp, ?_⟩
      · rw [ha', ha, ← cxfsc_skipRun_snoc]; rfl
      · have hm := cxfsc_ESet_mem01 hβ s.2
        rw [List.append_nil]
        exact hleg s hm.1 hm.2 hcell
      · intro g₁' f h
        exact absurd h (by simp)

theorem cxfsc_invN_step (hβ : 1 < β) (v L k : ℕ) {q q' : CXFscQ β B S}
    (hI : cxfscInvN j δ s₀ v L k q)
    (hR : cxfscRel B j δ s₀ (some (digitLetter ⌊β⌋₊ (cqDig β (v : ℝ) (0 - 1 - (k : ℤ))))) q q') :
    cxfscInvN j δ s₀ v L (k + 1) q' := by
  have hb : 0 < β := by linarith
  obtain ⟨hrad, gp, gn, hlp, hln, hz, hcase⟩ := hI
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hzstep : ∀ (f : ℕ) (z' : Fld β), (z' : Fld β) = gen β * (q.z : Fld β) +
      (((digitLetter ⌊β⌋₊ (cqDig β (v : ℝ) (0 - 1 - (k : ℤ))) : Fin (⌊β⌋₊ + 1)) : ℕ) : Fld β) -
        (f : Fld β) →
      ((z' : Fld β) : ℝ) = (hornerR β (cxfscDigs β (v : ℝ) L L) - hornerR β (cxfscVals gp) + j) *
        β ^ (k + 1) + hornerR β (cxfscDigs β (v : ℝ) 0 (k + 1)) -
          hornerR β (cxfscVals gn ++ [f]) := by
    intro f z' h
    rw [h, cxfsc_coe_step, hz, cxfsc_letter_val hβ hx, cxfsc_digs_succ, hornerR_append,
      hornerR_append, pow_succ]
    ring
  simp only [cxfscRel] at hR
  rcases hR with ⟨hent, f, hz', ha', hrad', hstep⟩ | ⟨s, ρ, hent, hz', ha', hrad', ρ', hρ', hent'⟩
  · -- not yet entered
    rcases hcase with ⟨-, ha, hleg⟩ | ⟨s, ρ, hent0, -⟩
    swap
    · rw [hent] at hent0; exact absurd hent0 (by simp)
    have hz2 := hzstep f _ hz'
    rcases hstep with ⟨hent'', hΦ, hlg⟩ | ⟨-, s, hent'', hΦ, hlg, hnp⟩
    · refine ⟨hrad'.trans hrad, gp, gn ++ [f], hlp, by simp [hln], ?_, Or.inl ⟨hent'', ?_, ?_⟩⟩
      · rw [hz2, cxfsc_vals_snoc]
      · rw [ha', ha, List.map_append, List.map_singleton, ← List.cons_append, ← List.append_assoc,
          cxfsc_skipRun_snoc]
      · intro x' h0 h1 hc
        rw [← List.append_assoc, cxfsc_vals_snoc]
        exact cxfsc_legal_step hβ hΦ hlg hleg x' h0 h1 hc
    · refine ⟨hrad'.trans hrad, gp, gn ++ [f], hlp, by simp [hln], ?_,
        Or.inr ⟨s, s, hent'', gn ++ [f], [], by simp, ?_, ?_, by simp, ?_⟩⟩
      · rw [hz2, cxfsc_vals_snoc]
      · rw [ha', ha, List.map_append, List.map_singleton, ← List.cons_append, ← List.append_assoc,
          cxfsc_skipRun_snoc]
      · have hm := cxfsc_ESet_mem01 hβ s.2
        rw [← List.append_assoc, cxfsc_vals_snoc]
        exact cxfsc_legal_step hβ hΦ hlg hleg s hm.1 hm.2 rfl
      · intro g₁' f' h
        have := (List.append_inj' h rfl).2
        simp only [List.cons.injEq, and_true] at this
        rw [← this]
        exact hnp
  · -- entered: the digits are forced
    rcases hcase with ⟨hent0, -⟩ | ⟨s₁, ρ₁, hent0, g₁, g₂, hgn, ha, hleg, htail, hnp⟩
    · rw [hent] at hent0; exact absurd hent0 (by simp)
    rw [hent] at hent0
    simp only [Option.some.injEq, Prod.mk.injEq] at hent0
    obtain ⟨rfl, rfl⟩ := hent0
    have hm := cxfsc_ESet_mem01 hβ ρ.2
    have hm' := cxfsc_ESet_mem01 hβ ρ'.2
    have hfl : ⌊β * (ρ : ℝ)⌋₊ < ⌊β⌋₊ + 1 := by
      have : ⌊β * (ρ : ℝ)⌋₊ ≤ ⌊β⌋₊ := Nat.floor_le_floor (by nlinarith)
      omega
    set f : Fin (⌊β⌋₊ + 1) := ⟨⌊β * (ρ : ℝ)⌋₊, hfl⟩ with hf
    have hfρ : ((f : ℕ) + (ρ' : ℝ)) / β = ρ := by
      rw [hρ', hf]
      have := mul_eq_floor_add_betaMap hb.le hm.1
      field_simp
      linarith
    refine ⟨hrad'.trans hrad, gp, gn ++ [f], hlp, by simp [hln], ?_,
      Or.inr ⟨s, ρ', hent', g₁, g₂ ++ [f], by rw [hgn, List.append_assoc], ?_, ?_, ?_, hnp⟩⟩
    · rw [hzstep f _ hz', cxfsc_vals_snoc]
    · rw [ha', ha]
    · rw [← List.append_assoc, cxfsc_vals_snoc]
      exact cxfsc_legalTail_snoc hb hm'.2 (by rw [hfρ]; exact hleg)
    · rw [cxfsc_vals_snoc, hornerR_append, List.length_append, List.length_singleton, pow_succ]
      have e : (f : ℕ) + (ρ' : ℝ) = β * ρ := by
        rw [← hfρ]; field_simp
      calc β * hornerR β (cxfscVals g₂) + ((f : ℕ) : ℝ) + ρ'
          = β * (hornerR β (cxfscVals g₂) + ρ) := by linarith
        _ = _ := by rw [htail]; ring

end Steps

end GelfondSarnak.PisotNumeration
