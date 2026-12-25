import GelfondSarnak.PisotNumeration.CXFscFinite

/-!
# Digit words, values and greedy uniqueness

Paper, proof of Lemma `c:full-shift-coding`: "Pad by that many high zeros and true periodic
digits below entry, the latter determined by its state." and "The paired relation, including the
actual top and first entry, is regular and has unique output by greedy uniqueness."

* `cxfscDigs β x hi n`: the greedy digits `e_{hi−1}(x), …, e_{hi−n}(x)` (high first, two-sided
  digits `cqDig`); `cxfsc_horner_digs`: `r_{hi}(x) β^n = val(digits) + r_{hi−n}(x)`;
* `CXFscLegalTail β g x`: every tail of the digit list `g` above the bottom remainder `x` is
  `< 1` (the greedy condition), with the one-step extension `cxfsc_legalTail_snoc`;
* `cxfsc_greedy_read` (greedy uniqueness): a digit list with legal tails and the right value is
  the greedy word, with the right remainders;
* the complete word as digits (`cxfsc_word_eq_digs`), padding by high zeros
  (`cxfsc_digs_pad`) and the periodic continuation below the entry (`cxfsc_digs_cont`);
* `cxfscSkipRun`: the reading that ignores leading zeros (`cxfsc_skipRun_word`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ}

/-! ### Horner values -/

theorem cxfsc_horner_append (β : ℝ) (l₁ l₂ : List ℕ) :
    hornerR β (l₁ ++ l₂) = hornerR β l₁ * β ^ l₂.length + hornerR β l₂ := by
  induction l₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton l d ih =>
    rw [← List.append_assoc, hornerR_append, ih, hornerR_append, List.length_append,
      List.length_singleton, pow_succ]
    ring

theorem cxfsc_horner_cons (β : ℝ) (d : ℕ) (l : List ℕ) :
    hornerR β (d :: l) = d * β ^ l.length + hornerR β l := by
  have := cxfsc_horner_append β [d] l
  rw [show [d] ++ l = d :: l from rfl] at this
  rw [this]
  simp [hornerR]

theorem cxfsc_horner_nonneg (hβ : 0 ≤ β) (l : List ℕ) : 0 ≤ hornerR β l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l d ih => rw [hornerR_append]; positivity

/-- The greedy digits `e_{hi−1}(x), …, e_{hi−n}(x)`, high first. -/
def cxfscDigs (β x : ℝ) (hi : ℤ) (n : ℕ) : List ℕ :=
  (List.range n).map fun k : ℕ => cqDig β x (hi - 1 - (k : ℤ))

theorem cxfsc_digs_length (x : ℝ) (hi : ℤ) (n : ℕ) : (cxfscDigs β x hi n).length = n := by
  simp [cxfscDigs]

theorem cxfsc_digs_succ (x : ℝ) (hi : ℤ) (n : ℕ) :
    cxfscDigs β x hi (n + 1) = cxfscDigs β x hi n ++ [cqDig β x (hi - 1 - n)] := by
  simp [cxfscDigs, List.range_succ]

theorem cxfsc_digs_add (x : ℝ) (hi : ℤ) (m n : ℕ) :
    cxfscDigs β x hi (m + n) = cxfscDigs β x hi m ++ cxfscDigs β x (hi - m) n := by
  unfold cxfscDigs
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  congr 1
  push_cast
  ring

theorem cxfsc_digs_le (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (hi : ℤ) (n : ℕ) :
    ∀ d ∈ cxfscDigs β x hi n, d ≤ ⌊β⌋₊ := by
  intro d hd
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hd
  exact cqDig_le hβ hx _

/-- `r_{hi}(x) β^n = val(e_{hi−1}(x) ⋯ e_{hi−n}(x)) + r_{hi−n}(x)`. -/
theorem cxfsc_horner_digs (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (hi : ℤ) (n : ℕ) :
    cqRem β x hi * β ^ n = hornerR β (cxfscDigs β x hi n) + cqRem β x (hi - n) := by
  induction n with
  | zero => simp [cxfscDigs]
  | succ n ih =>
    rw [cxfsc_digs_succ, hornerR_append, pow_succ, ← mul_assoc, ih]
    have h := cqRem_succ hβ hx (hi - 1 - n)
    rw [show hi - 1 - (n : ℤ) + 1 = hi - n by ring] at h
    rw [show hi - ((n + 1 : ℕ) : ℤ) = hi - 1 - n by push_cast; ring]
    linarith

/-! ### Legal tails and greedy uniqueness -/

/-- Every tail of the digit list `g` (high first) above the bottom remainder `x` is `< 1`. -/
def CXFscLegalTail (β : ℝ) (g : List ℕ) (x : ℝ) : Prop :=
  ∀ k ≤ g.length, hornerR β (g.drop k) + x < β ^ (g.length - k)

theorem cxfsc_legalTail_nil {x : ℝ} (hx : x < 1) : CXFscLegalTail β [] x := by
  intro k hk
  simp only [List.length_nil, Nat.le_zero] at hk
  subst hk
  simpa using hx

theorem cxfsc_legalTail_snoc (hβ : 0 < β) {g : List ℕ} {f : ℕ} {x : ℝ} (hx : x < 1)
    (h : CXFscLegalTail β g (((f : ℝ) + x) / β)) : CXFscLegalTail β (g ++ [f]) x := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk ⊢
  rcases Nat.lt_or_ge g.length k with h1 | h1
  · have hk' : k = g.length + 1 := by omega
    subst hk'
    simp [hx]
  · rw [List.drop_append_of_le_length h1, hornerR_append, show g.length + 1 - k =
      (g.length - k) + 1 by omega, pow_succ]
    have := h k h1
    have e : hornerR β (List.drop k g) + ((f : ℝ) + x) / β =
        (β * hornerR β (List.drop k g) + f + x) / β := by field_simp; ring
    rw [e, div_lt_iff₀ hβ] at this
    linarith

theorem cxfsc_legalTail_cons {f : ℕ} {g : List ℕ} {x : ℝ} (h : CXFscLegalTail β (f :: g) x) :
    CXFscLegalTail β g x := by
  intro k hk
  have := h (k + 1) (by simp; omega)
  simpa using this

/-- Paper: c:full-shift-coding ("unique output by greedy uniqueness"): a digit list `g` with
legal tails above `x ≥ 0` and the value of the remainder `r_{hi}(Y)` is the greedy word of `Y`
at the places `hi − 1, …`, with the remainders given by its tails. -/
theorem cxfsc_greedy_read (hβ : 1 < β) {Y : ℝ} (hY : 0 ≤ Y) (g : List ℕ) :
    ∀ (hi : ℤ) {x : ℝ}, 0 ≤ x → CXFscLegalTail β g x →
      cqRem β Y hi * β ^ g.length = hornerR β g + x →
      cxfscDigs β Y hi g.length = g ∧
        ∀ k ≤ g.length, cqRem β Y (hi - k) * β ^ (g.length - k) = hornerR β (g.drop k) + x := by
  have hb : 0 < β := by linarith
  induction g with
  | nil =>
    intro hi x _ _ htop
    refine ⟨rfl, fun k hk => ?_⟩
    simp only [List.length_nil, Nat.le_zero] at hk
    subst hk
    simpa using htop
  | cons f g ih =>
    intro hi x hx hleg htop
    have hlen : (f :: g).length = g.length + 1 := rfl
    rw [hlen, cxfsc_horner_cons] at htop
    have hl1 := hleg 1 (by simp)
    simp only [List.drop_one, List.tail_cons, hlen, Nat.add_sub_cancel] at hl1
    have hp : 0 < β ^ g.length := pow_pos hb _
    set t := (hornerR β g + x) / β ^ g.length with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith [cxfsc_horner_nonneg hb.le g]) hp.le
    have ht1 : t < 1 := by rw [ht, div_lt_one hp]; exact hl1
    have hr : β * cqRem β Y hi = f + t := by
      rw [ht]
      field_simp
      rw [pow_succ] at htop
      linarith
    have hdig : cqDig β Y (hi - 1) = f := by
      unfold cqDig
      rw [show hi - 1 + 1 = hi by ring, hr, Nat.floor_eq_iff (by positivity)]
      constructor <;> linarith
    have hrem : cqRem β Y (hi - 1) = t := by
      have h := cqRem_succ hβ hY (hi - 1)
      rw [show hi - 1 + 1 = hi by ring, hdig, hr] at h
      linarith
    have htop' : cqRem β Y (hi - 1) * β ^ g.length = hornerR β g + x := by
      rw [hrem, ht, div_mul_cancel₀ _ hp.ne']
    obtain ⟨ihd, ihr⟩ := ih (hi - 1) hx (cxfsc_legalTail_cons hleg) htop'
    refine ⟨?_, fun k hk => ?_⟩
    · have e : cxfscDigs β Y hi (g.length + 1) = f :: cxfscDigs β Y (hi - 1) g.length := by
        rw [cxfscDigs, List.range_succ_eq_map, List.map_cons, List.map_map, cxfscDigs]
        congr 1
        · simpa using hdig
        · apply List.map_congr_left
          intro k _
          simp only [Function.comp_apply]
          congr 1
          push_cast
          ring
      rw [hlen, e, ihd]
    · rcases k with _ | k
      · simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, List.drop_zero, hlen]
        rw [cxfsc_horner_cons]
        linarith
      · have := ihr k (by rw [hlen] at hk; omega)
        rw [show hi - ((k + 1 : ℕ) : ℤ) = hi - 1 - k by push_cast; ring, hlen,
          show g.length + 1 - (k + 1) = g.length - k by omega]
        simpa using this

/-! ### The complete word as digits -/

theorem cxfsc_digitLetter_val (d : Fin (⌊β⌋₊ + 1)) : digitLetter ⌊β⌋₊ (d : ℕ) = d :=
  Fin.ext (digitLetter_val (Nat.lt_succ_iff.mp d.2))

/-- The genuine positive word is `e_{M−1}, …, e_0`. -/
theorem cxfsc_creadWord_eq (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) :
    creadWord β x = cxfscDigs β x (topPlace β x) (topPlace β x) := by
  unfold creadWord lowerDigits cxfscDigs
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  rw [← cqDig_eq_digitAt hβ hx]
  congr 1
  push_cast [show k ≤ topPlace β x - 1 by omega, show 1 ≤ topPlace β x by omega]
  ring

/-- Above the leading place the digits are zero: padding by high zeros. -/
theorem cxfsc_digs_pad (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (D : ℕ) :
    cxfscDigs β x ((topPlace β x + D : ℕ) : ℤ) (topPlace β x + D) =
      List.replicate D 0 ++ cxfscDigs β x (topPlace β x) (topPlace β x) := by
  rw [add_comm (topPlace β x) D, cxfsc_digs_add]
  congr 1
  · rw [List.eq_replicate_iff, cxfsc_digs_length]
    refine ⟨rfl, fun d hd => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
    have hk' := List.mem_range.mp hk
    exact cqDig_high hβ hx (by push_cast; omega)
  · congr 1
    push_cast
    ring

/-- The negative digits of the complete word are `e_{−1}, …, e_{−j}`. -/
theorem cxfsc_negDigs_eq (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (J : ℕ) :
    (List.range J).map (ccharNegDigit β x) = cxfscDigs β x 0 J := by
  unfold cxfscDigs
  apply List.map_congr_left
  intro k _
  rw [← cqDig_neg_eq hβ hx]
  congr 1
  ring

/-- Below the entry the digits are the periodic continuation of the entry state. -/
theorem cxfsc_digs_cont (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (J D' : ℕ) :
    cxfscDigs β x (-(J : ℤ)) D' =
      (List.range D').map fun k => ⌊β * (betaMap β)^[k] (ccharRemNeg β x J)⌋₊ := by
  unfold cxfscDigs
  apply List.map_congr_left
  intro k _
  rw [show -(J : ℤ) - 1 - k = -(((J + k : ℕ) : ℤ) + 1) by push_cast; ring, cqDig_neg_eq hβ hx,
    ccharNegDigit, cxfsc_remNeg_add]

/-- The digit letters of a digit list. -/
theorem cxfsc_lett_append (l₁ l₂ : List ℕ) :
    cxfscLett β (l₁ ++ l₂) = cxfscLett β l₁ ++ cxfscLett β l₂ := List.map_append

/-- The complete word in terms of the two-sided digits. -/
theorem cxfsc_word_eq_digs (hβ : 1 < β) (v : ℕ) :
    cxfscWord β v = cxfscLett β (cxfscDigs β (v : ℝ) (topPlace β (v : ℝ)) (topPlace β (v : ℝ))) ++
      none :: cxfscLett β (cxfscDigs β (v : ℝ) 0 (ccharEntryIndex β (v : ℝ))) := by
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  unfold cxfscWord cxfscLett
  rw [← cxfsc_creadWord_eq hβ hx, ← cxfsc_negDigs_eq hβ hx, List.map_map]
  rfl

/-! ### Reading with leading zeros ignored -/

section Skip

variable {S : Type}

/-- One step of the reading that ignores leading zeros (`none`: nothing read yet). -/
def cxfscSkip (δ : CXFscLetter β → S → S) (s₀ : S) (e : CXFscLetter β) : Option S → Option S
  | none => if e = some 0 then none else some (δ e s₀)
  | some t => some (δ e t)

/-- The reading that ignores leading zeros. -/
def cxfscSkipRun (δ : CXFscLetter β → S → S) (s₀ : S) (l : List (CXFscLetter β)) : Option S :=
  l.foldl (fun a e => cxfscSkip δ s₀ e a) none

theorem cxfsc_skip_some (δ : CXFscLetter β → S → S) (s₀ : S) (w : List (CXFscLetter β)) (t : S) :
    w.foldl (fun a e => cxfscSkip δ s₀ e a) (some t) = some (w.foldl (fun s e => δ e s) t) := by
  induction w generalizing t with
  | nil => rfl
  | cons e w ih => exact ih _

theorem cxfsc_skipRun_snoc (δ : CXFscLetter β → S → S) (s₀ : S) (l : List (CXFscLetter β))
    (e : CXFscLetter β) :
    cxfscSkipRun δ s₀ (l ++ [e]) = cxfscSkip δ s₀ e (cxfscSkipRun δ s₀ l) := by
  simp [cxfscSkipRun, List.foldl_append]

theorem cxfsc_skipRun_pad (δ : CXFscLetter β → S → S) (s₀ : S) (n : ℕ) {e : CXFscLetter β}
    (he : e ≠ some 0) (w : List (CXFscLetter β)) :
    cxfscSkipRun δ s₀ (List.replicate n (some 0) ++ e :: w) =
      some (cxfscRead δ s₀ .highFirst (e :: w)) := by
  have h0 : ∀ m, (List.replicate m (some (0 : Fin (⌊β⌋₊ + 1)))).foldl
      (fun a e => cxfscSkip δ s₀ e a) (none : Option S) = none := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.foldl_cons]; simpa [cxfscSkip] using ih
  unfold cxfscSkipRun
  rw [List.foldl_append, h0, List.foldl_cons]
  have : cxfscSkip δ s₀ e none = some (δ e s₀) := by simp [cxfscSkip, he]
  rw [this, cxfsc_skip_some]
  rfl

/-- The skipping reading of the padded complete word is the reading of the complete word. -/
theorem cxfsc_skipRun_word (hβ : 1 < β) (δ : CXFscLetter β → S → S) (s₀ : S) (v : ℕ) (D : ℕ) :
    cxfscSkipRun δ s₀
        (cxfscLett β (cxfscDigs β (v : ℝ) ((topPlace β (v : ℝ) + D : ℕ) : ℤ)
            (topPlace β (v : ℝ) + D)) ++
          none :: cxfscLett β (cxfscDigs β (v : ℝ) 0 (ccharEntryIndex β (v : ℝ)))) =
      some (cxfscRead δ s₀ .highFirst (cxfscWord β v)) := by
  have hx : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  rw [cxfsc_digs_pad hβ hx, cxfsc_lett_append, cxfsc_word_eq_digs hβ, List.append_assoc]
  have hrep : cxfscLett β (List.replicate D 0) = List.replicate D (some 0) := by
    unfold cxfscLett
    rw [List.map_replicate]
    congr 2
  rw [hrep]
  rw [← cxfsc_creadWord_eq hβ hx]
  rcases hw : creadWord β (v : ℝ) with _ | ⟨d, w⟩
  · exact cxfsc_skipRun_pad δ s₀ D (by simp) _
  · have hnz := creadWord_noLeadZero hβ hx
    rw [hw] at hnz
    have hd : digitLetter ⌊β⌋₊ d ≠ 0 := hnz _ rfl
    exact cxfsc_skipRun_pad δ s₀ D (by simpa using hd) _

end Skip

end GelfondSarnak.PisotNumeration
