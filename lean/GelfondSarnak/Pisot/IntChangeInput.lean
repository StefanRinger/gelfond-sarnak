import GelfondSarnak.Pisot.IntChangeRep

/-!
# The changed input (Appendix E, proof of Proposition `d:pisot-integer-change`)

"They are therefore exactly the greedy words at the integer arguments `u_i(n')` and their
prescribed increments. All low tables and all intervening words remain unchanged."

* `SubOK`: substitution data of one input: each band `j < m` either stays (`sp j = none`) or is
  split at `(e, f)` and replaced by a legal word agreeing on the outer thirds.
* `pieceOf`, `midOf`: the pieces and middles of the chain of an input.
* `input_change`: for an input `u` with a reset `z` at `R`, a common upper word with its increments
  above `Lc`, remainders `ε`-far from `0` and the caps, and `u' = u + Σ β^{a_j}(val w'_j − val w_j)
  + t` with `|t| < ε`: the lower words of all increments, the terminal height, the reset and the
  digits below the reset are unchanged, the bands of `u'` are the new words, and the word of `u'`
  above the reset is the chain word of the old pieces and the new middles.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ}

/-! ### Digits in a band -/

theorem getElem?_digitsLF (x : ℝ) (a n r : ℕ) (hr : r < n) :
    (digitsLF β x a n)[r]? = some (digitAt β x (a + r)) := by
  simp [digitsLF, hr]

theorem bandAt_congr {x y : ℝ} {a C₀ : ℕ}
    (h : ∀ i, a ≤ i → i < a + 2 * C₀ → digitAt β x i = digitAt β y i) :
    bandAt β x a C₀ = bandAt β y a C₀ := by
  unfold bandAt
  congr 1
  unfold digitsLF
  exact List.map_congr_left fun r hr => h _ (by omega) (by rw [List.mem_range] at hr; omega)

theorem agree_get? {α : Type} {C₀ : ℕ} {w w' : List α} (h : AgreeThirds C₀ w w') {r : ℕ}
    (hr : r < 2 * C₀ / 3 ∨ 2 * C₀ - 2 * C₀ / 3 ≤ r) : w[r]? = w'[r]? := by
  obtain ⟨-, ht, hd⟩ := h
  rcases hr with hr | hr
  · have := congrArg (fun l => l[r]?) ht
    simpa [List.getElem?_take, hr] using this
  · have := congrArg (fun l => l[r - (2 * C₀ - 2 * C₀ / 3)]?) hd
    simp only [List.getElem?_drop] at this
    rwa [show 2 * C₀ - 2 * C₀ / 3 + (r - (2 * C₀ - 2 * C₀ / 3)) = r by omega] at this

theorem digitsLF_slice (x : ℝ) {a n e f : ℕ} (hef : e ≤ f) (hfn : f ≤ n) :
    digitsLF β x (a + e) (f - e) = ((digitsLF β x a n).take f).drop e := by
  refine List.ext_getElem (by simp; omega) fun r h1 h2 => ?_
  simp only [length_digitsLF] at h1
  simp only [List.getElem_drop, List.getElem_take, digitsLF, List.getElem_map, List.getElem_range]
  congr 1
  omega

/-! ### Substitution data -/

/-- Substitution data of one input: each band `j < m` either stays or is split at `(e, f)` and
replaced by a legal word agreeing with it on the outer thirds. -/
def SubOK (x : ℝ) (C₀ m : ℕ) (a : ℕ → ℕ) (sp : ℕ → Option (ℕ × ℕ)) (w' : ℕ → List (Dig β)) :
    Prop :=
  ∀ j < m, (sp j = none ∧ w' j = bandAt β x (a j) C₀) ∨
    ∃ e f, sp j = some (e, f) ∧ BandSplit β C₀ (bandAt β x (a j) C₀) e f ∧
      AgreeThirds C₀ (bandAt β x (a j) C₀) (w' j) ∧ LegalLF β (w' j)

/-- The middle of the band `j` (empty without split and from `m` on). -/
def midOf (w' : ℕ → List (Dig β)) (sp : ℕ → Option (ℕ × ℕ)) (m j : ℕ) : List (Dig β) :=
  if j < m then
    (match sp j with
    | some ef => mid ef.1 ef.2 (w' j)
    | none => [])
  else []

/-- The pieces of the chain of `y`. -/
def pieceOf (y : ℝ) (R₀ Top m : ℕ) (a : ℕ → ℕ) (sp : ℕ → Option (ℕ × ℕ)) (j : ℕ) :
    List (Dig β) :=
  toLetters β (digitsLF β y (if j = 0 then R₀ else tPos R₀ Top m a sp (j - 1))
    (sPos R₀ Top m a sp j - if j = 0 then R₀ else tPos R₀ Top m a sp (j - 1)))

theorem SubOK.sp_le {x : ℝ} {C₀ m : ℕ} {a : ℕ → ℕ} {sp : ℕ → Option (ℕ × ℕ)}
    {w' : ℕ → List (Dig β)} (h : SubOK x C₀ m a sp w') (hspm : ∀ j, m ≤ j → sp j = none) :
    ∀ j ef, sp j = some ef → ef.1 ≤ ef.2 ∧ ef.2 ≤ 2 * C₀ := by
  intro j ef hj
  by_cases hjm : j < m
  · rcases h j hjm with ⟨h1, -⟩ | ⟨e, f, h1, hs, -, -⟩
    · rw [h1] at hj; cases hj
    · rw [h1] at hj; cases hj
      obtain ⟨-, -, he, hf, hf2, -, -⟩ := hs
      exact ⟨by simp only; omega, hf2⟩
  · rw [hspm j (by omega)] at hj; cases hj

theorem SubOK.hok {x : ℝ} {C₀ m : ℕ} {a : ℕ → ℕ} {sp : ℕ → Option (ℕ × ℕ)}
    {w' : ℕ → List (Dig β)} (h : SubOK x C₀ m a sp w') :
    ∀ j < m, w' j = bandAt β x (a j) C₀ ∨
      ((∃ e f, BandSplit β C₀ (bandAt β x (a j) C₀) e f) ∧
        AgreeThirds C₀ (bandAt β x (a j) C₀) (w' j) ∧ LegalLF β (w' j)) := by
  intro j hj
  rcases h j hj with ⟨-, h1⟩ | ⟨e, f, -, hs, ha, hl⟩
  · exact Or.inl h1
  · exact Or.inr ⟨⟨e, f, hs⟩, ha, hl⟩

theorem SubOK.congr {x y : ℝ} {C₀ m : ℕ} {a : ℕ → ℕ} {sp : ℕ → Option (ℕ × ℕ)}
    {w' : ℕ → List (Dig β)} (h : SubOK x C₀ m a sp w')
    (hb : ∀ j < m, bandAt β y (a j) C₀ = bandAt β x (a j) C₀) : SubOK y C₀ m a sp w' := by
  intro j hj
  rw [hb j hj]
  exact h j hj

theorem bandShift_congr {x y : ℝ} {C₀ m : ℕ} {a : ℕ → ℕ} {w' : ℕ → List (Dig β)}
    (hb : ∀ j < m, bandAt β y (a j) C₀ = bandAt β x (a j) C₀) :
    bandShift β y C₀ a w' m = bandShift β x C₀ a w' m := by
  unfold bandShift
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hb j (Finset.mem_range.1 hj)]

theorem lastT_mono {R₀ C₀ : ℕ} {a : ℕ → ℕ} {sp : ℕ → Option (ℕ × ℕ)} (hR : R₀ ≤ a 0)
    (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1))
    (hsp : ∀ j ef, sp j = some ef → ef.1 ≤ ef.2 ∧ ef.2 ≤ 2 * C₀) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    lastT R₀ a sp j₁ ≤ lastT R₀ a sp j₂ := by
  induction j₂ with
  | zero => rw [show j₁ = 0 by omega]
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · refine (ih (by omega)).trans ?_
      have h1 := lastT_le hR hmono hsp j
      show lastT R₀ a sp j ≤
        (match sp j with | some ef => a j + ef.2 | none => lastT R₀ a sp j)
      rcases h2 : sp j with _ | ef
      · exact le_rfl
      · have := hsp j ef h2
        show lastT R₀ a sp j ≤ a j + ef.2
        omega
    · rw [h']

/-! ### The changed input -/

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

set_option maxHeartbeats 2000000 in
/-- Paper, Appendix E, proof of `d:pisot-integer-change`: the changed input. -/
theorem input_change [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (I : Fin H → ℕ)
    {L Lc C₀ m R : ℕ} {a : ℕ → ℕ} {sp : ℕ → Option (ℕ × ℕ)} {w' : ℕ → List (Dig β)}
    {u u' : ℕ} {t εr : ℝ}
    (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1)) (hLc : Lc ≤ a 0) (hLR : L ≤ R)
    (hRa : R + Fr.z.length ≤ a 0) (hRT' : R + Fr.z.length ≤ max L (topPlace β (u : ℝ)) + 1)
    (htop : ∀ j < m, a j + 2 * C₀ < topPlace β (u : ℝ))
    (hLct : Lc < topPlace β (u : ℝ)) (hz : zAt Fr u R) (hag : UpperAgree β I Lc u)
    (hsub : SubOK (u : ℝ) C₀ m a sp w') (hspm : ∀ j, m ≤ j → sp j = none)
    (hrem : ∀ x : ℕ, (x = u ∨ ∃ k, x = u + I k) →
      εr ≤ rh β (x : ℝ) 0 ∧ ∀ c ∈ caps β, εr ≤ |rh β (x : ℝ) 0 - c|)
    (ht : |t| < εr) (hu' : (u' : ℝ) = u + bandShift β (u : ℝ) C₀ a w' m + t) :
    (∀ k, lowerWord β (u' + I k) L = lowerWord β (u + I k) L) ∧
      termHeight β S u' L = termHeight β S u L ∧ zAt Fr u' R ∧
      toLetters β (digitsLF β (u' : ℝ) L (R - L)) = toLetters β (digitsLF β (u : ℝ) L (R - L)) ∧
      (∀ j < m, bandAt β (u' : ℝ) (a j) C₀ = w' j) ∧
      toLetters β (digitsLF β (u' : ℝ) (R + Fr.z.length)
          (termHeight β S u L + 1 - (R + Fr.z.length))) =
        chainWord (pieceOf (u : ℝ) (R + Fr.z.length) (termHeight β S u L + 1) m a sp)
          (fun j (_ : Fin 1) => midOf w' sp m j) m (fun _ => 0) := by
  have hβ : 1 < β := hP.2.1
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hsp := hsub.sp_le hspm
  have hle : ∀ j₁ j₂, j₁ ≤ j₂ → a j₁ ≤ a j₂ := by
    intro j₁ j₂ h
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · have := lt_bands hmono h; omega
    · exact le_rfl
  set K := topPlace β (u : ℝ) with hKdef
  have hK : (u : ℝ) < β ^ (K + 1) :=
    (lt_pow_topPlace hβ _).trans_le (pow_le_pow_right₀ hβ.le (Nat.le_succ _))
  have htopK : ∀ j < m, a j + 2 * C₀ ≤ K + 1 := fun j hj => by have := htop j hj; omega
  -- the increments share the bands
  have hagk : ∀ k, ∀ i, Lc ≤ i → digitAt β ((u + I k : ℕ) : ℝ) i = digitAt β (u : ℝ) i :=
    fun k i hi => hag k i hi
  have hbk : ∀ k, ∀ j < m, bandAt β ((u + I k : ℕ) : ℝ) (a j) C₀ = bandAt β (u : ℝ) (a j) C₀ :=
    fun k j _ => bandAt_congr fun i hi _ => hagk k i (by have := hle 0 j (Nat.zero_le _); omega)
  -- the exact change of the input itself
  obtain ⟨hr0, hrc⟩ := hrem u (Or.inl rfl)
  obtain ⟨-, hout, hin⟩ := exact_change hP hu0 hK a w' m hmono htopK hsub.hok ht hr0 hrc
  rw [← hu'] at hout hin
  -- the exact change of the increments
  have hlow : ∀ k, ∀ i, i < a 0 →
      digitAt β ((u' + I k : ℕ) : ℝ) i = digitAt β ((u + I k : ℕ) : ℝ) i := by
    intro k i hi
    have hx0 : (0 : ℝ) ≤ ((u + I k : ℕ) : ℝ) := Nat.cast_nonneg _
    have htk : topPlace β ((u + I k : ℕ) : ℝ) = K :=
      topPlace_eq_of_agree hβ hu0 hx0 hLct (hagk k)
    have hKk : ((u + I k : ℕ) : ℝ) < β ^ (K + 1) := by
      rw [← htk]
      exact (lt_pow_topPlace hβ _).trans_le (pow_le_pow_right₀ hβ.le (Nat.le_succ _))
    obtain ⟨hr0k, hrck⟩ := hrem (u + I k) (Or.inr ⟨k, rfl⟩)
    obtain ⟨-, houtk, -⟩ := exact_change hP hx0 hKk a w' m hmono htopK
      ((hsub.congr (hbk k)).hok) ht hr0k hrck
    have e : ((u + I k : ℕ) : ℝ) + bandShift β ((u + I k : ℕ) : ℝ) C₀ a w' m + t =
        ((u' + I k : ℕ) : ℝ) := by
      rw [bandShift_congr (hbk k)]
      push_cast
      rw [hu']
      ring
    rw [e] at houtk
    exact houtk i fun j _ => Or.inl (lt_of_lt_of_le hi (hle 0 j (Nat.zero_le _)))
  have hlow0 : ∀ i, i < a 0 → digitAt β (u' : ℝ) i = digitAt β (u : ℝ) i := fun i hi =>
    hout i fun j _ => Or.inl (lt_of_lt_of_le hi (hle 0 j (Nat.zero_le _)))
  -- the terminal height
  have htp : topPlace β (u' : ℝ) = K := by
    set Λ := max Lc (if m = 0 then 0 else a (m - 1) + 2 * C₀) with hΛ
    have hΛt : Λ < K := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp only [hΛ, h0, if_true] <;> omega
      · simp only [hΛ, show m ≠ 0 by omega, if_false]
        have := htop (m - 1) (by omega)
        omega
    refine topPlace_eq_of_agree hβ hu0 (Nat.cast_nonneg _) hΛt fun i hi => hout i fun j hj => ?_
    right
    have : m ≠ 0 := by omega
    have h1 := hle j (m - 1) (by omega)
    simp only [hΛ, this, if_false] at hi
    omega
  have hTH : termHeight β S u' L = termHeight β S u L := by
    unfold termHeight; rw [htp]
  -- the bands of `u'`
  have hband : ∀ j < m, bandAt β (u' : ℝ) (a j) C₀ = w' j := by
    intro j hj
    unfold bandAt
    rw [hin j hj, toLetters_map_val]
  -- digits outside the middles
  have hdig : ∀ i, (∀ j < m, ∀ ef, sp j = some ef → i < a j + ef.1 ∨ a j + ef.2 ≤ i) →
      digitAt β (u' : ℝ) i = digitAt β (u : ℝ) i := by
    intro i hi
    by_cases hb : ∀ j < m, i < a j ∨ a j + 2 * C₀ ≤ i
    · exact hout i hb
    push Not at hb
    obtain ⟨j, hj, hj1, hj2⟩ := hb
    have hr : i = a j + (i - a j) := by omega
    have hr2 : i - a j < 2 * C₀ := by omega
    have h1 : some (digitAt β (u' : ℝ) i) = ((w' j).map Fin.val)[i - a j]? := by
      rw [← hin j hj, getElem?_digitsLF _ _ _ _ hr2, Nat.add_sub_cancel' hj1]
    have h2 : some (digitAt β (u : ℝ) i) =
        ((bandAt β (u : ℝ) (a j) C₀).map Fin.val)[i - a j]? := by
      rw [map_val_bandAt hβ hu0, getElem?_digitsLF _ _ _ _ hr2, Nat.add_sub_cancel' hj1]
    rcases hsub j hj with ⟨-, hw⟩ | ⟨e, f, hspj, hs, hagr, -⟩
    · rw [hw] at h1
      exact Option.some.inj (h1.trans h2.symm)
    · obtain ⟨-, -, he, hf, -, -, -⟩ := hs
      have hc := hi j hj (e, f) hspj
      simp only at hc
      have := agree_get? hagr (r := i - a j) (by omega)
      rw [List.getElem?_map, ← this] at h1
      rw [List.getElem?_map] at h2
      exact Option.some.inj (h1.trans h2.symm)
  -- the chain
  set R₀ := R + Fr.z.length with hR₀
  set Top := termHeight β S u L + 1 with hTop
  have hRT : R₀ ≤ Top := by
    have := le_termHeight (S := S) (β := β) u L
    have := topPlace_le_termHeight (S := S) (β := β) u L
    have : max L (topPlace β (u : ℝ)) ≤ termHeight β S u L := max_le (by omega) (by omega)
    omega
  have hTopm : ∀ j < m, a j + 2 * C₀ ≤ Top := fun j hj => by
    have := htop j hj; have := topPlace_le_termHeight (S := S) (β := β) u L; omega
  have hR0a : R₀ ≤ a 0 := hRa
  obtain ⟨hR, hst, hts⟩ := pos_mono (Top := Top) (m := m) hR0a hmono hsp hRT hTopm
  have hchain := digitsLF_chain (β := β) (u' : ℝ) R₀ (sPos R₀ Top m a sp) (tPos R₀ Top m a sp)
    hR hst hts m (P := 1) (fun _ => 0)
  have hsm : sPos R₀ Top m a sp m = Top := by unfold sPos; rw [if_neg (lt_irrefl m)]
  rw [hsm] at hchain
  refine ⟨fun k => ?_, hTH, ?_, ?_, hband, ?_⟩
  · unfold lowerWord lowerDigits
    congr 1
    exact List.map_congr_left fun r hr => hlow k _ (by rw [List.mem_range] at hr; omega)
  · unfold zAt at hz ⊢
    have e : digitsLF β (u' : ℝ) R Fr.z.length = digitsLF β (u : ℝ) R Fr.z.length := by
      unfold digitsLF
      exact List.map_congr_left fun r hr => hlow0 _ (by rw [List.mem_range] at hr; omega)
    rw [e]
    exact hz
  · congr 1
    unfold digitsLF
    exact List.map_congr_left fun r hr => hlow0 _ (by rw [List.mem_range] at hr; omega)
  · rw [← hchain]
    refine chainWord_congr m _ _ (fun j hj => ?_) (fun j => ?_)
    · -- pieces avoid the middles
      unfold pieceOf
      rw [pieceStart_eq (R₀ := R₀) (Top := Top) (sp := sp) (a := a) j hj]
      congr 1
      unfold digitsLF
      refine List.map_congr_left fun r hr => hdig _ fun j' hj' ef hef => ?_
      rw [List.mem_range] at hr
      by_cases hjj : j' < j
      · right
        have h1 := lastT_mono hR0a hmono hsp (show j' + 1 ≤ j by omega)
        have h2 : lastT R₀ a sp (j' + 1) = a j' + ef.2 := by
          show (match sp j' with | some ef => a j' + ef.2 | none => lastT R₀ a sp j') = _
          rw [hef]
        omega
      · left
        have hjm : j < m := by omega
        have hsj : sPos R₀ Top m a sp j ≤ a j' + ef.1 := by
          unfold sPos
          rw [if_pos hjm]
          rcases Nat.lt_or_eq_of_le (show j ≤ j' by omega) with hlt | rfl
          · have h3 := lt_bands hmono hlt
            have h4 := lastT_le hR0a hmono hsp j
            rcases h : sp j with _ | ef'
            · simp only; omega
            · simp only; have := hsp j ef' h; omega
          · rw [hef]
        omega
    · -- the middles
      have hjm : (j : ℕ) < m := j.isLt
      unfold midOf
      rw [if_pos hjm]
      rcases hsub j hjm with ⟨hspj, -⟩ | ⟨e, f, hspj, hs, -, -⟩
      · have : sPos R₀ Top m a sp j = tPos R₀ Top m a sp j := by
          unfold sPos tPos; rw [if_pos hjm, if_pos hjm, hspj]
        rw [this, Nat.sub_self, hspj]
        simp [digitsLF, toLetters]
      · obtain ⟨hlen, -, he, hf, hf2, -, -⟩ := hs
        have hs1 : sPos R₀ Top m a sp j = a j + e := by
          unfold sPos; rw [if_pos hjm, hspj]
        have ht1 : tPos R₀ Top m a sp j = a j + f := by
          unfold tPos; rw [if_pos hjm, hspj]
        rw [hs1, ht1, hspj, show a j + f - (a j + e) = f - e by omega,
          digitsLF_slice _ (by omega) hf2, hin j hjm]
        simp only
        unfold mid toLetters
        rw [← List.map_take, ← List.map_drop]
        exact toLetters_map_val _

end

end GelfondSarnak.Pisot
