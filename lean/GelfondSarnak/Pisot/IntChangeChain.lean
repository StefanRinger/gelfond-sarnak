import GelfondSarnak.Pisot.IntChangeInput

/-!
# The chain of one changed input (Appendix E, proof of Proposition `d:pisot-integer-change`)

"Cycle each class at every center independently ... The changed inputs are exactly the greedy
words at the integer arguments `u_i(n')`; all intervening words remain unchanged." For one input
(selected from the band pair by `sel`, with split points `spl` and value factor `fac`, i.e. `p`
or `q`):

* `spSel`, `midC`, `mid0`, `newW`: split points at the centers, the chosen middles, the base
  middles and the new band words for a choice `ω` of cycle powers.
* `SelShape`: the part of a class shape seen by one input (`selShape_fst`, `selShape_snd`).
* `fullLegal_mid`: a middle of a class member is of full type.
* `input_chain`: the changed input `u' = u + fac Σ β^{a_j} δ_j + t` has the old lower words,
  terminal height, reset and prefix, the new band words, and its word above the reset is the chain
  word of the old pieces and the chosen middles.
* `chainOK_input`: the pieces and middles are admissible chain data.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ}

/-! ### Middles of full type -/

theorem take_mid_drop {α : Type} {w : List α} {e f : ℕ} (hef : e ≤ f) :
    w.take e ++ mid e f w ++ w.drop f = w := by
  unfold mid
  have h1 : (w.take f).take e = w.take e := by rw [List.take_take, Nat.min_eq_left hef]
  conv_rhs => rw [← List.take_append_drop f w, ← List.take_append_drop e (w.take f), h1]

theorem drop_take_agree {α : Type} (C₀ : ℕ) {w w' : List α} (ha : AgreeThirds C₀ w w')
    {f g : ℕ} (hfg : 2 * C₀ - 2 * C₀ / 3 + g ≤ f) :
    (w'.take f).drop (f - g) = (w.take f).drop (f - g) := by
  obtain ⟨-, -, hd⟩ := ha
  rw [List.drop_take, List.drop_take]
  congr 1
  have e1 : ∀ l : List α, l.drop (f - g) =
      (l.drop (2 * C₀ - 2 * C₀ / 3)).drop (f - g - (2 * C₀ - 2 * C₀ / 3)) := by
    intro l; rw [List.drop_drop]; congr 1; omega
  rw [e1 w', e1 w, hd]

theorem fullLegal_mid (hP : IsPisot β) {C₀ e f : ℕ} {w w' : List (Dig β)}
    (hs : BandSplit β C₀ w e f) (ha : AgreeThirds C₀ w w') (hl : LegalLF β w') :
    FullLegal β (mid e f w') := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨hlen, hg, he, hf, hf2, -, hzf⟩ := hs
  have hlen' : w'.length = 2 * C₀ := by rw [← ha.1]; exact hlen
  have hef : e ≤ f := by omega
  have hml : (mid e f w').length = f - e := by
    simp only [mid, List.length_drop, List.length_take, hlen']; omega
  refine fullLegal_of_padded hP ?_ ⟨by omega, ?_⟩
  · rw [← take_mid_drop (w := w') hef] at hl
    exact LegalLF.infix hβ hl
  · intro d hd
    rw [hml] at hd
    have e1 : (mid e f w').drop (f - e - g0 β) = (w'.take f).drop (f - g0 β) := by
      unfold mid; rw [List.drop_drop]; congr 1; omega
    rw [e1, drop_take_agree C₀ ha (g := g0 β) (by omega), hzf] at hd
    rw [List.eq_of_mem_replicate hd]
    rfl

theorem digitAt_zero_of_run (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {a C₀ e g : ℕ}
    (he : e ≤ 2 * C₀) (hz : ((bandAt β x a C₀).take e).drop (e - g) = List.replicate g 0)
    {i : ℕ} (hi1 : e - g ≤ i) (hi2 : i < e) : digitAt β x (a + i) = 0 := by
  have h1 : ((digitsLF β x a (2 * C₀)).take e).drop (e - g) = List.replicate g 0 := by
    have := congrArg (List.map Fin.val) hz
    rw [List.map_drop, List.map_take, map_val_bandAt hβ hx, List.map_replicate] at this
    simpa using this
  have h2 := congrArg (fun l => l[i - (e - g)]?) h1
  simp only [List.getElem?_drop, List.getElem?_take] at h2
  rw [show e - g + (i - (e - g)) = i by omega, if_pos hi2, getElem?_digitsLF _ _ _ _ (by omega),
    List.getElem?_replicate, if_pos (by omega)] at h2
  exact Option.some.inj h2

/-! ### The data of one input -/

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The part of a class shape seen by one input: the selected word, its split points `spl` and the
value factor `fac`. -/
def SelShape (M : Automaton (⌊β⌋₊ + 1) S) (p q C₀ : ℕ) (cls : WPair β → Finset (WPair β))
    (spl : Shp β → ℕ × ℕ) (sel : WPair β → List (Dig β)) (fac : ℕ) : Prop :=
  ∀ W sh, ShpOK M p q C₀ cls W sh →
    BandSplit β C₀ (sel W) (spl sh).1 (spl sh).2 ∧
    ∀ w' ∈ cls W, AgreeThirds C₀ (sel W) (sel w') ∧ LegalLF β (sel w') ∧
      (∀ U, MinImage (lowFirst M) β U →
        (lowFirst M).image U (mid (spl sh).1 (spl sh).2 (sel w')) =
          (lowFirst M).image U (mid (spl sh).1 (spl sh).2 (sel W))) ∧
      IsIntegral ℤ (sh.2.2.2.2 w') ∧
      valLF β (sel w') - valLF β (sel W) = fac * ((sh.2.2.2.2 w' : Fld β) : ℝ)

theorem selShape_fst {p q C₀ : ℕ} {cls : WPair β → Finset (WPair β)} :
    SelShape M p q C₀ cls (fun sh => (sh.1, sh.2.1)) Prod.fst p := by
  intro W sh h
  obtain ⟨h1, -, h3⟩ := h
  refine ⟨h1, fun w' hw' => ?_⟩
  obtain ⟨a1, -, l1, -, im, int, v1, -⟩ := h3 w' hw'
  exact ⟨a1, l1, fun U hU => (im U hU).1, int, v1⟩

theorem selShape_snd {p q C₀ : ℕ} {cls : WPair β → Finset (WPair β)} :
    SelShape M p q C₀ cls (fun sh => (sh.2.2.1, sh.2.2.2.1)) Prod.snd q := by
  intro W sh h
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨h2, fun w' hw' => ?_⟩
  obtain ⟨-, a2, -, l2, im, int, -, v2⟩ := h3 w' hw'
  exact ⟨a2, l2, fun U hU => (im U hU).2, int, v2⟩

section Sel

variable (Fr : PisotFrame (lowFirst M) β) (p q C₀ : ℕ) (ε₁ : ℝ)
  (cls : WPair β → Finset (WPair β)) (spl : Shp β → ℕ × ℕ) (sel : WPair β → List (Dig β))
  (Wf : ℕ → WPair β) (m : ℕ)

/-- The split points of the selected input at the centers `j < m`. -/
def spSel (j : ℕ) : Option (ℕ × ℕ) :=
  if j < m then (shp Fr p q C₀ ε₁ cls (Wf j)).map spl else none

/-- The middle chosen by the cycle power `c` at the center `j`. -/
def midC {P : ℕ} (j : ℕ) (c : Fin P) : List (Dig β) :=
  midOf (fun j => sel (cyc (cls (Wf j)) (Wf j) c)) (spSel Fr p q C₀ ε₁ cls spl Wf m) m j

/-- The base middle at the center `j`. -/
def mid0 (j : ℕ) : List (Dig β) :=
  midOf (fun j => sel (Wf j)) (spSel Fr p q C₀ ε₁ cls spl Wf m) m j

/-- The new band words for the choice `ω`. -/
def newW {P : ℕ} (ω : Fin m → Fin P) (j : ℕ) : List (Dig β) :=
  if h : j < m then sel (cyc (cls (Wf j)) (Wf j) (ω ⟨j, h⟩)) else sel (Wf j)

theorem midOf_some (w : ℕ → List (Dig β)) {j : ℕ} (hj : j < m) {sh : Shp β}
    (hsh : shp Fr p q C₀ ε₁ cls (Wf j) = some sh) :
    midOf w (spSel Fr p q C₀ ε₁ cls spl Wf m) m j = mid (spl sh).1 (spl sh).2 (w j) := by
  simp [midOf, spSel, hj, hsh]

theorem midOf_none (w : ℕ → List (Dig β)) {j : ℕ}
    (h : ¬ j < m ∨ shp Fr p q C₀ ε₁ cls (Wf j) = none) :
    midOf w (spSel Fr p q C₀ ε₁ cls spl Wf m) m j = [] := by
  rcases h with h | h
  · simp [midOf, h]
  · simp [midOf, spSel, h]

theorem midOf_congr {w w' : ℕ → List (Dig β)} {sp : ℕ → Option (ℕ × ℕ)} {j : ℕ}
    (h : w j = w' j) : midOf w sp m j = midOf w' sp m j := by
  unfold midOf
  rw [h]

variable {Fr p q C₀ ε₁ cls spl sel Wf m}

theorem spSel_le {fac : ℕ} (hsel : SelShape M p q C₀ cls spl sel fac) :
    ∀ j ef, spSel Fr p q C₀ ε₁ cls spl Wf m j = some ef → ef.1 ≤ ef.2 ∧ ef.2 ≤ 2 * C₀ := by
  intro j ef h
  unfold spSel at h
  split_ifs at h with hj
  rcases hsh : shp Fr p q C₀ ε₁ cls (Wf j) with _ | sh
  · rw [hsh] at h; cases h
  · rw [hsh] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨-, -, he, hf, hf2, -, -⟩ := (hsel _ _ (shp_ok Fr hsh)).1
    exact ⟨by omega, hf2⟩

theorem spSel_none_of_le {j : ℕ} (hj : m ≤ j) : spSel Fr p q C₀ ε₁ cls spl Wf m j = none := by
  simp only [spSel, if_neg (show ¬ j < m by omega)]

end Sel

/-! ### The changed input -/

set_option maxHeartbeats 1000000 in
/-- Paper, Appendix E, proof of `d:pisot-integer-change`: one changed input as a chain word. -/
theorem input_chain [Fact (IsIntegral ℤ β)] (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β)
    {p q C₀ : ℕ} {ε₁ : ℝ} {cls : WPair β → Finset (WPair β)} (hpart : IsBandPartition M p q C₀ cls)
    {spl : Shp β → ℕ × ℕ} {sel : WPair β → List (Dig β)} {fac : ℕ}
    (hsel : SelShape M p q C₀ cls spl sel fac) {H : ℕ} (I : Fin H → ℕ) {L Lc m R : ℕ}
    {a : ℕ → ℕ} {Wf : ℕ → WPair β} {P : ℕ} (ω : Fin m → Fin P) {u u' : ℕ} {t εr : ℝ}
    (hWf : ∀ j < m, sel (Wf j) = bandAt β (u : ℝ) (a j) C₀)
    (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1)) (hLc : Lc ≤ a 0) (hLR : L ≤ R)
    (hRa : R + Fr.z.length ≤ a 0) (hRT' : R + Fr.z.length ≤ max L (topPlace β (u : ℝ)) + 1)
    (htop : ∀ j < m, a j + 2 * C₀ < topPlace β (u : ℝ))
    (hLct : Lc < topPlace β (u : ℝ)) (hz : zAt Fr u R) (hag : UpperAgree β I Lc u)
    (hrem : ∀ x : ℕ, (x = u ∨ ∃ k, x = u + I k) →
      εr ≤ rh β (x : ℝ) 0 ∧ ∀ c ∈ caps β, εr ≤ |rh β (x : ℝ) 0 - c|)
    (ht : |t| < εr)
    (hu' : (u' : ℝ) = u + fac * ∑ j : Fin m,
      β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ) + t) :
    (∀ k, lowerWord β (u' + I k) L = lowerWord β (u + I k) L) ∧
      termHeight β S u' L = termHeight β S u L ∧ zAt Fr u' R ∧
      toLetters β (digitsLF β (u' : ℝ) L (R - L)) = toLetters β (digitsLF β (u : ℝ) L (R - L)) ∧
      R + Fr.z.length ≤ max L (topPlace β (u' : ℝ)) + 1 ∧
      (∀ j : Fin m, bandAt β (u' : ℝ) (a j) C₀ = sel (cyc (cls (Wf j)) (Wf j) (ω j))) ∧
      toLetters β (digitsLF β (u' : ℝ) (R + Fr.z.length)
          (termHeight β S u' L + 1 - (R + Fr.z.length))) =
        chainWord (pieceOf (u : ℝ) (R + Fr.z.length) (termHeight β S u L + 1) m a
            (spSel Fr p q C₀ ε₁ cls spl Wf m))
          (midC Fr p q C₀ ε₁ cls spl sel Wf m) m ω := by
  set sp := spSel Fr p q C₀ ε₁ cls spl Wf m with hsp
  have hspm : ∀ j, m ≤ j → sp j = none := fun j hj => spSel_none_of_le hj
  have hmem : ∀ j, Wf j ∈ cls (Wf j) := fun j => hpart.1 _
  have hsub : SubOK (u : ℝ) C₀ m a sp (newW cls sel Wf m ω) := by
    intro j hj
    rcases hsh : shp Fr p q C₀ ε₁ cls (Wf j) with _ | sh
    · left
      have hc := shp_none Fr hpart hsh
      refine ⟨by simp only [hsp, spSel, if_pos hj, hsh, Option.map_none], ?_⟩
      simp only [newW, dif_pos hj, hc, cyc_singleton]
      exact hWf j hj
    · right
      obtain ⟨hs, hcl⟩ := hsel _ _ (shp_ok Fr hsh)
      obtain ⟨ha, hl, -, -, -⟩ := hcl _ (cyc_mem (hmem j) (ω ⟨j, hj⟩))
      refine ⟨(spl sh).1, (spl sh).2, by simp [hsp, spSel, hj, hsh], ?_, ?_, ?_⟩
      · rw [← hWf j hj]; exact hs
      · rw [← hWf j hj]; simp only [newW, dif_pos hj]; exact ha
      · simp only [newW, dif_pos hj]; exact hl
  have hbs : bandShift β (u : ℝ) C₀ a (newW cls sel Wf m ω) m =
      fac * ∑ j : Fin m, β ^ a j * ((dlt Fr p q C₀ ε₁ cls (Wf j) (ω j) : Fld β) : ℝ) := by
    unfold bandShift
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => β ^ a j *
      (valLF β (newW cls sel Wf m ω j) - valLF β (bandAt β (u : ℝ) (a j) C₀))) m]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hWf j j.isLt]
    simp only [newW, dif_pos j.isLt, Fin.eta]
    unfold dlt
    rcases hsh : shp Fr p q C₀ ε₁ cls (Wf j) with _ | sh
    · have hc := shp_none Fr hpart hsh
      simp [hc, cyc_singleton]
    · have := ((hsel _ _ (shp_ok Fr hsh)).2 _ (cyc_mem (hmem j) (ω j))).2.2.2.2
      simp only
      rw [this]
      ring
  obtain ⟨hlow, hTH, hzat, hpre, hband, hchain⟩ := input_change hP Fr I hmono hLc hLR hRa hRT'
    htop hLct hz hag hsub hspm hrem ht (by rw [hbs]; exact hu')
  refine ⟨hlow, hTH, hzat, hpre, ?_, fun j => ?_, ?_⟩
  · have := hTH
    unfold termHeight at this
    omega
  · rw [hband j j.isLt]
    simp only [newW, dif_pos j.isLt, Fin.eta]
  · rw [hTH, hchain]
    refine chainWord_congr m _ ω (fun j _ => rfl) fun j => ?_
    exact midOf_congr m (by simp only [newW, dif_pos j.isLt, Fin.eta])

theorem lastT_succ_le {R₀ C₀ : ℕ} {a : ℕ → ℕ} {sp : ℕ → Option (ℕ × ℕ)} (hR : R₀ ≤ a 0)
    (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1))
    (hsp : ∀ j ef, sp j = some ef → ef.1 ≤ ef.2 ∧ ef.2 ≤ 2 * C₀) (j : ℕ) :
    lastT R₀ a sp (j + 1) ≤ a j + 2 * C₀ := by
  have h1 := lastT_le hR hmono hsp j
  show (match sp j with | some ef => a j + ef.2 | none => lastT R₀ a sp j) ≤ _
  rcases h : sp j with _ | ef
  · show lastT R₀ a sp j ≤ _
    omega
  · have := hsp j ef h
    show a j + ef.2 ≤ _
    omega

theorem toLetters_digitsLF_zero (x : ℝ) (k : ℕ) : toLetters β (digitsLF β x k 0) = [] := by
  simp [digitsLF, toLetters]

set_option maxHeartbeats 1000000 in
/-- Paper, Appendix E, proof of `d:pisot-integer-change`: the pieces and middles of one input
are admissible chain data. -/
theorem chainOK_input (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β) {p q C₀ : ℕ} {ε₁ : ℝ}
    {cls : WPair β → Finset (WPair β)} (hpart : IsBandPartition M p q C₀ cls)
    {spl : Shp β → ℕ × ℕ} {sel : WPair β → List (Dig β)} {fac : ℕ}
    (hsel : SelShape M p q C₀ cls spl sel fac) {L m R : ℕ} {a : ℕ → ℕ} {Wf : ℕ → WPair β}
    {P : ℕ} {u : ℕ} (hWf : ∀ j < m, sel (Wf j) = bandAt β (u : ℝ) (a j) C₀)
    (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1)) (hRa : R + Fr.z.length ≤ a 0)
    (hRT' : R + Fr.z.length ≤ max L (topPlace β (u : ℝ)) + 1)
    (htop : ∀ j < m, a j + 2 * C₀ < topPlace β (u : ℝ)) :
    PisotFrame.ChainOK (N := lowFirst M) (β := β)
      (pieceOf (u : ℝ) (R + Fr.z.length) (termHeight β S u L + 1) m a
        (spSel Fr p q C₀ ε₁ cls spl Wf m))
      (mid0 Fr p q C₀ ε₁ cls spl sel Wf m) (midC (P := P) Fr p q C₀ ε₁ cls spl sel Wf m) := by
  have hβ : 1 < β := hP.2.1
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  set sp := spSel Fr p q C₀ ε₁ cls spl Wf m with hsp
  set R₀ := R + Fr.z.length with hR₀
  set Top := termHeight β S u L + 1 with hTop
  have hsp' : ∀ j ef, sp j = some ef → ef.1 ≤ ef.2 ∧ ef.2 ≤ 2 * C₀ := spSel_le hsel
  have hmem : ∀ j, Wf j ∈ cls (Wf j) := fun j => hpart.1 _
  refine ⟨fun j => ?_, fun j c => ?_, fun j => ?_, fun j c U hU => ?_⟩
  · -- the pieces
    by_cases hjm : j < m
    · unfold pieceOf
      rw [pieceStart_eq j hjm.le]
      rcases hsh : shp Fr p q C₀ ε₁ cls (Wf j) with _ | sh
      · have hs : sPos R₀ Top m a sp j = lastT R₀ a sp j := by
          unfold sPos
          rw [if_pos hjm]
          simp [hsp, spSel, hjm, hsh]
        rw [hs, Nat.sub_self, toLetters_digitsLF_zero]
        exact fullLegal_nil β
      · have hs : sPos R₀ Top m a sp j = a j + (spl sh).1 := by
          unfold sPos
          rw [if_pos hjm]
          simp [hsp, spSel, hjm, hsh]
        rw [hs]
        have hbs := (hsel _ _ (shp_ok Fr hsh)).1
        rw [hWf j hjm] at hbs
        obtain ⟨-, hg, he, -, -, hze, -⟩ := hbs
        have hlt := lastT_le (show R₀ ≤ a 0 from hRa) hmono hsp' j
        refine fullLegal_digitsLF hP hu0 _ _ (by omega) fun i hi1 hi2 => ?_
        have := digitAt_zero_of_run hβ hu0 (by omega) hze (i := i - a j) (by omega) (by omega)
        rwa [show a j + (i - a j) = i by omega] at this
    · by_cases hjm' : j = m
      · subst hjm'
        unfold pieceOf
        rw [pieceStart_eq j le_rfl]
        have hs : sPos R₀ Top j a sp j = Top := by unfold sPos; rw [if_neg (lt_irrefl _)]
        rw [hs]
        have hlm : lastT R₀ a sp j ≤ max L (topPlace β (u : ℝ)) + 1 := by
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · rw [h0]; exact hRT'
          · have h1 := lastT_succ_le (show R₀ ≤ a 0 from hRa) hmono hsp' (j - 1)
            rw [show j - 1 + 1 = j by omega] at h1
            have h2 := htop (j - 1) (by omega)
            have := le_max_right L (topPlace β (u : ℝ))
            omega
        refine fullLegal_digitsLF hP hu0 _ _ ?_ fun i hi1 hi2 => ?_
        · rw [hTop]; unfold termHeight; omega
        · refine digitAt_eq_zero_of_lt hβ (K := topPlace β (u : ℝ))
            ((lt_pow_topPlace hβ _).trans_le (pow_le_pow_right₀ hβ.le (Nat.le_succ _))) ?_
          have := le_max_right L (topPlace β (u : ℝ))
          rw [hTop] at hi1
          unfold termHeight at hi1
          omega
      · have hj0 : j ≠ 0 := by omega
        unfold pieceOf
        have h1 : tPos R₀ Top m a sp (j - 1) = Top := by unfold tPos; rw [if_neg (by omega)]
        have h2 : sPos R₀ Top m a sp j = Top := by unfold sPos; rw [if_neg (by omega)]
        rw [if_neg hj0, h1, h2, Nat.sub_self, toLetters_digitsLF_zero]
        exact fullLegal_nil β
  · -- the chosen middles
    unfold midC
    by_cases hjm : j < m
    · rcases hsh : shp Fr p q C₀ ε₁ cls (Wf j) with _ | sh
      · rw [midOf_none Fr p q C₀ ε₁ cls spl Wf m _ (Or.inr hsh)]
        exact fullLegal_nil β
      · rw [midOf_some Fr p q C₀ ε₁ cls spl Wf m _ hjm hsh]
        obtain ⟨hs, hcl⟩ := hsel _ _ (shp_ok Fr hsh)
        obtain ⟨ha, hl, -, -, -⟩ := hcl _ (cyc_mem (hmem j) c)
        exact fullLegal_mid hP hs ha hl
    · rw [midOf_none Fr p q C₀ ε₁ cls spl Wf m _ (Or.inl hjm)]
      exact fullLegal_nil β
  · -- the base middles
    unfold mid0
    by_cases hjm : j < m
    · rcases hsh : shp Fr p q C₀ ε₁ cls (Wf j) with _ | sh
      · rw [midOf_none Fr p q C₀ ε₁ cls spl Wf m _ (Or.inr hsh)]
        exact fullLegal_nil β
      · rw [midOf_some Fr p q C₀ ε₁ cls spl Wf m _ hjm hsh]
        obtain ⟨hs, hcl⟩ := hsel _ _ (shp_ok Fr hsh)
        obtain ⟨ha, hl, -, -, -⟩ := hcl _ (hmem j)
        exact fullLegal_mid hP hs ha hl
    · rw [midOf_none Fr p q C₀ ε₁ cls spl Wf m _ (Or.inl hjm)]
      exact fullLegal_nil β
  · -- equal images
    unfold midC mid0
    by_cases hjm : j < m
    · rcases hsh : shp Fr p q C₀ ε₁ cls (Wf j) with _ | sh
      · rw [midOf_none Fr p q C₀ ε₁ cls spl Wf m _ (Or.inr hsh),
          midOf_none Fr p q C₀ ε₁ cls spl Wf m _ (Or.inr hsh)]
      · rw [midOf_some Fr p q C₀ ε₁ cls spl Wf m _ hjm hsh,
          midOf_some Fr p q C₀ ε₁ cls spl Wf m _ hjm hsh]
        obtain ⟨-, hcl⟩ := hsel _ _ (shp_ok Fr hsh)
        exact (hcl _ (cyc_mem (hmem j) c)).2.2.1 U hU
    · rw [midOf_none Fr p q C₀ ε₁ cls spl Wf m _ (Or.inl hjm),
        midOf_none Fr p q C₀ ε₁ cls spl Wf m _ (Or.inl hjm)]

end

end GelfondSarnak.Pisot
