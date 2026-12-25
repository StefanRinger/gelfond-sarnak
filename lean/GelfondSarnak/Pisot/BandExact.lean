import GelfondSarnak.Pisot.TrialHead
import GelfondSarnak.Pisot.Finiteness

/-!
# Exact band substitutions (Appendix E, proof of Proposition `d:pisot-integer-change`)

"The proposed band substitutions are now legal with the old exterior by their outer zero runs,
and they fit in each increment word by its common upper word. … The remaining error tending to zero
is absorbed into the lower remainder at zero, preserving its cap. They are therefore exactly the
greedy words at the integer arguments."

* `digitsFromTo_eq_of_legal`: a legal word `W` of length `K + 1` with `x − val(W)` in
  `[0, cap after W)` is the greedy word of `x` at the places `K, …, 0`, with remainder
  `x − val(W)` (from `greedy_of_legal`).
* `legal_zsplit`, `legal_replace`: a run `0^{g₀}` resets every reachable cap to `1`, so a middle
  between two such runs can be replaced by any legal middle, keeping legality and the final cap.
* `band_replace`: replacing the band of `x` at the places `[a, a + 2C₀)` by a legal word that agrees
  with it on the two outer thirds (which carry the zero runs) changes `x` by
  `β^a (val w' − val w)`, keeps every other digit, the remainder at cut zero and its cap.
* `multi_band`: the same for several disjoint bands at once; `rem_shift`: a small change of the
  remainder that stays below its cap keeps all digits.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ}

/-! ### Greedy digits from legal words -/

/-- The greedy word at the places `K, …, 0` is legal, its value plus the remainder at cut zero
is `x`, and the remainder lies below the final cap. -/
theorem greedy_expansion (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : x < β ^ (K + 1)) :
    Legal β (digitsFromTo β x K 0) ∧ x - hornerR β (digitsFromTo β x K 0) = rh β x 0 ∧
      rh β x 0 < capAfter β 1 (digitsFromTo β x K 0) := by
  have hp : 0 < β ^ (K + 1) := pow_pos (by linarith) _
  have hy0 : 0 ≤ x / β ^ (K + 1) := div_nonneg hx hp.le
  have hy1 : x / β ^ (K + 1) < 1 := (div_lt_one hp).2 hK
  have hg := greedyDigitsAt_eq hβ hx hK
  have hgd : greedyDigitsAt β x K =
      (List.range (K + 1)).map fun j => ⌊β * (betaMap β)^[j] (x / β ^ (K + 1))⌋₊ := rfl
  have hr : rh β x 0 = (betaMap β)^[K + 1] (x / β ^ (K + 1)) := by
    rw [rh_eq_iterate' hβ hx hK (Nat.zero_le _), Nat.sub_zero]
  refine ⟨legal_digitsFromTo hβ hx (Nat.zero_le _) hK, ?_, ?_⟩
  · have h := pow_mul_eq_horner_add (β := β) (by linarith) hy0 hy1 (K + 1)
    have hxy : β ^ (K + 1) * (x / β ^ (K + 1)) = x := by field_simp
    rw [hxy, ← hgd, hg] at h
    rw [hr]; linarith
  · rw [← hg, hgd, hr]
    exact iterate_lt_capAfter hβ (K + 1) _ 1 hy0 hy1 le_rfl

/-- Paper, Appendix C, `c:cap-reset` (completion intervals), in the form used for the band
substitutions: a legal word `W` of length `K + 1` with `x − val(W) ∈ [0, cap after W)` is the
greedy word of `x` at the places `K, …, 0`, and `x − val(W)` is the remainder at cut zero. -/
theorem digitsFromTo_eq_of_legal (hβ : 1 < β) {W : List ℕ} {K : ℕ} (hlen : W.length = K + 1)
    (hW : Legal β W) {x : ℝ} (h0 : 0 ≤ x - hornerR β W) (h1 : x - hornerR β W < capAfter β 1 W) :
    0 ≤ x ∧ x < β ^ (K + 1) ∧ digitsFromTo β x K 0 = W ∧ rh β x 0 = x - hornerR β W := by
  have hβ0 : 0 ≤ β := by linarith
  have hle := hornerR_add_capAfter_le hβ0 W 1 hW
  rw [hlen, mul_one] at hle
  have hxK : x < β ^ (K + 1) := by linarith
  have hx : 0 ≤ x := by linarith [hornerR_nonneg hβ0 W]
  have hp : 0 < β ^ (K + 1) := pow_pos (by linarith) _
  have hs0 : 0 ≤ x / β ^ (K + 1) := div_nonneg hx hp.le
  have hxs : β ^ W.length * (x / β ^ (K + 1)) = x := by
    rw [hlen]; field_simp
  obtain ⟨hdg, hit⟩ := greedy_of_legal hβ W 1 (x / β ^ (K + 1)) hs0 le_rfl hW
    (by rw [hxs]; exact h0) (by rw [hxs]; exact h1)
  refine ⟨hx, hxK, ?_, ?_⟩
  · refine List.ext_getElem (by simp [digitsFromTo, hlen]) fun j h1' h2' => ?_
    simp only [digitsFromTo, List.getElem_map, List.getElem_range]
    have hjK : j ≤ K := by simp [digitsFromTo] at h1'; omega
    rw [← digitAt_eq hβ hx (Nat.sub_le K j) hxK, show K - (K - j) = j by omega]
    have := hdg j h2'
    simpa [dg] using this
  · rw [rh_eq_iterate' hβ hx hxK (Nat.zero_le _), Nat.sub_zero]
    have := hit
    rw [hxs, hlen] at this
    exact this

/-- A small change of the remainder at cut zero that stays below its cap keeps all digits. -/
theorem rem_shift (hβ : 1 < β) {x t : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : x < β ^ (K + 1))
    (h0 : 0 ≤ rh β x 0 + t) (h1 : rh β x 0 + t < capAfter β 1 (digitsFromTo β x K 0)) :
    0 ≤ x + t ∧ x + t < β ^ (K + 1) ∧ digitsFromTo β (x + t) K 0 = digitsFromTo β x K 0 ∧
      rh β (x + t) 0 = rh β x 0 + t := by
  obtain ⟨hW, hval, -⟩ := greedy_expansion hβ hx hK
  have e : x + t - hornerR β (digitsFromTo β x K 0) = rh β x 0 + t := by linarith
  obtain ⟨h1', h2', h3', h4'⟩ := digitsFromTo_eq_of_legal hβ (K := K) (by simp [digitsFromTo]) hW
    (x := x + t) (by rw [e]; exact h0) (by rw [e]; exact h1)
  exact ⟨h1', h2', h3', by rw [h4', e]⟩

/-! ### Cap resets by runs of `g₀` zeros -/

/-- `0^{g₀}` read from a reachable cap is legal and resets the cap to `1`. -/
theorem zeros_reset (hP : IsPisot β) {c : ℝ} (hc : c ∈ caps β) :
    LegalFrom β c (List.replicate (g0 β) 0) ∧ capAfter β c (List.replicate (g0 β) 0) = 1 := by
  have hβ : 1 < β := hP.2.1
  obtain ⟨hc0, hc1⟩ := caps_mem hc
  refine ⟨legalFrom_zeros (by linarith) hc0 _, ?_⟩
  rw [capAfter_zeros hβ.le hc0.le hc1, min_eq_left (g0_spec hP c hc)]

theorem legal_zsplit (hP : IsPisot β) (X Y : List ℕ) :
    Legal β (X ++ List.replicate (g0 β) 0 ++ Y) ↔ Legal β X ∧ Legal β Y := by
  unfold Legal
  rw [legalFrom_append, legalFrom_append]
  constructor
  · rintro ⟨⟨hX, -⟩, hY⟩
    have hc : capAfter β 1 X ∈ caps β := ⟨X, hX, rfl⟩
    rw [capAfter_append, (zeros_reset hP hc).2] at hY
    exact ⟨hX, hY⟩
  · rintro ⟨hX, hY⟩
    have hc : capAfter β 1 X ∈ caps β := ⟨X, hX, rfl⟩
    refine ⟨⟨hX, (zeros_reset hP hc).1⟩, ?_⟩
    rw [capAfter_append, (zeros_reset hP hc).2]
    exact hY

theorem capAfter_zsplit (hP : IsPisot β) {X : List ℕ} (hX : Legal β X) (Y : List ℕ) :
    capAfter β 1 (X ++ List.replicate (g0 β) 0 ++ Y) = capAfter β 1 Y := by
  have hc : capAfter β 1 X ∈ caps β := ⟨X, hX, rfl⟩
  rw [capAfter_append, capAfter_append, (zeros_reset hP hc).2]

/-- Replacing the middle between two runs `0^{g₀}` by another legal middle keeps the word legal
and its final cap. -/
theorem legal_replace (hP : IsPisot β) {A T M M' Lo C : List ℕ}
    (h : Legal β (A ++ T ++ List.replicate (g0 β) 0 ++ M ++ List.replicate (g0 β) 0 ++ Lo ++ C))
    (hM' : Legal β M') :
    Legal β (A ++ T ++ List.replicate (g0 β) 0 ++ M' ++ List.replicate (g0 β) 0 ++ Lo ++ C) ∧
      capAfter β 1
          (A ++ T ++ List.replicate (g0 β) 0 ++ M' ++ List.replicate (g0 β) 0 ++ Lo ++ C) =
        capAfter β 1
          (A ++ T ++ List.replicate (g0 β) 0 ++ M ++ List.replicate (g0 β) 0 ++ Lo ++ C) := by
  have e : ∀ X : List ℕ,
      A ++ T ++ List.replicate (g0 β) 0 ++ X ++ List.replicate (g0 β) 0 ++ Lo ++ C =
        (A ++ T) ++ List.replicate (g0 β) 0 ++ (X ++ List.replicate (g0 β) 0 ++ (Lo ++ C)) := by
    intro X; simp only [List.append_assoc]
  rw [e M] at h
  rw [e M', e M]
  rw [legal_zsplit hP, legal_zsplit hP] at h
  refine ⟨(legal_zsplit hP _ _).2 ⟨h.1, (legal_zsplit hP _ _).2 ⟨hM', h.2.2⟩⟩, ?_⟩
  rw [capAfter_zsplit hP h.1, capAfter_zsplit hP h.1, capAfter_zsplit hP hM',
    capAfter_zsplit hP h.2.1]

/-- The middle between two zero runs of a legal word is legal. -/
theorem legal_mid_of (hP : IsPisot β) {T M Lo : List ℕ}
    (h : Legal β (T ++ List.replicate (g0 β) 0 ++ M ++ List.replicate (g0 β) 0 ++ Lo)) :
    Legal β M := by
  have e : T ++ List.replicate (g0 β) 0 ++ M ++ List.replicate (g0 β) 0 ++ Lo =
      T ++ List.replicate (g0 β) 0 ++ (M ++ List.replicate (g0 β) 0 ++ Lo) := by
    simp only [List.append_assoc]
  rw [e, legal_zsplit hP, legal_zsplit hP] at h
  exact h.2.1

/-! ### The five parts of a split band -/

theorem take_eq_take_append {α : Type} (w : List α) {i j : ℕ} (hij : i ≤ j) :
    w.take j = w.take i ++ (w.take j).drop i := by
  conv_lhs => rw [← List.take_append_drop i (w.take j)]
  rw [List.take_take, min_eq_left hij]

/-- A band split at `e`, `f` is `low ++ 0^{g₀} ++ core ++ 0^{g₀} ++ top`. -/
theorem band_parts {α : Type} (w : List α) {g e f : ℕ} (hge : g ≤ e) (hef : e ≤ f - g)
    (hgf : g ≤ f) :
    w = w.take (e - g) ++ (w.take e).drop (e - g) ++ (w.take (f - g)).drop e ++
      (w.take f).drop (f - g) ++ w.drop f := by
  have h := List.take_append_drop f w
  rw [take_eq_take_append w (show f - g ≤ f by omega)] at h
  rw [take_eq_take_append w (show e ≤ f - g from hef)] at h
  rw [take_eq_take_append w (show e - g ≤ e by omega)] at h
  simpa only [List.append_assoc] using h.symm

/-- On a split band, agreement on the outer thirds is agreement of the four outer parts. -/
theorem agree_parts {α : Type} {C₀ g e f : ℕ} {w w' : List α} (hag : AgreeThirds C₀ w w')
    (he : e ≤ 2 * C₀ / 3) (hf : 2 * C₀ - 2 * C₀ / 3 + g ≤ f) :
    w'.take (e - g) = w.take (e - g) ∧ (w'.take e).drop (e - g) = (w.take e).drop (e - g) ∧
      (w'.take f).drop (f - g) = (w.take f).drop (f - g) ∧ w'.drop f = w.drop f := by
  obtain ⟨-, ht, hd⟩ := hag
  set t := 2 * C₀ / 3
  set t' := 2 * C₀ - 2 * C₀ / 3
  have htake : ∀ i, i ≤ t → w'.take i = w.take i := by
    intro i hi
    rw [show w'.take i = (w'.take t).take i by rw [List.take_take, min_eq_left hi],
      show w.take i = (w.take t).take i by rw [List.take_take, min_eq_left hi], ht]
  have hdrop : ∀ i, t' ≤ i → w'.drop i = w.drop i := by
    intro i hi
    obtain ⟨d, rfl⟩ : ∃ d, i = t' + d := ⟨i - t', by omega⟩
    rw [← List.drop_drop, ← List.drop_drop, hd]
  refine ⟨htake _ (by omega), by rw [htake e he], ?_, hdrop f (by omega)⟩
  rw [List.drop_take, List.drop_take, hdrop (f - g) (by omega)]

/-! ### One band -/

variable (β) in
/-- The band of `x` at the places `[a, a + 2C₀)`, low first. -/
def bandAt (x : ℝ) (a C₀ : ℕ) : List (Dig β) := toLetters β (digitsLF β x a (2 * C₀))

theorem map_val_bandAt (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (a C₀ : ℕ) :
    (bandAt β x a C₀).map Fin.val = digitsLF β x a (2 * C₀) :=
  map_val_toLetters_digitsLF hβ hx a (2 * C₀)

theorem getElem_digitsLF (x : ℝ) (m n i : ℕ) (hi : i < (digitsLF β x m n).length) :
    (digitsLF β x m n)[i] = digitAt β x (m + i) := by
  simp [digitsLF]

theorem digitAt_eq_zero_of_lt (hβ : 1 < β) {x : ℝ} {K i : ℕ} (hK : x < β ^ (K + 1))
    (hi : K + 1 ≤ i) : digitAt β x i = 0 := by
  refine digitAt_eq_zero hβ ?_
  by_contra h
  push Not at h
  have := pow_le_of_lt_topPlace (β := β) (x := x) (K := K + 1) (by omega)
  linarith

set_option maxHeartbeats 1000000 in
/-- Paper, Appendix E, proof of `d:pisot-integer-change` ("legal with the old exterior by their
outer zero runs"): replacing the band of `x` at `[a, a + 2C₀)` by a legal word `w'` agreeing with
it on the outer thirds (where the band has its zero runs) gives the greedy expansion of
`x + β^a (val w' − val w)`, with the same remainder at cut zero and the same final cap. -/
theorem band_replace (hP : IsPisot β) {x : ℝ} (hx : 0 ≤ x) {K a C₀ e f : ℕ}
    (hK : x < β ^ (K + 1)) (haK : a + 2 * C₀ ≤ K + 1) {w' : List (Dig β)}
    (hsp : BandSplit β C₀ (bandAt β x a C₀) e f) (hag : AgreeThirds C₀ (bandAt β x a C₀) w')
    (hl : LegalLF β w') :
    0 ≤ x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀)) ∧
      x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀)) < β ^ (K + 1) ∧
      rh β (x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀))) 0 = rh β x 0 ∧
      capAfter β 1 (digitsFromTo β (x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀))) K 0) =
        capAfter β 1 (digitsFromTo β x K 0) ∧
      (∀ i, i < a → digitAt β (x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀))) i =
        digitAt β x i) ∧
      (∀ i, a + 2 * C₀ ≤ i → digitAt β (x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀))) i =
        digitAt β x i) ∧
      digitsLF β (x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀))) a (2 * C₀) =
        w'.map Fin.val := by
  have hβ : 1 < β := hP.2.1
  set w := bandAt β x a C₀ with hw
  set x' := x + β ^ a * (valLF β w' - valLF β w) with hx'
  obtain ⟨hlen, hge, het, hft, hf2, hz1, hz2⟩ := hsp
  have hlen' : w'.length = 2 * C₀ := hag.1 ▸ hlen
  set g := g0 β
  have hef : e ≤ f - g := by omega
  obtain ⟨p1, p2, p3, p4⟩ := agree_parts hag het hft
  -- the five parts
  have hW := band_parts w hge hef (by omega)
  have hW' := band_parts w' hge hef (by omega)
  rw [p1, p2, p3, p4] at hW'
  rw [hz1, hz2] at hW hW'
  set lo := digitsLF β x 0 a
  set up := digitsLF β x (a + 2 * C₀) (K + 1 - (a + 2 * C₀))
  have hsplit : digitsLF β x 0 (K + 1) = lo ++ w.map Fin.val ++ up := by
    rw [map_val_bandAt hβ hx, show K + 1 = a + (2 * C₀ + (K + 1 - (a + 2 * C₀))) by omega,
      digitsLF_add, digitsLF_add, zero_add, List.append_assoc]
  have hrd : ∀ y : ℝ, (digitsFromTo β y K 0).reverse = digitsLF β y 0 (K + 1) := by
    intro y
    have := reverse_digitsFromTo (β := β) y (K := K) (L := 0) (Nat.zero_le _)
    rwa [Nat.sub_zero] at this
  have hrev : digitsFromTo β x K 0 = (lo ++ w.map Fin.val ++ up).reverse := by
    rw [← hsplit, ← hrd, List.reverse_reverse]
  obtain ⟨hleg, hval, hcap⟩ := greedy_expansion hβ hx hK
  obtain ⟨hr0, -⟩ := rh_mem hβ hx 0
  -- the reversed parts
  set Z : List ℕ := List.replicate g 0 with hZ
  have hZd : (List.replicate g (0 : Dig β)).map Fin.val = Z := by simp [hZ]
  set T := ((w.drop f).map Fin.val).reverse
  set Lo := ((w.take (e - g)).map Fin.val).reverse
  set Mi := (((w.take (f - g)).drop e).map Fin.val).reverse
  set Mi' := (((w'.take (f - g)).drop e).map Fin.val).reverse
  have hbr : (w.map Fin.val).reverse = T ++ Z ++ Mi ++ Z ++ Lo := by
    conv_lhs => rw [hW]
    simp only [List.map_append, List.reverse_append, hZd, hZ, List.reverse_replicate, T, Lo, Mi,
      List.append_assoc]
  have hbr' : (w'.map Fin.val).reverse = T ++ Z ++ Mi' ++ Z ++ Lo := by
    conv_lhs => rw [hW']
    simp only [List.map_append, List.reverse_append, hZd, hZ, List.reverse_replicate, T, Lo, Mi',
      List.append_assoc]
  have hWx : digitsFromTo β x K 0 = up.reverse ++ T ++ Z ++ Mi ++ Z ++ Lo ++ lo.reverse := by
    rw [hrev, List.reverse_append, List.reverse_append, hbr]
    simp only [List.append_assoc]
  set W' := up.reverse ++ T ++ Z ++ Mi' ++ Z ++ Lo ++ lo.reverse with hW'def
  have hlM' : Legal β Mi' := by
    have := hl
    unfold LegalLF at this
    rw [hbr'] at this
    exact legal_mid_of hP this
  rw [hWx] at hleg hval hcap
  obtain ⟨hlegW', hcapW'⟩ := legal_replace hP hleg hlM'
  -- values
  have hvw : valLF β w = hornerR β (T ++ Z ++ Mi ++ Z ++ Lo) := by
    rw [valLF_eq_hornerR, hbr]
  have hvw' : valLF β w' = hornerR β (T ++ Z ++ Mi' ++ Z ++ Lo) := by
    rw [valLF_eq_hornerR, hbr']
  have hlenb : (T ++ Z ++ Mi ++ Z ++ Lo).length = (T ++ Z ++ Mi' ++ Z ++ Lo).length := by
    rw [← hbr, ← hbr']; simp [hlen, hlen']
  have hlo : lo.reverse.length = a := by simp [lo]
  have h3 : ∀ A B C : List ℕ, hornerR β (A ++ B ++ C) =
      hornerR β A * β ^ (B.length + C.length) + hornerR β B * β ^ C.length + hornerR β C := by
    intro A B C
    rw [hornerR_append', hornerR_append', pow_add]; ring
  have hhorn : hornerR β W' - hornerR β (up.reverse ++ T ++ Z ++ Mi ++ Z ++ Lo ++ lo.reverse) =
      β ^ a * (valLF β w' - valLF β w) := by
    have e2 : up.reverse ++ T ++ Z ++ Mi ++ Z ++ Lo ++ lo.reverse =
        up.reverse ++ (T ++ Z ++ Mi ++ Z ++ Lo) ++ lo.reverse := by simp only [List.append_assoc]
    have e3 : W' = up.reverse ++ (T ++ Z ++ Mi' ++ Z ++ Lo) ++ lo.reverse := by
      simp only [hW'def, List.append_assoc]
    rw [e2, e3, h3 up.reverse (T ++ Z ++ Mi' ++ Z ++ Lo) lo.reverse,
      h3 up.reverse (T ++ Z ++ Mi ++ Z ++ Lo) lo.reverse, hlo, hvw, hvw', hlenb]
    ring
  have hlenW' : W'.length = K + 1 := by
    have : (digitsFromTo β x K 0).length = K + 1 := by simp [digitsFromTo]
    rw [hWx] at this
    rw [← this]
    simp only [hW'def, List.length_append]
    have h1 : Mi'.length = Mi.length := by
      have := hlenb; simp only [List.length_append] at this; omega
    omega
  have hx'W : x' - hornerR β W' = rh β x 0 := by
    rw [hx']; linarith
  obtain ⟨hx'0, hx'K, hdW', hrh'⟩ := digitsFromTo_eq_of_legal hβ hlenW' hlegW'
    (x := x') (by rw [hx'W]; exact hr0) (by rw [hx'W, hcapW']; exact hcap)
  -- the digits of `x'`
  have hsplit' : digitsLF β x' 0 (K + 1) = lo ++ w'.map Fin.val ++ up := by
    rw [← hrd, hdW', hW'def]
    rw [show lo ++ w'.map Fin.val ++ up = (up.reverse ++ (w'.map Fin.val).reverse ++
      lo.reverse).reverse by simp, hbr']
    simp only [List.append_assoc]
  have hsplit'' : digitsLF β x' 0 (K + 1) = digitsLF β x' 0 a ++ digitsLF β x' a (2 * C₀) ++
      digitsLF β x' (a + 2 * C₀) (K + 1 - (a + 2 * C₀)) := by
    rw [show K + 1 = a + (2 * C₀ + (K + 1 - (a + 2 * C₀))) by omega, digitsLF_add, digitsLF_add,
      zero_add, List.append_assoc]
    congr 3 <;> omega
  rw [hsplit''] at hsplit'
  have hl1 : (digitsLF β x' 0 a).length = lo.length := by simp [lo]
  have hl2 : (digitsLF β x' a (2 * C₀)).length = (w'.map Fin.val).length := by simp [hlen']
  obtain ⟨hA, hBC⟩ := List.append_inj (by simpa only [List.append_assoc] using hsplit') hl1
  obtain ⟨hB, hC⟩ := List.append_inj hBC hl2
  refine ⟨hx'0, hx'K, by rw [hrh', hx'W], by rw [hdW', hcapW', hWx], ?_, ?_, hB⟩
  · intro i hi
    have h1 := congrArg (fun l => l[i]?) hA
    simp only [lo, digitsLF, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.some.injEq, zero_add] at h1
    exact h1
  · intro i hi
    by_cases hiK : i ≤ K
    · have h1 := congrArg (fun l => l[i - (a + 2 * C₀)]?) hC
      have hlt : i - (a + 2 * C₀) < K + 1 - (a + 2 * C₀) := by omega
      simp only [up, digitsLF, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
        Option.some.injEq] at h1
      rwa [show a + 2 * C₀ + (i - (a + 2 * C₀)) = i by omega] at h1
    · rw [digitAt_eq_zero_of_lt hβ hx'K (by omega), digitAt_eq_zero_of_lt hβ hK (by omega)]

/-- `band_replace`, allowing also the trivial substitution `w' = w`. -/
theorem band_replace' (hP : IsPisot β) {x : ℝ} (hx : 0 ≤ x) {K a C₀ : ℕ}
    (hK : x < β ^ (K + 1)) (haK : a + 2 * C₀ ≤ K + 1) {w' : List (Dig β)}
    (hok : w' = bandAt β x a C₀ ∨ ((∃ e f, BandSplit β C₀ (bandAt β x a C₀) e f) ∧
      AgreeThirds C₀ (bandAt β x a C₀) w' ∧ LegalLF β w')) :
    0 ≤ x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀)) ∧
      x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀)) < β ^ (K + 1) ∧
      rh β (x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀))) 0 = rh β x 0 ∧
      capAfter β 1 (digitsFromTo β (x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀))) K 0) =
        capAfter β 1 (digitsFromTo β x K 0) ∧
      (∀ i, i < a → digitAt β (x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀))) i =
        digitAt β x i) ∧
      (∀ i, a + 2 * C₀ ≤ i → digitAt β (x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀))) i =
        digitAt β x i) ∧
      digitsLF β (x + β ^ a * (valLF β w' - valLF β (bandAt β x a C₀))) a (2 * C₀) =
        w'.map Fin.val := by
  rcases hok with rfl | ⟨⟨e, f, hsp⟩, hag, hl⟩
  · simp only [sub_self, mul_zero, add_zero]
    exact ⟨hx, hK, trivial, trivial, fun _ _ => trivial, fun _ _ => trivial,
      (map_val_bandAt hP.2.1 hx a C₀).symm⟩
  · exact band_replace hP hx hK haK hsp hag hl

/-! ### Several bands -/

variable (β) in
/-- The total change of the band substitutions `w' j` at the places `[a j, a j + 2C₀)`, `j < m`. -/
def bandShift (x : ℝ) (C₀ : ℕ) (a : ℕ → ℕ) (w' : ℕ → List (Dig β)) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, β ^ a j * (valLF β (w' j) - valLF β (bandAt β x (a j) C₀))

theorem lt_bands {a : ℕ → ℕ} {C₀ : ℕ} (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1)) {j j' : ℕ}
    (hjj' : j < j') : a j + 2 * C₀ ≤ a j' := by
  induction j' with
  | zero => omega
  | succ j' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjj' with h | h
    · have := ih h; have := hmono j'; omega
    · subst h; exact hmono j

/-- Paper, Appendix E, proof of `d:pisot-integer-change`: several disjoint band substitutions at
once. All other digits, the remainder at cut zero and its cap are unchanged. -/
theorem multi_band (hP : IsPisot β) {x : ℝ} (hx : 0 ≤ x) {K C₀ : ℕ} (hK : x < β ^ (K + 1))
    (a : ℕ → ℕ) (w' : ℕ → List (Dig β)) (m : ℕ)
    (hmono : ∀ j, a j + 2 * C₀ ≤ a (j + 1)) (htop : ∀ j < m, a j + 2 * C₀ ≤ K + 1)
    (hok : ∀ j < m, w' j = bandAt β x (a j) C₀ ∨
      ((∃ e f, BandSplit β C₀ (bandAt β x (a j) C₀) e f) ∧
        AgreeThirds C₀ (bandAt β x (a j) C₀) (w' j) ∧ LegalLF β (w' j))) :
    0 ≤ x + bandShift β x C₀ a w' m ∧ x + bandShift β x C₀ a w' m < β ^ (K + 1) ∧
      rh β (x + bandShift β x C₀ a w' m) 0 = rh β x 0 ∧
      capAfter β 1 (digitsFromTo β (x + bandShift β x C₀ a w' m) K 0) =
        capAfter β 1 (digitsFromTo β x K 0) ∧
      (∀ i, (∀ j < m, i < a j ∨ a j + 2 * C₀ ≤ i) →
        digitAt β (x + bandShift β x C₀ a w' m) i = digitAt β x i) ∧
      ∀ j < m, digitsLF β (x + bandShift β x C₀ a w' m) (a j) (2 * C₀) = (w' j).map Fin.val := by
  induction m with
  | zero => simp [bandShift, hx, hK]
  | succ m ih =>
    obtain ⟨h0, hK', hrh, hcap, hout, hin⟩ := ih (fun j hj => htop j (by omega))
      (fun j hj => hok j (by omega))
    set y := x + bandShift β x C₀ a w' m with hy
    have hband : bandAt β y (a m) C₀ = bandAt β x (a m) C₀ := by
      unfold bandAt
      congr 1
      unfold digitsLF
      refine List.map_congr_left fun i _ => hout _ fun j hj => Or.inr ?_
      have := lt_bands hmono hj
      omega
    have hok' := hok m (by omega)
    rw [← hband] at hok'
    obtain ⟨g0', g1', g2', g3', g4', g5', g6'⟩ :=
      band_replace' hP h0 hK' (htop m (by omega)) hok'
    have hsum : x + bandShift β x C₀ a w' (m + 1) =
        y + β ^ a m * (valLF β (w' m) - valLF β (bandAt β y (a m) C₀)) := by
      rw [hband, hy]
      simp only [bandShift, Finset.sum_range_succ]
      ring
    rw [hsum]
    refine ⟨g0', g1', by rw [g2', hrh], by rw [g3', hcap], ?_, ?_⟩
    · intro i hi
      rcases hi m (by omega) with h | h
      · rw [g4' i h]; exact hout i fun j hj => hi j (by omega)
      · rw [g5' i h]; exact hout i fun j hj => hi j (by omega)
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · rw [← hin j h]
        unfold digitsLF
        refine List.map_congr_left fun i hi => g4' _ ?_
        have := lt_bands hmono h
        rw [List.mem_range] at hi
        omega
      · subst h; exact g6'

end

end GelfondSarnak.Pisot
