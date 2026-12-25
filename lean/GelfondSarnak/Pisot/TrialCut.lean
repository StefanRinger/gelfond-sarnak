import GelfondSarnak.Pisot.ResetBox
import GelfondSarnak.Pisot.BandExact
import GelfondSarnak.Pisot.Represent

/-!
# Protected cuts (Appendix E, proof of Lemma `d:pisot-trial`, "Protecting the other input")

"A protected cut for the second machine is an open box at height `j + B₀` fixing `r_j` in a compact
subinterval of `(0, c_min)` and forcing a fixed reset immediately below `j`. Under a small
displacement its reset persists and the change in `r_j` is minus the physical displacement times
`β^{B₀}`. … A stable displacement alone therefore leaves `r_j` unchanged."

For real inputs, with the reset box of `resetBox` (height `h`, cut `h − J₀`):

* `ResetData`: the data and conclusions of `resetBox` for a reset word `ω`, with its centre
  `ctr = p(t + vβ^{−J₀})`; `NearBox D x h c ε'`: the point `p_h(x)` lies within `ε'` of `ctr + c`.
* `ResetData.tiny`: a displacement `s ≥ 0` whose physical point `p(s/β^h)` is below `ε/2` keeps the
  high word, moves the remainder by `s/β^{h−J₀}`, keeps the reset and every digit at the places
  `≥ h − J₀`.
* `ResetData.lattice`: a displacement with `s/β^h = ∑ c'_k β^k` and `p(s/β^h)` within `ε/2` of the
  integer vector `c'` moves the high word by `β^{J₀} s/β^h`, keeps the remainder, the reset and
  every digit below the cut.
* the band consequences: digit agreement on the outer thirds gives `AgreeThirds`, and equal upper
  words above the band together with equal remainders below it give the value change
  `val(band y) − val(band x) = (y − x)/β^{k−C₀}` (`valLF_band_sub`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ}

/-! ### Digits above and below a cut -/

/-- Adding `δ ≥ 0` below the cap of the high word keeps every digit at the places `≥ h`. -/
theorem high_add (hβ : 1 < β) {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (h : ℕ)
    (hcap : rh β x h + δ / β ^ h < capAfter β 1 (highDigits β x h)) {i : ℕ} (hi : h ≤ i) :
    digitAt β (x + δ) i = digitAt β x i := by
  have hβ0 : 0 < β := by linarith
  set K := topIdx β x h with hKdef
  set w := highDigits β x h with hw
  have hhK : h ≤ K := le_max_left _ _
  have hlen : w.length = K + 1 - h := length_highDigits x h
  have hph : β ^ (K + 1) = β ^ w.length * β ^ h := by
    rw [hlen, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hpK : 0 < β ^ (K + 1) := pow_pos hβ0 _
  have hph0 : 0 < β ^ h := pow_pos hβ0 _
  have hs0 : 0 ≤ (x + δ) / β ^ (K + 1) := div_nonneg (by linarith) hpK.le
  have hval : β ^ w.length * ((x + δ) / β ^ (K + 1)) - hornerR β w = rh β x h + δ / β ^ h := by
    rw [hph]
    have : rh β x h = x / β ^ h - hornerR β w := rfl
    rw [this]
    field_simp
    ring
  have hr0 := (rh_mem hβ hx h).1
  have hleg : LegalFrom β 1 w := legal_highDigits hβ hx h
  have hg := greedy_of_legal hβ w 1 ((x + δ) / β ^ (K + 1)) hs0 le_rfl hleg
    (by rw [hval]; positivity) (by rw [hval]; exact hcap)
  have hle := hornerR_add_capAfter_le hβ0.le w 1 hleg
  have hxK : x + δ < β ^ (K + 1) := by
    have h1 : (x + δ) / β ^ h < β ^ w.length := by
      have : (x + δ) / β ^ h = hornerR β w + (rh β x h + δ / β ^ h) := by
        rw [← hval, hph]; field_simp; ring
      rw [this]; linarith
    rw [div_lt_iff₀ hph0] at h1
    rw [hph]; linarith
  have hxK' : x < β ^ (K + 1) := lt_pow_topIdx hβ x h
  by_cases hiK : i ≤ K
  · have e1 := digitAt_eq hβ (by linarith : 0 ≤ x + δ) hiK hxK
    have hj : K - i < w.length := by rw [hlen]; omega
    have h2 := hg.1 (K - i) hj
    rw [← e1]
    unfold dg at h2
    rw [h2]
    simp only [hw, highDigits, digitsFromTo, List.get_eq_getElem, List.getElem_map,
      List.getElem_range]
    rw [← hKdef, show K - (K - i) = i by omega]
  · rw [digitAt_eq_zero_of_lt hβ hxK (by omega), digitAt_eq_zero_of_lt hβ hxK' (by omega)]

/-- Equal remainders at a cut give equal digits below it. -/
theorem low_eq_of_rh_eq (hβ : 1 < β) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {h : ℕ}
    (hr : rh β x h = rh β y h) {i : ℕ} (hi : i < h) : digitAt β x i = digitAt β y i := by
  rw [digitAt_eq_dg hβ hx hi, digitAt_eq_dg hβ hy hi, hr]

/-- Equal remainders at a cut give equal remainders at every lower cut. -/
theorem rh_eq_of_le (hβ : 1 < β) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {h a : ℕ}
    (hr : rh β x h = rh β y h) (ha : a ≤ h) : rh β x a = rh β y a := by
  have e1 := rh_sub hβ hx (h := h) (J := h - a) (Nat.sub_le h a)
  have e2 := rh_sub hβ hy (h := h) (J := h - a) (Nat.sub_le h a)
  rw [show h - (h - a) = a by omega] at e1 e2
  rw [e1, e2, hr]

/-- Equal digits at the places `≥ m` give equal high words. -/
theorem Yh_eq_of_digits (hβ : 1 < β) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {m : ℕ}
    (hd : ∀ i, m ≤ i → digitAt β x i = digitAt β y i) : Yh β x m = Yh β y m := by
  set N := (topIdx β x m + 1 - m) + (topIdx β y m + 1 - m)
  rw [← sum_digits_eq_Yh hβ hx m N (by omega), ← sum_digits_eq_Yh hβ hy m N (by omega)]
  exact Finset.sum_congr rfl fun i _ => by rw [hd (m + i) (by omega)]

/-! ### Band words -/

theorem bandWord_eq_bandAt (x : ℝ) (k C₀ : ℕ) : bandWord β x k C₀ = bandAt β x (k - C₀) C₀ := rfl

/-- The value of the band word: `val(band x) = Y_{k−C₀}(x) − β^{2C₀} Y_{k+C₀}(x)`. -/
theorem valLF_bandWord (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {k C₀ : ℕ} (hk : C₀ ≤ k) :
    valLF β (bandWord β x k C₀) = Yh β x (k - C₀) - β ^ (2 * C₀) * Yh β x (k + C₀) := by
  unfold bandWord
  rw [valLF_toLetters_digitsLF hβ hx]
  set N := (topIdx β x (k - C₀) + 1 - (k - C₀)) + (topIdx β x (k + C₀) + 1 - (k + C₀))
  rw [← sum_digits_eq_Yh hβ hx (k - C₀) (2 * C₀ + N) (by omega),
    ← sum_digits_eq_Yh hβ hx (k + C₀) N (by omega), Finset.sum_range_add, Finset.mul_sum]
  have : ∀ i ∈ Finset.range N, (digitAt β x (k - C₀ + (2 * C₀ + i)) : ℝ) * β ^ (2 * C₀ + i) =
      β ^ (2 * C₀) * ((digitAt β x (k + C₀ + i) : ℝ) * β ^ i) := by
    intro i _
    rw [show k - C₀ + (2 * C₀ + i) = k + C₀ + i by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl this]
  ring

/-- Paper, Appendix E, (d:coding-difference) for band words: with equal high words above the band
and equal remainders below it, the band value changes by `(y − x)/β^{k−C₀}`. -/
theorem valLF_band_sub (hβ : 1 < β) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k C₀ : ℕ} (hk : C₀ ≤ k)
    (hY : Yh β y (k + C₀) = Yh β x (k + C₀)) (hr : rh β y (k - C₀) = rh β x (k - C₀)) :
    valLF β (bandWord β y k C₀) - valLF β (bandWord β x k C₀) = (y - x) / β ^ (k - C₀) := by
  rw [valLF_bandWord hβ hy hk, valLF_bandWord hβ hx hk, hY]
  have ey := eq_pow_mul_Yh_add hβ y (k - C₀)
  have ex := eq_pow_mul_Yh_add hβ x (k - C₀)
  have hp : β ^ (k - C₀) ≠ 0 := pow_ne_zero _ (by linarith)
  rw [eq_div_iff hp]
  rw [hr] at ey
  linear_combination ex - ey

theorem length_bandWord (x : ℝ) (k C₀ : ℕ) : (bandWord β x k C₀).length = 2 * C₀ := by
  simp [bandWord, digitsLF]

theorem getElem_bandWord (x : ℝ) (k C₀ i : ℕ) (hi : i < (bandWord β x k C₀).length) :
    (bandWord β x k C₀)[i] = digitLetter ⌊β⌋₊ (digitAt β x (k - C₀ + i)) := by
  simp [bandWord, toLetters, digitsLF]

/-- A band word of a nonnegative input is legal. -/
theorem legalLF_bandWord (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (k C₀ : ℕ) :
    LegalLF β (bandWord β x k C₀) := by
  set m := k - C₀
  set n := 2 * C₀
  set K := max (m + n) (topPlace β x) with hKdef
  have hK : x < β ^ (K + 1) :=
    (lt_pow_topPlace hβ x).trans_le (pow_le_pow_right₀ hβ.le (by omega))
  have hfull : LegalLF β (toLetters β (digitsLF β x 0 (K + 1))) := by
    unfold LegalLF
    rw [map_val_toLetters_digitsLF hβ hx]
    have e := reverse_digitsFromTo (β := β) x (K := K) (L := 0) (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    rw [← e, List.reverse_reverse]
    exact legal_digitsFromTo hβ hx (Nat.zero_le _) hK
  rw [show K + 1 = m + (n + (K + 1 - m - n)) by omega, digitsLF_add, digitsLF_add, zero_add,
    toLetters_append, toLetters_append, ← List.append_assoc] at hfull
  exact hfull.infix hβ

/-- Digit agreement on the two outer thirds of the band gives `AgreeThirds`. -/
theorem agreeThirds_bandWord {x y : ℝ} {k C₀ : ℕ}
    (hlo : ∀ i, i < 2 * C₀ / 3 → digitAt β x (k - C₀ + i) = digitAt β y (k - C₀ + i))
    (hhi : ∀ i, 2 * C₀ - 2 * C₀ / 3 ≤ i → i < 2 * C₀ →
      digitAt β x (k - C₀ + i) = digitAt β y (k - C₀ + i)) :
    AgreeThirds C₀ (bandWord β x k C₀) (bandWord β y k C₀) := by
  refine ⟨by rw [length_bandWord, length_bandWord], ?_, ?_⟩
  · refine List.ext_getElem (by simp [length_bandWord]) fun i h1 h2 => ?_
    simp only [List.getElem_take]
    rw [getElem_bandWord, getElem_bandWord, hlo i (by simp [length_bandWord] at h1; omega)]
  · refine List.ext_getElem (by simp [length_bandWord]) fun i h1 h2 => ?_
    simp only [List.getElem_drop]
    simp only [List.length_drop, length_bandWord] at h1
    rw [getElem_bandWord, getElem_bandWord, hhi _ (by omega) (by omega)]

/-! ### Reset boxes as data -/

variable [Fact (IsIntegral ℤ β)]

/-- The data and the conclusions of the reset box `resetBox` for the reset word `ω`. -/
structure ResetData (β : ℝ) [Fact (IsIntegral ℤ β)] (ω : List ℕ) where
  K : ℕ
  J₀ : ℕ
  t : ℝ
  v : ℝ
  ε : ℝ
  hJ₀ : 0 < J₀
  hε : 0 < ε
  hv : 0 < v
  hvc : ∀ c ∈ caps β, 2 * v < c
  ht : t ∈ ZInv β
  box : ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
    (∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
    Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
    v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v ∧
    ∀ j (hj : j < (List.replicate K 0 ++ ω).length),
      dg β (rh β x (h - J₀)) j = (List.replicate K 0 ++ ω).get ⟨j, hj⟩

theorem exists_resetData (hW : WeakFiniteness) (hP : IsPisot β) {ω : List ℕ} (hω : Legal β ω) :
    Nonempty (ResetData β ω) := by
  obtain ⟨K, J₀, t, v, ε, hJ₀, hε, hv, hvc, ht, hbox⟩ := resetBox hW hP hω
  exact ⟨⟨K, J₀, t, v, ε, hJ₀, hε, hv, hvc, ht, hbox⟩⟩

namespace ResetData

variable {ω : List ℕ} (D : ResetData β ω)

/-- The centre `p(t + vβ^{−J₀})` of the box. -/
def ctr : Fin (dimP β) → ℝ := physPoint β (-(D.t + D.v / β ^ D.J₀))

/-- `p_h(x)` lies within `ε'` of `ctr + c`. -/
def NearBox (x : ℝ) (h : ℕ) (c : Fin (dimP β) → ℤ) (ε' : ℝ) : Prop :=
  ∀ k, |physPoint β (-(x / β ^ h)) k - D.ctr k - c k| < ε'

theorem physPoint_add_div (x s : ℝ) (h : ℕ) (k : Fin (dimP β)) :
    physPoint β (-((x + s) / β ^ h)) k = physPoint β (-(x / β ^ h)) k - physPoint β (s / β ^ h) k := by
  unfold physPoint
  rw [add_div]
  ring

/-- The conclusions of the box. -/
theorem spec {x : ℝ} (hx : 0 ≤ x) {h : ℕ} (hh : D.J₀ ≤ h) {c : Fin (dimP β) → ℤ}
    (hb : D.NearBox x h c D.ε) :
    Yh β x (h - D.J₀) = β ^ D.J₀ * (D.t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
      D.v / 2 < rh β x (h - D.J₀) ∧ rh β x (h - D.J₀) < 2 * D.v ∧
      ∀ j (hj : j < (List.replicate D.K 0 ++ ω).length),
        dg β (rh β x (h - D.J₀)) j = (List.replicate D.K 0 ++ ω).get ⟨j, hj⟩ :=
  D.box x hx h hh c hb

/-- The reset below the cut: the digits at the places `h − J₀ − 1 − j`, `j < K + |ω|`, are
`(0^K ω)_j`. -/
theorem reset_digits (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {h : ℕ} (hh : D.J₀ ≤ h)
    {c : Fin (dimP β) → ℤ} (hb : D.NearBox x h c D.ε) {j : ℕ}
    (hj : j < (List.replicate D.K 0 ++ ω).length) (hjh : j < h - D.J₀) :
    digitAt β x (h - D.J₀ - 1 - j) = (List.replicate D.K 0 ++ ω).get ⟨j, hj⟩ := by
  rw [digitAt_eq_dg hβ hx (show h - D.J₀ - 1 - j < h - D.J₀ by omega),
    show h - D.J₀ - 1 - (h - D.J₀ - 1 - j) = j by omega]
  exact (D.spec hx hh hb).2.2.2 j hj

/-- Paper, Appendix E, protected cut under a small displacement: if `p_h(x)` is within `ε/2` of
the box and the physical point of `s/β^h` is below `ε/2`, then `x + s` is in the box, the high word
is kept, the remainder moves by `s/β^{h−J₀}`, and every digit at the places `≥ h − J₀` is kept. -/
theorem tiny (hP : IsPisot β) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) {h : ℕ} (hh : D.J₀ ≤ h)
    {c : Fin (dimP β) → ℤ} (hb : D.NearBox x h c (D.ε / 2))
    (hsm : ∀ k, |physPoint β (s / β ^ h) k| < D.ε / 2) :
    D.NearBox (x + s) h c D.ε ∧ Yh β (x + s) (h - D.J₀) = Yh β x (h - D.J₀) ∧
      rh β (x + s) (h - D.J₀) = rh β x (h - D.J₀) + s / β ^ (h - D.J₀) ∧
      ∀ i, h - D.J₀ ≤ i → digitAt β (x + s) i = digitAt β x i := by
  have hβ : 1 < β := hP.2.1
  have hb' : D.NearBox (x + s) h c D.ε := by
    intro k
    rw [physPoint_add_div]
    have h1 := hb k
    have h2 := hsm k
    calc |physPoint β (-(x / β ^ h)) k - physPoint β (s / β ^ h) k - D.ctr k - c k|
        = |(physPoint β (-(x / β ^ h)) k - D.ctr k - c k) - physPoint β (s / β ^ h) k| := by
          ring_nf
      _ ≤ |physPoint β (-(x / β ^ h)) k - D.ctr k - c k| + |physPoint β (s / β ^ h) k| :=
          abs_sub _ _
      _ < D.ε := by linarith
  have hbx : D.NearBox x h c D.ε := fun k => (hb k).trans (by linarith [D.hε])
  obtain ⟨hY1, -, -, -⟩ := D.spec hx hh hbx
  obtain ⟨hY2, -, hr2, -⟩ := D.spec (by linarith) hh hb'
  have hY : Yh β (x + s) (h - D.J₀) = Yh β x (h - D.J₀) := by rw [hY1, hY2]
  have hr : rh β (x + s) (h - D.J₀) = rh β x (h - D.J₀) + s / β ^ (h - D.J₀) := by
    unfold rh; rw [hY, add_div]; ring
  refine ⟨hb', hY, hr, fun i hi => high_add hβ hx hs _ ?_ hi⟩
  rw [← hr]
  have hc : capAfter β 1 (highDigits β x (h - D.J₀)) ∈ caps β :=
    ⟨_, legal_highDigits hβ hx _, rfl⟩
  have := D.hvc _ hc
  linarith [D.hv]

/-- Paper, Appendix E, protected cut under a stable displacement: if `p_h(x)` is within `ε/2` of
the box and `s/β^h = ∑ c'_k β^k` has its physical point within `ε/2` of `c'`, then `x + s` is in
the box (shifted by `−c'`), the high word moves by `β^{J₀} s/β^h`, and the remainder at the cut is
unchanged. -/
theorem lattice (hβ : 1 < β) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) {h : ℕ} (hh : D.J₀ ≤ h)
    {c : Fin (dimP β) → ℤ} (hb : D.NearBox x h c (D.ε / 2)) (c' : Fin (dimP β) → ℤ)
    (hlam : s / β ^ h = ∑ k, (c' k : ℝ) * β ^ (k : ℕ))
    (hsm : ∀ k, |physPoint β (s / β ^ h) k - c' k| < D.ε / 2) :
    D.NearBox (x + s) h (c - c') D.ε ∧
      Yh β (x + s) (h - D.J₀) = Yh β x (h - D.J₀) + β ^ D.J₀ * (s / β ^ h) ∧
      rh β (x + s) (h - D.J₀) = rh β x (h - D.J₀) := by
  have hb' : D.NearBox (x + s) h (c - c') D.ε := by
    intro k
    rw [physPoint_add_div]
    have h1 := hb k
    have h2 := hsm k
    calc |physPoint β (-(x / β ^ h)) k - physPoint β (s / β ^ h) k - D.ctr k - ((c - c') k : ℤ)|
        = |(physPoint β (-(x / β ^ h)) k - D.ctr k - c k) -
            (physPoint β (s / β ^ h) k - c' k)| := by
          congr 1; simp only [Pi.sub_apply, Int.cast_sub]; ring
      _ ≤ |physPoint β (-(x / β ^ h)) k - D.ctr k - c k| +
            |physPoint β (s / β ^ h) k - c' k| := abs_sub _ _
      _ < D.ε := by linarith
  have hbx : D.NearBox x h c D.ε := fun k => (hb k).trans (by linarith [D.hε])
  obtain ⟨hY1, -, -, -⟩ := D.spec hx hh hbx
  obtain ⟨hY2, -, -, -⟩ := D.spec (by linarith) hh hb'
  have hY : Yh β (x + s) (h - D.J₀) = Yh β x (h - D.J₀) + β ^ D.J₀ * (s / β ^ h) := by
    rw [hY1, hY2, hlam]
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  refine ⟨hb', hY, ?_⟩
  have hβ0 : β ≠ 0 := by linarith
  unfold rh
  rw [hY, add_div]
  have e : s / β ^ (h - D.J₀) = β ^ D.J₀ * (s / β ^ h) := by
    rw [show h = h - D.J₀ + D.J₀ by omega, pow_add]
    simp only [Nat.add_sub_cancel]
    field_simp
  rw [e]; ring

end ResetData

end

end GelfondSarnak.Pisot
