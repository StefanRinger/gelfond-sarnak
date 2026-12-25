import GelfondSarnak.Pisot.MarkerAux
import GelfondSarnak.Pisot.CommonUpper

/-!
# Digits below a cut (Appendix C, Sections `c:geometry` and `c:terminal`)

* the digits of `x` below the place `h` are the `β`-transformation digits of the remainder
  `r_h(x)`: `e_i(x) = dg(r_h(x), h − 1 − i)` (`digitAt_eq_dg`), in particular the lower word at a
  cut `L ≤ h` (`lowerDigits_eq_dg`);
* adding `δ ≥ 0` with `r_h(x) + δβ^{−h}` below the cap of the high word keeps the high word and
  moves the remainder: `r_h(x + δ) = r_h(x) + δβ^{−h}` (`rh_add`). At a marker this gives the
  lower words of all fixed increments ("its compact remainder margin absorbs each fixed increment
  times `β^{−ℓ}` and preserves the upper word");
* the first `J` digits are constant, and `T^J` is affine with slope `β^J`, between consecutive
  points of a finite set of cuts (`digits_cuts`): "its finite greedy continuation to cut zero
  makes `r₀` affine on finitely many pieces".
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset

noncomputable section

variable {β : ℝ}

theorem digitAt_eq_dg (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {i h : ℕ} (hih : i < h) :
    digitAt β x i = dg β (rh β x h) (h - 1 - i) := by
  set K := topIdx β x h with hKdef
  have hK : x < β ^ (K + 1) := lt_pow_topIdx hβ x h
  have hhK : h ≤ K := le_max_left _ _
  rw [← digitAt_eq hβ hx (show i ≤ K by omega) hK, dg, rh_eq_iterate hβ hx h, ← hKdef,
    ← Function.iterate_add_apply, show h - 1 - i + (K + 1 - h) = K - i by omega]

theorem lowerDigits_eq_dg (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) {L h : ℕ} (hLh : L ≤ h) :
    lowerDigits β x L = (List.range L).map fun j => dg β (rh β x h) (h - L + j) := by
  unfold lowerDigits
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.1 hj
  rw [digitAt_eq_dg hβ hx (show L - 1 - j < h by omega), show h - 1 - (L - 1 - j) = h - L + j by
    omega]

theorem length_highDigits (x : ℝ) (h : ℕ) :
    (highDigits β x h).length = topIdx β x h + 1 - h := by
  unfold highDigits digitsFromTo; simp

/-- Adding `δ ≥ 0` below the cap of the high word moves only the remainder. -/
theorem rh_add (hβ : 1 < β) {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (h : ℕ)
    (hcap : rh β x h + δ / β ^ h < capAfter β 1 (highDigits β x h)) :
    rh β (x + δ) h = rh β x h + δ / β ^ h := by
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
  rw [rh_eq_iterate' hβ (by linarith) hxK (by omega), ← hlen, hg.2, hval]

/-! ### Finitely many cuts for the first `J` digits -/

theorem floor_eq_of_no_cut (hβ : 1 < β) {s s' : ℝ} (hs : 0 ≤ s) (hss' : s ≤ s') (hs' : s' < 1)
    (hno : ∀ j : ℕ, j < ⌊β⌋₊ + 2 → (j : ℝ) / β ∉ Set.Icc s s') :
    ⌊β * s⌋₊ = ⌊β * s'⌋₊ := by
  have hβ0 : 0 < β := by linarith
  have hmono : ⌊β * s⌋₊ ≤ ⌊β * s'⌋₊ := Nat.floor_le_floor (by nlinarith)
  by_contra hne
  have hlt : ⌊β * s⌋₊ < ⌊β * s'⌋₊ := lt_of_le_of_ne hmono hne
  set j := ⌊β * s⌋₊ + 1 with hj
  have h1 : (j : ℝ) ≤ β * s' := by
    have : (j : ℝ) ≤ (⌊β * s'⌋₊ : ℝ) := by exact_mod_cast hlt
    exact this.trans (Nat.floor_le (by nlinarith))
  have h2 : β * s < j := by rw [hj]; push_cast; exact Nat.lt_floor_add_one _
  have h3 : ⌊β * s'⌋₊ ≤ ⌊β⌋₊ := Nat.floor_le_floor (by nlinarith)
  apply hno j (by omega)
  constructor
  · rw [le_div_iff₀ hβ0]; linarith
  · rw [div_le_iff₀ hβ0]; linarith

theorem betaMap_eq_sub (hβ : 1 < β) {s : ℝ} (hs : 0 ≤ s) :
    betaMap β s = β * s - (⌊β * s⌋₊ : ℝ) := by
  unfold betaMap
  rw [← Int.natCast_floor_eq_floor (by nlinarith)]
  push_cast; ring

theorem digits_cuts_aux (hβ : 1 < β) : ∀ J : ℕ, ∃ C : Finset ℝ, ∀ s s' : ℝ, 0 ≤ s → s ≤ s' →
    s' < 1 → (∀ q ∈ C, q ∉ Set.Icc s s') →
      (∀ k < J, dg β s' k = dg β s k) ∧
        (betaMap β)^[J] s' - (betaMap β)^[J] s = β ^ J * (s' - s)
  | 0 => ⟨∅, fun s s' _ _ _ _ => ⟨fun k hk => absurd hk (Nat.not_lt_zero _), by simp⟩⟩
  | J + 1 => by
    classical
    have hβ0 : 0 < β := by linarith
    obtain ⟨C, hC⟩ := digits_cuts_aux hβ J
    refine ⟨(range (⌊β⌋₊ + 2)).image (fun j : ℕ => (j : ℝ) / β) ∪
      (C ×ˢ range (⌊β⌋₊ + 1)).image (fun p : ℝ × ℕ => (p.1 + p.2) / β), ?_⟩
    intro s s' hs hss' hs' hno
    have hf : ⌊β * s⌋₊ = ⌊β * s'⌋₊ := floor_eq_of_no_cut hβ hs hss' hs' fun j hj hjm =>
      hno _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)) hjm
    have hT : betaMap β s' - betaMap β s = β * (s' - s) := by
      rw [betaMap_eq_sub hβ hs, betaMap_eq_sub hβ (by linarith), hf]; ring
    have hTs := betaMap_nonneg β s
    have hTs' := betaMap_lt_one β s'
    have hjle : ⌊β * s⌋₊ < ⌊β⌋₊ + 1 := by
      have : ⌊β * s⌋₊ ≤ ⌊β⌋₊ := Nat.floor_le_floor (by nlinarith)
      omega
    have hnoT : ∀ q ∈ C, q ∉ Set.Icc (betaMap β s) (betaMap β s') := by
      intro q hq hqm
      apply hno ((q + ⌊β * s⌋₊) / β) (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(q, ⌊β * s⌋₊), Finset.mem_product.2 ⟨hq, Finset.mem_range.2 hjle⟩, rfl⟩))
      have e1 := betaMap_eq_sub hβ hs
      have e2 := betaMap_eq_sub hβ (show 0 ≤ s' by linarith)
      rw [← hf] at e2
      obtain ⟨hq1, hq2⟩ := hqm
      constructor
      · rw [le_div_iff₀ hβ0]; linarith
      · rw [div_le_iff₀ hβ0]; linarith
    have hTle : betaMap β s ≤ betaMap β s' := by
      have := mul_nonneg hβ0.le (sub_nonneg.2 hss'); linarith
    obtain ⟨hdg, hit⟩ := hC _ _ hTs hTle (betaMap_lt_one β s') hnoT
    refine ⟨fun k hk => ?_, ?_⟩
    · rcases k with _ | k
      · simp only [dg, Function.iterate_zero, id]; exact hf.symm
      · have := hdg k (by omega)
        simpa only [dg, Function.iterate_succ_apply] using this
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hit, hT, pow_succ]; ring

/-- The first `J` digits are constant, and `T^J` is affine with slope `β^J`, on every interval of
`[0, 1)` that avoids a finite set of cuts. -/
theorem digits_cuts (hβ : 1 < β) (J : ℕ) : ∃ C : Finset ℝ, ∀ s s' : ℝ, 0 ≤ s → s < 1 →
    0 ≤ s' → s' < 1 → (∀ q ∈ C, q ∉ Set.uIcc s s') →
      (∀ k < J, dg β s' k = dg β s k) ∧
        (betaMap β)^[J] s' - (betaMap β)^[J] s = β ^ J * (s' - s) := by
  obtain ⟨C, hC⟩ := digits_cuts_aux hβ J
  refine ⟨C, fun s s' hs hs1 hs' hs'1 hno => ?_⟩
  rcases le_total s s' with hle | hle
  · exact hC s s' hs hle hs'1 fun q hq hqm => hno q hq (by rwa [Set.uIcc_of_le hle])
  · obtain ⟨h1, h2⟩ := hC s' s hs' hle hs1 fun q hq hqm => hno q hq (by rwa [Set.uIcc_of_ge hle])
    exact ⟨fun k hk => (h1 k hk).symm, by linarith⟩

end

end GelfondSarnak.Pisot
