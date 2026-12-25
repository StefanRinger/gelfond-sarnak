import GelfondSarnak.Pisot.LowerMain

/-!
# Representation of the orbit table by the table function (Appendix E)

"We detail the approximation of `V(n) = V_L(v₁(n))`": if a lower trial box is passed and the
return word `z` occurs at a place `R` above all lower trial levels and below the leading place,
then `V_L(u)` is the table function of the joint trial point of `u` with the upper data
`(U, Th)`: the image of `V₀` under the digits above the reset at `R` and the padded terminal
height.

* `z_at_of_dig`, `z_at_of_box`: a passed reset box at the level `h` puts `z` at the place
  `h − J₀ − K − |z|` ("At `k = ⌊log_β N⌋` require a terminal reset").
* `topPlace_eq_of_agree`: the leading place is read from the digits above any lower place.
* `upImage`, `orbitTable_eq_tableFun`: the representation.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The upper image after a reset at the place `R`: `V₀` read through the digits of `u` from
`R + |z|` up to the padded terminal height. -/
def upImage (Fr : PisotFrame (lowFirst M) β) (L u R : ℕ) : Finset (S → S) :=
  (lowFirst M).image Fr.V0 (toLetters β (digitsLF β (u : ℝ) (R + Fr.z.length)
    (termHeight β S u L + 1 - (R + Fr.z.length))))

/-- The return word `z` occurs in `u` at the place `R`. -/
def zAt (Fr : PisotFrame (lowFirst M) β) (u R : ℕ) : Prop :=
  toLetters β (digitsLF β (u : ℝ) R Fr.z.length) = Fr.z

/-- The reset digits `0^K rev(z)` of the remainder at `m` put `z` at the place `m − K − |z|`. -/
theorem z_at_of_dig (hβ : 1 < β) (Fr : PisotFrame (lowFirst M) β) {u K m : ℕ}
    (hKm : K + Fr.z.length ≤ m)
    (hdig : ∀ j (hj : j < (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).length),
      dg β (rh β u m) j = (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).get ⟨j, hj⟩) :
    zAt Fr u (m - K - Fr.z.length) := by
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  set zl := Fr.z.length with hzl
  set s := m - K - zl with hs
  set ω := (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse) with hω
  have hωlen : ω.length = K + zl := by simp [hω, hzl]
  have hdA : ∀ i, i < m → digitAt β (u : ℝ) i = dg β (rh β u m) (m - 1 - i) := fun i hi =>
    digitAt_eq_dg hβ hu hi
  unfold zAt
  conv_rhs => rw [← toLetters_map_val Fr.z]
  congr 1
  refine List.ext_getElem (by simp [hzl]) fun i h1 h2 => ?_
  simp only [length_digitsLF] at h1
  simp only [digitsLF, List.getElem_map, List.getElem_range]
  rw [hdA _ (by omega)]
  have hj : m - 1 - (s + i) < ω.length := by rw [hωlen]; omega
  rw [hdig _ hj]
  simp only [List.get_eq_getElem, hω]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_replicate, List.getElem_reverse, List.length_map, List.getElem_map]
  congr 2
  omega

variable [Fact (IsIntegral ℤ β)]

/-- A passed reset box at the level `h` (unscaled form) puts `z` at the place
`h − J₀ − K − |z|`. -/
theorem z_at_of_box (hβ : 1 < β) (Fr : PisotFrame (lowFirst M) β) {K J₀ : ℕ} {t v ε : ℝ}
    (hrb : ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
      (∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
      Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
      v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v ∧
      ∀ j (hj : j < (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).length),
        dg β (rh β x (h - J₀)) j = (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).get ⟨j, hj⟩)
    {u h : ℕ} (hJh : J₀ ≤ h) (hKm : K + Fr.z.length ≤ h - J₀)
    (hbox : ∀ k, dZ (physPoint β (-((u : ℝ) / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k) < ε) :
    zAt Fr u (h - J₀ - K - Fr.z.length) := by
  have := hrb u (Nat.cast_nonneg u) h hJh
    (fun k => round (physPoint β (-((u : ℝ) / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k))
    (fun k => hbox k)
  exact z_at_of_dig hβ Fr hKm this.2.2.2

/-- The leading place is determined by the digits above any place below it. -/
theorem topPlace_eq_of_agree (hβ : 1 < β) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {L : ℕ}
    (hL : L < topPlace β x) (hag : ∀ i, L ≤ i → digitAt β y i = digitAt β x i) :
    topPlace β y = topPlace β x := by
  refine le_antisymm ?_ ?_
  · by_contra h
    push Not at h
    have hpos := digitAt_pos hβ hy (i := topPlace β y - 1) (by omega)
    rw [hag _ (by omega), digitAt_eq_zero hβ (by omega)] at hpos
    exact lt_irrefl 0 hpos
  · by_contra h
    push Not at h
    have hpos := digitAt_pos hβ hx (i := topPlace β x - 1) (by omega)
    rw [← hag _ (by omega), digitAt_eq_zero hβ (by omega)] at hpos
    exact lt_irrefl 0 hpos

/-- Above a common lower place, the upper data only see the digits there. -/
theorem upImage_congr (hβ : 1 < β) (Fr : PisotFrame (lowFirst M) β) (L : ℕ) {u u' Λ R : ℕ}
    (hΛ : Λ < topPlace β (u : ℝ)) (hΛR : Λ ≤ R)
    (hag : ∀ i, Λ ≤ i → digitAt β (u' : ℝ) i = digitAt β (u : ℝ) i) :
    upImage Fr L u' R = upImage Fr L u R ∧ termHeight β S u' L = termHeight β S u L := by
  have ht := topPlace_eq_of_agree hβ (Nat.cast_nonneg u) (Nat.cast_nonneg u') hΛ hag
  have hT : termHeight β S u' L = termHeight β S u L := by
    unfold termHeight; rw [ht]
  refine ⟨?_, hT⟩
  unfold upImage
  rw [hT]
  congr 2
  unfold digitsLF
  refine List.map_congr_left fun i _ => hag _ (by omega)

theorem zAt_congr (Fr : PisotFrame (lowFirst M) β) {u u' Λ R : ℕ} (hΛR : Λ ≤ R)
    (hag : ∀ i, Λ ≤ i → digitAt β (u' : ℝ) i = digitAt β (u : ℝ) i) :
    zAt Fr u' R ↔ zAt Fr u R := by
  unfold zAt digitsLF
  have : (List.range Fr.z.length).map (fun i => digitAt β (u' : ℝ) (R + i)) =
      (List.range Fr.z.length).map (fun i => digitAt β (u : ℝ) (R + i)) :=
    List.map_congr_left fun i _ => hag _ (by omega)
  rw [this]

open Classical in
/-- Paper, Appendix E ("We detail the approximation of `V(n)`", with Lemma `c:quotient-lift`):
if some lower trial box is passed by the scaled point of `u` and `z` occurs at a place `R` above
all lower trial levels and below the leading place, the orbit table at `u` is the table function
of the joint trial point with the upper data `(upImage R, termHeight)`. -/
theorem orbitTable_eq_tableFun (hW : WeakFiniteness) (hP : IsPisot β)
    (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H) (I : Fin H → ℕ) (L : ℕ)
    {K J₀ : ℕ} {t v ε : ℝ} (htZ : t ∈ ZInv β)
    (hrb : ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
      (∀ k, |physPoint β (-(x / β ^ h)) k - physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
      Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
      v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v ∧
      ∀ j (hj : j < (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).length),
        dg β (rh β x (h - J₀)) j = (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).get ⟨j, hj⟩)
    {T : ℕ} (lev : Fin T → ℕ) (hJ : ∀ i, J₀ ≤ lev i)
    (hLm : ∀ i, L + K + Fr.z.length ≤ lev i - J₀)
    (hIc : ∀ i j, ∀ c ∈ caps β, 2 * v + I j / β ^ (lev i - J₀) ≤ c)
    {u R : ℕ} (hmR : ∀ i, lev i - J₀ ≤ R)
    (hRtop : R + Fr.z.length ≤ max L (topPlace β (u : ℝ)) + Fintype.card (S → S))
    (hz₂ : zAt Fr u R)
    (hpass : ∃ i, boxTest (Fr.D0 (Nat.succ_pos _)) (physPoint β (-(t + v / β ^ J₀))) ε
      (physPoint β (-((u : ℝ) / ((Fr.D0 (Nat.succ_pos _) : ℝ) * β ^ lev i))))) :
    orbitTable Fr tab I L u = tableFun Fr tab I L (Fr.D0 (Nat.succ_pos _))
      (physPoint β (-(t + v / β ^ J₀))) ε J₀ t K lev (upImage Fr L u R) (termHeight β S u L)
      (fun x => physPoint β (-((u : ℝ) / ((Fr.D0 (Nat.succ_pos _) : ℝ) * β ^ lev x.1))) x.2) := by
  set D := Fr.D0 (Nat.succ_pos ⌊β⌋₊) with hD
  set P := physPoint β (-(t + v / β ^ J₀)) with hPdef
  set Y : Fin T × Fin (dimP β) → ℝ :=
    fun x => physPoint β (-((u : ℝ) / ((D : ℝ) * β ^ lev x.1))) x.2 with hY
  have hne : ((Finset.univ : Finset (Fin T)).filter
      fun i => boxTest D P ε (fun k => Y (i, k))).Nonempty := by
    obtain ⟨i, hi⟩ := hpass
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  set i0 := ((Finset.univ : Finset (Fin T)).filter
      fun i => boxTest D P ε (fun k => Y (i, k))).min' hne with hi0
  have hi0m := Finset.min'_mem _ hne
  rw [← hi0, Finset.mem_filter] at hi0m
  have hfirst : ∀ i' < i0, ¬ boxTest D P ε (fun k => Y (i', k)) := by
    intro i' hi' hb
    have hmem : i' ∈ (Finset.univ : Finset (Fin T)).filter
        (fun i => boxTest D P ε (fun k => Y (i, k))) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
    have := Finset.min'_le _ i' hmem
    rw [← hi0] at this
    exact absurd hi' (not_lt.2 this)
  rw [tableFun_eq Fr tab I L D P ε J₀ t K lev _ _ Y i0 hi0m.2 hfirst]
  exact orbitTable_eq_chart hW hP Fr tab I L u htZ hrb (hJ i0) (hLm i0) (hmR i0) hRtop hz₂
    (hIc i0) hi0m.2

end

end GelfondSarnak.Pisot
