import GelfondSarnak.Pisot.TrialLattice
import GelfondSarnak.Pisot.TrialClass

/-!
# Second words through protected cuts (Appendix E, proof of Lemma `d:pisot-trial`)

"The second words are `qx + z` plus `q/p` times the first-word changes. At a protected cut the
`a`-change is small and the `τ`-change is stable, so below the cut the second word depends only on
`a`, above it only on `τ`, and the reset `z` at the cut separates the two factors."

* `mid_split`, `mid_band_congr`, `mid_band_eq_word`: slices of band words.
* `ResetData.window`: a reset for `ω = z^rev` writes `z 0^K` below the cut.
* `ResetData.tiny'`, `ResetData.lattice'`: the protected-cut lemmas with arbitrary margins.
* `second_tau`: the second-factor `τ`-quotient does not depend on `a`.
* `second_image`: a common reset `z` and a common tail give equal exit images.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata

noncomputable section

variable {β : ℝ}

/-! ### Slices -/

theorem mid_eq {α : Type} (w : List α) (e f : ℕ) : mid e f w = (w.drop e).take (f - e) := by
  unfold mid; rw [List.drop_take]

theorem length_mid {α : Type} (w : List α) (e f : ℕ) :
    (mid e f w).length = min f w.length - e := by
  unfold mid; simp

theorem getElem_mid {α : Type} (w : List α) (e f i : ℕ) (hi : i < (mid e f w).length) :
    (mid e f w)[i] = w[e + i]'(by rw [length_mid] at hi; omega) := by
  simp only [mid, List.getElem_drop, List.getElem_take]

theorem mid_split {α : Type} (w : List α) {e c f : ℕ} (hec : e ≤ c) (hcf : c ≤ f) :
    mid e f w = mid e c w ++ mid c f w := by
  rw [mid_eq, mid_eq, mid_eq, show f - e = (c - e) + (f - c) by omega, List.take_add,
    List.drop_drop]
  congr 3
  omega

theorem legal_mid (hβ : 1 < β) {q : ℕ} {w : List (Fin q)} (hw : LegalLF β w) (a b : ℕ) :
    LegalLF β (mid a b w) := by
  have e : w = (w.take b).take a ++ mid a b w ++ w.drop b := by
    unfold mid; rw [List.take_append_drop, List.take_append_drop]
  rw [e] at hw
  exact hw.infix hβ

/-- The tail `w[d, f)` of a band split at `f` is padded. -/
theorem padded_mid_of_split {C₀ e f d : ℕ} {w : List (Dig β)} (hs : BandSplit β C₀ w e f)
    (hd : d + g0 β ≤ f) : Padded β (mid d f w) := by
  obtain ⟨hlen, -, -, -, hf, -, hz⟩ := hs
  have hl : (mid d f w).length = f - d := by rw [length_mid]; omega
  refine ⟨by rw [hl]; omega, fun x hx => ?_⟩
  rw [hl] at hx
  unfold mid at hx
  rw [List.drop_drop, show d + (f - d - g0 β) = f - g0 β by omega, hz] at hx
  rw [(List.mem_replicate.1 hx).2]
  rfl

theorem mid_band_congr {x y : ℝ} {k C₀ c d : ℕ} (hd : d ≤ 2 * C₀)
    (h : ∀ i, c ≤ i → i < d → digitAt β x (k - C₀ + i) = digitAt β y (k - C₀ + i)) :
    mid c d (bandWord β x k C₀) = mid c d (bandWord β y k C₀) := by
  refine List.ext_getElem (by simp [length_mid, length_bandWord]) fun i h1 h2 => ?_
  rw [getElem_mid, getElem_mid, getElem_bandWord, getElem_bandWord]
  rw [length_mid, length_bandWord] at h1
  rw [h (c + i) (by omega) (by omega)]

theorem mid_band_eq_word {x : ℝ} {k C₀ c : ℕ} (L : List (Dig β)) (hd : c + L.length ≤ 2 * C₀)
    (h : ∀ i (hi : i < L.length), digitAt β x (k - C₀ + (c + i)) = (L[i] : ℕ)) :
    mid c (c + L.length) (bandWord β x k C₀) = L := by
  refine List.ext_getElem (by simp [length_mid, length_bandWord]; omega) fun i h1 h2 => ?_
  rw [getElem_mid, getElem_bandWord, h i h2]
  apply Fin.ext
  rw [digitLetter_val (Nat.lt_succ_iff.1 (L[i]).2)]

/-! ### Resets for `ω = z^rev` and protected cuts with arbitrary margins -/

variable [Fact (IsIntegral ℤ β)]

namespace ResetData

/-- A reset for `ω = z^rev`: the word `z 0^K` (low first) right below the cut `h − J₀`. -/
theorem window (hP : IsPisot β) {z : List (Dig β)} (D : ResetData β (z.map Fin.val).reverse)
    {x : ℝ} (hx : 0 ≤ x) {h : ℕ} (hh : D.J₀ + D.K + z.length ≤ h) {c : Fin (dimP β) → ℤ}
    (hb : D.NearBox x h c D.ε) :
    (∀ i (hi : i < z.length), digitAt β x (h - D.J₀ - D.K - z.length + i) = (z[i] : ℕ)) ∧
      ∀ i, i < D.K → digitAt β x (h - D.J₀ - D.K + i) = 0 := by
  have hβ : 1 < β := hP.2.1
  have hlen : (List.replicate D.K 0 ++ (z.map Fin.val).reverse).length = D.K + z.length := by
    simp
  constructor
  · intro i hi
    have hj : D.K + z.length - 1 - i < (List.replicate D.K 0 ++ (z.map Fin.val).reverse).length := by
      rw [hlen]; omega
    have := D.reset_digits hβ hx (by omega) hb hj (by omega)
    rw [show h - D.J₀ - 1 - (D.K + z.length - 1 - i) = h - D.J₀ - D.K - z.length + i by omega]
      at this
    rw [this, List.get_eq_getElem, List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate, List.getElem_reverse, List.getElem_map, List.length_map]
    congr 2
    omega
  · intro i hi
    have hj : D.K - 1 - i < (List.replicate D.K 0 ++ (z.map Fin.val).reverse).length := by
      rw [hlen]; omega
    have := D.reset_digits hβ hx (by omega) hb hj (by omega)
    rw [show h - D.J₀ - 1 - (D.K - 1 - i) = h - D.J₀ - D.K + i by omega] at this
    rw [this, List.get_eq_getElem, List.getElem_append_left (by simp; omega)]
    simp

variable {ω : List ℕ} (D : ResetData β ω)

theorem nearBox_mono {x : ℝ} {h : ℕ} {c : Fin (dimP β) → ℤ} {ε₁ ε₂ : ℝ}
    (hb : D.NearBox x h c ε₁) (h12 : ε₁ ≤ ε₂) : D.NearBox x h c ε₂ :=
  fun k => (hb k).trans_le h12

/-- `tiny` with margins `ε₁ + ε₂ ≤ ε`. -/
theorem tiny' (hP : IsPisot β) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) {h : ℕ} (hh : D.J₀ ≤ h)
    {c : Fin (dimP β) → ℤ} {ε₁ ε₂ : ℝ} (hb : D.NearBox x h c ε₁)
    (hsm : ∀ k, |physPoint β (s / β ^ h) k| < ε₂) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ D.ε) :
    D.NearBox (x + s) h c (ε₁ + ε₂) ∧
      rh β (x + s) (h - D.J₀) = rh β x (h - D.J₀) + s / β ^ (h - D.J₀) ∧
      ∀ i, h - D.J₀ ≤ i → digitAt β (x + s) i = digitAt β x i := by
  have hβ : 1 < β := hP.2.1
  have hb' : D.NearBox (x + s) h c (ε₁ + ε₂) := by
    intro k
    rw [physPoint_add_div]
    have h1 := hb k
    have h2 := hsm k
    calc |physPoint β (-(x / β ^ h)) k - physPoint β (s / β ^ h) k - D.ctr k - c k|
        = |(physPoint β (-(x / β ^ h)) k - D.ctr k - c k) - physPoint β (s / β ^ h) k| := by
          ring_nf
      _ ≤ |physPoint β (-(x / β ^ h)) k - D.ctr k - c k| + |physPoint β (s / β ^ h) k| :=
          abs_sub _ _
      _ < ε₁ + ε₂ := by linarith
  have hbx : D.NearBox x h c D.ε := D.nearBox_mono hb (by linarith)
  have hbs : D.NearBox (x + s) h c D.ε := D.nearBox_mono hb' h12
  obtain ⟨hY1, -, -, -⟩ := D.spec hx hh hbx
  obtain ⟨hY2, -, -, -⟩ := D.spec (by linarith) hh hbs
  have hY : Yh β (x + s) (h - D.J₀) = Yh β x (h - D.J₀) := by rw [hY1, hY2]
  have hr : rh β (x + s) (h - D.J₀) = rh β x (h - D.J₀) + s / β ^ (h - D.J₀) := by
    unfold rh; rw [hY, add_div]; ring
  obtain ⟨-, -, hr2, -⟩ := D.spec (by linarith) hh hbs
  refine ⟨hb', hr, fun i hi => high_add hβ hx hs _ ?_ hi⟩
  rw [← hr]
  have hc : capAfter β 1 (highDigits β x (h - D.J₀)) ∈ caps β :=
    ⟨_, legal_highDigits hβ hx _, rfl⟩
  have := D.hvc _ hc
  linarith [D.hv]

/-- `lattice` with margins `ε₁ + ε₂ ≤ ε`. -/
theorem lattice' (hβ : 1 < β) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) {h : ℕ} (hh : D.J₀ ≤ h)
    {c : Fin (dimP β) → ℤ} {ε₁ ε₂ : ℝ} (hb : D.NearBox x h c ε₁) (c' : Fin (dimP β) → ℤ)
    (hlam : s / β ^ h = ∑ k, (c' k : ℝ) * β ^ (k : ℕ))
    (hsm : ∀ k, |physPoint β (s / β ^ h) k - c' k| < ε₂) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ D.ε) :
    D.NearBox (x + s) h (c - c') (ε₁ + ε₂) ∧ rh β (x + s) (h - D.J₀) = rh β x (h - D.J₀) := by
  have hb' : D.NearBox (x + s) h (c - c') (ε₁ + ε₂) := by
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
      _ < ε₁ + ε₂ := by linarith
  have hbx : D.NearBox x h c D.ε := D.nearBox_mono hb (by linarith)
  have hbs : D.NearBox (x + s) h (c - c') D.ε := D.nearBox_mono hb' h12
  obtain ⟨hY1, -, -, -⟩ := D.spec hx hh hbx
  obtain ⟨hY2, -, -, -⟩ := D.spec (by linarith) hh hbs
  have hY : Yh β (x + s) (h - D.J₀) = Yh β x (h - D.J₀) + β ^ D.J₀ * (s / β ^ h) := by
    rw [hY1, hY2, hlam]
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  refine ⟨hb', ?_⟩
  have hβ0 : β ≠ 0 := by linarith
  unfold rh
  rw [hY, add_div]
  have e : s / β ^ (h - D.J₀) = β ^ D.J₀ * (s / β ^ h) := by
    rw [show h = h - D.J₀ + D.J₀ by omega, pow_add]
    simp only [Nat.add_sub_cancel]
    field_simp
  rw [e]; ring

end ResetData

/-! ### The second factor -/

variable {S : Type} [Fintype S] [DecidableEq S]

omit [Fact (IsIntegral ℤ β)] in
/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: if the four second words share the reset
`z` at `[c, c + |z|)`, agree below it along `τ` and above it along `a`, the second-factor
`τ`-quotient from every minimal entrance does not depend on `a`. -/
theorem second_tau {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β)
    (hP : IsPisot β) {w : Bool → Bool → List (Dig β)} {C₀ e f c : ℕ}
    (hleg : ∀ a τ, LegalLF β (w a τ)) (hsplit : ∀ a τ, BandSplit β C₀ (w a τ) e f)
    (hec : e ≤ c) (hcf : c + Fr.z.length + g0 β ≤ f)
    (hz : ∀ a τ, mid c (c + Fr.z.length) (w a τ) = Fr.z)
    (hlo : ∀ a τ, mid e c (w a τ) = mid e c (w a false))
    (hhi : ∀ a τ, mid (c + Fr.z.length) f (w a τ) = mid (c + Fr.z.length) f (w false τ))
    (U : Finset (S → S)) (hU : MinImage (lowFirst M) β U) :
    Fr.toPerm (Fr.gAct U (mid e f (w true true))) *
        (Fr.toPerm (Fr.gAct U (mid e f (w true false))))⁻¹ =
      Fr.toPerm (Fr.gAct U (mid e f (w false true))) *
        (Fr.toPerm (Fr.gAct U (mid e f (w false false))))⁻¹ := by
  have hβ : 1 < β := hP.2.1
  have hA : ∀ a, FullLegal β (mid e c (w a false) ++ Fr.z) := by
    intro a
    have e1 : mid e c (w a false) ++ Fr.z = mid e (c + Fr.z.length) (w a false) := by
      rw [mid_split (w a false) hec (Nat.le_add_right c _), hz]
    rw [e1]
    refine fullLegal_of_padded hP (legal_mid hβ (hleg a false) _ _) ?_
    rw [← e1]
    exact Padded.append_left Fr.padded
  have hB : ∀ τ, FullLegal β (mid (c + Fr.z.length) f (w false τ)) := fun τ =>
    fullLegal_of_padded hP (legal_mid hβ (hleg false τ) _ _)
      (padded_mid_of_split (hsplit false τ) hcf)
  have key : ∀ a τ, Fr.toPerm (Fr.gAct U (mid e f (w a τ))) =
      Fr.toPerm (Fr.gAct Fr.V0 (mid (c + Fr.z.length) f (w false τ))) *
        Fr.toPerm (Fr.gAct U (mid e c (w a false) ++ Fr.z)) := by
    intro a τ
    have e1 : mid e f (w a τ) = mid e c (w a false) ++ Fr.z ++
        mid (c + Fr.z.length) f (w false τ) := by
      rw [mid_split (w a τ) hec (show c ≤ f by omega),
        mid_split (w a τ) (Nat.le_add_right c Fr.z.length) (show c + Fr.z.length ≤ f by omega),
        hz, hlo, hhi, List.append_assoc]
    rw [e1, Fr.toPerm_gAct_append_z' hU (hA a) (hB τ)]
  rw [key, key, key, key]
  group

omit [Fact (IsIntegral ℤ β)] in
/-- Paper, Appendix E, proof of Lemma `d:pisot-trial`: a common reset `z` at `[c, c + |z|)` and
a common tail above it give equal exit images from every minimal entrance. -/
theorem second_image {M : Automaton (⌊β⌋₊ + 1) S} (Fr : PisotFrame (lowFirst M) β)
    (hP : IsPisot β) {w w' : List (Dig β)} {e f c : ℕ} (hleg : LegalLF β w)
    (hleg' : LegalLF β w') (hec : e ≤ c) (hcf : c + Fr.z.length ≤ f)
    (hz : mid c (c + Fr.z.length) w = Fr.z) (hz' : mid c (c + Fr.z.length) w' = Fr.z)
    (hhi : mid (c + Fr.z.length) f w' = mid (c + Fr.z.length) f w)
    (U : Finset (S → S)) (hU : MinImage (lowFirst M) β U) :
    (lowFirst M).image U (mid e f w') = (lowFirst M).image U (mid e f w) := by
  have hβ : 1 < β := hP.2.1
  have hA : ∀ v : List (Dig β), LegalLF β v → mid c (c + Fr.z.length) v = Fr.z →
      FullLegal β (mid e c v ++ Fr.z) ∧
        mid e f v = mid e c v ++ Fr.z ++ mid (c + Fr.z.length) f v := by
    intro v hv hzv
    have e1 : mid e c v ++ Fr.z = mid e (c + Fr.z.length) v := by
      rw [mid_split v hec (Nat.le_add_right c _), hzv]
    refine ⟨?_, ?_⟩
    · rw [e1]
      refine fullLegal_of_padded hP (legal_mid hβ hv _ _) ?_
      rw [← e1]
      exact Padded.append_left Fr.padded
    · rw [mid_split v hec (show c ≤ f by omega),
        mid_split v (Nat.le_add_right c Fr.z.length) hcf, hzv, List.append_assoc]
  obtain ⟨h1, e1⟩ := hA w hleg hz
  obtain ⟨h2, e2⟩ := hA w' hleg' hz'
  rw [e1, e2, Fr.image_append_z_append hU h1, Fr.image_append_z_append hU h2, hhi]

end

end GelfondSarnak.Pisot
