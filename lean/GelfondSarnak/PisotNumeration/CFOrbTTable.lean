import GelfondSarnak.PisotNumeration.CFOrbTBasic
import GelfondSarnak.PisotNumeration.CFOrbTermSum

/-!
# The orbit expectation is the terminal table (Lemma `c:finite-tail`)

Paper, Lemma `c:finite-tail` ("Finite tail information") as used in the proof of Theorem
`c:finite-state-orbit`: "On lower success, Lemma `c:finite-tail` makes this expectation the
finite table `𝒯_{U,t,w}(x_v)`."

`cfOrbT_table_eq`: on the three low requirements (`cTermLowSuccess`), given the marker reading of
Section `c:terminal` (part 1 of `CTermTerminal`: at a marker `ℓ` the chart of the torus point gives
`Y_ℓ`, the remainder `r_ℓ ∈ (v₀/2, 2v₀)` and every digit below `ℓ`), for all `w` large in terms of
`v₀`, `c_min`, `g₀` and the cylinder width, the terminal table `CTermSetup.table` at
`x_v`, with the terminal image `U = cTermImage` and `t = W` for any common terminal cut
`W ≥ cfcmpTop`, equals the orbit expectation `cTermOrbitOut` at `cfcmpTop`.

The proof follows the paper. At the first upper marker `ℓ` the chart reads all digits below `ℓ`
(for `(v + j)/c` through `r_ℓ + jβ^{−ℓ}/c < c_min`), hence the chart lower words, the chart reset
and the chart state are the actual ones; the marker forces the leading place above the reset end
(`cfOrbT_le_topPlace`); then `cfOrbT_orbitOut_reset` and (c:finite-tail-formula)
(`cfOrbT_cls_reset`, with `Ξ(Y_ℓ)` the chart class of the marker by (c:high-lift)) identify the two
sides.

## The reset step

Paper, Lemma `c:finite-tail` ("Finite tail information"), proof: "The reset puts the image at
`V₀` and makes its actual state `u` known from the lower readout. The remaining word is padded.
Apply Lemma `c:frame-quotient` and (c:high-lift)."

For the terminal orbit output `cTermOrbitOut` (the orbit expectation `F̄_L^{orb}`
of the comparison at its terminal cut `T = cfcmpTop`), with a reset `ρ = 0^{g₀}z` of the greedy
digits of `y = v/c` starting at `j ≥ L` and ending at `j₀ = j + |ρ|` well below the leading
place:

* `cfOrbT_word_reset`: the low-first word from `L` to `j₀` is `p z` with
  `p = (digits from L to j) 0^{g₀}`;
* `cfOrbT_orbitOut_reset`: the orbit expectation is the orbit value at `V₀·w` of the class
  `g(V₀, w)` at the reset state `δ_{pz}(id)`, where `w` is the word of `y` from `j₀` up to any
  common terminal cut `W ≥ T` (`Pisot.PisotFrame.orbitAvg_reset` at `T`, then the invariance
  under high zeros `cfOrbT_orbitVal_append_zeros`);
* `cfOrbT_cls_reset`: (c:finite-tail-formula), `g(V₀, w) ≡ A₀^{W−j₀} Ξ(∑_{j₀≤i<ℓ} e_iβ^{i−j₀} +
  β^{ℓ−j₀}Y_ℓ) (mod K)` for every `ℓ ≥ j₀`, written as in the table `CTermSetup.tableAt`
  (Lemma `c:frame-quotient` and `Ξ(β^K x) = A₀^{−K}Ξ(x)A₀^K`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

section Reset

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The low-first word from `L` to the reset end `j + |ρ|` is `p z`, `p` the digits from `L` to
the reset start followed by `0^{g₀}`. -/
theorem cfOrbT_word_reset (Fr : PisotFrame (lowFirst M) β) {y : ℝ} {L j : ℕ} (hLj : L ≤ j)
    (hreset : cTermResetAt β (cTermRho Fr) y j) :
    toLetters β (digitsLF β y L (j + (cTermRho Fr).length - L)) =
      (toLetters β (digitsLF β y L (j - L)) ++ toLetters β (List.replicate (g0 β) 0)) ++
        Fr.z := by
  unfold cTermResetAt at hreset
  rw [show j + (cTermRho Fr).length - L = (j - L) + (cTermRho Fr).length by omega,
    digitsLF_add, show L + (j - L) = j by omega, hreset]
  simp only [cTermRho, toLetters_append, toLetters_map_val, List.append_assoc]

/-- The reset state `δ_{pz}(id)` lies in `V₀`. -/
theorem cfOrbT_run_reset_mem (Fr : PisotFrame (lowFirst M) β) {y : ℝ} {L j : ℕ} (hLj : L ≤ j)
    (hreset : cTermResetAt β (cTermRho Fr) y j) :
    (lowFirst M).run (toLetters β (digitsLF β y L (j + (cTermRho Fr).length - L))) id ∈
      Fr.V0 := by
  rw [cfOrbT_word_reset Fr hLj hreset, (lowFirst M).run_append]
  exact Fr.run_z_mem _

/-- Paper: c:finite-tail (the reset step). On a reset `ρ = 0^{g₀}z` of `y = v/c` from `j ≥ L`
to `j₀ = j + |ρ|`, `g₀` places below the leading place, the orbit expectation at the terminal
cut `T = cfcmpTop` is the orbit value at `V₀·w` of `g(V₀, w)` at the reset state, for the word
`w` of `y` from `j₀` to any common terminal cut `W ≥ T`. -/
theorem cfOrbT_orbitOut_reset (hP : IsPisot β) (Fr : PisotFrame (lowFirst M) β) (o : S → ℂ)
    {h₀ : ℕ} (Φ : (Fin h₀ → ℂ) → ℂ) (hM0 : M.step 0 M.initial = M.initial) {c : ℝ}
    (hc : 0 < c) (v L j W : ℕ) (hLj : L ≤ j)
    (hreset : cTermResetAt β (cTermRho Fr) ((v : ℝ) / c) j)
    (htp : j + (cTermRho Fr).length + g0 β ≤ topPlace β ((v : ℝ) / c))
    (hTW : cfcmpTop β (S → S) ((v : ℝ) / c) L ≤ W) :
    cTermOrbitOut Fr (cylTable M o Φ) c L (cfcmpTop β (S → S) ((v : ℝ) / c) L) v =
      Fr.orbitVal ((lowFirst M).image Fr.V0 (toLetters β (digitsLF β ((v : ℝ) / c)
          (j + (cTermRho Fr).length) (W - (j + (cTermRho Fr).length)))))
        (cylTable M o Φ fun i => cTermLowerWord β (((v + (i : ℕ) : ℕ) : ℝ) / c) L)
        (Fr.cls Fr.V0 (toLetters β (digitsLF β ((v : ℝ) / c)
          (j + (cTermRho Fr).length) (W - (j + (cTermRho Fr).length)))))
        ⟨(lowFirst M).run (toLetters β (digitsLF β ((v : ℝ) / c) L
            (j + (cTermRho Fr).length - L))) id, cfOrbT_run_reset_mem Fr hLj hreset⟩ := by
  have hβ : 1 < β := hP.2.1
  have hy : (0 : ℝ) ≤ (v : ℝ) / c := div_nonneg (Nat.cast_nonneg _) hc.le
  have hLT := cfOrb_le_top (β := β) (S := S) ((v : ℝ) / c) L
  have htT := cfOrb_top_le (β := β) (S := S) ((v : ℝ) / c) L
  have hTg : topPlace β ((v : ℝ) / c) + g0 β ≤ cfcmpTop β (S → S) ((v : ℝ) / c) L := by
    unfold cfcmpTop
    have := le_max_right L (topPlace β ((v : ℝ) / c))
    omega
  unfold cTermOrbitOut
  rw [cfOrb_upper_reverse _ hLT]
  set T := cfcmpTop β (S → S) ((v : ℝ) / c) L with hT
  set j₀ := j + (cTermRho Fr).length with hj₀
  set p := toLetters β (digitsLF β ((v : ℝ) / c) L (j - L)) ++
    toLetters β (List.replicate (g0 β) 0) with hp
  set wT := toLetters β (digitsLF β ((v : ℝ) / c) j₀ (T - j₀)) with hwT
  have hsplit : toLetters β (digitsLF β ((v : ℝ) / c) L (T - L)) = p ++ Fr.z ++ wT := by
    rw [show T - L = (j₀ - L) + (T - j₀) by omega, digitsLF_add, toLetters_append,
      show L + (j₀ - L) = j₀ by omega, hj₀, cfOrbT_word_reset Fr hLj hreset]
  have hlegal : LegalLF β (p ++ Fr.z ++ wT) := by
    rw [← hsplit]
    exact cfOrbT_legalLF_digitsLF hβ hy L (T - L) (by omega)
  have hwTl : LegalLF β wT := cfOrbT_legalLF_digitsLF hβ hy j₀ (T - j₀) (by omega)
  have hwTp : Padded β wT := cfOrbT_padded_digitsLF hβ _ (by omega) (by omega)
  have hwTf : FullLegal β wT := fullLegal_of_padded hP hwTl hwTp
  have hwW : toLetters β (digitsLF β ((v : ℝ) / c) j₀ (W - j₀)) =
      wT ++ zeros (Nat.succ_pos _) (W - T) := by
    rw [show W - j₀ = (T - j₀) + (W - T) by omega, digitsLF_add, toLetters_append,
      show j₀ + (T - j₀) = T by omega, cfOrbT_toLetters_digitsLF_zero hβ _ htT]
  rw [hsplit, Fr.orbitAvg_reset hP hlegal hwTp, hwW,
    cfOrbT_orbitVal_append_zeros hP (Nat.succ_pos _) Fr hwTf (W - T) _
      (cfOrbT_cylTable_run_zeros M o Φ hM0 _ (W - T))]
  congr 1
  apply Subtype.ext
  simp only
  rw [cfOrbT_word_reset Fr hLj hreset]

/-- Paper: c:finite-tail, (c:finite-tail-formula) with Lemma `c:frame-quotient`: for the word
`w` of `y` from `j₀` to a terminal cut `W` above the leading place (with `g₀` high zeros) and any
`ℓ ≥ j₀`, `g(V₀, w) ≡ A₀^{W} A₀^{−j₀} Ξ(∑_{j₀≤i<ℓ} e_iβ^{i−j₀}) · A₀^{−(ℓ−j₀)} Ξ(Y_ℓ) A₀^{ℓ−j₀}`
modulo `K`. -/
theorem cfOrbT_cls_reset (hW : WeakFiniteness) (hP : IsPisot β)
    (Fr : PisotFrame (lowFirst M) β) {y : ℝ} (hy : 0 ≤ y) {j₀ l W : ℕ} (hj₀l : j₀ ≤ l)
    (hj₀ : j₀ + g0 β ≤ topPlace β y) (hWt : topPlace β y + g0 β + 1 ≤ W) :
    Fr.cls Fr.V0 (toLetters β (digitsLF β y j₀ (W - j₀))) =
      Fr.A0 (Nat.succ_pos _) ^ W * (Fr.A0 (Nat.succ_pos _) ^ j₀)⁻¹ *
        (Fr.xi (Nat.succ_pos _) (∑ i ∈ Finset.range (l - j₀),
            (digitAt β y (j₀ + i) : ℝ) * β ^ i) *
          ((Fr.A0 (Nat.succ_pos _) ^ (l - j₀))⁻¹ * Fr.xi (Nat.succ_pos _) (Yh β y l) *
            Fr.A0 (Nat.succ_pos _) ^ (l - j₀))) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hlegal : LegalLF β (toLetters β (digitsLF β y j₀ (W - j₀))) :=
    cfOrbT_legalLF_digitsLF hβ hy j₀ (W - j₀) (by omega)
  have hpad : Padded β (toLetters β (digitsLF β y j₀ (W - j₀))) :=
    cfOrbT_padded_digitsLF hβ y (by omega) (by omega)
  have hβZ : β ∈ ZInv β := mem_zinv_self hP.1 hβ0.ne'
  have hYl : Yh β y l ∈ ZInv β := adjoin_le_zinv hP (Yh_mem y l)
  have hb : β ^ (l - j₀) * Yh β y l ∈ ZInv β :=
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hβZ _) hYl
  have hsum : ∑ i ∈ Finset.range (l - j₀), (digitAt β y (j₀ + i) : ℝ) * β ^ i =
      Yh β y j₀ - β ^ (l - j₀) * Yh β y l := by
    rw [cfOrbT_Yh_split hβ hy hj₀l]; ring
  have ha : ∑ i ∈ Finset.range (l - j₀), (digitAt β y (j₀ + i) : ℝ) * β ^ i ∈ ZInv β := by
    rw [hsum]
    exact Subalgebra.sub_mem _ (adjoin_le_zinv hP (Yh_mem y j₀)) hb
  rw [Fr.cls_eq_A0_xi hP (Nat.succ_pos _) Fr.V0_minImage hlegal hpad, length_toLetters,
    length_digitsLF, cfOrbT_valLF_digitsLF_eq_Yh hβ hy (by omega) (by omega),
    ← xi_mul_pow hW hP Fr hYl (l - j₀),
    ← Fr.xi_add hW hP (Nat.lt_succ_self _) (Nat.succ_pos _) ha hb, ← cfOrbT_Yh_split hβ hy hj₀l]
  have hpow : Fr.A0 (Nat.succ_pos ⌊β⌋₊) ^ W =
      Fr.A0 (Nat.succ_pos _) ^ (W - j₀) * Fr.A0 (Nat.succ_pos _) ^ j₀ := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow, mul_inv_cancel_right]

end Reset

section Table

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

theorem cfOrbT_min'_congr {s t : Finset ℕ} (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    s.min' hs = t.min' ht := by
  subst h; rfl

/-- Paper: c:finite-tail (with c:quotient-lift and the chart reading of `c:terminal`). On the
three low requirements, the terminal table `𝒯_{U,W,w}(x_v)` of the cylinder table equals the orbit
expectation of the product machine at the terminal cut `cfcmpTop`, for every common terminal cut
`W ≥ cfcmpTop`, once `w` is large (`hwN`, `hwh`). -/
theorem cfOrbT_table_eq (hW : WeakFiniteness) (hP : IsPisot β) (St : CTermSetup β M)
    (o : S → ℂ) {h₀ : ℕ} (Φ : (Fin h₀ → ℂ) → ℂ) (hM0 : M.step 0 M.initial = M.initial)
    (hc : 0 < St.c) {v₀ cmin : ℝ} (hv₀ : 0 < v₀) (hcmin : ∀ a ∈ caps β, cmin ≤ a)
    {N w : ℕ} (hN : 2 / v₀ < β ^ N)
    (hwN : cTermL β St.s w + w / 5 + g0 β + N ≤ cTermA3 β St.s * w + 3 * w / 4)
    (hwh : (h₀ : ℝ) / (St.c * β ^ w) < cmin - 2 * v₀) (v : ℕ)
    (hmark : ∀ l : ℕ, l + St.B.J₀ ≤ cTermR β St.s w →
      cTermMarkerTest St.B St.D0 (cTermR β St.s w) l
          (cTermPt β St.c St.D0 (cTermR β St.s w) v) →
        Yh β ((v : ℝ) / St.c) l = β ^ St.B.J₀ * (St.t₀ - ∑ k, (boxVec St.D0 St.B.P
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)) k :
            ℝ) * β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / St.c) l = chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / St.c) l ∧ rh β ((v : ℝ) / St.c) l < 2 * v₀ ∧
        ∀ i < l, digitAt β ((v : ℝ) / St.c) i = dg β (chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)))
            (l - 1 - i))
    (hsucc : cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w (v : ℝ))
    {W : ℕ} (hTW : cfcmpTop β (S → S) ((v : ℝ) / St.c) (cTermL β St.s w) ≤ W) :
    St.table (cylTable M o Φ) (cTermImage St.Fr St.s w W ((v : ℝ) / St.c)) W w
        (cTermPt β St.c St.D0 (cTermR β St.s w) (v : ℝ)) =
      cTermOrbitOut St.Fr (cylTable M o Φ) St.c (cTermL β St.s w)
        (cfcmpTop β (S → S) ((v : ℝ) / St.c) (cTermL β St.s w)) v := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hy0 : (0 : ℝ) ≤ (v : ℝ) / St.c := div_nonneg (Nat.cast_nonneg _) hc.le
  have hA3 := cTermA3_pos β St.s
  have hR : cTermR β St.s w = cTermA3 β St.s * w + w := by unfold cTermR; ring
  have hcmin1 : cmin ≤ 1 := hcmin 1 (one_mem_caps β)
  have hwA : w ≤ cTermA3 β St.s * w := Nat.le_mul_of_pos_left w (by omega)
  have hTt : topPlace β ((v : ℝ) / St.c) + g0 β + 1 ≤
      cfcmpTop β (S → S) ((v : ℝ) / St.c) (cTermL β St.s w) := by
    unfold cfcmpTop
    have : 0 < Fintype.card (S → S) := Fintype.card_pos_iff.mpr ⟨id⟩
    have := le_max_right (cTermL β St.s w) (topPlace β ((v : ℝ) / St.c))
    omega
  obtain ⟨⟨l₁, hl₁, hm₁⟩, ⟨j₁, hj₁, hr₁⟩, ⟨l₂, hl₂, hm₂⟩⟩ := hsucc
  generalize hx : cTermPt β St.c St.D0 (cTermR β St.s w) (v : ℝ) = x at hmark hm₁ hm₂ ⊢
  have hlo : (St.lowerSet w x).Nonempty := ⟨l₁, Finset.mem_filter.2 ⟨hl₁, hm₁⟩⟩
  have hup : (St.upperSet w x).Nonempty := ⟨l₂, Finset.mem_filter.2 ⟨hl₂, hm₂⟩⟩
  rw [CTermSetup.table, dite_eq_left hlo, dite_eq_left hup]
  obtain ⟨l, hl⟩ : ∃ l, (St.upperSet w x).min' hup = l := ⟨_, rfl⟩
  have hlmem := Finset.min'_mem _ hup
  rw [hl] at hlmem
  rw [hl]
  obtain ⟨hlband, hltest⟩ := Finset.mem_filter.1 hlmem
  have hlb := hlband
  unfold cTermUpperBand at hlb
  rw [Finset.mem_filter, Finset.mem_Icc] at hlb
  obtain ⟨hY, hrc, hr1, -, -⟩ := hmark l (by rw [hR]; exact hlb.2) hltest
  have hchartR : St.chartR w l x = rh β ((v : ℝ) / St.c) l := hrc.symm
  -- the increments stay below every cap at the upper marker
  have hwl : w ≤ l := by omega
  have hinc : ∀ j : ℕ, j ≤ h₀ →
      rh β ((v : ℝ) / St.c) l + (j : ℝ) / (St.c * β ^ l) < cmin := by
    intro j hj
    have hpw : β ^ w ≤ β ^ l := pow_le_pow_right₀ hβ.le hwl
    have h1 : (j : ℝ) / (St.c * β ^ l) ≤ (h₀ : ℝ) / (St.c * β ^ w) :=
      div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hj) (mul_pos hc (pow_pos hβ0 _))
        (mul_le_mul_of_nonneg_left hpw hc.le)
    obtain ⟨-, -, -, hr2, -⟩ := hmark l (by rw [hR]; exact hlb.2) hltest
    linarith
  have hcons : 0 ≤ St.chartR w l x ∧
      ∀ j ≤ h₀, St.chartR w l x + (j : ℝ) / (St.c * β ^ l) < 1 := by
    rw [hchartR]
    exact ⟨(rh_mem hβ hy0 l).1, fun j hj => (hinc j hj).trans_le hcmin1⟩
  rw [dite_eq_left hcons]
  -- the chart reads the actual digits below the marker
  have hC0 : ∀ i < l, St.chartDigit w l x 0 i = digitAt β ((v : ℝ) / St.c) i := by
    intro i hi
    unfold CTermSetup.chartDigit
    rw [hchartR, Nat.cast_zero, zero_div, add_zero, digitAt_eq_dg hβ hy0 hi]
  have hCj : ∀ j : ℕ, j ≤ h₀ → ∀ i < l,
      St.chartDigit w l x j i = digitAt β (((v + j : ℕ) : ℝ) / St.c) i := by
    intro j hj i hi
    unfold CTermSetup.chartDigit
    rw [hchartR, cfOrbT_digitAt_add hβ hc hcmin (hinc j hj) hi]
  -- the chart reset is the actual first reset
  have hresEq : St.resetSet w l x =
      (cTermResetBand β (cTermRho St.Fr).length St.s w).filter
        (cTermResetAt β (cTermRho St.Fr) ((v : ℝ) / St.c)) := by
    unfold CTermSetup.resetSet
    refine Finset.filter_congr fun j hj => ?_
    rw [cTermResetBand, Finset.mem_filter, Finset.mem_Icc] at hj
    unfold cTermResetAt CTermSetup.chartWordLF digitsLF
    have e : (List.range (cTermRho St.Fr).length).map (fun i => St.chartDigit w l x 0 (j + i)) =
        (List.range (cTermRho St.Fr).length).map
          (fun i => digitAt β ((v : ℝ) / St.c) (j + i)) :=
      List.map_congr_left fun i hi => hC0 _ (by rw [List.mem_range] at hi; omega)
    rw [e]
  have hres : (St.resetSet w l x).Nonempty := by
    rw [hresEq]; exact ⟨j₁, Finset.mem_filter.2 ⟨hj₁, hr₁⟩⟩
  rw [dite_eq_left hres]
  obtain ⟨j, hj⟩ : ∃ j, (St.resetSet w l x).min' hres = j := ⟨_, rfl⟩
  have hjmem := Finset.min'_mem _ hres
  rw [hj, hresEq] at hjmem
  rw [hj]
  obtain ⟨hjband, hjreset⟩ := Finset.mem_filter.1 hjmem
  rw [cTermResetBand, Finset.mem_filter, Finset.mem_Icc] at hjband
  have hend : cTermResetEnd β (cTermRho St.Fr) St.s w ((v : ℝ) / St.c) =
      j + (cTermRho St.Fr).length := by
    unfold cTermResetEnd
    have hne : ((cTermResetBand β (cTermRho St.Fr).length St.s w).filter
        (cTermResetAt β (cTermRho St.Fr) ((v : ℝ) / St.c))).Nonempty := hresEq ▸ hres
    rw [dite_eq_left hne, ← hj, cfOrbT_min'_congr hresEq.symm hne hres]
  have hLj : cTermL β St.s w ≤ j := hjband.1.1
  have hj₀b : j + (cTermRho St.Fr).length ≤ cTermL β St.s w + w / 5 := hjband.2
  -- the marker forces the leading place above the reset end
  have htpl : l ≤ topPlace β ((v : ℝ) / St.c) + N := cfOrbT_le_topPlace hβ hv₀ hN hr1
  have htp : j + (cTermRho St.Fr).length + g0 β ≤ topPlace β ((v : ℝ) / St.c) := by omega
  -- the chart state is the actual reset state
  have hchW : St.chartWordLF w l x (cTermL β St.s w)
      (j + (cTermRho St.Fr).length - cTermL β St.s w) = digitsLF β ((v : ℝ) / St.c)
        (cTermL β St.s w) (j + (cTermRho St.Fr).length - cTermL β St.s w) := by
    unfold CTermSetup.chartWordLF digitsLF
    exact List.map_congr_left fun i hi => hC0 _ (by rw [List.mem_range] at hi; omega)
  have hst : (lowFirst M).run (toLetters β (St.chartWordLF w l x (cTermL β St.s w)
      (j + (cTermRho St.Fr).length - cTermL β St.s w))) id ∈ St.Fr.V0 := by
    rw [hchW]; exact cfOrbT_run_reset_mem St.Fr hLj hjreset
  rw [dite_eq_left hst]
  -- the two orbit values
  unfold CTermSetup.tableAt
  rw [cfOrbT_orbitOut_reset hP St.Fr o Φ hM0 hc v (cTermL β St.s w) j W hLj hjreset htp hTW]
  unfold cTermImage
  rw [hend]
  have htab : (fun j' : Fin h₀ => toLetters β ((List.range (cTermL β St.s w)).map fun i =>
      St.chartDigit w l x j' (cTermL β St.s w - 1 - i))) =
      fun j' : Fin h₀ => cTermLowerWord β (((v + (j' : ℕ) : ℕ) : ℝ) / St.c) (cTermL β St.s w) := by
    funext j'
    unfold cTermLowerWord lowerDigits
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact hCj _ j'.2.le _ (by omega)
  have hsum : ∑ i ∈ Finset.range (l - (j + (cTermRho St.Fr).length)),
      (St.chartDigit w l x 0 (j + (cTermRho St.Fr).length + i) : ℝ) * β ^ i =
      ∑ i ∈ Finset.range (l - (j + (cTermRho St.Fr).length)),
        (digitAt β ((v : ℝ) / St.c) (j + (cTermRho St.Fr).length + i) : ℝ) * β ^ i :=
    Finset.sum_congr rfl fun i hi => by
      rw [hC0 _ (by rw [Finset.mem_range] at hi; omega)]
  have hxi : chartXi St.Fr St.B.J₀ St.t₀ (boxVec St.D0 St.B.P (St.chartPt w l x)) =
      St.Fr.xi (Nat.succ_pos _) (Yh β ((v : ℝ) / St.c) l) := by
    unfold chartXi
    rw [hY]
    rfl
  have hstate : (⟨(lowFirst M).run (toLetters β (St.chartWordLF w l x (cTermL β St.s w)
      (j + (cTermRho St.Fr).length - cTermL β St.s w))) id, hst⟩ : St.Fr.V0) =
      ⟨(lowFirst M).run (toLetters β (digitsLF β ((v : ℝ) / St.c) (cTermL β St.s w)
        (j + (cTermRho St.Fr).length - cTermL β St.s w))) id,
        cfOrbT_run_reset_mem St.Fr hLj hjreset⟩ := by
    apply Subtype.ext
    simp only
    rw [hchW]
  rw [htab, hsum, hxi, hstate, cfOrbT_cls_reset hW hP St.Fr hy0 (l := l) (by omega) htp
    (by omega)]

end Table

end GelfondSarnak.PisotNumeration
