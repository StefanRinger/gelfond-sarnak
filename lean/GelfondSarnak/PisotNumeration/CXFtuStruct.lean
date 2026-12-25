import GelfondSarnak.PisotNumeration.CXFtuTbl
import GelfondSarnak.PisotNumeration.CXFtuRuns
import GelfondSarnak.PisotNumeration.CXFtuBlock

/-!
# The structure of one dyadic block

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables":
"The deep remainder `r_{−JW}` is read from the frozen index and the grid cell of the upper
coordinate at depth `(J − 1)W` (`c:window-reading` (b)); both are functions of the integer parts
of `v·u` for a fixed vector `u`, which change `O(|u| Y^s)` times on the block". On a block
`[lb, hb)` on which `v(n)` is monotone, `cxftu_block_struct` gives the deep pieces (the runs of
these integer parts, `cxftu_floor_runs`), the constancy of the deep data `cxftuDeep` on each
piece off the failures, and the identification of the projected output with the double table
`cxftuTbl` (`cxftu_proj_eq`, `cxftu_tbl_eq_proj`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- The deep data agree when the integer parts of `v·u` agree and both grid cells are good. -/
theorem cxftu_deep_congr (hP : IsPisot β) (hd : 2 ≤ dimP β) (hcode : CTorCodeStatement β)
    (FrN : PisotFrame (lowFirst M) β) {R W : ℕ} (hR : 0 < R)
    (read : (Fin (dimP β) → Fin R) → List ℕ) (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * W),
      κ.word.drop W = read g)
    (hW : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ W) {J : ℕ} (hJ : 1 ≤ J)
    (w : ℕ) {v v' : ℕ}
    (hfl : (fun k => ⌊(v : ℝ) * cxftuU (β := β) J W R k⌋) =
      fun k => ⌊(v' : ℝ) * cxftuU (β := β) J W R k⌋)
    (hg : csmp4GridIdx R hR (cnegPt β ((J - 1) * W) (v : ℝ)) ∉ bad)
    (hg' : csmp4GridIdx R hR (cnegPt β ((J - 1) * W) (v' : ℝ)) ∉ bad) :
    cxftuDeep FrN (J * W) w (ccharRemNeg β (v : ℝ) (J * W)) =
      cxftuDeep FrN (J * W) w (ccharRemNeg β (v' : ℝ) (J * W)) := by
  obtain ⟨h1, h2⟩ := cxftu_label_congr (β := β) hR hfl
  rw [cxftu_rem_decode hP hd hcode hR read bad hread hW v hJ hg,
    cxftu_rem_decode hP hd hcode hR read bad hread hW v' hJ hg', h1, h2]

/-- Paper: c:full-automata (quantitative evaluation): the deep pieces of a block, the
constancy of the deep data on them, and the double table off the failures. -/
theorem cxftu_block_struct (hW : WeakFiniteness) (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (hcode : CTorCodeStatement β) (hM0 : M.step 0 M.initial = M.initial)
    (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S) (o : S → ℝ → ℂ) (B : CTermBox β)
    (t₀ : ℝ) (s : ℕ) {v₀ cmin : ℝ} (hv₀ : 0 < v₀) (hcmin : ∀ a ∈ caps β, cmin ≤ a) {N w : ℕ}
    (hN : 2 / v₀ < β ^ N)
    (hwN : cTermL β s w + w / 5 + g0 β + N ≤ cTermA3 β s * w + 3 * w / 4)
    (hwh : ((1 : ℕ) : ℝ) / ((1 : ℝ) * β ^ w) < cmin - 2 * v₀) (A₄ cls W₁ J : ℕ) (hJ : 1 ≤ J)
    (hmark : ∀ v : ℕ, ∀ D : ℕ, 0 < D → ∀ l : ℕ, l + B.J₀ ≤ cTermR β s w →
      cTermMarkerTest B D (cTermR β s w) l (cTermPt β 1 D (cTermR β s w) v) →
        Yh β ((v : ℝ) / 1) l = β ^ B.J₀ * (t₀ - ∑ k, (boxVec D B.P
          (Amul^[cTermR β s w - l - B.J₀] (cTermPt β 1 D (cTermR β s w) v)) k : ℝ) *
            β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / 1) l = chartRem β D B.P B.J₀ t₀
          (Amul^[cTermR β s w - l - B.J₀] (cTermPt β 1 D (cTermR β s w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / 1) l ∧ rh β ((v : ℝ) / 1) l < 2 * v₀ ∧
        ∀ i < l, digitAt β ((v : ℝ) / 1) i = dg β (chartRem β D B.P B.J₀ t₀
          (Amul^[cTermR β s w - l - B.J₀] (cTermPt β 1 D (cTermR β s w) v))) (l - 1 - i))
    {R : ℕ} (hR : 0 < R) (read : (Fin (dimP β) → Fin R) → List ℕ)
    (bad : Set (Fin (dimP β) → Fin R))
    (hread : ∀ g ∉ bad, ∀ q ∈ ctorCell R g, ∀ κ : CTorCoding β q (2 * w),
      κ.word.drop w = read g)
    (hWc : 2 * (2 * cnegSB0 β * cnegSPowM β) ^ (dimP β - 1) < β ^ w)
    (vN : ℕ → ℕ) {lb hb : ℕ} (hlb : 1 ≤ lb) (hlbhb : lb < hb)
    (hmono : ∀ n n', lb ≤ n → n ≤ n' → n' < hb → vN n ≤ vN n')
    (Fail : Finset ℕ) (I : ℕ → Prop)
    (hbad : ∀ n ∈ Ico lb hb, n ∉ Fail →
      csmp4GridIdx R hR (cnegPt β ((J - 1) * w) (vN n : ℝ)) ∉ bad)
    (hgn : ∀ n ∈ Ico lb hb, I n → n ∉ Fail →
      cTermLowSuccess β B (cTermRho FrP) 1 (FrP.D0 (Nat.succ_pos _)) s w (vN n : ℝ) ∧
      cTermLowSuccess β B (cTermRho FrN) 1 (FrN.D0 (Nat.succ_pos _)) s w (vN n : ℝ) ∧
      cfcmpTop β (S → S) ((vN n : ℝ) / 1) (cTermL β s w) ≤ W₁ ∧
      (∃ j ∈ Icc (A₄ * w) ((A₄ + 1) * w),
        cxftbNegLFAt β (vN n) j (cTermRho FrN).length = toLetters β (cTermRho FrN)) ∧
      (∃ m ∈ Icc (J * w) (J * w + w),
        cxftbNegLFAt β (vN n) m (cTermRho FrN).length = toLetters β (cTermRho FrN)) ∧
      (A₄ + 1) * w + (cTermRho FrN).length ≤ J * w ∧
      J * w + w + (cTermRho FrN).length ≤ ccharEntryIndex β (vN n : ℝ) ∧
      (FrN.D0 (Nat.succ_pos _) : ℤ) ∣ (vN n : ℤ) - cls) :
    ∃ (mℓ : ℕ) (aℓ : ℕ → ℕ), Monotone aℓ ∧ aℓ 0 ≤ lb ∧ hb ≤ aℓ mℓ ∧
      (mℓ : ℝ) ≤ ∑ k, (|cxftuU (β := β) J w R k| * ((vN (hb - 1) : ℝ) - vN lb) + 1) + 1 ∧
      (∀ j < mℓ, ∀ n ∈ cfOrbPiece aℓ lb hb j, ∀ n' ∈ cfOrbPiece aℓ lb hb j, n ∉ Fail →
        n' ∉ Fail → cxftuDeep FrN (J * w) w (ccharRemNeg β (vN n : ℝ) (J * w)) =
          cxftuDeep FrN (J * w) w (ccharRemNeg β (vN n' : ℝ) (J * w))) ∧
      ∀ n ∈ Ico lb hb, I n → n ∉ Fail →
        ((Fintype.card S : ℂ))⁻¹ * cxftbProj FrP FrN rad o (vN n) =
          cxftuTbl FrP FrN B t₀ s rad o A₄ w cls W₁
            (cxftuDeep FrN (J * w) w (ccharRemNeg β (vN n : ℝ) (J * w)))
            (cTermImage FrP s w W₁ ((vN n : ℝ) / 1))
            (cTermPt β 1 (FrP.D0 (Nat.succ_pos _) * FrN.D0 (Nat.succ_pos _)) (cTermR β s w)
              (vN n : ℝ)) := by
  obtain ⟨mℓ, aℓ, hmℓ, haℓ, haℓ0, haℓm, hfl⟩ :=
    cxftu_floor_runs (fun n => (vN n : ℝ)) (cxftuU (β := β) J w R) hlbhb
      (fun n n' h1 h2 h3 => by exact_mod_cast hmono n n' h1 h2 h3)
  refine ⟨mℓ, aℓ, haℓ, haℓ0.le, haℓm, hmℓ, ?_, ?_⟩
  · intro j hj n hn n' hn' hnF hn'F
    have hn1 := (cxftu_piece_eq_Ico (a := aℓ) (hb := hb) (j := j) hlb) ▸ hn
    have hn1' := (cxftu_piece_eq_Ico (a := aℓ) (hb := hb) (j := j) hlb) ▸ hn'
    rw [mem_Ico] at hn1 hn1'
    have hI : n ∈ Ico lb hb := mem_Ico.2 ⟨le_of_max_le_right hn1.1, lt_of_lt_of_le hn1.2
      (min_le_right _ _)⟩
    have hI' : n' ∈ Ico lb hb := mem_Ico.2 ⟨le_of_max_le_right hn1'.1, lt_of_lt_of_le hn1'.2
      (min_le_right _ _)⟩
    have hf := hfl j hj n (mem_Ico.2 ⟨le_of_max_le_left hn1.1, lt_of_lt_of_le hn1.2
      (min_le_left _ _)⟩) n' (mem_Ico.2 ⟨le_of_max_le_left hn1'.1, lt_of_lt_of_le hn1'.2
      (min_le_left _ _)⟩)
    exact cxftu_deep_congr hP hd hcode FrN hR read bad hread hWc hJ w hf (hbad n hI hnF)
      (hbad n' hI' hn'F)
  · intro n hn hIn hnF
    obtain ⟨hsP, hsN, hTW, hcen, hres, hK, hj, hcls⟩ := hgn n hn hIn hnF
    refine cxftu_tbl_eq_proj FrP FrN B t₀ s rad o A₄ w cls W₁ (J * w) (vN n) ?_
    exact cxftu_proj_eq hW hP hd hM0 FrP FrN rad o B t₀ s hv₀ hcmin hN hwN hwh A₄ (J * w) cls W₁
      (vN n) (hmark (vN n)) hsP hsN hTW hcen (by simpa [add_comm] using hres) hK
      (by simpa [add_assoc] using hj) hcls

end GelfondSarnak.PisotNumeration
