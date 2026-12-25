import GelfondSarnak.PisotNumeration.CXFtsNegTab
import GelfondSarnak.PisotNumeration.CTermTableCongr

/-!
# The consistent negative table and its reading data

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables":
"Lemma `c:ray-tori` through the finite negative band". The negative table `cxftsNegTab` reads, at
the first upper marker `l` of the negative frame, the chart remainder `r = r_l`, its digits
`dg(r, i)` for `i < l + (A₄+1)w + |ρ|` (the positive digits below `l`, the central negative band and
the central reset), and the box vector of the marker (the class of the chart high value). This file

* restricts the table to consistent chart remainders `0 ≤ r < 1` (`cxftuNegTab`); on actual
  inputs the remainder is consistent, so nothing changes there (`cxftu_negTab_eq_of_cons`);
* proves that the table depends only on the upper marker set, the digits of the remainder up to
  the depth `l + (A₄+1)w + |ρ|` and the box vector (`cxftu_negTab_congr`);
* proves periodicity modulo `ℤ^d` and the bound by one.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- The negative table once the upper marker `l`, the chart remainder `r` and the chart high
value `Y` are known. -/
def cxftuInner (St : CTermSetup β M) (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls : ℕ)
    (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S) (l : ℕ) (r Y : ℝ) : ℂ :=
  if hc : (cxftsCenSet St A₄ w l r).Nonempty then
    St.Fr.orbitVal St.Fr.V0
      (fun L => o (cxftbBack (lowFirst M) ((lowFirst M).image St.Fr.V0
          (cxftsNegWord β l r 0 ((cxftsCenSet St A₄ w l r).min' hc)))
          (cxftbClose St.Fr (Nat.succ_pos _)) L (rad s)) δ.2.2)
      (St.Fr.A0 (Nat.succ_pos _) ^ (cxftbClose St.Fr (Nat.succ_pos _)).length *
          St.Fr.xi (Nat.succ_pos _) ((cls : ℝ) - Y +
            valLF β (cxftbClose St.Fr (Nat.succ_pos _))) * δ.1)
      δ.2.1
  else 0

theorem cxftu_negTab_inner (St : CTermSetup β M) (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls : ℕ)
    (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S) (x : Fin (dimP β) → ℝ) :
    cxftsNegTab St rad o A₄ w cls δ s x =
      if hup : (St.upperSet w x).Nonempty then
        cxftuInner St rad o A₄ w cls δ s ((St.upperSet w x).min' hup)
          (St.chartR w ((St.upperSet w x).min' hup) x)
          (cxftsY0 St w ((St.upperSet w x).min' hup) x)
      else 0 := rfl

/-- The depth `(A₄+1)w + |ρ|` of the negative digits read below the marker. -/
def cxftuDepth (St : CTermSetup β M) (A₄ w : ℕ) : ℕ := (A₄ + 1) * w + (cTermRho St.Fr).length

omit [Fact (IsIntegral ℤ β)] in
theorem cxftu_negWord_congr {l : ℕ} {r r' : ℝ} {E : ℕ} (h : ∀ i < l + E, dg β r' i = dg β r i)
    {j n : ℕ} (hjn : j + n ≤ E) : cxftsNegWord β l r' j n = cxftsNegWord β l r j n := by
  unfold cxftsNegWord
  congr 1
  refine List.map_congr_left fun i hi => h _ ?_
  rw [List.mem_range] at hi
  omega

/-- The inner table depends on the remainder only through its digits up to the depth
`l + (A₄+1)w + |ρ|`. -/
theorem cxftu_inner_congr (St : CTermSetup β M) (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls : ℕ)
    (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S) (l : ℕ) {r r' : ℝ} (Y : ℝ)
    (h : ∀ i < l + cxftuDepth St A₄ w, dg β r' i = dg β r i) :
    cxftuInner St rad o A₄ w cls δ s l r' Y = cxftuInner St rad o A₄ w cls δ s l r Y := by
  classical
  have hC : cxftsCenSet St A₄ w l r' = cxftsCenSet St A₄ w l r := by
    unfold cxftsCenSet
    refine Finset.filter_congr fun j hj => ?_
    rw [cxftu_negWord_congr h (by unfold cxftuDepth; have := (Finset.mem_Icc.1 hj).2; omega)]
  unfold cxftuInner
  by_cases hc : (cxftsCenSet St A₄ w l r).Nonempty
  · have hc' : (cxftsCenSet St A₄ w l r').Nonempty := hC ▸ hc
    rw [dif_pos hc, dif_pos hc']
    have hmin : (cxftsCenSet St A₄ w l r').min' hc' = (cxftsCenSet St A₄ w l r).min' hc :=
      CTermSetup.cterm_min'_congr hC hc' hc
    have hm₁ : (cxftsCenSet St A₄ w l r).min' hc ≤ (A₄ + 1) * w :=
      (Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.min'_mem _ hc)).1).2
    rw [hmin, cxftu_negWord_congr h (by unfold cxftuDepth; omega)]
  · rw [dif_neg hc, dif_neg (by rw [hC]; exact hc)]

/-- The chart high value depends only on the digits below the marker and the box vector. -/
theorem cxftu_Y0_congr (St : CTermSetup β M) (w l : ℕ) {x x' : Fin (dimP β) → ℝ}
    (hd : ∀ i < l, dg β (St.chartR w l x') i = dg β (St.chartR w l x) i)
    (hb : boxVec St.D0 St.B.P (St.chartPt w l x') = boxVec St.D0 St.B.P (St.chartPt w l x)) :
    cxftsY0 St w l x' = cxftsY0 St w l x := by
  unfold cxftsY0 CTermSetup.chartDigit
  rw [hb]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Nat.cast_zero, zero_div, add_zero]
  rw [hd _ (by have := Finset.mem_range.1 hi; omega)]

/-- Paper: c:full-automata (quantitative evaluation). The negative table depends only on the
upper marker set, and at the first upper marker on the digits of the chart remainder up to the
depth `l + (A₄+1)w + |ρ|` and on the box vector. -/
theorem cxftu_negTab_congr (St : CTermSetup β M) (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls : ℕ)
    (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S) {x x' : Fin (dimP β) → ℝ}
    (hU : St.upperSet w x' = St.upperSet w x) (hup : (St.upperSet w x).Nonempty)
    (hdig : ∀ i < (St.upperSet w x).min' hup + cxftuDepth St A₄ w,
      dg β (St.chartR w ((St.upperSet w x).min' hup) x') i =
        dg β (St.chartR w ((St.upperSet w x).min' hup) x) i)
    (hbox : boxVec St.D0 St.B.P (St.chartPt w ((St.upperSet w x).min' hup) x') =
      boxVec St.D0 St.B.P (St.chartPt w ((St.upperSet w x).min' hup) x)) :
    cxftsNegTab St rad o A₄ w cls δ s x' = cxftsNegTab St rad o A₄ w cls δ s x := by
  rw [cxftu_negTab_inner, cxftu_negTab_inner]
  have hup' : (St.upperSet w x').Nonempty := hU ▸ hup
  rw [dif_pos hup, dif_pos hup']
  have hmin : (St.upperSet w x').min' hup' = (St.upperSet w x).min' hup :=
    CTermSetup.cterm_min'_congr hU hup' hup
  rw [hmin]
  generalize (St.upperSet w x).min' hup = l at hdig hbox ⊢
  rw [cxftu_Y0_congr St w l (fun i hi => hdig i (by omega)) hbox]
  exact cxftu_inner_congr St rad o A₄ w cls δ s l _ hdig

open Classical in
/-- Paper: c:full-automata. The negative table on consistent chart remainders: the table
`cxftsNegTab` where the remainder at the first upper marker lies in `[0, 1)`, and `0`
elsewhere. -/
def cxftuNegTab (St : CTermSetup β M) (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls : ℕ)
    (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S) (x : Fin (dimP β) → ℝ) : ℂ :=
  if hup : (St.upperSet w x).Nonempty then
    if 0 ≤ St.chartR w ((St.upperSet w x).min' hup) x ∧
        St.chartR w ((St.upperSet w x).min' hup) x < 1 then
      cxftsNegTab St rad o A₄ w cls δ s x
    else 0
  else 0

theorem cxftu_negTab_eq_of_cons (St : CTermSetup β M) (rad : S → S) (o : S → ℝ → ℂ)
    (A₄ w cls : ℕ) (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S) {x : Fin (dimP β) → ℝ}
    (hup : (St.upperSet w x).Nonempty)
    (h0 : 0 ≤ St.chartR w ((St.upperSet w x).min' hup) x)
    (h1 : St.chartR w ((St.upperSet w x).min' hup) x < 1) :
    cxftuNegTab St rad o A₄ w cls δ s x = cxftsNegTab St rad o A₄ w cls δ s x := by
  unfold cxftuNegTab
  rw [dif_pos hup, if_pos ⟨h0, h1⟩]

/-- The consistent negative table is periodic modulo `ℤ^d`. -/
theorem cxftu_negTab_add (hW : WeakFiniteness) (hP : IsPisot β) (St : CTermSetup β M)
    (ht : St.t₀ ∈ ZInv β) (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls : ℕ)
    (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    cxftuNegTab St rad o A₄ w cls δ s (x + fun k => (z k : ℝ)) =
      cxftuNegTab St rad o A₄ w cls δ s x := by
  unfold cxftuNegTab
  simp only [St.cfOrb_upperSet_add, St.cfOrb_chartR_add, cxfts_negTab_add hW hP St ht]

/-- The consistent negative table is bounded by one. -/
theorem cxftu_norm_negTab_le (St : CTermSetup β M) (rad : S → S) (o : S → ℝ → ℂ)
    (ho : ∀ s x, ‖o s x‖ ≤ 1) (A₄ w cls : ℕ) (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S)
    (x : Fin (dimP β) → ℝ) : ‖cxftuNegTab St rad o A₄ w cls δ s x‖ ≤ 1 := by
  unfold cxftuNegTab
  split_ifs
  · exact cxfts_norm_negTab_le St rad o ho A₄ w cls δ s x
  · simp
  · simp

end GelfondSarnak.PisotNumeration
