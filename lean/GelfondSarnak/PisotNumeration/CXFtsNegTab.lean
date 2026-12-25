import GelfondSarnak.PisotNumeration.CXFtsScale
import GelfondSarnak.PisotNumeration.CFOrbPeriodic
import GelfondSarnak.PisotNumeration.CFOrbTTable

/-!
# The negative table of the projected output

Paper, proof of Theorem `c:full-automata`, paragraph "Finite data for the projected output":
"the central cover gives its high value modulo `D₀𝒪`" and "The central resets determine their
terminal images jointly". The negative factor `Γ_s(v)` (`cxftbNegTab` at the constant state `s`)
is read from the chart of the negative frame `St.Fr = Fr₋` (markers at `D₋ = Fr₋.D0`, `c = 1`):

* the first upper marker `l` and its chart remainder `r = r_l(v)`;
* the negative digits `e_{−(k+1)}(v) = dg(r, l + k)` (`cxfts_negDigit_eq_dg`), hence the first
  central reset `m₁ ∈ [A₄w, (A₄+1)w]` and the central word `w_c` above it;
* the high value `Y_0(v) = ∑_{i<l} e_i β^i + β^l Y_l(v)` with `Y_l` from the box vector
  (Lemma `c:quotient-lift`);
* the residue `cls ≡ v (mod D₋)` (fixed on the progression subcuts `cxftsSubCut`);
* the deep data `δ = (A^m Ξ(r_{−m})⁻¹, deep reset state, C(v))`.

`cxftsNegTab` is this table; `cxfts_negTab_eq` identifies it with `Γ_s(v)` (Lemma
`c:frame-quotient` through `cxfts_negTab_two` and `cxfts_negClass_split`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

variable (β) in
/-- The negative word at the places `−(j+1), …, −(j+n)` (low first) read from the remainder `r`
at the place `l`. -/
def cxftsNegWord (l : ℕ) (r : ℝ) (j n : ℕ) : List (Dig β) :=
  toLetters β ((List.range n).map fun i => dg β r (l + (j + n - 1 - i)))

open Classical in
/-- The admissible central resets read from the chart remainder `r` at the marker `l`. -/
def cxftsCenSet (St : CTermSetup β M) (A₄ w l : ℕ) (r : ℝ) : Finset ℕ :=
  (Finset.Icc (A₄ * w) ((A₄ + 1) * w)).filter fun j =>
    cxftsNegWord β l r j (cTermRho St.Fr).length = toLetters β (cTermRho St.Fr)

/-- The high value `Y_0 = ∑_{i<l} e_i β^i + β^l Y_l` read from the chart at the marker `l`. -/
def cxftsY0 (St : CTermSetup β M) (w l : ℕ) (x : Fin (dimP β) → ℝ) : ℝ :=
  ∑ i ∈ Finset.range l, (St.chartDigit w l x 0 i : ℝ) * β ^ i +
    β ^ l * (β ^ St.B.J₀ * (St.t₀ - ∑ k, (boxVec St.D0 St.B.P (St.chartPt w l x) k : ℝ) *
      β ^ (k : ℕ)))

open Classical in
/-- Paper: c:full-automata. The negative table: the orbit value at `V₀` of the class
`A^{|u|} Ξ(cls − Y_0 + val u) · δ₁` at the deep state `δ₂`, of the table read at the states
transported back to the central exit image `V₀·w_c` (`0` off the chart). -/
def cxftsNegTab (St : CTermSetup β M) (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls : ℕ)
    (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S) (x : Fin (dimP β) → ℝ) : ℂ :=
  if hup : (St.upperSet w x).Nonempty then
    if hc : (cxftsCenSet St A₄ w ((St.upperSet w x).min' hup)
        (St.chartR w ((St.upperSet w x).min' hup) x)).Nonempty then
      St.Fr.orbitVal St.Fr.V0
        (fun L => o (cxftbBack (lowFirst M) ((lowFirst M).image St.Fr.V0
            (cxftsNegWord β ((St.upperSet w x).min' hup)
              (St.chartR w ((St.upperSet w x).min' hup) x) 0
              ((cxftsCenSet St A₄ w ((St.upperSet w x).min' hup)
                (St.chartR w ((St.upperSet w x).min' hup) x)).min' hc)))
            (cxftbClose St.Fr (Nat.succ_pos _)) L (rad s)) δ.2.2)
        (St.Fr.A0 (Nat.succ_pos _) ^ (cxftbClose St.Fr (Nat.succ_pos _)).length *
            St.Fr.xi (Nat.succ_pos _) ((cls : ℝ) - cxftsY0 St w ((St.upperSet w x).min' hup) x +
              valLF β (cxftbClose St.Fr (Nat.succ_pos _))) * δ.1)
        δ.2.1
    else 0
  else 0

omit [Fact (IsIntegral ℤ β)] in
/-- `Ξ` kills the multiples of `D₀`. -/
theorem cxfts_xi_D0_mul (hW : WeakFiniteness) (hP : IsPisot β) (F : PisotFrame (lowFirst M) β)
    (k : ℤ) : F.xi (Nat.succ_pos _) (((F.D0 (Nat.succ_pos _) : ℤ) * k : ℤ) : ℝ) = 1 := by
  have h1 : (1 : ℝ) ∈ ZInv β := Subalgebra.one_mem _
  have h := F.xi_zsmul hW hP (Nat.lt_succ_self _) (Nat.succ_pos _) h1
    ((F.D0 (Nat.succ_pos _) : ℤ) * k)
  rw [mul_one] at h
  rw [h, zpow_mul, zpow_natCast]
  unfold PisotFrame.D0
  rw [pow_orderOf_eq_one, one_zpow]

/-- Paper: c:full-automata, Lemma `c:frame-quotient` on the chart of the negative frame: if the
first upper marker of the negative frame reads the remainder, the digits and the high value of
`v` (Lemma `c:quotient-lift`, CTermTerminal part 1), if there is a central reset in
`[A₄w, (A₄+1)w]`, a deep reset at `m ≥ (A₄+1)w + |ρ|` above the first entry and `v ≡ cls`
modulo `D₋`, then the negative factor is the negative table at the torus point of `v`. -/
theorem cxfts_negTab_eq (hW : WeakFiniteness) (hP : IsPisot β) (St : CTermSetup β M)
    (rad : S → S) (o : S → ℝ → ℂ) {A₄ w cls v m : ℕ}
    (hmark : ∀ l : ℕ, l + St.B.J₀ ≤ cTermR β St.s w →
      cTermMarkerTest St.B St.D0 (cTermR β St.s w) l
          (cTermPt β 1 St.D0 (cTermR β St.s w) (v : ℝ)) →
        Yh β (v : ℝ) l = β ^ St.B.J₀ * (St.t₀ - ∑ k, (boxVec St.D0 St.B.P
          (St.chartPt w l (cTermPt β 1 St.D0 (cTermR β St.s w) (v : ℝ))) k : ℝ) *
            β ^ (k : ℕ)) ∧
        rh β (v : ℝ) l = St.chartR w l (cTermPt β 1 St.D0 (cTermR β St.s w) (v : ℝ)) ∧
        ∀ i < l, digitAt β (v : ℝ) i =
          dg β (St.chartR w l (cTermPt β 1 St.D0 (cTermR β St.s w) (v : ℝ))) (l - 1 - i))
    (hup : (St.upperSet w (cTermPt β 1 St.D0 (cTermR β St.s w) (v : ℝ))).Nonempty)
    (hcen : ∃ j ∈ Finset.Icc (A₄ * w) ((A₄ + 1) * w),
      cxftbNegLFAt β v j (cTermRho St.Fr).length = toLetters β (cTermRho St.Fr))
    (hm : (A₄ + 1) * w + (cTermRho St.Fr).length ≤ m)
    (hd : cxftbNegLFAt β v m (cTermRho St.Fr).length = toLetters β (cTermRho St.Fr))
    (hj : m + (cTermRho St.Fr).length ≤ ccharEntryIndex β (v : ℝ))
    (hcls : (St.D0 : ℤ) ∣ (v : ℤ) - cls) :
    ∃ hy : (lowFirst M).run (cxftbNegLFAt β v m (ccharEntryIndex β (v : ℝ) - m)) id ∈ St.Fr.V0,
    ∀ s : S, cxftbNegTab St.Fr rad o v (fun _ => s) =
      cxftsNegTab St rad o A₄ w cls
        (St.Fr.A0 (Nat.succ_pos _) ^ m *
            (St.Fr.xi (Nat.succ_pos _) (ccharRemNeg β (v : ℝ) m))⁻¹, ⟨_, hy⟩,
          ccharEntryState β (v : ℝ)) s
        (cTermPt β 1 St.D0 (cTermR β St.s w) (v : ℝ)) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  set x := cTermPt β 1 St.D0 (cTermR β St.s w) (v : ℝ) with hx
  set l := (St.upperSet w x).min' hup with hl
  have hlmem := Finset.mem_filter.1 (Finset.min'_mem _ hup)
  have hR : cTermR β St.s w = cTermA3 β St.s * w + w := by unfold cTermR; ring
  have hlR : l + St.B.J₀ ≤ cTermR β St.s w := by
    have := (Finset.mem_filter.1 hlmem.1).2
    rw [hR]; exact this
  obtain ⟨hY, hr, hdig⟩ := hmark l hlR hlmem.2
  set r := St.chartR w l x with hrdef
  have hneg : ∀ j n, cxftbNegLFAt β v j n = cxftsNegWord β l r j n := fun j n =>
    cxfts_negLFAt_eq hβ v hr j n
  have hcne : (cxftsCenSet St A₄ w l r).Nonempty := by
    obtain ⟨j, hj, hjr⟩ := hcen
    exact ⟨j, Finset.mem_filter.2 ⟨hj, by rw [← hneg]; exact hjr⟩⟩
  set m₁ := (cxftsCenSet St A₄ w l r).min' hcne with hm₁def
  have hm₁ := Finset.mem_filter.1 (Finset.min'_mem _ hcne)
  have hc : cxftbNegLFAt β v m₁ (cTermRho St.Fr).length = toLetters β (cTermRho St.Fr) := by
    rw [hneg]; exact hm₁.2
  have hm₁le : m₁ + (cTermRho St.Fr).length ≤ m := by
    have := (Finset.mem_Icc.1 hm₁.1).2; omega
  obtain ⟨hy, hT⟩ := cxfts_negTab_two hP St.Fr rad o hc hm₁le hd hj
  refine ⟨hy, fun s => ?_⟩
  rw [hT, cxfts_negClass_split hW hP]
  unfold cxftsNegTab
  rw [dite_cond_eq_true (eq_true hup)]
  rw [dite_cond_eq_true (eq_true hcne)]
  -- the high value at `0` read from the chart
  have hY0 : Yh β (v : ℝ) 0 = cxftsY0 St w l x := by
    rw [cfOrbT_Yh_split hβ hv0 (Nat.zero_le l), Nat.sub_zero, hY]
    unfold cxftsY0
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [zero_add, hdig i (Finset.mem_range.1 hi)]
    unfold CTermSetup.chartDigit
    simp only [Nat.cast_zero, zero_div, add_zero]
    rfl
  -- the central factor
  have hr0 : ccharRemNeg β (v : ℝ) 0 = (v : ℝ) - Yh β (v : ℝ) 0 := by
    show ccharRem0 β (v : ℝ) = _
    rw [cxfts_rem0_eq_rh hβ hv0]
    unfold rh
    rw [pow_zero, div_one]
  obtain ⟨k, hk⟩ := hcls
  have hsplit : ccharRemNeg β (v : ℝ) 0 + valLF β (cxftbClose St.Fr (Nat.succ_pos _)) =
      (((St.D0 : ℤ) * k : ℤ) : ℝ) +
        ((cls : ℝ) - Yh β (v : ℝ) 0 + valLF β (cxftbClose St.Fr (Nat.succ_pos _))) := by
    rw [hr0, ← hk]
    push_cast
    ring
  have hZ1 : ((((St.D0 : ℤ) * k : ℤ) : ℝ)) ∈ ZInv β := Subalgebra.intCast_mem _ _
  have hZ2 : (cls : ℝ) - Yh β (v : ℝ) 0 + valLF β (cxftbClose St.Fr (Nat.succ_pos _)) ∈
      ZInv β :=
    Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.natCast_mem _ _)
      (adjoin_le_zinv hP (Yh_mem _ _))) (adjoin_le_zinv hP (valLF_mem_adjoin _))
  have hxi : St.Fr.xi (Nat.succ_pos _)
      (ccharRemNeg β (v : ℝ) 0 + valLF β (cxftbClose St.Fr (Nat.succ_pos _))) =
      St.Fr.xi (Nat.succ_pos _)
        ((cls : ℝ) - cxftsY0 St w l x + valLF β (cxftbClose St.Fr (Nat.succ_pos _))) := by
    rw [hsplit, St.Fr.xi_add hW hP (Nat.lt_succ_self _) (Nat.succ_pos _) hZ1 hZ2]
    have h1 := cxfts_xi_D0_mul hW hP St.Fr k
    unfold CTermSetup.D0 at *
    rw [h1, one_mul, hY0]
  rw [hxi, ← hneg 0 m₁, ← mul_assoc]

/-- The chart high value changes by `D₀ β^{l+J₀}(…)` under lattice translations. -/
theorem cxfts_Y0_add (St : CTermSetup β M) (w l : ℕ) (x : Fin (dimP β) → ℝ)
    (z : Fin (dimP β) → ℤ) :
    ∃ y ∈ Algebra.adjoin ℤ ({β} : Set ℝ),
      cxftsY0 St w l (x + fun k => (z k : ℝ)) = cxftsY0 St w l x - (St.D0 : ℝ) * y := by
  have hβm : β ∈ Algebra.adjoin ℤ ({β} : Set ℝ) := Algebra.subset_adjoin (Set.mem_singleton β)
  set e := AmulZ^[St.R w - l - St.B.J₀] z with he
  refine ⟨β ^ l * (β ^ St.B.J₀ * ∑ k, (e k : ℝ) * β ^ (k : ℕ)), ?_, ?_⟩
  · exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hβm _)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hβm _) (Subalgebra.sum_mem _ fun k _ =>
        Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.pow_mem _ hβm _)))
  · unfold cxftsY0
    rw [St.cfOrb_chartDigit_add, St.cfOrb_chartPt_add, cfOrb_boxVec_add]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, Finset.sum_add_distrib]
    rw [show ∑ k, (St.D0 : ℝ) * (e k : ℝ) * β ^ (k : ℕ) =
        (St.D0 : ℝ) * ∑ k, (e k : ℝ) * β ^ (k : ℕ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]
    ring

/-- The negative table depends on the point only through the upper markers, the chart
remainders and the classes of the chart high values. -/
theorem cxfts_negTab_congr (St : CTermSetup β M) (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls : ℕ)
    (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S) {x x' : Fin (dimP β) → ℝ}
    (hU : St.upperSet w x' = St.upperSet w x) (hR : ∀ l, St.chartR w l x' = St.chartR w l x)
    (hY : ∀ l, St.Fr.xi (Nat.succ_pos _) ((cls : ℝ) - cxftsY0 St w l x' +
        valLF β (cxftbClose St.Fr (Nat.succ_pos _))) =
      St.Fr.xi (Nat.succ_pos _) ((cls : ℝ) - cxftsY0 St w l x +
        valLF β (cxftbClose St.Fr (Nat.succ_pos _)))) :
    cxftsNegTab St rad o A₄ w cls δ s x' = cxftsNegTab St rad o A₄ w cls δ s x := by
  unfold cxftsNegTab
  simp only [hU, hR, hY]

/-- Paper: c:full-automata. The negative table is periodic modulo `ℤ^d`. -/
theorem cxfts_negTab_add (hW : WeakFiniteness) (hP : IsPisot β) (St : CTermSetup β M)
    (ht : St.t₀ ∈ ZInv β) (rad : S → S) (o : S → ℝ → ℂ) (A₄ w cls : ℕ)
    (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    cxftsNegTab St rad o A₄ w cls δ s (x + fun k => (z k : ℝ)) =
      cxftsNegTab St rad o A₄ w cls δ s x := by
  refine cxfts_negTab_congr St rad o A₄ w cls δ s (St.cfOrb_upperSet_add w x z)
    (fun l => St.cfOrb_chartR_add w l x z) fun l => ?_
  obtain ⟨y, hy, hY⟩ := cxfts_Y0_add St w l x z
  have hβZ : β ∈ ZInv β := mem_zinv_self hP.1 (by linarith [hP.2.1])
  have h1 : cxftsY0 St w l x ∈ ZInv β := by
    unfold cxftsY0
    exact Subalgebra.add_mem _ (Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) (Subalgebra.pow_mem _ hβZ _))
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hβZ _) (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ hβZ _) (Subalgebra.sub_mem _ ht (Subalgebra.sum_mem _
          fun k _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
            (Subalgebra.pow_mem _ hβZ _)))))
  have hZ : (cls : ℝ) - cxftsY0 St w l x + valLF β (cxftbClose St.Fr (Nat.succ_pos _)) ∈
      ZInv β :=
    Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.natCast_mem _ _) h1)
      (adjoin_le_zinv hP (valLF_mem_adjoin _))
  have e : (cls : ℝ) - (cxftsY0 St w l x - (St.D0 : ℝ) * y) +
      valLF β (cxftbClose St.Fr (Nat.succ_pos _)) =
      ((cls : ℝ) - cxftsY0 St w l x + valLF β (cxftbClose St.Fr (Nat.succ_pos _))) +
        (St.Fr.D0 (Nat.succ_pos _) : ℝ) * y := by
    unfold CTermSetup.D0; ring
  rw [hY, e, St.Fr.xi_add_order hW hP (Nat.lt_succ_self _) (Nat.succ_pos _) hZ hy]

/-- Paper: c:full-automata (positive half) with Lemma `c:finite-tail` (`c = 1`): on the
success set of the positive frame (markers at `D₊ = Fr₊.D0`, the reset in the reset band) the
projected output is `∑_s Γ_s(v) · T̄_+^s`, `T̄_+^s` the case-1 table of the indicator cylinder
table at the torus point of `v`. -/
theorem cxfts_proj_table (hW : WeakFiniteness) (hP : IsPisot β)
    (hM0 : M.step 0 M.initial = M.initial) (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S)
    (o : S → ℝ → ℂ) (B : CTermBox β) (t₀ : ℝ) (s : ℕ) {v₀ cmin : ℝ} (hv₀ : 0 < v₀)
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) {N w : ℕ} (hN : 2 / v₀ < β ^ N)
    (hwN : cTermL β s w + w / 5 + g0 β + N ≤ cTermA3 β s * w + 3 * w / 4)
    (hwh : ((1 : ℕ) : ℝ) / ((1 : ℝ) * β ^ w) < cmin - 2 * v₀) (v : ℕ)
    (hmark : ∀ l : ℕ, l + B.J₀ ≤ cTermR β s w →
      cTermMarkerTest B (FrP.D0 (Nat.succ_pos _)) (cTermR β s w) l
          (cTermPt β 1 (FrP.D0 (Nat.succ_pos _)) (cTermR β s w) v) →
        Yh β ((v : ℝ) / 1) l = β ^ B.J₀ * (t₀ - ∑ k, (boxVec (FrP.D0 (Nat.succ_pos _)) B.P
          (Amul^[cTermR β s w - l - B.J₀]
            (cTermPt β 1 (FrP.D0 (Nat.succ_pos _)) (cTermR β s w) v)) k : ℝ) * β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / 1) l = chartRem β (FrP.D0 (Nat.succ_pos _)) B.P B.J₀ t₀
          (Amul^[cTermR β s w - l - B.J₀]
            (cTermPt β 1 (FrP.D0 (Nat.succ_pos _)) (cTermR β s w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / 1) l ∧ rh β ((v : ℝ) / 1) l < 2 * v₀ ∧
        ∀ i < l, digitAt β ((v : ℝ) / 1) i = dg β (chartRem β (FrP.D0 (Nat.succ_pos _)) B.P B.J₀
          t₀ (Amul^[cTermR β s w - l - B.J₀]
            (cTermPt β 1 (FrP.D0 (Nat.succ_pos _)) (cTermR β s w) v))) (l - 1 - i))
    (hsucc : cTermLowSuccess β B (cTermRho FrP) 1 (FrP.D0 (Nat.succ_pos _)) s w (v : ℝ))
    {W : ℕ} (hTW : cfcmpTop β (S → S) ((v : ℝ) / 1) (cTermL β s w) ≤ W) :
    cxftbProj FrP FrN rad o v =
      ∑ q : S, cxftbNegTab FrN rad o v (fun _ => q) *
        (⟨FrP, B, t₀, 1, s, 1⟩ : CTermSetup β M).table (cxftsCyl M q)
          (cTermImage FrP s w W ((v : ℝ) / 1)) W w
          (cTermPt β 1 (FrP.D0 (Nat.succ_pos _)) (cTermR β s w) (v : ℝ)) := by
  have hβ : 1 < β := hP.2.1
  have e1 : ((v : ℝ) / 1) = (v : ℝ) := div_one _
  have hsucc' := hsucc
  obtain ⟨-, ⟨j, hj, hjr⟩, ⟨l, hl, hlm⟩⟩ := hsucc'
  rw [e1] at hjr
  rw [cTermResetBand, Finset.mem_filter, Finset.mem_Icc] at hj
  have hlb := hl
  unfold cTermUpperBand at hlb
  rw [Finset.mem_filter, Finset.mem_Icc] at hlb
  have hR : cTermR β s w = cTermA3 β s * w + w := by unfold cTermR; ring
  obtain ⟨-, -, hr1, -, -⟩ := hmark l (by rw [hR]; exact hlb.2) hlm
  rw [e1] at hr1
  have htpl : l ≤ topPlace β (v : ℝ) + N := cfOrbT_le_topPlace hβ hv₀ hN hr1
  have htp : j + (cTermRho FrP).length + g0 β ≤ topPlace β (v : ℝ) := by omega
  rw [cxfts_proj_eq_sum hP hM0 FrP FrN rad o hj.1.1 hjr htp]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  exact (cfOrbT_table_eq hW hP ⟨FrP, B, t₀, 1, s, 1⟩ (cxftsInd S q) (fun f => f 0) hM0 one_pos
    hv₀ hcmin hN hwN hwh v hmark hsucc hTW).symm

/-- The negative table is bounded by one. -/
theorem cxfts_norm_negTab_le (St : CTermSetup β M) (rad : S → S) (o : S → ℝ → ℂ)
    (ho : ∀ s x, ‖o s x‖ ≤ 1) (A₄ w cls : ℕ) (δ : St.Fr.FQ × St.Fr.V0 × ℝ) (s : S)
    (x : Fin (dimP β) → ℝ) : ‖cxftsNegTab St rad o A₄ w cls δ s x‖ ≤ 1 := by
  unfold cxftsNegTab
  split_ifs
  · exact norm_orbitVal_le St.Fr _ (fun L => ho _ _) _ _
  · simp
  · simp

end GelfondSarnak.PisotNumeration
