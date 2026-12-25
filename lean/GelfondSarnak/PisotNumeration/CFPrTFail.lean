import GelfondSarnak.PisotNumeration.CFPrTEquid
import GelfondSarnak.PisotNumeration.CFOrbTTable
import GelfondSarnak.PisotNumeration.CFOrbPeriodic

/-!
# The lower failure as a function of the torus point

Paper, Theorem `c:finite-state-primes`, proof (the failure masses `δ(r) = ν_{r,M}(fail)`):
for the marker box of Section `c:terminal` (whose markers read the digits below them,
`cTermTerminal_holds`), the three low requirements of an input `v` hold exactly when the terminal
table with the constant entry `1` is `1` at the torus point `x_v` (for all large `w`): the
markers are tested at `x_v`, and the reset is read from the chart at the first upper marker.
So the lower failure indicator is `fail(x_v)` for the `ℤ^d`-periodic function
`fail = 1 − 𝒯^{(1)}`, whose affine pullbacks are piecewise constant (proof of `c:ray-tori`).

* `cfprt_table_one_of_ne`, `cfprt_table_one_cases`: the table of the constant entry `1`;
* `cfprt_affPW_table`: the tables have piecewise constant affine pullbacks;
* `cfprt_succ_of_table`, `cfprt_table_of_succ`: lower success of `v` iff `𝒯^{(1)}(x_v) = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- The constant terminal table `1`. -/
def cfprtOne (h₀ : ℕ) : TermTable β S h₀ := fun _ _ => 1

open Classical in
omit [Fact (IsIntegral ℤ β)] in
theorem cfprt_orbitVal_one (Fr : PisotFrame (lowFirst M) β) (U : Finset (S → S)) (c : Fr.FQ)
    (y : Fr.V0) : Fr.orbitVal U (fun _ => (1 : ℂ)) c y = 1 := by
  unfold PisotFrame.orbitVal
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

open Classical in
omit [Fact (IsIntegral ℤ β)] in
theorem cfprt_orbitAvg_one (Fr : PisotFrame (lowFirst M) β) (U : Finset (S → S)) (x : S → S) :
    Fr.orbitAvg U (fun _ => (1 : ℂ)) x = 1 := by
  unfold PisotFrame.orbitAvg
  split_ifs
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  · rfl

theorem cfprt_tableAt_one (St : CTermSetup β M) (U : Finset (S → S)) (t w l j₀ : ℕ)
    (x : Fin (dimP β) → ℝ) (y : St.Fr.V0) :
    St.tableAt (cfprtOne St.h₀) U t w l j₀ x y = 1 :=
  cfprt_orbitVal_one St.Fr U _ y

/-- A nonzero table value forces all the success conditions, so the table of the constant
entry `1` is `1` there (for any image and terminal cut). -/
theorem cfprt_table_one_of_ne (St : CTermSetup β M) {tab : TermTable β S St.h₀}
    {U : Finset (S → S)} {t w : ℕ} {x : Fin (dimP β) → ℝ} (h : St.table tab U t w x ≠ 0)
    (U' : Finset (S → S)) (t' : ℕ) : St.table (cfprtOne St.h₀) U' t' w x = 1 := by
  unfold CTermSetup.table at h ⊢
  split_ifs at h ⊢ <;> first
    | exact cfprt_tableAt_one St _ _ _ _ _ _ _
    | exact absurd rfl h

theorem cfprt_table_one_cases (St : CTermSetup β M) (U : Finset (S → S)) (t w : ℕ)
    (x : Fin (dimP β) → ℝ) :
    St.table (cfprtOne St.h₀) U t w x = 0 ∨ St.table (cfprtOne St.h₀) U t w x = 1 := by
  by_cases h : St.table (cfprtOne St.h₀) U t w x = 0
  · exact Or.inl h
  · exact Or.inr (cfprt_table_one_of_ne St h U t)

/-- The lower failure at the torus point: `1 − 𝒯^{(1)}(x)`. -/
def cfprtFail (St : CTermSetup β M) (w : ℕ) (x : Fin (dimP β) → ℝ) : ℝ :=
  if St.table (cfprtOne St.h₀) ∅ 0 w x = 1 then 0 else 1

theorem cfprt_fail_nonneg (St : CTermSetup β M) (w : ℕ) (x : Fin (dimP β) → ℝ) :
    0 ≤ cfprtFail St w x := by
  unfold cfprtFail; split_ifs <;> norm_num

theorem cfprt_fail_le_one (St : CTermSetup β M) (w : ℕ) (x : Fin (dimP β) → ℝ) :
    cfprtFail St w x ≤ 1 := by
  unfold cfprtFail; split_ifs <;> norm_num

/-! ### Piecewise constancy and periodicity -/

omit [Fintype S] [DecidableEq S] in
theorem cfprt_affPW_comp {g : (Fin (dimP β) → ℝ) → ℂ} (hg : CFPrTAffPW g) (φ : ℂ → ℂ) :
    CFPrTAffPW (fun x => φ (g x)) := by
  intro ι _ x0 V
  obtain ⟨F, hF⟩ := hg ι x0 V
  exact ⟨F, fun θ hθ θ' hθ' hs => by simp only [hF θ hθ θ' hθ' hs]⟩

/-- Paper: c:ray-tori (proof): the affine pullbacks of the terminal tables are constant off
the hyperplanes of the arrangement `St.fam`. -/
theorem cfprt_affPW_table (St : CTermSetup β M) (hβ : 1 < β) (hc : 0 < St.c)
    (tab : TermTable β S St.h₀) (U : Finset (S → S)) (t w : ℕ) (hw : 1 ≤ w) :
    CFPrTAffPW (St.table tab U t w) := by
  intro ι _ x0 V
  classical
  exact ⟨St.fam x0 V w (cTermA3 β St.s * w + w + 1), fun θ hθ θ' hθ' hs =>
    St.table_signs hβ hc tab U t w hw x0 V hθ hθ' hs⟩

theorem cfprt_affPW_fail (St : CTermSetup β M) (hβ : 1 < β) (hc : 0 < St.c) (w : ℕ)
    (hw : 1 ≤ w) : CFPrTAffPW (fun x => ((cfprtFail St w x : ℝ) : ℂ)) := by
  have h := cfprt_affPW_comp (cfprt_affPW_table St hβ hc (cfprtOne St.h₀) ∅ 0 w hw)
    (fun z => if z = 1 then (0 : ℂ) else 1)
  intro ι _ x0 V
  obtain ⟨F, hF⟩ := h ι x0 V
  refine ⟨F, fun θ hθ θ' hθ' hs => ?_⟩
  have := hF θ hθ θ' hθ' hs
  simp only [cfprtFail]
  split_ifs at this ⊢ <;> simp_all

theorem cfprt_fail_add_int (St : CTermSetup β M) (hW : WeakFiniteness) (hP : IsPisot β)
    (ht : St.t₀ ∈ ZInv β) (w : ℕ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    cfprtFail St w (x + fun k => (z k : ℝ)) = cfprtFail St w x := by
  unfold cfprtFail
  rw [St.cfOrb_table_add_int hW hP ht]

/-! ### Lower success at the torus point -/

open Classical in
/-- From `𝒯^{(1)}(x_v) = 1`: the markers of the bands at `x_v` and the reset read from the chart
at the first upper marker, which reads the digits of `v/c` below it. -/
theorem cfprt_succ_of_table (St : CTermSetup β M) {w : ℕ} (v : ℕ)
    (hmark : ∀ l : ℕ, l + St.B.J₀ ≤ cTermR β St.s w →
      cTermMarkerTest St.B St.D0 (cTermR β St.s w) l
          (cTermPt β St.c St.D0 (cTermR β St.s w) v) →
        ∀ i < l, digitAt β ((v : ℝ) / St.c) i = dg β (chartRem β St.D0 St.B.P St.B.J₀ St.t₀
          (Amul^[cTermR β St.s w - l - St.B.J₀] (cTermPt β St.c St.D0 (cTermR β St.s w) v)))
            (l - 1 - i))
    (h : St.table (cfprtOne St.h₀) ∅ 0 w (cTermPt β St.c St.D0 (cTermR β St.s w) v) = 1) :
    cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w (v : ℝ) := by
  set x := cTermPt β St.c St.D0 (cTermR β St.s w) v with hx
  unfold CTermSetup.table at h
  split_ifs at h with hlo hup hcons hres hst
  · obtain ⟨l₁, hl₁⟩ := hlo
    rw [CTermSetup.lowerSet, Finset.mem_filter] at hl₁
    set l := (St.upperSet w x).min' hup with hl
    have hlmem := Finset.min'_mem _ hup
    rw [← hl, CTermSetup.upperSet, Finset.mem_filter] at hlmem
    obtain ⟨j, hj⟩ := hres
    rw [CTermSetup.resetSet, Finset.mem_filter] at hj
    refine ⟨⟨l₁, hl₁.1, hl₁.2⟩, ⟨j, hj.1, ?_⟩, ⟨l, hlmem.1, hlmem.2⟩⟩
    have hlb := hlmem.1
    unfold cTermUpperBand at hlb
    rw [Finset.mem_filter, Finset.mem_Icc] at hlb
    have hjb := hj.1
    unfold cTermResetBand at hjb
    rw [Finset.mem_filter, Finset.mem_Icc] at hjb
    have hread := hmark l (by unfold cTermR; linarith [hlb.2]) hlmem.2
    unfold cTermResetAt
    refine Eq.trans ?_ hj.2
    unfold digitsLF CTermSetup.chartWordLF
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    have hil : (j + i) < l := by
      have : cTermL β St.s w + w / 5 ≤ cTermA3 β St.s * w + 3 * w / 4 := by
        unfold cTermL; omega
      omega
    rw [hread (j + i) hil]
    unfold CTermSetup.chartDigit CTermSetup.chartR CTermSetup.chartPt CTermSetup.R
    simp
  all_goals exact absurd h zero_ne_one

/-- On lower success the table of the constant entry `1` is `1` at `x_v` (from the finite-tail
identification `cfOrbT_table_eq` with the constant cylinder). -/
theorem cfprt_table_of_succ (hW : WeakFiniteness) (hP : IsPisot β) (St : CTermSetup β M)
    (hM0 : M.step 0 M.initial = M.initial) (hc : 0 < St.c) {v₀ cmin : ℝ} (hv₀ : 0 < v₀)
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) {N w : ℕ} (hN : 2 / v₀ < β ^ N)
    (hwN : cTermL β St.s w + w / 5 + g0 β + N ≤ cTermA3 β St.s * w + 3 * w / 4)
    (hwh : (St.h₀ : ℝ) / (St.c * β ^ w) < cmin - 2 * v₀) (v : ℕ)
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
    (hsucc : cTermLowSuccess β St.B (cTermRho St.Fr) St.c St.D0 St.s w (v : ℝ)) :
    St.table (cfprtOne St.h₀) ∅ 0 w (cTermPt β St.c St.D0 (cTermR β St.s w) v) = 1 := by
  have h := cfOrbT_table_eq hW hP St (fun _ => (0 : ℂ)) (fun _ => (1 : ℂ)) hM0 hc hv₀ hcmin hN
    hwN hwh v hmark hsucc le_rfl
  have hone : cylTable M (fun _ => (0 : ℂ)) (fun _ => (1 : ℂ)) = cfprtOne St.h₀ := rfl
  rw [hone] at h
  have h1 : cTermOrbitOut St.Fr (cfprtOne St.h₀) St.c (cTermL β St.s w)
      (cfcmpTop β (S → S) ((v : ℝ) / St.c) (cTermL β St.s w)) v = 1 :=
    cfprt_orbitAvg_one St.Fr _ _
  have hne : St.table (cfprtOne St.h₀)
      (cTermImage St.Fr St.s w (cfcmpTop β (S → S) ((v : ℝ) / St.c) (cTermL β St.s w))
        ((v : ℝ) / St.c)) (cfcmpTop β (S → S) ((v : ℝ) / St.c) (cTermL β St.s w)) w
      (cTermPt β St.c St.D0 (cTermR β St.s w) (v : ℝ)) ≠ 0 := by
    rw [h, h1]; exact one_ne_zero
  exact cfprt_table_one_of_ne St hne ∅ 0

end GelfondSarnak.PisotNumeration
