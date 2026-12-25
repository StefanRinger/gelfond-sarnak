import GelfondSarnak.PisotNumeration.CXFtuNegTab
import GelfondSarnak.PisotNumeration.CXFtuDeep

/-!
# The projected output on the joint success set

Paper, proof of Theorem `c:full-automata`, paragraph "Finite data for the projected output":
on the joint success set (positive markers and reset of the positive frame, an upper marker of
the negative frame, a central and a deep negative reset, the first entry below the deep band,
the residue of `v` modulo `D₋`), the projected output is the finite double table

`ā(v) = ∑_q 𝒯_+^q(U_+(v))(x_+) · 𝒩_q(cls, δ(r_{−K}(v)))(x_−)`,

`x_± = p_R(v/D_±)` the torus points of the two frames, `𝒯_+^q` the case-1 table of the
indicator cylinder (`cxfts_proj_table`), `𝒩_q` the consistent negative table
(`cxfts_negTab_eq`, `cxftu_negTab_eq_of_cons`) and `δ = cxftuDeep` the deep data
(`cxftu_deep_eq`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]
  {M : Automaton (⌊β⌋₊ + 1) S}

/-- Paper: c:full-automata (finite data for the projected output): the projected output on the
joint success set as the double table at the two torus points. -/
theorem cxftu_proj_eq (hW : WeakFiniteness) (hP : IsPisot β) (hd : 2 ≤ dimP β)
    (hM0 : M.step 0 M.initial = M.initial) (FrP FrN : PisotFrame (lowFirst M) β) (rad : S → S)
    (o : S → ℝ → ℂ) (B : CTermBox β) (t₀ : ℝ) (s : ℕ) {v₀ cmin : ℝ} (hv₀ : 0 < v₀)
    (hcmin : ∀ a ∈ caps β, cmin ≤ a) {N w : ℕ} (hN : 2 / v₀ < β ^ N)
    (hwN : cTermL β s w + w / 5 + g0 β + N ≤ cTermA3 β s * w + 3 * w / 4)
    (hwh : ((1 : ℕ) : ℝ) / ((1 : ℝ) * β ^ w) < cmin - 2 * v₀) (A₄ K cls W₁ : ℕ) (v : ℕ)
    (hmark : ∀ D : ℕ, 0 < D → ∀ l : ℕ, l + B.J₀ ≤ cTermR β s w →
      cTermMarkerTest B D (cTermR β s w) l (cTermPt β 1 D (cTermR β s w) v) →
        Yh β ((v : ℝ) / 1) l = β ^ B.J₀ * (t₀ - ∑ k, (boxVec D B.P
          (Amul^[cTermR β s w - l - B.J₀] (cTermPt β 1 D (cTermR β s w) v)) k : ℝ) *
            β ^ (k : ℕ)) ∧
        rh β ((v : ℝ) / 1) l = chartRem β D B.P B.J₀ t₀
          (Amul^[cTermR β s w - l - B.J₀] (cTermPt β 1 D (cTermR β s w) v)) ∧
        v₀ / 2 < rh β ((v : ℝ) / 1) l ∧ rh β ((v : ℝ) / 1) l < 2 * v₀ ∧
        ∀ i < l, digitAt β ((v : ℝ) / 1) i = dg β (chartRem β D B.P B.J₀ t₀
          (Amul^[cTermR β s w - l - B.J₀] (cTermPt β 1 D (cTermR β s w) v))) (l - 1 - i))
    (hsuccP : cTermLowSuccess β B (cTermRho FrP) 1 (FrP.D0 (Nat.succ_pos _)) s w (v : ℝ))
    (hsuccN : cTermLowSuccess β B (cTermRho FrN) 1 (FrN.D0 (Nat.succ_pos _)) s w (v : ℝ))
    (hTW : cfcmpTop β (S → S) ((v : ℝ) / 1) (cTermL β s w) ≤ W₁)
    (hcen : ∃ j ∈ Finset.Icc (A₄ * w) ((A₄ + 1) * w),
      cxftbNegLFAt β v j (cTermRho FrN).length = toLetters β (cTermRho FrN))
    (hres : ∃ m ∈ Finset.Icc K (K + w),
      cxftbNegLFAt β v m (cTermRho FrN).length = toLetters β (cTermRho FrN))
    (hK : (A₄ + 1) * w + (cTermRho FrN).length ≤ K)
    (hj : K + w + (cTermRho FrN).length ≤ ccharEntryIndex β (v : ℝ))
    (hcls : (FrN.D0 (Nat.succ_pos _) : ℤ) ∣ (v : ℤ) - cls) :
    cxftbProj FrP FrN rad o v =
      ∑ q : S, (⟨FrP, B, t₀, 1, s, 1⟩ : CTermSetup β M).table (cxftsCyl M q)
          (cTermImage FrP s w W₁ ((v : ℝ) / 1)) W₁ w
          (cTermPt β 1 (FrP.D0 (Nat.succ_pos _)) (cTermR β s w) (v : ℝ)) *
        cxftuNegTab (⟨FrN, B, t₀, 1, s, 1⟩ : CTermSetup β M) rad o A₄ w cls
          (cxftuDeep FrN K w (ccharRemNeg β (v : ℝ) K)) q
          (cTermPt β 1 (FrN.D0 (Nat.succ_pos _)) (cTermR β s w) (v : ℝ)) := by
  classical
  have hβ : 1 < β := hP.2.1
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  set StN : CTermSetup β M := ⟨FrN, B, t₀, 1, s, 1⟩ with hStN
  have hDN : 0 < FrN.D0 (Nat.succ_pos _) := FrN.D0_pos _
  have hDP : 0 < FrP.D0 (Nat.succ_pos _) := FrP.D0_pos _
  rw [cxfts_proj_table hW hP hM0 FrP FrN rad o B t₀ s hv₀ hcmin hN hwN hwh v
    (hmark _ hDP) hsuccP hTW]
  -- the marker data of the negative frame
  have hmarkN : ∀ l : ℕ, l + StN.B.J₀ ≤ cTermR β StN.s w →
      cTermMarkerTest StN.B StN.D0 (cTermR β StN.s w) l
          (cTermPt β 1 StN.D0 (cTermR β StN.s w) (v : ℝ)) →
        Yh β (v : ℝ) l = β ^ StN.B.J₀ * (StN.t₀ - ∑ k, (boxVec StN.D0 StN.B.P
          (StN.chartPt w l (cTermPt β 1 StN.D0 (cTermR β StN.s w) (v : ℝ))) k : ℝ) *
            β ^ (k : ℕ)) ∧
        rh β (v : ℝ) l = StN.chartR w l (cTermPt β 1 StN.D0 (cTermR β StN.s w) (v : ℝ)) ∧
        ∀ i < l, digitAt β (v : ℝ) i =
          dg β (StN.chartR w l (cTermPt β 1 StN.D0 (cTermR β StN.s w) (v : ℝ))) (l - 1 - i) := by
    intro l hl ht
    obtain ⟨h1, h2, -, -, h5⟩ := hmark _ hDN l hl ht
    rw [div_one] at h1 h2 h5
    exact ⟨h1, h2, h5⟩
  -- the upper marker of the negative frame
  set xN := cTermPt β 1 StN.D0 (cTermR β StN.s w) (v : ℝ) with hxN
  have hup : (StN.upperSet w xN).Nonempty := by
    obtain ⟨-, -, ⟨l, hl, hlm⟩⟩ := hsuccN
    exact ⟨l, Finset.mem_filter.2 ⟨hl, hlm⟩⟩
  set l := (StN.upperSet w xN).min' hup with hldef
  have hlmem := Finset.mem_filter.1 (Finset.min'_mem _ hup)
  have hR : cTermR β s w = cTermA3 β s * w + w := by unfold cTermR; ring
  have hlR : l + StN.B.J₀ ≤ cTermR β StN.s w := by
    have := (Finset.mem_filter.1 hlmem.1).2
    show l + B.J₀ ≤ cTermR β s w
    rw [hR]; exact this
  obtain ⟨-, hrl, -⟩ := hmarkN l hlR hlmem.2
  have hcons := rh_mem hβ hv0 l
  rw [hrl] at hcons
  -- the deep data
  obtain ⟨hK1, hK2, hreset, hdeep⟩ := cxftu_deep_eq (M := M) hP hd FrN hres (by omega)
  set m := K + cxftuDeepI (β := β) (cTermRho FrN) w (ccharRemNeg β (v : ℝ) K) with hm
  obtain ⟨hy, hT⟩ := cxfts_negTab_eq hW hP StN rad o hmarkN hup hcen
    (show (A₄ + 1) * w + (cTermRho FrN).length ≤ m by omega) hreset
    (show m + (cTermRho FrN).length ≤ ccharEntryIndex β (v : ℝ) by omega) hcls
  refine Finset.sum_congr rfl fun q _ => ?_
  have hneq : cxftuNegTab (⟨FrN, B, t₀, 1, s, 1⟩ : CTermSetup β M) rad o A₄ w cls
      (cxftuDeep FrN K w (ccharRemNeg β (v : ℝ) K)) q
      (cTermPt β 1 (FrN.D0 (Nat.succ_pos _)) (cTermR β s w) (v : ℝ)) =
      cxftsNegTab StN rad o A₄ w cls (cxftuDeep FrN K w (ccharRemNeg β (v : ℝ) K)) q xN :=
    cxftu_negTab_eq_of_cons StN rad o A₄ w cls _ q hup hcons.1 hcons.2
  rw [hneq, hdeep hy, show cxftbNegTab FrN rad o v (fun _ => q) = _ from hT q]
  ring

end GelfondSarnak.PisotNumeration
