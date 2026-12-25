import GelfondSarnak.PisotNumeration.CLowRem
import GelfondSarnak.PisotNumeration.CLowRead
import GelfondSarnak.PisotNumeration.CLowOrd
import GelfondSarnak.PisotNumeration.CLowLoc

/-!
# Reading the central readout at a good trial

Paper, c:pisot-lower-elimination (proof), central word, and c:pisot-lower-elimination: at a good
marker trial of the point at height `b_0` the central words of all codings of admissible
perturbations agree, and the integer remainder `R_L` is a function of the forced lift at the cut
`l = b_0 − m − J_0` and of the digits below `l`.

* `clow_code_input`: the canonical coding (`CTorCodeStatement` (a)) of the point `p_h(v/c)`;
* `clow_word_drop`: its word after `n₁` places is `clocWord (v/c) (h − n₁) (n − n₁)`;
* `clow_good_digits`: at a good trial the digits below the cut of two admissible perturbations
  agree;
* `clow_good_rem`: at a good trial two admissible perturbations whose forced lifts have trace
  pairings differing by less than one have the same integer remainder.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The canonical coding of `p_h(v/c)` of depth `n ≤ h`. -/
theorem clow_code_input (hP : IsPisot β) {c : ℝ} (hc : 0 < c) (v : ℕ) {h n : ℕ} (hn : n ≤ h) :
    ∃ κ : CTorCoding β (ctorProj (csampPt β c h v)) n,
      κ.word = (List.range n).map (fun j => digitAt β ((v : ℝ) / c) (h - 1 - j)) ∧
      ∀ j, j ≤ n → phys β (κ.liftAt j) = -rh β ((v : ℝ) / c) (h - j) := by
  have hx : 0 ≤ (v : ℝ) / c := div_nonneg (Nat.cast_nonneg _) hc.le
  have hpt : csampPt β c h v = physPoint β (-((v : ℝ) / c / β ^ h)) := by
    unfold csampPt; rw [neg_div]
  rw [hpt]
  exact (ctor_code_statement hP).1 ((v : ℝ) / c) hx h n hn

theorem clow_word_drop (x : ℝ) {h n n₁ : ℕ} (hn : n ≤ h) (hn₁ : n₁ ≤ n) :
    ((List.range n).map (fun j => digitAt β x (h - 1 - j))).drop n₁ =
      clocWord β x (h - n₁) (n - n₁) := by
  rw [clow_drop_map_range]
  unfold clocWord
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  congr 1
  omega

/-- At a good trial, the digits below the cut of two admissible perturbations agree. -/
theorem clow_good_digits (hP : IsPisot β) (mk : CLowMarker β) {c : ℝ} (hc : 0 < c) {D m : ℕ}
    (hmD : m + mk.J₀ ≤ D) {τ ε₁ : ℝ} (hε₁ : ε₁ ≤ mk.ε) {q : CTorV β}
    {y : Fin (dimP β) → ℝ} (hy : y ∈ ctorBox mk.a ε₁) (hqy : (ctorA β)^[m] q = ctorProj y)
    (hbad : mk.rem y ∉ ctorBadR β (D - m - mk.J₀) τ) (v v' : ℕ) (Δ Δ' : Fin (dimP β) → ℝ)
    (hv : ctorProj (csampPt β c D v) = q + ctorProj Δ)
    (hv' : ctorProj (csampPt β c D v') = q + ctorProj Δ')
    (hΔ : ∀ i, |(Amul^[m] Δ) i| < mk.ε - ε₁) (hτ : β ^ D * |phys β Δ| ≤ τ)
    (hΔ' : ∀ i, |(Amul^[m] Δ') i| < mk.ε - ε₁) (hτ' : β ^ D * |phys β Δ'| ≤ τ) :
    ∀ i, i < D - m - mk.J₀ → digitAt β ((v : ℝ) / c) i = digitAt β ((v' : ℝ) / c) i := by
  obtain ⟨κ, hκw, -⟩ := clow_code_input hP hc v (le_refl D)
  obtain ⟨κ', hκ'w, -⟩ := clow_code_input hP hc v' (le_refl D)
  obtain ⟨κ₁, -, hκ₁w⟩ := CTorCoding.castPt hv κ
  obtain ⟨κ₁', -, hκ₁'w⟩ := CTorCoding.castPt hv' κ'
  have e1 := clow_trial_reads hP mk (n₁ := m + mk.J₀) le_rfl hmD hε₁ hy hqy rfl hΔ hτ hbad κ₁
  have e2 := clow_trial_reads hP mk (n₁ := m + mk.J₀) le_rfl hmD hε₁ hy hqy rfl hΔ' hτ' hbad κ₁'
  rw [hκ₁w, hκw, clow_word_drop _ le_rfl hmD] at e1
  rw [hκ₁'w, hκ'w, clow_word_drop _ le_rfl hmD] at e2
  have heq := e1.trans e2.symm
  intro i hi
  have hl : (clocWord β ((v : ℝ) / c) (D - (m + mk.J₀)) (D - (m + mk.J₀))).length =
      D - (m + mk.J₀) := by simp [clocWord]
  have hj : D - (m + mk.J₀) - 1 - i < D - (m + mk.J₀) := by omega
  have h1 := congrArg (fun w => w[D - (m + mk.J₀) - 1 - i]?) heq
  simp only [clocWord, List.getElem?_map, List.getElem?_range hj, Option.map_some] at h1
  have h2 := Option.some_injective _ h1
  have hidx : D - (m + mk.J₀) - 1 - (D - (m + mk.J₀) - 1 - i) = i := by omega
  rw [hidx] at h2
  exact h2

/-- Paper, c:pisot-lower-elimination, at a good trial: the integer remainder of two admissible
perturbations agrees, provided the trace pairing of `A^{m+J₀}(Δ − Δ')` is less than one. -/
theorem clow_good_rem (hP : IsPisot β) (mk : CLowMarker β) (c : Fld β) (hc : 0 < (c : ℝ))
    (D₁ : ℕ) (hD₁c : IsIntegral ℤ ((D₁ : Fld β) * c)) {D m L : ℕ}
    (hmD : m + mk.J₀ ≤ D) (hL : L ≤ D - m - mk.J₀) {τ ε₁ : ℝ} (hε₁ : ε₁ ≤ mk.ε) {q : CTorV β}
    {y : Fin (dimP β) → ℝ} (hy : y ∈ ctorBox mk.a ε₁) (hqy : (ctorA β)^[m] q = ctorProj y)
    (hbad : mk.rem y ∉ ctorBadR β (D - m - mk.J₀) τ) (v v' : ℕ) (Δ Δ' : Fin (dimP β) → ℝ)
    (hv : ctorProj (csampPt β (c : ℝ) D v) = q + ctorProj Δ)
    (hv' : ctorProj (csampPt β (c : ℝ) D v') = q + ctorProj Δ')
    (hΔ : ∀ i, |(Amul^[m] Δ) i| < mk.ε - ε₁) (hτ : β ^ D * |phys β Δ| ≤ τ)
    (hΔ' : ∀ i, |(Amul^[m] Δ') i| < mk.ε - ε₁) (hτ' : β ^ D * |phys β Δ'| ≤ τ)
    (hpair : |∑ j, (Amul^[mk.J₀] (Amul^[m] Δ - Amul^[m] Δ')) j *
      clowTr c D₁ (D - m - mk.J₀) j| < 1) :
    clocRem β c D₁ L v = clocRem β c D₁ L v' := by
  have hβ : 1 < β := hP.2.1
  set l := D - m - mk.J₀ with hl
  -- the forced lifts of the canonical codings at height `D − m`
  have hforced : ∀ (w : ℕ) (Δw : Fin (dimP β) → ℝ),
      ctorProj (csampPt β (c : ℝ) D w) = q + ctorProj Δw →
      (∀ i, |(Amul^[m] Δw) i| < mk.ε - ε₁) →
      ∃ n : Fin (dimP β) → ℤ,
        physPoint β (-((w : ℝ) / (c : ℝ) / β ^ l)) + (fun k => (n k : ℝ)) =
          Amul^[mk.J₀] (y + Amul^[m] Δw) + (fun k => (mk.c₀ k : ℝ)) ∧
        phys β (physPoint β (-((w : ℝ) / (c : ℝ) / β ^ l)) + fun k => (n k : ℝ)) =
          -rh β ((w : ℝ) / (c : ℝ)) l := by
    intro w Δw hw hΔw
    obtain ⟨κ, -, hκl⟩ := clow_code_input hP hc w (h := D - m) (n := D - m) le_rfl
    have hpt : ctorProj (csampPt β (c : ℝ) (D - m) w) = ctorProj (y + Amul^[m] Δw) := by
      have h1 : csampPt β (c : ℝ) D w = Amul^[m] (csampPt β (c : ℝ) D w) - (Amul^[m]
          (csampPt β (c : ℝ) D w) - csampPt β (c : ℝ) D w) := by abel
      have h2 : Amul^[m] (csampPt β (c : ℝ) D w) = csampPt β (c : ℝ) (D - m) w := by
        unfold csampPt
        rw [clow_Amul_iter_physPoint]
        congr 1
        have : β ^ D = β ^ (D - m) * β ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [this]
        have hβ0 : 0 < β := by linarith
        field_simp
      rw [← h2, ← ctorA_iterate_proj, hw, ctorTor_iter_add_proj, hqy, ctorProj_add]
    obtain ⟨κ', hκ'l, hκ'w⟩ := CTorCoding.castPt hpt κ
    have hybox : y + Amul^[m] Δw ∈ ctorBox mk.a mk.ε := by
      intro i
      have h1 := hy i
      have h2 := hΔw i
      simp only [Pi.add_apply]
      calc |y i + (Amul^[m] Δw) i - mk.a i| ≤ |y i - mk.a i| + |(Amul^[m] Δw) i| := by
            rw [show y i + (Amul^[m] Δw) i - mk.a i = (y i - mk.a i) + (Amul^[m] Δw) i by ring]
            exact abs_add_le _ _
        _ < mk.ε := by linarith
    have hmark := (mk.mark _ hybox).2 (D - m) (by omega) κ'
    have hlift_eq : κ.liftAt mk.J₀ = κ'.liftAt mk.J₀ := by
      unfold CTorCoding.liftAt; rw [hκ'l, hκ'w]
    have hx : 0 ≤ (w : ℝ) / (c : ℝ) := div_nonneg (Nat.cast_nonneg _) hc.le
    have hpp : csampPt β (c : ℝ) (D - m) w = physPoint β (-((w : ℝ) / (c : ℝ) / β ^ (D - m))) := by
      unfold csampPt; rw [neg_div]
    obtain ⟨κ₂, hκ₂l, hκ₂w⟩ := CTorCoding.castPt (congrArg ctorProj hpp) κ
    have hl2 : κ₂.liftAt mk.J₀ = κ.liftAt mk.J₀ := by
      unfold CTorCoding.liftAt; rw [hκ₂l, hκ₂w]
    obtain ⟨n, hn⟩ := clow_lift_rep hP hx (h := D - m) (n := D - m) (j := mk.J₀) (by omega)
      (by omega) κ₂
    rw [show D - m - mk.J₀ = l from rfl, hl2] at hn
    refine ⟨n, ?_, ?_⟩
    · rw [← hn, hlift_eq, hmark]
    · rw [← hn, hκl mk.J₀ (by omega)]
  obtain ⟨n, hn1, hn2⟩ := hforced v Δ hv hΔ
  obtain ⟨n', hn1', hn2'⟩ := hforced v' Δ' hv' hΔ'
  have hdig := clow_good_digits hP mk hc hmD hε₁ hy hqy hbad v v' Δ Δ' hv hv' hΔ hτ hΔ' hτ'
  refine clow_rem_stable hβ c hc D₁ hD₁c hL v v' n n' hn2 hn2' (fun i hi => hdig i
    (Finset.mem_Ico.1 hi).2) ?_
  rw [hn1, hn1']
  have : (Amul^[mk.J₀] (y + Amul^[m] Δ) + fun k => (mk.c₀ k : ℝ)) -
      (Amul^[mk.J₀] (y + Amul^[m] Δ') + fun k => (mk.c₀ k : ℝ)) =
        Amul^[mk.J₀] (Amul^[m] Δ - Amul^[m] Δ') := by
    generalize Amul^[m] Δ = u
    generalize Amul^[m] Δ' = u'
    rw [ctorTor_Amul_iter_mat, ctorTor_Amul_iter_mat, ctorTor_Amul_iter_mat, mulVec_add,
      mulVec_add, mulVec_sub]
    abel
  have hfun := congrFun this
  simp only [Pi.sub_apply] at hfun
  simp_rw [hfun]
  exact hpair

end GelfondSarnak.PisotNumeration
