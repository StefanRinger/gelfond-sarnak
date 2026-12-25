import GelfondSarnak.Pisot.LowerApprox

/-!
# The approximation of the table function (Appendix E, the approximation `Z`)

`lowerApprox`: for fixed reset data and every `η > 0` there are a box size, trial levels and a
fixed finite frequency list such that, for all large `N` and all shifts `b`, outside an exceptional
set of at most `ηN` inputs `n < N` some trial box is passed and, for every choice of the upper data
`(U, Th)`, the table function at the joint trial point of `an + b` is within `η` of a
trigonometric polynomial with the fixed frequencies, coefficients bounded by `B` and values
bounded by `B`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset GelfondSarnak.Automata

noncomputable section

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The coefficient of `ρ` in the boundary proportion of one residue class. -/
def gridC1 (D : ℕ) {T : ℕ} (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ)
    (prow : Fin T × Fin (dimP β) → Fin (dimP β - 1)) (pcol : Fin T → Fin (dimP β - 1))
    (Cs : Fin T → Finset ℝ) : ℝ :=
  ∑ x : Fin T × Fin (dimP β), 2 * ((D * (V x.1 (succI (prow x)) x.2).natAbs + 5 : ℕ) : ℝ) * (4 * D) +
    ∑ i, ((Cs i).card : ℝ) * ((∏ k, (2 * D * (V i (succI (pcol i)) k).natAbs + 3 : ℕ) : ℕ) : ℝ) *
      (4 * D * (∑ k : Fin (dimP β), β ^ (k : ℕ)) /
        |(D : ℝ) * phys β (fun k => (V i (succI (pcol i)) k : ℝ))|)

/-- The coefficient of `1/G` in the boundary proportion of one residue class. -/
def gridC2 (D : ℕ) {T : ℕ} (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ)
    (prow : Fin T × Fin (dimP β) → Fin (dimP β - 1)) (pcol : Fin T → Fin (dimP β - 1))
    (Cs : Fin T → Finset ℝ) : ℝ :=
  ∑ x : Fin T × Fin (dimP β), 2 * ((D * (V x.1 (succI (prow x)) x.2).natAbs + 5 : ℕ) : ℝ) +
    ∑ i, ((Cs i).card : ℝ) * ((∏ k, (2 * D * (V i (succI (pcol i)) k).natAbs + 3 : ℕ) : ℕ) : ℝ)

theorem gridC1_nonneg (D : ℕ) {T : ℕ} (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ)
    (prow : Fin T × Fin (dimP β) → Fin (dimP β - 1)) (pcol : Fin T → Fin (dimP β - 1))
    (Cs : Fin T → Finset ℝ) (hβ : 0 < β) : 0 ≤ gridC1 D V prow pcol Cs := by
  unfold gridC1
  have : 0 ≤ ∑ k : Fin (dimP β), β ^ (k : ℕ) := Finset.sum_nonneg fun k _ => by positivity
  positivity

theorem gridC2_nonneg (D : ℕ) {T : ℕ} (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ)
    (prow : Fin T × Fin (dimP β) → Fin (dimP β - 1)) (pcol : Fin T → Fin (dimP β - 1))
    (Cs : Fin T → Finset ℝ) : 0 ≤ gridC2 D V prow pcol Cs := by
  unfold gridC2; positivity

/-- The bracket of `class_visits_le` at `δ = β^{J₀} D ρ ∑β^k` is `G ρ c₁ + c₂`. -/
theorem bracket_eq (hβ0 : 0 < β) {D : ℕ} (hD : 0 < D) (J₀ : ℕ) {T : ℕ}
    (Cs : Fin T → Finset ℝ) (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ)
    (prow : Fin T × Fin (dimP β) → Fin (dimP β - 1)) (pcol : Fin T → Fin (dimP β - 1))
    (hpcol : ∀ i, phys β (fun k => (V i (succI (pcol i)) k : ℝ)) ≠ 0) (ρ : ℝ) (Gf : ℕ) :
    (∑ x : Fin T × Fin (dimP β),
        2 * ((D * (V x.1 (succI (prow x)) x.2).natAbs + 5) * (2 * (2 * (D * ρ)) * Gf + 1)) +
      ∑ i, ((Cs i).card : ℝ) * ((∏ k, (2 * D * (V i (succI (pcol i)) k).natAbs + 3 : ℕ)) *
        (2 * ((β ^ J₀ * ((D : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ)) +
          β ^ J₀ * ((D : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ))) / β ^ J₀) * Gf /
          |(D : ℝ) * phys β (fun k => (V i (succI (pcol i)) k : ℝ))| + 1))) =
      Gf * (ρ * gridC1 D V prow pcol Cs) + gridC2 D V prow pcol Cs := by
  have hpJ : β ^ J₀ ≠ 0 := (pow_pos hβ0 _).ne'
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold gridC1 gridC2
  set Sβ := ∑ k : Fin (dimP β), β ^ (k : ℕ) with hSβ
  have h1 : ∀ x : Fin T × Fin (dimP β),
      2 * ((D * (V x.1 (succI (prow x)) x.2).natAbs + 5) * (2 * (2 * (D * ρ)) * Gf + 1) : ℝ) =
        (Gf * ρ) * (2 * ((D * (V x.1 (succI (prow x)) x.2).natAbs + 5 : ℕ) : ℝ) * (4 * D)) +
          2 * ((D * (V x.1 (succI (prow x)) x.2).natAbs + 5 : ℕ) : ℝ) := by
    intro x; push_cast; ring
  have h2 : ∀ i : Fin T, ((Cs i).card : ℝ) *
      (((∏ k, (2 * D * (V i (succI (pcol i)) k).natAbs + 3 : ℕ) : ℕ) : ℝ) *
        (2 * ((β ^ J₀ * ((D : ℝ) * ρ * Sβ) + β ^ J₀ * ((D : ℝ) * ρ * Sβ)) / β ^ J₀) * Gf /
          |(D : ℝ) * phys β (fun k => (V i (succI (pcol i)) k : ℝ))| + 1)) =
      (Gf * ρ) * (((Cs i).card : ℝ) *
        ((∏ k, (2 * D * (V i (succI (pcol i)) k).natAbs + 3 : ℕ) : ℕ) : ℝ) *
          (4 * D * Sβ / |(D : ℝ) * phys β (fun k => (V i (succI (pcol i)) k : ℝ))|)) +
        ((Cs i).card : ℝ) * ((∏ k, (2 * D * (V i (succI (pcol i)) k).natAbs + 3 : ℕ) : ℕ) : ℝ) := by
    intro i
    have hW : |(D : ℝ) * phys β (fun k => (V i (succI (pcol i)) k : ℝ))| ≠ 0 :=
      abs_ne_zero.2 (mul_ne_zero hDr (hpcol i))
    field_simp
    ring
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_congr rfl fun i _ => h2 i,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  ring

open Classical in
/-- `class_visits_le` with the stability radius `δ = β^{J₀} D ρ ∑β^k`, in the form
`(1 − τ) #bad ≤ N (ρ c₁ + c₂/G) + C_res`. -/
theorem class_visits_le' (hβ : 1 < β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β) {D : ℕ} (hD : 0 < D)
    (P : Fin (dimP β) → ℝ) {ε : ℝ} (hε : ε ≤ 1 / 8) (J₀ : ℕ) (t : ℝ) {T : ℕ}
    (Cs : Fin T → Finset ℝ) (V : Fin T → Fin (dimP β) → Fin (dimP β) → ℤ)
    (γ : Fin T × Fin (dimP β) → ℝ) {ρ' ρ Lsum : ℝ} (hρ' : 0 < ρ') (hρ : 0 < ρ)
    (hLsum : ∀ x : Fin T × Fin (dimP β), ∑ p, |(V x.1 (succI p) x.2 : ℝ)| ≤ Lsum)
    (hρρ' : Lsum * ρ' < ρ) (hDρ : (D : ℝ) * ρ ≤ 1 / 8) {Kf Gf : ℕ} (hKG : Kf < Gf)
    {a : ℕ} (ha : 0 < a)
    (prow : Fin T × Fin (dimP β) → Fin (dimP β - 1))
    (hprow : ∀ x, V x.1 (succI (prow x)) x.2 ≠ 0)
    (pcol : Fin T → Fin (dimP β - 1))
    (hpcol : ∀ i, phys β (fun k => (V i (succI (pcol i)) k : ℝ)) ≠ 0) (N : ℕ) :
    (1 - (Fintype.card (Fin (dimP β - 1)) : ℝ) / (4 * (Kf + 1) * ρ' ^ 2)) *
        (((range N).filter fun n' : ℕ => e2Bad D P ε J₀ t Cs ρ
          (β ^ J₀ * ((D : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ)))
          (fun x => linY β V ((n' : ℝ) • thetaP (β := β) a) x + γ x)).card : ℝ) ≤
      N * (ρ * gridC1 D V prow pcol Cs + gridC2 D V prow pcol Cs / Gf) +
        Cres Kf (thetaP (β := β) a) := by
  have hβ0 : 0 < β := by linarith
  have hGf : (0 : ℝ) < Gf := by exact_mod_cast (show 0 < Gf by omega)
  have hcard : 1 ≤ Fintype.card (Fin (dimP β - 1)) := by
    rw [Fintype.card_fin]; have := two_le_dimP hint; omega
  have h := class_visits_le hβ hD P hε J₀ t Cs V γ hρ' hρ hLsum hρρ' hDρ
    (δ := β ^ J₀ * ((D : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ))) (by positivity) hKG ha
    prow hprow pcol hpcol N
  refine h.trans (le_of_eq ?_)
  rw [bracket_eq hβ0 hD J₀ Cs V prow pcol hpcol ρ Gf]
  set n := Fintype.card (Fin (dimP β - 1))
  have hpow : (Gf : ℝ) ^ n = (Gf : ℝ) ^ (n - 1) * Gf := by
    rw [← pow_succ, Nat.sub_add_cancel hcard]
  rw [hpow]
  have hG1 : (Gf : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hGf.ne'
  field_simp

theorem exists_fejer_degree {q B η : ℝ} (hq : 0 ≤ q) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ Kf : ℕ, q / (Kf + 1) ≤ 1 / 2 ∧ 2 * B * (q / (Kf + 1)) ≤ η := by
  obtain ⟨Kf, hKf⟩ := exists_nat_gt (2 * q + 2 * B * q / η)
  have hBq : 0 ≤ 2 * B * q / η := div_nonneg (by positivity) hη.le
  have hK1 : (0 : ℝ) < Kf + 1 := by have : (0 : ℝ) ≤ Kf := Nat.cast_nonneg _; linarith
  refine ⟨Kf, ?_, ?_⟩
  · rw [div_le_iff₀ hK1]; linarith
  · rw [mul_div_assoc', div_le_iff₀ hK1]
    have : 2 * B * q / η ≤ Kf + 1 := by linarith
    rw [div_le_iff₀ hη] at this
    linarith

section Frame

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

set_option maxHeartbeats 2000000 in
open Classical in
/-- Paper, Appendix E ("We detail the approximation of `V(n)`", with Lemmas `c:ray-tori` and
`d:low-boundary`): for fixed reset data and every `η > 0` there are a box size `ε`, trial levels
above any prescribed height and a fixed finite frequency list such that, for all large `N` and
all shifts `b`, outside at most `ηN` inputs `n < N` some trial box is passed and, for every choice
of the upper data `(U, Th)`, the table function at the joint trial point of `an + b` is within `η`
of a trigonometric polynomial with these frequencies, coefficients and values bounded by `B`. -/
theorem lowerApprox (hW : WeakFiniteness) (hP : IsPisot β) (hint : ∀ n : ℤ, (n : ℝ) ≠ β)
    (Fr : PisotFrame (lowFirst M) β) {H : ℕ} (tab : TermTable β S H) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ lw T, ‖tab lw T‖ ≤ B) (I : Fin H → ℕ) (L : ℕ) {a : ℕ} (ha : 0 < a)
    (K J₀ : ℕ) {t v εb : ℝ} (hεb : 0 < εb) (hv : 0 < v) (hv1 : v < 1 / 2) (htZ : t ∈ ZInv β)
    {η : ℝ} (hη : 0 < η) (Hlow : ℕ) :
    ∃ (ε : ℝ) (T : ℕ) (lev : Fin T → ℕ) (k : ℕ) (θ : Fin k → ℝ),
      0 < ε ∧ ε ≤ εb ∧ (∀ i, Hlow ≤ lev i) ∧
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ b : ℕ, ∃ Bad : Finset ℕ, ((Bad.card : ℝ) ≤ η * N) ∧
        (∀ n < N, n ∉ Bad → ∃ i, boxTest (Fr.D0 (Nat.succ_pos _))
          (physPoint β (-(t + v / β ^ J₀))) ε
            (fun k => trialPt β (Fr.D0 (Nat.succ_pos _)) lev a b n (i, k))) ∧
        ∀ (U : Finset (S → S)) (Th : ℕ), ∃ A : Fin k → ℂ, (∀ j, ‖A j‖ ≤ B) ∧
          (∀ n, ‖trigPoly A θ n‖ ≤ B) ∧
          ∀ n < N, n ∉ Bad → ‖tableFun Fr tab I L (Fr.D0 (Nat.succ_pos _))
            (physPoint β (-(t + v / β ^ J₀))) ε J₀ t K lev U Th
            (trialPt β (Fr.D0 (Nat.succ_pos _)) lev a b n) - trigPoly A θ n‖ ≤ η := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set D := Fr.D0 (Nat.succ_pos ⌊β⌋₊) with hD
  have hDpos : 0 < D := Fr.D0_pos (Nat.succ_pos _)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
  set P := physPoint β (-(t + v / β ^ J₀)) with hPdef
  set Sβ : ℝ := ∑ k : Fin (dimP β), β ^ (k : ℕ) with hSβ
  have hSβ0 : 0 < Sβ :=
    Finset.sum_pos (fun k _ => pow_pos hβ0 _) ⟨⟨0, dimP_pos⟩, Finset.mem_univ _⟩
  have hpJ : 0 < β ^ J₀ := pow_pos hβ0 _
  set ε : ℝ := min (min εb (1 / 8)) (v / (4 * (β ^ J₀ * Sβ))) with hεdef
  have hε0 : 0 < ε := lt_min (lt_min hεb (by norm_num)) (by positivity)
  have hεb' : ε ≤ εb := (min_le_left _ _).trans (min_le_left _ _)
  have hε8 : ε ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hεv : β ^ J₀ * (ε * Sβ) ≤ v / 4 := by
    have h1 : ε ≤ v / (4 * (β ^ J₀ * Sβ)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- the trial levels
  obtain ⟨T, g0, H0, htf⟩ := trials_fail hβ (a := (a : ℝ)) (by exact_mod_cast ha) P hε0
    (by linarith) (show (0 : ℝ) < η / 3 by positivity)
  obtain ⟨H1, hH1⟩ := exists_level_irr hP hint
  obtain ⟨Hb, hHb⟩ : ∃ Hb : ℕ, ∀ m : ℕ, Hb ≤ m → ∀ j, (I j : ℝ) / β ^ m ≤ 1 / 8 := by
    obtain ⟨Hb, hHb⟩ := pow_unbounded_of_one_lt (8 * ∑ j, (I j : ℝ) + 1) hβ
    refine ⟨Hb, fun m hm j => ?_⟩
    have hIj : (I j : ℝ) ≤ ∑ j, (I j : ℝ) :=
      Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
    have hpm : β ^ Hb ≤ β ^ m := pow_le_pow_right₀ hβ.le hm
    rw [div_le_iff₀ (pow_pos hβ0 _)]
    nlinarith
  set Hs := Hlow + H0 + H1 + Hb + J₀ + L with hHs
  set lev : Fin T → ℕ := fun i => Hs + (i : ℕ) * g0 with hlev
  have hgap : ∀ i j : Fin T, i < j → lev i + g0 ≤ lev j := by
    intro i j hij
    simp only [hlev]
    have : (i : ℕ) + 1 ≤ j := hij
    nlinarith
  have hlevHs : ∀ i, Hs ≤ lev i := fun i => Nat.le_add_right _ _
  obtain ⟨N0₁, hN0₁⟩ := htf lev hgap (fun i => le_trans (by omega) (hlevHs i))
  have hLm : ∀ i, L ≤ lev i - J₀ := fun i => by have := hlevHs i; omega
  have hI8 : ∀ i j, (I j : ℝ) / β ^ (lev i - J₀) ≤ 1 / 8 := fun i j =>
    hHb _ (by have := hlevHs i; omega) j
  -- the ray data
  obtain ⟨Mm, V, hM, hV⟩ := rayDirection_levels (β := β) D lev
  have hrow : ∀ x : Fin T × Fin (dimP β), ∃ p, V x.1 (succI p) x.2 ≠ 0 := fun x =>
    ray_rows_nonzero hP hint hH1 hDpos lev (fun i => le_trans (by omega) (hlevHs i)) hM hV x.1 x.2
  choose prow hprow using hrow
  set pcol : Fin T → Fin (dimP β - 1) := fun i => prow (i, ⟨0, dimP_pos⟩) with hpcoldef
  have hpcol : ∀ i, phys β (fun k => (V i (succI (pcol i)) k : ℝ)) ≠ 0 := by
    intro i hzero
    have h0 := int_coords_eq_zero (fun k => V i (succI (pcol i)) k) (by
      unfold phys at hzero; exact hzero)
    exact hprow (i, ⟨0, dimP_pos⟩) (congrFun h0 ⟨0, dimP_pos⟩)
  -- the cut sets
  have hcuts := fun i : Fin T => exists_stab_cuts hβ I (lev i - J₀)
  choose Cs hCs using hcuts
  set Lsum : ℝ := ∑ x : Fin T × Fin (dimP β), ∑ p, |(V x.1 (succI p) x.2 : ℝ)| with hLsumdef
  have hLsum0 : 0 ≤ Lsum := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun p _ => abs_nonneg _
  have hLsum : ∀ x : Fin T × Fin (dimP β), ∑ p, |(V x.1 (succI p) x.2 : ℝ)| ≤ Lsum := fun x =>
    Finset.single_le_sum (f := fun x : Fin T × Fin (dimP β) => ∑ p, |(V x.1 (succI p) x.2 : ℝ)|)
      (fun _ _ => by positivity) (Finset.mem_univ x)
  set c1 := gridC1 D V prow pcol Cs with hc1def
  set c2 := gridC2 D V prow pcol Cs with hc2def
  have hc1 : 0 ≤ c1 := gridC1_nonneg _ _ _ _ _ hβ0
  have hc2 : 0 ≤ c2 := gridC2_nonneg _ _ _ _ _
  -- the radius
  set ρ : ℝ := min (min (1 / (8 * D)) (min (v / 2) (1 / 8) / (β ^ J₀ * D * Sβ)))
    (η / (24 * (c1 + 1))) with hρdef
  have hρ0 : 0 < ρ := lt_min (lt_min (by positivity)
    (div_pos (lt_min (by linarith) (by norm_num)) (mul_pos (mul_pos hpJ hDr) hSβ0)))
    (div_pos hη (by linarith))
  have hDρ : (D : ℝ) * ρ ≤ 1 / 8 := by
    have h1 : ρ ≤ 1 / (8 * D) := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hδm : β ^ J₀ * ((D : ℝ) * ρ * Sβ) ≤ min (v / 2) (1 / 8) := by
    have h1 : ρ ≤ min (v / 2) (1 / 8) / (β ^ J₀ * D * Sβ) :=
      (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (mul_pos (mul_pos hpJ hDr) hSβ0)] at h1
    nlinarith
  have hδv : β ^ J₀ * ((D : ℝ) * ρ * Sβ) ≤ v / 2 := hδm.trans (min_le_left _ _)
  have hδ8 : β ^ J₀ * ((D : ℝ) * ρ * Sβ) ≤ 1 / 8 := hδm.trans (min_le_right _ _)
  have hρc1 : ρ * c1 ≤ η / 24 := by
    have h1 : ρ ≤ η / (24 * (c1 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith
  set ρ' : ℝ := ρ / (2 * (Lsum + 1)) with hρ'def
  have hρ'0 : 0 < ρ' := div_pos hρ0 (by linarith)
  have hρρ' : Lsum * ρ' < ρ := by
    rw [hρ'def, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  -- the Fejér degree and the grid
  set nX : ℝ := (Fintype.card (Fin (dimP β - 1)) : ℝ) with hnX
  have hnX0 : 0 ≤ nX := Nat.cast_nonneg _
  have hρ'2 : 0 < 4 * ρ' ^ 2 := mul_pos (by norm_num) (pow_pos hρ'0 2)
  obtain ⟨Kf, hτ1, hτ2⟩ := exists_fejer_degree (div_nonneg hnX0 hρ'2.le) hB0 hη
  have hτe : nX / (4 * (Kf + 1) * ρ' ^ 2) = nX / (4 * ρ' ^ 2) / (Kf + 1) := by
    have hK1 : (0 : ℝ) < Kf + 1 := by have : (0 : ℝ) ≤ Kf := Nat.cast_nonneg _; linarith
    field_simp
  rw [← hτe] at hτ1 hτ2
  obtain ⟨Gf, hGf⟩ := exists_nat_gt ((Kf : ℝ) + 24 * (c2 + 1) / η)
  have h24 : 0 ≤ 24 * (c2 + 1) / η := div_nonneg (by linarith) hη.le
  have hKG : Kf < Gf := by
    have : (Kf : ℝ) < Gf := by linarith
    exact_mod_cast this
  have hGf0 : (0 : ℝ) < Gf := by exact_mod_cast (show 0 < Gf by omega)
  have hc2G : c2 / Gf ≤ η / 24 := by
    rw [div_le_iff₀ hGf0]
    have hK0 : (0 : ℝ) ≤ Kf := Nat.cast_nonneg _
    have h1 : 24 * (c2 + 1) / η ≤ Gf := by linarith
    rw [div_le_iff₀ hη] at h1
    nlinarith
  -- the frequencies
  set θp := thetaP (β := β) a with hθp
  set lam : (Fin (dimP β - 1) → Fin (Kf + 1) × Fin (Kf + 1)) → ℝ :=
    fun ι => dotR (freqF ι) θp with hlam
  set Cr := Cres Kf θp with hCr
  obtain ⟨N0₂, hN0₂⟩ := exists_nat_gt ((Mm * (η / 6) + 2 * Mm * |Cr|) * 2 / η)
  refine ⟨ε, T, lev, Fintype.card (Fin Mm × Fin Mm × (Fin (dimP β - 1) → Fin (Kf + 1) × Fin (Kf + 1))),
    resFreq Mm lam, hε0, hεb', fun i => le_trans (by omega) (hlevHs i), max N0₁ N0₂,
    fun N hN b => ?_⟩
  have hN1 : N0₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N0₂ ≤ N := le_trans (le_max_right _ _) hN
  set δ : ℝ := β ^ J₀ * ((D : ℝ) * ρ * Sβ) with hδdef
  set E1 := (range N).filter (fun n : ℕ =>
    ∀ i, ∃ j, ε ≤ dZ (-(((a : ℝ) * n + (b : ℝ)) / β ^ lev i) * eta β j - P j)) with hE1
  set E2 := (range N).filter (fun n : ℕ =>
    e2Bad D P ε J₀ t Cs ρ δ (trialPt β D lev a b n)) with hE2
  refine ⟨E1 ∪ E2, ?_, ?_, ?_⟩
  · -- the count
    have h1 : (E1.card : ℝ) ≤ η / 3 * N := hN0₁ N hN1 b
    have hclass : ∀ r : Fin Mm, (((range (N / Mm + 1)).filter fun n' =>
        e2Bad D P ε J₀ t Cs ρ δ (trialPt β D lev a b (Mm * n' + r))).card : ℝ) ≤
        2 * (((N / Mm + 1 : ℕ) : ℝ) * (η / 12) + |Cr|) := by
      intro r
      have hv := class_visits_le' hβ hint hDpos P hε8 J₀ t Cs V (trialPt β D lev a b r) hρ'0
        hρ0 hLsum hρρ' hDρ hKG ha prow hprow pcol hpcol (N / Mm + 1)
      have heq : ((range (N / Mm + 1)).filter fun n' =>
          e2Bad D P ε J₀ t Cs ρ δ (trialPt β D lev a b (Mm * n' + r))) =
          (range (N / Mm + 1)).filter fun n' : ℕ => e2Bad D P ε J₀ t Cs ρ
            (β ^ J₀ * ((D : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ)))
            (fun x => linY β V ((n' : ℝ) • thetaP (β := β) a) x + trialPt β D lev a b r x) := by
        refine Finset.filter_congr fun n' _ => ?_
        rw [trialPt_class lev hV hM a b n' r]
        exact e2Bad_add_int (fun x => linY β V ((n' : ℝ) • thetaP (β := β) a) x +
          trialPt β D lev a b r x) (fun x => ((a * n' : ℕ) : ℤ) * V x.1 ⟨0, dimP_pos⟩ x.2)
      rw [heq]
      set X := (((range (N / Mm + 1)).filter fun n' : ℕ => e2Bad D P ε J₀ t Cs ρ
            (β ^ J₀ * ((D : ℝ) * ρ * ∑ k : Fin (dimP β), β ^ (k : ℕ)))
            (fun x => linY β V ((n' : ℝ) • thetaP (β := β) a) x +
              trialPt β D lev a b r x)).card : ℝ) with hX
      have hX0 : 0 ≤ X := Nat.cast_nonneg _
      have hN'0 : (0 : ℝ) ≤ ((N / Mm + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have e1 : X * (1 / 2) ≤ (1 - nX / (4 * (Kf + 1) * ρ' ^ 2)) * X := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hX0
      have e2 : ((N / Mm + 1 : ℕ) : ℝ) * (ρ * c1 + c2 / Gf) ≤
          ((N / Mm + 1 : ℕ) : ℝ) * (η / 12) :=
        mul_le_mul_of_nonneg_left (by linarith) hN'0
      have e3 := le_abs_self Cr
      linarith
    have hE2c : (E2.card : ℝ) ≤ ∑ r : Fin Mm, (((range (N / Mm + 1)).filter fun n' =>
        e2Bad D P ε J₀ t Cs ρ δ (trialPt β D lev a b (Mm * n' + r))).card : ℝ) := by
      exact_mod_cast card_filter_le_classes hM
        (fun n => e2Bad D P ε J₀ t Cs ρ δ (trialPt β D lev a b n)) N
    have hsum : ∑ r : Fin Mm, (((range (N / Mm + 1)).filter fun n' =>
        e2Bad D P ε J₀ t Cs ρ δ (trialPt β D lev a b (Mm * n' + r))).card : ℝ) ≤
        Mm * (2 * (((N / Mm + 1 : ℕ) : ℝ) * (η / 12) + |Cr|)) := by
      refine (Finset.sum_le_sum fun r _ => hclass r).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hMN : (Mm : ℝ) * ((N / Mm + 1 : ℕ) : ℝ) ≤ N + Mm := by
      have : Mm * (N / Mm) ≤ N := Nat.mul_div_le N Mm
      have h' : ((Mm * (N / Mm) : ℕ) : ℝ) ≤ N := by exact_mod_cast this
      push_cast at h' ⊢
      nlinarith
    have hN0 : (Mm * (η / 6) + 2 * Mm * |Cr|) * 2 / η < N := by
      have : (N0₂ : ℝ) ≤ N := by exact_mod_cast hN2
      linarith
    rw [div_lt_iff₀ hη] at hN0
    have h2 : (E2.card : ℝ) ≤ 2 * η / 3 * N := by
      have hMr : (0 : ℝ) ≤ Mm := Nat.cast_nonneg _
      have := hMN
      nlinarith [abs_nonneg Cr]
    calc ((E1 ∪ E2).card : ℝ) ≤ E1.card + E2.card := by exact_mod_cast card_union_le _ _
      _ ≤ η * N := by linarith
  · -- some trial passes
    intro n hn hnB
    have hn1 : n ∉ E1 := fun h => hnB (Finset.mem_union_left _ h)
    rw [hE1, Finset.mem_filter] at hn1
    push Not at hn1
    obtain ⟨i, hi⟩ := hn1 (Finset.mem_range.2 hn)
    exact ⟨i, (boxTest_trialPt hβ hDpos lev a b n P ε i).2 hi⟩
  · intro U Th
    set Φ : Fin Mm → (Fin (dimP β - 1) → ℝ) → ℂ := fun r =>
      paramFun Fr tab I L P ε J₀ t K lev U Th V (trialPt β D lev a b r) with hΦ
    have hΦB : ∀ r z, ‖Φ r z‖ ≤ B := fun r z =>
      norm_paramFun_le Fr hB0 hB I L P ε J₀ t K lev U Th V _ z
    have hflow := fun r => fejerApprox_flow hKG (hΦB r) θp 0
    choose Ar hAr hAreq using hflow
    obtain ⟨A', hA'B, hA'eq⟩ := residue_trig hM Ar lam hAr
    have hZ : ∀ n : ℕ, trigPoly A' (resFreq Mm lam) n =
        fejerApprox Kf Gf (Φ ⟨n % Mm, Nat.mod_lt _ hM⟩) (((n / Mm : ℕ) : ℝ) • θp + 0) := by
      intro n
      rw [← hA'eq n, hAreq]
    refine ⟨A', hA'B, fun n => ?_, fun n hn hnB => ?_⟩
    · rw [hZ]; exact norm_fejerApprox_le hKG (hΦB _) _
    · rw [hZ, add_zero, norm_sub_rev]
      have hn2 : n ∉ E2 := fun h => hnB (Finset.mem_union_right _ h)
      rw [hE2, Finset.mem_filter] at hn2
      have hbad : ¬ e2Bad D P ε J₀ t Cs ρ δ (trialPt β D lev a b n) :=
        fun h => hn2 ⟨Finset.mem_range.2 hn, h⟩
      unfold e2Bad at hbad
      push Not at hbad
      obtain ⟨hmarg, hfar⟩ := hbad
      have hYn := trialPt_class lev hV hM a b (n / Mm) (n % Mm)
      rw [Nat.div_add_mod] at hYn
      have hstab := hstab_of_cuts (D := D) hβ J₀ lev I Cs hCs hεv hv1 hδv hδ8 hI8
        (trialPt β D lev a b n) (fun i hb q hq => not_le.2 (hfar i hb q hq))
      have herr := class_fejer_err hW hP Fr tab hB0 hB I L P (by linarith : ε ≤ 1 / 4) J₀ htZ K
        lev hLm U Th V (trialPt β D lev a b (n % Mm)) hρ'0 hLsum hρρ' (by linarith) _ _ hYn
        hmarg hstab hKG
      exact herr.trans hτ2

end Frame

end

end GelfondSarnak.Pisot
