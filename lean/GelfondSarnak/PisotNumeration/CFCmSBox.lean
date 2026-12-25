import GelfondSarnak.PisotNumeration.CFCmSAct
import GelfondSarnak.PisotNumeration.CSmp4Par

/-!
# The local representation of a window system in one box

Paper, proof of Proposition `c:arithmetic-sampling` (used with one polynomial per group in the
proof of `c:finite-state-comparison`): in one box (one interval `[A₀, A₀+L)` and one choice of
multipliers), the translation lemma, the four tests on the retained atoms, the grid version of
the summand and the deletion of the terminal changes give the local representation, with error
`e₀ + 2 #{grid-bad points}/Y + W_max #{terminal changes}/Y`, for every bounded window system
whose terminal factors only see the digits above `J_t W` (`cfcmS_box_rep`, the analogue of
`csmp4_box_rep`); `cfcmS_rep_boxJ` is the analogue of `csmp4_rep_boxJ` (an interval containing
the box, the terminal changes counted by `csmp4_termchange_card`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper: c:arithmetic-sampling, the local representation in one box, for a window system. -/
theorem cfcmS_box_rep (hβ : 1 < β) (hcode : CTorCodeStatement β) {c : Fld β}
    {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {Y : ℝ} (hY : 0 ≤ Y) (hY1 : 0 < Y)
    (pp : CSmp2Poly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hPLH : PisotLocalHypotheses c sh ε N (csmp2Data pp (csmp3Jg A₀ L bad) U Y hY w hw))
    {e₀ : ℝ} (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (csampT β ε N) pp.Dst (w (A₀ + n)) F (A₀ + n)‖ ≤ e₀)
    (hR : 0 < ⌈csampQ β ε N ^ (10 : ℕ)⌉₊)
    (read : (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (cellBad : Set (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊))
    (hread : ∀ g ∉ cellBad, ∀ q ∈ ctorCell ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ g,
      ∀ κ : CTorCoding β q (2 * csampW β ε N), κ.word.drop (csampW β ε N) = read g)
    (Jt : ℕ) (hpos : ∀ i j (z : ℤ), A₀ ≤ z → 0 ≤ csmp4V pp i j (z : ℝ) / (c : ℝ))
    (S : CFCmSSys sh) (hS : S.Bounded)
    (hTm : S.TermOK (c : ℝ) (csmp4V pp) (A₀ : ℝ) (Jt * csampW β ε N))
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat =
      cfcmSAct c ε N S Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) Jt ((A₀ + n : ℤ) : ℝ)) :
    CFCmpLocalRep c sh ε N k S.Fl Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp c ε N hR cellBad Jt (A₀ + n))).card : ℝ) / Y +
        Wmax * (((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp (c : ℝ)
          (Jt * csampW β ε N) (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) (A₀ + n))).card : ℝ) /
          Y) := by
  set wmax := ⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N with hwmax
  set Gt : ℤ → ℂ := fun z => cfcmSGt c ε N S Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp)
    hR read Jt (z : ℝ) with hGtd
  have hGt : ∀ z, ‖Gt z‖ ≤ 1 := fun z => cfcmS_Gt_norm c ε N S hS Q₀ _ _ hR read Jt _
  set E : Finset ℤ := ((Finset.range L).filter (fun n : ℕ =>
    csmp4TermChange pp (c : ℝ) (Jt * csampW β ε N) wmax (A₀ + n))).image
      (fun n : ℕ => A₀ + n) with hE
  have hcore := cfcmS_rep_core (k := k) S.Fl hY hY1 pp A₀ hA₀ L bad E U w hw
    hWmax hPLH Gt hGt (htr Gt hGt)
    (fun y => cfcmSTermC S (csmp4V pp) (y : ℝ))
    (fun y => cfcmS_termC_norm S hS (csmp4V pp) (y : ℝ))
    (fun y u => csmp4Twist Q₀ ccharSign (fun i => (pp.mm i : ℝ)) (y : ℝ) ((pp.Dst * u : ℕ) : ℝ))
    (fun y u => (csmp4_twist_degree _ _ _ _ _).trans hQ₀)
    (cfcmSUpF ε N S hR read Jt)
    (fun b j => ⟨cfcmS_upF_grid ε N S hR read Jt b j, cfcmS_upF_norm ε N S hS hR read Jt b j⟩)
    ?_ G hG
  · refine cfcmS_rep_mono hcore ?_
    have h1 : ((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card ≤
        ((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp c ε N hR cellBad Jt (A₀ + n))).card := by
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      by_contra hgb
      apply hn.2
      rw [hGact n (Finset.mem_range.mp hn.1)]
      symm
      refine cfcmS_Gt_eq_act hcode c ε N S Q₀ _ _ hR read cellBad hread Jt _
        (fun i j => hpos i j _ (by omega)) ?_
      intro i j kk hkk hin
      exact hgb ⟨i, j, kk, hkk, hin⟩
    have h2 : ((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card ≤
        ((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp (c : ℝ)
          (Jt * csampW β ε N) wmax (A₀ + n))).card := by
      refine Finset.card_le_card fun n hn => ?_
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      obtain ⟨n', hn', he⟩ := Finset.mem_image.mp hn.2
      rw [Finset.mem_filter] at hn'
      have : n' = n := by omega
      rw [← this]
      exact hn'.2
    have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
    have h1' : (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card
        : ℝ) ≤ (((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp c ε N hR cellBad Jt (A₀ + n))).card : ℝ) := by
      exact_mod_cast h1
    have h2' : (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) ≤
        (((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp (c : ℝ)
          (Jt * csampW β ε N) wmax (A₀ + n))).card : ℝ) := by exact_mod_cast h2
    have e1 : 2 * (((Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card
        : ℝ) / Y ≤ 2 * (((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp c ε N hR cellBad Jt (A₀ + n))).card : ℝ) / Y := by
      gcongr
    have e2 : Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y ≤
        Wmax * (((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp (c : ℝ)
          (Jt * csampW β ε N) wmax (A₀ + n))).card : ℝ) / Y := by
      gcongr
    linarith
  · -- the factorization on retained translates
    intro y hy hyE u hu1 huU x hx1 hxN t ht1 htT
    obtain ⟨n, hnL, -, rfl⟩ := csmp3Jg_mem hy
    have hnot : ¬ csmp4TermChange pp (c : ℝ) (Jt * csampW β ε N) wmax (A₀ + n) := by
      intro hc
      exact hyE (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hnL, hc⟩, rfl⟩)
    have hwle : x + pp.Dst * u * t ≤ wmax := by
      have : pp.Dst * u * t ≤ pp.Dst * U * csampT β ε N :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ huU) htT
      omega
    have hcast : (((A₀ + n + (x : ℤ) + (pp.Dst : ℤ) * (u : ℤ) * (t : ℤ) : ℤ)) : ℝ) =
        ((A₀ + n : ℤ) : ℝ) + ((((x : ℕ) : ℤ) : ℝ) + ((pp.Dst * u : ℕ) : ℝ) * (((t : ℕ) : ℤ) : ℝ)) := by
      push_cast; ring
    show cfcmSGt c ε N S Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) hR read Jt
        (((A₀ + n + (x : ℤ) + (pp.Dst : ℤ) * (u : ℤ) * (t : ℤ) : ℤ)) : ℝ) = _
    rw [hcast]
    refine cfcmS_Gt_factor c ε N S Q₀ _ _ hR read Jt _ _ _ _ _ _ ?_ ?_ ?_
    · intro i j
      unfold csmp4V
      rw [csmp2PolyX_eval]
    · rw [csmp4_twist_eval]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      ring
    · intro i j
      have hz : (((A₀ + n : ℤ) + ((x + pp.Dst * u * t : ℕ) : ℤ) : ℤ) : ℝ) =
          ((A₀ + n : ℤ) : ℝ) + ((((x : ℕ) : ℤ) : ℝ) + ((pp.Dst * u : ℕ) : ℝ) *
            (((t : ℕ) : ℤ) : ℝ)) := by push_cast; ring
      rw [← hz]
      refine hTm i j (A₀ + n) _ (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        (by omega) fun l hl => ?_
      by_contra hne
      apply hnot
      exact ⟨i, j, x + pp.Dst * u * t, hwle, l, hl, hne⟩

open Classical in
/-- Paper: c:arithmetic-sampling, one box represented on an interval `J` containing it, for a
window system: error `e₀ + 2 #{grid-bad}/Y + W_max #{terminal changes}/Y + #(J ∖ box)/Y`. -/
theorem cfcmS_rep_boxJ (hβ : 1 < β) (hcode : CTorCodeStatement β) {δsp : ℝ} (hδ : 0 < δsp)
    (hsp : ∀ l l' : List ℕ, (∀ d ∈ l, d ≤ ⌊β⌋₊) → (∀ d ∈ l', d ≤ ⌊β⌋₊) →
      hornerR β l ≠ hornerR β l' → δsp ≤ |hornerR β l - hornerR β l'|)
    {c : Fld β} {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {Y : ℝ}
    (hY : 0 ≤ Y) (hY1 : 0 < Y) (pp : CSmp2Poly sh) (Q₀ : Polynomial ℝ) (hQ₀ : Q₀.natDegree ≤ k)
    (A₀ : ℤ) (hA₀ : 0 ≤ A₀) (L : ℕ) (bad : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ)
    (hw : ∀ y u, 0 ≤ w y u) {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hPLH : PisotLocalHypotheses c sh ε N (csmp2Data pp (csmp3Jg A₀ L bad) U Y hY w hw))
    {e₀ : ℝ} (htr : ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
      ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (csampT β ε N) pp.Dst (w (A₀ + n)) F (A₀ + n)‖ ≤ e₀)
    (hR : 0 < ⌈csampQ β ε N ^ (10 : ℕ)⌉₊)
    (read : (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊) → List ℕ)
    (cellBad : Set (Fin (dimP β) → Fin ⌈csampQ β ε N ^ (10 : ℕ)⌉₊))
    (hread : ∀ g ∉ cellBad, ∀ q ∈ ctorCell ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ g,
      ∀ κ : CTorCoding β q (2 * csampW β ε N), κ.word.drop (csampW β ε N) = read g)
    (Jt : ℕ) {Gb : ℝ}
    (hmono : ∀ i j (z z' : ℤ), A₀ ≤ z → z ≤ z' →
      0 ≤ csmp4V pp i j (z : ℝ) / (c : ℝ) ∧
        csmp4V pp i j (z : ℝ) / (c : ℝ) ≤ csmp4V pp i j (z' : ℝ) / (c : ℝ))
    (hGb : ∀ i j, csmp4V pp i j ((A₀ + ((L + (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) : ℕ) :
        ℤ) : ℤ) : ℝ) / (c : ℝ) - csmp4V pp i j (A₀ : ℝ) / (c : ℝ) ≤ Gb)
    (S : CFCmSSys sh) (hS : S.Bounded)
    (hTm : S.TermOK (c : ℝ) (csmp4V pp) (A₀ : ℝ) (Jt * csampW β ε N))
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1)
    (hGact : ∀ n < L, G (A₀ + n).toNat =
      cfcmSAct c ε N S Q₀ (fun i => (pp.mm i : ℝ)) (csmp4V pp) Jt ((A₀ + n : ℤ) : ℝ))
    (Jset : Finset ℕ) (hsub : (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat) ⊆ Jset) :
    CFCmpLocalRep c sh ε N k S.Fl Y G Jset
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => csmp4GridBad pp c ε N hR cellBad Jt (A₀ + n))).card : ℝ) / Y +
        Wmax * (sh.ng * sh.nS * (((⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N : ℕ) + 1 : ℝ) *
          ((Gb / β ^ (Jt * csampW β ε N) + 1) / δsp + 1))) / Y +
        ((Jset \ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat)).card : ℝ) / Y) := by
  have h1 := cfcmS_box_rep (k := k) hβ hcode hY hY1 pp Q₀ hQ₀ A₀ hA₀ L bad U w hw
    hWmax hPLH htr hR read cellBad hread Jt
    (fun i j z hz => (hmono i j z z hz le_rfl).1) S hS hTm G hG hGact
  have h2 := cfcmS_rep_insert h1 hsub hY1 hG
  refine cfcmS_rep_mono h2 ?_
  have htc := csmp4_termchange_card hβ hδ hsp pp (c : ℝ) (Jt * csampW β ε N)
    (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) A₀ L hmono hGb
  have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
  have : Wmax * (((Finset.range L).filter (fun n : ℕ => csmp4TermChange pp (c : ℝ)
      (Jt * csampW β ε N) (⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N) (A₀ + n))).card : ℝ) / Y ≤
      Wmax * (sh.ng * sh.nS * (((⌊N ^ 2⌋₊ + pp.Dst * U * csampT β ε N : ℕ) + 1 : ℝ) *
          ((Gb / β ^ (Jt * csampW β ε N) + 1) / δsp + 1))) / Y := by
    apply div_le_div_of_nonneg_right _ hY
    exact mul_le_mul_of_nonneg_left htc hWm
  linarith

end GelfondSarnak.PisotNumeration
