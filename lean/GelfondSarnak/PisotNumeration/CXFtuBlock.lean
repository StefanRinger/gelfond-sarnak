import GelfondSarnak.PisotNumeration.CFOrbInterval

/-!
# One dyadic block with the deep pieces

Paper, proof of Theorem `c:full-automata`, paragraph "Quantitative evaluation of the tables":
"`δ` goes into `img` … Pieces: apply the glue once per deep piece (each time with the positive
partition of `c:marker-failure` part 3)". A block `[l_b, h_b)` is cut into the deep pieces
`[a_j, a_{j+1}) ∩ [l_b, h_b)` on which the deep data are constant off the failures; on each piece
the block estimate of `cfOrb_block_glue`, here an abstract hypothesis `hg` applies to
the table with these deep data, and the bounds add up (`cxftu_block_deep`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata GelfondSarnak.Targets Finset

theorem cxftu_piece_eq_Ico {a : ℕ → ℕ} {lb hb j : ℕ} (hlb : 1 ≤ lb) :
    cfOrbPiece a lb hb j = Ico (max (a j) lb) (min (a (j + 1)) hb) := by
  ext n
  unfold cfOrbPiece
  rw [mem_Icc, mem_Ico]
  omega

/-- Counting over the pieces of a monotone cover. -/
theorem cxftu_piece_card (a : ℕ → ℕ) (ha : Monotone a) (m lb hb : ℕ) (hlb : 1 ≤ lb)
    (h0 : a 0 ≤ lb) (hm : hb ≤ a m) (A : Finset ℕ) :
    ∑ j ∈ range m, ((A.filter fun n => n ∈ Ico (max (a j) lb) (min (a (j + 1)) hb)).card : ℝ) =
      ((A.filter fun n => n ∈ Ico lb hb).card : ℝ) := by
  classical
  have h := cfOrb_piece a ha m lb hb hlb h0 hm (fun n => if n ∈ A then (1 : ℝ) else 0)
  simp only [Finset.sum_boole] at h
  rw [show ((A.filter fun n => n ∈ Ico lb hb).card : ℝ) = (((Ico lb hb).filter (· ∈ A)).card : ℝ)
    by congr 2; ext n; simp [and_comm], h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cxftu_piece_eq_Ico hlb]
  congr 2
  ext n
  simp [and_comm]

open Classical in
/-- Paper: c:full-automata (quantitative evaluation), one block with the deep pieces. -/
theorem cxftu_block_deep {d : ℕ} {Δ ι : Type} (cS : ℝ) (hcS : 1 ≤ cS) {N : ℕ}
    (cut : ProgressionCut) (wt : ℕ → ℂ) (Pr : ℕ → ℂ)
    (hPr : ∀ n, ‖Pr n‖ ≤ 1) (img : ℕ → ι) (x : ℕ → Fin d → ℝ) (δ : ℕ → Δ)
    (tbl : Δ → ι → (Fin d → ℝ) → ℂ) (htbl : ∀ D V y, ‖tbl D V y‖ ≤ 1)
    (lb hb : ℕ) (hlb : 1 ≤ lb) (Fail : Finset ℕ) (Esm Emain : ℝ)
    (P : Δ → ℕ → ℕ → Finset ℕ → Prop)
    (hg : ∀ (D : Δ) (Fb : ℕ → ℂ) (lb' hb' : ℕ) (Fl : Finset ℕ), lb ≤ lb' → hb' ≤ hb →
      (∀ n, ‖Fb n‖ ≤ 1) → (∀ n ∈ cut.indices N, n ∉ Fl → Fb n = tbl D (img n) (x n)) →
      P D lb' hb' Fl →
      ‖∑ n ∈ Ico lb' hb', (if n ∈ cut.indices N then wt n * Fb n else 0)‖ ≤
        4 * (Fl.card : ℝ) + Esm * ((Ico lb' hb').card : ℝ) + Emain)
    (mℓ : ℕ) (aℓ : ℕ → ℕ) (haℓ : Monotone aℓ) (haℓ0 : aℓ 0 ≤ lb) (haℓm : hb ≤ aℓ mℓ)
    (hP : ∀ D, ∀ j < mℓ, P D (max (aℓ j) lb) (min (aℓ (j + 1)) hb)
      (Fail.filter fun n => n ∈ Ico (max (aℓ j) lb) (min (aℓ (j + 1)) hb)))
    (hconst : ∀ j < mℓ, ∀ n ∈ cfOrbPiece aℓ lb hb j, ∀ n' ∈ cfOrbPiece aℓ lb hb j,
      n ∉ Fail → n' ∉ Fail → δ n = δ n')
    (hgood : ∀ n ∈ Ico lb hb, n ∈ cut.indices N → n ∉ Fail →
      cS⁻¹ * Pr n = tbl (δ n) (img n) (x n)) :
    ‖∑ n ∈ Ico lb hb, (if n ∈ cut.indices N then wt n * Pr n else 0)‖ ≤
      cS * (4 * (((Fail.filter fun n => n ∈ Ico lb hb).card : ℝ)) +
        Esm * ((Ico lb hb).card : ℝ) + mℓ * Emain) := by
  have hcS0 : (0 : ℝ) < cS := by linarith
  set F : ℕ → ℂ := fun n => if n ∈ cut.indices N then wt n * Pr n else 0 with hF
  rw [cfOrb_piece aℓ haℓ mℓ lb hb hlb haℓ0 haℓm F]
  -- the representative deep data of a piece
  set rep : ℕ → Δ := fun j =>
    if h : ∃ n, n ∈ cfOrbPiece aℓ lb hb j ∧ n ∉ Fail then δ h.choose else δ lb with hrep
  have hrepδ : ∀ j < mℓ, ∀ n ∈ cfOrbPiece aℓ lb hb j, n ∉ Fail → δ n = rep j := by
    intro j hj n hn hnF
    have hex : ∃ n, n ∈ cfOrbPiece aℓ lb hb j ∧ n ∉ Fail := ⟨n, hn, hnF⟩
    have : rep j = δ hex.choose := by simp only [hrep, dif_pos hex]
    rw [this]
    exact hconst j hj n hn _ hex.choose_spec.1 hnF hex.choose_spec.2
  have hpiece : ∀ j ∈ range mℓ, ‖∑ n ∈ cfOrbPiece aℓ lb hb j, F n‖ ≤
      cS * (4 * (((Fail.filter fun n =>
          n ∈ Ico (max (aℓ j) lb) (min (aℓ (j + 1)) hb)).card : ℝ)) +
        Esm * ((Ico (max (aℓ j) lb) (min (aℓ (j + 1)) hb)).card : ℝ) + Emain) := by
    intro j hjm
    have hj := mem_range.1 hjm
    set lb' := max (aℓ j) lb with hlb'
    set hb' := min (aℓ (j + 1)) hb with hhb'
    set Fb : ℕ → ℂ := fun n => if n ∈ Ico lb' hb' then (cS : ℂ)⁻¹ * Pr n
      else tbl (rep j) (img n) (x n) with hFb
    have hFb1 : ∀ n, ‖Fb n‖ ≤ 1 := by
      intro n
      simp only [hFb]
      split_ifs
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcS0]
        calc cS⁻¹ * ‖Pr n‖ ≤ 1 * 1 :=
              mul_le_mul (inv_le_one_of_one_le₀ hcS) (hPr n) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · exact htbl _ _ _
    have hgd : ∀ n ∈ cut.indices N, n ∉ Fail.filter (fun n => n ∈ Ico lb' hb') →
        Fb n = tbl (rep j) (img n) (x n) := by
      intro n hn hnF
      simp only [hFb]
      split_ifs with hI
      · have hnF' : n ∉ Fail := fun h => hnF (mem_filter.2 ⟨h, hI⟩)
        have hnP : n ∈ cfOrbPiece aℓ lb hb j := by rw [cxftu_piece_eq_Ico hlb]; exact hI
        have hnI : n ∈ Ico lb hb := by
          rw [mem_Ico] at hI ⊢; constructor <;> omega
        rw [← hrepδ j hj n hnP hnF', ← hgood n hnI hn hnF']
        push_cast
        rfl
      · rfl
    have hbd := hg (rep j) Fb lb' hb' (Fail.filter fun n => n ∈ Ico lb' hb') (le_max_right _ _)
      (min_le_right _ _) hFb1 hgd (hP (rep j) j hj)
    have e : ∑ n ∈ cfOrbPiece aℓ lb hb j, F n = (cS : ℂ) *
        ∑ n ∈ Ico lb' hb', (if n ∈ cut.indices N then wt n * Fb n else 0) := by
      rw [cxftu_piece_eq_Ico hlb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [hF, hFb, if_pos hn]
      split_ifs
      · have : (cS : ℂ) ≠ 0 := by exact_mod_cast hcS0.ne'
        field_simp
      · simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcS0]
    exact mul_le_mul_of_nonneg_left hbd hcS0.le
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpiece).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hcS0.le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    cxftu_piece_card aℓ haℓ mℓ lb hb hlb haℓ0 haℓm Fail, Finset.sum_const, card_range,
    nsmul_eq_mul]
  have hc := cxftu_piece_card aℓ haℓ mℓ lb hb hlb haℓ0 haℓm (Ico lb hb)
  have e1 : ∀ j, ((Ico lb hb).filter fun n => n ∈ Ico (max (aℓ j) lb) (min (aℓ (j + 1)) hb)) =
      Ico (max (aℓ j) lb) (min (aℓ (j + 1)) hb) := by
    intro j; ext n; simp only [mem_filter, mem_Ico]; omega
  have e2 : ((Ico lb hb).filter fun n => n ∈ Ico lb hb) = Ico lb hb := by
    ext n; simp
  simp only [e1, e2] at hc
  rw [hc]

end GelfondSarnak.PisotNumeration
