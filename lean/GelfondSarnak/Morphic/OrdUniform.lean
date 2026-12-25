import GelfondSarnak.Morphic.OrdSeqLemma

/-!
# Ordered lists: uniform forms of Lemma `d:ordered-lists`

From the sequential lemma `OrdSeq.tendsto_zero`, by contradiction and extraction:

* `ordList_eps` (third alternative): eventually every ordered list of length `H ≥ εN` has
  phase sum at most `ηH` in every admissible placement;
* `ordList_initial` (first alternative, with `H/s → ∞` written as a threshold `H ≥ Rs`): the same
  for initial lists `U_0(v) ⋯ U_{m-1}(v)` and their reversals.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

variable {Q : MorphicPresentation}

/-- The data of a fixed polynomial word used by Lemma `d:ordered-lists`: its growth type
(`d:word-growth-type`), the limit of its means, the closeness of consecutive normalized Fourier
sums of its complete words, and the hypothesis of the lemma (`CWBound`). -/
structure WordData (Q : MorphicPresentation) (v : List Q.Letter) (δ : ℝ) : Prop where
  growth : ∃ d : ℕ, ∃ κ : ℝ, 0 < κ ∧ GrowthLim (fun i => ((Q.tileW i v).length : ℝ)) d 1 κ
  mean : ∃ m : ℂ, Tendsto (fun i => (Q.tileW i v).sum / ((Q.tileW i v).length : ℂ)) atTop (𝓝 m)
  cs : FourierCS fun i => Q.tileW i v
  cw : CWBound Q v δ

theorem pos_of_bad {t η A : ℝ} {w : List ℂ} (hη : 0 < η)
    (h : η * w.length < ‖phaseSum t A w‖) : (0 : ℝ) < w.length := by
  by_contra hle
  push Not at hle
  have h0 : w.length = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
  rw [List.length_eq_zero_iff.mp h0] at h
  simp at h

/-- Paper, Appendix E, Lemma `d:ordered-lists`, third alternative (`H ≥ εN`), uniform form. -/
theorem ordList_eps {v : List Q.Letter} {δ : ℝ} (hδ : 0 < δ) (hob : Q.OneBounded)
    (hW : WordData Q v δ) (dec : Bool) {N : ℕ → ℕ} {t : ℕ → ℝ} (hNt : ScaleSeq N t)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ b m : ℕ, ε * N j ≤ (Q.ordList dec v b m).length →
      PhaseBound (t j) δ (N j) (η * (Q.ordList dec v b m).length) (Q.ordList dec v b m) := by
  by_contra hneg
  rw [not_eventually] at hneg
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hneg
  have hchoice : ∀ n, ∃ b m : ℕ, ∃ A : ℝ, ε * N (φ n) ≤ (Q.ordList dec v b m).length ∧
      δ * N (φ n) ≤ A ∧ A + (Q.ordList dec v b m).length ≤ N (φ n) + 1 ∧
      η * (Q.ordList dec v b m).length < ‖phaseSum (t (φ n)) A (Q.ordList dec v b m)‖ := by
    intro n
    have h := hbad n
    push Not at h
    obtain ⟨b, m, h1, h2⟩ := h
    unfold PhaseBound at h2
    push Not at h2
    obtain ⟨A, hA1, hA2, hA3⟩ := h2
    exact ⟨b, m, A, h1, hA1, hA2, hA3⟩
  choose b m A hbig hlo hhi hS using hchoice
  have hφt := hφ.tendsto_atTop
  have hscale : ScaleSeq (N ∘ φ) (t ∘ φ) :=
    ⟨hNt.1.comp hφt, hNt.2.1.comp hφt, hNt.2.2.comp hφt⟩
  have hHs : Tendsto (fun n => ((Q.ordList dec v (b n) (m n)).length : ℝ) /
      (((N ∘ φ) n : ℝ) / |(t ∘ φ) n|)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hscale.2.1.const_mul_atTop hε)
    filter_upwards [hscale.2.1.eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop.comp hscale.1).eventually_gt_atTop 0] with n ht hN
    simp only [Function.comp_apply] at ht hN ⊢
    rw [le_div_iff₀ (by positivity)]
    calc ε * |t (φ n)| * ((N (φ n) : ℝ) / |t (φ n)|) = ε * N (φ n) := by field_simp
      _ ≤ _ := hbig n
  let D : OrdSeq Q v δ := ⟨N ∘ φ, t ∘ φ, b, m, A, dec, hscale, hlo, hhi, hHs⟩
  obtain ⟨d, κ, hκ, hg⟩ := hW.growth
  obtain ⟨μ, hμ⟩ := hW.mean
  have hlim := D.tendsto_zero hδ hob hκ hg hμ hW.cs hW.cw (Or.inl ⟨ε, hε, hbig⟩)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  have hH : 0 < D.H n := pos_of_bad hη (hS n)
  have : η < ‖D.S n‖ / D.H n := by rw [lt_div_iff₀ hH]; exact hS n
  exact absurd hn (not_lt.mpr this.le)

/-- Paper, Appendix E, Lemma `d:ordered-lists`, first alternative (`a = 0`, with `H/s → ∞`),
uniform form with a threshold `H ≥ Rs`. -/
theorem ordList_initial {v : List Q.Letter} {δ : ℝ} (hδ : 0 < δ) (hob : Q.OneBounded)
    (hW : WordData Q v δ) (dec : Bool) {N : ℕ → ℕ} {t : ℕ → ℝ} (hNt : ScaleSeq N t)
    {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ᶠ j in atTop, ∀ m : ℕ, R * ((N j : ℝ) / |t j|) ≤ (Q.ordList dec v 0 m).length →
      PhaseBound (t j) δ (N j) (η * (Q.ordList dec v 0 m).length) (Q.ordList dec v 0 m) := by
  by_contra hneg
  push Not at hneg
  obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently fun n : ℕ => hneg (n : ℝ)
  have hchoice : ∀ n : ℕ, ∃ m : ℕ, ∃ A : ℝ,
      (n : ℝ) * ((N (φ n) : ℝ) / |t (φ n)|) ≤ (Q.ordList dec v 0 m).length ∧
      δ * N (φ n) ≤ A ∧ A + (Q.ordList dec v 0 m).length ≤ N (φ n) + 1 ∧
      η * (Q.ordList dec v 0 m).length < ‖phaseSum (t (φ n)) A (Q.ordList dec v 0 m)‖ := by
    intro n
    obtain ⟨m, h1, h2⟩ := hbad n
    unfold PhaseBound at h2
    push Not at h2
    obtain ⟨A, hA1, hA2, hA3⟩ := h2
    exact ⟨m, A, h1, hA1, hA2, hA3⟩
  choose m A hbig hlo hhi hS using hchoice
  have hφt := hφ.tendsto_atTop
  have hscale : ScaleSeq (N ∘ φ) (t ∘ φ) :=
    ⟨hNt.1.comp hφt, hNt.2.1.comp hφt, hNt.2.2.comp hφt⟩
  have hHs : Tendsto (fun n => ((Q.ordList dec v ((fun _ => 0) n) (m n)).length : ℝ) /
      (((N ∘ φ) n : ℝ) / |(t ∘ φ) n|)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [hscale.tendsto_s.eventually_gt_atTop 0] with n hs
    simp only [Function.comp_apply] at hs ⊢
    rw [le_div_iff₀ hs]
    exact hbig n
  let D : OrdSeq Q v δ := ⟨N ∘ φ, t ∘ φ, fun _ => 0, m, A, dec, hscale, hlo, hhi, hHs⟩
  obtain ⟨d, κ, hκ, hg⟩ := hW.growth
  obtain ⟨μ, hμ⟩ := hW.mean
  have hlim := D.tendsto_zero hδ hob hκ hg hμ hW.cs hW.cw (Or.inr fun n => rfl)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  have hH : 0 < D.H n := pos_of_bad hη (hS n)
  have : η < ‖D.S n‖ / D.H n := by rw [lt_div_iff₀ hH]; exact hS n
  exact absurd hn (not_lt.mpr this.le)

end

end GelfondSarnak.Morphic
