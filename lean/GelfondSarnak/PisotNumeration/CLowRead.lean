import GelfondSarnak.PisotNumeration.CTorWindow
import GelfondSarnak.PisotNumeration.CTorMain

/-!
# Reading windows through markers, for general depths

Paper, c:pisot-lower-elimination (proof): "In an ordinary window seek a marker with
`h ≤ l`, `l + J_0 ≤ h + u_0`. … At a hit, the physical change between the paired points is
`O(Q^{-5/4+1/10} + N^{-5}Q^{1/10})` and the stable change is `O(Q^{-η_*} + N^{-5})`. Both remain in
the marker chart. The digits through `h − W` have `O(Q^{1.1})` horizontal cutting planes there.
Strips … contain every possible change."

* `CLowMarker`: the marker data of `c:marker` in the form used below (`clow_marker`);
* `clow_trial_reads`: the reading lemma of `c:window-reading` for codings of depth `D` read
  after the first `n₁` digits, with a box `ε₁ < ε` and perturbation margin `ε − ε₁`;
* `clowGood`: some trial `e j` is a marker hit with forced remainder off the strips;
* `clow_good_relax`: goodness survives small perturbations (with a smaller box and narrower
  strips);
* `clow_good_reads`: a good point determines the window of all codings of all of its admissible
  perturbations.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The marker data (`c:marker`) in the form used by the reading lemmas. -/
structure CLowMarker (β : ℝ) [Fact (IsIntegral ℤ β)] where
  J₀ : ℕ
  a : Fin (dimP β) → ℝ
  ε : ℝ
  c₀ : Fin (dimP β) → ℤ
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 4
  isOpen_U : IsOpen (ctorProj '' ctorBox a (ε / 2))
  volume_U : 0 < volume (ctorProj '' ctorBox a (ε / 2))
  mark : ∀ y ∈ ctorBox a ε,
    (0 < -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) ∧
      ∀ c ∈ caps β, 2 * -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) < c) ∧
    ∀ n : ℕ, J₀ ≤ n → ∀ κ : CTorCoding β (ctorProj y) n,
      κ.liftAt J₀ = Amul^[J₀] y + fun k => (c₀ k : ℝ)

theorem clow_marker (hW : WeakFiniteness) (hP : IsPisot β) : Nonempty (CLowMarker β) := by
  obtain ⟨J₀, a, ε, δ, c₀, -, hε0, hε14, hδ, hUo, -, -, hUpos, hmark⟩ := ctor_marker hW hP
  exact ⟨⟨J₀, a, ε, c₀, hε0, hε14, hUo, hUpos, fun y hy =>
    ⟨⟨hδ.trans (hmark y hy).1.1, (hmark y hy).1.2⟩, (hmark y hy).2⟩⟩⟩

/-- The forced remainder `r(y) = −phys(A^{J₀} y + c₀)` of the marker. -/
def CLowMarker.rem (mk : CLowMarker β) (y : Fin (dimP β) → ℝ) : ℝ :=
  -phys β (Amul^[mk.J₀] y + fun k => (mk.c₀ k : ℝ))

/-- Paper: c:window-reading (one trial), general depth: a marker at depth `m` for `q` (box
`ε₁ ≤ ε`), forced remainder off the strips of depth `D − m − J₀`, and a perturbation of margin
`ε − ε₁` fix the word after the first `n₁` digits of every coding of depth `D`. -/
theorem clow_trial_reads (hP : IsPisot β) (mk : CLowMarker β) {D n₁ m : ℕ}
    (hm : m + mk.J₀ ≤ n₁) (hn₁ : n₁ ≤ D) {τ ε₁ : ℝ} (hε₁ : ε₁ ≤ mk.ε) {q q' : CTorV β}
    {y Δ : Fin (dimP β) → ℝ}
    (hy : y ∈ ctorBox mk.a ε₁) (hqy : (ctorA β)^[m] q = ctorProj y)
    (hq' : q' = q + ctorProj Δ) (hΔ : ∀ i, |(Amul^[m] Δ) i| < mk.ε - ε₁)
    (hτ : β ^ D * |phys β Δ| ≤ τ)
    (hbad : mk.rem y ∉ ctorBadR β (D - m - mk.J₀) τ)
    (κ : CTorCoding β q' D) :
    κ.word.drop n₁ = ((List.range (D - m - mk.J₀)).map (dg β (mk.rem y))).drop
      (n₁ - m - mk.J₀) := by
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  set J₀ := mk.J₀
  set n := D - m - J₀ with hn
  set y' := y + Amul^[m] Δ with hy'
  have hy'box : y' ∈ ctorBox mk.a mk.ε := by
    intro i
    have h1 := hy i
    have h2 := hΔ i
    simp only [hy', Pi.add_apply]
    calc |y i + (Amul^[m] Δ) i - mk.a i| ≤ |y i - mk.a i| + |(Amul^[m] Δ) i| := by
          rw [show y i + (Amul^[m] Δ) i - mk.a i = (y i - mk.a i) + (Amul^[m] Δ) i by ring]
          exact abs_add_le _ _
      _ < mk.ε := by linarith
  have hybox : y ∈ ctorBox mk.a mk.ε := fun i => lt_of_lt_of_le (hy i) hε₁
  have hqy' : (ctorA β)^[m] q' = ctorProj y' := by
    rw [hq', ctorTor_iter_add_proj, hqy, hy', ctorProj_add]
  obtain ⟨κ₁, hκ₁l, hκ₁w⟩ := CTorCoding.restrict' hP (j := m) (k := D - m) (by omega) κ
  obtain ⟨κ₁', hκ₁'l, hκ₁'w⟩ := CTorCoding.castPt hqy' κ₁
  have hlift := (mk.mark y' hy'box).2 (D - m) (by omega) κ₁'
  obtain ⟨κ₂, hκ₂l, hκ₂w⟩ := CTorCoding.restrict' hP (j := J₀) (k := n) (by omega) κ₁'
  rw [hlift] at hκ₂l
  set r := mk.rem y with hr
  set r' := -phys β (Amul^[J₀] y' + fun k => (mk.c₀ k : ℝ)) with hr'
  have hr0 : 0 < r := ((mk.mark y hybox).1).1
  have hr1 : r < 1 := by
    have := ((mk.mark y hybox).1).2 1 (one_mem_caps β)
    simp only [CLowMarker.rem] at hr
    linarith
  have hdiff : r' - r = -(β ^ (J₀ + m) * phys β Δ) := by
    rw [hr, hr', CLowMarker.rem, ctorTor_forced_rem, ctorTor_forced_rem, hy', phys_add,
      ctorTor_phys_Amul_iter, pow_add]
    ring
  have hclose : β ^ n * |r' - r| ≤ τ := by
    rw [hdiff, abs_neg, abs_mul, abs_of_pos (pow_pos hβ0 _), ← mul_assoc, ← pow_add,
      show n + (J₀ + m) = D by omega]
    exact hτ
  obtain ⟨-, hr'1, hdig, hT⟩ := ctorTor_stable hβ n hr0.le hr1 hbad hclose
  have hκ₂r : -phys β κ₂.lift = r' := by rw [hκ₂l]
  have hword := κ₂.word_eq_dg hβ0 (by rw [hκ₂r]; exact hr'1) (by rw [hκ₂r]; exact hT)
  rw [hκ₂r, hdig, hκ₂w, hκ₁'w, hκ₁w, List.drop_drop] at hword
  have hsplit : κ.word.drop n₁ = (κ.word.drop (m + J₀)).drop (n₁ - m - J₀) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hsplit, hword]

/-! ### Good points -/

/-- Some trial `e j` is a marker hit (box `ε₁`) whose forced remainder avoids the strips of
width `τ` (depth `D − e j − J₀`). -/
def clowGood (mk : CLowMarker β) (D : ℕ) {L : ℕ} (e : Fin L → ℕ) (ε₁ τ : ℝ) (q : CTorV β) :
    Prop :=
  ∃ (j : Fin L) (y : Fin (dimP β) → ℝ), y ∈ ctorBox mk.a ε₁ ∧
    (ctorA β)^[e j] q = ctorProj y ∧ mk.rem y ∉ ctorBadR β (D - e j - mk.J₀) τ

theorem clow_badR_relax {n : ℕ} {τ₁ τ₂ r r' : ℝ} (hβ : 0 < β) (h : r' ∈ ctorBadR β n τ₁)
    (hrr : β ^ n * |r - r'| ≤ τ₂ - τ₁) : r ∈ ctorBadR β n τ₂ := by
  have hp : 0 < β ^ n := pow_pos hβ _
  unfold ctorBadR at h ⊢
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_Icc] at h ⊢
  obtain ⟨u, hu, h⟩ := h
  refine ⟨u, hu, ?_⟩
  have hrr' := abs_le.1 (show |r - r'| ≤ (τ₂ - τ₁) / β ^ n by
    rw [le_div_iff₀ hp, mul_comm]; exact hrr)
  have e1 : ∀ x : ℝ, (x - τ₂) / β ^ n = (x - τ₁) / β ^ n - (τ₂ - τ₁) / β ^ n := fun x => by ring
  have e2 : ∀ x : ℝ, (x + τ₂) / β ^ n = (x + τ₁) / β ^ n + (τ₂ - τ₁) / β ^ n := fun x => by ring
  rw [e1, e2, e1, e2]
  rcases h with h | h
  · left; constructor <;> linarith [h.1, h.2]
  · right; constructor <;> linarith [h.1, h.2]

/-- Goodness survives small perturbations: a smaller box `ε₁ ≤ ε₁'` and narrower strips
`τ₁ ≤ τ₂`. -/
theorem clow_good_relax (hP : IsPisot β) (mk : CLowMarker β) {D L : ℕ} {e : Fin L → ℕ}
    (he : ∀ j, e j + mk.J₀ ≤ D) {ε₁ ε₁' τ₁ τ₂ : ℝ} {q : CTorV β} {δ : Fin (dimP β) → ℝ}
    (hq : clowGood mk D e ε₁ τ₂ q)
    (hδ : ∀ j i, |(Amul^[e j] δ) i| ≤ ε₁' - ε₁) (hδp : β ^ D * |phys β δ| ≤ τ₂ - τ₁) :
    clowGood mk D e ε₁' τ₁ (q + ctorProj δ) := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨j, y, hy, hqy, hbad⟩ := hq
  refine ⟨j, y + Amul^[e j] δ, fun i => ?_, ?_, fun hmem => hbad ?_⟩
  · have h1 := hy i
    have h2 := hδ j i
    simp only [Pi.add_apply]
    calc |y i + (Amul^[e j] δ) i - mk.a i| ≤ |y i - mk.a i| + |(Amul^[e j] δ) i| := by
          rw [show y i + (Amul^[e j] δ) i - mk.a i = (y i - mk.a i) + (Amul^[e j] δ) i by ring]
          exact abs_add_le _ _
      _ < ε₁' := by linarith
  · rw [ctorTor_iter_add_proj, hqy, ctorProj_add]
  · refine clow_badR_relax hβ0 hmem ?_
    have hdiff : mk.rem y - mk.rem (y + Amul^[e j] δ) = β ^ (mk.J₀ + e j) * phys β δ := by
      simp only [CLowMarker.rem]
      rw [ctorTor_forced_rem, ctorTor_forced_rem, phys_add, ctorTor_phys_Amul_iter, pow_add]
      ring
    rw [hdiff, abs_mul, abs_of_pos (pow_pos hβ0 _), ← mul_assoc, ← pow_add,
      show D - e j - mk.J₀ + (mk.J₀ + e j) = D by have := he j; omega]
    exact hδp

/-- Paper, c:pisot-lower-elimination (proof): a good point determines the word after the first
`n₁` digits of every coding of depth `D` of each of its admissible perturbations. -/
theorem clow_good_reads (hP : IsPisot β) (mk : CLowMarker β) {D n₁ L : ℕ} {e : Fin L → ℕ}
    (he : ∀ j, e j + mk.J₀ ≤ n₁) (hn₁ : n₁ ≤ D) {ε₁ τ : ℝ} (hε₁ : ε₁ ≤ mk.ε) {q : CTorV β}
    (hq : clowGood mk D e ε₁ τ q) :
    ∃ w : List ℕ, ∀ Δ : Fin (dimP β) → ℝ, (∀ j i, |(Amul^[e j] Δ) i| < mk.ε - ε₁) →
      β ^ D * |phys β Δ| ≤ τ → ∀ κ : CTorCoding β (q + ctorProj Δ) D, κ.word.drop n₁ = w := by
  obtain ⟨j, y, hy, hqy, hbad⟩ := hq
  exact ⟨_, fun Δ hΔ hτ κ =>
    clow_trial_reads hP mk (he j) hn₁ hε₁ hy hqy rfl (hΔ j) hτ hbad κ⟩

end GelfondSarnak.PisotNumeration
