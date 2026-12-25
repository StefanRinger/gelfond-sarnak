import GelfondSarnak.PisotNumeration.CCubeKTransport
import GelfondSarnak.PisotNumeration.CTorMarker

/-!
# Marker readings and several greedy window changes (`c:cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:cube`: "In a marker chart … the point has the
same upper context and then the greedy digits"; "Different centers have disjoint windows, so their
changes commute and preserve applicability."

* `CCubeKMarker J₀ a ε c₀`: the marker data of `c:marker` (`CTorMarkerStatement`).
* `ccubeK_marker_reads`: below a marker every coding word is the greedy word of the forced
  remainder `ρ(y) = −phys(A^{J₀}y + c₀)` (`ccubeKRem`), provided no greedy remainder vanishes.
* `ccubeK_marker_reads_shift`: the same after a translation `π(physPoint(−S))` that stays in the
  marker box; the forced remainder becomes `ρ + β^{m+J₀} S`.
* `ccubeK_multi_shift`: changing finitely many disjoint guarded windows of a greedy word.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable (β) in
/-- The forced remainder `ρ(y) = −phys(A^{J₀} y + c₀)` of a marker. -/
def ccubeKRem (J₀ : ℕ) (c₀ : Fin (dimP β) → ℤ) (y : Fin (dimP β) → ℝ) : ℝ :=
  -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ))

variable (β) in
/-- The marker data of `c:marker`: on the box `box(a, ε)` the forced remainder lies in
`(0, c/2)` for every cap `c`, and every coding of depth `≥ J₀` has the forced lift. -/
def CCubeKMarker (J₀ : ℕ) (a : Fin (dimP β) → ℝ) (ε : ℝ) (c₀ : Fin (dimP β) → ℤ) : Prop :=
  ∀ y ∈ ctorBox a ε,
    (0 < ccubeKRem β J₀ c₀ y ∧ ∀ c ∈ caps β, 2 * ccubeKRem β J₀ c₀ y < c) ∧
      ∀ n : ℕ, J₀ ≤ n → ∀ κ : CTorCoding β (ctorProj y) n,
        κ.liftAt J₀ = Amul^[J₀] y + fun k => (c₀ k : ℝ)

/-- The marker statement in the form `CCubeKMarker`. -/
theorem ccubeK_marker_of (h : CTorMarkerStatement β) :
    ∃ (J₀ : ℕ) (a : Fin (dimP β) → ℝ) (ε : ℝ) (c₀ : Fin (dimP β) → ℤ),
      1 ≤ J₀ ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 < volume (ctorProj '' ctorBox a (ε / 2)) ∧
      CCubeKMarker β J₀ a ε c₀ := by
  obtain ⟨J₀, a, ε, δ, c₀, hJ, hε, hε4, hδ, -, -, -, hvol, hm⟩ := h
  refine ⟨J₀, a, ε, c₀, hJ, hε, hε4, hvol, fun y hy => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm y hy
  exact ⟨⟨hδ.trans h1, h2⟩, h3⟩

theorem ccubeK_rem_lt_one {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ} {c₀ : Fin (dimP β) → ℤ}
    (hmark : CCubeKMarker β J₀ a ε c₀) {y : Fin (dimP β) → ℝ} (hy : y ∈ ctorBox a ε) :
    0 < ccubeKRem β J₀ c₀ y ∧ ccubeKRem β J₀ c₀ y < 1 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := hmark y hy
  have := h2 1 (one_mem_caps β)
  exact ⟨h1, by linarith⟩

theorem ccubeK_rem_add_physPoint (J₀ : ℕ) (c₀ : Fin (dimP β) → ℤ) (y : Fin (dimP β) → ℝ)
    (S : ℝ) : ccubeKRem β J₀ c₀ (y + physPoint β (-S)) = ccubeKRem β J₀ c₀ y + β ^ J₀ * S := by
  unfold ccubeKRem
  rw [ctorTor_Amul_iter_add, Amul_iterate_physPoint, add_right_comm, phys_add, phys_physPoint]
  ring

/-- Paper: c:cube (reading below a marker). Every coding word below a marker cut is the greedy
word of the forced remainder. -/
theorem ccubeK_marker_reads (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {q : CTorV β} {m n : ℕ}
    {y : Fin (dimP β) → ℝ} (hy : y ∈ ctorBox a ε) (hqy : (ctorA β)^[m] q = ctorProj y)
    (hgen : ∀ j, 1 ≤ j → j ≤ n → (betaMap β)^[j] (ccubeKRem β J₀ c₀ y) ≠ 0)
    (κ : CTorCoding β q (m + J₀ + n)) :
    κ.word.drop (m + J₀) = ccubeGreedy β n (ccubeKRem β J₀ c₀ y) := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨κ₁, hκ₁l, hκ₁w⟩ := CTorCoding.restrict' hP (j := m) (k := J₀ + n) (by omega) κ
  obtain ⟨κ₁', hκ₁'l, hκ₁'w⟩ := CTorCoding.castPt hqy κ₁
  have hlift := (hmark y hy).2 (J₀ + n) (by omega) κ₁'
  obtain ⟨κ₂, hκ₂l, hκ₂w⟩ := CTorCoding.restrict' hP (j := J₀) (k := n) rfl κ₁'
  rw [hlift] at hκ₂l
  have hr : -phys β κ₂.lift = ccubeKRem β J₀ c₀ y := by rw [hκ₂l]; rfl
  have hword := κ₂.word_eq_dg hβ0 (by rw [hr]; exact (ccubeK_rem_lt_one hmark hy).2)
    (by rw [hr]; exact hgen)
  have hd : κ.word.drop (m + J₀) = κ₂.word := by
    rw [hκ₂w, hκ₁'w, hκ₁w, List.drop_drop]
  rw [hd, hword, hr]
  rfl

/-- Reading below a marker after a small physical translation. -/
theorem ccubeK_marker_reads_shift (hP : IsPisot β) {J₀ : ℕ} {a : Fin (dimP β) → ℝ} {ε : ℝ}
    {c₀ : Fin (dimP β) → ℤ} (hmark : CCubeKMarker β J₀ a ε c₀) {q : CTorV β} {m n : ℕ}
    {y : Fin (dimP β) → ℝ} (hy : y ∈ ctorBox a (ε / 2)) (hqy : (ctorA β)^[m] q = ctorProj y)
    {S : ℝ} (hS : ∀ k, |physPoint β (-(β ^ m * S)) k| < ε / 2)
    (hgen : ∀ j, 1 ≤ j → j ≤ n →
      (betaMap β)^[j] (ccubeKRem β J₀ c₀ y + β ^ (m + J₀) * S) ≠ 0)
    (κ : CTorCoding β (q + ctorProj (physPoint β (-S))) (m + J₀ + n)) :
    κ.word.drop (m + J₀) = ccubeGreedy β n (ccubeKRem β J₀ c₀ y + β ^ (m + J₀) * S) := by
  set y' := y + physPoint β (-(β ^ m * S)) with hy'
  have hy'box : y' ∈ ctorBox a ε := by
    intro i
    have h1 := hy i
    have h2 := hS i
    simp only [hy', Pi.add_apply]
    calc |y i + physPoint β (-(β ^ m * S)) i - a i|
        ≤ |y i - a i| + |physPoint β (-(β ^ m * S)) i| := by
          rw [show y i + physPoint β (-(β ^ m * S)) i - a i =
            (y i - a i) + physPoint β (-(β ^ m * S)) i by ring]
          exact abs_add_le _ _
      _ < ε := by linarith
  have hqy' : (ctorA β)^[m] (q + ctorProj (physPoint β (-S))) = ctorProj y' := by
    rw [ctorTor_iter_add_proj, hqy, Amul_iterate_physPoint, hy', ctorProj_add, mul_neg]
  have hrem : ccubeKRem β J₀ c₀ y' = ccubeKRem β J₀ c₀ y + β ^ (m + J₀) * S := by
    rw [hy', ccubeK_rem_add_physPoint, pow_add]; ring
  rw [← hrem] at hgen ⊢
  exact ccubeK_marker_reads hP hmark hy'box hqy' hgen κ

/-! ### Several disjoint guarded windows -/

/-- A window change `(p, P, P')`: guarded words of the same length. -/
def CCubeKChange (β : ℝ) (n : ℕ) (e : ℕ × List ℕ × List ℕ) : Prop :=
  CCubeGuarded β e.2.1 ∧ CCubeGuarded β e.2.2 ∧ e.2.2.length = e.2.1.length ∧
    e.1 + e.2.1.length ≤ n

/-- Two windows `[p, p+|P|)`, `[q, q+|Q|)` are disjoint. -/
def CCubeKDisj (p : ℕ) (P : List ℕ) (q : ℕ) (Q : List ℕ) : Prop :=
  p + P.length ≤ q ∨ q + Q.length ≤ p

/-- The greedy shift of the change `e` at the depth `n`: `(val P' − val P)/β^{p+|P|}`. -/
def ccubeKDelta (β : ℝ) (e : ℕ × List ℕ × List ℕ) : ℝ :=
  (hornerR β e.2.2 - hornerR β e.2.1) / β ^ (e.1 + e.2.1.length)

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeK_greedy_rem (hP : IsPisot β) {n p : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {P P' : List ℕ} (hg : CCubeGuarded β P) (hg' : CCubeGuarded β P')
    (hlen : P'.length = P.length) (hpn : p + P.length ≤ n)
    (hhas : CCubeHas p P (ccubeGreedy β n ρ)) :
    (betaMap β)^[n] (ρ + (hornerR β P' - hornerR β P) / β ^ (p + P.length)) =
      (betaMap β)^[n] ρ := by
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨h0, h1, hgr⟩ := ccube_greedy_shift hP hρ0 hρ1 hg hg' hlen hpn hhas
  set ρ' := ρ + (hornerR β P' - hornerR β P) / β ^ (p + P.length)
  have e1 : hornerR β (ccubeGreedy β n ρ) + (betaMap β)^[n] ρ = β ^ n * ρ :=
    pre_add_iterate hβ0.le hρ0 hρ1 n
  have e2 : hornerR β (ccubeGreedy β n ρ') + (betaMap β)^[n] ρ' = β ^ n * ρ' :=
    pre_add_iterate hβ0.le h0 h1 n
  rw [hgr] at e2
  set g := ccubeGreedy β n ρ
  have hglen : g.length = n := ccube_length_greedy n ρ
  have hsplit : g = g.take p ++ P ++ g.drop (p + P.length) := ccube_split_has hhas
  have hBlen : (g.drop (p + P.length)).length = n - (p + P.length) := by simp [hglen]
  have hval : hornerR β (ccubeRepl p P' g) =
      hornerR β g + (hornerR β P' - hornerR β P) * β ^ (n - (p + P.length)) := by
    unfold ccubeRepl
    conv_rhs => rw [hsplit]
    rw [hornerR_append', hornerR_append', hornerR_append', hornerR_append', hlen, hBlen]
    ring
  have hpow : β ^ n = β ^ (n - (p + P.length)) * β ^ (p + P.length) := by
    rw [← pow_add]; congr 1; omega
  have hne : β ^ (p + P.length) ≠ 0 := (pow_pos hβ0 _).ne'
  have h3 : β ^ n * ρ' = β ^ n * ρ +
      (hornerR β P' - hornerR β P) * β ^ (n - (p + P.length)) := by
    simp only [ρ']; rw [mul_add, hpow]; field_simp
  rw [hval] at e2
  linarith

omit [Fact (IsIntegral ℤ β)] in
theorem ccubeK_has_unique {p : ℕ} {P Q w : List ℕ} (hlen : Q.length = P.length)
    (hP : CCubeHas p P w) (hQ : CCubeHas p Q w) : P = Q := by
  unfold CCubeHas at hP hQ; rw [hlen] at hQ; rw [← hP, ← hQ]

omit [Fact (IsIntegral ℤ β)] in
/-- Paper: c:cube (commuting changes). Changing several disjoint guarded windows of a greedy
word: the new greedy word has the changed windows, the other disjoint windows are unchanged, and
the final remainder is unchanged. -/
theorem ccubeK_multi_shift (hP : IsPisot β) {n : ℕ} :
    ∀ (L : List (ℕ × List ℕ × List ℕ)) (ρ : ℝ), 0 ≤ ρ → ρ < 1 →
      (∀ e ∈ L, CCubeKChange β n e ∧ CCubeHas e.1 e.2.1 (ccubeGreedy β n ρ)) →
      L.Pairwise (fun e e' => CCubeKDisj e.1 e.2.1 e'.1 e'.2.1) →
      0 ≤ ρ + (L.map (ccubeKDelta β)).sum ∧ ρ + (L.map (ccubeKDelta β)).sum < 1 ∧
      (∀ e ∈ L, CCubeHas e.1 e.2.2 (ccubeGreedy β n (ρ + (L.map (ccubeKDelta β)).sum))) ∧
      (∀ (q : ℕ) (Q : List ℕ), q + Q.length ≤ n → (∀ e ∈ L, CCubeKDisj e.1 e.2.1 q Q) →
        (CCubeHas q Q (ccubeGreedy β n (ρ + (L.map (ccubeKDelta β)).sum)) ↔
          CCubeHas q Q (ccubeGreedy β n ρ))) ∧
      (betaMap β)^[n] (ρ + (L.map (ccubeKDelta β)).sum) = (betaMap β)^[n] ρ
  | [], ρ, h0, h1, _, _ => by simp [h0, h1]
  | e :: L, ρ, h0, h1, hL, hpw => by
    obtain ⟨⟨hg, hg', hlen, hpn⟩, hhas⟩ := hL e List.mem_cons_self
    obtain ⟨hpwe, hpwL⟩ := List.pairwise_cons.1 hpw
    obtain ⟨h0₁, h1₁, hgr⟩ := ccube_greedy_shift hP h0 h1 hg hg' hlen hpn hhas
    have hrem₁ := ccubeK_greedy_rem hP h0 h1 hg hg' hlen hpn hhas
    set ρ₁ := ρ + (hornerR β e.2.2 - hornerR β e.2.1) / β ^ (e.1 + e.2.1.length) with hρ₁
    have hglen : (ccubeGreedy β n ρ).length = n := ccube_length_greedy n ρ
    -- the other windows after the first change
    have hother : ∀ (q : ℕ) (Q : List ℕ), q + Q.length ≤ n → CCubeKDisj e.1 e.2.1 q Q →
        (CCubeHas q Q (ccubeGreedy β n ρ₁) ↔ CCubeHas q Q (ccubeGreedy β n ρ)) := by
      intro q Q hq hd
      rw [hgr]
      refine ccube_has_repl_other (by rw [hglen, hlen]; exact hpn) ?_ (by rw [hglen]; exact hq)
      unfold CCubeKDisj at hd
      rw [hlen]; rcases hd with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hL₁ : ∀ e' ∈ L, CCubeKChange β n e' ∧ CCubeHas e'.1 e'.2.1 (ccubeGreedy β n ρ₁) := by
      intro e' he'
      obtain ⟨hc, hh⟩ := hL e' (List.mem_cons_of_mem _ he')
      exact ⟨hc, (hother _ _ hc.2.2.2 (hpwe e' he')).2 hh⟩
    obtain ⟨ih0, ih1, ihnew, ihother, ihrem⟩ := ccubeK_multi_shift hP L ρ₁ h0₁ h1₁ hL₁ hpwL
    have hsum : ρ + ((e :: L).map (ccubeKDelta β)).sum = ρ₁ + (L.map (ccubeKDelta β)).sum := by
      simp only [List.map_cons, List.sum_cons, hρ₁, ccubeKDelta]; ring
    rw [hsum]
    refine ⟨ih0, ih1, ?_, ?_, by rw [ihrem, hrem₁]⟩
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · -- the first window: changed by the first step, untouched by the others
        have hdisj : ∀ e'' ∈ L, CCubeKDisj e''.1 e''.2.1 e'.1 e'.2.2 := by
          intro e'' he''
          have h' := hpwe e'' he''
          unfold CCubeKDisj at h' ⊢
          rw [hlen]
          rcases h' with h | h
          · exact Or.inr h
          · exact Or.inl h
        refine (ihother _ _ (by rw [hlen]; exact hpn) hdisj).2 ?_
        rw [hgr]
        exact ccube_has_repl (by rw [hglen, hlen]; exact hpn)
      · exact ihnew e' he'
    · intro q Q hq hd
      rw [ihother q Q hq (fun e' he' => hd e' (List.mem_cons_of_mem _ he'))]
      exact hother q Q hq (hd e List.mem_cons_self)

end GelfondSarnak.PisotNumeration
