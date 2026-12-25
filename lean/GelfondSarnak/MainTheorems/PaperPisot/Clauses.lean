import GelfondSarnak.MainTheorems.PaperPisot.OmittedInputs
import GelfondSarnak.Pisot.FrameExists
import GelfondSarnak.Pisot.Finiteness
import GelfondSarnak.Pisot.CodeFormula
import GelfondSarnak.Pisot.QuotientLift
import GelfondSarnak.Pisot.QuotientLiftMod
import GelfondSarnak.Barge.Main
import GelfondSarnak.PisotNumeration.CQuadReflect
import GelfondSarnak.PisotNumeration.CQuadNeg
import GelfondSarnak.PisotResidues.ResWord

/-!
# Clauses of lemmas of Appendix `pisot.tex` stated in one piece

* `capReset_complete` (`c:cap-reset`): finitely many reachable caps, their positive minimum
  `c_min`, the word `0^{g₀}` taking every cap to `1`, the completion interval of a legal word of
  length `l` (the set of points of `[0, 1)` whose greedy expansion begins with the word), its
  length between `c_min β^{-l}` and `β^{-l}`, the separation of legal words by `0^{g₀}`, and the
  stability of finite expansions under small finite additions.
* `quotientLift_atMarker` (`c:quotient-lift`): the lift of the high word and the congruence
  (c:high-lift) at the markers of Lemma `c:marker`, the marker data being supplied by
  `Pisot.marker`.
* `CQuadInputLawStatement` (`c:quadratic-character`, negative norm, `F = S`): the word law
  modulo `m` is `(g/m)^{|J|}` times the actual simultaneous input law modulo `g = (m, a)`, up to
  a power error.
* `CQuadUniformLawStatement` (`c:quadratic-character`, last sentence): uniformity of the residue
  words modulo `m` when `(m, D_F) = 1`.
* `quadraticTerminalDepth` (`c:quadratic-reflection`, positive norm): if `h` is the highest
  nonzero index of `v`, then `−h` is its lowest nonzero index.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.MainTheorems.PaperPisot

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.PisotResidues GelfondSarnak.Targets

/-! ## Lemma `c:cap-reset` -/

/-- The completion interval of a word legal from the cap `1`: a point `s ∈ [0, 1)` has a greedy
expansion beginning with `w` exactly when `val(w) β^{-|w|} ≤ s < (val(w) + cap) β^{-|w|}`,
where `cap` is the cap after `w`. -/
theorem greedy_prefix_iff {β : ℝ} (hβ : 1 < β) {w : List ℕ} (hw : Legal β w) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    (∀ k (hk : k < w.length), dg β s k = w.get ⟨k, hk⟩) ↔
      hornerR β w / β ^ w.length ≤ s ∧
        s < (hornerR β w + capAfter β 1 w) / β ^ w.length := by
  have hpos : 0 < β ^ w.length := pow_pos (by linarith) _
  constructor
  · intro hdig
    have hlist : (List.range w.length).map (fun j => ⌊β * (betaMap β)^[j] s⌋₊) = w := by
      refine List.ext_getElem (by simp) fun k h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      have := hdig k h2
      simpa [dg] using this
    have hexp := pow_mul_eq_horner_add (β := β) (by linarith) hs0 hs1 w.length
    have hcap := iterate_lt_capAfter hβ w.length s 1 hs0 hs1 le_rfl
    have hT0 := (iterate_betaMap_mem (β := β) hs0 hs1 w.length).1
    rw [hlist] at hexp hcap
    constructor
    · rw [div_le_iff₀ hpos]; linarith
    · rw [lt_div_iff₀ hpos]; linarith
  · rintro ⟨h1, h2⟩
    rw [div_le_iff₀ hpos] at h1
    rw [lt_div_iff₀ hpos] at h2
    exact (greedy_of_legal hβ w 1 s hs0 le_rfl hw (by linarith) (by linarith)).1

/-- Paper: Lemma `c:cap-reset` ("Finite caps and a zero separator"), all assertions: the set of
reachable caps is finite; its minimum `c_min` is positive; `0^{g₀}` takes every cap to `1`; a
legal word of length `l` has a completion interval (the points of `[0, 1)` whose expansion
begins with the word) of length `cap/β^l` between `c_min β^{-l}` and `β^{-l}`; arbitrary legal
words are separated by `g₀` zeros; adding a sufficiently small finite expansion to every
member of a fixed finite list of finite expansions preserves finiteness. -/
theorem capReset_complete {β : ℝ} (hP : IsPisot β) :
    (caps β).Finite ∧
    (∃ cmin ∈ caps β, 0 < cmin ∧ ∀ c ∈ caps β, cmin ≤ c) ∧
    (∀ c ∈ caps β, capAfter β c (List.replicate (g0 β) 0) = 1) ∧
    (∀ w : List ℕ, Legal β w → ∀ s : ℝ, 0 ≤ s → s < 1 →
      ((∀ k (hk : k < w.length), dg β s k = w.get ⟨k, hk⟩) ↔
        hornerR β w / β ^ w.length ≤ s ∧
          s < (hornerR β w + capAfter β 1 w) / β ^ w.length)) ∧
    (∀ cmin ∈ caps β, (∀ c ∈ caps β, cmin ≤ c) → ∀ w : List ℕ, Legal β w →
      cmin / β ^ w.length ≤ capAfter β 1 w / β ^ w.length ∧
        capAfter β 1 w / β ^ w.length ≤ 1 / β ^ w.length) ∧
    (∀ c ∈ caps β, ∀ u w : List ℕ, LegalFrom β c u → Legal β w →
      LegalFrom β c (u ++ List.replicate (g0 β) 0 ++ w)) ∧
    (∀ xs : List ℝ, (∀ x ∈ xs, FinExp β x) →
      ∃ η > 0, ∀ t : ℝ, FinExp β t → t < η → ∀ x ∈ xs, FinExp β (x + t)) := by
  classical
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hfin := caps_finite hP
  have hreset : ∀ c ∈ caps β, capAfter β c (List.replicate (g0 β) 0) = 1 := by
    intro c hc
    rw [capAfter_zeros hβ.le (caps_mem hc).1.le (caps_mem hc).2]
    exact min_eq_left (g0_spec hP c hc)
  refine ⟨hfin, ?_, hreset, fun w hw s hs0 hs1 => greedy_prefix_iff hβ hw hs0 hs1, ?_, ?_,
    fun xs hxs => finExp_add_small_list hP xs hxs⟩
  · obtain ⟨m, hm, hmin⟩ := hfin.toFinset.exists_min_image id
      ⟨1, (Set.Finite.mem_toFinset hfin).2 (one_mem_caps β)⟩
    have hm' : m ∈ caps β := (Set.Finite.mem_toFinset hfin).1 hm
    exact ⟨m, hm', (caps_mem hm').1,
      fun c hc => hmin c ((Set.Finite.mem_toFinset hfin).2 hc)⟩
  · intro cmin _ hmin w hw
    have hcw : capAfter β 1 w ∈ caps β := ⟨w, hw, rfl⟩
    have hpos : 0 < β ^ w.length := pow_pos hβ0 _
    exact ⟨div_le_div_of_nonneg_right (hmin _ hcw) hpos.le,
      div_le_div_of_nonneg_right (caps_mem hcw).2 hpos.le⟩
  · intro c hc u w hu hw
    have hcu : capAfter β c u ∈ caps β := capAfter_mem_caps hc hu
    rw [legalFrom_append, legalFrom_append, capAfter_append, hreset _ hcu]
    exact ⟨⟨hu, legalFrom_zeros hβ0 (caps_mem hcu).1 _⟩, hw⟩

/-! ## Lemma `c:quotient-lift` at the markers of Lemma `c:marker` -/

section QuotientLift

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: Lemma `c:quotient-lift` ("Lift of the high word"), with the markers of Lemma
`c:marker`. There are marker data `J₀, t, v, ε` (`2v` below every cap) with the following property.
Let `D₀ ≥ 1`, `x ≥ 0`, `J₀ ≤ h ≤ R`, `l = h − J₀`, and let `x̃ = p_R(x/D₀) + m`, `m ∈ ℤ^d`, be a lift of
the torus point which satisfies the marker condition with the integer vector `c`. Then

* (c:high-lift): the coordinate vector `u ∈ ℤ^d` of `Y_l` is congruent to `(−r_l, y_l) − D₀A^{R−l}x̃`
  modulo `D₀ℤ^d`, where `(−r_l, y_l)` is the vector with physical value `−r_l` and conjugates
  `σ(Y_l)`;
* the chart recovers `Y_l` modulo `D₀ℤ[β]`, namely as `β^{J₀}(t − ∑ c_kβ^k)`, and the remainder as the
  affine function `r_l = −β^{J₀}(phys(D₀A^{R−h}x̃ − c) + t)`, with `v/2 < r_l < 2v`;
* for `D₀ = ord Ξ(1)` of a frame, the class `Ξ(Y_l) = Ξ(β^{J₀}(t − ∑ c_kβ^k))` is determined. -/
theorem quotientLift_atMarker (hP : IsPisot β) :
    ∃ (J₀ : ℕ) (t v ε : ℝ), 0 < J₀ ∧ 0 < v ∧ 0 < ε ∧ (∀ c ∈ caps β, 2 * v < c) ∧
      (∀ D₀ : ℕ, 0 < D₀ → ∀ x : ℝ, 0 ≤ x → ∀ h R : ℕ, J₀ ≤ h → h ≤ R →
        ∀ m c : Fin (dimP β) → ℤ,
        (∀ k, |((D₀ : ℝ) • Amul^[R - h]
          (physPoint β (-(x / ((D₀ : ℝ) * β ^ R))) + fun k => (m k : ℝ))) k -
          physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
        (∃ (u n : Fin (dimP β) → ℤ) (z : Fin (dimP β) → ℝ),
          ofCoords β u = hornerK β (highDigits β x (h - J₀)) ∧
          phys β z = -rh β x (h - J₀) ∧
          (∀ σ : Emb β, σ ≠ realEmb β →
            conjF β σ z = σ (hornerK β (highDigits β x (h - J₀)))) ∧
          ∀ k, (u k : ℝ) = z k - (D₀ : ℝ) * Amul^[R - (h - J₀)]
            (physPoint β (-(x / ((D₀ : ℝ) * β ^ R))) + fun k => (m k : ℝ)) k + (D₀ : ℝ) * n k) ∧
        (∃ z ∈ Algebra.adjoin ℤ ({β} : Set ℝ),
          Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) + (D₀ : ℝ) * z) ∧
        rh β x (h - J₀) = -(β ^ J₀ * (phys β ((D₀ : ℝ) • Amul^[R - h]
          (physPoint β (-(x / ((D₀ : ℝ) * β ^ R))) + fun k => (m k : ℝ)) -
            fun k => (c k : ℝ)) + t)) ∧
        v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v) ∧
      ∀ (q : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] (N : Automata.Automaton q Q)
        (F : PisotFrame N β) (_ : ⌊β⌋₊ < q) (hq : 0 < q),
        ∀ x : ℝ, 0 ≤ x → ∀ h R : ℕ, J₀ ≤ h → h ≤ R → ∀ m c : Fin (dimP β) → ℤ,
        (∀ k, |((F.D0 hq : ℝ) • Amul^[R - h]
          (physPoint β (-(x / ((F.D0 hq : ℝ) * β ^ R))) + fun k => (m k : ℝ))) k -
          physPoint β (-(t + v / β ^ J₀)) k - c k| < ε) →
        F.xi hq (Yh β x (h - J₀)) =
          F.xi hq (β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ))) := by
  obtain ⟨J₀, t, v, ε, hJ₀, hv, hε, hvc, hmk⟩ := marker Barge.weakFiniteness_holds hP
  refine ⟨J₀, t, v, ε, hJ₀, hv, hε, hvc, fun D₀ hD x hx h R hJh hhR m c hc =>
    ⟨high_lift_congr hP.2.1 x hD (by omega) m, high_lift_marker hP hmk hD hx hJh hhR m c hc⟩,
    fun q Q _ _ N F hqβ hq x hx h R hJh hhR m c hc =>
      (F.quotientLift Barge.weakFiniteness_holds hP hqβ hq hmk hx hJh hhR m c hc).1⟩

end QuotientLift

/-! ## Theorem `c:quadratic-character`: the input law for negative norm -/

/-- Two finite real sums whose terms agree from `N₀` on differ by at most twice the sum of the
term bounds below `N₀`. -/
theorem abs_sum_sub_le_of_eventually_eq {I : Finset ℕ} {t t' : ℕ → ℝ} {N₀ : ℕ}
    (hev : ∀ n, N₀ ≤ n → t n = t' n) {B : ℕ → ℝ} (ht : ∀ n, |t n| ≤ B n)
    (ht' : ∀ n, |t' n| ≤ B n) :
    |∑ n ∈ I, t n - ∑ n ∈ I, t' n| ≤ 2 * ∑ n ∈ Finset.range N₀, B n := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc |∑ n ∈ I, (t n - t' n)| ≤ ∑ n ∈ I, |t n - t' n| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ I.filter (· < N₀), |t n - t' n| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs with h
        · rfl
        · rw [hev n (not_lt.1 h), sub_self, abs_zero]
    _ ≤ ∑ n ∈ Finset.range N₀, |t n - t' n| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
        intro n hn
        exact Finset.mem_range.2 (Finset.mem_filter.1 hn).2
    _ ≤ ∑ n ∈ Finset.range N₀, 2 * B n := by
        refine Finset.sum_le_sum fun n _ => ?_
        calc |t n - t' n| ≤ |t n| + |t' n| := abs_sub _ _
          _ ≤ 2 * B n := by linarith [ht n, ht' n]
    _ = 2 * ∑ n ∈ Finset.range N₀, B n := by rw [Finset.mul_sum]

/-- A product of `0/1` indicators lies in `[0, 1]`. -/
theorem prod_indicator_mem (J : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    0 ≤ ∏ j ∈ J, (if p j then (1 : ℝ) else 0) ∧ ∏ j ∈ J, (if p j then (1 : ℝ) else 0) ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num
  · exact Finset.prod_le_one₀ (fun j _ => by split_ifs <;> norm_num)
      (fun j _ => by split_ifs <;> norm_num)

/-- One term of a residue-word count is bounded by `n + 1`. -/
theorem abs_resWordTerm_le (z : ℤ → ℤ) (P : Polynomial ℚ) (J : Finset ℕ) (b : ℕ → ℕ) (g : ℕ)
    (a : ℕ → ℤ) (wt : ArithmeticWeight) (n : ℕ) :
    |wt.value n * ∏ j ∈ J, (if z (intEval P (n + j) + b j) ≡ a j [ZMOD g] then (1 : ℝ) else 0)|
      ≤ (n : ℝ) + 1 := by
  classical
  obtain ⟨h0, h1⟩ := prod_indicator_mem J (fun j => z (intEval P (n + j) + b j) ≡ a j [ZMOD g])
  rw [abs_mul, abs_of_nonneg h0]
  calc |wt.value n| * _ ≤ |wt.value n| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ (n : ℝ) + 1 := by rw [mul_one]; exact abs_weight_value_le wt n

/-- For negative norm `D = a`. -/
theorem cquadD_of_neg (q : CQuadData) (hσ : q.σ = -1) : cquadD q = q.a.toNat := by
  unfold cquadD
  rw [hσ]
  congr 1
  ring

/-- Paper: Theorem `c:quadratic-character`, negative norm and `F = S`: with `g = (m, a)`, the
exact word law modulo `m` is `(g/m)^{|J|}` times the actual simultaneous input law modulo `g`
(the weighted count of `n` with `P(n + j) + b_j ≡ a_j (mod g)`, `j ∈ J`), up to a power error,
for the five weights, intervals `I ⊆ [1, X]` and progressions, shifts `b_j ≥ 0` and residues
`a_j`. -/
def CQuadInputLawStatement : Prop :=
  ∀ (q : CQuadData), q.σ = -1 → ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
    0 < P.leadingCoeff → ∀ J : Finset ℕ, J.Nonempty → (P.natDegree = 1 → J.card = 1) →
    ∀ m : ℕ, 1 ≤ m → ∃ cm C : ℝ, 0 < cm ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ (wt : ArithmeticWeight) (cut : ProgressionCut), 1 ≤ cut.lower → cut.upper ≤ X →
      ∀ (b : ℕ → ℕ) (a : ℕ → ℤ),
        |resWordSum (cquadS q.β) P J b m a wt (cut.indices ⌊X⌋₊) -
          ((Nat.gcd m q.a.toNat : ℝ) / m) ^ J.card *
            resWordSum (fun v => v) P J b (Nat.gcd m q.a.toNat) a wt (cut.indices ⌊X⌋₊)| ≤
          C * X ^ (1 - cm)

theorem cquadInputLaw_holds : CQuadInputLawStatement := by
  classical
  intro q hσ P hPint hP1 hlead J hJ hJ1 m hm
  have hDF : cquadDF q .S = q.a.toNat := by
    have hne : ¬ q.σ = 1 := by rw [hσ]; norm_num
    simp only [cquadDF, hne, ↓reduceIte, cquadD_of_neg q hσ]
  obtain ⟨cm, C, hcm, hC⟩ := cquadResidueWord_holds q .S P hPint hP1 hlead J hJ hJ1 m hm
  rw [hDF] at hC
  set g := Nat.gcd m q.a.toNat with hg
  obtain ⟨N₀, hN₀⟩ := intEval_nonneg_eventually hPint hP1 hlead
  set K : ℝ := 2 * ∑ n ∈ Finset.range N₀, ((n : ℝ) + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min cm 1, max C 0 + K, lt_min hcm one_pos,
    fun X hX wt cut h1 h2 b a => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hgD : (g : ℤ) ∣ (cquadD q : ℤ) := by
    rw [cquadD_of_neg q hσ]
    exact_mod_cast Nat.gcd_dvd_right m q.a.toNat
  -- the score and the input agree modulo `g` at nonnegative inputs
  have hmod : ∀ v : ℤ, 0 ≤ v → cquadS q.β v ≡ v [ZMOD g] := by
    intro v hv
    have h := q.cquad_S_modD v.toNat
    rw [Int.toNat_of_nonneg hv] at h
    exact (Int.modEq_iff_dvd.2 (dvd_trans hgD h)).symm
  set I := cut.indices ⌊X⌋₊
  have hdiff : |resWordSum (cquadS q.β) P J b g a wt I -
      resWordSum (fun v => v) P J b g a wt I| ≤ K := by
    unfold resWordSum
    refine abs_sum_sub_le_of_eventually_eq (N₀ := N₀) ?_ (B := fun n => (n : ℝ) + 1)
      (fun n => abs_resWordTerm_le (cquadS q.β) P J b g a wt n)
      (fun n => abs_resWordTerm_le (fun v => v) P J b g a wt n)
    intro n hn
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hnn : 0 ≤ intEval P (n + j) + b j := by
      have := hN₀ (n + j) (by omega)
      have hb : (0 : ℤ) ≤ (b j : ℤ) := Int.natCast_nonneg _
      linarith
    have hiff : cquadS q.β (intEval P (n + j) + b j) ≡ a j [ZMOD g] ↔
        intEval P (n + j) + b j ≡ a j [ZMOD g] :=
      ⟨fun h => (hmod _ hnn).symm.trans h, fun h => (hmod _ hnn).trans h⟩
    by_cases hA : cquadS q.β (intEval P (n + j) + b j) ≡ a j [ZMOD g]
    · simp [hA, hiff.1 hA]
    · simp [hA, mt hiff.2 hA]
  have hf0 : 0 ≤ ((g : ℝ) / m) ^ J.card := by positivity
  have hf1 : ((g : ℝ) / m) ^ J.card ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (by exact_mod_cast hm)]
    exact_mod_cast Nat.gcd_le_left _ hm
  have hmain := hC X hX wt cut h1 h2 b a
  have hpow1 : X ^ (1 - cm) ≤ X ^ (1 - min cm 1) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left cm 1])
  have hpow2 : 1 ≤ X ^ (1 - min cm 1) :=
    Real.one_le_rpow hX1 (by linarith [min_le_right cm 1])
  have hXp : 0 ≤ X ^ (1 - cm) := Real.rpow_nonneg (by linarith) _
  calc |resWordSum (cquadS q.β) P J b m a wt I -
        ((g : ℝ) / m) ^ J.card * resWordSum (fun v => v) P J b g a wt I|
      = |(resWordSum (cquadS q.β) P J b m a wt I -
          ((g : ℝ) / m) ^ J.card * resWordSum (cquadS q.β) P J b g a wt I) +
        ((g : ℝ) / m) ^ J.card * (resWordSum (cquadS q.β) P J b g a wt I -
          resWordSum (fun v => v) P J b g a wt I)| := by ring_nf
    _ ≤ |resWordSum (cquadS q.β) P J b m a wt I -
          ((g : ℝ) / m) ^ J.card * resWordSum (cquadS q.β) P J b g a wt I| +
        ((g : ℝ) / m) ^ J.card * |resWordSum (cquadS q.β) P J b g a wt I -
          resWordSum (fun v => v) P J b g a wt I| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_nonneg hf0]
    _ ≤ C * X ^ (1 - cm) + 1 * K := by
        refine add_le_add hmain ?_
        exact mul_le_mul hf1 hdiff (abs_nonneg _) zero_le_one
    _ ≤ max C 0 * X ^ (1 - min cm 1) + K * X ^ (1 - min cm 1) := by
        rw [one_mul]
        refine add_le_add ?_ (le_mul_of_one_le_right hK0 hpow2)
        calc C * X ^ (1 - cm) ≤ max C 0 * X ^ (1 - cm) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hXp
          _ ≤ max C 0 * X ^ (1 - min cm 1) :=
              mul_le_mul_of_nonneg_left hpow1 (le_max_right _ _)
    _ = (max C 0 + K) * X ^ (1 - min cm 1) := by ring

/-- Modulo `1` every residue word occurs: the count is the full weighted sum. -/
theorem resWordSum_one (z : ℤ → ℤ) (P : Polynomial ℚ) (J : Finset ℕ) (b : ℕ → ℕ) (a : ℕ → ℤ)
    (wt : ArithmeticWeight) (I : Finset ℕ) :
    resWordSum z P J b 1 a wt I = ∑ n ∈ I, wt.value n := by
  unfold resWordSum
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.prod_eq_one fun j _ => by simp [Int.modEq_one], mul_one]

/-- Paper: Theorem `c:quadratic-character`, last sentence: "For either norm uniformity follows
whenever `(m, D_F) = 1`": every word of residues modulo `m` has the weighted count
`m^{−|J|} ∑_{n ∈ I ∩ 𝒫} h(n)` up to a power error. -/
def CQuadUniformLawStatement : Prop :=
  ∀ (q : CQuadData) (F : CQuadScore) (P : Polynomial ℚ), IntegerValued P →
    1 ≤ P.natDegree → 0 < P.leadingCoeff →
    ∀ J : Finset ℕ, J.Nonempty → (P.natDegree = 1 → J.card = 1) →
    ∀ m : ℕ, 1 ≤ m → Nat.gcd m (cquadDF q F) = 1 → ∃ cm C : ℝ, 0 < cm ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ (wt : ArithmeticWeight) (cut : ProgressionCut), 1 ≤ cut.lower → cut.upper ≤ X →
      ∀ (b : ℕ → ℕ) (a : ℕ → ℤ),
        |resWordSum (cquadScore q.β F) P J b m a wt (cut.indices ⌊X⌋₊) -
          (1 / (m : ℝ)) ^ J.card * ∑ n ∈ cut.indices ⌊X⌋₊, wt.value n| ≤ C * X ^ (1 - cm)

theorem cquadUniformLaw_holds : CQuadUniformLawStatement := by
  intro q F P hPint hP1 hlead J hJ hJ1 m hm hg
  obtain ⟨cm, C, hcm, hC⟩ := cquadResidueWord_holds q F P hPint hP1 hlead J hJ hJ1 m hm
  refine ⟨cm, C, hcm, fun X hX wt cut h1 h2 b a => ?_⟩
  have := hC X hX wt cut h1 h2 b a
  rw [hg, Nat.cast_one, resWordSum_one] at this
  exact this

/-! ## Lemma `c:quadratic-reflection`: the terminal depths for positive norm -/

/-- Paper: Lemma `c:quadratic-reflection`, positive norm: "If `v > 0` has highest nonzero index
`h`, then its lowest nonzero index is `−h`. Thus the two terminal depths agree exactly." -/
theorem quadraticTerminalDepth (q : CQuadData) (hσ : q.σ = 1) (v : ℕ) (h : ℤ)
    (htop : cqDig q.β v h ≠ 0) (habove : ∀ i : ℤ, h < i → cqDig q.β v i = 0) :
    cqDig q.β v (-h) ≠ 0 ∧ ∀ i : ℤ, i < -h → cqDig q.β v i = 0 := by
  refine ⟨by rw [q.cquad_reflect hσ v h]; exact htop, fun i hi => ?_⟩
  have e := q.cquad_reflect hσ v (-i)
  rw [neg_neg] at e
  rw [e]
  exact habove (-i) (by omega)

end GelfondSarnak.MainTheorems.PaperPisot
