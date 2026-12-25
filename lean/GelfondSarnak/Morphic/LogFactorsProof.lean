import GelfondSarnak.Morphic.LogFactorsPath

/-!
# Proof of Proposition `d:log-factors` from its four inputs

Paper, Appendix E, "Proof of Proposition d:log-factors", asymptotic part:

* "Choose `k₀ = ⌈C log N⌉` so that every exponential tile of level at least `k₀` has length
  greater than `N`" (`LogGood.level`, `LogGood.le_tileLength`);
* "Below level `k₀`, the total length of all complete polynomial siblings is
  `O((1 + log N)^{d+1}) = o(N)`" (`LogGood.level_succ_pow_le`, `exists_pow_le_geom`);
* "all complete exponential siblings of length at most `εN` total `O(εN + 1)`, by a geometric
  sum, with bounded multiplicity per level" (`sum_small_le_geom`, `LogGood.costSum_le`);
* the assembly `logFactors_of`: `LogFactors` from `WordGrowthType`, `ExponentialPhase`,
  `PolynomialFactorPhase` and `OrderedListPhase`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology

/-- The terms below `X` of an eventually geometric sequence have sum `O(X + 1)`. -/
theorem sum_small_le_geom {L : ℕ → ℝ} (hL : ∀ l, 0 ≤ L l) {ρ : ℝ} (hρ : 1 < ρ) {l0 : ℕ}
    (hrat : ∀ l, l0 ≤ l → ρ * L l ≤ L (l + 1)) {X : ℝ} (hX : 0 ≤ X) (n : ℕ) :
    ∑ l ∈ Finset.range n, (if L l < X then L l else 0) ≤
      ∑ l ∈ Finset.range (l0 + 1), L l + X * (ρ / (ρ - 1)) := by
  classical
  set g : ℕ → ℝ := fun n => ∑ l ∈ Finset.range n, (if l0 < l ∧ L l < X then L l else 0)
    with hg
  have hρ0 : 0 < ρ := by linarith
  have hq : 0 < 1 - 1 / ρ := by rw [sub_pos, div_lt_one hρ0]; exact hρ
  have claim : ∀ n, l0 + 1 ≤ n → (1 - 1 / ρ) * g n ≤ min X (L (n - 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have : g (l0 + 1) = 0 := by
        rw [hg]; refine Finset.sum_eq_zero fun l hl => ?_
        have := Finset.mem_range.mp hl
        simp only [show ¬ (l0 < l) by omega, false_and, ↓reduceIte]
      rw [this, mul_zero]; exact le_min hX (hL _)
    | succ n hn ih =>
      have hgs : g (n + 1) = g n + (if l0 < n ∧ L n < X then L n else 0) :=
        Finset.sum_range_succ _ _
      have hrn : ρ * L (n - 1) ≤ L n := by
        have := hrat (n - 1) (by omega); rwa [show n - 1 + 1 = n by omega] at this
      have hLn1 : L (n - 1) ≤ L n / ρ := by rw [le_div_iff₀ hρ0]; linarith
      rw [show n + 1 - 1 = n by omega, hgs]
      by_cases hc : L n < X
      · simp only [show l0 < n by omega, hc, and_self, ↓reduceIte]
        have h1 : (1 - 1 / ρ) * g n ≤ L (n - 1) := ih.trans (min_le_right _ _)
        have h2 : (1 - 1 / ρ) * (g n + L n) ≤ L n := by
          have e : (1 - 1 / ρ) * (g n + L n) = (1 - 1 / ρ) * g n + (L n - L n / ρ) := by ring
          rw [e]; linarith
        exact le_min (h2.trans hc.le) h2
      · simp only [hc, and_false, ↓reduceIte, add_zero]
        refine le_min (ih.trans (min_le_left _ _)) ?_
        refine (ih.trans (min_le_right _ _)).trans ?_
        have : L n / ρ ≤ L n := div_le_self (hL n) hρ.le
        linarith
  have hgX : ∀ n, g n ≤ X * (ρ / (ρ - 1)) := by
    intro n
    have hgn : (1 - 1 / ρ) * g n ≤ X := by
      rcases le_or_gt (l0 + 1) n with hn | hn
      · exact (claim n hn).trans (min_le_left _ _)
      · have : g n = 0 := Finset.sum_eq_zero fun l hl => by
          have := Finset.mem_range.mp hl
          simp only [show ¬ (l0 < l) by omega, false_and, ↓reduceIte]
        rw [this, mul_zero]; exact hX
    have hρ1 : ρ - 1 ≠ 0 := by linarith
    have : X * (ρ / (ρ - 1)) = X / (1 - 1 / ρ) := by field_simp
    rw [this, le_div_iff₀ hq]; linarith
  have hsplit : ∀ l, (if L l < X then L l else 0) ≤
      (if l ≤ l0 then L l else 0) + (if l0 < l ∧ L l < X then L l else 0) := by
    intro l
    by_cases h1 : l ≤ l0
    · simp only [h1, ↓reduceIte, show ¬ (l0 < l) by omega, false_and, add_zero]
      split_ifs <;> linarith [hL l]
    · simp only [h1, ↓reduceIte, show l0 < l by omega, true_and, zero_add]
      split_ifs <;> linarith [hL l]
  calc ∑ l ∈ Finset.range n, (if L l < X then L l else 0)
      ≤ ∑ l ∈ Finset.range n, ((if l ≤ l0 then L l else 0) +
          (if l0 < l ∧ L l < X then L l else 0)) := Finset.sum_le_sum fun l _ => hsplit l
    _ = ∑ l ∈ Finset.range n, (if l ≤ l0 then L l else 0) + g n := Finset.sum_add_distrib
    _ ≤ ∑ l ∈ Finset.range (l0 + 1), L l + X * (ρ / (ρ - 1)) := by
        refine add_le_add ?_ (hgX n)
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => hL l
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
        omega

/-- Polynomials are eventually dominated by `η ρ^n`. -/
theorem exists_pow_le_geom {ρ : ℝ} (hρ : 1 < ρ) (b D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ((b + n : ℕ) : ℝ) ^ D ≤ η * ρ ^ n + M := by
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt D hρ).comp (tendsto_add_atTop_nat b)
  have h2 : Tendsto (fun n : ℕ => ρ ^ b * (((n + b : ℕ) : ℝ) ^ D / ρ ^ (n + b))) atTop
      (𝓝 (ρ ^ b * 0)) := tendsto_const_nhds.mul h1
  rw [mul_zero] at h2
  obtain ⟨n1, hn1⟩ := eventually_atTop.mp (h2.eventually (ge_mem_nhds hη))
  refine ⟨∑ n ∈ Finset.range n1, ((b + n : ℕ) : ℝ) ^ D,
    Finset.sum_nonneg fun _ _ => by positivity, fun n => ?_⟩
  have hM0 : 0 ≤ ∑ n ∈ Finset.range n1, ((b + n : ℕ) : ℝ) ^ D :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hρn : 0 < ρ ^ n := pow_pos (by linarith) n
  rcases lt_or_ge n n1 with hn | hn
  · have := Finset.single_le_sum (f := fun n => ((b + n : ℕ) : ℝ) ^ D)
      (fun _ _ => by positivity) (Finset.mem_range.mpr hn)
    have : 0 ≤ η * ρ ^ n := by positivity
    linarith
  · have h := hn1 n hn
    have e : ρ ^ b * (((n + b : ℕ) : ℝ) ^ D / ρ ^ (n + b)) = ((b + n : ℕ) : ℝ) ^ D / ρ ^ n := by
      rw [pow_add, Nat.add_comm n b]
      field_simp
    rw [e, div_le_iff₀ hρn] at h
    linarith

namespace MorphicPresentation

variable {Q : MorphicPresentation}

theorem one_le_tileLength (h : Q.Nonerasing) (k : ℕ) (a : Q.Letter) : 1 ≤ Q.tileLength k a := by
  have := length_letterIter_le_tileLength h k a
  have h1 : 0 < (Q.letterIter k a).length :=
    List.length_pos_iff.mpr (Q.iterate_substWord_ne_nil h.1 k (List.cons_ne_nil a []))
  omega

/-- Uniform polynomial bound for the polynomial letters. -/
theorem exists_poly_uniform (Q : MorphicPresentation) : ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ,
    ∀ c, Q.IsPolyLetter c → ∀ k : ℕ, (Q.tileLength k c : ℝ) ≤ C * ((k : ℝ) + 1) ^ D := by
  have h : ∀ c : Q.Letter, ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, Q.IsPolyLetter c →
      ∀ k : ℕ, (Q.tileLength k c : ℝ) ≤ C * ((k : ℝ) + 1) ^ d := by
    intro c
    by_cases hc : Q.IsPolyLetter c
    · obtain ⟨C, d, hC⟩ := hc
      exact ⟨C, IsPolyLetter.nonneg_const hC, d, fun _ => hC⟩
    · exact ⟨0, le_rfl, 0, fun h => absurd h hc⟩
  choose C hC0 d hd using h
  refine ⟨∑ c, C c, Finset.sum_nonneg fun c _ => hC0 c, ∑ c, d c, fun c hc k => ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have e1 : C c ≤ ∑ c, C c := Finset.single_le_sum (fun c _ => hC0 c) (Finset.mem_univ c)
  have e2 : d c ≤ ∑ c, d c :=
    Finset.single_le_sum (f := d) (fun c _ => Nat.zero_le _) (Finset.mem_univ c)
  calc (Q.tileLength k c : ℝ) ≤ C c * ((k : ℝ) + 1) ^ d c := hd c hc k
    _ ≤ (∑ c, C c) * ((k : ℝ) + 1) ^ (∑ c, d c) :=
      mul_le_mul e1 (pow_le_pow_right₀ hk1 e2) (by positivity)
        (Finset.sum_nonneg fun c _ => hC0 c)

end MorphicPresentation

namespace LogGood

variable {Q : MorphicPresentation} (G : LogGood Q)

theorem exists_pow_gt (X : ℝ) : ∃ n : ℕ, X < G.ρ ^ n := pow_unbounded_of_one_lt X G.one_lt

/-- The level `k₀` above which all exponential tiles are longer than `X`. -/
def level (X : ℝ) : ℕ := G.l0 + Nat.find (G.exists_pow_gt X)

theorem pow_le_tileLength {c : Q.Letter} (hc : ¬ Q.IsPolyLetter c) (m : ℕ) :
    G.ρ ^ m ≤ Q.tileLength (G.l0 + m) c := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.add_zero]
    exact_mod_cast MorphicPresentation.one_le_tileLength G.nonerasing _ c
  | succ m ih =>
    rw [pow_succ, ← Nat.add_assoc]
    have := G.ratio c hc (G.l0 + m) (by omega)
    have hρ : 0 ≤ G.ρ := by linarith [G.one_lt]
    nlinarith

theorem le_tileLength {X : ℝ} {c : Q.Letter} (hc : ¬ Q.IsPolyLetter c) {l : ℕ}
    (hl : G.level X ≤ l) : X ≤ Q.tileLength l c := by
  obtain ⟨m, rfl⟩ : ∃ m, l = G.l0 + m := ⟨l - G.l0, by unfold level at hl; omega⟩
  have hm : Nat.find (G.exists_pow_gt X) ≤ m := by unfold level at hl; omega
  have h1 := Nat.find_spec (G.exists_pow_gt X)
  have h2 : G.ρ ^ Nat.find (G.exists_pow_gt X) ≤ G.ρ ^ m :=
    pow_le_pow_right₀ G.one_lt.le hm
  linarith [G.pow_le_tileLength hc m]

theorem level_succ_pow_le {X : ℝ} (hX : 0 ≤ X) {D : ℕ} {η M : ℝ} (hη : 0 ≤ η)
    (hM : ∀ n : ℕ, ((G.l0 + 1 + n : ℕ) : ℝ) ^ D ≤ η * G.ρ ^ n + M) :
    ((G.level X + 1 : ℕ) : ℝ) ^ D ≤ η * G.ρ * X + η + M := by
  set n0 := Nat.find (G.exists_pow_gt X) with hn0
  have e : G.level X + 1 = G.l0 + 1 + n0 := by unfold level; omega
  rw [e]
  refine (hM n0).trans ?_
  have hρ : 0 ≤ G.ρ := by linarith [G.one_lt]
  rcases Nat.eq_zero_or_pos n0 with h0 | h0
  · rw [h0, pow_zero, mul_one]
    have : 0 ≤ η * G.ρ * X := by positivity
    linarith
  · have hmin : ¬ X < G.ρ ^ (n0 - 1) := Nat.find_min (G.exists_pow_gt X) (by omega)
    push Not at hmin
    have : G.ρ ^ n0 = G.ρ * G.ρ ^ (n0 - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]
    have : η * (G.ρ * G.ρ ^ (n0 - 1)) ≤ η * G.ρ * X := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hmin (by positivity)
    linarith

/-- The accumulated cost below level `k₀`: polynomial siblings and short exponential ones. -/
theorem costSum_le {C : ℝ} {D : ℕ} (hC0 : 0 ≤ C)
    (hC : ∀ c, Q.IsPolyLetter c → ∀ k : ℕ, (Q.tileLength k c : ℝ) ≤ C * ((k : ℝ) + 1) ^ D)
    {ε N : ℝ} (hX : 0 ≤ ε * N) (k0 : ℕ) :
    Q.costSum ε N k0 ≤ Fintype.card Q.Letter * C * ((k0 : ℝ) + 1) ^ (D + 1) +
      ∑ c, ∑ l ∈ Finset.range (G.l0 + 1), (Q.tileLength l c : ℝ) +
      Fintype.card Q.Letter * (ε * N * (G.ρ / (G.ρ - 1))) := by
  classical
  set g1 : ℕ → Q.Letter → ℝ := fun l c =>
    if Q.IsPolyLetter c then C * ((k0 : ℝ) + 1) ^ D else 0 with hg1
  set g2 : ℕ → Q.Letter → ℝ := fun l c =>
    if Q.IsPolyLetter c then 0 else
      (if (Q.tileLength l c : ℝ) < ε * N then (Q.tileLength l c : ℝ) else 0) with hg2
  have hpt : ∀ l ∈ Finset.range k0, ∀ c, (if Q.IsPolyLetter c ∨ (Q.tileLength l c : ℝ) < ε * N
      then (Q.tileLength l c : ℝ) else 0) ≤ g1 l c + g2 l c := by
    intro l hl c
    have hl' := Finset.mem_range.mp hl
    by_cases hc : Q.IsPolyLetter c
    · simp only [hg1, hg2, hc, true_or, ↓reduceIte, add_zero]
      refine (hC c hc l).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      have : (l : ℝ) + 1 ≤ (k0 : ℝ) + 1 := by
        have : (l : ℝ) ≤ k0 := by exact_mod_cast hl'.le
        linarith
      exact pow_le_pow_left₀ (by positivity) this D
    · simp only [hg1, hg2, hc, false_or, ↓reduceIte, zero_add]
      exact le_rfl
  unfold MorphicPresentation.costSum MorphicPresentation.cost
  have hA : (0 : ℝ) ≤ Fintype.card Q.Letter := Nat.cast_nonneg _
  calc ∑ l ∈ Finset.range k0, ∑ c, (if Q.IsPolyLetter c ∨ (Q.tileLength l c : ℝ) < ε * N
        then (Q.tileLength l c : ℝ) else 0)
      ≤ ∑ l ∈ Finset.range k0, ∑ c, (g1 l c + g2 l c) :=
        Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun c _ => hpt l hl c
    _ = ∑ l ∈ Finset.range k0, ∑ c, g1 l c + ∑ c, ∑ l ∈ Finset.range k0, g2 l c := by
        rw [← Finset.sum_comm (f := g2), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_add_distrib
    _ ≤ Fintype.card Q.Letter * C * ((k0 : ℝ) + 1) ^ (D + 1) +
        (∑ c, ∑ l ∈ Finset.range (G.l0 + 1), (Q.tileLength l c : ℝ) +
          Fintype.card Q.Letter * (ε * N * (G.ρ / (G.ρ - 1)))) := by
        refine add_le_add ?_ ?_
        · have hb : ∀ l ∈ Finset.range k0, ∑ c, g1 l c ≤
              Fintype.card Q.Letter * (C * ((k0 : ℝ) + 1) ^ D) := by
            intro l _
            calc ∑ c, g1 l c ≤ ∑ _c : Q.Letter, C * ((k0 : ℝ) + 1) ^ D :=
                  Finset.sum_le_sum fun c _ => by
                    simp only [hg1]; split_ifs
                    · exact le_rfl
                    · positivity
              _ = _ := by simp
          refine (Finset.sum_le_sum hb).trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hk : (k0 : ℝ) ≤ (k0 : ℝ) + 1 := by linarith
          have : 0 ≤ Fintype.card Q.Letter * (C * ((k0 : ℝ) + 1) ^ D) := by positivity
          calc (k0 : ℝ) * (Fintype.card Q.Letter * (C * ((k0 : ℝ) + 1) ^ D))
              ≤ ((k0 : ℝ) + 1) * (Fintype.card Q.Letter * (C * ((k0 : ℝ) + 1) ^ D)) :=
                mul_le_mul_of_nonneg_right hk this
            _ = _ := by ring
        · have hb : ∀ c, ∑ l ∈ Finset.range k0, g2 l c ≤
              ∑ l ∈ Finset.range (G.l0 + 1), (Q.tileLength l c : ℝ) +
                ε * N * (G.ρ / (G.ρ - 1)) := by
            intro c
            by_cases hc : Q.IsPolyLetter c
            · simp only [hg2, hc, ↓reduceIte, Finset.sum_const_zero]
              have : 0 ≤ ε * N * (G.ρ / (G.ρ - 1)) := by
                have : 0 < G.ρ - 1 := by linarith [G.one_lt]
                have : 0 < G.ρ := by linarith [G.one_lt]
                positivity
              have : 0 ≤ ∑ l ∈ Finset.range (G.l0 + 1), (Q.tileLength l c : ℝ) :=
                Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
              linarith
            · simp only [hg2, hc, ↓reduceIte]
              exact sum_small_le_geom (L := fun l => (Q.tileLength l c : ℝ))
                (fun _ => Nat.cast_nonneg _) G.one_lt (G.ratio c hc) hX k0
          refine (Finset.sum_le_sum fun c _ => hb c).trans (le_of_eq ?_)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by ring

end LogGood

theorem sum_word_eq_phaseSum (Q : MorphicPresentation) (t A : ℝ) {p H k : ℕ}
    (hk : p + H ≤ (Q.outWord k).length) :
    ∑ r ∈ Finset.range H, Q.word (p + r) *
        Complex.exp (((t * Real.log (A + r) : ℝ) : ℂ) * Complex.I) =
      phaseSum t A (((Q.tile k Q.start).drop p).take H) := by
  have ht : Q.tile k Q.start = Q.outWord k := rfl
  rw [ht]
  have hlen : (((Q.outWord k).drop p).take H).length = H := by
    rw [List.length_take, List.length_drop]; omega
  unfold phaseSum
  rw [hlen]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hr'), List.getElem_take, List.getElem_drop,
    Q.word_eq_getD (k := k) (by omega), List.getD_eq_getElem _ _ (by omega)]
  rfl

/-- The final choice of constants in the proof of `d:log-factors`. -/
theorem logFactors_arith {mo mc nA C K0 ρ M ε ε' N S kp : ℝ} (hmo : 0 ≤ mo) (hmc : 0 ≤ mc)
    (hnA : 0 ≤ nA) (hC : 0 ≤ C) (hρ : 1 < ρ) (hε : 0 < ε) (hN0 : 0 ≤ N)
    (hε' : ε' = ε / (8 * ((1 + mc) * (5 + 2 * mc + mc * nA * (ρ / (ρ - 1)) + mc * nA * C * ρ)
      + 1)))
    (hN : 8 * (mo + (1 + mc) * (mc * (nA * C * (ε' + M) + K0) + mo)) / ε + 1 ≤ N)
    (hS : S ≤ nA * C * kp + K0 + nA * (ε' * N * (ρ / (ρ - 1))))
    (hkp : kp ≤ ε' * ρ * (N + 1) + ε' + M) :
    mo + (1 + mc) * (ε' * N + (2 * (ε' * N) + 2 * (ε' * (N + 1)) + 2 * (mc * (ε' * N)) +
      mc * S + mo)) ≤ ε * N := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ρ / (ρ - 1) := ⟨_, rfl⟩
  rw [← hq] at hε' hS
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (by linarith) (by linarith)
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (1 + mc) * (5 + 2 * mc + mc * nA * q + mc * nA * C * ρ) + 1 :=
    ⟨_, rfl⟩
  rw [← hK'] at hε'
  have hK1 : 0 ≤ (1 + mc) * (5 + 2 * mc + mc * nA * q + mc * nA * C * ρ) := by positivity
  have hK'0 : 0 < K' := by linarith
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = mo + (1 + mc) * (mc * (nA * C * (ε' + M) + K0) + mo) :=
    ⟨_, rfl⟩
  rw [← hC0] at hN
  -- step 1: the cost
  have h1 : nA * C * kp ≤ nA * C * (ε' * ρ * (N + 1) + ε' + M) :=
    mul_le_mul_of_nonneg_left hkp (by positivity)
  have hS' : mc * S ≤ mc * (nA * C * (ε' * ρ * (N + 1) + ε' + M) + K0 +
      nA * (ε' * N * q)) := mul_le_mul_of_nonneg_left (by linarith) hmc
  have h2 : (1 + mc) * (mc * S) ≤ (1 + mc) * (mc * (nA * C * (ε' * ρ * (N + 1) + ε' + M) + K0 +
      nA * (ε' * N * q))) := mul_le_mul_of_nonneg_left hS' (by linarith)
  -- step 2: regroup
  have e : mo + (1 + mc) * (ε' * N + (2 * (ε' * N) + 2 * (ε' * (N + 1)) + 2 * (mc * (ε' * N)) +
      mc * S + mo)) = (1 + mc) * (mc * S) + (1 + mc) * ((3 + 2 * mc) * (ε' * N) +
        2 * (ε' * (N + 1))) + (mo + (1 + mc) * mo) := by ring
  have e2 : (1 + mc) * (mc * (nA * C * (ε' * ρ * (N + 1) + ε' + M) + K0 + nA * (ε' * N * q))) =
      (1 + mc) * (mc * nA * q * (ε' * N) + mc * nA * C * ρ * (ε' * (N + 1))) +
        (1 + mc) * (mc * (nA * C * (ε' + M) + K0)) := by ring
  have hεN : ε' * N ≤ ε' * (N + 1) := by linarith
  have h3 : (3 + 2 * mc + mc * nA * q) * (ε' * N) ≤ (3 + 2 * mc + mc * nA * q) * (ε' * (N + 1)) :=
    mul_le_mul_of_nonneg_left hεN (by positivity)
  have h4 : (1 + mc) * ((3 + 2 * mc + mc * nA * q) * (ε' * N)) ≤
      (1 + mc) * ((3 + 2 * mc + mc * nA * q) * (ε' * (N + 1))) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have e3 : (1 + mc) * ((3 + 2 * mc + mc * nA * q) * (ε' * (N + 1))) +
      (1 + mc) * (2 * (ε' * (N + 1))) + (1 + mc) * (mc * nA * C * ρ * (ε' * (N + 1))) =
      (K' - 1) * (ε' * (N + 1)) := by rw [hK']; ring
  have e4 : (1 + mc) * ((3 + 2 * mc) * (ε' * N) + 2 * (ε' * (N + 1))) +
      (1 + mc) * (mc * nA * q * (ε' * N) + mc * nA * C * ρ * (ε' * (N + 1))) =
      (1 + mc) * ((3 + 2 * mc + mc * nA * q) * (ε' * N)) + (1 + mc) * (2 * (ε' * (N + 1))) +
        (1 + mc) * (mc * nA * C * ρ * (ε' * (N + 1))) := by ring
  have hw : 0 ≤ ε' * (N + 1) := by positivity
  have hmain : mo + (1 + mc) * (ε' * N + (2 * (ε' * N) + 2 * (ε' * (N + 1)) +
      2 * (mc * (ε' * N)) + mc * S + mo)) ≤ K' * (ε' * (N + 1)) + C0 := by
    rw [e]
    have : (1 + mc) * (mc * S) + (1 + mc) * ((3 + 2 * mc) * (ε' * N) + 2 * (ε' * (N + 1))) ≤
        (K' - 1) * (ε' * (N + 1)) + (1 + mc) * (mc * (nA * C * (ε' + M) + K0)) := by
      linear_combination h2 + e2 + e4 + h4 + e3
    linear_combination this - hC0 + hw
  have hK'ε : K' * (ε' * (N + 1)) = ε / 8 * (N + 1) := by
    rw [hε']; field_simp
  rw [hK'ε] at hmain
  have h8 : C0 ≤ ε / 8 * (N - 1) := by
    have : 8 * C0 / ε ≤ N - 1 := by linarith
    rw [div_le_iff₀ hε] at this
    linear_combination this / 8
  have hεN0 : 0 ≤ ε * N := by positivity
  linear_combination hmain + h8 + (3 / 4) * hεN0

/-- Statement, proved. Paper, Proposition `d:log-factors`, from the growth types
`d:word-growth-type` (`WordGrowthType`), Lemma `d:exponential-phase` (`ExponentialPhase`),
Proposition `d:polynomial-phase` (`PolynomialFactorPhase`) and Lemma `d:ordered-lists`
(`OrderedListPhase`). -/
theorem logFactors_of (hG : WordGrowthType) (hE : ExponentialPhase)
    (hP : PolynomialFactorPhase) (hO : OrderedListPhase) : LogFactors := by
  intro P hw δ hδ hδ1 N t hN ht htN ε hε
  obtain ⟨Q, hQw, ⟨G⟩⟩ := exists_logGood hG P hw
  obtain ⟨cs⟩ := Q.exists_childSplit
  have hS : ScaleSeq N t := ⟨hN, ht, htN⟩
  obtain ⟨C, hC0, D, hC⟩ := Q.exists_poly_uniform
  -- constants
  set mo : ℝ := (Q.maxOut : ℝ) with hmo
  set mc : ℝ := (Q.maxCh : ℝ) with hmc
  set nA : ℝ := (Fintype.card Q.Letter : ℝ) with hnA
  set ρ := G.ρ with hρ
  set K0 : ℝ := ∑ c, ∑ l ∈ Finset.range (G.l0 + 1), (Q.tileLength l c : ℝ) with hK0
  have hmo0 : 0 ≤ mo := Nat.cast_nonneg _
  have hmc0 : 0 ≤ mc := Nat.cast_nonneg _
  have hnA0 : 0 ≤ nA := Nat.cast_nonneg _
  have hρ1 : 1 < ρ := G.one_lt
  have hρq : 0 ≤ ρ / (ρ - 1) := div_nonneg (by linarith) (by linarith)
  have hK00 : 0 ≤ K0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Nat.cast_nonneg _
  set K' : ℝ := (1 + mc) * (5 + 2 * mc + mc * nA * (ρ / (ρ - 1)) + mc * nA * C * ρ) + 1
    with hK'
  have hK'0 : 0 < K' := by
    have : 0 ≤ (1 + mc) * (5 + 2 * mc + mc * nA * (ρ / (ρ - 1)) + mc * nA * C * ρ) := by
      have : 0 ≤ mc * nA * C * ρ := by have : 0 ≤ ρ := by linarith
                                       positivity
      positivity
    linarith
  set ε' : ℝ := ε / (8 * K') with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨M, hM0, hM⟩ := exists_pow_le_geom hρ1 (G.l0 + 1) (D + 1) hε'0
  set C0 : ℝ := mo + (1 + mc) * (mc * (nA * C * (ε' + M) + K0) + mo) with hC0'
  have hC00 : 0 ≤ C0 := by positivity
  -- eventual estimates
  have hNr : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have ev1 : ∀ᶠ j in atTop, max 1 (8 * C0 / ε + 1) ≤ (N j : ℝ) := hNr.eventually_ge_atTop _
  have ev2 : ∀ᶠ j in atTop, MorphicPresentation.PolyBound Q (t j) δ (N j) ε' := by
    have : ∀ c : Q.Letter, ∀ᶠ j in atTop, Q.IsPolyLetter c → ∀ k p h : ℕ,
        PhaseBound (t j) δ (N j) (ε' * N j) (((Q.tile k c).drop p).take h) := by
      intro c
      by_cases hc : Q.IsPolyLetter c
      · exact (hP Q G.nonerasing G.closed G.oneBounded c hc δ hδ hδ1 N t hS ε' hε'0).mono
          fun j hj _ => hj
      · exact Eventually.of_forall fun j h => absurd h hc
    exact (eventually_all.mpr this).mono fun j hj c hc => hj c hc
  have ev3 : ∀ᶠ j in atTop, MorphicPresentation.ExpBound Q (t j) δ (N j) ε' := by
    have : ∀ c : Q.Letter, ∀ᶠ j in atTop, ¬ Q.IsPolyLetter c → ∀ k : ℕ,
        ε' * N j ≤ Q.tileLength k c →
          PhaseBound (t j) δ (N j) (ε' * Q.tileLength k c) (Q.tile k c) := by
      intro c
      by_cases hc : Q.IsPolyLetter c
      · exact Eventually.of_forall fun j h => absurd hc h
      · obtain ⟨R, hR⟩ := hE Q G.nonerasing G.closed G.oneBounded c hc δ hδ hδ1 N t hS ε' hε'0
        filter_upwards [hR, ht.eventually_ge_atTop (max 1 (R / ε')),
          hNr.eventually_ge_atTop 1] with j hj htj hNj _ k hk
        refine hj k (le_trans ?_ hk)
        have htpos : 0 < |t j| := lt_of_lt_of_le one_pos ((le_max_left _ _).trans htj)
        have hRt : R ≤ ε' * |t j| := by
          have := (le_max_right _ _).trans htj
          rw [div_le_iff₀ hε'0] at this; linarith
        have hNt : 0 ≤ (N j : ℝ) / |t j| := by positivity
        calc R * ((N j : ℝ) / |t j|) ≤ ε' * |t j| * ((N j : ℝ) / |t j|) :=
              mul_le_mul_of_nonneg_right hRt hNt
          _ = ε' * N j := by field_simp
    exact (eventually_all.mpr this).mono fun j hj c hc => hj c hc
  have ev4 : ∀ᶠ j in atTop, (∀ c, ¬ Q.IsPolyLetter c →
      MorphicPresentation.DecBound Q (t j) δ (N j) ε' (cs.pre c)) ∧
      (∀ c, ¬ Q.IsPolyLetter c → MorphicPresentation.IncBound Q (t j) δ (N j) ε' (cs.post' c)) := by
    have h1 : ∀ c : Q.Letter, ∀ᶠ j in atTop, ¬ Q.IsPolyLetter c →
        MorphicPresentation.DecBound Q (t j) δ (N j) ε' (cs.pre c) := by
      intro c
      by_cases hc : Q.IsPolyLetter c
      · exact Eventually.of_forall fun j h => absurd hc h
      · exact (hO Q G.nonerasing G.closed G.oneBounded (cs.pre c) (cs.first c hc).2 δ hδ hδ1
          N t hS ε' ε' hε'0 hε'0).mono fun j hj _ b m => (hj b m).2
    have h2 : ∀ c : Q.Letter, ∀ᶠ j in atTop, ¬ Q.IsPolyLetter c →
        MorphicPresentation.IncBound Q (t j) δ (N j) ε' (cs.post' c) := by
      intro c
      by_cases hc : Q.IsPolyLetter c
      · exact Eventually.of_forall fun j h => absurd hc h
      · exact (hO Q G.nonerasing G.closed G.oneBounded (cs.post' c) (cs.last c hc).2 δ hδ hδ1
          N t hS ε' ε' hε'0 hε'0).mono fun j hj _ b m => (hj b m).1
    filter_upwards [eventually_all.mpr h1, eventually_all.mpr h2] with j hj1 hj2
    exact ⟨fun c hc => hj1 c hc, fun c hc => hj2 c hc⟩
  filter_upwards [ev1, ev2, ev3, ev4] with j hNj hPj hEj hOj
  intro p H A h1 h2
  have hN1 : (1 : ℝ) ≤ N j := (le_max_left _ _).trans hNj
  have hNpos : (0 : ℝ) < N j := by linarith
  set k0 := G.level ((N j : ℝ) + 1) with hk0
  have hk0' : ∀ c, ¬ Q.IsPolyLetter c → ∀ l, k0 ≤ l → (N j : ℝ) + 1 ≤ Q.tileLength l c :=
    fun c hc l hl => G.le_tileLength hc hl
  obtain ⟨k, hk⟩ := Q.exists_outWord_length_gt (p + H)
  rw [← hQw, sum_word_eq_phaseSum Q (t j) A hk.le]
  have hlen : ((((Q.tile k Q.start).drop p).take H).length : ℝ) = H := by
    have : (((Q.tile k Q.start).drop p).take H).length = H := by
      rw [List.length_take, List.length_drop]
      have : Q.tile k Q.start = Q.outWord k := rfl
      rw [this]; omega
    exact_mod_cast this
  have hbound := MorphicPresentation.phaseBound_factor_good G cs hEj hPj hOj.1 hOj.2 hδ hNpos
    hε'0.le hk0' k Q.start p H A h1 (by rw [hlen]; exact h2)
  refine hbound.trans ?_
  -- arithmetic
  have hcost := G.costSum_le hC0 hC (by positivity : 0 ≤ ε' * N j) k0
  have hpow := G.level_succ_pow_le (by positivity : (0 : ℝ) ≤ N j + 1) hε'0.le hM
  have hpow' : ((k0 : ℝ) + 1) ^ (D + 1) ≤ ε' * ρ * (N j + 1) + ε' + M := by
    have : ((k0 : ℝ) + 1) = ((G.level ((N j : ℝ) + 1) + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [this]; exact hpow
  unfold MorphicPresentation.expBoundConst
  exact logFactors_arith hmo0 hmc0 hnA0 hC0 hρ1 hε hNpos.le rfl ((le_max_right _ _).trans hNj) hcost hpow'

end

end GelfondSarnak.Morphic
