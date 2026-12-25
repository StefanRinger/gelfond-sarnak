import GelfondSarnak.Morphic.PairArgument
import GelfondSarnak.Morphic.PerronLimit

/-!
# Proposition d:translation-configurations and its discretization

Paper, subsection d:returns, "Configurations in Perron subdivisions" and the first part of
the proof of (d:geometric-pair-bound).

* `TranslationConfigurations` (proved in `ReturnSeparation.lean` from `ReturnSeparation`):
  Proposition d:translation-configurations in the Perron subdivision of `[0, r_a]`, with
  `Λ^{-m}L_m → r`;
* `pairConfigurations_of`: the discretization (fixed parent types and convergent
  parent origins, the windows `I`, the shifts `r_j, s_j`, identical child words and internal
  windows) proves the discrete statement `PairConfigurations`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- The prefix row before position `i` of `σ^k(a)` (letter counts of its first `i` letters). -/
def prefixRow (k : ℕ) (a : D.Letter) (i : ℕ) (c : D.Letter) : ℕ :=
  ((D.letterIter k a).take i).count c

/-- The pairing `P v` of a row with a real column. -/
def rowVal (P : D.Letter → ℕ) (v : D.Letter → ℝ) : ℝ := ∑ c, (P c : ℝ) * v c

/-- The start of the child at position `i` of `σ^k(a)` inside `U_{l+k}(a)`. -/
def childStart (l k : ℕ) (a : D.Letter) (i : ℕ) : ℕ :=
  (((D.letterIter k a).take i).flatMap (D.tile l)).length

theorem childStart_cast (l k : ℕ) (a : D.Letter) (i : ℕ) :
    (D.childStart l k a i : ℝ) = D.rowVal (D.prefixRow k a i) fun c => ((D.tile l c).length : ℝ) := by
  unfold childStart rowVal prefixRow
  rw [List.length_flatMap]
  push_cast
  rw [List.map_map]
  exact D.sum_map_eq_sum_count_real _ (fun c => ((D.tile l c).length : ℝ))

/-- The children of `U_{l+k}(a)`: the child at position `i` of `σ^k(a)` is the tile
`U_l(b)` of its letter, starting at `childStart`. -/
theorem child_tile (l k : ℕ) (a : D.Letter) (i : ℕ) (b : D.Letter)
    (hb : (D.letterIter k a)[i]? = some b) :
    D.childStart l k a i + (D.tile l b).length ≤ (D.tile (l + k) a).length ∧
    ∀ j < (D.tile l b).length,
      (D.tile (l + k) a).getD (D.childStart l k a i + j) 0 = (D.tile l b).getD j 0 := by
  have hi : i < (D.letterIter k a).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  have hget : (D.letterIter k a)[i] = b := by
    rw [List.getElem?_eq_getElem hi] at hb
    exact Option.some.inj hb
  have hsplit : D.letterIter k a =
      (D.letterIter k a).take i ++ b :: (D.letterIter k a).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i (D.letterIter k a)]
    rw [List.drop_eq_getElem_cons hi, hget]
  have htile : D.tile (l + k) a = ((D.letterIter k a).take i).flatMap (D.tile l) ++
      (D.tile l b ++ ((D.letterIter k a).drop (i + 1)).flatMap (D.tile l)) := by
    rw [D.tile_add l k a]
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [htile, List.length_append, List.length_append, childStart]
    omega
  · rw [htile, childStart, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ hj]

end MorphicPresentation

open MorphicPresentation

/-- Statement, proved (`translationConfigurations_of` in `ReturnSeparation.lean`, from the return
asymptotics with (d:secondary-separation), `ReturnSeparation`, by the pigeonhole step).
Paper, subsection d:returns, Proposition d:translation-configurations (with
Lemmas d:prefix-graphs, d:local-modulus, d:neutral-diameters, d:neutral-multidepth): "Let
`ρ ≥ 1`. There is `δ > 0`, depending only on the component, `D`, `p` and `q`, with the following
property for all active `A, B` and intervals `J` as above. Every sequence `m → ∞` has a
subsequence such that, given `K ≥ 2`, `ε > 0`, and
`R > 0`, there are a fixed depth `k` and `K` points `t_j ∈ J` with the following properties.
Their intervals of radius `2δΛ^{-k}` lie in `J` and inside a cell in each coordinate; the two
terminal active letters are the same for all `j`; each of the two local coordinates varies by at
most `ε`; and, eventually, `|(W(t_j) − W(t_i))L_{m−k}| > R` (`i ≠ j`)."

Here `r` is the Perron vector normalized by `Λ^{-m}L_m → r` (zero off the active letters), the
depth-`k` cell of the position `i` of `σ^k(a)` with letter `b` is `Λ^{-k}(P r + [0, r_b])` with
`P` the prefix row before `i`, `X₁(t) = Dp t + b₁`, `X₂(t) = Dq t + b₂` on `J = (j₀, j₁)`, and
`W = qP₁ − pP₂`. The paper's proof takes `δ = r₋/(24Dq)`. -/
def TranslationConfigurations : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν], Ergodic D.orbitShift ν →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Dm : ℕ, 1 ≤ Dm → ∀ p q : ℕ, 1 ≤ p → p < q →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ → (∃ z ∈ D.returnRoots a₀, z ≠ (Λ : ℂ) ∧ 1 ≤ ‖z‖) →
    ∀ r : D.Letter → ℝ, (∀ c, ¬ D.Active a₀ c → r c = 0) →
      (∀ a, D.Active a₀ a →
        Tendsto (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) atTop (𝓝 (r a))) →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ A B : D.Letter, D.Active a₀ A → D.Active a₀ B →
    ∀ b₁ b₂ j₀ j₁ : ℝ, j₀ < j₁ →
      (∀ t ∈ Set.Ioo j₀ j₁, 0 < (Dm * p : ℝ) * t + b₁ ∧ (Dm * p : ℝ) * t + b₁ < r A) →
      (∀ t ∈ Set.Ioo j₀ j₁, 0 < (Dm * q : ℝ) * t + b₂ ∧ (Dm * q : ℝ) * t + b₂ < r B) →
    ∀ mseq : ℕ → ℕ, StrictMono mseq →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ K : ℕ, 2 ≤ K → ∀ ε : ℝ, 0 < ε → ∀ R : ℝ,
      ∃ (k : ℕ) (t : Fin K → ℝ) (i₁ i₂ : Fin K → ℕ) (β₁ β₂ : D.Letter),
        D.Active a₀ β₁ ∧ D.Active a₀ β₂ ∧
        (∀ j, (D.letterIter k A)[i₁ j]? = some β₁ ∧ (D.letterIter k B)[i₂ j]? = some β₂) ∧
        (∀ j, j₀ ≤ t j - 2 * δ / Λ ^ k ∧ t j + 2 * δ / Λ ^ k ≤ j₁) ∧
        (∀ j, ∀ s : ℝ, |s - t j| ≤ 2 * δ / Λ ^ k →
          D.rowVal (D.prefixRow k A (i₁ j)) r ≤ Λ ^ k * ((Dm * p : ℝ) * s + b₁) ∧
          Λ ^ k * ((Dm * p : ℝ) * s + b₁) ≤ D.rowVal (D.prefixRow k A (i₁ j)) r + r β₁ ∧
          D.rowVal (D.prefixRow k B (i₂ j)) r ≤ Λ ^ k * ((Dm * q : ℝ) * s + b₂) ∧
          Λ ^ k * ((Dm * q : ℝ) * s + b₂) ≤ D.rowVal (D.prefixRow k B (i₂ j)) r + r β₂) ∧
        (∀ i j,
          |(Λ ^ k * ((Dm * p : ℝ) * t i + b₁) - D.rowVal (D.prefixRow k A (i₁ i)) r) -
            (Λ ^ k * ((Dm * p : ℝ) * t j + b₁) - D.rowVal (D.prefixRow k A (i₁ j)) r)| ≤ ε ∧
          |(Λ ^ k * ((Dm * q : ℝ) * t i + b₂) - D.rowVal (D.prefixRow k B (i₂ i)) r) -
            (Λ ^ k * ((Dm * q : ℝ) * t j + b₂) - D.rowVal (D.prefixRow k B (i₂ j)) r)| ≤ ε) ∧
        ∀ᶠ n in atTop, ∀ i j, i ≠ j →
          R < |∑ c, (((q : ℝ) * D.prefixRow k A (i₁ j) c - p * D.prefixRow k B (i₂ j) c) -
              ((q : ℝ) * D.prefixRow k A (i₁ i) c - p * D.prefixRow k B (i₂ i) c)) *
              ((D.tile (mseq (φ n) - k) c).length : ℝ)|

/-! ### The discretization -/

/-- The fractional part of a nonnegative real divided by a sequence tending to infinity
tends to zero. -/
theorem tendsto_floor_err {E lam : ℕ → ℝ} (hE : ∀ᶠ n in atTop, 0 ≤ E n)
    (hlam : Tendsto lam atTop atTop) :
    Tendsto (fun n => (E n - ⌊E n⌋₊) / lam n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 1 / lam n) atTop (𝓝 0) := by
    simp only [one_div]
    exact hlam.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hE, hlam.eventually_gt_atTop 0] with n hn hl
    exact div_nonneg (by linarith [Nat.floor_le hn]) hl.le
  · filter_upwards [hE, hlam.eventually_gt_atTop 0] with n hn hl
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (E n)]) hl.le

/-- The normalized offset of a discretized time inside a child tile. -/
theorem offset_tendsto {Λ : ℝ} (hΛ : 1 < Λ) (k : ℕ) {M N S cs : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) (e : ℕ) {t b P δ : ℝ} (ht : δ / 2 ≤ Λ ^ k * t)
    (hu : Tendsto (fun n => (((e * N n : ℕ) : ℝ) - S n) / Λ ^ M n) atTop (𝓝 b))
    (hcs : Tendsto (fun n => (cs n : ℝ) / Λ ^ (M n - k)) atTop (𝓝 P)) :
    Tendsto (fun n => (((e * ⌊(N n : ℝ) + Λ ^ M n * t - δ * Λ ^ (M n - k) / 2⌋₊ : ℕ) : ℝ) -
        S n - cs n) / Λ ^ (M n - k)) atTop
      (𝓝 (Λ ^ k * (e * t + b) - P - e * δ / 2)) := by
  have hΛ0 : 0 < Λ := by linarith
  have hlam : Tendsto (fun n => Λ ^ (M n - k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hΛ).comp (tendsto_sub_atTop_nat k |>.comp hM)
  set E : ℕ → ℝ := fun n => (N n : ℝ) + Λ ^ M n * t - δ * Λ ^ (M n - k) / 2 with hEdef
  have hMk : ∀ᶠ n in atTop, k ≤ M n := hM.eventually_ge_atTop k
  have hE : ∀ᶠ n in atTop, 0 ≤ E n := by
    filter_upwards [hMk] with n hn
    have h1 : Λ ^ M n = Λ ^ k * Λ ^ (M n - k) := by rw [← pow_add]; congr 1; omega
    have h2 : 0 < Λ ^ (M n - k) := pow_pos hΛ0 _
    simp only [hEdef]
    rw [h1]
    have : δ * Λ ^ (M n - k) / 2 ≤ Λ ^ k * Λ ^ (M n - k) * t := by
      have := mul_le_mul_of_nonneg_right ht h2.le
      linarith
    have hN : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
    linarith
  have herr := tendsto_floor_err hE hlam
  have hmain : Tendsto (fun n => Λ ^ k * ((((e * N n : ℕ) : ℝ) - S n) / Λ ^ M n) +
      e * Λ ^ k * t - e * δ / 2 - (cs n : ℝ) / Λ ^ (M n - k) -
      e * ((E n - ⌊E n⌋₊) / Λ ^ (M n - k))) atTop
      (𝓝 (Λ ^ k * b + e * Λ ^ k * t - e * δ / 2 - P - e * 0)) :=
    ((((hu.const_mul _).add_const _).sub_const _).sub hcs).sub (herr.const_mul _)
  rw [mul_zero, sub_zero] at hmain
  have hlim : Λ ^ k * b + e * Λ ^ k * t - e * δ / 2 - P = Λ ^ k * (e * t + b) - P - e * δ / 2 := by
    ring
  rw [hlim] at hmain
  refine hmain.congr' ?_
  filter_upwards [hMk] with n hn
  have h1 : Λ ^ M n = Λ ^ k * Λ ^ (M n - k) := by rw [← pow_add]; congr 1; omega
  have h2 : 0 < Λ ^ (M n - k) := pow_pos hΛ0 _
  simp only [hEdef]
  rw [h1]
  push_cast
  field_simp
  ring

/-- Unpacking the centre event at the reference position `eN`. -/
theorem centre_unpack (D : MorphicPresentation) {a₀ : D.Letter} {m g N e : ℕ} (he : 1 ≤ e)
    {x : D.OrbitClosure} (hx : D.orbitShift^[e * N - N] x ∈ D.centreEvent a₀ m g N) :
    ∃ c, D.Active a₀ c ∧ ∃ S, S + g ≤ e * N ∧ e * N + g < S + (D.tile m c).length ∧
      ∀ i < (D.tile m c).length, x.1 (S + i) = (D.tile m c).getD i 0 := by
  obtain ⟨c, hc, s, h1, h2, -, h3⟩ := D.mem_centreEvent.mp hx
  have heN : N ≤ e * N := Nat.le_mul_of_pos_left N (by omega)
  refine ⟨c, hc, s + (e * N - N), by omega, by omega, fun i hi => ?_⟩
  rw [← h3 i hi, D.iterate_val, Nat.add_right_comm]

set_option maxHeartbeats 2000000 in
/-- `PairConfigurations`, proved from Proposition d:translation-configurations:
Paper, proof of (d:geometric-pair-bound): "Pass to fixed parent types `A,B` and convergent
parent origins divided by `Λ^m`, with negatives `b₁,b₂` in their `γ`-interiors. Use
Proposition d:translation-configurations on `J = (0, γ/(2Dq))`. At its fixed depth `k` let
`l = m − k`, let `I` be the integers within `δΛ^l/2` of `Λ^m t₁`, and choose `Δ_j` nearest to
`Λ^m(t_j − t₁)` … Actual child starts are `P_i(t_j)L_l` … all windows used below are internal
at large `m` … Identical child words give exactly …". -/
theorem pairConfigurations_of (hTC : TranslationConfigurations) : PairConfigurations := by
  intro D hD ν _ hν a₀ hgr hmass hpred Dm hDm p q hp hpq Λ hΛ hroot
  classical
  obtain ⟨hΛ1, r₀, hr₀, hr₀0, heig⟩ := id hΛ
  obtain ⟨κ₀, hκ₀, hlim₀⟩ :=
    tendsto_tileLen_div_pow D hD ν hν a₀ hgr hmass hpred Λ r₀ hΛ1 hr₀ hr₀0 heig
  set r : D.Letter → ℝ := fun c => κ₀ * r₀ c with hrdef
  have hr0 : ∀ c, ¬ D.Active a₀ c → r c = 0 := fun c hc => by simp [hrdef, hr₀0 c hc]
  have hrpos : ∀ c, D.Active a₀ c → 0 < r c := fun c hc => mul_pos hκ₀ (hr₀ c hc)
  have hlim : ∀ a, D.Active a₀ a →
      Tendsto (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) atTop (𝓝 (r a)) := hlim₀
  obtain ⟨δ, hδ, hTC'⟩ := hTC D hD ν hν a₀ hgr hmass hpred Dm hDm p q hp hpq Λ hΛ hroot r hr0 hlim
  obtain ⟨cp, -, hcp, -, hup, -⟩ := exists_tile_upper D hD ν hν a₀ hgr hmass hpred Λ hΛ
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨δ / 2, by positivity, fun γ hγ x y hfreq K hK ε hε R w => ?_⟩
  set Dp := Dm * p with hDp
  set Dq := Dm * q with hDq
  have hDp1 : 1 ≤ Dp := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hDq1 : 1 ≤ Dq := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set N : ℕ → ℕ := fun m => D.tileMax a₀ m with hNdef
  set g : ℕ → ℕ := fun m => ⌊γ * Λ ^ m⌋₊ with hgdef
  -- the parent occurrences
  set PA : D.Letter → ℕ → Prop := fun A m => D.Active a₀ A ∧ ∃ S, S + g m ≤ Dp * N m ∧
      Dp * N m + g m < S + (D.tile m A).length ∧
      ∀ i < (D.tile m A).length, x.1 (S + i) = (D.tile m A).getD i 0 with hPA
  set PB : D.Letter → ℕ → Prop := fun B m => D.Active a₀ B ∧ ∃ S, S + g m ≤ Dq * N m ∧
      Dq * N m + g m < S + (D.tile m B).length ∧
      ∀ i < (D.tile m B).length, y.1 (S + i) = (D.tile m B).getD i 0 with hPB
  have hfreq' : ∃ᶠ m in atTop, ∃ A B, PA A m ∧ PB B m := by
    refine hfreq.mono fun m ⟨h1, h2⟩ => ?_
    obtain ⟨A, hA, S₁, hS₁⟩ := centre_unpack D hDp1 h1
    obtain ⟨B, hB, S₂, hS₂⟩ := centre_unpack D hDq1 h2
    exact ⟨A, B, ⟨hA, S₁, hS₁⟩, ⟨hB, S₂, hS₂⟩⟩
  obtain ⟨A, hfA⟩ := frequently_exists.mp hfreq'
  obtain ⟨B, hfAB⟩ := frequently_exists.mp hfA
  obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hfAB
  have hA : D.Active a₀ A := (hψP 0).1.1
  have hB : D.Active a₀ B := (hψP 0).2.1
  choose S₁ hS₁g hS₁L hS₁x using fun n => (hψP n).1.2
  choose S₂ hS₂g hS₂L hS₂y using fun n => (hψP n).2.2
  -- normalized parent origins
  set u₁ : ℕ → ℝ := fun n => (((Dp * N (ψ n) : ℕ) : ℝ) - S₁ n) / Λ ^ ψ n with hu₁def
  set u₂ : ℕ → ℝ := fun n => (((Dq * N (ψ n) : ℕ) : ℝ) - S₂ n) / Λ ^ ψ n with hu₂def
  have hu₁b : ∀ n, u₁ n ∈ Set.Icc (0 : ℝ) cp := by
    intro n
    have h1 := hS₁g n
    have h2 := hS₁L n
    have h3 := hup (ψ n) A hA
    have hpos := pow_pos hΛ0 (ψ n)
    have e1 : (S₁ n : ℝ) ≤ ((Dp * N (ψ n) : ℕ) : ℝ) := by exact_mod_cast (by omega : S₁ n ≤ _)
    have e2 : ((Dp * N (ψ n) : ℕ) : ℝ) - S₁ n ≤ (D.tile (ψ n) A).length := by
      have : Dp * N (ψ n) ≤ S₁ n + (D.tile (ψ n) A).length := by omega
      have : ((Dp * N (ψ n) : ℕ) : ℝ) ≤ (S₁ n : ℝ) + (D.tile (ψ n) A).length := by
        exact_mod_cast this
      linarith
    refine ⟨div_nonneg (by linarith) hpos.le, ?_⟩
    rw [hu₁def, div_le_iff₀ hpos]
    linarith
  have hu₂b : ∀ n, u₂ n ∈ Set.Icc (0 : ℝ) cp := by
    intro n
    have h1 := hS₂g n
    have h2 := hS₂L n
    have h3 := hup (ψ n) B hB
    have hpos := pow_pos hΛ0 (ψ n)
    have e1 : (S₂ n : ℝ) ≤ ((Dq * N (ψ n) : ℕ) : ℝ) := by exact_mod_cast (by omega : S₂ n ≤ _)
    have e2 : ((Dq * N (ψ n) : ℕ) : ℝ) - S₂ n ≤ (D.tile (ψ n) B).length := by
      have : Dq * N (ψ n) ≤ S₂ n + (D.tile (ψ n) B).length := by omega
      have : ((Dq * N (ψ n) : ℕ) : ℝ) ≤ (S₂ n : ℝ) + (D.tile (ψ n) B).length := by
        exact_mod_cast this
      linarith
    refine ⟨div_nonneg (by linarith) hpos.le, ?_⟩
    rw [hu₂def, div_le_iff₀ hpos]
    linarith
  have hbox : Bornology.IsBounded (Set.Icc (0 : ℝ) cp ×ˢ Set.Icc (0 : ℝ) cp) :=
    (Metric.isBounded_Icc _ _).prod (Metric.isBounded_Icc _ _)
  obtain ⟨⟨b₁, b₂⟩, -, φ₁, hφ₁, hconv⟩ := tendsto_subseq_of_bounded hbox
    (x := fun n => (u₁ n, u₂ n)) fun n => ⟨hu₁b n, hu₂b n⟩
  have hu₁t : Tendsto (fun n => u₁ (φ₁ n)) atTop (𝓝 b₁) := (continuous_fst.tendsto _).comp hconv
  have hu₂t : Tendsto (fun n => u₂ (φ₁ n)) atTop (𝓝 b₂) := (continuous_snd.tendsto _).comp hconv
  set mseq : ℕ → ℕ := fun n => ψ (φ₁ n) with hmseqdef
  have hmseq : StrictMono mseq := hψ.comp hφ₁
  have hmt : Tendsto mseq atTop atTop := hmseq.tendsto_atTop
  -- the margins `g_m/Λ^m → γ`
  have hgt : Tendsto (fun m : ℕ => (g m : ℝ) / Λ ^ m) atTop (𝓝 γ) := by
    have hlam : Tendsto (fun m : ℕ => Λ ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hΛ1
    have h1 : Tendsto (fun m : ℕ => γ - 1 / Λ ^ m) atTop (𝓝 (γ - 0)) := by
      refine tendsto_const_nhds.sub ?_
      simp only [one_div]
      exact hlam.inv_tendsto_atTop
    rw [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun m => ?_)
      (fun m => ?_)
    · have hpos := pow_pos hΛ0 m
      have := Nat.lt_floor_add_one (γ * Λ ^ m)
      simp only [hgdef]
      rw [show γ - 1 / Λ ^ m = (γ * Λ ^ m - 1) / Λ ^ m by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · have hpos := pow_pos hΛ0 m
      have := Nat.floor_le (by positivity : 0 ≤ γ * Λ ^ m)
      simp only [hgdef]
      rw [div_le_iff₀ hpos]
      linarith
  have hgm : Tendsto (fun n => (g (mseq n) : ℝ) / Λ ^ mseq n) atTop (𝓝 γ) := hgt.comp hmt
  have hLA : Tendsto (fun n => ((D.tile (mseq n) A).length : ℝ) / Λ ^ mseq n) atTop
      (𝓝 (r A)) := (hlim A hA).comp hmt
  have hLB : Tendsto (fun n => ((D.tile (mseq n) B).length : ℝ) / Λ ^ mseq n) atTop
      (𝓝 (r B)) := (hlim B hB).comp hmt
  have hb₁γ : γ ≤ b₁ := by
    refine le_of_tendsto_of_tendsto' hgm hu₁t fun n => ?_
    have hpos := pow_pos hΛ0 (mseq n)
    have h1 := hS₁g (φ₁ n)
    simp only [hu₁def]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have : (S₁ (φ₁ n) : ℝ) + ((g (ψ (φ₁ n)) : ℕ) : ℝ) ≤ ((Dp * N (ψ (φ₁ n)) : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hb₂γ : γ ≤ b₂ := by
    refine le_of_tendsto_of_tendsto' hgm hu₂t fun n => ?_
    have hpos := pow_pos hΛ0 (mseq n)
    have h1 := hS₂g (φ₁ n)
    simp only [hu₂def]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have : (S₂ (φ₁ n) : ℝ) + ((g (ψ (φ₁ n)) : ℕ) : ℝ) ≤ ((Dq * N (ψ (φ₁ n)) : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hb₁r : b₁ ≤ r A - γ := by
    refine le_of_tendsto_of_tendsto' hu₁t (hLA.sub hgm) fun n => ?_
    have hpos := pow_pos hΛ0 (mseq n)
    have h1 := hS₁L (φ₁ n)
    simp only [hu₁def]
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have : ((Dp * N (ψ (φ₁ n)) : ℕ) : ℝ) + g (ψ (φ₁ n)) ≤
        (S₁ (φ₁ n) : ℝ) + (D.tile (ψ (φ₁ n)) A).length := by exact_mod_cast h1.le
    linarith
  have hb₂r : b₂ ≤ r B - γ := by
    refine le_of_tendsto_of_tendsto' hu₂t (hLB.sub hgm) fun n => ?_
    have hpos := pow_pos hΛ0 (mseq n)
    have h1 := hS₂L (φ₁ n)
    simp only [hu₂def]
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have : ((Dq * N (ψ (φ₁ n)) : ℕ) : ℝ) + g (ψ (φ₁ n)) ≤
        (S₂ (φ₁ n) : ℝ) + (D.tile (ψ (φ₁ n)) B).length := by exact_mod_cast h1.le
    linarith
  -- the interval `J = (0, γ/(2Dq))`
  have hDpq : (Dm * p : ℝ) ≤ Dm * q := by
    have : (p : ℝ) ≤ q := by exact_mod_cast hpq.le
    have : (1 : ℝ) ≤ Dm := by exact_mod_cast hDm
    nlinarith
  have hDq0 : (0 : ℝ) < Dm * q := by
    have : (1 : ℝ) ≤ Dm := by exact_mod_cast hDm
    have : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    nlinarith
  have hDp0 : (0 : ℝ) < Dm * p := by
    have : (1 : ℝ) ≤ Dm := by exact_mod_cast hDm
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  set j₁ : ℝ := γ / (2 * (Dm * q)) with hj₁
  have hj₁0 : 0 < j₁ := by positivity
  have hqj : (Dm * q : ℝ) * j₁ = γ / 2 := by
    rw [hj₁, mul_div_assoc', div_eq_iff (by positivity)]
    ring
  have hX₁ : ∀ t ∈ Set.Ioo 0 j₁, 0 < (Dm * p : ℝ) * t + b₁ ∧ (Dm * p : ℝ) * t + b₁ < r A := by
    intro t ht
    have h1 : (Dm * p : ℝ) * t ≤ (Dm * q : ℝ) * t := mul_le_mul_of_nonneg_right hDpq ht.1.le
    have h2 : (Dm * q : ℝ) * t < (Dm * q : ℝ) * j₁ := mul_lt_mul_of_pos_left ht.2 hDq0
    constructor <;> nlinarith [ht.1]
  have hX₂ : ∀ t ∈ Set.Ioo 0 j₁, 0 < (Dm * q : ℝ) * t + b₂ ∧ (Dm * q : ℝ) * t + b₂ < r B := by
    intro t ht
    have h2 : (Dm * q : ℝ) * t < (Dm * q : ℝ) * j₁ := mul_lt_mul_of_pos_left ht.2 hDq0
    constructor <;> nlinarith [ht.1]
  obtain ⟨φ₂, hφ₂, hconf⟩ := hTC' A B hA hB b₁ b₂ 0 j₁ hj₁0 hX₁ hX₂ mseq hmseq
  obtain ⟨k, t, i₁, i₂, β₁, β₂, hβ₁, hβ₂, hlet, hJt, hcell, hloc, hsep⟩ :=
    hconf (K + 1) (by omega) (ε * δ / 8) (by positivity) R
  -- the final sequence of levels
  set ι : ℕ → ℕ := fun n => φ₁ (φ₂ n) with hιdef
  set Mn : ℕ → ℕ := fun n => ψ (ι n) with hMndef
  have hMt : Tendsto Mn atTop atTop := hmt.comp hφ₂.tendsto_atTop
  have hsub : Tendsto (fun n => Mn n - k) atTop atTop := (tendsto_sub_atTop_nat k).comp hMt
  set lam : ℕ → ℝ := fun n => Λ ^ (Mn n - k) with hlamdef
  have hlamt : Tendsto lam atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hΛ1).comp hsub
  have hlam0 : ∀ n, 0 < lam n := fun n => pow_pos hΛ0 _
  have hu₁f : Tendsto (fun n => (((Dp * N (Mn n) : ℕ) : ℝ) - S₁ (ι n)) / Λ ^ Mn n) atTop
      (𝓝 b₁) := hu₁t.comp hφ₂.tendsto_atTop
  have hu₂f : Tendsto (fun n => (((Dq * N (Mn n) : ℕ) : ℝ) - S₂ (ι n)) / Λ ^ Mn n) atTop
      (𝓝 b₂) := hu₂t.comp hφ₂.tendsto_atTop
  -- tile-length limits of all descendants
  have hLc : ∀ c, D.Reaches a₀ c →
      Tendsto (fun n => ((D.tile (Mn n - k) c).length : ℝ) / lam n) atTop (𝓝 (r c)) := by
    intro c hc
    by_cases hca : D.Active a₀ c
    · exact (hlim c hca).comp hsub
    · have hnc : ¬ D.Reaches c a₀ := fun h => hca ⟨hc, h⟩
      have h1 := dominantDescendantGrowth_of D hD ν inferInstance hν a₀ hgr hmass hpred Λ r₀
        hr₀ hr₀0 heig c hc hnc
      rw [hr0 c hca]
      have h2 : Tendsto (fun m => ((D.tile m c).length : ℝ) / Λ ^ m) atTop (𝓝 0) := by
        simpa [tileLen] using h1
      exact h2.comp hsub
  have hreach : ∀ a, D.Active a₀ a → ∀ c ∈ D.letterIter k a, D.Reaches a₀ c := by
    intro a ha c hc
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      simp only [letterIter, Function.iterate_zero, id_eq, List.mem_singleton] at hc
      rw [hc]; exact ha.1
    · exact D.reaches_trans ha.1 ⟨k, hk0, hc⟩
  have hcs : ∀ a, D.Active a₀ a → ∀ i, Tendsto
      (fun n => (D.childStart (Mn n - k) k a i : ℝ) / lam n) atTop
      (𝓝 (D.rowVal (D.prefixRow k a i) r)) := by
    intro a ha i
    simp only [childStart_cast, rowVal, Finset.sum_div]
    refine tendsto_finsetSum _ fun c _ => ?_
    by_cases hP : D.prefixRow k a i c = 0
    · simp [hP]
    · have hc : c ∈ D.letterIter k a := by
        have : 0 < ((D.letterIter k a).take i).count c := Nat.pos_of_ne_zero hP
        exact List.mem_of_mem_take (List.count_pos_iff.mp this)
      exact ((hLc c (hreach a ha c hc)).const_mul (D.prefixRow k a i c : ℝ)).congr
        fun n => by ring
  -- discretized times and the scale `H`
  set H : ℕ → ℕ := fun n => ⌊δ * lam n⌋₊ with hHdef
  set τ : Fin (K + 1) → ℕ → ℕ := fun j n =>
    ⌊(N (Mn n) : ℝ) + Λ ^ Mn n * t j - δ * Λ ^ (Mn n - k) / 2⌋₊ with hτdef
  have hHt : Tendsto (fun n => (H n : ℝ) / lam n) atTop (𝓝 δ) := by
    have herr := tendsto_floor_err (E := fun n => δ * lam n)
      (Eventually.of_forall fun n => (mul_pos hδ (hlam0 n)).le) hlamt
    have h1 : Tendsto (fun n => δ - (δ * lam n - ⌊δ * lam n⌋₊) / lam n) atTop (𝓝 (δ - 0)) :=
      tendsto_const_nhds.sub herr
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    have := hlam0 n
    simp only [hHdef]
    field_simp
    ring
  have hDpR : ((Dp : ℕ) : ℝ) = (Dm : ℝ) * p := by rw [hDp]; push_cast; ring
  have hDqR : ((Dq : ℕ) : ℝ) = (Dm : ℝ) * q := by rw [hDq]; push_cast; ring
  have hk := pow_pos hΛ0 k
  have ht0 : ∀ j, 2 * δ / Λ ^ k ≤ t j := fun j => by linarith [(hJt j).1]
  have htk : ∀ j, δ / 2 ≤ Λ ^ k * t j := by
    intro j
    have h1 := ht0 j
    rw [div_le_iff₀ hk] at h1
    nlinarith
  -- offsets inside the children
  have hoff₁ : ∀ j, Tendsto (fun n => (((Dp * τ j n : ℕ) : ℝ) - S₁ (ι n) -
      D.childStart (Mn n - k) k A (i₁ j)) / lam n) atTop
      (𝓝 (Λ ^ k * ((Dm * p : ℝ) * t j + b₁) - D.rowVal (D.prefixRow k A (i₁ j)) r -
        (Dm * p : ℝ) * δ / 2)) := by
    intro j
    have h1 := offset_tendsto hΛ1 k hMt Dp (htk j) hu₁f (hcs A hA (i₁ j))
    rw [hDpR] at h1
    exact h1
  have hoff₂ : ∀ j, Tendsto (fun n => (((Dq * τ j n : ℕ) : ℝ) - S₂ (ι n) -
      D.childStart (Mn n - k) k B (i₂ j)) / lam n) atTop
      (𝓝 (Λ ^ k * ((Dm * q : ℝ) * t j + b₂) - D.rowVal (D.prefixRow k B (i₂ j)) r -
        (Dm * q : ℝ) * δ / 2)) := by
    intro j
    have h1 := offset_tendsto hΛ1 k hMt Dq (htk j) hu₂f (hcs B hB (i₂ j))
    rw [hDqR] at h1
    exact h1
  -- the margins of the cells
  have hcanc : Λ ^ k * (2 * δ / Λ ^ k) = 2 * δ := by field_simp
  have habs : ∀ j, |(t j - 2 * δ / Λ ^ k) - t j| ≤ 2 * δ / Λ ^ k ∧
      |(t j + 2 * δ / Λ ^ k) - t j| ≤ 2 * δ / Λ ^ k := by
    intro j
    have h0 : (0 : ℝ) ≤ 2 * δ / Λ ^ k := by positivity
    constructor
    · rw [show t j - 2 * δ / Λ ^ k - t j = -(2 * δ / Λ ^ k) by ring, abs_neg, abs_of_nonneg h0]
    · rw [show t j + 2 * δ / Λ ^ k - t j = 2 * δ / Λ ^ k by ring, abs_of_nonneg h0]
  have hmar₁ : ∀ j, 2 * ((Dm * p : ℝ) * δ) ≤
      Λ ^ k * ((Dm * p : ℝ) * t j + b₁) - D.rowVal (D.prefixRow k A (i₁ j)) r ∧
      Λ ^ k * ((Dm * p : ℝ) * t j + b₁) - D.rowVal (D.prefixRow k A (i₁ j)) r +
        2 * ((Dm * p : ℝ) * δ) ≤ r β₁ := by
    intro j
    have hlo := (hcell j _ (habs j).1).1
    have hhi := (hcell j _ (habs j).2).2.1
    have e1 : Λ ^ k * ((Dm * p : ℝ) * (t j - 2 * δ / Λ ^ k) + b₁) =
        Λ ^ k * ((Dm * p : ℝ) * t j + b₁) - 2 * ((Dm * p : ℝ) * δ) := by
      linear_combination (-((Dm : ℝ) * p)) * hcanc
    have e2 : Λ ^ k * ((Dm * p : ℝ) * (t j + 2 * δ / Λ ^ k) + b₁) =
        Λ ^ k * ((Dm * p : ℝ) * t j + b₁) + 2 * ((Dm * p : ℝ) * δ) := by
      linear_combination ((Dm : ℝ) * p) * hcanc
    rw [e1] at hlo
    rw [e2] at hhi
    constructor <;> linarith
  have hmar₂ : ∀ j, 2 * ((Dm * q : ℝ) * δ) ≤
      Λ ^ k * ((Dm * q : ℝ) * t j + b₂) - D.rowVal (D.prefixRow k B (i₂ j)) r ∧
      Λ ^ k * ((Dm * q : ℝ) * t j + b₂) - D.rowVal (D.prefixRow k B (i₂ j)) r +
        2 * ((Dm * q : ℝ) * δ) ≤ r β₂ := by
    intro j
    have hlo := (hcell j _ (habs j).1).2.2.1
    have hhi := (hcell j _ (habs j).2).2.2.2
    have e1 : Λ ^ k * ((Dm * q : ℝ) * (t j - 2 * δ / Λ ^ k) + b₂) =
        Λ ^ k * ((Dm * q : ℝ) * t j + b₂) - 2 * ((Dm * q : ℝ) * δ) := by
      linear_combination (-((Dm : ℝ) * q)) * hcanc
    have e2 : Λ ^ k * ((Dm * q : ℝ) * (t j + 2 * δ / Λ ^ k) + b₂) =
        Λ ^ k * ((Dm * q : ℝ) * t j + b₂) + 2 * ((Dm * q : ℝ) * δ) := by
      linear_combination ((Dm : ℝ) * q) * hcanc
    rw [e1] at hlo
    rw [e2] at hhi
    constructor <;> linarith
  -- eventual positions inside the children
  have hwt : Tendsto (fun n => (w : ℝ) / lam n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlamt
  have hev1 : ∀ j, ∀ᶠ n in atTop,
      0 < ((Dp * τ j n : ℕ) : ℝ) - S₁ (ι n) - D.childStart (Mn n - k) k A (i₁ j) ∧
      ((Dp * τ j n : ℕ) : ℝ) - S₁ (ι n) - D.childStart (Mn n - k) k A (i₁ j) +
        Dp * H n + w < (D.tile (Mn n - k) β₁).length := by
    intro j
    have hX : 0 < (Dm * p : ℝ) * δ := mul_pos hDp0 hδ
    have hpos : 0 < Λ ^ k * ((Dm * p : ℝ) * t j + b₁) - D.rowVal (D.prefixRow k A (i₁ j)) r -
        (Dm * p : ℝ) * δ / 2 := by
      have := (hmar₁ j).1
      linarith
    have hsum := ((hoff₁ j).add (hHt.const_mul (Dp : ℝ))).add hwt
    have hlt : Λ ^ k * ((Dm * p : ℝ) * t j + b₁) - D.rowVal (D.prefixRow k A (i₁ j)) r -
        (Dm * p : ℝ) * δ / 2 + (Dp : ℝ) * δ + 0 < r β₁ := by
      have := (hmar₁ j).2
      rw [hDpR]
      linarith
    filter_upwards [(hoff₁ j).eventually (lt_mem_nhds hpos),
      hsum.eventually_lt (hLc β₁ hβ₁.1) hlt] with n h1 h2
    have hl := hlam0 n
    refine ⟨(div_pos_iff_of_pos_right hl).mp h1, ?_⟩
    have e : (((Dp * τ j n : ℕ) : ℝ) - S₁ (ι n) - D.childStart (Mn n - k) k A (i₁ j)) / lam n +
        (Dp : ℝ) * ((H n : ℝ) / lam n) + (w : ℝ) / lam n =
        (((Dp * τ j n : ℕ) : ℝ) - S₁ (ι n) - D.childStart (Mn n - k) k A (i₁ j) +
          Dp * H n + w) / lam n := by
      field_simp
    rw [e] at h2
    exact (div_lt_div_iff_of_pos_right hl).mp h2
  have hev2 : ∀ j, ∀ᶠ n in atTop,
      0 < ((Dq * τ j n : ℕ) : ℝ) - S₂ (ι n) - D.childStart (Mn n - k) k B (i₂ j) ∧
      ((Dq * τ j n : ℕ) : ℝ) - S₂ (ι n) - D.childStart (Mn n - k) k B (i₂ j) +
        Dq * H n + w < (D.tile (Mn n - k) β₂).length := by
    intro j
    have hX : 0 < (Dm * q : ℝ) * δ := mul_pos hDq0 hδ
    have hpos : 0 < Λ ^ k * ((Dm * q : ℝ) * t j + b₂) - D.rowVal (D.prefixRow k B (i₂ j)) r -
        (Dm * q : ℝ) * δ / 2 := by
      have := (hmar₂ j).1
      linarith
    have hsum := ((hoff₂ j).add (hHt.const_mul (Dq : ℝ))).add hwt
    have hlt : Λ ^ k * ((Dm * q : ℝ) * t j + b₂) - D.rowVal (D.prefixRow k B (i₂ j)) r -
        (Dm * q : ℝ) * δ / 2 + (Dq : ℝ) * δ + 0 < r β₂ := by
      have := (hmar₂ j).2
      rw [hDqR]
      linarith
    filter_upwards [(hoff₂ j).eventually (lt_mem_nhds hpos),
      hsum.eventually_lt (hLc β₂ hβ₂.1) hlt] with n h1 h2
    have hl := hlam0 n
    refine ⟨(div_pos_iff_of_pos_right hl).mp h1, ?_⟩
    have e : (((Dq * τ j n : ℕ) : ℝ) - S₂ (ι n) - D.childStart (Mn n - k) k B (i₂ j)) / lam n +
        (Dq : ℝ) * ((H n : ℝ) / lam n) + (w : ℝ) / lam n =
        (((Dq * τ j n : ℕ) : ℝ) - S₂ (ι n) - D.childStart (Mn n - k) k B (i₂ j) +
          Dq * H n + w) / lam n := by
      field_simp
    rw [e] at h2
    exact (div_lt_div_iff_of_pos_right hl).mp h2
  -- the spread of the second reference positions
  have hev3 : ∀ i j, ∀ᶠ n in atTop,
      (((Dq * τ j n : ℕ) : ℝ) - S₂ (ι n) - D.childStart (Mn n - k) k B (i₂ j)) -
      (((Dq * τ i n : ℕ) : ℝ) - S₂ (ι n) - D.childStart (Mn n - k) k B (i₂ i)) ≤
        ε * δ / 4 * lam n := by
    intro i j
    have hdiff := (hoff₂ j).sub (hoff₂ i)
    have hle : (Λ ^ k * ((Dm * q : ℝ) * t j + b₂) - D.rowVal (D.prefixRow k B (i₂ j)) r -
        (Dm * q : ℝ) * δ / 2) - (Λ ^ k * ((Dm * q : ℝ) * t i + b₂) -
        D.rowVal (D.prefixRow k B (i₂ i)) r - (Dm * q : ℝ) * δ / 2) < ε * δ / 4 := by
      have h1 := (hloc j i).2
      have h2 := le_abs_self ((Λ ^ k * ((Dm * q : ℝ) * t j + b₂) -
        D.rowVal (D.prefixRow k B (i₂ j)) r) - (Λ ^ k * ((Dm * q : ℝ) * t i + b₂) -
        D.rowVal (D.prefixRow k B (i₂ i)) r))
      have : 0 < ε * δ := by positivity
      linarith
    filter_upwards [hdiff.eventually (gt_mem_nhds hle)] with n hn
    rw [← sub_div, div_lt_iff₀ (hlam0 n)] at hn
    linarith
  have hev4 : ∀ᶠ n in atTop, δ / 2 * lam n ≤ H n := by
    filter_upwards [hHt.eventually (lt_mem_nhds (by linarith : δ / 2 < δ))] with n hn
    rw [lt_div_iff₀ (hlam0 n)] at hn
    linarith
  -- the windows lie in `[0, A H)`
  set nA : ℝ := ((Finset.univ.filter (D.Active a₀)).card : ℝ) with hnA
  have hNb : ∀ m, (N m : ℝ) ≤ nA * cp * Λ ^ m := by
    intro m
    simp only [hNdef, tileMax]
    push_cast
    calc ∑ c ∈ Finset.univ.filter (D.Active a₀), ((D.tile m c).length : ℝ)
        ≤ ∑ _c ∈ Finset.univ.filter (D.Active a₀), cp * Λ ^ m :=
          Finset.sum_le_sum fun c hc => hup m c (Finset.mem_filter.mp hc).2
      _ = nA * cp * Λ ^ m := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  set Aconst : ℕ := ⌈2 * (nA * cp + j₁) * Λ ^ k / δ⌉₊ + 1 with hAdef
  have hev5 : ∀ j, ∀ᶠ n in atTop, τ j n + H n ≤ Aconst * H n := by
    intro j
    filter_upwards [hev4, hMt.eventually_ge_atTop k] with n hn hkn
    have hl := hlam0 n
    have hpow : Λ ^ Mn n = Λ ^ k * lam n := by
      simp only [hlamdef]; rw [← pow_add]; congr 1; omega
    have htj : t j ≤ j₁ := by linarith [(hJt j).2, ht0 j, (by positivity : (0 : ℝ) ≤ 2 * δ / Λ ^ k)]
    have ht0' : 0 ≤ t j := le_trans (by positivity) (ht0 j)
    have hτle : (τ j n : ℝ) ≤ N (Mn n) + Λ ^ Mn n * t j := by
      have h1 : (τ j n : ℝ) ≤ ⌊(N (Mn n) : ℝ) + Λ ^ Mn n * t j⌋₊ := by
        exact_mod_cast Nat.floor_le_floor (by
          have : 0 ≤ δ * Λ ^ (Mn n - k) / 2 := by positivity
          linarith)
      exact h1.trans (Nat.floor_le (by positivity))
    have h2 : (N (Mn n) : ℝ) + Λ ^ Mn n * t j ≤ (nA * cp + j₁) * Λ ^ k * lam n := by
      have h4 := hNb (Mn n)
      rw [hpow] at h4 ⊢
      have h5 : Λ ^ k * lam n * t j ≤ Λ ^ k * lam n * j₁ :=
        mul_le_mul_of_nonneg_left htj (mul_pos hk hl).le
      have e : (nA * cp + j₁) * Λ ^ k * lam n = nA * cp * (Λ ^ k * lam n) + Λ ^ k * lam n * j₁ := by
        ring
      rw [e]
      linarith
    have hA1 : 2 * (nA * cp + j₁) * Λ ^ k / δ ≤ (Aconst : ℝ) - 1 := by
      rw [hAdef]; push_cast; linarith [Nat.le_ceil (2 * (nA * cp + j₁) * Λ ^ k / δ)]
    have hlH : lam n ≤ 2 * H n / δ := by rw [le_div_iff₀ hδ]; linarith
    have h3 : (nA * cp + j₁) * Λ ^ k * lam n ≤ ((Aconst : ℝ) - 1) * H n := by
      have hc0 : 0 ≤ (nA * cp + j₁) * Λ ^ k :=
        mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hcp.le) hj₁0.le) hk.le
      calc (nA * cp + j₁) * Λ ^ k * lam n ≤ (nA * cp + j₁) * Λ ^ k * (2 * H n / δ) :=
            mul_le_mul_of_nonneg_left hlH hc0
        _ = 2 * (nA * cp + j₁) * Λ ^ k / δ * H n := by ring
        _ ≤ ((Aconst : ℝ) - 1) * H n := mul_le_mul_of_nonneg_right hA1 (Nat.cast_nonneg _)
    have e : ((Aconst : ℝ) - 1) * H n = Aconst * H n - H n := by ring
    have : (τ j n : ℝ) + H n ≤ Aconst * H n := by linarith
    exact_mod_cast this
  -- choose a level
  refine ⟨Aconst, fun H₀ => ?_⟩
  have hev6 : ∀ᶠ n in atTop, (H₀ : ℝ) ≤ δ / 2 * lam n := by
    filter_upwards [hlamt.eventually_ge_atTop (2 * H₀ / δ)] with n hn
    rw [div_le_iff₀ hδ] at hn
    linarith
  have hall := (hMt.eventually_ge_atTop k).and ((eventually_all.mpr hev1).and
    ((eventually_all.mpr hev2).and ((eventually_all.mpr fun i => eventually_all.mpr (hev3 i)).and
      (hev4.and (hev6.and ((eventually_all.mpr hev5).and hsep))))))
  obtain ⟨n, hkn, h1, h2, h3, h4, h6, h5, h7⟩ := hall.exists
  set l := Mn n - k with hldef
  have hlk : l + k = Mn n := by omega
  set cs₁ : Fin (K + 1) → ℕ := fun j => D.childStart l k A (i₁ j) with hcs₁
  set cs₂ : Fin (K + 1) → ℕ := fun j => D.childStart l k B (i₂ j) with hcs₂
  have hle₁ : ∀ j, S₁ (ι n) + cs₁ j ≤ Dp * τ j n := by
    intro j
    have hlt := (h1 j).1
    have : ((S₁ (ι n) : ℕ) : ℝ) + (cs₁ j : ℝ) < ((Dp * τ j n : ℕ) : ℝ) := by linarith
    exact_mod_cast this.le
  have hle₂ : ∀ j, S₂ (ι n) + cs₂ j ≤ Dq * τ j n := by
    intro j
    have hlt := (h2 j).1
    have : ((S₂ (ι n) : ℕ) : ℝ) + (cs₂ j : ℝ) < ((Dq * τ j n : ℕ) : ℝ) := by linarith
    exact_mod_cast this.le
  set o₁ : Fin (K + 1) → ℕ := fun j => Dp * τ j n - (S₁ (ι n) + cs₁ j) with ho₁
  set o₂ : Fin (K + 1) → ℕ := fun j => Dq * τ j n - (S₂ (ι n) + cs₂ j) with ho₂
  have ho₁e : ∀ j, o₁ j + (S₁ (ι n) + cs₁ j) = Dp * τ j n := fun j => by
    simp only [ho₁]; have := hle₁ j; omega
  have ho₂e : ∀ j, o₂ j + (S₂ (ι n) + cs₂ j) = Dq * τ j n := fun j => by
    simp only [ho₂]; have := hle₂ j; omega
  have ho₁R : ∀ j, (o₁ j : ℝ) = ((Dp * τ j n : ℕ) : ℝ) - S₁ (ι n) - cs₁ j := fun j => by
    have := congrArg (fun z : ℕ => (z : ℝ)) (ho₁e j)
    push_cast at this ⊢
    linarith
  have ho₂R : ∀ j, (o₂ j : ℝ) = ((Dq * τ j n : ℕ) : ℝ) - S₂ (ι n) - cs₂ j := fun j => by
    have := congrArg (fun z : ℕ => (z : ℝ)) (ho₂e j)
    push_cast at this ⊢
    linarith
  have hfit₁ : ∀ j, o₁ j + Dp * H n + w < (D.tile l β₁).length := by
    intro j
    have := (h1 j).2
    rw [← ho₁R j] at this
    exact_mod_cast this
  have hfit₂ : ∀ j, o₂ j + Dq * H n + w < (D.tile l β₂).length := by
    intro j
    have := (h2 j).2
    rw [← ho₂R j] at this
    exact_mod_cast this
  -- identical child words
  have hx : ∀ j, ∀ o < (D.tile l β₁).length,
      x.1 (S₁ (ι n) + cs₁ j + o) = (D.tile l β₁).getD o 0 := by
    intro j o ho
    obtain ⟨hc1, hc2⟩ := D.child_tile l k A (i₁ j) β₁ (hlet j).1
    rw [hlk] at hc1 hc2
    have hc1' : cs₁ j + (D.tile l β₁).length ≤ (D.tile (ψ (ι n)) A).length := hc1
    rw [add_assoc, hS₁x (ι n) _ (by omega)]
    exact hc2 o ho
  have hy : ∀ j, ∀ o < (D.tile l β₂).length,
      y.1 (S₂ (ι n) + cs₂ j + o) = (D.tile l β₂).getD o 0 := by
    intro j o ho
    obtain ⟨hc1, hc2⟩ := D.child_tile l k B (i₂ j) β₂ (hlet j).2
    rw [hlk] at hc1 hc2
    have hc1' : cs₂ j + (D.tile l β₂).length ≤ (D.tile (ψ (ι n)) B).length := hc1
    rw [add_assoc, hS₂y (ι n) _ (by omega)]
    exact hc2 o ho
  refine ⟨H n, l, S₁ (ι n) + cs₁ 0, S₂ (ι n) + cs₂ 0, β₁, β₂, fun j => τ j.castSucc n,
    fun j => S₁ (ι n) + cs₁ 0 + o₁ j.castSucc, fun j => S₂ (ι n) + cs₂ 0 + o₂ j.castSucc,
    ?_, hβ₁, hβ₂, ?_, fun j => h5 j.castSucc, ?_, ?_, ?_, fun i hi => hx 0 i hi,
    fun i hi => hy 0 i hi, fun j => ⟨Nat.le_add_right _ _, ?_⟩, fun j => ⟨Nat.le_add_right _ _, ?_⟩⟩
  · have : (H₀ : ℝ) ≤ H n := h6.trans h4
    exact_mod_cast this
  · exact h4
  · intro j m' hm' i hi
    have hDpn : Dp * m' + i < Dp * H n + w := by
      have : Dp * m' + Dp ≤ Dp * H n := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hm'
      omega
    have hDqn : Dq * m' + i < Dq * H n + w := by
      have : Dq * m' + Dq ≤ Dq * H n := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hm'
      omega
    constructor
    · have ho : o₁ j.castSucc + Dp * m' + i < (D.tile l β₁).length := by
        have := hfit₁ j.castSucc; omega
      have e1 : Dp * (τ j.castSucc n + m') + i =
          S₁ (ι n) + cs₁ j.castSucc + (o₁ j.castSucc + Dp * m' + i) := by
        have := ho₁e j.castSucc
        rw [Nat.mul_add]
        omega
      have e2 : Dp * m' + (S₁ (ι n) + cs₁ 0 + o₁ j.castSucc) + i =
          S₁ (ι n) + cs₁ 0 + (o₁ j.castSucc + Dp * m' + i) := by omega
      rw [e1, e2, hx _ _ ho, hx _ _ ho]
    · have ho : o₂ j.castSucc + Dq * m' + i < (D.tile l β₂).length := by
        have := hfit₂ j.castSucc; omega
      have e1 : Dq * (τ j.castSucc n + m') + i =
          S₂ (ι n) + cs₂ j.castSucc + (o₂ j.castSucc + Dq * m' + i) := by
        have := ho₂e j.castSucc
        rw [Nat.mul_add]
        omega
      have e2 : Dq * m' + (S₂ (ι n) + cs₂ 0 + o₂ j.castSucc) + i =
          S₂ (ι n) + cs₂ 0 + (o₂ j.castSucc + Dq * m' + i) := by omega
      rw [e1, e2, hy _ _ ho, hy _ _ ho]
  · -- separation
    intro i j hij
    have hs := h7 i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective _ h))
    have hsumid : ∑ c, (((q : ℝ) * D.prefixRow k A (i₁ j.castSucc) c -
        p * D.prefixRow k B (i₂ j.castSucc) c) - ((q : ℝ) * D.prefixRow k A (i₁ i.castSucc) c -
        p * D.prefixRow k B (i₂ i.castSucc) c)) * ((D.tile (Mn n - k) c).length : ℝ) =
        q * (cs₁ j.castSucc : ℝ) - p * cs₂ j.castSucc -
          (q * (cs₁ i.castSucc : ℝ) - p * cs₂ i.castSucc) := by
      simp only [hcs₁, hcs₂, childStart_cast, rowVal, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hsumid] at hs
    have key : (((q : ℤ) * (((S₁ (ι n) + cs₁ 0 + o₁ j.castSucc : ℕ) : ℤ) -
        ((S₁ (ι n) + cs₁ 0 + o₁ i.castSucc : ℕ) : ℤ)) - (p : ℤ) *
        (((S₂ (ι n) + cs₂ 0 + o₂ j.castSucc : ℕ) : ℤ) -
        ((S₂ (ι n) + cs₂ 0 + o₂ i.castSucc : ℕ) : ℤ)) : ℤ) : ℝ) =
        -(q * (cs₁ j.castSucc : ℝ) - p * cs₂ j.castSucc -
          (q * (cs₁ i.castSucc : ℝ) - p * cs₂ i.castSucc)) := by
      push_cast
      rw [ho₁R, ho₁R, ho₂R, ho₂R]
      push_cast
      rw [hDp, hDq]
      push_cast
      ring
    have : ((R : ℤ) : ℝ) < ((|(q : ℤ) * (((S₁ (ι n) + cs₁ 0 + o₁ j.castSucc : ℕ) : ℤ) -
        ((S₁ (ι n) + cs₁ 0 + o₁ i.castSucc : ℕ) : ℤ)) - (p : ℤ) *
        (((S₂ (ι n) + cs₂ 0 + o₂ j.castSucc : ℕ) : ℤ) -
        ((S₂ (ι n) + cs₂ 0 + o₂ i.castSucc : ℕ) : ℤ))| : ℤ) : ℝ) := by
      rw [Int.cast_abs, key, abs_neg]
      exact_mod_cast hs
    exact_mod_cast this
  · -- spread
    intro i j
    have hs := h3 i.castSucc j.castSucc
    rw [← ho₂R, ← ho₂R] at hs
    have hεH : ε * δ / 4 * lam n ≤ ε * H n := by
      have : δ / 4 * lam n ≤ H n := by nlinarith [hlam0 n]
      nlinarith
    push_cast
    linarith
  · have := hfit₁ j.castSucc
    beta_reduce
    omega
  · have := hfit₂ j.castSucc
    beta_reduce
    omega

end

end GelfondSarnak.Morphic
