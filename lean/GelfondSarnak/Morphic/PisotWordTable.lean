import GelfondSarnak.Morphic.PisotOrbitTable
import GelfondSarnak.Morphic.TileCovering

/-!
# The orbit table of `d:pisot-pair` on the word itself

Paper, Appendix E, proof of Theorem `d:pisot-pair`: "Every sampled finite segment of an
arbitrary `x_N, y_N ∈ X` occurs in `w`, so choose `b_1, b_2` realizing both cylinder samples"
and "Scaling, shifting origins, and uniform cylinder approximation give this bound for all
continuous functions, uniformly in `x, y`."

The machine part `PisotOrbitTable` is reduced to its form on the morphic word at integer
positions, `PisotWordTable`: cylinder readouts `Φ(w_{b₁+Dpn}, …, w_{b₁+Dpn+H₁−1})` and
`Ψ(w_{b₂+Dqn}, …)`, uniformly in the shifts `b₁, b₂ ≥ 0`. This is the form in which the
machines of Appendix C read the word. Proved here: every continuous function on the orbit
closure is a uniform limit of cylinder readouts bounded by its sup norm
(`exists_cylinder_approx`), every prefix of a point of the orbit closure occurs in the word
(`exists_prefix_occurrence`), and the estimates of `PisotOrbitTable` survive both replacements
(`pisotOrbitTable_of_word`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology ComplexConjugate

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (P : MorphicPresentation)

/-- Every prefix of a point of the orbit closure occurs in the word. -/
theorem exists_prefix_occurrence (x : P.OrbitClosure) (L : ℕ) :
    ∃ b : ℕ, ∀ i < L, x.1 i = P.word (b + i) := by
  obtain ⟨N, -, n, hseg⟩ := P.exists_segment_infix x.1 x.2 L 0
  have hlen : n + L ≤ (P.outWord N).length ∨ L = 0 := by
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · exact Or.inr h0
    · left
      have := congrArg List.length hseg
      simp only [seg_length, List.length_take, List.length_drop] at this
      omega
  refine ⟨n, fun i hi => ?_⟩
  rcases hlen with hlen | h0
  · have h1 : (((P.outWord N).drop n).take L).getD i 0 = (seg x.1 L).getD i 0 := by
      rw [hseg]
    rw [seg_getD hi] at h1
    rw [← h1, P.word_eq_getD (k := N) (by omega)]
    simp [List.getD_eq_getElem?_getD, hi, List.getElem?_drop]
  · omega

/-- Paper, proof of `d:pisot-pair` ("uniform cylinder approximation"): a continuous function
on the orbit closure is uniformly approximated by readouts of finite prefixes, bounded by its
sup norm. -/
theorem exists_cylinder_approx (F : C(P.OrbitClosure, ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ (H : ℕ) (Φ : (Fin H → ℂ) → ℂ), (∀ u, ‖Φ u‖ ≤ ‖F‖) ∧
      ∀ x : P.OrbitClosure, ‖F x - Φ (fun j => x.1 j)‖ ≤ η := by
  classical
  let Φ : (H : ℕ) → (Fin H → ℂ) → ℂ := fun H u =>
    if h : ∃ y : P.OrbitClosure, (fun j : Fin H => y.1 j) = u then F h.choose else 0
  have hΦb : ∀ H u, ‖Φ H u‖ ≤ ‖F‖ := by
    intro H u
    simp only [Φ]
    split_ifs with h
    · exact F.norm_coe_le_norm _
    · simp
  by_contra hcon
  push Not at hcon
  have hbad : ∀ H, ∃ x : P.OrbitClosure, η < ‖F x - Φ H (fun j => x.1 j)‖ :=
    fun H => hcon H (Φ H) (hΦb H)
  choose xs hxs using hbad
  have hex : ∀ H, ∃ y : P.OrbitClosure,
      (fun j : Fin H => y.1 j) = (fun j : Fin H => (xs H).1 j) := fun H => ⟨xs H, rfl⟩
  set ys : ℕ → P.OrbitClosure := fun H => (hex H).choose with hysdef
  have hys : ∀ H, Φ H (fun j => (xs H).1 j) = F (ys H) := fun H => by
    simp only [Φ, hex H, ↓reduceDIte]
    rfl
  have hagree : ∀ H, ∀ j < H, (ys H).1 j = (xs H).1 j := fun H j hj =>
    congrFun (hex H).choose_spec ⟨j, hj⟩
  obtain ⟨x, -, φ, hφ, hx⟩ := isCompact_univ.tendsto_subseq (x := xs) (fun _ => Set.mem_univ _)
  obtain ⟨y, -, ψ, hψ, hy⟩ :=
    isCompact_univ.tendsto_subseq (x := ys ∘ φ) (fun _ => Set.mem_univ _)
  have hcoord : ∀ j : ℕ, Continuous fun z : P.OrbitClosure => z.1 j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  have hxψ : Tendsto (fun k => xs (φ (ψ k))) atTop (𝓝 x) := hx.comp hψ.tendsto_atTop
  have hxy : x = y := by
    apply Subtype.ext
    funext j
    have h1 : Tendsto (fun k => (xs (φ (ψ k))).1 j) atTop (𝓝 (x.1 j)) :=
      ((hcoord j).tendsto x).comp hxψ
    have h2 : Tendsto (fun k => (ys (φ (ψ k))).1 j) atTop (𝓝 (y.1 j)) :=
      ((hcoord j).tendsto y).comp hy
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [eventually_gt_atTop j] with k hk
    exact (hagree _ j (lt_of_lt_of_le hk ((hφ.comp hψ).id_le k))).symm
  have hF1 : Tendsto (fun k => F (xs (φ (ψ k))) - F (ys (φ (ψ k)))) atTop (𝓝 (F x - F y)) :=
    ((F.continuous.tendsto x).comp hxψ).sub ((F.continuous.tendsto y).comp hy)
  rw [hxy, sub_self] at hF1
  have hev := hF1.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < η by simpa using hη))
  obtain ⟨k, hk⟩ := hev.exists
  have h := hxs (φ (ψ k))
  rw [hys] at h
  exact absurd hk (not_lt.mpr h.le)

end MorphicPresentation

/-- Statement, proved as `pisotWordTable_of` in `Morphic/PisotDigits.lean` (Appendix E, proof
of Theorem `d:pisot-pair`, its machine part on the word, with the samples realized by shifts
`b₁, b₂ ≥ 0`). `PisotOrbitTable` for cylinder readouts of the morphic word at integer
positions: for primes `p₀ < q < p`, readouts `Φ, Ψ` of `H₁, H₂` consecutive letters with
`|Φ| ≤ B` and `δ > 0` there are a finite frequency list, a coefficient bound and a number `J`
of intervals such that for large `N`, uniformly in the shifts, the sampled readouts
`f(n) = Φ(w_{b₁+Dpn+j})_{j<H₁}` and `g(n) = Ψ(w_{b₂+Dqn+j})_{j<H₂}` have an orbit table `V`
(`|V| ≤ B`) with (d:pisot-cross), (d:pisot-one) and a piecewise trigonometric approximation `Z`
(`|Z| ≤ B`, `∑|V − Z| ≤ δN`). This is the input from Appendix C (Theorem `c:trace-address` in
the Pisot case, the common-upper-word estimate, Proposition `d:pisot-integer-change`, Lemmas
`c:frame-quotient`, `c:marker-failure`, `c:quotient-lift`, `c:finite-tail`, `c:ray-tori`,
`d:low-boundary`). -/
def PisotWordTable : Prop :=
  ∀ (P : MorphicPresentation), P.Nonerasing → P.Primitive → ∀ β : ℝ, IsPisot β →
    (∀ n : ℤ, (n : ℝ) ≠ β) → P.PerronRoot β → ∀ i0 : ℕ, P.LengthRelation (minpoly ℤ β) i0 →
    ∃ p₀ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ p q : ℕ, p.Prime → q.Prime → p₀ < q → q < p →
    ∀ (H₁ H₂ : ℕ) (Φ : (Fin H₁ → ℂ) → ℂ) (Ψ : (Fin H₂ → ℂ) → ℂ) (B : ℝ), (∀ u, ‖Φ u‖ ≤ B) →
    ∀ δ : ℝ, 0 < δ →
    ∃ (m : ℕ) (θ : Fin m → ℝ) (C : ℝ) (J : ℕ), ∀ᶠ N : ℕ in atTop, ∀ b₁ b₂ : ℕ,
      ∃ (V : ℕ → ℂ) (c : ℕ → ℕ) (A : ℕ → Fin m → ℂ),
        Monotone c ∧ c 0 = 0 ∧ c J = N ∧ (∀ i k, ‖A i k‖ ≤ C) ∧
        (∀ n, ‖V n‖ ≤ B) ∧
        (∀ i < J, ∀ n ∈ Finset.Ico (c i) (c (i + 1)), ‖torusPoly (A i) (rotPt θ n)‖ ≤ B) ∧
        ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
            ‖V n - torusPoly (A i) (rotPt θ n)‖ ≤ δ * N ∧
        ‖∑ n ∈ Finset.range N, (Φ (fun j => P.word (b₁ + D * p * n + j)) - V n) *
            conj (Ψ (fun j => P.word (b₂ + D * q * n + j)))‖ ≤ δ * N ∧
        ‖∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
            (Φ (fun j => P.word (b₁ + D * p * n + j)) - V n) *
              conj (torusPoly (A i) (rotPt θ n))‖ ≤ δ * N

/-- Paper, proof of `d:pisot-pair`: the machine part on the orbit closure from its form on
the word ("Every sampled finite segment of an arbitrary `x_N, y_N ∈ X` occurs in `w`";
"Scaling, shifting origins, and uniform cylinder approximation"). -/
theorem pisotOrbitTable_of_word (h : PisotWordTable) : PisotOrbitTable := by
  intro P hne hprim β hβ hnint hPR i0 hrel
  obtain ⟨p₀, hp₀⟩ := h P hne hprim β hβ hnint hPR i0 hrel
  refine ⟨p₀, fun D hD p q hp hq hp₀q hqp F G δ hδ => ?_⟩
  set T := P.orbitShift with hTdef
  have hF0 : 0 ≤ ‖F‖ := norm_nonneg _
  have hG0 : 0 ≤ ‖G‖ := norm_nonneg _
  set η : ℝ := δ / (2 * (‖G‖ + 2 * ‖F‖ + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηK : η * (‖G‖ + 2 * ‖F‖) ≤ δ / 2 := by
    rw [hηdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hηF : η * ‖F‖ ≤ δ / 2 := le_trans (by nlinarith) hηK
  obtain ⟨H₁, Φ, hΦb, hΦ⟩ := P.exists_cylinder_approx F hη
  obtain ⟨H₂, Ψ, hΨb, hΨ⟩ := P.exists_cylinder_approx G hη
  obtain ⟨m, θ, C, J, hev⟩ := hp₀ D hD p q hp hq hp₀q hqp H₁ H₂ Φ Ψ ‖F‖ hΦb (δ / 2)
    (by positivity)
  refine ⟨m, θ, C, J, ?_⟩
  filter_upwards [hev] with N hN x y
  obtain ⟨b₁, hb₁⟩ := P.exists_prefix_occurrence x (D * p * N + H₁)
  obtain ⟨b₂, hb₂⟩ := P.exists_prefix_occurrence y (D * q * N + H₂)
  obtain ⟨V, c, A, hc, hc0, hcJ, hA, hV, hZ, hVZ, hcross, hone⟩ := hN b₁ b₂
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- the readouts agree with the word samples
  have hshift : ∀ (z : P.OrbitClosure) (k j : ℕ), (T^[k] z).1 j = z.1 (j + k) := by
    intro z k j
    rw [hTdef, MorphicPresentation.orbitShift_iterate_val,
      MorphicPresentation.seqShift_iterate]
  set fw : ℕ → ℂ := fun n => Φ (fun j => P.word (b₁ + D * p * n + j)) with hfw
  set gw : ℕ → ℂ := fun n => Ψ (fun j => P.word (b₂ + D * q * n + j)) with hgw
  have hf : ∀ n < N, ‖F (T^[D * p * n] x) - fw n‖ ≤ η := by
    intro n hn
    have e : (fun j : Fin H₁ => (T^[D * p * n] x).1 j) =
        fun j : Fin H₁ => P.word (b₁ + D * p * n + j) := by
      funext j
      rw [hshift, hb₁ _ (by
        have : D * p * n ≤ D * p * N := Nat.mul_le_mul_left _ hn.le
        have := j.2
        omega)]
      congr 1
      ring
    have := hΦ (T^[D * p * n] x)
    rw [e] at this
    exact this
  have hg : ∀ n < N, ‖G (T^[D * q * n] y) - gw n‖ ≤ η := by
    intro n hn
    have e : (fun j : Fin H₂ => (T^[D * q * n] y).1 j) =
        fun j : Fin H₂ => P.word (b₂ + D * q * n + j) := by
      funext j
      rw [hshift, hb₂ _ (by
        have : D * q * n ≤ D * q * N := Nat.mul_le_mul_left _ hn.le
        have := j.2
        omega)]
      congr 1
      ring
    have := hΨ (T^[D * q * n] y)
    rw [e] at this
    exact this
  have hfwb : ∀ n, ‖fw n‖ ≤ ‖F‖ := fun n => hΦb _
  refine ⟨V, c, A, hc, hc0, hcJ, hA, hV, hZ, hVZ.trans (by nlinarith), ?_, ?_⟩
  · -- (d:pisot-cross) on the orbit closure
    have hpt : ∀ n ∈ Finset.range N,
        ‖(F (T^[D * p * n] x) - V n) * conj (G (T^[D * q * n] y)) -
          (fw n - V n) * conj (gw n)‖ ≤ η * (‖G‖ + 2 * ‖F‖) := by
      intro n hn
      have hn' := Finset.mem_range.mp hn
      have e : (F (T^[D * p * n] x) - V n) * conj (G (T^[D * q * n] y)) -
          (fw n - V n) * conj (gw n) =
          (F (T^[D * p * n] x) - fw n) * conj (G (T^[D * q * n] y)) +
            (fw n - V n) * conj (G (T^[D * q * n] y) - gw n) := by
        rw [map_sub]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      have h1 : ‖F (T^[D * p * n] x) - fw n‖ * ‖G (T^[D * q * n] y)‖ ≤ η * ‖G‖ :=
        mul_le_mul (hf n hn') (G.norm_coe_le_norm _) (norm_nonneg _) hη.le
      have h2 : ‖fw n - V n‖ * ‖G (T^[D * q * n] y) - gw n‖ ≤ (2 * ‖F‖) * η := by
        refine mul_le_mul ?_ (hg n hn') (norm_nonneg _) (by positivity)
        calc ‖fw n - V n‖ ≤ ‖fw n‖ + ‖V n‖ := norm_sub_le _ _
          _ ≤ ‖F‖ + ‖F‖ := add_le_add (hfwb n) (hV n)
          _ = 2 * ‖F‖ := by ring
      nlinarith
    have hsum : ∑ n ∈ Finset.range N, (F (T^[D * p * n] x) - V n) * conj (G (T^[D * q * n] y)) =
        ∑ n ∈ Finset.range N, (fw n - V n) * conj (gw n) +
          ∑ n ∈ Finset.range N, ((F (T^[D * p * n] x) - V n) * conj (G (T^[D * q * n] y)) -
            (fw n - V n) * conj (gw n)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    have h2 := (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (N : ℝ) * (η * (‖G‖ + 2 * ‖F‖)) ≤ N * (δ / 2) :=
      mul_le_mul_of_nonneg_left hηK hNr
    linarith
  · -- (d:pisot-one) on the orbit closure
    have hpt : ∀ i ∈ Finset.range J, ∀ n ∈ Finset.Ico (c i) (c (i + 1)),
        ‖(F (T^[D * p * n] x) - V n) * conj (torusPoly (A i) (rotPt θ n)) -
          (fw n - V n) * conj (torusPoly (A i) (rotPt θ n))‖ ≤ η * ‖F‖ := by
      intro i hi n hn
      have hi' := Finset.mem_range.mp hi
      have hnN : n < N := by
        have h1 := (Finset.mem_Ico.mp hn).2
        have h2 : c (i + 1) ≤ c J := hc (by omega)
        omega
      rw [← sub_mul, sub_sub_sub_cancel_right, norm_mul, Complex.norm_conj]
      exact mul_le_mul (hf n hnN) (hZ i hi' n hn) (norm_nonneg _) hη.le
    have hsum : ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
        (F (T^[D * p * n] x) - V n) * conj (torusPoly (A i) (rotPt θ n)) =
        ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
          (fw n - V n) * conj (torusPoly (A i) (rotPt θ n)) +
        ∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
          ((F (T^[D * p * n] x) - V n) * conj (torusPoly (A i) (rotPt θ n)) -
            (fw n - V n) * conj (torusPoly (A i) (rotPt θ n))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖∑ i ∈ Finset.range J, ∑ n ∈ Finset.Ico (c i) (c (i + 1)),
        ((F (T^[D * p * n] x) - V n) * conj (torusPoly (A i) (rotPt θ n)) -
          (fw n - V n) * conj (torusPoly (A i) (rotPt θ n)))‖ ≤ N * (η * ‖F‖) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i hi => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun n hn => hpt i hi n hn)).trans (le_of_eq ?_)
      rw [sum_range_eq_sum_Ico_pieces (fun _ => η * ‖F‖) c hc hc0 J, hcJ, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    have h3 : (N : ℝ) * (η * ‖F‖) ≤ N * (δ / 2) := mul_le_mul_of_nonneg_left hηF hNr
    linarith

/-- Paper, Appendix E, Theorem `d:pisot-pair` from the machine part on the word. -/
theorem pisotPair_of_wordTable (h : PisotWordTable) : PisotPair :=
  pisotPair_of_orbitTable (pisotOrbitTable_of_word h)

end

end GelfondSarnak.Morphic
