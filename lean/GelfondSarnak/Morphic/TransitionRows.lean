import GelfondSarnak.Morphic.IntegralMachine
import GelfondSarnak.Automata.AutomaticProgressions
import GelfondSarnak.Automata.TwoEndsApproximation
import GelfondSarnak.Automata.PrimitiveReachability

/-!
# The composed-transition machine, cylinder rows and the centred comparison `d:integral-centering`

Paper, proof of Lemma d:integral-pair: "Converting to low-first reading stores the composed
transition map; the output is any bounded row evaluated at the high-first initial state. Thus a
single graph serves every future cylinder." Here the graph is `transAut M`, whose state after
reading the digits of `h` (least significant first) is the transition map `M.run (digits h)`.
A forward cylinder of the word on the block `[K^l h, K^l (h+1))` is a function of this map
(`cylRow`, `word_block_cylRow`).

The centred comparison of the paper, equation d:integral-centering, is stated for an arbitrary
finite automaton with statewise zero-padding invariant bounded rows (`IntegralCentering`); the
orbit average `V_A` of a row is the structured mean `rowMean` of `Automata/` (the centring used
in `Automaton.automatic_progressions`).

Cylinder functions on the orbit closure are evaluated through `cylEval`; continuous functions are
uniformly approximated by them (`exists_cylEval_approx`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology ComplexConjugate

namespace GelfondSarnak.Morphic

noncomputable section

open GelfondSarnak.Automata

/-! ### The composed-transition machine -/

/-- The machine storing the composed transition map, reading least significant digits first. -/
def transAut {q : ℕ} {S : Type} (M : Automaton q S) : Automaton q (S → S) where
  initial := id
  step d σ := M.step d ∘ σ

theorem transAut_run {q : ℕ} {S : Type} (M : Automaton q S) (w : List (Fin q)) (σ : S → S) :
    (transAut M).run w σ = M.run w ∘ σ := by
  induction w generalizing σ with
  | nil => rfl
  | cons d w ih =>
    rw [Automaton.run_cons, ih]
    rfl

theorem transAut_lsdOutput {q : ℕ} (hq : 2 ≤ q) {S : Type} (M : Automaton q S) (Φ : (S → S) → ℂ)
    (h : ℕ) : (transAut M).lsdOutput hq Φ h = Φ (M.run (lsdDigits hq h)) := by
  unfold Automaton.lsdOutput
  rw [transAut_run]
  rfl

/-- The structured part (orbit average `V_A`) of a row `Φ` at the integer `h`: the padded
structured mean of `Automata/` for the canonical reset frame. -/
def rowMean {K : ℕ} (hK : 2 ≤ K) {S : Type} [Fintype S] [DecidableEq S] (M : Automaton K S)
    (Φ : S → ℂ) (h : ℕ) : ℂ :=
  (M.resetFrame (by omega)).paddedWordMean hK ⟨0, by omega⟩ Φ (lsdDigits hK h)

theorem norm_rowMean_le {K : ℕ} (hK : 2 ≤ K) {S : Type} [Fintype S] [DecidableEq S]
    (M : Automaton K S) (Φ : S → ℂ) (hΦ : ∀ s, ‖Φ s‖ ≤ 1) (h : ℕ) :
    ‖rowMean hK M Φ h‖ ≤ 1 := by
  unfold rowMean
  have e := (M.resetFrame (by omega)).paddedWordLaw_expectation hK ⟨0, by omega⟩ (id : S → S) Φ
    (lsdDigits hK h)
  rw [show Φ ∘ (id : S → S) = Φ from rfl] at e
  rw [← e]
  exact OutputLaw.norm_expectation_le _ Φ 1 hΦ

/-- Statement, proved (`integralCentering_of` in `TwoSlopesReduction.lean`) from the
Appendix B statement `b:two-slopes` (`Automata.TwoSlopesGrid`). Paper, proof of Lemma
d:integral-pair, equation d:integral-centering: for a fixed finite machine there is a threshold `p₀`
such that for `D ≥ 1`, primes `p₀ < p < q` and `C'`, for some `γ > 0`,
`∑_{m<L} C_A(Dqm + r) conj A'(Dpm + r') = O(L^{1-γ})`, uniformly in the shifts with both arguments
in `[0, C'L]` and in bounded rows `A, A'` (here: zero-padding invariant rows of modulus at most
one), where `C_A = A − V_A`. The paper proves it from `b:two-slopes` in cube dimension two and the
completion argument of `b:aut-progressions`. -/
def IntegralCentering : Prop :=
  ∀ (K : ℕ) (hK : 2 ≤ K) (S : Type) [Fintype S] [DecidableEq S] (M : Automaton K S),
    ∃ p₀ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ p q : ℕ, p.Prime → q.Prime → p₀ < p → p < q → ∀ C' : ℕ,
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧ ∀ (L r r' : ℕ) (Φ Φ' : S → ℂ),
      (∀ s, ‖Φ s‖ ≤ 1) → (∀ s, ‖Φ' s‖ ≤ 1) →
      (∀ s, Φ (M.step ⟨0, by omega⟩ s) = Φ s) → (∀ s, Φ' (M.step ⟨0, by omega⟩ s) = Φ' s) →
      D * q * L + r ≤ C' * L → D * p * L + r' ≤ C' * L →
      ‖∑ m ∈ Finset.range L,
          (M.lsdOutput hK Φ (D * q * m + r) - rowMean hK M Φ (D * q * m + r)) *
            conj (M.lsdOutput hK Φ' (D * p * m + r'))‖ ≤ C * (L : ℝ) ^ (1 - γ)

/-! ### Cylinder evaluation on the orbit closure -/

namespace MorphicPresentation

variable (P : MorphicPresentation)

/-- Truncation of a sequence to its first `H` terms. -/
def truncSeq (H : ℕ) (u : ℕ → ℂ) : ℕ → ℂ := fun i => if i < H then u i else 0

theorem truncSeq_congr {H : ℕ} {u u' : ℕ → ℂ} (h : ∀ i < H, u i = u' i) :
    truncSeq H u = truncSeq H u' := by
  funext i
  unfold truncSeq
  split_ifs with hi
  · exact h i hi
  · rfl

open Classical in
/-- The cylinder evaluation of `F` at width `H`: the value of `F` at a chosen point of the
orbit closure with the same first `H` terms as `u` (zero if there is none). -/
def cylEval (F : C(P.OrbitClosure, ℂ)) (H : ℕ) (u : ℕ → ℂ) : ℂ :=
  if h : ∃ z : P.OrbitClosure, truncSeq H z.1 = truncSeq H u then F (Classical.choose h) else 0

theorem cylEval_congr (F : C(P.OrbitClosure, ℂ)) (H : ℕ) {u u' : ℕ → ℂ}
    (h : ∀ i < H, u i = u' i) : P.cylEval F H u = P.cylEval F H u' := by
  unfold cylEval
  rw [truncSeq_congr h]

theorem norm_cylEval_le (F : C(P.OrbitClosure, ℂ)) (H : ℕ) (u : ℕ → ℂ) :
    ‖P.cylEval F H u‖ ≤ ‖F‖ := by
  unfold cylEval
  split_ifs with h
  · exact F.norm_coe_le_norm _
  · simp

/-- Continuous functions on the orbit closure depend uniformly on finitely many terms. -/
theorem exists_cylinder_modulus (F : C(P.OrbitClosure, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, ∀ x y : P.OrbitClosure, (∀ i < H, x.1 i = y.1 i) → dist (F x) (F y) < ε := by
  have hu : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous F.continuous
  have hmem := hu (Metric.dist_mem_uniformity hε)
  rw [uniformity_subtype, Filter.mem_map, Filter.mem_comap] at hmem
  obtain ⟨t, ht, hts⟩ := hmem
  rw [Pi.uniformity, Filter.mem_iInf] at ht
  obtain ⟨I, hI, V, hV, rfl⟩ := ht
  obtain ⟨B, hB⟩ := hI.bddAbove
  refine ⟨B + 1, fun x y hxy => ?_⟩
  have hin : ((x.1, y.1) : (ℕ → ℂ) × (ℕ → ℂ)) ∈ ⋂ i, V i := by
    rw [Set.mem_iInter]
    intro i
    obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp (hV i)
    apply hUV
    have hi : (i : ℕ) < B + 1 := Nat.lt_succ_of_le (hB i.2)
    show ((x.1 i, y.1 i) : ℂ × ℂ) ∈ U
    rw [hxy i hi]
    exact refl_mem_uniformity hU
  exact hts (show ((x, y) : P.OrbitClosure × P.OrbitClosure) ∈
    (fun q => ((q.1 : ℕ → ℂ), (q.2 : ℕ → ℂ))) ⁻¹' ⋂ i, V i from hin)

/-- Uniform approximation of a continuous function by its cylinder evaluations. -/
theorem exists_cylEval_approx (F : C(P.OrbitClosure, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, ∀ (x : P.OrbitClosure) (u : ℕ → ℂ), (∀ i < H, x.1 i = u i) →
      ‖P.cylEval F H u - F x‖ ≤ ε := by
  obtain ⟨H, hH⟩ := P.exists_cylinder_modulus F ε hε
  refine ⟨H, fun x u hxu => ?_⟩
  unfold cylEval
  have hex : ∃ z : P.OrbitClosure, truncSeq H z.1 = truncSeq H u :=
    ⟨x, truncSeq_congr hxu⟩
  rw [dif_pos hex]
  have hz := Classical.choose_spec hex
  have hagree : ∀ i < H, (Classical.choose hex).1 i = x.1 i := by
    intro i hi
    have h1 := congrFun hz i
    simp only [truncSeq, if_pos hi] at h1
    rw [h1, hxu i hi]
  rw [← dist_eq_norm]
  exact (hH _ _ hagree).le

end MorphicPresentation

/-! ### Rows of the composed-transition machine on the reachable part -/

section Rows

variable {k : ℕ} (hk : 2 ≤ k) {S : Type} [Fintype S] [DecidableEq S] (M : Automaton k S)
  (o : S → ℂ)

/-- The reachable states. -/
abbrev Reach : Type := {s : S // M.Reachable s}

/-- The output restricted to the reachable states. -/
def reachOut : Reach M → ℂ := fun r => o r.1

theorem reachOut_step_zero
    (hpad : ∀ w : List (Fin k), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) = o (M.run w M.initial))
    (r : Reach M) : reachOut M o (M.reachablePart.step ⟨0, by omega⟩ r) = reachOut M o r := by
  obtain ⟨s, w, rfl⟩ := r
  show o (M.step ⟨0, by omega⟩ (M.run w M.initial)) = o (M.run w M.initial)
  have h := hpad w
  rwa [M.run_append, Automaton.run_singleton] at h

/-- The reachable state after reading the `l` low digits of `t` (padded with zeros). -/
def lowState (l t : ℕ) : Reach M :=
  M.reachablePart.run (fixedLSDWord (q := k) (by omega) l t) M.reachablePart.initial

/-- The row of the composed-transition machine reading the cylinder of width `H` at offset
`e` of a block of length `k^l`. -/
def cylRow (P : MorphicPresentation) (F : C(P.OrbitClosure, ℂ)) (H l e : ℕ) :
    (Reach M → Reach M) → ℂ :=
  fun σ => P.cylEval F H (fun i => reachOut M o (σ (lowState hk M l (e + i))))

theorem cylRow_step_zero (P : MorphicPresentation) (F : C(P.OrbitClosure, ℂ)) (H l e : ℕ)
    (hpad : ∀ w : List (Fin k), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) = o (M.run w M.initial))
    (σ : Reach M → Reach M) :
    cylRow hk M o P F H l e ((transAut M.reachablePart).step ⟨0, by omega⟩ σ) =
      cylRow hk M o P F H l e σ := by
  unfold cylRow
  congr 1
  funext i
  exact reachOut_step_zero hk M o hpad _

theorem norm_cylRow_le (P : MorphicPresentation) (F : C(P.OrbitClosure, ℂ)) (H l e : ℕ)
    (σ : Reach M → Reach M) : ‖cylRow hk M o P F H l e σ‖ ≤ ‖F‖ :=
  P.norm_cylEval_le F H _

/-- The word on a block of length `k^l` through the composed transition map. -/
theorem word_block (hpad : ∀ w : List (Fin k), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) =
      o (M.run w M.initial)) (l h t : ℕ) (ht : t < k ^ l) :
    M.lsdOutput hk o (k ^ l * h + t) =
      reachOut M o (M.reachablePart.run (lsdDigits hk h) (lowState hk M l t)) := by
  rw [mul_comm, M.output_block hk o hpad l h t ht]
  unfold reachOut lowState Automaton.blockMap
  rw [Automaton.reachablePart_run_val, Automaton.reachablePart_run_val]
  rfl

/-- The readout of a cylinder: if the word agrees with `u` on `[k^l h + e, k^l h + e + H)` and
the cylinder fits in the block, the cylinder evaluation is the row of the composed-transition
machine at `h`. -/
theorem cylEval_eq_cylRow (P : MorphicPresentation) (F : C(P.OrbitClosure, ℂ)) (H l e h : ℕ)
    (hpad : ∀ w : List (Fin k), o (M.run (w ++ [⟨0, by omega⟩]) M.initial) =
      o (M.run w M.initial)) (he : e + H ≤ k ^ l) (u : ℕ → ℂ)
    (hu : ∀ i < H, u i = M.lsdOutput hk o (k ^ l * h + (e + i))) :
    P.cylEval F H u =
      (transAut M.reachablePart).lsdOutput hk (cylRow hk M o P F H l e) h := by
  rw [transAut_lsdOutput]
  unfold cylRow
  apply P.cylEval_congr
  intro i hi
  rw [hu i hi, word_block hk M o hpad l h (e + i) (by omega)]

end Rows

end

end GelfondSarnak.Morphic
