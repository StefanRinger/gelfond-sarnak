import GelfondSarnak.LocalLaws.BergmanPairGraph

/-!
# The stationary pair chain (Section `cllt:bgmodel`)

Paper, `pisot-laws.tex`, Section `cllt:bgmodel`: the Perron vector, the edge probabilities,
the stationary row (`BgModelChainStatement`), and the Markov mean and variance of the pair cost
(`BgModelMeanVarStatement`).

All identities live in `ℚ(φ) = ℚ(√5)`. They are checked by reflection: elements `a + bφ` are
pairs of rationals (`BgQ`) with exact arithmetic, the kernel compares the computed pairs
(`decide +kernel`), and the evaluation `BgQ.ev : BgQ → ℝ` is a ring homomorphism. Positivity
uses `1.618 < φ < 1.6181`.

Main results: `bgModelChain_holds`, `bgModelMeanVar_holds`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

open Real

/-! ## The field `ℚ(φ)` -/

/-- An element `a + bφ` of `ℚ(φ)`. -/
structure BgQ where
  a : ℚ
  b : ℚ
  deriving DecidableEq

namespace BgQ

/-- The real value `a + bφ`. -/
noncomputable def ev (x : BgQ) : ℝ := (x.a : ℝ) + (x.b : ℝ) * goldenRatio

def zero : BgQ := ⟨0, 0⟩
def ofQ (q : ℚ) : BgQ := ⟨q, 0⟩
def phi : BgQ := ⟨0, 1⟩
def add (x y : BgQ) : BgQ := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : BgQ) : BgQ := ⟨-x.a, -x.b⟩
def sub (x y : BgQ) : BgQ := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : BgQ) : BgQ := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
/-- The norm `a² + ab − b²` (`= (a + bφ)(a + bψ)`). -/
def norm (x : BgQ) : ℚ := x.a * x.a + x.a * x.b - x.b * x.b
def inv (x : BgQ) : BgQ := ⟨(x.a + x.b) / norm x, -x.b / norm x⟩
/-- The sum of a list. -/
def lsum (l : List BgQ) : BgQ := l.foldr add zero

theorem ev_zero : ev zero = 0 := by simp [ev, zero]
theorem ev_ofQ (q : ℚ) : ev (ofQ q) = q := by simp [ev, ofQ]
theorem ev_phi : ev phi = goldenRatio := by simp [ev, phi]
theorem ev_add (x y : BgQ) : ev (add x y) = ev x + ev y := by
  simp only [ev, add]; push_cast; ring
theorem ev_neg (x : BgQ) : ev (neg x) = -ev x := by
  simp only [ev, neg]; push_cast; ring
theorem ev_sub (x y : BgQ) : ev (sub x y) = ev x - ev y := by
  simp only [ev, sub]; push_cast; ring
theorem ev_mul (x y : BgQ) : ev (mul x y) = ev x * ev y := by
  simp only [ev, mul]; push_cast
  linear_combination (-(x.b : ℝ) * y.b) * goldenRatio_sq
theorem ev_inv (x : BgQ) (h : norm x ≠ 0) : ev (inv x) = (ev x)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  have hn : ((x.a : ℝ) * x.a + x.a * x.b - x.b * x.b) ≠ 0 := by
    have : ((norm x : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h
    simpa [norm] using this
  have key : ((x.a : ℝ) + x.b * goldenRatio) * ((x.a + x.b) - x.b * goldenRatio) =
      (x.a : ℝ) * x.a + x.a * x.b - x.b * x.b := by
    linear_combination (-(x.b : ℝ) ^ 2) * goldenRatio_sq
  simp only [ev, inv, norm]
  push_cast
  calc ((x.a : ℝ) + x.b * goldenRatio) *
        ((x.a + x.b) / (x.a * x.a + x.a * x.b - x.b * x.b) +
          -x.b / (x.a * x.a + x.a * x.b - x.b * x.b) * goldenRatio)
      = (((x.a : ℝ) + x.b * goldenRatio) * ((x.a + x.b) - x.b * goldenRatio)) /
          (x.a * x.a + x.a * x.b - x.b * x.b) := by ring
    _ = 1 := by rw [key, div_self hn]
theorem ev_lsum (l : List BgQ) : ev (lsum l) = (l.map ev).sum := by
  induction l with
  | nil => simp [lsum, ev_zero]
  | cons x l ih => simp only [lsum, List.foldr_cons, ev_add, List.map_cons, List.sum_cons]; rw [← ih]; rfl
theorem ev_map_sum {α : Type} (l : List α) (f : α → BgQ) :
    (l.map fun x => ev (f x)).sum = ev (lsum (l.map f)) := by
  rw [ev_lsum, List.map_map]; rfl

/-- `√5 = 2φ − 1`. -/
theorem sqrt_five_eq : √5 = 2 * goldenRatio - 1 := by unfold goldenRatio; ring

theorem gold_lower : (1618 / 1000 : ℝ) < goldenRatio := by
  have : (2236 / 1000 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold goldenRatio; linarith

theorem gold_upper : goldenRatio < (16181 / 10000 : ℝ) := by
  have : √5 < (22362 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold goldenRatio; linarith

/-- A positivity check: `a + bφ > 0` at both ends of `1.618 < φ < 1.6181`. -/
def posCheck (x : BgQ) : Bool :=
  decide (0 < x.a + x.b * (1618 / 1000)) && decide (0 < x.a + x.b * (16181 / 10000))

theorem ev_pos (x : BgQ) (h : posCheck x = true) : 0 < ev x := by
  simp only [posCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (0 : ℝ) < x.a + x.b * (1618 / 1000) := by
    have := (Rat.cast_lt (K := ℝ)).2 h.1; push_cast at this; linarith
  have h2 : (0 : ℝ) < x.a + x.b * (16181 / 10000) := by
    have := (Rat.cast_lt (K := ℝ)).2 h.2; push_cast at this; linarith
  unfold ev
  rcases le_or_gt 0 (x.b : ℝ) with hb | hb
  · nlinarith [gold_lower]
  · nlinarith [gold_upper]

end BgQ

open BgQ

/-- `bgPerron` in the basis `1, φ`. -/
def bgPerronQ : Fin 19 → BgQ :=
  ![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨-1, 1⟩,
    ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, 0⟩]

/-- `bgStat` in the basis `1, φ` (`√5 = 2φ − 1`). -/
def bgStatQ : Fin 19 → BgQ :=
  ![⟨-8/25, 6/25⟩, ⟨3/25, -1/25⟩, ⟨2/25, 1/25⟩, ⟨-4/25, 3/25⟩, ⟨-1/25, 2/25⟩, ⟨-11/25, 7/25⟩,
    ⟨7/25, -4/25⟩, ⟨-1/25, 2/25⟩, ⟨2/25, 1/25⟩, ⟨7/25, -4/25⟩, ⟨14/25, -8/25⟩, ⟨-4/25, 3/25⟩,
    ⟨3/25, -1/25⟩, ⟨3/25, -1/25⟩, ⟨7/25, -4/25⟩, ⟨7/25, -4/25⟩, ⟨7/25, -4/25⟩, ⟨-4/25, 3/25⟩,
    ⟨-4/25, 3/25⟩]

/-- A solution `h` of the Poisson equation `(I − P)h = a − μ1`, `πh = 0` (computed by exact
elimination over `ℚ(φ)`; the certificate data are checked by the kernel). -/
def bgPoissonQ : Fin 19 → BgQ :=
  ![⟨9/5, 0⟩, ⟨0, -2/5⟩, ⟨1, -2/5⟩, ⟨9/5, -2⟩, ⟨-3, 8/5⟩, ⟨3/5, -3/5⟩, ⟨4/5, 0⟩, ⟨2, -7/5⟩,
    ⟨2, -7/5⟩, ⟨3/5, -3/5⟩, ⟨3/5, -3/5⟩, ⟨9/5, -1⟩, ⟨9/5, 0⟩, ⟨9/5, -2⟩, ⟨2/5, 4/5⟩, ⟨-1/5, 0⟩,
    ⟨4/5, -1⟩, ⟨3/5, -3/5⟩, ⟨-1/5, 0⟩]

/-- `λ = φ²`. -/
def bgLamQ : BgQ := mul phi phi

/-- The edge probability `b_v/(λ b_u)`. -/
def bgProbQ (e : BgPairEdge) : BgQ := mul (bgPerronQ e.v) (inv (mul bgLamQ (bgPerronQ e.u)))

/-- `μ_* = 1 − √5/5`. -/
def bgMuQ : BgQ := ⟨6 / 5, -2 / 5⟩

/-- `v_* = 1/2 − 7√5/50`. -/
def bgVarQ : BgQ := ⟨16 / 25, -7 / 25⟩

/-! ## Evaluations -/

theorem bg_perron_ev (u : Fin 19) : bgPerron u = ev (bgPerronQ u) := by
  fin_cases u <;> simp [bgPerron, bgPerronQ, ev] <;> ring

theorem bg_stat_ev (u : Fin 19) : bgStat u = ev (bgStatQ u) := by
  fin_cases u <;> simp [bgStat, bgStatQ, ev, sqrt_five_eq] <;> ring

theorem bg_lam_ev : goldenRatio ^ 2 = ev bgLamQ := by rw [bgLamQ, ev_mul, ev_phi]; ring

theorem bg_norm_check : ∀ u : Fin 19, norm (mul bgLamQ (bgPerronQ u)) ≠ 0 := by decide +kernel

theorem bg_prob_ev (e : BgPairEdge) : bgEdgeProb e = ev (bgProbQ e) := by
  rw [bgEdgeProb, bgProbQ, ev_mul, ev_inv _ (bg_norm_check e.u), ev_mul, ← bg_lam_ev,
    ← bg_perron_ev, ← bg_perron_ev, div_eq_mul_inv]

theorem bg_mu_ev : bgMu = ev bgMuQ := by
  simp only [bgMu, bgMuQ, ev, sqrt_five_eq]; push_cast; ring

theorem bg_var_ev : bgVar = ev bgVarQ := by
  simp only [bgVar, bgVarQ, ev, sqrt_five_eq]; push_cast; ring

theorem bg_natCast_ev (n : ℕ) : (n : ℝ) = ev (ofQ n) := by rw [ev_ofQ]; push_cast; rfl

theorem bg_fin_sum (f : Fin 19 → BgQ) : ∑ u, ev (f u) = ev (lsum ((List.finRange 19).map f)) := by
  rw [Fin.sum_univ_def, ev_map_sum]

/-! ## The kernel checks -/

theorem bg_check_perron : ∀ u : Fin 19,
    lsum ((bgPairEdges.filter fun e => e.u = u).map fun e => bgPerronQ e.v) =
      mul bgLamQ (bgPerronQ u) := by decide +kernel

theorem bg_check_rows : ∀ u : Fin 19,
    lsum ((bgPairEdges.filter fun e => e.u = u).map bgProbQ) = ofQ 1 := by decide +kernel

theorem bg_check_stat_pos : ∀ u : Fin 19, posCheck (bgStatQ u) = true := by decide +kernel

theorem bg_check_perron_pos : ∀ u : Fin 19, posCheck (bgPerronQ u) = true := by decide +kernel

theorem bg_check_stat_sum : lsum ((List.finRange 19).map bgStatQ) = ofQ 1 := by decide +kernel

theorem bg_check_stationary : ∀ v : Fin 19,
    lsum ((bgPairEdges.filter fun e => e.v = v).map fun e => mul (bgStatQ e.u) (bgProbQ e)) =
      bgStatQ v := by decide +kernel

theorem bg_check_mean :
    lsum (bgPairEdges.map fun e => mul (mul (bgStatQ e.u) (bgProbQ e)) (ofQ e.cost)) =
      mul (ofQ 2) bgMuQ := by decide +kernel

theorem bg_check_poisson : ∀ u : Fin 19,
    sub (bgPoissonQ u) (lsum ((bgPairEdges.filter fun e => e.u = u).map fun e =>
        mul (bgProbQ e) (bgPoissonQ e.v))) =
      sub (lsum ((bgPairEdges.filter fun e => e.u = u).map fun e =>
        mul (bgProbQ e) (ofQ e.cost))) (mul (ofQ 2) bgMuQ) := by decide +kernel

theorem bg_check_poisson_centred :
    lsum ((List.finRange 19).map fun u => mul (bgStatQ u) (bgPoissonQ u)) = zero := by
  decide +kernel

/-- The squared centred pair cost of an edge. -/
def bgVarTermQ (e : BgPairEdge) : BgQ :=
  let d := add (sub (sub (ofQ e.cost) (mul (ofQ 2) bgMuQ)) (bgPoissonQ e.u)) (bgPoissonQ e.v)
  mul (mul (bgStatQ e.u) (bgProbQ e)) (mul d d)

theorem bg_check_var : lsum (bgPairEdges.map bgVarTermQ) = mul (ofQ 2) bgVarQ := by
  decide +kernel

/-! ## The statements -/

/-- Paper: `cllt:bgmodel`, "For a positive right Perron vector `b` of `T(1)` choose each edge
`u → v` of the pair graph with probability `b_v/(λb_u)` and take the stationary chain". -/
theorem bgModelChain_holds : BgModelChainStatement := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, ?_, fun v => ?_⟩
  · rw [bg_perron_ev]; exact ev_pos _ (bg_check_perron_pos u)
  · simp only [bg_perron_ev, ev_map_sum, bg_check_perron, ev_mul, ← bg_lam_ev]
  · rw [show bgEdgeProb = fun e => ev (bgProbQ e) from funext bg_prob_ev]
    simp only [ev_map_sum, bg_check_rows, ev_ofQ, Rat.cast_one]
  · rw [bg_stat_ev]; exact ev_pos _ (bg_check_stat_pos u)
  · simp only [bg_stat_ev, bg_fin_sum, bg_check_stat_sum, ev_ofQ, Rat.cast_one]
  · have : ∀ e : BgPairEdge, bgStat e.u * bgEdgeProb e = ev (mul (bgStatQ e.u) (bgProbQ e)) := by
      intro e; rw [ev_mul, bg_stat_ev, bg_prob_ev]
    simp only [this, ev_map_sum, bg_check_stationary]
    rw [bg_stat_ev]

theorem bg_pairMean_ev : bgPairMean = ev (mul (ofQ 2) bgMuQ) := by
  have : ∀ e : BgPairEdge, bgStat e.u * bgEdgeProb e * (e.cost : ℝ) =
      ev (mul (mul (bgStatQ e.u) (bgProbQ e)) (ofQ e.cost)) := by
    intro e; rw [ev_mul, ev_mul, bg_stat_ev, bg_prob_ev, ← bg_natCast_ev]
  simp only [bgPairMean, this, ev_map_sum, bg_check_mean]

/-- Paper: `cllt:bgmodel`. "Apply Lemma `a:markov-moments` directly to the vertex chain with
its pair-edge costs. [...] the mean and variance in that lemma are the computed derivatives
`2μ_*` and `2v_*` per pair." -/
theorem bgModelMeanVar_holds : BgModelMeanVarStatement := by
  have hmean := bg_pairMean_ev
  refine ⟨by rw [hmean, ev_mul, ev_ofQ, ← bg_mu_ev]; push_cast; ring,
    fun u => ev (bgPoissonQ u), fun u => ?_, ?_, ?_⟩
  · have h1 : ∀ e : BgPairEdge, bgEdgeProb e * ev (bgPoissonQ e.v) =
        ev (mul (bgProbQ e) (bgPoissonQ e.v)) := by
      intro e; rw [ev_mul, bg_prob_ev]
    have h2 : ∀ e : BgPairEdge, bgEdgeProb e * (e.cost : ℝ) =
        ev (mul (bgProbQ e) (ofQ e.cost)) := by
      intro e; rw [ev_mul, bg_prob_ev, ← bg_natCast_ev]
    simp only [bgPairRowAvg, bgPairRowMean, h1, h2, ev_map_sum, hmean, ← ev_sub,
      bg_check_poisson]
  · have h1 : ∀ u : Fin 19, bgStat u * ev (bgPoissonQ u) = ev (mul (bgStatQ u) (bgPoissonQ u)) := by
      intro u; rw [ev_mul, bg_stat_ev]
    simp only [h1, bg_fin_sum, bg_check_poisson_centred, ev_zero]
  · have h1 : ∀ e : BgPairEdge, bgStat e.u * bgEdgeProb e *
        ((e.cost : ℝ) - bgPairMean + ev (bgPoissonQ e.v) - ev (bgPoissonQ e.u)) ^ 2 =
        ev (bgVarTermQ e) := by
      intro e
      simp only [bgVarTermQ, ev_mul, ev_add, ev_sub, bg_stat_ev, bg_prob_ev, hmean,
        ← bg_natCast_ev]
      ring
    simp only [bgPairVarWith, h1, ev_map_sum, bg_check_var, ev_mul, ev_ofQ, ← bg_var_ev]
    push_cast; ring

end GelfondSarnak.LocalLaws
