import GelfondSarnak.Morphic.ExpandingPoints

/-!
# The secondary separation when `ρ > 1`, from the local integral modulus

Paper, subsection d:returns, Lemma d:local-modulus and the proof of Proposition
d:translation-configurations when `ρ > 1`.

* `modH`: the local integral modulus `H(u; J') = u^{-θ}∫_{x,x+u∈J'}|F(x+u) − F(x)|dx`;
* `LocalModulus` (proved as `localModulus_holds` in `ModulusProof.lean`): Lemma
  d:local-modulus for the limit graphs `graphF`;
* `phiF`, `psiF`: `Φ(t) = qF_{z,A}(X₁(t)) − pF_{z,B}(X₂(t))` and its depth-`k` approximation;
* `phiF_right_cont`, `phiF_not_const`, `dense_good`, `tendsto_psiF`, `wVal_sub_eq_psiF`: right
  continuity (half-open cells), non-constancy from the modulus, density of the points off all
  cuts, convergence of the normalized values at points near a point off the cuts, and
  `W(t)g(S^{-k}z)`-differences as `ρ^k` times differences of normalized values;
* `secondarySeparationExpanding_of`: `SecondarySeparationExpanding` from
  `LocalModulus`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set

namespace GelfondSarnak.Morphic

noncomputable section

/-- The local integral modulus `H(u; J') = u^{-θ}∫_{x, x+u ∈ J'}|F(x+u) − F(x)| dx` of `F` on
`J' = (α, β)`. -/
def modH (F : ℝ → ℝ) (θ α β u : ℝ) : ℝ :=
  (u ^ θ)⁻¹ * ∫ x in α..(β - u), |F (x + u) - F x|

open MorphicPresentation in
/-- Statement, proved (`localModulus_holds` in `ModulusProof.lean`). Paper, subsection
d:returns, Lemma d:local-modulus: "Put
`θ = log ρ/log Λ ∈ (0,1)` and `H_{z,a}(t;J') = t^{-θ}∫_{x,x+t∈J'}|F_{z,a}(x+t) − F_{z,a}(x)|dx`.
For every `z` there is `A(z) > 0` such that, for every open subinterval `J' ⊆ (0,r_a)` and for
the full interval, `limsup_{t↓0} H_{z,a}(t;J') = |J'|A(z)`."

Here `F_{z,a} = graphF` (the limit of Lemma d:prefix-graphs, defined at every `x ∈ [0, r_a)`
through half-open cells; the countable set of cuts does not affect the integrals),
`J' = (α, β)` with `0 ≤ α < β ≤ r_a`, and the upper limit is written out: `H ≤ |J'|A + ε` for
all small `t`, and `H ≥ |J'|A − ε` at arbitrarily small `t`. The setting is that of
`SecondarySeparationExpanding` (spectral data with `ρ > 1`, `z ∈ Z`). -/
def LocalModulus : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν], Ergodic D.orbitShift ν →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ →
    ∀ r : D.Letter → ℝ, (∀ c, ¬ D.Active a₀ c → r c = 0) →
      (∀ a, D.Active a₀ a →
        Tendsto (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) atTop (𝓝 (r a))) →
    ∀ (ρ : ℝ) (n : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ),
      D.ReturnSpectralData a₀ Λ ρ ζ v → 1 < ρ → ∀ z ∈ orbitZ ζ,
    ∃ Am : ℝ, 0 < Am ∧ ∀ a, D.Active a₀ a → ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ r a → ∀ ε > 0,
      (∃ η > 0, ∀ u, 0 < u → u < η →
        modH (D.graphF a₀ Λ r ρ ζ v a z) (Real.log ρ / Real.log Λ) α β u ≤ (β - α) * Am + ε) ∧
      (∀ η > 0, ∃ u, 0 < u ∧ u < η ∧
        (β - α) * Am - ε ≤ modH (D.graphF a₀ Λ r ρ ζ v a z) (Real.log ρ / Real.log Λ) α β u)

namespace MorphicPresentation

/-- `Φ(t) = qF_{z,A}(X₁(t)) − pF_{z,B}(X₂(t))` with `X₁(t) = Dpt + b₁`, `X₂(t) = Dqt + b₂`. -/
def phiF (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ) (ρ : ℝ) {n : ℕ}
    (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (z : Fin n → ℂ) (Dm p q : ℕ) (A B : D.Letter)
    (b₁ b₂ t : ℝ) : ℝ :=
  q * D.graphF a₀ Λ r ρ ζ v A z ((Dm * p : ℝ) * t + b₁) -
    p * D.graphF a₀ Λ r ρ ζ v B z ((Dm * q : ℝ) * t + b₂)

/-- The depth-`k` normalized values `ρ^{-k}W(t)g(S^{-k}z)` up to the reference rows. -/
def psiF (D : MorphicPresentation) (a₀ : D.Letter) (Λ : ℝ) (r : D.Letter → ℝ) (ρ : ℝ) {n : ℕ}
    (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (z : Fin n → ℂ) (Dm p q : ℕ) (A B : D.Letter)
    (b₁ b₂ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  q * D.nval a₀ Λ r ρ ζ v k A z ((Dm * p : ℝ) * t + b₁) -
    p * D.nval a₀ Λ r ρ ζ v k B z ((Dm * q : ℝ) * t + b₂)

variable {D : MorphicPresentation}

theorem abs_comb_le {q p a b E : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (ha : |a| ≤ E) (hb : |b| ≤ E) :
    |q * a - p * b| ≤ (q + p) * E := by
  have h1 := abs_sub (q * a) (p * b)
  rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hp] at h1
  have h2 := mul_le_mul_of_nonneg_left ha hq
  have h3 := mul_le_mul_of_nonneg_left hb hp
  calc _ ≤ q * E + p * E := by linarith
    _ = (q + p) * E := by ring

/-- Half-open cells: a right neighbourhood stays in the cell. -/
theorem cell_right_stable {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    {a : D.Letter} (ha : D.Active a₀ a) (l : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < Λ ^ l * r a) :
    ∃ η > 0, ∀ y', y ≤ y' → y' < y + η → D.cellIdx a₀ r l a y' = D.cellIdx a₀ r l a y := by
  obtain ⟨β, hi, hβ, hlo, hhi⟩ := cellIdx_spec hP ha l h0 h1
  exact ⟨_, sub_pos.2 hhi, fun y' hy hy' =>
    cellIdx_eq hP ⟨β, hi, hβ, by linarith, by linarith⟩⟩

/-- Off the cuts, a neighbourhood stays in the cell. -/
theorem cell_eventually_eq {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} (hP : D.PerronVec a₀ Λ r)
    {a : D.Letter} (ha : D.Active a₀ a) (l : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < Λ ^ l * r a)
    (hgood : ∀ i, y ≠ D.rowVal (D.prefixRow l a i) r) :
    ∀ᶠ y' in 𝓝 y, D.cellIdx a₀ r l a y' = D.cellIdx a₀ r l a y := by
  obtain ⟨β, hi, hβ, hlo, hhi⟩ := cellIdx_spec hP ha l h0 h1
  have hlt := lt_of_le_of_ne hlo (hgood _).symm
  filter_upwards [Ioo_mem_nhds hlt hhi] with y' hy'
  exact cellIdx_eq hP ⟨β, hi, hβ, hy'.1.le, hy'.2⟩

section Limit

variable {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} {ρ : ℝ} {n : ℕ} {ζ : Fin n → ℂ}
  {v : Fin n → D.Letter → ℂ} {C₀ : ℝ} {z : Fin n → ℂ}

/-- Paper, proof "when `ρ > 1`": "At every fixed shallower level it eventually lies in the
same cell as the old point; the graph tail is `O(ρ^{-l})`." -/
theorem abs_nval_sub_graphF_of_cell (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ)
    (hζ : ∀ i, ‖ζ i‖ = 1) (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) {a : D.Letter} (ha : D.Active a₀ a)
    (hz : z ∈ orbitZ ζ) {x x' : ℝ} (hx0 : 0 ≤ x) (hx1 : x < r a) (hx0' : 0 ≤ x')
    (hx1' : x' < r a) {k l : ℕ} (hlk : l ≤ k)
    (hcell : D.cellIdx a₀ r l a (Λ ^ l * x) = D.cellIdx a₀ r l a (Λ ^ l * x')) :
    |D.nval a₀ Λ r ρ ζ v k a z x - D.graphF a₀ Λ r ρ ζ v a z x'| ≤
      3 * (D.iterConst C₀ v / (ρ - 1)) * (ρ ^ l)⁻¹ := by
  have h1 := abs_nval_sub_nval_le hP hρ hζ hC₀ ha hz hx0 hx1 hlk
  have h2 := abs_nval_sub_graphF_le hP hρ hζ hC₀ ha hz hx0' hx1' l
  have heq : D.nval a₀ Λ r ρ ζ v l a z x = D.nval a₀ Λ r ρ ζ v l a z x' := by
    unfold nval
    rw [hcell]
  have e : D.nval a₀ Λ r ρ ζ v k a z x - D.graphF a₀ Λ r ρ ζ v a z x' =
      (D.nval a₀ Λ r ρ ζ v k a z x - D.nval a₀ Λ r ρ ζ v l a z x) +
        (D.nval a₀ Λ r ρ ζ v l a z x' - D.graphF a₀ Λ r ρ ζ v a z x') := by
    rw [heq]; ring
  rw [e]
  calc _ ≤ |D.nval a₀ Λ r ρ ζ v k a z x - D.nval a₀ Λ r ρ ζ v l a z x| +
        |D.nval a₀ Λ r ρ ζ v l a z x' - D.graphF a₀ Λ r ρ ζ v a z x'| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Paper, proof "when `ρ > 1`": the relative continuity of `Φ` (to the right, by half-open
cells). -/
theorem phiF_right_cont (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) (hz : z ∈ orbitZ ζ) {Dm p q : ℕ} (hDm : 1 ≤ Dm)
    (hp : 1 ≤ p) (hpq : p < q) {A B : D.Letter} (hA : D.Active a₀ A) (hB : D.Active a₀ B)
    {b₁ b₂ j₀ j₁ : ℝ}
    (hX₁ : ∀ t ∈ Ioo j₀ j₁, 0 < (Dm * p : ℝ) * t + b₁ ∧ (Dm * p : ℝ) * t + b₁ < r A)
    (hX₂ : ∀ t ∈ Ioo j₀ j₁, 0 < (Dm * q : ℝ) * t + b₂ ∧ (Dm * q : ℝ) * t + b₂ < r B) :
    ∀ t ∈ Ioo j₀ j₁, ∀ ε > 0, ∃ η > 0, ∀ t', t ≤ t' → t' < t + η →
      |D.phiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ t' - D.phiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ t| <
        ε := by
  intro t ht ε hε
  have hΛ := hP.pos_Λ
  have hDm' : (1 : ℝ) ≤ Dm := by exact_mod_cast hDm
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hP1 : 0 < (Dm : ℝ) * p := mul_pos (by linarith) (by linarith)
  have hQ1 : 0 < (Dm : ℝ) * q := mul_pos (by linarith) (by linarith)
  obtain ⟨K, hK⟩ : ∃ K, D.iterConst C₀ v / (ρ - 1) = K := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ div_nonneg (D.iterConst_nonneg C₀ v) (by linarith)
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / (2 * ((q : ℝ) + p) * K + 1) by positivity) (inv_lt_one_of_one_lt₀ hρ)
  have hl' := (lt_div_iff₀ (show (0 : ℝ) < 2 * ((q : ℝ) + p) * K + 1 by positivity)).1 hl
  have hΛl : 0 < Λ ^ l := pow_pos hΛ l
  have hX₁t := hX₁ t ht
  have hX₂t := hX₂ t ht
  obtain ⟨η₁, hη₁, hst₁⟩ := cell_right_stable hP hA l
    (mul_nonneg hΛl.le hX₁t.1.le) (mul_lt_mul_of_pos_left hX₁t.2 hΛl)
  obtain ⟨η₂, hη₂, hst₂⟩ := cell_right_stable hP hB l
    (mul_nonneg hΛl.le hX₂t.1.le) (mul_lt_mul_of_pos_left hX₂t.2 hΛl)
  have hc1 : 0 < Λ ^ l * ((Dm : ℝ) * p) := mul_pos hΛl hP1
  have hc2 : 0 < Λ ^ l * ((Dm : ℝ) * q) := mul_pos hΛl hQ1
  refine ⟨min (min (η₁ / (Λ ^ l * ((Dm : ℝ) * p))) (η₂ / (Λ ^ l * ((Dm : ℝ) * q)))) (j₁ - t),
    lt_min (lt_min (div_pos hη₁ hc1) (div_pos hη₂ hc2)) (by linarith [ht.2]), ?_⟩
  intro t' htt' ht'
  have hlt : t' - t < min (min (η₁ / (Λ ^ l * ((Dm : ℝ) * p))) (η₂ / (Λ ^ l * ((Dm : ℝ) * q))))
      (j₁ - t) := by linarith
  have hm1 : t' - t < η₁ / (Λ ^ l * ((Dm : ℝ) * p)) :=
    hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hm2 : t' - t < η₂ / (Λ ^ l * ((Dm : ℝ) * q)) :=
    hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hm3 : t' - t < j₁ - t := hlt.trans_le (min_le_right _ _)
  have ht'J : t' ∈ Ioo j₀ j₁ := ⟨by linarith [ht.1], by linarith⟩
  rw [lt_div_iff₀ hc1] at hm1
  rw [lt_div_iff₀ hc2] at hm2
  have hcell1 : D.cellIdx a₀ r l A (Λ ^ l * ((Dm * p : ℝ) * t' + b₁)) =
      D.cellIdx a₀ r l A (Λ ^ l * ((Dm * p : ℝ) * t + b₁)) := by
    refine hst₁ _ ?_ ?_
    · have := mul_le_mul_of_nonneg_left htt' hc1.le
      nlinarith
    · nlinarith
  have hcell2 : D.cellIdx a₀ r l B (Λ ^ l * ((Dm * q : ℝ) * t' + b₂)) =
      D.cellIdx a₀ r l B (Λ ^ l * ((Dm * q : ℝ) * t + b₂)) := by
    refine hst₂ _ ?_ ?_
    · have := mul_le_mul_of_nonneg_left htt' hc2.le
      nlinarith
    · nlinarith
  have hX₁t' := hX₁ t' ht'J
  have hX₂t' := hX₂ t' ht'J
  have e1 := abs_graphF_sub_of_cell hP hρ hζ hC₀ hA hz hX₁t'.1.le hX₁t'.2 hX₁t.1.le hX₁t.2 hcell1
  have e2 := abs_graphF_sub_of_cell hP hρ hζ hC₀ hB hz hX₂t'.1.le hX₂t'.2 hX₂t.1.le hX₂t.2 hcell2
  rw [hK] at e1 e2
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have hcomb := abs_comb_le hq0 hp0 e1 e2
  have e : D.phiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ t' - D.phiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ t =
      q * (D.graphF a₀ Λ r ρ ζ v A z ((Dm * p : ℝ) * t' + b₁) -
        D.graphF a₀ Λ r ρ ζ v A z ((Dm * p : ℝ) * t + b₁)) -
      p * (D.graphF a₀ Λ r ρ ζ v B z ((Dm * q : ℝ) * t' + b₂) -
        D.graphF a₀ Λ r ρ ζ v B z ((Dm * q : ℝ) * t + b₂)) := by
    unfold phiF; ring
  rw [e]
  refine hcomb.trans_lt ?_
  rw [← inv_pow] at hcomb ⊢
  have hpow : 0 ≤ ρ⁻¹ ^ l := pow_nonneg (inv_nonneg.2 (by linarith)) l
  have : ((q : ℝ) + p) * (2 * K * ρ⁻¹ ^ l) ≤ ρ⁻¹ ^ l * (2 * ((q : ℝ) + p) * K + 1) := by
    nlinarith
  linarith

/-- Paper, proof "when `ρ > 1`": "On every compactly contained open subinterval of `J`, the
function `Φ` cannot be constant […]: (d:local-modulus-eq) after affine changes of variable gives
equal quantities `q(Dp)^θ|J'|A(z)` and `p(Dq)^θ|J'|A(z)`, contrary to `p < q` and `θ < 1`." -/
theorem phiF_not_const {θ Am : ℝ} (hθ : θ < 1) (hAm : 0 < Am) {Dm p q : ℕ} (hDm : 1 ≤ Dm)
    (hp : 1 ≤ p) (hpq : p < q) {A B : D.Letter} {b₁ b₂ j₀ j₁ : ℝ}
    (hX₁ : ∀ t ∈ Ioo j₀ j₁, 0 < (Dm * p : ℝ) * t + b₁ ∧ (Dm * p : ℝ) * t + b₁ < r A)
    (hX₂ : ∀ t ∈ Ioo j₀ j₁, 0 < (Dm * q : ℝ) * t + b₂ ∧ (Dm * q : ℝ) * t + b₂ < r B)
    (hLA : ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ r A → ∀ ε > 0,
      (∃ η > 0, ∀ u, 0 < u → u < η →
        modH (D.graphF a₀ Λ r ρ ζ v A z) θ α β u ≤ (β - α) * Am + ε) ∧
      (∀ η > 0, ∃ u, 0 < u ∧ u < η ∧
        (β - α) * Am - ε ≤ modH (D.graphF a₀ Λ r ρ ζ v A z) θ α β u))
    (hLB : ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ r B → ∀ ε > 0,
      (∃ η > 0, ∀ u, 0 < u → u < η →
        modH (D.graphF a₀ Λ r ρ ζ v B z) θ α β u ≤ (β - α) * Am + ε) ∧
      (∀ η > 0, ∃ u, 0 < u ∧ u < η ∧
        (β - α) * Am - ε ≤ modH (D.graphF a₀ Λ r ρ ζ v B z) θ α β u)) :
    ∀ α β, j₀ < α → α < β → β < j₁ → ∃ t ∈ Icc α β,
      D.phiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ t ≠ D.phiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ α := by
  intro α β hα hαβ hβ
  by_contra hcon
  push Not at hcon
  have hDm' : (1 : ℝ) ≤ Dm := by exact_mod_cast hDm
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hP1 : 0 < (Dm : ℝ) * p := mul_pos (by linarith) (by linarith)
  have hQ1 : 0 < (Dm : ℝ) * q := mul_pos (by linarith) (by linarith)
  have hαJ : α ∈ Ioo j₀ j₁ := ⟨hα, by linarith⟩
  have hβJ : β ∈ Ioo j₀ j₁ := ⟨by linarith, hβ⟩
  have hlt1 : (Dm * p : ℝ) * α + b₁ < (Dm * p : ℝ) * β + b₁ := by
    have := mul_lt_mul_of_pos_left hαβ hP1; linarith
  have hlt2 : (Dm * q : ℝ) * α + b₂ < (Dm * q : ℝ) * β + b₂ := by
    have := mul_lt_mul_of_pos_left hαβ hQ1; linarith
  refine not_const_of_modulus (fA := D.graphF a₀ Λ r ρ ζ v A z)
    (fB := D.graphF a₀ Λ r ρ ζ v B z) (Dm := (Dm : ℝ)) (p := (p : ℝ)) (q := (q : ℝ))
    (b₁ := b₁) (b₂ := b₂) hθ (by linarith) hpq' (by linarith) hAm hαβ
    (fun ε hε => (hLB _ _ (hX₂ α hαJ).1.le hlt2 (hX₂ β hβJ).2.le ε hε).1)
    (fun ε hε => (hLA _ _ (hX₁ α hαJ).1.le hlt1 (hX₁ β hβJ).2.le ε hε).2) ?_
  intro t ht
  exact hcon t ht

end Limit

/-- The points off all cuts of both streams are dense. -/
theorem dense_good {Λ : ℝ} (hΛ : 0 < Λ) {P Q b₁ b₂ : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (cA cB : ℕ → ℕ → ℝ) :
    Dense {t : ℝ | ∀ l i : ℕ, Λ ^ l * (P * t + b₁) ≠ cA l i ∧ Λ ^ l * (Q * t + b₂) ≠ cB l i} := by
  have hsub : ∀ (R b c : ℝ), 0 < R → ∀ l : ℕ,
      ({t : ℝ | Λ ^ l * (R * t + b) = c}).Subsingleton := by
    intro R b c hR l x hx y hy
    have hx' : Λ ^ l * (R * x + b) = c := hx
    have hy' : Λ ^ l * (R * y + b) = c := hy
    have h1 := mul_left_cancel₀ (pow_ne_zero l hΛ.ne') (hx'.trans hy'.symm)
    exact mul_left_cancel₀ hR.ne' (by linarith)
  set S : Set ℝ := ⋃ l : ℕ, ⋃ i : ℕ,
    ({t | Λ ^ l * (P * t + b₁) = cA l i} ∪ {t | Λ ^ l * (Q * t + b₂) = cB l i}) with hS
  have hSc : S.Countable :=
    Set.countable_iUnion fun l => Set.countable_iUnion fun i =>
      ((hsub P b₁ (cA l i) hP l).countable).union ((hsub Q b₂ (cB l i) hQ l).countable)
  refine (hSc.dense_compl ℝ).mono ?_
  intro t ht l i
  refine ⟨fun h => ht ?_, fun h => ht ?_⟩
  · exact Set.mem_iUnion.2 ⟨l, Set.mem_iUnion.2 ⟨i, Set.mem_union_left _ h⟩⟩
  · exact Set.mem_iUnion.2 ⟨l, Set.mem_iUnion.2 ⟨i, Set.mem_union_right _ h⟩⟩

section Limit2

variable {a₀ : D.Letter} {Λ : ℝ} {r : D.Letter → ℝ} {ρ : ℝ} {n : ℕ} {ζ : Fin n → ℂ}
  {v : Fin n → D.Letter → ℂ} {C₀ : ℝ} {z : Fin n → ℂ}

/-- Paper, proof "when `ρ > 1`": "At every fixed shallower level it eventually lies in the
same cell as the old point; the graph tail is `O(ρ^{-l})`. Thus its normalized prefix value
tends to the chosen value of `Φ`." -/
theorem tendsto_psiF (hP : D.PerronVec a₀ Λ r) (hρ : 1 < ρ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (hC₀ : D.PrefixErr a₀ ρ ζ v C₀) (hz : z ∈ orbitZ ζ) {Dm p q : ℕ} (hDm : 1 ≤ Dm)
    (hp : 1 ≤ p) (hpq : p < q) {A B : D.Letter} (hA : D.Active a₀ A) (hB : D.Active a₀ B)
    {b₁ b₂ j₀ j₁ : ℝ}
    (hX₁ : ∀ t ∈ Ioo j₀ j₁, 0 < (Dm * p : ℝ) * t + b₁ ∧ (Dm * p : ℝ) * t + b₁ < r A)
    (hX₂ : ∀ t ∈ Ioo j₀ j₁, 0 < (Dm * q : ℝ) * t + b₂ ∧ (Dm * q : ℝ) * t + b₂ < r B)
    {T : ℝ} (hT : T ∈ Ioo j₀ j₁)
    (hgood : ∀ l i : ℕ, Λ ^ l * ((Dm * p : ℝ) * T + b₁) ≠ D.rowVal (D.prefixRow l A i) r ∧
      Λ ^ l * ((Dm * q : ℝ) * T + b₂) ≠ D.rowVal (D.prefixRow l B i) r)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 T)) (hsJ : ∀ᶠ k in atTop, s k ∈ Ioo j₀ j₁) :
    Tendsto (fun k => D.psiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ k (s k)) atTop
      (𝓝 (D.phiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ T)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hΛ := hP.pos_Λ
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  obtain ⟨K, hK⟩ : ∃ K, D.iterConst C₀ v / (ρ - 1) = K := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ div_nonneg (D.iterConst_nonneg C₀ v) (by linarith)
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε / (3 * ((q : ℝ) + p) * K + 1) by positivity) (inv_lt_one_of_one_lt₀ hρ)
  have hl' := (lt_div_iff₀ (show (0 : ℝ) < 3 * ((q : ℝ) + p) * K + 1 by positivity)).1 hl
  have hΛl : 0 < Λ ^ l := pow_pos hΛ l
  have hX₁T := hX₁ T hT
  have hX₂T := hX₂ T hT
  have hcA : ∀ᶠ k in atTop, D.cellIdx a₀ r l A (Λ ^ l * ((Dm * p : ℝ) * s k + b₁)) =
      D.cellIdx a₀ r l A (Λ ^ l * ((Dm * p : ℝ) * T + b₁)) := by
    have hy : Tendsto (fun k => Λ ^ l * ((Dm * p : ℝ) * s k + b₁)) atTop
        (𝓝 (Λ ^ l * ((Dm * p : ℝ) * T + b₁))) :=
      ((hs.const_mul _).add_const _).const_mul _
    exact hy.eventually (cell_eventually_eq hP hA l (mul_nonneg hΛl.le hX₁T.1.le)
      (mul_lt_mul_of_pos_left hX₁T.2 hΛl) fun i => (hgood l i).1)
  have hcB : ∀ᶠ k in atTop, D.cellIdx a₀ r l B (Λ ^ l * ((Dm * q : ℝ) * s k + b₂)) =
      D.cellIdx a₀ r l B (Λ ^ l * ((Dm * q : ℝ) * T + b₂)) := by
    have hy : Tendsto (fun k => Λ ^ l * ((Dm * q : ℝ) * s k + b₂)) atTop
        (𝓝 (Λ ^ l * ((Dm * q : ℝ) * T + b₂))) :=
      ((hs.const_mul _).add_const _).const_mul _
    exact hy.eventually (cell_eventually_eq hP hB l (mul_nonneg hΛl.le hX₂T.1.le)
      (mul_lt_mul_of_pos_left hX₂T.2 hΛl) fun i => (hgood l i).2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hcA.and (hcB.and (hsJ.and (eventually_ge_atTop l))))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨ea, eb, hsk, hlk⟩ := hN k hk
  have hX₁s := hX₁ (s k) hsk
  have hX₂s := hX₂ (s k) hsk
  have h1 := abs_nval_sub_graphF_of_cell hP hρ hζ hC₀ hA hz hX₁s.1.le hX₁s.2 hX₁T.1.le hX₁T.2
    hlk ea
  have h2 := abs_nval_sub_graphF_of_cell hP hρ hζ hC₀ hB hz hX₂s.1.le hX₂s.2 hX₂T.1.le hX₂T.2
    hlk eb
  rw [hK] at h1 h2
  have hcomb := abs_comb_le (by linarith : (0 : ℝ) ≤ q) (by linarith : (0 : ℝ) ≤ p) h1 h2
  rw [Real.dist_eq]
  have e : D.psiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ k (s k) -
      D.phiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ T =
      q * (D.nval a₀ Λ r ρ ζ v k A z ((Dm * p : ℝ) * s k + b₁) -
        D.graphF a₀ Λ r ρ ζ v A z ((Dm * p : ℝ) * T + b₁)) -
      p * (D.nval a₀ Λ r ρ ζ v k B z ((Dm * q : ℝ) * s k + b₂) -
        D.graphF a₀ Λ r ρ ζ v B z ((Dm * q : ℝ) * T + b₂)) := by
    unfold psiF phiF; ring
  rw [e]
  refine hcomb.trans_lt ?_
  rw [← inv_pow]
  have hpow : 0 ≤ ρ⁻¹ ^ l := pow_nonneg (inv_nonneg.2 (by linarith)) l
  have : ((q : ℝ) + p) * (3 * K * ρ⁻¹ ^ l) ≤ ρ⁻¹ ^ l * (3 * ((q : ℝ) + p) * K + 1) := by
    nlinarith
  linarith

/-- Paper, proof "when `ρ > 1`": "Reference rows cancel in differences, so multiplying by
`ρ^k` […]": differences of `W(t)g(S^{-k}z)` are `ρ^k` times differences of normalized values. -/
theorem wVal_sub_eq_psiF (hρ : 0 < ρ) {Dm p q k : ℕ} {A B : D.Letter} {b₁ b₂ : ℝ}
    {x x' : CellPt D.Letter}
    (h₁ : D.cellIdx a₀ r k A (Λ ^ k * ((Dm * p : ℝ) * x.t + b₁)) = x.i₁)
    (h₂ : D.cellIdx a₀ r k B (Λ ^ k * ((Dm * q : ℝ) * x.t + b₂)) = x.i₂)
    (h₁' : D.cellIdx a₀ r k A (Λ ^ k * ((Dm * p : ℝ) * x'.t + b₁)) = x'.i₁)
    (h₂' : D.cellIdx a₀ r k B (Λ ^ k * ((Dm * q : ℝ) * x'.t + b₂)) = x'.i₂) :
    D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) x -
        D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) x' =
      ρ ^ k * (D.psiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ k x.t -
        D.psiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ k x'.t) := by
  have hρk : ρ ^ k * (ρ ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hρ.ne')
  unfold psiF nval
  rw [h₁, h₂, h₁', h₂']
  have key : ∀ a b a' b' : ℝ, ρ ^ k * (q * ((ρ ^ k)⁻¹ * a) - p * ((ρ ^ k)⁻¹ * b) -
      (q * ((ρ ^ k)⁻¹ * a') - p * ((ρ ^ k)⁻¹ * b'))) = q * a - p * b - (q * a' - p * b') := by
    intro a b a' b'
    linear_combination (q * a - p * b - (q * a' - p * b')) * hρk
  rw [key]
  unfold wVal prefVal
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

end Limit2

end MorphicPresentation

open MorphicPresentation in
/-- From `LocalModulus`. Paper, subsection d:returns, the proof of Proposition
d:translation-configurations when `ρ > 1`, up to the pigeonhole step: "On every compactly
contained open subinterval of `J`, the function `Φ(t) = qF_{z,A}(X₁(t)) − pF_{z,B}(X₂(t))`
cannot be constant almost everywhere. […] It assumes arbitrarily many values off the cuts […].
Choose `KB₀` points with distinct values. At depth `k` replace each by the midpoint of the
longest cut-free piece in the interval of length `24δΛ^{-k}` centered there. […] At every fixed
shallower level it eventually lies in the same cell as the old point; the graph tail is
`O(ρ^{-l})`. Thus its normalized prefix value tends to the chosen value of `Φ`. Reference rows
cancel in differences, so multiplying by `ρ^k` proves (d:secondary-separation) for large fixed
`k`." Here `δ = r₋/(24Dq)` as in the neutral case, the values are taken in the middle half of
`J`, and the depth-`k` points are any points with margins within `12δΛ^{-k}`
(`exists_marginPoint_near`). -/
theorem secondarySeparationExpanding_of (hLM : LocalModulus) : SecondarySeparationExpanding := by
  classical
  intro D hD ν _ hν a₀ hgr hmass hpred Dm hDm p q hp hpq Λ hΛ hroot r hr0 hr
  obtain ⟨heig, hrnn, hrpos⟩ := D.eigen_of_limit hD ν hν hgr hmass hpred hΛ hr0 hr
  have hP : D.PerronVec a₀ Λ r := ⟨hΛ.1, hrpos, hr0, heig⟩
  have hΛ1 : 1 < Λ := hΛ.1
  have hΛ0 : 0 < Λ := by linarith
  have hT := hν.toMeasurePreserving
  have ha₀ : D.Active a₀ a₀ :=
    D.active_self_of_mass hD ν hT (D.ae_noPred ν hT a₀ hpred) hmass
  set act := Finset.univ.filter (D.Active a₀) with hact
  have hne : act.Nonempty := ⟨a₀, by simp [hact, ha₀]⟩
  set rmin := act.inf' hne r with hrmin_def
  have hrmin : ∀ c, D.Active a₀ c → rmin ≤ r c := fun c hc =>
    Finset.inf'_le _ (by simp [hact, hc])
  have hrmin0 : 0 < rmin := by
    obtain ⟨c, hc, hceq⟩ := Finset.exists_mem_eq_inf' hne r
    rw [hrmin_def, hceq]
    exact hrpos c (by simpa [hact] using hc)
  have hDm' : (1 : ℝ) ≤ Dm := by exact_mod_cast hDm
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hP1 : 0 < (Dm : ℝ) * p := mul_pos (by linarith) (by linarith)
  have hQ1 : 0 < (Dm : ℝ) * q := mul_pos (by linarith) (by
    have : (p : ℝ) < q := by exact_mod_cast hpq
    linarith)
  set δ : ℝ := rmin / (24 * ((Dm : ℝ) * q)) with hδdef
  have hδ : 24 * ((Dm : ℝ) * q) * δ = rmin := by
    rw [hδdef, mul_comm]
    exact div_mul_cancel₀ rmin (by positivity)
  have hδpos : 0 < δ := div_pos hrmin0 (by positivity)
  refine ⟨δ, hδpos, ?_⟩
  intro ρ n ζ v hdata hρ z hz A B hA hB b₁ b₂ j₀ j₁ hj hX₁ hX₂ M R
  obtain ⟨Am, hAm, hLMz⟩ := hLM D hD ν hν a₀ hgr hmass hpred Λ hΛ r hr0 hr ρ n ζ v hdata hρ z hz
  obtain ⟨-, hρΛ, hζ, -, -, ⟨C₀, hC₀⟩, -⟩ := hdata
  have hC : D.PrefixErr a₀ ρ ζ v C₀ := hC₀
  have hθ : Real.log ρ / Real.log Λ < 1 :=
    (div_lt_one (Real.log_pos hΛ1)).2 (Real.log_lt_log (by linarith) hρΛ)
  have hrc := phiF_right_cont hP hρ hζ hC hz hDm hp hpq hA hB hX₁ hX₂
  have hnc := phiF_not_const hθ hAm hDm hp hpq hX₁ hX₂ (hLMz A hA) (hLMz B hB)
  have hG := dense_good hΛ0 hP1 hQ1 (b₁ := b₁) (b₂ := b₂)
    (fun l i => D.rowVal (D.prefixRow l A i) r) (fun l i => D.rowVal (D.prefixRow l B i) r)
  obtain ⟨T, hTG, hinj⟩ := exists_many_good_values hrc hG hnc
    (α := j₀ + (j₁ - j₀) / 4) (β := j₁ - (j₁ - j₀) / 4) (by linarith) (by linarith)
    (by linarith) M
  -- the depths from which points with margins exist near every chosen point
  have hw0 : 0 < j₁ - j₀ := by linarith
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (48 * δ / (j₁ - j₀)) hΛ1
  have hsmall : ∀ k, N₀ ≤ k → 12 * δ / Λ ^ k < (j₁ - j₀) / 4 := by
    intro k hk
    have h1 : Λ ^ N₀ ≤ Λ ^ k := pow_le_pow_right₀ hΛ1.le hk
    have h2 : 48 * δ / (j₁ - j₀) < Λ ^ k := hN₀.trans_le h1
    rw [div_lt_iff₀ hw0] at h2
    rw [div_lt_iff₀ (pow_pos hΛ0 k)]
    linarith
  have hex : ∀ (k : ℕ) (j : Fin M), ∃ x : CellPt D.Letter, N₀ ≤ k →
      D.MarginPoint a₀ Dm p q Λ δ r A B b₁ b₂ j₀ j₁ k x ∧ |x.t - T j| ≤ 12 * δ / Λ ^ k := by
    intro k j
    by_cases hk : N₀ ≤ k
    · have h1 := (hTG j).2.1
      have h2 := (hTG j).2.2
      have h3 := hsmall k hk
      obtain ⟨x, hx⟩ := exists_marginPoint_near hP hrmin hDm hp hpq hδ hδpos hA hB hX₁ hX₂ k
        (t := T j) (by linarith) (by linarith)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨⟨0, 0, 0, a₀, a₀⟩, fun h => absurd h hk⟩
  choose X hX using hex
  -- convergence of the normalized values
  have hconv : ∀ j, Tendsto (fun k => D.psiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ k (X k j).t) atTop
      (𝓝 (D.phiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ (T j))) := by
    intro j
    have hTj : T j ∈ Ioo j₀ j₁ :=
      ⟨by linarith [(hTG j).2.1], by linarith [(hTG j).2.2]⟩
    have hlim0 : Tendsto (fun k : ℕ => 12 * δ / Λ ^ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hΛ1)
    have hs : Tendsto (fun k => (X k j).t) atTop (𝓝 (T j)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hlim0
      filter_upwards [eventually_ge_atTop N₀] with k hk
      rw [Real.norm_eq_abs]
      exact (hX k j hk).2
    have hsJ : ∀ᶠ k in atTop, (X k j).t ∈ Ioo j₀ j₁ := by
      filter_upwards [eventually_ge_atTop N₀] with k hk
      obtain ⟨-, -, -, -, ⟨h1, h2⟩, -⟩ := (hX k j hk).1
      have : 0 < 2 * δ / Λ ^ k := by positivity
      exact ⟨by linarith, by linarith⟩
    exact tendsto_psiF hP hρ hζ hC hz hDm hp hpq hA hB hX₁ hX₂ hTj (hTG j).1 hs hsJ
  -- eventually all pairs are `R`-separated
  have hpair : ∀ i j : Fin M, ∀ᶠ k in atTop, i ≠ j →
      R < |D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) (X k j) -
        D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) (X k i)| := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    have hne : D.phiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ (T j) -
        D.phiF a₀ Λ r ρ ζ v z Dm p q A B b₁ b₂ (T i) ≠ 0 :=
      sub_ne_zero.2 fun h => hij (hinj h).symm
    have habs := ((hconv j).sub (hconv i)).abs
    have hprod := (tendsto_pow_atTop_atTop_of_one_lt hρ).atTop_mul_pos (abs_pos.2 hne) habs
    filter_upwards [hprod.eventually_gt_atTop R, eventually_ge_atTop N₀] with k hk hkN _
    have h1 := marginPoint_cellIdx hP hδpos hDm hp hpq (hX k j hkN).1
    have h2 := marginPoint_cellIdx hP hδpos hDm hp hpq (hX k i hkN).1
    have hρ0 : 0 < ρ := by linarith
    rw [wVal_sub_eq_psiF hρ0 h1.1 h1.2 h2.1 h2.2, abs_mul, abs_of_pos (pow_pos hρ0 k)]
    exact hk
  have hall : ∀ᶠ k in atTop, ∀ i j : Fin M, i ≠ j →
      R < |D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) (X k j) -
        D.wVal p q k A B (gCol v (rotZ ζ (-(k : ℤ)) z)) (X k i)| :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hpair i j
  obtain ⟨k, hk, hkN⟩ := (hall.and (eventually_ge_atTop N₀)).exists
  exact ⟨k, fun j => X k j, fun j => (hX k j hkN).1, hk⟩

end

end GelfondSarnak.Morphic
