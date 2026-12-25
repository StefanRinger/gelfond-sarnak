import GelfondSarnak.Morphic.GraphModel

/-!
# The divisor graph input on the model: (d:graph-input)

Paper, proof of Proposition d:projected-flatness, equation (d:graph-input):
"Consequently, on our limit model, for bounded `|F|, |G| ≤ 2`,
`|∑_{d∈D} A₀^{ω_C(d)} E_{c'}[Γ_d w_d F S^{hd}(w_d G)]| ≪ L₀ B₀^{−1−c_*/2}`.
Divide `F, G` by two to match its stated bounds. The use for varying empirical tests requires
justification: if necessary pass to cutoffs `X_j = ⌊c'N_j⌋` with `X_{j−1}/X_j → 0` and splice
the `j`-th pair of tests into two fixed sequences on `(X_{j−1}, X_j]`. At cutoff `X_j`, the
earlier part and the final `h max D` sites cost `o(1)`. Thus the fixed-sequence estimate implies
the needed varying one for continuous tests. Approximate bounded measurable tests in `L²` with
the same bound; invariance and the finite divisor sum then prove (d:graph-input) as stated."

The input is `MorphicInputs.OAIDivisorGraphEstimate` (OAI Proposition 10.1), proved in
`OAITraceAssembly.lean`. Steps: `splice_limit_bound` (splicing), `graphSum_bcf_bound`
(continuous tests, with the sample identity `edgeWeight_modelPoint`), `graphInput_of` (bounded
measurable tests, approximated in `L¹`, which suffices since the integrand is bilinear with
bounded weights; the coordinatewise clamp gives approximants bounded by `4`, which only changes
the implied constant).
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology GelfondSarnak.MorphicInputs
open scoped BigOperators ComplexConjugate BoundedContinuousFunction

/-! ### Splicing varying tests into fixed sequences -/

theorem card_filter_le_Icc (Y A : ℕ) :
    ((Finset.Icc 1 Y).filter (fun x => x ≤ A)).card ≤ A := by
  calc _ ≤ (Finset.Icc 1 A).card := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega
    _ = A := by simp

theorem card_filter_tail_le (Y L : ℕ) :
    ((Finset.Icc 1 Y).filter (fun x => Y < x + L)).card ≤ L := by
  calc _ ≤ (Finset.Ioc (Y - L) Y).card := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx ⊢; omega
    _ ≤ L := by simp only [Nat.card_Ioc]; omega

/-- Splicing: a bound for all fixed one-bounded sequences, valid for all large cutoffs, bounds
every limit of averages of varying one-bounded tests along cutoffs `M_j → ∞`. -/
theorem splice_limit_bound {D : Finset ℕ} {h : ℕ} {g : ℕ → ℕ → ℂ} {E β : ℝ} (hE : 0 ≤ E)
    (hg : ∀ d ∈ D, ∀ x, ‖g d x‖ ≤ E)
    (hO : ∀ F G : ℕ → ℂ, (∀ x, ‖F x‖ ≤ 1) → (∀ x, ‖G x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ X : ℕ in atTop,
        ‖(X : ℂ)⁻¹ * ∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D, F x * G (x + h * d) * g d x‖ ≤ β + δ)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {Fs Gs : ℕ → ℕ → ℂ}
    (hF : ∀ j x, ‖Fs j x‖ ≤ 1) (hG : ∀ j x, ‖Gs j x‖ ≤ 1) {L : ℂ}
    (hL : Tendsto (fun j => (M j : ℂ)⁻¹ *
      ∑ x ∈ Finset.Icc 1 (M j), ∑ d ∈ D, Fs j x * Gs j (x + h * d) * g d x) atTop (𝓝 L)) :
    ‖L‖ ≤ β := by
  classical
  set avg : (ℕ → ℂ) → (ℕ → ℂ) → ℕ → ℂ := fun F G X =>
    (X : ℂ)⁻¹ * ∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D, F x * G (x + h * d) * g d x with havg
  set Lh : ℕ := h * D.sup id with hLh
  have hLhd : ∀ d ∈ D, h * d ≤ Lh := fun d hd =>
    Nat.mul_le_mul_left h (Finset.le_sup (f := id) hd)
  -- a sparse subsequence of cutoffs
  have hex : ∀ m k : ℕ, ∃ j, m < j ∧ (k + 2) * (M m + Lh + 1) ≤ M j := fun m k =>
    ((hM.eventually_ge_atTop ((k + 2) * (M m + Lh + 1))).and (eventually_gt_atTop m)).exists.imp
      fun j hj => ⟨hj.2, hj.1⟩
  choose nxt hnxt1 hnxt2 using hex
  let js : ℕ → ℕ := fun k => Nat.rec 0 (fun k jk => nxt jk k) k
  have js_succ : ∀ k, js (k + 1) = nxt (js k) k := fun k => rfl
  have hjs : StrictMono js := strictMono_nat_of_lt_succ fun k => by
    rw [js_succ]; exact hnxt1 _ _
  set X : ℕ → ℕ := fun k => M (js k) with hXdef
  have hXs : ∀ k, (k + 2) * (X k + Lh + 1) ≤ X (k + 1) := fun k => by
    show _ ≤ M (js (k + 1)); rw [js_succ]; exact hnxt2 _ _
  have hX : StrictMono X := strictMono_nat_of_lt_succ fun k => by
    have := hXs k; nlinarith
  have hXex : ∀ n, ∃ k, n ≤ X k := fun n => ⟨n, hX.id_le n⟩
  -- the block of a site
  let blk : ℕ → ℕ := fun n => Nat.find (hXex n)
  have hblk : ∀ k n, X k < n → n ≤ X (k + 1) → blk n = k + 1 := by
    intro k n h1 h2
    show Nat.find (hXex n) = k + 1
    rw [Nat.find_eq_iff]
    refine ⟨h2, fun i hi hni => ?_⟩
    have : X i ≤ X k := hX.monotone (by omega)
    omega
  set Fst : ℕ → ℂ := fun n => Fs (js (blk n)) n with hFst
  set Gst : ℕ → ℂ := fun n => Gs (js (blk n)) n with hGst
  set c₀ : ℝ := 2 * (D.card * E) with hc₀
  have hc0 : 0 ≤ c₀ := by positivity
  -- the comparison at one site
  have hterm : ∀ k x, ‖∑ d ∈ D, Fst x * Gst (x + h * d) * g d x -
      ∑ d ∈ D, Fs (js (k + 1)) x * Gs (js (k + 1)) (x + h * d) * g d x‖ ≤
      c₀ * ((if x ≤ X k then 1 else 0) + (if X (k + 1) < x + Lh then 1 else 0)) := by
    intro k x
    have hgen : ‖∑ d ∈ D, Fst x * Gst (x + h * d) * g d x -
        ∑ d ∈ D, Fs (js (k + 1)) x * Gs (js (k + 1)) (x + h * d) * g d x‖ ≤ c₀ := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hone : ∀ d ∈ D, ‖Fst x * Gst (x + h * d) * g d x -
          Fs (js (k + 1)) x * Gs (js (k + 1)) (x + h * d) * g d x‖ ≤ 2 * E := by
        intro d hd
        refine (norm_sub_le _ _).trans ?_
        have e1 : ‖Fst x * Gst (x + h * d) * g d x‖ ≤ E := by
          rw [norm_mul, norm_mul]
          calc _ ≤ 1 * 1 * E := mul_le_mul (mul_le_mul (hF _ _) (hG _ _) (norm_nonneg _)
                zero_le_one) (hg d hd x) (norm_nonneg _) (by norm_num)
            _ = E := by ring
        have e2 : ‖Fs (js (k + 1)) x * Gs (js (k + 1)) (x + h * d) * g d x‖ ≤ E := by
          rw [norm_mul, norm_mul]
          calc _ ≤ 1 * 1 * E := mul_le_mul (mul_le_mul (hF _ _) (hG _ _) (norm_nonneg _)
                zero_le_one) (hg d hd x) (norm_nonneg _) (by norm_num)
            _ = E := by ring
        linarith
      calc _ ≤ ∑ d ∈ D, 2 * E := Finset.sum_le_sum hone
        _ = c₀ := by rw [Finset.sum_const, nsmul_eq_mul, hc₀]; ring
    by_cases h1 : x ≤ X k
    · rw [if_pos h1]; refine hgen.trans ?_; split_ifs <;> nlinarith
    by_cases h2 : X (k + 1) < x + Lh
    · rw [if_pos h2]; refine hgen.trans ?_; split_ifs <;> nlinarith
    rw [if_neg h1, if_neg h2]
    have hx1 : blk x = k + 1 := hblk k x (by omega) (by omega)
    have hsame : ∀ d ∈ D, Fst x * Gst (x + h * d) * g d x =
        Fs (js (k + 1)) x * Gs (js (k + 1)) (x + h * d) * g d x := by
      intro d hd
      have hx2 : blk (x + h * d) = k + 1 :=
        hblk k _ (by omega) (by have := hLhd d hd; omega)
      simp only [hFst, hGst, hx1, hx2]
    rw [Finset.sum_congr rfl hsame, sub_self, norm_zero]
    simp
  -- the comparison of the averages
  have hsum : ∀ k, ‖avg Fst Gst (X (k + 1)) - avg (Fs (js (k + 1))) (Gs (js (k + 1))) (X (k + 1))‖
      ≤ c₀ / (k + 2) := by
    intro k
    simp only [havg]
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hXr : ((k : ℝ) + 2) * (X k + Lh + 1) ≤ X (k + 1) := by exact_mod_cast hXs k
    have hXpos : (0 : ℝ) < X (k + 1) := by
      have : (0 : ℝ) < ((k : ℝ) + 2) * (X k + Lh + 1) := by positivity
      linarith
    have hS : ‖∑ x ∈ Finset.Icc 1 (X (k + 1)), (∑ d ∈ D, Fst x * Gst (x + h * d) * g d x -
        ∑ d ∈ D, Fs (js (k + 1)) x * Gs (js (k + 1)) (x + h * d) * g d x)‖ ≤
        c₀ * (X k + Lh) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hterm k x).trans ?_)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      have := add_le_add (card_filter_le_Icc (X (k + 1)) (X k))
        (card_filter_tail_le (X (k + 1)) Lh)
      exact_mod_cast this
    calc ((X (k + 1) : ℕ) : ℝ)⁻¹ * _ ≤ ((X (k + 1) : ℕ) : ℝ)⁻¹ * (c₀ * (X k + Lh)) := by
          gcongr
      _ ≤ c₀ / (k + 2) := by
          rw [inv_mul_le_iff₀ hXpos, mul_div_assoc', le_div_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hXr hc0]
  -- the limit
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hO' := hO Fst Gst (fun x => hF _ _) (fun x => hG _ _) δ hδ
  have hXt : Tendsto (fun k => X (k + 1)) atTop atTop :=
    hX.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hev := hXt.eventually hO'
  have hLs : Tendsto (fun k => avg (Fs (js (k + 1))) (Gs (js (k + 1))) (X (k + 1))) atTop
      (𝓝 L) := hL.comp (hjs.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖avg (Fs (js (k + 1))) (Gs (js (k + 1))) (X (k + 1))‖ ≤ β + δ + c₀ / ((k : ℝ) + 2) := by
    filter_upwards [hev] with k hk
    have h3 := norm_sub_norm_le (avg (Fs (js (k + 1))) (Gs (js (k + 1))) (X (k + 1)))
      (avg Fst Gst (X (k + 1)))
    rw [norm_sub_rev] at h3
    have h4 := hsum k
    have h5 : ‖avg Fst Gst (X (k + 1))‖ ≤ β + δ := hk
    linarith
  have hlim : Tendsto (fun k : ℕ => β + δ + c₀ / ((k : ℝ) + 2)) atTop (𝓝 (β + δ)) := by
    have h1 : Tendsto (fun k : ℕ => c₀ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add h1
  exact le_of_tendsto_of_tendsto hLs.norm hlim hbound

/-! ### The model sums -/

/-- The edge term `W · F · S^k(V · G)` on the model. -/
def graphTerm (W V : ModelPt → ℝ) (k : ℕ) (F G : ModelPt → ℂ) (ω : ModelPt) : ℂ :=
  (W ω : ℂ) * F ω * ((V (modelShift^[k] ω) : ℂ) * G (modelShift^[k] ω))

/-- `∑_{d∈D} A₀^{ω_C(d)} E[W_d w_d F S^{hd}(w_d G)]` for a family of weights `W_d`. -/
def graphSumW (ξ : Measure ModelPt) (W : ℕ → ModelPt → ℝ) (φ : ℝ → ℝ) (B : ℝ) (h : ℕ)
    (D : Finset ℕ) (F G : ModelPt → ℂ) : ℂ :=
  ∑ d ∈ D, ((oaiA ^ omegaCore B d : ℝ) : ℂ) *
    ∫ ω, graphTerm (fun ω => W d ω * cutoffF φ B d ω) (cutoffF φ B d) (h * d) F G ω ∂ξ

/-- The left side of (d:graph-input): `∑_{d∈D} A₀^{ω_C(d)} E[Γ_d w_d F S^{hd}(w_d G)]`. -/
def graphSum (ξ : Measure ModelPt) (φ : ℝ → ℝ) (B : ℝ) (h : ℕ) (D : Finset ℕ)
    (F G : ModelPt → ℂ) : ℂ :=
  graphSumW ξ (centerF B) φ B h D F G

theorem modelShift_pair_modelPoint (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (j m : ℕ)
    (x : ℝ) : modelShift (x, (modelPoint N u t j m).2) = (x, (modelPoint N u t j (m + 1)).2) := by
  simp only [modelShift, modelPoint, affShift_affArr, pow_succ]

theorem modelShift_iterate_modelPoint (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ) (j n k : ℕ) :
    modelShift^[k] (modelPoint N u t j n) = ((n : ℝ) / N j, (modelPoint N u t j (n + k)).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, modelShift_pair_modelPoint, add_assoc]

theorem modelShift_iterate_mem_modelBox {c : ℝ} {ω : ModelPt} (hω : ω ∈ modelBox c) (k : ℕ) :
    modelShift^[k] ω ∈ modelBox c := by
  induction k with
  | zero => exact hω
  | succ k ih => rw [Function.iterate_succ_apply']; exact modelShift_mem_modelBox ih

/-- The bound `3^{ω(d)}` for the centering weight. -/
def centerBound (B : ℝ) (d : ℕ) : ℝ :=
  3 ^ (d.primeFactors ∩ coreBand B).card * 3 ^ (d.primeFactors ∩ centerBand B).card

theorem oaiTheta_div_le {p : ℕ} : 0 ≤ oaiTheta / p ∧ oaiTheta / p ≤ 1 / 4 := by
  unfold oaiTheta
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · exact div_le_self (by norm_num) (by exact_mod_cast hp)

theorem abs_centerF_le (B : ℝ) (d : ℕ) (ω : ModelPt) : |centerF B d ω| ≤ centerBound B d := by
  unfold centerF centerBound
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
  have h1 : ∏ p ∈ d.primeFactors ∩ coreBand B, |divF p ω| ≤
      ∏ _p ∈ d.primeFactors ∩ coreBand B, (3 : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => (abs_divF_le p ω).trans (by norm_num)
  have h2 : ∏ p ∈ d.primeFactors ∩ centerBand B, |divF p ω - oaiTheta / p| ≤
      ∏ _p ∈ d.primeFactors ∩ centerBand B, (3 : ℝ) := by
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
    have := abs_divF_le p ω
    have h := (oaiTheta_div_le (p := p))
    calc |divF p ω - oaiTheta / p| ≤ |divF p ω| + |oaiTheta / p| := abs_sub _ _
      _ ≤ 3 := by rw [abs_of_nonneg h.1]; linarith
  rw [Finset.prod_const] at h1 h2
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)

theorem centerBound_nonneg (B : ℝ) (d : ℕ) : 0 ≤ centerBound B d := by
  unfold centerBound; positivity

theorem abs_cutoffF_le {φ : ℝ → ℝ} (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (B : ℝ) (d : ℕ)
    (ω : ModelPt) : |cutoffF φ B d ω| ≤ 1 := by
  unfold cutoffF
  rw [abs_of_nonneg (hφ01 _).1]
  exact (hφ01 _).2

theorem abs_edgeWeight_le {B : ℝ} {d : ℕ} {w : ℤ → ℝ} (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (x y : ℤ) : |edgeWeight B d w x y| ≤ oaiA ^ omegaCore B d := by
  unfold edgeWeight
  have hA : 0 ≤ oaiA ^ omegaCore B d := pow_nonneg (Real.exp_pos _).le _
  have hP : |∏ p ∈ d.primeFactors ∩ centerBand B,
      ((if (p : ℤ) ∣ x then 1 else 0) - oaiTheta / p)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
    have h := (oaiTheta_div_le (p := p))
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have hI : |(if (coreDivisor B d : ℤ) ∣ x then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> simp
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg (hw x).1,
    abs_of_nonneg (hw y).1]
  calc w x * w y * oaiA ^ omegaCore B d * |(if (coreDivisor B d : ℤ) ∣ x then (1 : ℝ) else 0)| *
        |∏ p ∈ d.primeFactors ∩ centerBand B,
          ((if (p : ℤ) ∣ x then 1 else 0) - oaiTheta / p)|
      ≤ 1 * 1 * oaiA ^ omegaCore B d * 1 * 1 := by
        apply mul_le_mul _ hP (abs_nonneg _) (by positivity)
        apply mul_le_mul _ hI (abs_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_right _ hA
        exact mul_le_mul (hw x).2 (hw y).2 (hw y).1 zero_le_one
    _ = oaiA ^ omegaCore B d := by ring

theorem continuous_graphTerm {W V : ModelPt → ℝ} (hW : Continuous W) (hV : Continuous V) (k : ℕ)
    {F G : ModelPt → ℂ} (hF : Continuous F) (hG : Continuous G) :
    Continuous (graphTerm W V k F G) := by
  unfold graphTerm
  have hS := continuous_modelShift.iterate k
  exact ((Complex.continuous_ofReal.comp hW).mul hF).mul
    ((Complex.continuous_ofReal.comp (hV.comp hS)).mul (hG.comp hS))

theorem norm_graphTerm_le {W V : ModelPt → ℝ} {CW : ℝ} (hWb : ∀ ω, |W ω| ≤ CW)
    (hVb : ∀ ω, |V ω| ≤ 1) (k : ℕ) {F G : ModelPt → ℂ} {RF RG : ℝ} (ω : ModelPt)
    (hF : ‖F ω‖ ≤ RF) (hG : ‖G (modelShift^[k] ω)‖ ≤ RG) :
    ‖graphTerm W V k F G ω‖ ≤ CW * RF * RG := by
  unfold graphTerm
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hCW : 0 ≤ CW := (abs_nonneg _).trans (hWb ω)
  have hRF : 0 ≤ RF := (norm_nonneg _).trans hF
  have h1 : |W ω| * ‖F ω‖ ≤ CW * RF := mul_le_mul (hWb ω) hF (norm_nonneg _) hCW
  have h2 : |V (modelShift^[k] ω)| * ‖G (modelShift^[k] ω)‖ ≤ 1 * RG :=
    mul_le_mul (hVb _) hG (norm_nonneg _) zero_le_one
  calc |W ω| * ‖F ω‖ * (|V (modelShift^[k] ω)| * ‖G (modelShift^[k] ω)‖)
      ≤ CW * RF * (1 * RG) := mul_le_mul h1 h2 (by positivity) (mul_nonneg hCW hRF)
    _ = CW * RF * RG := by ring

/-- The averages of the edge terms along the samples, with the shifted test evaluated at the
shifted sample, converge to the model integral. -/
theorem tendsto_avg_edge {N : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {t : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hN1 : ∀ j, 1 ≤ N j) (hu : ∀ j n, ‖u j n‖ ≤ 1) {c' : ℝ} (hc' : 0 < c')
    {ξ : Measure ModelPt} (hξ : IsPointLimit (fun j => ⌊c' * N j⌋₊) (modelPoint N u t) ξ)
    (k : ℕ) {W V : ModelPt → ℝ} (hW : Continuous W) (hV : Continuous V) {CW : ℝ}
    (hWb : ∀ ω, |W ω| ≤ CW) (hVb : ∀ ω, |V ω| ≤ 1) (F G : ModelPt →ᵇ ℂ) :
    Tendsto (fun j => ((⌊c' * N j⌋₊ : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊c' * N j⌋₊,
      (W (modelPoint N u t j n) : ℂ) * (V (modelShift^[k] (modelPoint N u t j n)) : ℂ) *
        F (modelPoint N u t j n) * G (modelPoint N u t j (n + k))) atTop
      (𝓝 (∫ ω, graphTerm W V k F G ω ∂ξ)) := by
  set M : ℕ → ℕ := fun j => ⌊c' * N j⌋₊ with hMdef
  set p := modelPoint N u t with hp
  have hCW : 0 ≤ CW := (abs_nonneg _).trans (hWb 0)
  set Ψ : ModelPt →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (graphTerm W V k F G) (continuous_graphTerm hW hV k F.continuous G.continuous)
    (CW * ‖F‖ * ‖G‖)
    (fun ω => norm_graphTerm_le hWb hVb k ω (F.norm_coe_le_norm _) (G.norm_coe_le_norm _))
    with hΨ
  have h1 := hξ.2 Ψ
  have hcard : ∀ j, ((Finset.Icc 1 (M j)).card : ℂ) = (M j : ℂ) := fun j => by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  simp only [hcard] at h1
  -- uniform closeness of `S^k p(n)` and `p(n+k)`
  have hclose : ∀ ε > 0, ∀ᶠ j in atTop, ∀ n ∈ Finset.Icc 1 (M j),
      ‖G (p j (n + k)) - G (modelShift^[k] (p j n))‖ ≤ ε := by
    refine eventually_norm_sub_le_of_uniform (isCompact_modelBox (c' + k)) G
      (W := fun j => Finset.Icc 1 (M j)) (fun j n hn => ?_) (fun j n hn => ?_) ?_
    · have hn' := (Finset.mem_Icc.mp hn).2
      refine modelPoint_mem_modelBox t hu ?_
      have hN0 : (1 : ℝ) ≤ N j := by exact_mod_cast hN1 j
      have hnM : (n : ℝ) ≤ c' * N j :=
        (Nat.cast_le.mpr hn').trans (Nat.floor_le (by positivity))
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith
    · refine modelShift_iterate_mem_modelBox ?_ k
      have hn' := (Finset.mem_Icc.mp hn).2
      refine modelPoint_mem_modelBox t hu ?_
      have hN0 : (1 : ℝ) ≤ N j := by exact_mod_cast hN1 j
      have hnM : (n : ℝ) ≤ c' * N j :=
        (Nat.cast_le.mpr hn').trans (Nat.floor_le (by positivity))
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    · intro U hU
      obtain ⟨δ, hδ, hδU⟩ := exists_dist_of_mem_uniformity_prod hU
      filter_upwards [(tendsto_natCast_atTop_atTop.comp hN).eventually_gt_atTop ((k : ℝ) / δ)]
        with j hj n _
      refine hδU _ _ ?_ ?_
      · rw [hp, modelShift_iterate_modelPoint]
        simp only [Function.comp_apply] at hj
        have hN0 : (0 : ℝ) < N j := by exact_mod_cast hN1 j
        show |((n + k : ℕ) : ℝ) / N j - (n : ℝ) / N j| < δ
        rw [← sub_div, Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (by positivity),
          div_lt_iff₀ hN0]
        rw [div_lt_iff₀ hδ] at hj
        linarith
      · rw [hp, modelShift_iterate_modelPoint]
  -- conclude
  have hdiff : ∀ ε > 0, ∀ᶠ j in atTop,
      ‖(M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j),
          (W (p j n) : ℂ) * (V (modelShift^[k] (p j n)) : ℂ) * F (p j n) * G (p j (n + k)) -
        (M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), Ψ (p j n)‖ ≤ CW * ‖F‖ * ε := by
    intro ε hε
    filter_upwards [hclose ε hε] with j hj
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hterm : ∀ n ∈ Finset.Icc 1 (M j),
        ‖(W (p j n) : ℂ) * (V (modelShift^[k] (p j n)) : ℂ) * F (p j n) * G (p j (n + k)) -
          Ψ (p j n)‖ ≤ CW * ‖F‖ * ε := by
      intro n hn
      have e : (W (p j n) : ℂ) * (V (modelShift^[k] (p j n)) : ℂ) * F (p j n) *
            G (p j (n + k)) - Ψ (p j n) =
          (W (p j n) : ℂ) * (V (modelShift^[k] (p j n)) : ℂ) * F (p j n) *
            (G (p j (n + k)) - G (modelShift^[k] (p j n))) := by
        simp only [hΨ, BoundedContinuousFunction.coe_ofNormedAddCommGroup, graphTerm]
        ring
      rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      calc |W (p j n)| * |V (modelShift^[k] (p j n))| * ‖F (p j n)‖ *
            ‖G (p j (n + k)) - G (modelShift^[k] (p j n))‖ ≤ CW * 1 * ‖F‖ * ε := by
            gcongr
            · exact hWb _
            · exact hVb _
            · exact F.norm_coe_le_norm _
            · exact hj n hn
        _ = CW * ‖F‖ * ε := by ring
    have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    rcases Nat.eq_zero_or_pos (M j) with h0 | hpos
    · rw [h0]; simp; positivity
    · have hMr : (0 : ℝ) < M j := by exact_mod_cast hpos
      calc ((M j : ℕ) : ℝ)⁻¹ * _ ≤ ((M j : ℕ) : ℝ)⁻¹ * (M j * (CW * ‖F‖ * ε)) := by gcongr
        _ = CW * ‖F‖ * ε := by field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1' := tendsto_iff_norm_sub_tendsto_zero.mp h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => norm_sub_le_norm_sub_add_norm_sub _
    ((M j : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 (M j), Ψ (p j n)) _) ?_
  rw [show (0 : ℝ) = 0 + 0 by ring]
  refine Tendsto.add ?_ h1'
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK : 0 < CW * ‖F‖ + 1 := by positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hdiff (ε / 2 / (CW * ‖F‖ + 1)) (by positivity))
  refine ⟨J, fun j hj => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine (hJ j hj).trans_lt ?_
  calc CW * ‖F‖ * (ε / 2 / (CW * ‖F‖ + 1)) ≤ (CW * ‖F‖ + 1) * (ε / 2 / (CW * ‖F‖ + 1)) := by
        gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- (d:graph-input) for bounded continuous tests. -/
theorem graphSum_bcf_bound (hO : OAIDivisorGraphEstimate) {h : ℕ} (hh : 1 ≤ h) {τ' : ℝ}
    (hτ1 : 1 < τ') (hτ2 : τ' < 2) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {T : ℝ} (hT : 0 < T)
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφT : ∀ x, x < -T → φ x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ),
      IsAdmissibleFamily B τ' C₀ H D →
      ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ), Tendsto N atTop atTop → (∀ j, 1 ≤ N j) →
      (∀ j n, ‖u j n‖ ≤ 1) → ∀ c' : ℝ, 0 < c' → ∀ ξ : Measure ModelPt,
      IsPointLimit (fun j => ⌊c' * N j⌋₊) (modelPoint N u t) ξ →
      ∀ R : ℝ, 0 < R → ∀ F G : ModelPt →ᵇ ℂ, (∀ ω, ‖F ω‖ ≤ R) → (∀ ω, ‖G ω‖ ≤ R) →
      ‖graphSum ξ φ B h D F G‖ ≤ R ^ 2 * (K * oaiL0 B * B ^ (-1 - oaiCstar / 2)) := by
  obtain ⟨K, hK, hev⟩ := hO h hh τ' hτ1 hτ2 C₀ hC₀ T hT
  refine ⟨K, hK, ?_⟩
  filter_upwards [hev] with B hB H D hD N u t hN hN1 hu c' hc' ξ hξ R hR F G hF hG
  set β := K * oaiL0 B * B ^ (-1 - oaiCstar / 2) with hβ
  set M : ℕ → ℕ := fun j => ⌊c' * N j⌋₊ with hMdef
  set p := modelPoint N u t with hp
  have hM : Tendsto M atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hc')
  set g : ℕ → ℕ → ℂ := fun d x =>
    ((edgeWeight B d (cutoffZ φ B d) (x : ℤ) ((x + h * d : ℕ) : ℤ) : ℝ) : ℂ) with hgdef
  set E : ℝ := ∑ d ∈ D, oaiA ^ omegaCore B d with hEdef
  have hA0 : 0 < oaiA := Real.exp_pos _
  have hE : 0 ≤ E := Finset.sum_nonneg fun d _ => by positivity
  have hg : ∀ d ∈ D, ∀ x, ‖g d x‖ ≤ E := fun d hd x => by
    rw [hgdef, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_edgeWeight_le (fun y => hφ01 _) _ _).trans
      (Finset.single_le_sum (f := fun d => oaiA ^ omegaCore B d) (fun d _ => by positivity) hd)
  have hO' : ∀ F G : ℕ → ℂ, (∀ x, ‖F x‖ ≤ 1) → (∀ x, ‖G x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ X : ℕ in atTop,
        ‖(X : ℂ)⁻¹ * ∑ x ∈ Finset.Icc 1 X, ∑ d ∈ D, F x * G (x + h * d) * g d x‖ ≤ β + δ := by
    intro F' G' hF' hG' δ hδ
    have := hB H D hD (fun d => cutoffZ φ B d)
      (fun d _ => isPermittedCutoff_cutoffZ hφ01 hφT B d) (fun _ => 1) (fun _ => by simp)
      F' G' hF' hG' δ hδ
    simpa only [one_mul] using this
  set Fs : ℕ → ℕ → ℂ := fun j x => F (p j x) / (R : ℂ) with hFs
  set Gs : ℕ → ℕ → ℂ := fun j x => G (p j x) / (R : ℂ) with hGs
  have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hFs1 : ∀ j x, ‖Fs j x‖ ≤ 1 := fun j x => by
    rw [hFs, norm_div, hRn, div_le_one hR]; exact hF _
  have hGs1 : ∀ j x, ‖Gs j x‖ ≤ 1 := fun j x => by
    rw [hGs, norm_div, hRn, div_le_one hR]; exact hG _
  -- one divisor at a time
  have hdlim : ∀ d ∈ D, Tendsto (fun j => (M j : ℂ)⁻¹ *
      ∑ x ∈ Finset.Icc 1 (M j), g d x * F (p j x) * G (p j (x + h * d))) atTop
      (𝓝 (((oaiA ^ omegaCore B d : ℝ) : ℂ) * ∫ ω, graphTerm
        (fun ω => centerF B d ω * cutoffF φ B d ω) (cutoffF φ B d) (h * d) F G ω ∂ξ)) := by
    intro d _
    have hW : Continuous fun ω => centerF B d ω * cutoffF φ B d ω :=
      (continuous_centerF B d).mul (continuous_cutoffF hφc B d)
    have hWb : ∀ ω, |centerF B d ω * cutoffF φ B d ω| ≤ centerBound B d := fun ω => by
      rw [abs_mul]
      calc |centerF B d ω| * |cutoffF φ B d ω| ≤ centerBound B d * 1 :=
            mul_le_mul (abs_centerF_le B d ω) (abs_cutoffF_le hφ01 B d ω) (abs_nonneg _)
              (centerBound_nonneg B d)
        _ = centerBound B d := mul_one _
    have := (tendsto_avg_edge hN hN1 hu hc' hξ (h * d) hW (continuous_cutoffF hφc B d) hWb
      (abs_cutoffF_le hφ01 B d) F G).const_mul ((oaiA ^ omegaCore B d : ℝ) : ℂ)
    refine this.congr fun j => ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have e := edgeWeight_modelPoint φ B d h N u t j x
    simp only [hgdef, ← e]
    push_cast
    ring
  have hL : Tendsto (fun j => (M j : ℂ)⁻¹ *
      ∑ x ∈ Finset.Icc 1 (M j), ∑ d ∈ D, Fs j x * Gs j (x + h * d) * g d x) atTop
      (𝓝 (((R : ℂ) ^ 2)⁻¹ * graphSum ξ φ B h D F G)) := by
    have := (tendsto_finsetSum D hdlim).const_mul (((R : ℂ) ^ 2)⁻¹)
    refine this.congr fun j => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [hFs, hGs, div_eq_mul_inv]
    ring
  have hmain := splice_limit_bound hE hg hO' hM hFs1 hGs1 hL
  rw [norm_mul, norm_inv, norm_pow, hRn] at hmain
  have hR2 : 0 < R ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hR2] at hmain
  exact hmain

/-! ### Bounded measurable tests -/

theorem abs_clampR_sub_le (C x y : ℝ) : |clampR C x - clampR C y| ≤ |x - y| := by
  unfold clampR
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

theorem norm_clampC_sub_le (C : ℝ) (z w : ℂ) : ‖clampC C z - clampC C w‖ ≤ 2 * ‖z - w‖ := by
  unfold clampC
  have e : (clampR C z.re : ℂ) + (clampR C z.im : ℂ) * Complex.I -
      ((clampR C w.re : ℂ) + (clampR C w.im : ℂ) * Complex.I) =
      ((clampR C z.re - clampR C w.re : ℝ) : ℂ) +
        ((clampR C z.im - clampR C w.im : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := (abs_clampR_sub_le C z.re w.re).trans
    (by simpa using Complex.abs_re_le_norm (z - w))
  have h2 := (abs_clampR_sub_le C z.im w.im).trans
    (by simpa using Complex.abs_im_le_norm (z - w))
  linarith

/-- Bounded continuous functions approximate every integrable function in `L¹`. -/
theorem exists_bcf_tendsto_L1 {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν] [ν.WeaklyRegular]
    {F : X → ℂ} (hF : Integrable F ν) :
    ∃ G : ℕ → (X →ᵇ ℂ), Tendsto (fun j => ∫ x, ‖G j x - F x‖ ∂ν) atTop (𝓝 0) := by
  have hF1 : MemLp F 1 ν := memLp_one_iff_integrable.mpr hF
  have hdense := BoundedContinuousFunction.toLp_denseRange (E := ℂ) (μ := ν) (𝕜 := ℂ) (p := 1)
    ENNReal.one_ne_top
  have hseq : ∀ j : ℕ, ∃ g : X →ᵇ ℂ,
      dist (hF1.toLp F) (BoundedContinuousFunction.toLp (E := ℂ) 1 ν ℂ g) < 1 / (j + 1) :=
    fun j => Metric.denseRange_iff.mp hdense _ _ (by positivity)
  choose G hG using hseq
  refine ⟨G, ?_⟩
  have hconv : Tendsto (fun j => BoundedContinuousFunction.toLp (E := ℂ) 1 ν ℂ (G j)) atTop
      (𝓝 (hF1.toLp F)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hG j).le
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hconv
  have hconv' : Tendsto (fun j => eLpNorm (⇑(G j) - F) 1 ν) atTop (𝓝 0) := by
    refine hconv.congr fun j => ?_
    apply eLpNorm_congr_ae
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := ℂ) 1 ν ℂ (G j),
      MemLp.coeFn_toLp hF1] with x h1 h2
    simp only [Pi.sub_apply, h1, h2]
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv'
  rw [ENNReal.toReal_zero] at h3
  refine h3.congr fun j => ?_
  simp only [Function.comp_apply]
  have hm : AEStronglyMeasurable (⇑(G j) - F) ν :=
    (G j).continuous.aestronglyMeasurable.sub hF.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm]
  exact (integral_norm_eq_lintegral_enorm hm).symm
  exact hm

theorem integral_comp_iterate_eq {ξ : Measure ModelPt} (hS : MeasurePreserving modelShift ξ ξ)
    (k : ℕ) {f : ModelPt → ℝ} (hf : AEStronglyMeasurable f ξ) :
    ∫ ω, f (modelShift^[k] ω) ∂ξ = ∫ ω, f ω ∂ξ := by
  have hSk := hS.iterate k
  rw [← integral_map hSk.measurable.aemeasurable (by rw [hSk.map_eq]; exact hf), hSk.map_eq]

/-- Continuity of the edge integral in `L¹` of the tests (bounded weights, invariance). -/
theorem tendsto_integral_graphTerm {ξ : Measure ModelPt} [IsProbabilityMeasure ξ]
    (hS : MeasurePreserving modelShift ξ ξ) {W V : ModelPt → ℝ} (hW : Measurable W)
    (hV : Measurable V) {CW : ℝ} (hWb : ∀ ω, |W ω| ≤ CW) (hVb : ∀ ω, |V ω| ≤ 1) (k : ℕ)
    {R : ℝ} {F G : ModelPt → ℂ} {Fn Gn : ℕ → ModelPt → ℂ}
    (hF : AEStronglyMeasurable F ξ) (hG : AEStronglyMeasurable G ξ)
    (hFb : ∀ᵐ ω ∂ξ, ‖F ω‖ ≤ R) (hGb : ∀ᵐ ω ∂ξ, ‖G ω‖ ≤ R)
    (hFn : ∀ n, AEStronglyMeasurable (Fn n) ξ) (hGn : ∀ n, AEStronglyMeasurable (Gn n) ξ)
    (hFnb : ∀ n ω, ‖Fn n ω‖ ≤ R) (hGnb : ∀ n ω, ‖Gn n ω‖ ≤ R)
    (hFl : Tendsto (fun n => ∫ ω, ‖Fn n ω - F ω‖ ∂ξ) atTop (𝓝 0))
    (hGl : Tendsto (fun n => ∫ ω, ‖Gn n ω - G ω‖ ∂ξ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, graphTerm W V k (Fn n) (Gn n) ω ∂ξ) atTop
      (𝓝 (∫ ω, graphTerm W V k F G ω ∂ξ)) := by
  have hSk := hS.iterate k
  have hCW : 0 ≤ CW := (abs_nonneg _).trans (hWb 0)
  have hR : 0 ≤ R := (norm_nonneg _).trans (hFnb 0 0)
  have hGS : AEStronglyMeasurable (fun ω => G (modelShift^[k] ω)) ξ :=
    hG.comp_measurePreserving hSk
  have hGSb : ∀ᵐ ω ∂ξ, ‖G (modelShift^[k] ω)‖ ≤ R := hSk.quasiMeasurePreserving.ae hGb
  have hmeas : ∀ (F' G' : ModelPt → ℂ), AEStronglyMeasurable F' ξ →
      AEStronglyMeasurable (fun ω => G' (modelShift^[k] ω)) ξ →
      AEStronglyMeasurable (graphTerm W V k F' G') ξ := fun F' G' h1 h2 => by
    unfold graphTerm
    exact ((Complex.measurable_ofReal.comp hW).aestronglyMeasurable.mul h1).mul
      ((Complex.measurable_ofReal.comp (hV.comp (hS.measurable.iterate k))).aestronglyMeasurable.mul
        h2)
  have hint : Integrable (graphTerm W V k F G) ξ := by
    refine Integrable.of_bound (hmeas F G hF hGS) (CW * R * R) ?_
    filter_upwards [hFb, hGSb] with ω h1 h2
    exact norm_graphTerm_le hWb hVb k ω h1 h2
  have hintn : ∀ n, Integrable (graphTerm W V k (Fn n) (Gn n)) ξ := fun n => by
    refine Integrable.of_bound (hmeas _ _ (hFn n) ((hGn n).comp_measurePreserving hSk))
      (CW * R * R) (Eventually.of_forall fun ω => ?_)
    exact norm_graphTerm_le hWb hVb k ω (hFnb n ω) (hGnb n _)
  have hdF : ∀ n, Integrable (fun ω => ‖Fn n ω - F ω‖) ξ := fun n => by
    refine Integrable.of_bound ((hFn n).sub hF).norm (R + R) ?_
    filter_upwards [hFb] with ω h1
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hFnb n ω) h1)
  have hdG : ∀ n, Integrable (fun ω => ‖Gn n ω - G ω‖) ξ := fun n => by
    refine Integrable.of_bound ((hGn n).sub hG).norm (R + R) ?_
    filter_upwards [hGb] with ω h1
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hGnb n ω) h1)
  have hdGS : ∀ n, Integrable (fun ω => ‖Gn n (modelShift^[k] ω) - G (modelShift^[k] ω)‖) ξ :=
    fun n => by
      refine Integrable.of_bound
        ((((hGn n).sub hG).norm).comp_measurePreserving hSk) (R + R) ?_
      filter_upwards [hGSb] with ω h1
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hGnb n _) h1)
  have hbound : ∀ n, ‖∫ ω, graphTerm W V k (Fn n) (Gn n) ω ∂ξ -
      ∫ ω, graphTerm W V k F G ω ∂ξ‖ ≤
      CW * R * ((∫ ω, ‖Fn n ω - F ω‖ ∂ξ) + ∫ ω, ‖Gn n ω - G ω‖ ∂ξ) := by
    intro n
    rw [← integral_sub (hintn n) hint]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ᵐ ω ∂ξ, ‖graphTerm W V k (Fn n) (Gn n) ω - graphTerm W V k F G ω‖ ≤
        CW * R * (‖Fn n ω - F ω‖ + ‖Gn n (modelShift^[k] ω) - G (modelShift^[k] ω)‖) := by
      filter_upwards [hFb] with ω h1
      have e : graphTerm W V k (Fn n) (Gn n) ω - graphTerm W V k F G ω =
          (W ω : ℂ) * (Fn n ω - F ω) * ((V (modelShift^[k] ω) : ℂ) * Gn n (modelShift^[k] ω)) +
          (W ω : ℂ) * F ω * ((V (modelShift^[k] ω) : ℂ) *
            (Gn n (modelShift^[k] ω) - G (modelShift^[k] ω))) := by
        unfold graphTerm; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hW' := hWb ω
      have hV' := hVb (modelShift^[k] ω)
      have hG' := hGnb n (modelShift^[k] ω)
      have a1 : |W ω| * ‖Fn n ω - F ω‖ * (|V (modelShift^[k] ω)| * ‖Gn n (modelShift^[k] ω)‖) ≤
          CW * ‖Fn n ω - F ω‖ * (1 * R) := by gcongr
      have a2 : |W ω| * ‖F ω‖ * (|V (modelShift^[k] ω)| *
          ‖Gn n (modelShift^[k] ω) - G (modelShift^[k] ω)‖) ≤
          CW * R * (1 * ‖Gn n (modelShift^[k] ω) - G (modelShift^[k] ω)‖) := by gcongr
      nlinarith [a1, a2]
    have hint2 : Integrable (fun ω => CW * R * (‖Fn n ω - F ω‖ +
        ‖Gn n (modelShift^[k] ω) - G (modelShift^[k] ω)‖)) ξ :=
      ((hdF n).add (hdGS n)).const_mul (CW * R)
    refine (integral_mono_ae ((hintn n).sub hint).norm hint2 hpt).trans_eq ?_
    rw [integral_const_mul, integral_add (hdF n) (hdGS n)]
    congr 2
    exact integral_comp_iterate_eq hS k (f := fun ω => ‖Gn n ω - G ω‖) (hdG n).1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
  have := (hFl.add hGl).const_mul (CW * R)
  simpa using this

/-- (d:graph-input): for bounded measurable tests `|F|, |G| ≤ 2` on a model limit at any height
`c' > 0`, `|∑_{d∈D} A₀^{ω_C(d)} E_{c'}[Γ_d w_d F S^{hd}(w_d G)]| ≤ 16 K L₀ B₀^{−1−c_*/2}`
for all large `B₀` and all admissible families, from OAI Proposition 10.1
(`OAIDivisorGraphEstimate`). The cutoff `w_d = φ((k_d − v)/√v)` is any continuous
`0 ≤ φ ≤ 1` vanishing below `−T`. -/
theorem graphInput_of (hO : OAIDivisorGraphEstimate) {h : ℕ} (hh : 1 ≤ h) {τ' : ℝ}
    (hτ1 : 1 < τ') (hτ2 : τ' < 2) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {T : ℝ} (hT : 0 < T)
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφT : ∀ x, x < -T → φ x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℝ in atTop, ∀ (H : ℝ) (D : Finset ℕ),
      IsAdmissibleFamily B τ' C₀ H D →
      ∀ (N : ℕ → ℕ) (u : ℕ → ℕ → ℂ) (t : ℕ → ℝ), Tendsto N atTop atTop → (∀ j, 1 ≤ N j) →
      (∀ j n, ‖u j n‖ ≤ 1) → ∀ c' : ℝ, 0 < c' → ∀ ξ : Measure ModelPt,
      IsPointLimit (fun j => ⌊c' * N j⌋₊) (modelPoint N u t) ξ →
      MeasurePreserving modelShift ξ ξ →
      ∀ F G : ModelPt → ℂ, AEStronglyMeasurable F ξ → AEStronglyMeasurable G ξ →
      (∀ᵐ ω ∂ξ, ‖F ω‖ ≤ 2) → (∀ᵐ ω ∂ξ, ‖G ω‖ ≤ 2) →
      ‖graphSum ξ φ B h D F G‖ ≤ 16 * (K * oaiL0 B * B ^ (-1 - oaiCstar / 2)) := by
  obtain ⟨K, hK, hev⟩ := graphSum_bcf_bound hO hh hτ1 hτ2 hC₀ hT hφc hφ01 hφT
  refine ⟨K, hK, ?_⟩
  filter_upwards [hev] with B hB H D hD N u t hN hN1 hu c' hc' ξ hξ hS F G hF hG hFb hGb
  have := hξ.1
  have : ξ.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure ξ
  obtain ⟨Fn, hFn⟩ := exists_bcf_tendsto_L1 (Integrable.of_bound hF 2 hFb)
  obtain ⟨Gn, hGn⟩ := exists_bcf_tendsto_L1 (Integrable.of_bound hG 2 hGb)
  -- clamped approximants, bounded by `4`
  let clampBCF : (ModelPt →ᵇ ℂ) → (ModelPt →ᵇ ℂ) := fun f =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => clampC 2 (f ω))
      ((continuous_clampC 2).comp f.continuous) 4
      (fun ω => (norm_clampC_le (by norm_num) _).trans (by norm_num))
  have hclamp_le : ∀ f : ModelPt →ᵇ ℂ, ∀ ω, ‖clampBCF f ω‖ ≤ 4 := fun f ω =>
    (norm_clampC_le (by norm_num) _).trans (by norm_num)
  have hclamp_L1 : ∀ (f : ℕ → ModelPt →ᵇ ℂ) (F' : ModelPt → ℂ), AEStronglyMeasurable F' ξ →
      (∀ᵐ ω ∂ξ, ‖F' ω‖ ≤ 2) → Tendsto (fun j => ∫ ω, ‖f j ω - F' ω‖ ∂ξ) atTop (𝓝 0) →
      Tendsto (fun j => ∫ ω, ‖clampBCF (f j) ω - F' ω‖ ∂ξ) atTop (𝓝 0) := by
    intro f F' hF' hF'b hlim
    have hint1 : ∀ j, Integrable (fun ω => ‖f j ω - F' ω‖) ξ := fun j => by
      refine Integrable.of_bound ((f j).continuous.aestronglyMeasurable.sub hF').norm
        (‖f j‖ + 2) ?_
      filter_upwards [hF'b] with ω h1
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add ((f j).norm_coe_le_norm ω) h1)
    refine squeeze_zero (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
      (by simpa using hlim.const_mul 2)
    rw [← integral_const_mul]
    refine integral_mono_ae ?_ ((hint1 j).const_mul 2) ?_
    · refine Integrable.of_bound ((clampBCF (f j)).continuous.aestronglyMeasurable.sub
        hF').norm (4 + 2) ?_
      filter_upwards [hF'b] with ω h1
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hclamp_le _ ω) h1)
    · filter_upwards [hF'b] with ω h1
      show ‖clampC 2 (f j ω) - F' ω‖ ≤ 2 * ‖f j ω - F' ω‖
      conv_lhs => rw [← clampC_of_norm_le h1]
      exact norm_clampC_sub_le 2 _ _
  have hFl := hclamp_L1 Fn F hF hFb hFn
  have hGl := hclamp_L1 Gn G hG hGb hGn
  -- convergence of the graph sums
  have hconv : Tendsto (fun j => graphSum ξ φ B h D (clampBCF (Fn j)) (clampBCF (Gn j))) atTop
      (𝓝 (graphSum ξ φ B h D F G)) := by
    unfold graphSum graphSumW
    refine tendsto_finsetSum D fun d _ => Tendsto.const_mul _ ?_
    have hWb : ∀ ω, |centerF B d ω * cutoffF φ B d ω| ≤ centerBound B d := fun ω => by
      rw [abs_mul]
      calc |centerF B d ω| * |cutoffF φ B d ω| ≤ centerBound B d * 1 :=
            mul_le_mul (abs_centerF_le B d ω) (abs_cutoffF_le hφ01 B d ω) (abs_nonneg _)
              (centerBound_nonneg B d)
        _ = centerBound B d := mul_one _
    exact tendsto_integral_graphTerm hS
      ((continuous_centerF B d).mul (continuous_cutoffF hφc B d)).measurable
      (continuous_cutoffF hφc B d).measurable hWb (abs_cutoffF_le hφ01 B d) (h * d) (R := 4)
      hF hG (hFb.mono fun ω h => h.trans (by norm_num))
      (hGb.mono fun ω h => h.trans (by norm_num))
      (fun j => (clampBCF (Fn j)).continuous.aestronglyMeasurable)
      (fun j => (clampBCF (Gn j)).continuous.aestronglyMeasurable)
      (fun j => hclamp_le _) (fun j => hclamp_le _) hFl hGl
  have hbd : ∀ j, ‖graphSum ξ φ B h D (clampBCF (Fn j)) (clampBCF (Gn j))‖ ≤
      16 * (K * oaiL0 B * B ^ (-1 - oaiCstar / 2)) := fun j => by
    have := hB H D hD N u t hN hN1 hu c' hc' ξ hξ 4 (by norm_num) (clampBCF (Fn j))
      (clampBCF (Gn j)) (hclamp_le _) (hclamp_le _)
    norm_num at this ⊢
    exact this
  exact le_of_tendsto hconv.norm (Eventually.of_forall hbd)

end

end GelfondSarnak.Morphic
