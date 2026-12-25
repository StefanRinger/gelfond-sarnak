import GelfondSarnak.PisotNumeration.CCharSampling
import GelfondSarnak.PisotNumeration.CSmp3Mass
import GelfondSarnak.PisotNumeration.CTorFourier

/-!
# The abstract assembly of one local representation

Paper, proof of Proposition `c:arithmetic-sampling`: "For each terminal change delete the `y`
within `2Y^{3τ}` of it … On the retained set the positive terminal word … is constant under
all ensuing translations … Unused upper labels are assigned the constant value one", together
with the replacement of the original upper words by their grid readings before translating.

* `csmp4Restrict`, `csmp4_plh_restrict`: deleting atoms (setting their masses to zero) keeps
  the four tests;
* `csmp4Empty`, `csmp4_plh_empty`: the empty data measure satisfies the four tests;
* `csmp4_data_sum`: complex sums over the data are sums over the atoms;
* `csmp4_rep_core`: if the grid version `G̃` of the summand factorizes on all translates of the
  retained atoms as (terminal constant) × (the integrand of the original `(x,t)`-mean), then the
  normalized sum of the actual summand `G` admits the local representation with error
  `(translation error) + 2 #{G ≠ G̃}/Y + W_max #(deleted)/Y`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-! ### Restricted and empty data -/

/-- The data measure with the masses of the atoms outside `keep` set to zero. -/
def csmp4Restrict {sh : CSampLocalShape β} (data : CSampLocalData sh)
    (keep : Fin data.count → Prop) [DecidablePred keep] : CSampLocalData sh where
  count := data.count
  mass ι := if keep ι then data.mass ι else 0
  mass_nonneg ι := by
    split_ifs
    · exact data.mass_nonneg ι
    · exact le_rfl
  datum := data.datum

theorem csmp4_restrict_mass_le {sh : CSampLocalShape β} (data : CSampLocalData sh)
    (keep : Fin data.count → Prop) [DecidablePred keep] (ι : Fin data.count) :
    (csmp4Restrict data keep).mass ι ≤ data.mass ι := by
  show (if keep ι then data.mass ι else 0) ≤ data.mass ι
  split_ifs
  · exact le_rfl
  · exact data.mass_nonneg ι

theorem csmp4_restrict_pos {sh : CSampLocalShape β} (data : CSampLocalData sh)
    (keep : Fin data.count → Prop) [DecidablePred keep] {ι : Fin data.count}
    (h : 0 < (csmp4Restrict data keep).mass ι) : 0 < data.mass ι :=
  lt_of_lt_of_le h (csmp4_restrict_mass_le data keep ι)

/-- Deleting atoms keeps the four tests. -/
theorem csmp4_plh_restrict {c : Fld β} {sh : CSampLocalShape β} {ε N : ℝ}
    {data : CSampLocalData sh} (h : PisotLocalHypotheses c sh ε N data)
    (keep : Fin data.count → Prop) [DecidablePred keep] :
    PisotLocalHypotheses c sh ε N (csmp4Restrict data keep) where
  mass_le := le_trans (Finset.sum_le_sum fun ι _ => csmp4_restrict_mass_le data keep ι)
    h.mass_le
  root ι hι := h.root ι (csmp4_restrict_pos data keep hι)
  affine ι hι := h.affine ι (csmp4_restrict_pos data keep hι)
  slope := by
    obtain ⟨bad, hb, hg⟩ := h.slope
    exact ⟨bad, le_trans (Finset.sum_le_sum fun ι _ => csmp4_restrict_mass_le data keep ι) hb,
      fun ι hι hnb => hg ι (csmp4_restrict_pos data keep hι) hnb⟩
  offset := by
    intro j hj
    obtain ⟨ν, hν, hdom⟩ := h.offset j hj
    refine ⟨ν, hν, fun S hS => le_trans ?_ (hdom S hS)⟩
    unfold csampOffsetMass
    refine Finset.sum_le_sum fun ι _ => ?_
    refine mul_le_mul_of_nonneg_right (csmp4_restrict_mass_le data keep ι) ?_
    unfold cupRealMean
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => ?_)
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The empty data measure. -/
def csmp4Empty (sh : CSampLocalShape β) : CSampLocalData sh where
  count := 0
  mass _ := 0
  mass_nonneg _ := le_rfl
  datum ι := ι.elim0

/-- The empty data measure satisfies the four tests. -/
theorem csmp4_plh_empty (c : Fld β) (sh : CSampLocalShape β) (ε N : ℝ)
    (hmass : 0 ≤ sh.massBound) (hsl : 0 ≤ sh.slopeBound) (hCdom : 0 ≤ sh.Cdom)
    (hC₁ : 0 ≤ sh.C₁) (hCF : 0 ≤ sh.CF) (hQ : 0 < csampQ β ε N) :
    PisotLocalHypotheses c sh ε N (csmp4Empty sh) where
  mass_le := by simpa [csmp4Empty] using hmass
  root ι := ι.elim0
  affine ι := ι.elim0
  slope := ⟨∅, by
    simp only [Finset.sum_empty]
    exact mul_nonneg hsl (Real.rpow_nonneg hQ.le _), fun ι => ι.elim0⟩
  offset := by
    intro j _
    refine ⟨volume, ⟨inferInstance, fun k hk _ => ?_⟩, fun S _ => ?_⟩
    · rw [ctorTor_integral_mFourier, if_neg hk, norm_zero]
      exact mul_nonneg hCF (Real.rpow_nonneg hQ.le _)
    · unfold csampOffsetMass
      simp only [csmp4Empty, Finset.univ_eq_empty, Finset.sum_empty]
      exact add_nonneg (mul_nonneg hCdom ENNReal.toReal_nonneg)
        (mul_nonneg hC₁ (Real.rpow_nonneg hQ.le _))

/-- Complex sums over the data indices are sums over the atoms. -/
theorem csmp4_data_sum {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (Jg : Finset ℤ) (U : ℕ)
    (Y : ℝ) (hY : 0 ≤ Y) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u) (H : ℤ × ℕ → ℂ) :
    ∑ ι, ((csmp2Data pp Jg U Y hY w hw).mass ι : ℂ) * H (csmp2Atom Jg U ι).1 =
      (Y : ℂ)⁻¹ * ∑ y ∈ Jg, cupMean U (fun u => (w y u : ℂ) * H (y, u.toNat)) := by
  have h := csmp2_sum_atoms Jg U (fun p => ((w p.1 p.2 / (Y * U) : ℝ) : ℂ) * H p)
  simp only at h
  change ∑ ι, ((w (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2 / (Y * U) : ℝ) : ℂ) *
    H (csmp2Atom Jg U ι).1 = _
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold cupMean
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Int.toNat_natCast]
  push_cast
  ring

/-! ### The integrand of the original mean -/

/-- The integrand of `cupOriginalMean` at `(x, t)`. -/
def csmp4Integrand {ι : Type} [Fintype ι] {ng nS d : ℕ} (dst : ℕ)
    (tw : MvPolynomial (Fin 2) ℝ) (P : Fin ng → Fin nS → Polynomial ℝ) (grp : ι → Fin ng)
    (v : ι → Fin d → ℝ) (f : ι → Fin nS → (Fin d → ℝ) → ℂ)
    (Fl : Fin ng → Fin nS → ℝ → ℂ) (x t : ℤ) : ℂ :=
  e (MvPolynomial.eval ![(x : ℝ), (t : ℝ)] tw) *
    (∏ i, ∏ j, Fl i j ((P i j).eval ((x : ℝ) + dst * t))) *
    ∏ b, ∏ j, f b j (fun m => (P (grp b) j).eval ((x : ℝ) + dst * t) * v b m)

theorem csmp4_cupOriginalMean_eq {ι : Type} [Fintype ι] {ng nS d : ℕ} (N2 T dst : ℕ)
    (tw : MvPolynomial (Fin 2) ℝ) (P : Fin ng → Fin nS → Polynomial ℝ) (grp : ι → Fin ng)
    (v : ι → Fin d → ℝ) (f : ι → Fin nS → (Fin d → ℝ) → ℂ)
    (Fl : Fin ng → Fin nS → ℝ → ℂ) :
    cupOriginalMean N2 T dst tw P grp v f Fl =
      cupMean N2 (fun x => cupMean T (fun t => csmp4Integrand dst tw P grp v f Fl x t)) :=
  rfl

/-- A mean of values bounded by `B ≥ 0` is bounded by `B`. -/
theorem csmp4_norm_cupMean_le {M : ℕ} {f : ℤ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n : ℕ, 1 ≤ n → n ≤ M → ‖f n‖ ≤ B) : ‖cupMean M f‖ ≤ B := by
  unfold cupMean
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp [hB]
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (M : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 M, f n‖ ≤ (M : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 M, B := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun n hn => ?_)) (by positivity)
        rw [Finset.mem_Icc] at hn
        exact hf n hn.1 hn.2
    _ = B := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp

/-- The local mean of a function bounded by one is bounded by the supremum of the weight. -/
theorem csmp4_norm_localMean_le {U N2 T D : ℕ} {Wt : ℤ → ℝ} {F : ℤ → ℂ} {Wmax : ℝ}
    (hW0 : ∀ u, 0 ≤ Wt u) (hW : ∀ u, Wt u ≤ Wmax) (hF : ∀ z, ‖F z‖ ≤ 1) (y : ℤ) :
    ‖csampLocalMean U N2 T D Wt F y‖ ≤ Wmax := by
  have hWm : 0 ≤ Wmax := (hW0 0).trans (hW 0)
  unfold csampLocalMean
  refine csmp4_norm_cupMean_le hWm fun u _ _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 _)]
  have h1 : ‖cupMean N2 fun x => cupMean T fun t => F (y + x + (D : ℤ) * u * t)‖ ≤ 1 :=
    csmp4_norm_cupMean_le zero_le_one fun x _ _ =>
      csmp4_norm_cupMean_le zero_le_one fun t _ _ => hF _
  calc Wt u * ‖cupMean N2 fun x => cupMean T fun t => F (y + x + (D : ℤ) * u * t)‖
      ≤ Wt u * 1 := mul_le_mul_of_nonneg_left h1 (hW0 _)
    _ ≤ Wmax := by rw [mul_one]; exact hW _

/-! ### The assembly -/

/-- Paper: c:arithmetic-sampling, assembly of one local representation. If on all translates
`y + x + D_* u t` of every retained atom `(y, u)` (`y ∉ E`) the grid version `G̃` of the summand
is the terminal constant `term y` times the integrand of the original mean, then
`Y^{-1} ∑_{y ∈ J} G(y)` admits the local representation with error
`e₀ + 2 #{G ≠ G̃}/Y + W_max #(E ∩ J)/Y`, where `e₀` is the translation error. -/
theorem csmp4_rep_core {c : Fld β} {sh : CSampLocalShape β} {ε N : ℝ} {k : ℕ} {θ : ℕ → ℝ}
    {en : Fin sh.nS → ℕ} {Y : ℝ} (hY : 0 ≤ Y) (hY1 : 0 < Y) (pp : CSmp2Poly sh) (A₀ : ℤ)
    (hA₀ : 0 ≤ A₀) (L : ℕ) (bad E : Finset ℤ) (U : ℕ) (w : ℤ → ℤ → ℝ) (hw : ∀ y u, 0 ≤ w y u)
    {Wmax : ℝ} (hWmax : ∀ y u, w y u ≤ Wmax)
    (hPLH : PisotLocalHypotheses c sh ε N (csmp2Data pp (csmp3Jg A₀ L bad) U Y hY w hw))
    (Gt : ℤ → ℂ) (hGt : ∀ z, ‖Gt z‖ ≤ 1) {e₀ : ℝ}
    (htr : ‖(Y : ℂ)⁻¹ * intervalSum A₀ L Gt - (Y : ℂ)⁻¹ *
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          csampLocalMean U ⌊N ^ 2⌋₊ (csampT β ε N) pp.Dst (w (A₀ + n)) Gt (A₀ + n)‖ ≤ e₀)
    (term : ℤ → ℂ) (hterm : ∀ y, ‖term y‖ ≤ 1)
    (tw : ℤ → ℕ → MvPolynomial (Fin 2) ℝ) (htw : ∀ y u, (tw y u).totalDegree ≤ k)
    (f : Fin sh.ng × Fin (clocUpperCount sh ε N) → Fin sh.nS → (Fin (dimP β) → ℝ) → ℂ)
    (hf : ∀ b j, CUpGridFunction (dimP β) ⌈csampQ β ε N ^ (10 : ℕ)⌉₊ (f b j) ∧
      ∀ y, ‖f b j y‖ ≤ 1)
    (hprod : ∀ y ∈ csmp3Jg A₀ L bad, y ∉ E → ∀ u : ℕ, 1 ≤ u → u ≤ U →
      ∀ x : ℕ, 1 ≤ x → x ≤ ⌊N ^ 2⌋₊ → ∀ t : ℕ, 1 ≤ t → t ≤ csampT β ε N →
      Gt (y + (x : ℤ) + (pp.Dst : ℤ) * (u : ℤ) * (t : ℤ)) = term y *
        csmp4Integrand (pp.Dst * u) (tw y u)
          (fun i j => csmp2PolyX sh.s pp.a pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
          Prod.fst (clocUpperV c ε N) f
          (fun i j => ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i) x t)
    (G : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) :
    CCharLocalRep c sh ε N k θ en Y G ((Finset.range L).image (fun n : ℕ => (A₀ + n).toNat))
      (e₀ + 2 * (((Finset.range L).filter
          (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card : ℝ) / Y +
        Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y) := by
  classical
  set Jg := csmp3Jg A₀ L bad with hJg
  set D0 := csmp2Data pp Jg U Y hY w hw with hD0
  set keep : Fin D0.count → Prop := fun ι => (csmp2Atom Jg U ι).1.1 ∉ E with hkeep
  set Fl : Fin sh.ng → Fin sh.nS → ℝ → ℂ :=
    fun i j => ccharLowerValue c sh ε N (ccharSign i * θ (en j)) i with hFl
  set OMf : ℤ → ℕ → ℂ := fun y u => cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (pp.Dst * u)
    (tw y u) (fun i j => csmp2PolyX sh.s pp.a pp.Bp (pp.mm i) (pp.jj j) (pp.bsh (pp.jj j)) y)
    Prod.fst (clocUpperV c ε N) f Fl with hOMf
  set LM : ℤ → ℂ := fun y =>
    csampLocalMean U ⌊N ^ 2⌋₊ (csampT β ε N) pp.Dst (w y) Gt y with hLM
  refine ⟨csmp4Restrict D0 keep, csmp4_plh_restrict hPLH keep,
    fun ι => tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2, fun ι => htw _ _,
    fun _ => f, fun _ b j => hf b j, fun ι => term (csmp2Atom Jg U ι).1.1, fun ι => hterm _, ?_⟩
  -- the data side
  have hS4 : ∑ ι, ((csmp4Restrict D0 keep).mass ι : ℂ) * term (csmp2Atom Jg U ι).1.1 *
      cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) ((csmp4Restrict D0 keep).datum ι).step
        (tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2) ((csmp4Restrict D0 keep).datum ι).P
        Prod.fst (clocUpperV c ε N) f Fl =
      (Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y) := by
    have h1 : ∀ ι : Fin D0.count, ((csmp4Restrict D0 keep).mass ι : ℂ) *
        term (csmp2Atom Jg U ι).1.1 *
        cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) ((csmp4Restrict D0 keep).datum ι).step
          (tw (csmp2Atom Jg U ι).1.1 (csmp2Atom Jg U ι).1.2) ((csmp4Restrict D0 keep).datum ι).P
          Prod.fst (clocUpperV c ε N) f Fl =
        (D0.mass ι : ℂ) * (fun p : ℤ × ℕ => if p.1 ∈ E then (0 : ℂ) else term p.1 * OMf p.1 p.2)
          (csmp2Atom Jg U ι).1 := by
      intro ι
      show ((if keep ι then D0.mass ι else 0 : ℝ) : ℂ) * _ * _ = _
      by_cases hι : (csmp2Atom Jg U ι).1.1 ∈ E
      · have : ¬ keep ι := fun h => h hι
        simp only [if_neg this, if_pos hι, Complex.ofReal_zero, zero_mul, mul_zero]
      · have : keep ι := hι
        simp only [if_pos this, if_neg hι]
        rw [mul_assoc]
        rfl
    refine (Finset.sum_congr rfl fun ι _ => h1 ι).trans ?_
    refine (csmp4_data_sum pp Jg U Y hY w hw
      (fun p : ℤ × ℕ => if p.1 ∈ E then (0 : ℂ) else term p.1 * OMf p.1 p.2)).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases hyE : y ∈ E
    · simp only [if_pos hyE, mul_zero]
      unfold cupMean
      simp
    · simp only [if_neg hyE]
      simp only [hLM]
      unfold csampLocalMean
      unfold cupMean
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_Icc] at hu
      simp only [Int.toNat_natCast]
      congr 1
      simp only [hOMf]
      rw [csmp4_cupOriginalMean_eq]
      unfold cupMean
      rw [← mul_assoc, mul_comm (term y), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_Icc] at hx
      rw [← mul_assoc, mul_comm (term y), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      rw [hprod y hy hyE u hu.1 hu.2 x hx.1 hx.2 t ht.1 ht.2]
  -- the translation side
  have hS3 : ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
      csampLocalMean U ⌊N ^ 2⌋₊ (csampT β ε N) pp.Dst (w (A₀ + n)) Gt (A₀ + n) =
      ∑ y ∈ Jg, LM y := (csmp3Jg_sum A₀ L bad LM).symm
  have hY0 : ‖(Y : ℂ)⁻¹‖ = Y⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hY]
  -- deletion cost
  have hdel : ‖(Y : ℂ)⁻¹ * ∑ y ∈ Jg, LM y - (Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y)‖ ≤
      Wmax * (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) / Y := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, hY0]
    have he : ∑ y ∈ Jg, (LM y - if y ∈ E then 0 else LM y) = ∑ y ∈ Jg.filter (· ∈ E), LM y := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [he]
    have hWm : 0 ≤ Wmax := (hw 0 0).trans (hWmax 0 0)
    have hcard : (Jg.filter (· ∈ E)).card ≤
        ((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card := by
      have hsub : Jg.filter (· ∈ E) ⊆
          ((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).image
            (fun n : ℕ => A₀ + n) := by
        intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨n, hn, -, rfl⟩ := csmp3Jg_mem hy.1
        exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hy.2⟩,
          rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hcard' : ((Jg.filter (· ∈ E)).card : ℝ) ≤
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) := by
      exact_mod_cast hcard
    calc Y⁻¹ * ‖∑ y ∈ Jg.filter (· ∈ E), LM y‖
        ≤ Y⁻¹ * ∑ _y ∈ Jg.filter (· ∈ E), Wmax := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun y _ => ?_)) (by positivity)
          exact csmp4_norm_localMean_le (hw y) (hWmax y) hGt y
      _ = Y⁻¹ * (((Jg.filter (· ∈ E)).card : ℝ) * Wmax) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Y⁻¹ * ((((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ E)).card : ℝ) *
            Wmax) := by gcongr
      _ = _ := by field_simp
  -- replacement cost
  have hrep : ‖(Y : ℂ)⁻¹ * ∑ y ∈ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat), G y -
      (Y : ℂ)⁻¹ * intervalSum A₀ L Gt‖ ≤ 2 * (((Finset.range L).filter
          (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n))).card : ℝ) / Y := by
    rw [Finset.sum_image (fun a _ b _ h => by
      have : (A₀ + (a : ℤ)).toNat = (A₀ + (b : ℤ)).toNat := h
      omega)]
    unfold intervalSum
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, hY0]
    have he : ∑ n ∈ Finset.range L, (G (A₀ + (n : ℤ)).toNat - Gt (A₀ + n)) =
        ∑ n ∈ (Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n)),
          (G (A₀ + (n : ℤ)).toNat - Gt (A₀ + n)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with h
      · rfl
      · push Not at h; rw [h, sub_self]
    rw [he]
    calc Y⁻¹ * ‖∑ n ∈ (Finset.range L).filter (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n)),
          (G (A₀ + (n : ℤ)).toNat - Gt (A₀ + n))‖
        ≤ Y⁻¹ * ∑ _n ∈ (Finset.range L).filter
            (fun n : ℕ => G (A₀ + n).toNat ≠ Gt (A₀ + n)), (2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun n _ => ?_)) (by positivity)
          calc ‖G (A₀ + (n : ℤ)).toNat - Gt (A₀ + n)‖ ≤ ‖G (A₀ + (n : ℤ)).toNat‖ +
                ‖Gt (A₀ + n)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (hG _) (hGt _)
            _ = 2 := by norm_num
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  rw [hS4]
  rw [hS3] at htr
  have t1 := norm_sub_le_norm_sub_add_norm_sub
    ((Y : ℂ)⁻¹ * ∑ y ∈ (Finset.range L).image (fun n : ℕ => (A₀ + n).toNat), G y)
    ((Y : ℂ)⁻¹ * intervalSum A₀ L Gt) ((Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y))
  have t2 := norm_sub_le_norm_sub_add_norm_sub ((Y : ℂ)⁻¹ * intervalSum A₀ L Gt)
    ((Y : ℂ)⁻¹ * ∑ y ∈ Jg, LM y) ((Y : ℂ)⁻¹ * ∑ y ∈ Jg, (if y ∈ E then 0 else LM y))
  linarith [hrep, htr, hdel]

end GelfondSarnak.PisotNumeration
