import GelfondSarnak.PisotResidues.ResGenAux
import GelfondSarnak.PisotNumeration.CTermTableModes
import GelfondSarnak.PisotNumeration.CRankGood

/-!
# The formula (c:pisot-resonance-formula) for a generic reading

Paper, proof of Proposition `c:pisot-resonance`: "This is a finite piecewise-constant reading
of `x`. [...] The proof of Lemma c:marker-failure, with just the first marker test, bounds
integer failures by `O(XH^{−c₄})` [...]. Lemma c:ray-tori and Lemma c:table-modes now give
(c:pisot-resonance-formula)."

`res_formula_gen`: for a reading `Rd` with the torus property (`ResTorusReading`), agreement on
success (`ResAgrees`), the piecewise property on the common torus (`ResPiecewise`) and the
failure bound (`ResFailure`), and the common-torus representation of the torus points of the
inputs `P(n + j) + b_j` (`RgPointRep`, from Lemma `c:ray-tori`), the formula `ResFormula`
holds. Proof: on the good inputs (no marker failure at any position, `P(n + j) + b_j ≥ 0`) the
residue word is the indicator `f_u(t_n)` of the class set on the common torus at the parameter
`t_n = cTermParam n`; the bad inputs cost `O(X^{1−εc₄} log X)`; Lemma `c:table-modes`
(`cTermTableModes_holds`) replaces `∑_{n ≡ u} h(n) f_u(t_n)` by `H_{w,u}(a) ∑_{n ≡ u} h(n)` with
`H_{w,u}(a)` the Haar measure of the class set (`rg_haar_indicator`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration GelfondSarnak.Targets MeasureTheory Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Paper: c:ray-tori, (c:common-torus): the torus point of the input `P(n + j) + b_j`, for
`n ≡ u (mod T)`, is the common-torus point `x_{j,u}(t_n)` up to an integer vector. -/
def RgPointRep (Rd : ResReading β) (Cβc : ℕ) : Prop :=
  ∀ P : Polynomial ℚ, IntegerValued P → 1 ≤ P.natDegree →
  ∀ (w : ℕ) (a : Fin (dimP β) → ℤ) (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
    ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree w) a U →
  ∀ (b : ℕ → ℕ) (j u n : ℕ),
    n ≡ u [MOD resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)] →
    ∃ zv : Fin (dimP β) → ℤ,
      cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ) =
        resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u
          (cTermParam β P.natDegree (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) n) +
          fun k => (zv k : ℝ)

/-- The weight bound `|h(n)| ≤ 1 + log 2X` for `n ≤ X`. -/
theorem rg_weight_le {X : ℝ} (hX : 1 ≤ X) (wt : ArithmeticWeight) {n : ℕ} (hn : (n : ℝ) ≤ X) :
    |wt.value n| ≤ 1 + Real.log (2 * X) := by
  have h := cterm_weight_norm_le hX wt n (by linarith)
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

open Classical in
/-- The class set of the common torus. -/
def rgClassSet (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g : ℕ) (tgt : ℕ → ℤ) (w u : ℕ) : Set (Fin P.natDegree × Fin (dimP β - 1) → ℝ) :=
  {t | ∀ j ∈ S, ((Rd.read P.natDegree w
        (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u t)).val : ℤ) ≡ tgt j [ZMOD g]}

open Classical in
/-- Its indicator `f_u`. -/
def rgF (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g : ℕ) (tgt : ℕ → ℤ) (w : ℕ) : ℕ → (Fin P.natDegree × Fin (dimP β - 1) → ℝ) → ℂ :=
  fun u t => if t ∈ rgClassSet Rd Cβc a U P S b g tgt w u then 1 else 0

theorem rg_F_norm (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g : ℕ) (tgt : ℕ → ℤ) (w u : ℕ) (t : Fin P.natDegree × Fin (dimP β - 1) → ℝ) :
    ‖rgF Rd Cβc a U P S b g tgt w u t‖ ≤ 1 := by
  unfold rgF
  split_ifs <;> simp

open Classical in
/-- The indicator `f_u` is constant off at most `|S| H^{C_S}` hyperplanes. -/
theorem rg_F_piecewise (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g : ℕ) (tgt : ℕ → ℤ) (w u : ℕ) {N : ℝ}
    (hpw : ∀ j ∈ S, CTermPiecewise (fun t => (((Rd.read P.natDegree w
      (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u t)).val : ℕ) : ℂ)) N) :
    CTermPiecewise (rgF Rd Cβc a U P S b g tgt w u) (S.card * N) := by
  have hfac : ∀ j ∈ S, CTermPiecewise (fun t =>
      if ((Rd.read P.natDegree w (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u t)).val :
        ℤ) ≡ tgt j [ZMOD g] then (1 : ℂ) else 0) N := by
    intro j hj
    refine rg_pw_of_det (hpw j hj) fun t t' h => ?_
    have h' := Nat.cast_injective h
    rw [h']
  have hprod := rg_pw_prod S _ hfac
  refine rg_pw_of_det hprod fun t t' h => ?_
  have e : ∀ t, rgF Rd Cβc a U P S b g tgt w u t = ∏ j ∈ S,
      (if ((Rd.read P.natDegree w (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u t)).val :
        ℤ) ≡ tgt j [ZMOD g] then (1 : ℂ) else 0) := by
    intro t
    rw [Finset.prod_boole]
    unfold rgF rgClassSet
    rw [Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  rw [e, e]
  exact h

/-- The Haar measure of the class set is the class probability `H_{w,u}(a)`. -/
theorem rg_F_haar (Rd : ResReading β) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g : ℕ) (tgt : ℕ → ℤ) (w u : ℕ) {N : ℝ}
    (hpw : CTermPiecewise (rgF Rd Cβc a U P S b g tgt w u) N) :
    cTermHaar (rgF Rd Cβc a U P S b g tgt w u) =
      ((resClassProb Rd Cβc a U P S b g tgt w u : ℝ) : ℂ) := by
  classical
  unfold rgF at hpw ⊢
  rw [rg_haar_indicator _ hpw]
  rfl

/-- On a good input the residue word is the class indicator at the common-torus parameter. -/
theorem rg_good (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) (hDz : 0 < Rd.Dz)
    (hpt : RgPointRep Rd Cβc) (htor : ResTorusReading Rd) {P : Polynomial ℚ}
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (S : Finset ℕ) {g : ℕ} (hgD : g ∣ Rd.Dz)
    {w : ℕ}
    (hagw : ∀ v : ℕ, Rd.succ P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) v) →
      Rd.read P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) v) =
        ((z v : ℤ) : ZMod Rd.Dz))
    {a : Fin (dimP β) → ℤ} {U : Fin (dimP β) → Fin (dimP β - 1) → ℤ}
    (hrep : ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree w) a U) (b : ℕ → ℕ) (tgt : ℕ → ℤ)
    (n : ℕ) (hV : ∀ j ∈ S, 0 ≤ intEval P (n + j) + b j)
    (hsucc : ∀ j ∈ S, Rd.succ P.natDegree w
      (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ))) :
    ((∏ j ∈ S, (if z (intEval P (n + j) + b j) ≡ tgt j [ZMOD g] then (1 : ℝ) else 0) : ℝ) :
        ℂ) =
      rgF Rd Cβc a U P S b g tgt w (n % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w))
        (cTermParam β P.natDegree (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) n) := by
  classical
  have : NeZero Rd.Dz := ⟨hDz.ne'⟩
  set T := resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) with hT
  have hiff : ∀ j ∈ S, (((Rd.read P.natDegree w (resTorusPt Rd Cβc a U P b
      (cTermR β P.natDegree w) j (n % T) (cTermParam β P.natDegree T n))).val : ℤ) ≡ tgt j
      [ZMOD g] ↔ z (intEval P (n + j) + b j) ≡ tgt j [ZMOD g]) := by
    intro j hj
    obtain ⟨zv, hzv⟩ := hpt P hPint hP1 w a U hrep b j (n % T) n (Nat.mod_modEq n T).symm
    set V := intEval P (n + j) + b j with hVdef
    have hV0 := hV j hj
    have hVn : ((V : ℤ) : ℝ) = ((V.toNat : ℕ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hV0]
    have hread : Rd.read P.natDegree w (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j
        (n % T) (cTermParam β P.natDegree T n)) = ((z V : ℤ) : ZMod Rd.Dz) := by
      rw [← (htor _ _ _ zv).1, ← hzv, hVn, hagw V.toNat (by rw [← hVn]; exact hsucc j hj),
        Int.toNat_of_nonneg hV0]
    rw [hread, ZMod.val_intCast]
    have hm : z V % (Rd.Dz : ℤ) ≡ z V [ZMOD g] :=
      Int.ModEq.of_dvd (by exact_mod_cast hgD) (Int.mod_modEq _ _)
    exact ⟨fun h => hm.symm.trans h, fun h => hm.trans h⟩
  rw [Finset.prod_boole]
  unfold rgF rgClassSet
  rw [Set.mem_ofPred_eq]
  by_cases h : ∀ j ∈ S, z (intEval P (n + j) + b j) ≡ tgt j [ZMOD g]
  · have h' : ∀ j ∈ S, (((Rd.read P.natDegree w (resTorusPt Rd Cβc a U P b
        (cTermR β P.natDegree w) j (n % T) (cTermParam β P.natDegree T n))).val : ℤ) ≡ tgt j
        [ZMOD g]) := fun j hj => (hiff j hj).2 (h j hj)
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h'),
      Complex.ofReal_one]
  · have h' : ¬ ∀ j ∈ S, (((Rd.read P.natDegree w (resTorusPt Rd Cβc a U P b
        (cTermR β P.natDegree w) j (n % T) (cTermParam β P.natDegree T n))).val : ℤ) ≡ tgt j
        [ZMOD g]) := fun h'' => h fun j hj => (hiff j hj).1 (h'' j hj)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h'),
      Complex.ofReal_zero]

theorem rg_sub_le_one {x y : ℂ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) : ‖x - y‖ ≤ 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

open Classical in
/-- The bad inputs (marker failure at some position, or `n < n₀`) cost at most
`(1 + log 2X)(n₀ + ∑_j #failures_j)`. -/
theorem rg_bad_bound (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) (hDz : 0 < Rd.Dz)
    (hpt : RgPointRep Rd Cβc) (htor : ResTorusReading Rd) {P : Polynomial ℚ}
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) {n0 : ℕ}
    (hn0 : ∀ n, n0 ≤ n → 0 ≤ intEval P n) (S : Finset ℕ) {g : ℕ} (hgD : g ∣ Rd.Dz)
    {w : ℕ}
    (hagw : ∀ v : ℕ, Rd.succ P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) v) →
      Rd.read P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) v) =
        ((z v : ℤ) : ZMod Rd.Dz))
    {a : Fin (dimP β) → ℤ} {U : Fin (dimP β) → Fin (dimP β - 1) → ℤ}
    (hrep : ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree w) a U) (b : ℕ → ℕ) (tgt : ℕ → ℤ)
    {X : ℝ} (hX : 1 ≤ X) (wt : ArithmeticWeight) {lo up : ℕ} (hlo : 1 ≤ lo) (hup : (up : ℝ) ≤ X) :
    ‖((resCount z P S b g tgt wt lo up : ℝ) : ℂ) - ∑ n ∈ Finset.Icc lo up, (wt.value n : ℂ) *
        rgF Rd Cβc a U P S b g tgt w (n % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w))
          (cTermParam β P.natDegree (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) n)‖ ≤
      (1 + Real.log (2 * X)) * (n0 + ∑ j ∈ S, (((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
        ¬ Rd.succ P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w)
          ((intEval P (n + j) + b j : ℤ) : ℝ))).card : ℝ)) := by
  set T := resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) with hT
  set L := 1 + Real.log (2 * X) with hL
  have hL0 : 0 ≤ L := by
    have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    linarith
  set good : ℕ → Prop := fun n => n0 ≤ n ∧ ∀ j ∈ S, Rd.succ P.natDegree w
      (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ))
    with hgood
  set d : ℕ → ℂ := fun n => ((∏ j ∈ S, (if z (intEval P (n + j) + b j) ≡ tgt j [ZMOD g]
      then (1 : ℝ) else 0) : ℝ) : ℂ) - rgF Rd Cβc a U P S b g tgt w (n % T)
        (cTermParam β P.natDegree T n) with hd
  have hdgood : ∀ n, good n → d n = 0 := by
    intro n hn
    simp only [hd]
    rw [rg_good Rd z Cβc hDz hpt htor hPint hP1 S hgD hagw hrep b tgt n
      (fun j _ => by have := hn0 (n + j) (by omega); positivity) hn.2, sub_self]
  have hd1 : ∀ n, ‖d n‖ ≤ 1 := by
    intro n
    simp only [hd]
    refine rg_sub_le_one ?_ ?_
    · rw [Finset.prod_boole]
      split_ifs <;> simp
    · unfold rgF
      split_ifs <;> simp
  have hsum : ((resCount z P S b g tgt wt lo up : ℝ) : ℂ) - ∑ n ∈ Finset.Icc lo up,
      (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w (n % T) (cTermParam β P.natDegree T n) =
      ∑ n ∈ (Finset.Icc lo up).filter (fun n => ¬ good n), (wt.value n : ℂ) * d n := by
    unfold resCount
    rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : good n
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not_intro h)), Complex.ofReal_mul, ← mul_sub]
      exact mul_eq_zero_of_right _ (hdgood n h)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), Complex.ofReal_mul, ← mul_sub]
  rw [hsum]
  have hsub : (Finset.Icc lo up).filter (fun n => ¬ good n) ⊆
      (Finset.range n0) ∪ S.biUnion (fun j => (Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
        ¬ Rd.succ P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w)
          ((intEval P (n + j) + b j : ℤ) : ℝ))) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hn2⟩, hng⟩ := hn
    simp only [hgood, not_and_or, not_le, not_forall] at hng
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_biUnion]
    rcases hng with h | ⟨j, hj, hf⟩
    · exact Or.inl h
    · refine Or.inr ⟨j, hj, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, ?_⟩, hf⟩⟩
      apply Nat.le_floor
      have : (n : ℝ) ≤ up := by exact_mod_cast hn2
      linarith
  have hcard : (((Finset.Icc lo up).filter (fun n => ¬ good n)).card : ℝ) ≤
      n0 + ∑ j ∈ S, (((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
        ¬ Rd.succ P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w)
          ((intEval P (n + j) + b j : ℤ) : ℝ))).card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Finset.range n0) (S.biUnion (fun j =>
      (Finset.Icc 1 ⌊2 * X⌋₊).filter fun n => ¬ Rd.succ P.natDegree w
        (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ))))
    have h3 := Finset.card_biUnion_le (s := S) (t := fun j =>
      (Finset.Icc 1 ⌊2 * X⌋₊).filter fun n => ¬ Rd.succ P.natDegree w
        (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b j : ℤ) : ℝ)))
    rw [Finset.card_range] at h2
    have h4 : ((Finset.Icc lo up).filter (fun n => ¬ good n)).card ≤ n0 + ∑ j ∈ S,
        ((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n => ¬ Rd.succ P.natDegree w
          (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w)
            ((intEval P (n + j) + b j : ℤ) : ℝ))).card := by omega
    exact_mod_cast h4
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ (Finset.Icc lo up).filter (fun n => ¬ good n), ‖(wt.value n : ℂ) * d n‖ ≤
      ∑ _n ∈ (Finset.Icc lo up).filter (fun n => ¬ good n), L := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hnX : (n : ℝ) ≤ X := by
          have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).2
          have : (n : ℝ) ≤ up := by exact_mod_cast this
          linarith
        calc |wt.value n| * ‖d n‖ ≤ L * 1 :=
              mul_le_mul (rg_weight_le hX wt hnX) (hd1 n) (norm_nonneg _) hL0
          _ = L := mul_one L
    _ = (((Finset.Icc lo up).filter (fun n => ¬ good n)).card : ℝ) * L := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard hL0

/-- Splitting along the classes modulo `T`. -/
theorem rg_fiber_sum (T : ℕ) (hT : 0 < T) (lo up : ℕ) (F : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc lo up, F n =
      ∑ u ∈ Finset.range T, ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), F n :=
  (Finset.sum_fiberwise_of_maps_to (g := fun n => n % T)
    (fun n _ => Finset.mem_range.2 (Nat.mod_lt n hT)) F).symm

open Classical in
/-- The trivial bound `2X(1 + log 2X)`. -/
theorem rg_trivial (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) (a : Fin (dimP β) → ℤ)
    (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ) (P : Polynomial ℚ) (S : Finset ℕ) (b : ℕ → ℕ)
    (g : ℕ) (tgt : ℕ → ℤ) (w T : ℕ) (hT : 0 < T) {X : ℝ} (hX : 1 ≤ X) (wt : ArithmeticWeight)
    {lo up : ℕ} (hlo : 1 ≤ lo) (hup : (up : ℝ) ≤ X) :
    |resCount z P S b g tgt wt lo up - ∑ u ∈ Finset.range T,
        resClassProb Rd Cβc a U P S b g tgt w u *
          ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), wt.value n| ≤
      2 * (X * (1 + Real.log (2 * X))) := by
  have hL0 : 0 ≤ 1 + Real.log (2 * X) := by
    have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    linarith
  have hsumw : ∑ n ∈ Finset.Icc lo up, |wt.value n| ≤ X * (1 + Real.log (2 * X)) := by
    calc ∑ n ∈ Finset.Icc lo up, |wt.value n| ≤
        ∑ _n ∈ Finset.Icc lo up, (1 + Real.log (2 * X)) := by
          refine Finset.sum_le_sum fun n hn => rg_weight_le hX wt ?_
          have := (Finset.mem_Icc.1 hn).2
          have : (n : ℝ) ≤ up := by exact_mod_cast this
          linarith
      _ = ((Finset.Icc lo up).card : ℝ) * (1 + Real.log (2 * X)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X * (1 + Real.log (2 * X)) := by
          refine mul_le_mul_of_nonneg_right ?_ hL0
          have h1 : (Finset.Icc lo up).card ≤ up := by
            rw [Nat.card_Icc]; omega
          have : ((Finset.Icc lo up).card : ℝ) ≤ up := by exact_mod_cast h1
          linarith
  have h1 : |resCount z P S b g tgt wt lo up| ≤ X * (1 + Real.log (2 * X)) := by
    unfold resCount
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_)
      hsumw)
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [Finset.prod_boole]
    split_ifs <;> simp
  have h2 : |∑ u ∈ Finset.range T, resClassProb Rd Cβc a U P S b g tgt w u *
      ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), wt.value n| ≤
      X * (1 + Real.log (2 * X)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e : ∑ n ∈ Finset.Icc lo up, |wt.value n| = ∑ u ∈ Finset.range T,
        ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), |wt.value n| :=
      (Finset.sum_fiberwise_of_maps_to (g := fun n => n % T)
        (fun n _ => Finset.mem_range.2 (Nat.mod_lt n hT)) _).symm
    refine le_trans (Finset.sum_le_sum fun u _ => ?_) (e ▸ hsumw)
    obtain ⟨hp0, hp1⟩ := rg_classProb_le Rd Cβc a U P S b g tgt w u
    rw [abs_mul, abs_of_nonneg hp0]
    calc resClassProb Rd Cβc a U P S b g tgt w u *
          |∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), wt.value n| ≤
        1 * ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), |wt.value n| :=
          mul_le_mul hp1 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc _ ≤ |resCount z P S b g tgt wt lo up| + |∑ u ∈ Finset.range T,
        resClassProb Rd Cβc a U P S b g tgt w u *
          ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), wt.value n| := abs_sub _ _
    _ ≤ _ := by linarith

open Classical in
/-- The main split: bad inputs plus the table-mode error. -/
theorem rg_split (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) (hDz : 0 < Rd.Dz)
    (hpt : RgPointRep Rd Cβc) (htor : ResTorusReading Rd) {P : Polynomial ℚ}
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) {n0 : ℕ}
    (hn0 : ∀ n, n0 ≤ n → 0 ≤ intEval P n) (S : Finset ℕ) {g : ℕ} (hgD : g ∣ Rd.Dz)
    {w : ℕ}
    (hagw : ∀ v : ℕ, Rd.succ P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) v) →
      Rd.read P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) v) =
        ((z v : ℤ) : ZMod Rd.Dz))
    {a : Fin (dimP β) → ℤ} {U : Fin (dimP β) → Fin (dimP β - 1) → ℤ}
    (hrep : ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree w) a U) (b : ℕ → ℕ) (tgt : ℕ → ℤ)
    (hT : 0 < resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) {N : ℝ}
    (hpwF : ∀ u, CTermPiecewise (rgF Rd Cβc a U P S b g tgt w u) N)
    {X : ℝ} (hX : 1 ≤ X) (wt : ArithmeticWeight) {lo up : ℕ} (hlo : 1 ≤ lo) (hup : (up : ℝ) ≤ X) :
    |resCount z P S b g tgt wt lo up -
      ∑ u ∈ Finset.range (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)),
        resClassProb Rd Cβc a U P S b g tgt w u *
          ∑ n ∈ (Finset.Icc lo up).filter (fun n =>
            n % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) = u), wt.value n| ≤
      (1 + Real.log (2 * X)) * (n0 + ∑ j ∈ S, (((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
        ¬ Rd.succ P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w)
          ((intEval P (n + j) + b j : ℤ) : ℝ))).card : ℝ)) +
      ∑ u ∈ Finset.range (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)),
        ‖∑ n ∈ (Finset.Icc lo up).filter
              (fun n => n % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) = u),
            (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w u
              (cTermParam β P.natDegree (resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w)) n) -
          cTermHaar (rgF Rd Cβc a U P S b g tgt w u) * ∑ n ∈ (Finset.Icc lo up).filter
              (fun n => n % resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) = u),
            (wt.value n : ℂ)‖ := by
  set T := resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) with hTdef
  have hbad := rg_bad_bound Rd z Cβc hDz hpt htor hPint hP1 hn0 S hgD hagw hrep b tgt hX wt hlo
    hup
  rw [← hTdef] at hbad
  set F : ℕ → ℂ := fun n => (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w (n % T)
    (cTermParam β P.natDegree T n) with hF
  have hfib := rg_fiber_sum T hT lo up F
  have hfib' : ∑ u ∈ Finset.range T, ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), F n =
      ∑ u ∈ Finset.range T, ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u),
        (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w u (cTermParam β P.natDegree T n) := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun n hn => ?_
    show (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w (n % T)
      (cTermParam β P.natDegree T n) = _
    rw [(Finset.mem_filter.1 hn).2]
  have hcast : (((resCount z P S b g tgt wt lo up - ∑ u ∈ Finset.range T,
      resClassProb Rd Cβc a U P S b g tgt w u *
        ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), wt.value n) : ℝ) : ℂ) =
      (((resCount z P S b g tgt wt lo up : ℝ) : ℂ) - ∑ n ∈ Finset.Icc lo up, F n) +
      ∑ u ∈ Finset.range T, (∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u),
          (wt.value n : ℂ) * rgF Rd Cβc a U P S b g tgt w u (cTermParam β P.natDegree T n) -
        cTermHaar (rgF Rd Cβc a U P S b g tgt w u) *
          ∑ n ∈ (Finset.Icc lo up).filter (fun n => n % T = u), (wt.value n : ℂ)) := by
    rw [Finset.sum_sub_distrib, ← hfib', ← hfib]
    have hH : ∀ u, cTermHaar (rgF Rd Cβc a U P S b g tgt w u) =
        ((resClassProb Rd Cβc a U P S b g tgt w u : ℝ) : ℂ) := fun u =>
      rg_F_haar Rd Cβc a U P S b g tgt w u (hpwF u)
    simp only [hH]
    push_cast
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
  refine (norm_add_le _ _).trans (add_le_add hbad (norm_sum_le _ _))

omit [Fact (IsIntegral ℤ β)] in
/-- `H^{−c} ≤ β^c X^{−εc}` for `H = β^w`, `w = ⌊ε log_β X⌋`. -/
theorem rg_Hneg (hβ : 1 < β) {ε X c : ℝ} (hε : 0 < ε) (hX : 1 ≤ X) (hc : 0 ≤ c) :
    (β ^ resW β ε X) ^ (-c) ≤ β ^ c * X ^ (-(ε * c)) := by
  have hX0 : 0 < X := by linarith
  have hβ0 : 0 < β := by linarith
  have h1 := rg_resW_ge hβ hε hX
  rw [pow_succ] at h1
  have h2 : X ^ ε / β < β ^ resW β ε X := by
    rw [div_lt_iff₀ hβ0]; exact h1
  have h3 : 0 < X ^ ε / β := div_pos (Real.rpow_pos_of_pos hX0 _) hβ0
  calc (β ^ resW β ε X) ^ (-c) ≤ (X ^ ε / β) ^ (-c) :=
        Real.rpow_le_rpow_of_nonpos h3 h2.le (by linarith)
    _ = β ^ c * X ^ (-(ε * c)) := by
        rw [Real.div_rpow (Real.rpow_pos_of_pos hX0 _).le hβ0.le, ← Real.rpow_mul hX0.le,
          Real.rpow_neg hβ0.le, div_inv_eq_mul, mul_comm, mul_neg]

/-- The final arithmetic of the formula. -/
theorem rg_arith {tot L bad tm CA Xc X1c X Y n0 Cfs βv K A1 A2 B6 lg : ℝ}
    (htot : tot ≤ L * bad + tm) (hL0 : 0 ≤ L) (hL : L ≤ CA * Xc) (hCA : 0 ≤ CA)
    (hbad : bad ≤ n0 + Cfs * βv * X * Y) (hn0 : 0 ≤ n0) (hCfs : 0 ≤ Cfs) (hβv : 0 ≤ βv)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (htm : tm ≤ K * X * lg * (A1 + A2)) (hlg0 : 0 ≤ lg)
    (hlg : lg ≤ L) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA1Y : A1 ≤ B6 * Y) (hA2Y : A2 ≤ Y)
    (hB6 : 0 ≤ B6) (hXY : Xc * X * Y ≤ X1c) (hXc1 : Xc ≤ X1c) :
    tot ≤ (CA * n0 + CA * Cfs * βv + max K 0 * CA * (B6 + 1)) * X1c := by
  have e1 : L * bad ≤ CA * n0 * X1c + CA * Cfs * βv * X1c := by
    have hb : 0 ≤ n0 + Cfs * βv * X * Y := by positivity
    calc L * bad ≤ L * (n0 + Cfs * βv * X * Y) := mul_le_mul_of_nonneg_left hbad hL0
      _ ≤ CA * Xc * (n0 + Cfs * βv * X * Y) := mul_le_mul_of_nonneg_right hL hb
      _ = CA * n0 * Xc + CA * Cfs * βv * (Xc * X * Y) := by ring
      _ ≤ CA * n0 * X1c + CA * Cfs * βv * X1c := by
          gcongr
  have e2 : tm ≤ max K 0 * CA * (B6 + 1) * X1c := by
    have hK : K ≤ max K 0 := le_max_left _ _
    have hK0 : 0 ≤ max K 0 := le_max_right _ _
    have hB6' : 0 ≤ B6 + 1 := by linarith
    calc tm ≤ K * X * lg * (A1 + A2) := htm
      _ ≤ max K 0 * X * lg * (A1 + A2) := by
          have : 0 ≤ X * lg * (A1 + A2) := by positivity
          nlinarith
      _ ≤ max K 0 * X * L * (B6 * Y + Y) := by
          have h1 : A1 + A2 ≤ B6 * Y + Y := by linarith
          have h2 : 0 ≤ A1 + A2 := by positivity
          calc max K 0 * X * lg * (A1 + A2) ≤ max K 0 * X * L * (A1 + A2) := by
                gcongr
            _ ≤ max K 0 * X * L * (B6 * Y + Y) := by
                gcongr
      _ ≤ max K 0 * X * (CA * Xc) * (B6 * Y + Y) := by
          have : 0 ≤ B6 * Y + Y := by nlinarith
          gcongr
      _ = max K 0 * CA * (B6 + 1) * (Xc * X * Y) := by ring
      _ ≤ max K 0 * CA * (B6 + 1) * X1c := by
          gcongr
  calc tot ≤ L * bad + tm := htot
    _ ≤ _ := by nlinarith

open Classical in
/-- The marker failures at position `j`: `ResFailure` for `P(· + j)`. -/
theorem rg_fail_shift {Rd : ResReading β} (hfail : ResFailure Rd) {P : Polynomial ℚ}
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (j : ℕ) :
    ∃ c₄ Cf : ℝ, 0 < c₄ ∧ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∀ X : ℝ, 1 ≤ X →
      β ^ w ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) → ∀ b : ℕ,
        ((((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n => ¬ Rd.succ P.natDegree w
            (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w) ((intEval P (n + j) + b : ℤ) : ℝ))).card :
            ℕ) : ℝ) ≤ Cf * X * (β ^ w) ^ (-c₄) := by
  obtain ⟨c₄, Cf, hc4, w₀, h⟩ := hfail (rgShift P j) (rg_shift_intValued hPint j)
    (by rw [rg_shift_natDegree]; exact hP1) (by rw [rg_shift_leading]; exact hlead)
  refine ⟨c₄, Cf, hc4, w₀, fun w hw X hX hH b => ?_⟩
  have := (h w hw).1 X hX (by rw [rg_shift_natDegree]; exact hH) b
  simp only [rg_shift_natDegree, rg_shift_intEval] at this
  exact this

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper: (c:pisot-resonance-formula) for a generic reading: the torus property, agreement
on success, the piecewise property, the failure bound and the common-torus representation of
the input points give the formula. -/
theorem res_formula_gen (Rd : ResReading β) (z : ℤ → ℤ) (Cβc : ℕ) (hP : IsPisot β)
    (hβZ : ∀ m : ℤ, β ≠ m) (hDz : 0 < Rd.Dz) (hD₀ : 0 < Rd.D₀) (hC : 0 < Cβc)
    (hpt : RgPointRep Rd Cβc) (htor : ResTorusReading Rd) (hag : ResAgrees Rd z)
    (hpw : ResPiecewise Rd Cβc) (hfail : ResFailure Rd) : ResFormula Rd z Cβc := by
  intro P hPint hP1 hlead S
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hpw' : ∀ j, ∃ Cj : ℝ, ∀ w, 1 ≤ w → ∀ a U,
      ResRep β Rd.c Rd.D₀ Cβc (cTermR β P.natDegree w) a U → ∀ (b : ℕ → ℕ) (u : ℕ),
        CTermPiecewise (fun t => (((Rd.read P.natDegree w
          (resTorusPt Rd Cβc a U P b (cTermR β P.natDegree w) j u t)).val : ℕ) : ℂ))
          ((β ^ w) ^ Cj) := fun j => by
    obtain ⟨Cj, h⟩ := hpw P hPint hP1 j
    exact ⟨Cj, fun w hw a U hr b u => (h w hw a U hr b u).1⟩
  choose Cpw hCpw using hpw'
  choose c4 Cf hc4 wf hwf using rg_fail_shift hfail hPint hP1 hlead
  obtain ⟨wa, hwa⟩ := hag P.natDegree
  obtain ⟨n0, hn0⟩ := crank_eventually_nonneg hP1 hlead
  obtain ⟨CT, hCT⟩ := rg_T_bound hP P.natDegree Rd.D₀ Cβc hD₀ hC
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (S.card : ℝ) hβ
  obtain ⟨w₂, hw₂⟩ := pow_unbounded_of_one_lt (2 : ℝ) hβ
  set Cm : ℝ := ∑ j ∈ S, |Cpw j| with hCm
  set Cn : ℕ := CT + ⌈Cm⌉₊ + k0 + 1 with hCn
  have hCn1 : 1 ≤ Cn := by omega
  obtain ⟨C', η₀, εT, K, -, hη₀, hεT, hTM, -⟩ :=
    cTermTableModes_holds β hP hβZ P.natDegree hP1 Cn hCn1
  set E : ℝ := (((P.natDegree * (dimP β - 1) + 1) * C' : ℕ) : ℝ) with hE
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  refine ⟨min εT (min ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) (η₀ / (2 * E + 2))),
    lt_min hεT (lt_min (by positivity) (by positivity)), fun ε hε hεε₀ g hg hgD => ?_⟩
  have hεT' : ε ≤ εT := hεε₀.trans (min_le_left _ _)
  have hεA : ε ≤ (1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1)) :=
    hεε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεE : ε ≤ η₀ / (2 * E + 2) := hεε₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨cm, hcm, hcm1, hcmS⟩ := rg_exists_min S c4 (fun j _ => hc4 j)
  set δ : ℝ := min (ε * cm) (min (6 * Cn * ε) (η₀ / 2)) with hδ
  have hδ1 : δ ≤ ε * cm := min_le_left _ _
  have hδ2 : δ ≤ 6 * Cn * ε := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ η₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ0 : 0 < δ := lt_min (mul_pos hε hcm) (lt_min (by positivity) (by positivity))
  set c₃ : ℝ := min (δ / 2) (1 / 2) with hc₃
  have hc₃0 : 0 < c₃ := lt_min (by positivity) (by norm_num)
  have hc₃h : c₃ ≤ 1 / 2 := min_le_right _ _
  have hc₃1 : c₃ ≤ 1 := hc₃h.trans (by norm_num)
  have hc₃δ : 2 * c₃ ≤ δ := by have := min_le_left (δ / 2) (1 / 2); linarith
  obtain ⟨CA, hCA, hlogb⟩ := cterm_log_pow_bound 1 hc₃0 hc₃1
  set wmin : ℕ := wa + ∑ j ∈ S, wf j + w₂ + 1 with hwmin
  set X1 : ℝ := β ^ ((wmin : ℝ) / ε) with hX1
  have hX11 : 1 ≤ X1 := Real.one_le_rpow hβ.le (by positivity)
  set Cfs : ℝ := ∑ j ∈ S, |Cf j| with hCfs
  have hCfs0 : 0 ≤ Cfs := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hL1 : 0 ≤ X1 * (1 + Real.log (2 * X1)) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X1 by linarith)
    positivity
  refine ⟨c₃, 2 * (X1 * (1 + Real.log (2 * X1))) + (CA * n0 + CA * Cfs * β +
    max K 0 * CA * (β ^ (6 * Cn : ℝ) + 1)), hc₃0,
    fun X hX a U hrep wt lo up hlo hup b tgt => ?_⟩
  have hX1' : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hX1c : 1 ≤ X ^ (1 - c₃) := Real.one_le_rpow hX1' (by linarith)
  have hnonneg : 0 ≤ CA * n0 + CA * Cfs * β + max K 0 * CA * (β ^ (6 * Cn : ℝ) + 1) := by
    have := le_max_right K 0
    positivity
  set w := resW β ε X with hw
  set T := resT β P.natDegree Rd.D₀ Cβc (cTermR β P.natDegree w) with hT
  have hT0 : 0 < T := by
    have hN : 1 ≤ cTermNβ β := cfprmNβ_pos hP
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos (Nat.mul_pos hC hD₀) (pow_pos hN _))
  by_cases hsmall : w < wmin
  · have hXX1 : X < X1 := by
      by_contra hcon
      push Not at hcon
      have h1 : β ^ wmin ≤ X ^ ε := by
        calc β ^ wmin = X1 ^ ε := by
              rw [hX1, ← Real.rpow_mul hβ0.le, div_mul_cancel₀ _ hε.ne', Real.rpow_natCast]
          _ ≤ X ^ ε := Real.rpow_le_rpow (by positivity) hcon hε.le
      have h2 := rg_resW_ge hβ hε hX1'
      have h3 : β ^ wmin < β ^ (w + 1) := lt_of_le_of_lt h1 h2
      have := (pow_lt_pow_iff_right₀ hβ).1 h3
      omega
    have hmono : X * (1 + Real.log (2 * X)) ≤ X1 * (1 + Real.log (2 * X1)) := by
      have hl : Real.log (2 * X) ≤ Real.log (2 * X1) :=
        Real.log_le_log (by positivity) (by linarith)
      have hl0 : 0 ≤ 1 + Real.log (2 * X) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)
        linarith
      nlinarith
    have htriv := rg_trivial Rd z Cβc a U P S b g tgt w T hT0 hX1' wt hlo hup
    calc _ ≤ 2 * (X * (1 + Real.log (2 * X))) := htriv
      _ ≤ 2 * (X1 * (1 + Real.log (2 * X1))) := by linarith
      _ ≤ _ := by nlinarith
  push Not at hsmall
  have hw1 : 1 ≤ w := by omega
  have hwa' : wa ≤ w := by omega
  have hwf' : ∀ j ∈ S, wf j ≤ w := fun j hj => by
    have := Finset.single_le_sum (f := wf) (fun _ _ => Nat.zero_le _) hj
    omega
  have hw₂' : w₂ ≤ w := by omega
  set H : ℝ := β ^ w with hH
  have hH1 : 1 ≤ H := one_le_pow₀ hβ.le
  have hH2 : 2 ≤ H := hw₂.le.trans (pow_le_pow_right₀ hβ.le hw₂')
  have hHε : H ≤ X ^ ε := rg_resW_le hβ hε hX1'
  have hHεT : H ≤ X ^ εT := hHε.trans (Real.rpow_le_rpow_of_exponent_le hX1' hεT')
  have hHA : H ≤ X ^ ((1 : ℝ) / (100 * (cTermA3 β P.natDegree + 1))) :=
    hHε.trans (Real.rpow_le_rpow_of_exponent_le hX1' hεA)
  have hTle : (T : ℝ) ≤ H ^ Cn := (hCT w hw1).trans (pow_le_pow_right₀ hH1 (by omega))
  have hNle : (S.card : ℝ) * H ^ Cm ≤ H ^ Cn := by
    have h1 : H ^ Cm ≤ H ^ ⌈Cm⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hH1 (Nat.le_ceil _)
    have h2 : (S.card : ℝ) ≤ H ^ k0 := hk0.le.trans (by
      rw [hH, ← pow_mul]
      exact pow_le_pow_right₀ hβ.le (Nat.le_mul_of_pos_left k0 hw1))
    calc (S.card : ℝ) * H ^ Cm ≤ H ^ k0 * H ^ ⌈Cm⌉₊ :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = H ^ (k0 + ⌈Cm⌉₊) := (pow_add _ _ _).symm
      _ ≤ H ^ Cn := pow_le_pow_right₀ hH1 (by omega)
  have hpwF : ∀ u, CTermPiecewise (rgF Rd Cβc a U P S b g tgt w u) (H ^ Cn) := fun u =>
    rg_pw_mono (rg_F_piecewise Rd Cβc a U P S b g tgt w u (N := H ^ Cm) (fun j hj =>
      rg_pw_mono (hCpw j w hw1 a U hrep b u) (Real.rpow_le_rpow_of_exponent_le hH1
        ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Cpw j|)
          (fun _ _ => abs_nonneg _) hj))))) hNle
  have hsplit := rg_split Rd z Cβc hDz hpt htor hPint hP1 hn0 S hgD (hwa w hwa') hrep b tgt hT0
    hpwF hX1' wt hlo hup
  have htm := hTM X hX H hH2 hHεT T hT0 hTle (rgF Rd Cβc a U P S b g tgt w)
    (fun u θ => rg_F_norm Rd Cβc a U P S b g tgt w u θ) (fun u _ => hpwF u) wt lo up hlo hup
  have hbadj : ∀ j ∈ S, ((((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
      ¬ Rd.succ P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w)
        ((intEval P (n + j) + b j : ℤ) : ℝ))).card : ℝ)) ≤ |Cf j| * X * (β * X ^ (-δ)) := by
    intro j hj
    have h1 := hwf j w (hwf' j hj) X hX1' hHA (b j)
    have h2 : H ^ (-c4 j) ≤ H ^ (-cm) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [hcmS j hj])
    have h3 : H ^ (-cm) ≤ β ^ cm * X ^ (-(ε * cm)) := rg_Hneg hβ hε hX1' hcm.le
    have h4 : β ^ cm ≤ β := by
      calc β ^ cm ≤ β ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hβ.le hcm1
        _ = β := Real.rpow_one β
    have h5 : X ^ (-(ε * cm)) ≤ X ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
    have h6 : H ^ (-c4 j) ≤ β * X ^ (-δ) :=
      h2.trans (h3.trans (mul_le_mul h4 h5 (by positivity) hβ0.le))
    have h7 : 0 ≤ X * H ^ (-c4 j) := by positivity
    calc _ ≤ Cf j * X * H ^ (-c4 j) := h1
      _ ≤ |Cf j| * X * H ^ (-c4 j) := by
          have := le_abs_self (Cf j)
          nlinarith
      _ ≤ |Cf j| * X * (β * X ^ (-δ)) := by gcongr
  have hbad : (n0 : ℝ) + ∑ j ∈ S, ((((Finset.Icc 1 ⌊2 * X⌋₊).filter fun n =>
      ¬ Rd.succ P.natDegree w (cTermPt β Rd.c Rd.D₀ (cTermR β P.natDegree w)
        ((intEval P (n + j) + b j : ℤ) : ℝ))).card : ℝ)) ≤ n0 + Cfs * β * X * X ^ (-δ) := by
    have h1 := Finset.sum_le_sum hbadj
    have e : ∑ j ∈ S, |Cf j| * X * (β * X ^ (-δ)) = Cfs * β * X * X ^ (-δ) := by
      rw [hCfs]
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hA1 : H ^ (-(6 * Cn : ℝ)) ≤ β ^ (6 * Cn : ℝ) * X ^ (-δ) := by
    have h3 : H ^ (-(6 * Cn : ℝ)) ≤ β ^ (6 * Cn : ℝ) * X ^ (-(ε * (6 * Cn : ℝ))) :=
      rg_Hneg hβ hε hX1' (by positivity)
    refine h3.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX1' ?_) (by positivity))
    have e : ε * (6 * Cn : ℝ) = 6 * Cn * ε := by ring
    rw [e]
    linarith
  have hA2 : H ^ E * X ^ (-η₀) ≤ X ^ (-δ) := by
    have h1 : H ^ E ≤ (X ^ ε) ^ E := Real.rpow_le_rpow (by positivity) hHε hE0
    rw [← Real.rpow_mul hX0.le] at h1
    have h2 : ε * E ≤ η₀ / 2 := by
      have h4 : ε * E ≤ η₀ / (2 * E + 2) * E := mul_le_mul_of_nonneg_right hεE hE0
      have h3 : η₀ / (2 * E + 2) * E ≤ η₀ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    calc H ^ E * X ^ (-η₀) ≤ X ^ (ε * E) * X ^ (-η₀) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = X ^ (ε * E + -η₀) := (Real.rpow_add hX0 _ _).symm
      _ ≤ X ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
  have hXY : X ^ c₃ * X * X ^ (-δ) ≤ X ^ (1 - c₃) := by
    have e : X ^ c₃ * X * X ^ (-δ) = X ^ (c₃ + 1 + -δ) := by
      rw [Real.rpow_add hX0, Real.rpow_add hX0, Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
  have hXc1 : X ^ c₃ ≤ X ^ (1 - c₃) := Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
  have hlg0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hL : 1 + Real.log (2 * X) ≤ CA * X ^ c₃ := by
    have := hlogb X hX
    rwa [pow_one] at this
  have hfin := rg_arith hsplit (by linarith) hL hCA.le hbad (Nat.cast_nonneg _) hCfs0 hβ0.le
    hX0.le (by positivity) htm hlg0 (by linarith) (by positivity) (by positivity) hA1 hA2
    (by positivity) hXY hXc1
  calc _ ≤ (CA * n0 + CA * Cfs * β + max K 0 * CA * (β ^ (6 * Cn : ℝ) + 1)) * X ^ (1 - c₃) := hfin
    _ ≤ _ := by nlinarith

end GelfondSarnak.PisotResidues
