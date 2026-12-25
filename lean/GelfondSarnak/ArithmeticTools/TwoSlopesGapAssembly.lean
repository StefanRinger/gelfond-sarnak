import GelfondSarnak.ArithmeticTools.TwoSlopesGapStep

/-!
# The strict block gap of two slopes

Paper, proof of Lemma `b:two-slopes`, paragraphs "Comparison families" to "Isolating the
reference vertex", for arbitrary cube dimension `a ≥ 1`, any number of labels of the first kind
(slope `c`, random offsets with bad sets) and of the second kind (slope `d`, arbitrary offsets).

The parameters of one block (`TSGapParams`): the proximity scale `ε` with its control geometry,
the reset length `L`, the top length `R`, the block length `b`, the lower lengths of the families
and their margins, with the inequalities of the paper ("All lower bounds on `b` have been on a
finite list after all other parameters were fixed"). From them:

* one original reset test per family and slope-`c` label ("Thus each such offset has failure
  probability at most `6Mε` for all its tests"), and the bad sets (`TSGapParams.bad`);
* for every block avoiding the bad sets and every incoming configuration: the residue `k` of
  every family (`exists_common_residue`), the common top choice `v` (`exists_common_top`), the
  block inputs, their common outgoing configuration, and the isolation of the carry kernel at the
  full vertex (`tsBlockGap_of_params`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.ArithmeticTools

open Classical
open scoped BigOperators
open GelfondSarnak.Automata
open GelfondSarnak.Automata.ResetFrame

theorem tsEmpty_ne_univ {a : ℕ} (ha : 1 ≤ a) : (∅ : CubeVertex a) ≠ Finset.univ := by
  intro h
  have h0 : (⟨0, ha⟩ : Fin a) ∈ (Finset.univ : CubeVertex a) := Finset.mem_univ _
  rw [← h] at h0
  simp at h0

variable {q s : ℕ} {S O' : Type*} [Fintype S] [DecidableEq S] [Fintype O'] (j₀ : Fin s)
  {M : Automaton q S} (F : ResetFrame M)
  {Sf : ({j : Fin s // j ≠ j₀} ⊕ O') → Type*} [∀ o, Fintype (Sf o)] [∀ o, DecidableEq (Sf o)]
  {Mf : (o : {j : Fin s // j ≠ j₀} ⊕ O') → Automaton q (Sf o)}
  (Ff : (o : {j : Fin s // j ≠ j₀} ⊕ O') → ResetFrame (Mf o))

/-- The parameters of one block of the two-slope construction, with all inequalities used by
the block gap. -/
structure TSGapParams (hq : 2 ≤ q) (a c : ℕ) where
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  geometry : F.ControlGeometry a ε
  L : ℕ
  R : ℕ
  b : ℕ
  LR : L ≤ R
  Rb : R ≤ b
  ellI : F.transitionGroup → ℕ
  ellC : F.transitionGroup → ℕ
  mgnI : F.transitionGroup → ℕ
  mgnC : F.transitionGroup → ℕ
  ellI_total : ∀ g, ellI g + ((F.imageControlLeft ⟨0, by omega⟩ (geometry.loop g)).length +
    F.residueLength c) + 1 + R = b
  ellC_total : ∀ g, ellC g + ((F.carryControlWord hq 0 (geometry.loop g)).length +
    F.residueLength c) + 1 + R = b
  L_ellI : ∀ g, L ≤ ellI g
  L_ellC : ∀ g, L ≤ ellC g
  robust : ∀ g (edge : F.OrientedColorEdge ε) (i : Fin (geometry.count edge + 1)) (n : ℕ),
    |(n : ℝ) - (q : ℝ) ^ ellI g * (geometry.start edge + (i.val : ℝ) * geometry.step edge)| ≤
      (a + 3) * ((c : ℝ) + 1) →
    n < q ^ ellI g ∧ M.image Finset.univ (fixedLSDWord (q := q) (by omega) (ellI g) n) =
      M.image Finset.univ (geometry.word edge i)
  carry_room : ∀ g, 25 * (a + 1) * slopeCarryBound a c ≤ q ^ ellC g
  mgnI_ge : ∀ g, (q : ℝ) ^ ellI g * (2 * ε) + c + slopeCarryBound a c ≤ mgnI g
  mgnC_ge : ∀ g, c + 20 * a * slopeCarryBound a c + slopeCarryBound a c ≤ mgnC g
  mgnI_le : ∀ g, mgnI g ≤ q ^ (ellI g - L)
  mgnC_le : ∀ g, mgnC g ≤ q ^ (ellC g - L)
  kI_budget : ∀ g, ∑ o : O', (resetProbability q (Ff (Sum.inr o)).word.length L +
    ((mgnI g : ℝ) + 2 * c) / (q ^ (ellI g - L) : ℕ) + 2 * (q ^ L : ℕ) / c) < 1
  kC_budget : ∀ g, ∑ o : O', (resetProbability q (Ff (Sum.inr o)).word.length L +
    ((mgnC g : ℝ) + 2 * c) / (q ^ (ellC g - L) : ℕ) + 2 * (q ^ L : ℕ) / c) < 1
  v_budget : ∑ o, (resetProbability q (Ff o).word.length L + (1 : ℝ) / (q ^ (R - L) : ℕ)) < 1

namespace TSGapParams

variable {j₀ F Ff} {hq : 2 ≤ q} {a c : ℕ} (P : TSGapParams j₀ F Ff hq a c)

/-- The lower length of the families of one test index. -/
def testEll (τ : F.ControlFamily P.ε) : ℕ :=
  match τ.1 with
  | some _ => P.ellI τ.2.2
  | none => P.ellC τ.2.2

/-- The reference point `B_0` of the families of one test index. -/
def testBase (τ : F.ControlFamily P.ε) : ℕ :=
  match τ.1 with
  | some edge => ⌊(q : ℝ) ^ P.ellI τ.2.2 * P.geometry.start edge⌋₊
  | none => q ^ P.ellC τ.2.2 + 4 * slopeCarryBound a c - 20 * a * slopeCarryBound a c

/-- The margin of the families of one test index. -/
def testMargin (τ : F.ControlFamily P.ε) : ℕ :=
  match τ.1 with
  | some _ => P.mgnI τ.2.2
  | none => P.mgnC τ.2.2

theorem L_testEll (τ : F.ControlFamily P.ε) : P.L ≤ P.testEll τ := by
  unfold testEll
  rcases τ with ⟨_ | _, _, _⟩
  · exact P.L_ellC _
  · exact P.L_ellI _

theorem testEll_le (τ : F.ControlFamily P.ε) : P.testEll τ ≤ P.b := by
  unfold testEll
  rcases τ with ⟨_ | _, _, g⟩
  · have := P.ellC_total g; simp only; omega
  · have := P.ellI_total g; simp only; omega

/-- Paper, proof of `b:two-slopes`, test (1): the reset in the `L` digits below the cut `Z` of
`D + B_0`, with the margin of the family. -/
def test (τ : F.ControlFamily P.ε) : OriginalResetTest (q ^ P.b) q P.L where
  cut := q ^ (P.testEll τ - P.L)
  cut_pos := pow_pos (by omega) _
  segment_dvd := by
    rw [← pow_add]
    exact pow_dvd_pow q (by have := P.L_testEll τ; have := P.testEll_le τ; omega)
  shift := P.testBase τ
  margin := P.testMargin τ

/-- The bad set of a label of the first kind: some family test fails. -/
def bad (j : Fin s) : Finset (Fin (q ^ P.b)) :=
  if h : j = j₀ then ∅ else
    originalResetBadSet P.test (by omega : 0 < q) (Ff (Sum.inl ⟨j, h⟩)).resetDigits

theorem good_test {D : ({j : Fin s // j ≠ j₀} ⊕ O') → Fin (q ^ P.b)}
    (hgood : tsLabelGood j₀ P.bad D) (j : {j : Fin s // j ≠ j₀}) (τ : F.ControlFamily P.ε) :
    TSMidGood (Ff (Sum.inl j)).resetDigits (by omega) (P.testEll τ) P.L (P.testMargin τ)
      ((D (Sum.inl j)).val + P.testBase τ) := by
  have h := hgood j
  unfold bad at h
  split_ifs at h with hj
  · exact absurd hj j.property
  simp only [originalResetBadSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
  exact h τ

/-! ### The choices -/

/-- The choices of edge families: edge, digit, loop element, position and vertex set. -/
abbrev ImageIdx := Σ edge : F.OrientedColorEdge P.ε,
  Fin q × F.transitionGroup × Fin (P.geometry.count edge + 1) × CubeVertex a

/-- The choices of carry families: digit and loop element. -/
abbrev CarryIdx := Fin q × F.transitionGroup

/-- The family of a choice with residue `k`. -/
def fam (hc : 1 ≤ c) (x : P.ImageIdx ⊕ CarryIdx (F := F)) (k : ℕ) : SlopeFamily q a :=
  match x with
  | Sum.inl x => tsImageFamily F hq hc P.geometry (P.ellI x.2.2.1) x.1 x.2.1 x.2.2.1
      x.2.2.2.1.val x.2.2.2.2 k
  | Sum.inr y => tsCarryFamily F hq hc P.geometry (P.ellC y.2) y.1.val y.2 k

/-- The lower length of a choice. -/
def ellX (x : P.ImageIdx ⊕ CarryIdx (F := F)) : ℕ :=
  match x with
  | Sum.inl x => P.ellI x.2.2.1
  | Sum.inr y => P.ellC y.2

/-- The margin of a choice. -/
def mgnX (x : P.ImageIdx ⊕ CarryIdx (F := F)) : ℕ :=
  match x with
  | Sum.inl x => P.mgnI x.2.2.1
  | Sum.inr y => P.mgnC y.2

/-- The test index of a choice. -/
def testX (x : P.ImageIdx ⊕ CarryIdx (F := F)) : F.ControlFamily P.ε :=
  match x with
  | Sum.inl x => (some x.1, x.2.1, x.2.2.1)
  | Sum.inr y => (none, y.1, y.2)

/-- The bound for the lower variation of a choice (in units of the cut). -/
def xmX (x : P.ImageIdx ⊕ CarryIdx (F := F)) : ℕ :=
  match x with
  | Sum.inl x => a * ⌊(q : ℝ) ^ P.ellI x.2.2.1 * P.geometry.step x.1⌋₊ + slopeCarryBound a c
  | Sum.inr _ => 20 * a * slopeCarryBound a c + slopeCarryBound a c

theorem fam_ell (hc : 1 ≤ c) (x : P.ImageIdx ⊕ CarryIdx (F := F)) (k : ℕ) :
    (P.fam hc x k).ell = P.ellX x := by
  rcases x with x | y <;> rfl

theorem fam_A (hc : 1 ≤ c) (x : P.ImageIdx ⊕ CarryIdx (F := F)) (k k' : ℕ) :
    (P.fam hc x k).A = (P.fam hc x k').A := by
  rcases x with x | y <;> rfl

theorem testEll_testX (x : P.ImageIdx ⊕ CarryIdx (F := F)) : P.testEll (P.testX x) = P.ellX x := by
  rcases x with x | y <;> rfl

theorem testMargin_testX (x : P.ImageIdx ⊕ CarryIdx (F := F)) :
    P.testMargin (P.testX x) = P.mgnX x := by
  rcases x with x | y <;> rfl

theorem mgnX_le (x : P.ImageIdx ⊕ CarryIdx (F := F)) : P.mgnX x ≤ q ^ (P.ellX x - P.L) := by
  rcases x with x | y
  · exact P.mgnI_le _
  · exact P.mgnC_le _

theorem L_ellX (x : P.ImageIdx ⊕ CarryIdx (F := F)) : P.L ≤ P.ellX x := by
  rcases x with x | y
  · exact P.L_ellI _
  · exact P.L_ellC _

theorem k_budget (x : P.ImageIdx ⊕ CarryIdx (F := F)) :
    ∑ o : O', (resetProbability q (Ff (Sum.inr o)).word.length P.L +
      ((P.mgnX x : ℝ) + 2 * c) / (q ^ (P.ellX x - P.L) : ℕ) + 2 * (q ^ P.L : ℕ) / c) < 1 := by
  rcases x with x | y
  · exact P.kI_budget _
  · exact P.kC_budget _


/-- Paper, proof of `b:two-slopes`: the facts of one family choice used by the block gap: its
structural facts, the splitting of the reference value, the bound for the lower variations of all
labels, and the shift of its lower base against the reference point `B_0` of its test ("for both
kinds, `A + ∑_{i∈I} P_i` differs from `B_0` by at most `ε Z_0/5`" and "the margin
`ε Z_0/5 + 2 C_0 < ε Z_0`"). -/
theorem choice_facts (ha : 1 ≤ a) (hc : 1 ≤ c) (hcq : Nat.Coprime q c)
    (hgap : Nat.Coprime F.residueGap c) (x : P.ImageIdx ⊕ CarryIdx (F := F)) {k : ℕ} (hk : k < c)
    (rc : CubeVertex a → ℕ) (hrc : ∀ I, rc I ≤ slopeCarryBound a c) :
    TSFamilyBasic (P.fam hc x k) c k P.b P.R ∧ F.SlopeMainSplit (P.fam hc x k) c k rc ∧
      (∀ (e : ℕ), e ≤ c → ∀ (f : Bool) (I : CubeVertex a) (r : ℕ), r ≤ slopeCarryBound a c →
        e * ∑ i ∈ I, (P.fam hc x k).inc f i + r ≤ P.xmX x) ∧
      P.xmX x ≤ P.mgnX x ∧
      ∃ off, off + P.xmX x ≤ P.mgnX x ∧
        c * (P.fam hc x k).e₀ c k = P.testBase (P.testX x) + off + q ^ P.ellX x * k := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  rcases x with x | y
  · obtain ⟨edge, j, g, ⟨p, hp⟩, T⟩ := x
    have hpn : p ≤ P.geometry.count edge := by omega
    obtain ⟨hbasic, hell, hlowlt, -, -⟩ := tsImageFamily_spec F hq hc hcq hgap P.ε_le P.geometry
      edge j g p hpn T (P.ellI g) P.b P.R (P.ellI_total g) (P.robust g edge) hk rc hrc
      (P.fam hc (Sum.inl ⟨edge, j, g, ⟨p, hp⟩, T⟩) k) rfl
    obtain ⟨hB1, hB2, hsum, hF2⟩ := tsImageFamily_margin F hq hc P.geometry edge j g p hpn T
      (P.ellI g) k (P.fam hc (Sum.inl ⟨edge, j, g, ⟨p, hp⟩, T⟩) k) rfl
    set φ := P.fam hc (Sum.inl ⟨edge, j, g, ⟨p, hp⟩, T⟩) k with hφ
    set B := ⌊(q : ℝ) ^ P.ellI g * P.geometry.start edge⌋₊ with hB
    set F2 := ⌊(q : ℝ) ^ P.ellI g * P.geometry.step edge⌋₊ with hF2def
    set C₀ := slopeCarryBound a c with hC₀
    have hxm : P.xmX (Sum.inl ⟨edge, j, g, ⟨p, hp⟩, T⟩) = a * F2 + C₀ := rfl
    have hmg : P.mgnX (Sum.inl ⟨edge, j, g, ⟨p, hp⟩, T⟩) = P.mgnI g := rfl
    have hbase : P.testBase (P.testX (Sum.inl ⟨edge, j, g, ⟨p, hp⟩, T⟩)) = B := rfl
    have hellX : P.ellX (Sum.inl ⟨edge, j, g, ⟨p, hp⟩, T⟩) = P.ellI g := rfl
    obtain ⟨hh, hhc, hhe⟩ := hbasic.main_base
    rw [hell] at hhe
    -- the margin in real numbers
    have hcnt := P.geometry.count_gt edge
    have hstep := P.geometry.step_pos edge
    have hspan := P.geometry.span_lt edge
    have hat : (a : ℝ) * P.geometry.step edge ≤ (P.geometry.count edge : ℝ) * P.geometry.step edge :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt.le) hstep.le
    have hZ : (0 : ℝ) < (q : ℝ) ^ P.ellI g := pow_pos hqR _
    have hmgn := P.mgnI_ge g
    have hoff : (φ.A - B + hh) + (a * F2 + C₀) ≤ P.mgnI g := by
      have h1 : ((φ.A - B : ℕ) : ℝ) = (φ.A : ℝ) - B := by rw [Nat.cast_sub hB1]
      have h2 : (a : ℝ) * F2 ≤ a * ((q : ℝ) ^ P.ellI g * P.geometry.step edge) :=
        mul_le_mul_of_nonneg_left hF2 (Nat.cast_nonneg a)
      have h3 : (hh : ℝ) + 1 ≤ c := by exact_mod_cast hhc
      have h4 : (q : ℝ) ^ P.ellI g * ((P.geometry.count edge : ℝ) * P.geometry.step edge) +
          a * ((q : ℝ) ^ P.ellI g * P.geometry.step edge) ≤ (q : ℝ) ^ P.ellI g * (2 * P.ε) := by
        have : (P.geometry.count edge : ℝ) * P.geometry.step edge +
            a * P.geometry.step edge ≤ 2 * P.ε := by linarith
        nlinarith
      have h5 : ((φ.A - B + hh + (a * F2 + C₀) : ℕ) : ℝ) ≤ (P.mgnI g : ℝ) := by
        push_cast
        rw [h1]
        linarith
      exact_mod_cast h5
    refine ⟨hbasic, ?_, ?_, ?_, ⟨φ.A - B + hh, ?_, ?_⟩⟩
    · apply F.slopeMainSplit_of_lt φ rc _ (fun f I => by rw [hell]; exact hlowlt f I)
      intro sb V
      change F.act V ((if sb then F.imageControlRight j (P.geometry.loop g)
          else F.imageControlLeft ⟨0, by omega⟩ (P.geometry.loop g)) ++
        F.residueWord hq c (F.residueIndex hq c (if sb then F.imageControlRight j (P.geometry.loop g)
          else F.imageControlLeft ⟨0, by omega⟩ (P.geometry.loop g)) k)) = F.baseImage
      apply F.act_head_res _ _ _ (F.isIdentityLoop_residueWord hq c _) V
      intro V'
      cases sb
      · exact (F.imageControl_outgoing ⟨0, by omega⟩ j (P.geometry.loop g)
          (P.geometry.loop_returns g) V').1
      · exact (F.imageControl_outgoing ⟨0, by omega⟩ j (P.geometry.loop g)
          (P.geometry.loop_returns g) V').2
    · intro e he f I r hr
      rw [hxm]
      have h1 := hsum f I
      have h2 : e * ∑ i ∈ I, φ.inc f i ≤ c * ∑ i ∈ I, φ.inc f i := Nat.mul_le_mul_right _ he
      omega
    · rw [hxm, hmg]; omega
    · rw [hxm, hmg]; exact hoff
    · rw [hbase, hellX, hhe]
      have : B ≤ φ.A := hB1
      omega
  · obtain ⟨j, g⟩ := y
    obtain ⟨hbasic, hell, hA, hsum, hfull, hother⟩ := tsCarryFamily_spec F hq ha hc hcq hgap
      P.geometry j.val g (P.ellC g) P.b P.R (P.ellC_total g) (P.carry_room g) hk rc hrc
      (P.fam hc (Sum.inr (j, g)) k) rfl
    set φ := P.fam hc (Sum.inr (j, g)) k with hφ
    have hxm : P.xmX (Sum.inr (j, g)) = 20 * a * slopeCarryBound a c + slopeCarryBound a c := rfl
    have hmg : P.mgnX (Sum.inr (j, g)) = P.mgnC g := rfl
    have hbase : P.testBase (P.testX (Sum.inr (j, g))) =
        q ^ P.ellC g + 4 * slopeCarryBound a c - 20 * a * slopeCarryBound a c := rfl
    have hellX : P.ellX (Sum.inr (j, g)) = P.ellC g := rfl
    obtain ⟨hh, hhc, hhe⟩ := hbasic.main_base
    rw [hell] at hhe
    have hmgn := P.mgnC_ge g
    refine ⟨hbasic, ?_, ?_, ?_, ⟨hh, ?_, ?_⟩⟩
    · exact F.slopeMainSplit_carry hq φ rc j.val (by omega) (P.geometry.loop g)
        (P.geometry.loop_returns g) _ (fun sb => F.isIdentityLoop_residueWord hq c _)
        (fun sb => rfl) (by rw [hell]; exact hfull) (fun f I hfI => by rw [hell]; exact hother f I hfI)
    · intro e he f I r hr
      rw [hxm]
      have h1 := hsum f I
      have h2 : e * ∑ i ∈ I, φ.inc f i ≤ c * ∑ i ∈ I, φ.inc f i := Nat.mul_le_mul_right _ he
      omega
    · rw [hxm, hmg]; omega
    · rw [hxm, hmg]; omega
    · rw [hbase, hellX, hhe, hA]
      ring

end TSGapParams


/-! ### The strict block gap -/

/-- Paper, proof of `b:two-slopes`, paragraphs "Preparing the cuts" to "Isolating the reference
vertex": for every block avoiding the bad sets of the labels of the first kind and every incoming
configuration of images and carries, the prescribed block inputs of all families have a common
outgoing configuration and their left quotients contain the carry kernel at the full vertex. -/
theorem tsBlockGap_of_params (hq : 2 ≤ q) {a c d : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hdc : d ≤ c)
    (hcq : Nat.Coprime q c) (hgap : Nat.Coprime F.residueGap c) (hdcop : Nat.Coprime d c)
    (hcq' : Nat.Coprime c q) (hdq : Nat.Coprime d q) (P : TSGapParams j₀ F Ff hq a c) :
    TSBlockGap F Ff (tsTwoProfile j₀ O' c d hdc) hq a P.b (tsLabelGood j₀ P.bad) := by
  intro D hgood state
  have hq0 : 0 < q := by omega
  let σp := tsTwoProfile j₀ O' c d hdc
  have he_cop : ∀ o, Nat.Coprime (σp.foreign o) q := by
    rintro (j | j)
    · exact hcq'
    · exact hdq
  -- the common top choice `v`
  obtain ⟨v, hv, hvtop⟩ := exists_common_top hq0 (fun o => (Ff o).resetDigits) P.R P.L P.LR
    σp.foreign he_cop (fun o => (D o).val / q ^ (P.b - P.R)) P.v_budget
  -- the residue `k` of every family choice
  have hkex : ∀ x : P.ImageIdx ⊕ TSGapParams.CarryIdx (F := F), ∃ k, k < c ∧ ∀ o : O',
      TSMidGood (Ff (Sum.inr o)).resetDigits hq0 (P.ellX x) P.L (P.mgnX x)
        ((D (Sum.inr o)).val + d * tsCeil (q ^ P.ellX x) c (P.fam hc x 0).A k) := fun x =>
    exists_common_residue hq0 (fun o : O' => (Ff (Sum.inr o)).resetDigits) (P.L_ellX x) hc hdc
      hdcop (P.fam hc x 0).A (P.mgnX x) (P.mgnX_le x) (fun o => (D (Sum.inr o)).val)
      (P.k_budget x)
  choose k hk hkmid using hkex
  -- the facts of every choice
  have hrc : ∀ I, (state.2.2.1 I).val ≤ slopeCarryBound a c :=
    fun I => Nat.le_of_lt_succ (state.2.2.1 I).isLt
  have hrf : ∀ o I, (state.2.2.2 o I).val ≤ slopeCarryBound a c :=
    fun o I => Nat.le_of_lt_succ (state.2.2.2 o I).isLt
  have hfacts := fun x => P.choice_facts ha hc hcq hgap x (hk x) (fun I => (state.2.2.1 I).val) hrc
  have hbasic : ∀ x, TSFamilyBasic (P.fam hc x (k x)) c (k x) P.b P.R := fun x => (hfacts x).1
  -- the middle tests of all labels
  have hmid : ∀ o x, TSMidGood (Ff o).resetDigits hq0 (P.fam hc x (k x)).ell P.L (P.xmX x)
      ((D o).val + σp.foreign o * (P.fam hc x (k x)).e₀ c (k x)) := by
    intro o x
    rw [P.fam_ell]
    rcases o with j | o
    · have htest := P.good_test hgood j (P.testX x)
      rw [P.testEll_testX, P.testMargin_testX] at htest
      obtain ⟨off, hoffle, hoffeq⟩ := (hfacts x).2.2.2.2
      apply htest.shift (P.L_ellX x) off (P.xmX x) hoffle
      show ((D (Sum.inl j)).val + c * (P.fam hc x (k x)).e₀ c (k x)) % q ^ P.ellX x =
        ((D (Sum.inl j)).val + P.testBase (P.testX x) + off) % q ^ P.ellX x
      rw [hoffeq, show (D (Sum.inl j)).val + (P.testBase (P.testX x) + off + q ^ P.ellX x * k x) =
        ((D (Sum.inl j)).val + P.testBase (P.testX x) + off) + q ^ P.ellX x * k x by ring,
        Nat.add_mul_mod_self_left]
    · have h := hkmid x o
      have heq : (P.fam hc x (k x)).e₀ c (k x) = tsCeil (q ^ P.ellX x) c (P.fam hc x 0).A (k x) := by
        unfold SlopeFamily.e₀ tsCeil
        rw [P.fam_ell, P.fam_A hc x (k x) 0]
      show TSMidGood _ hq0 (P.ellX x) P.L (P.xmX x) ((D (Sum.inr o)).val + d * _)
      rw [heq]
      exact h.shift (P.L_ellX x) 0 (P.xmX x) (by have := (hfacts x).2.2.2.1; omega) _
        (by rw [Nat.add_zero])
  have hxm : ∀ o x f I, σp.foreign o * ∑ i ∈ I, (P.fam hc x (k x)).inc f i +
      (state.2.2.2 o I).val ≤ P.xmX x := fun o x f I =>
    (hfacts x).2.2.1 _ (σp.foreign_le o) f I _ (hrf o I)
  have hxZ : ∀ o x f I, σp.foreign o * ∑ i ∈ I, (P.fam hc x (k x)).inc f i +
      (state.2.2.2 o I).val < q ^ (P.fam hc x (k x)).ell := by
    intro o x f I
    have h1 := hxm o x f I
    have h2 := (hmid o x).2
    have h3 : q ^ ((P.fam hc x (k x)).ell - P.L) ≤ q ^ (P.fam hc x (k x)).ell :=
      Nat.pow_le_pow_right hq0 (Nat.sub_le _ _)
    generalize ((D o).val + σp.foreign o * (P.fam hc x (k x)).e₀ c (k x)) %
      q ^ ((P.fam hc x (k x)).ell - P.L) = w at h2
    omega
  -- the block inputs
  let ν : (P.ImageIdx ⊕ TSGapParams.CarryIdx (F := F)) × Bool × Bool → CarryInput a (q ^ P.b) :=
    fun ch => (P.fam hc ch.1 (k ch.1)).input hq c (k ch.1) P.b P.R v ch.2.1 ch.2.2
  -- the actions in literal form
  have hma : ∀ x f s, (tsAction F Ff σp hq P.b state D (ν (x, f, s))).1 =
      F.wordChoice state.1 (fun I => fixedLSDWord hq0 P.b (slopeTotal c
        ((P.fam hc x (k x)).lead c (k x) (q ^ (P.b - P.R)) v s) ((P.fam hc x (k x)).inc f) 0
          (state.2.2.1 I).val I)) := by
    intro x f s
    funext I
    show F.groupTransition (state.1 I) (tsWord hq P.b c (ν (x, f, s)) 0 (state.2.2.1 I).val I) =
      F.groupTransition (state.1 I) _
    rw [tsWord_input (hbasic x) hq hv]
  have hfa : ∀ x f s o, (tsAction F Ff σp hq P.b state D (ν (x, f, s))).2 o =
      (Ff o).wordChoice (state.2.1 o) (fun I => fixedLSDWord hq0 P.b (slopeTotal (σp.foreign o)
        ((P.fam hc x (k x)).lead c (k x) (q ^ (P.b - P.R)) v s) ((P.fam hc x (k x)).inc f)
          (D o).val (state.2.2.2 o I).val I)) := by
    intro x f s o
    funext I
    show (Ff o).groupTransition (state.2.1 o I) (tsWord hq P.b (σp.foreign o) (ν (x, f, s))
      (D o).val (state.2.2.2 o I).val I) = (Ff o).groupTransition (state.2.1 o I) _
    rw [tsWord_input (hbasic x) hq hv]
  have hforeign : ∀ x, ((tsAction F Ff σp hq P.b state D (ν (x, false, true))).2 *
      ((tsAction F Ff σp hq P.b state D (ν (x, false, false))).2)⁻¹) *
      ((tsAction F Ff σp hq P.b state D (ν (x, true, true))).2 *
        ((tsAction F Ff σp hq P.b state D (ν (x, true, false))).2)⁻¹)⁻¹ = 1 := by
    intro x
    funext o
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.one_apply, hfa]
    exact tsFamily_foreign_flat (Ff o) hq (hbasic x) P.L P.LR
      (by rw [P.fam_ell]; exact P.L_ellX x) (σp.foreign_le o) (D o).val v (hvtop o) (P.xmX x)
      (hmid o x) (fun I => (state.2.2.2 o I).val) (hxm o x) (state.2.1 o)
  -- the common outgoing data
  obtain ⟨Vo, hVo⟩ : ∃ Vo : (o : {j : Fin s // j ≠ j₀} ⊕ O') → Image (M := Mf o), ∀ o x f s' I
      (U : Image (M := Mf o)), (Ff o).act U (fixedLSDWord hq0 P.b (slopeTotal (σp.foreign o)
        ((P.fam hc x (k x)).lead c (k x) (q ^ (P.b - P.R)) v s') ((P.fam hc x (k x)).inc f)
          (D o).val (state.2.2.2 o I).val I)) = Vo o := by
    have h := fun o => (tsFamilies_foreign_outgoing (Ff o) hq (fun x => P.fam hc x (k x)) k
      hbasic P.L P.LR P.Rb (σp.foreign_le o) (D o).val v (hvtop o)
      (fun I => (state.2.2.2 o I).val) (hxZ o)).1
    choose Vo hVo using h
    exact ⟨Vo, hVo⟩
  have hdivo : ∀ o x f s' I, slopeTotal (σp.foreign o)
      ((P.fam hc x (k x)).lead c (k x) (q ^ (P.b - P.R)) v s') ((P.fam hc x (k x)).inc f)
        (D o).val (state.2.2.2 o I).val I / q ^ P.b =
      ((D o).val / q ^ (P.b - P.R) + σp.foreign o * v) / q ^ P.R := fun o =>
    (tsFamilies_foreign_outgoing (Ff o) hq (fun x => P.fam hc x (k x)) k
      hbasic P.L P.LR P.Rb (σp.foreign_le o) (D o).val v (hvtop o)
      (fun I => (state.2.2.2 o I).val) (hxZ o)).2
  have hstep : ∀ ch ch', tsConfigStep F Ff σp hq P.b (pow_pos hq0 P.b) state D (ν ch) =
      tsConfigStep F Ff σp hq P.b (pow_pos hq0 P.b) state D (ν ch') := by
    rintro ⟨x, f, s'⟩ ⟨x', f', s''⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext I
      change F.act (state.1 I) (tsWord hq P.b c (ν (x, f, s')) 0 (state.2.2.1 I).val I) =
        F.act (state.1 I) (tsWord hq P.b c (ν (x', f', s'')) 0 (state.2.2.1 I).val I)
      rw [tsWord_input (hbasic x) hq hv, tsWord_input (hbasic x') hq hv,
        (ts_main_exit F hq _ (hbasic x) _ (hfacts x).2.1 f s' I (state.1 I)).1,
        (ts_main_exit F hq _ (hbasic x') _ (hfacts x').2.1 f' s'' I (state.1 I)).1]
    · funext o I
      change (Ff o).act (state.2.1 o I) (tsWord hq P.b (σp.foreign o) (ν (x, f, s')) (D o).val
          (state.2.2.2 o I).val I) =
        (Ff o).act (state.2.1 o I) (tsWord hq P.b (σp.foreign o) (ν (x', f', s'')) (D o).val
          (state.2.2.2 o I).val I)
      rw [tsWord_input (hbasic x) hq hv, tsWord_input (hbasic x') hq hv, hVo, hVo]
    · funext I
      apply Fin.ext
      change (tsCarry (pow_pos hq0 P.b) σp.main σp.main le_rfl (ν (x, f, s')) ⟨0, pow_pos hq0 P.b⟩
          (state.2.2.1 I) I).val =
        (tsCarry (pow_pos hq0 P.b) σp.main σp.main le_rfl (ν (x', f', s'')) ⟨0, pow_pos hq0 P.b⟩
          (state.2.2.1 I) I).val
      rw [tsCarry_input (hbasic x) hq hv, tsCarry_input (hbasic x') hq hv]
      exact (ts_main_exit F hq _ (hbasic x) _ (hfacts x).2.1 f s' I (state.1 I)).2.trans
        (ts_main_exit F hq _ (hbasic x') _ (hfacts x').2.1 f' s'' I (state.1 I)).2.symm
    · funext o I
      apply Fin.ext
      change (tsCarry (pow_pos hq0 P.b) σp.main (σp.foreign o) (σp.foreign_le o) (ν (x, f, s'))
          (D o) (state.2.2.2 o I) I).val =
        (tsCarry (pow_pos hq0 P.b) σp.main (σp.foreign o) (σp.foreign_le o) (ν (x', f', s''))
          (D o) (state.2.2.2 o I) I).val
      rw [tsCarry_input (hbasic x) hq hv, tsCarry_input (hbasic x') hq hv]
      exact (hdivo o x f s' I).trans (hdivo o x' f' s'' I).symm
  -- the reference choice
  let ch₀ : (P.ImageIdx ⊕ TSGapParams.CarryIdx (F := F)) × Bool × Bool :=
    (Sum.inr (⟨0, hq0⟩, 1), false, false)
  -- the carry words
  let low : ℕ → F.transitionGroup → CubeVertex a → List (Fin q) := fun j g =>
    if hj : j < q then fun I => fixedLSDWord hq0 (P.fam hc (Sum.inr (⟨j, hj⟩, g))
        (k (Sum.inr (⟨j, hj⟩, g)))).ell
      ((P.fam hc (Sum.inr (⟨j, hj⟩, g)) (k (Sum.inr (⟨j, hj⟩, g)))).low c
        (k (Sum.inr (⟨j, hj⟩, g))) false I (state.2.2.1 I).val -
        if I = Finset.univ then q ^ (P.fam hc (Sum.inr (⟨j, hj⟩, g))
          (k (Sum.inr (⟨j, hj⟩, g)))).ell else 0)
    else fun _ => []
  let flat : ℕ → F.transitionGroup → CubeVertex a → List (Fin q) := fun j g =>
    if hj : j < q then fun I => fixedLSDWord hq0 (P.fam hc (Sum.inr (⟨j, hj⟩, g))
        (k (Sum.inr (⟨j, hj⟩, g)))).ell
      ((P.fam hc (Sum.inr (⟨j, hj⟩, g)) (k (Sum.inr (⟨j, hj⟩, g)))).low c
        (k (Sum.inr (⟨j, hj⟩, g))) true I (state.2.2.1 I).val)
    else fun _ => []
  refine ⟨Finset.univ.image ν, ⟨_, Finset.mem_image_of_mem ν (Finset.mem_univ ch₀)⟩,
    tsConfigStep F Ff σp hq P.b (pow_pos hq0 P.b) state D (ν ch₀), ?_, ?_⟩
  · intro ν' hν'
    obtain ⟨ch, -, rfl⟩ := Finset.mem_image.mp hν'
    exact hstep ch ch₀
  · refine le_trans ?_ (choiceComparisonGroup_le_finset ν (tsAction F Ff σp hq P.b state D) _
      (fun ch => Finset.mem_image_of_mem ν (Finset.mem_univ ch)))
    apply supportedMainKernel_le_of_main
    intro g hg
    have hmem := F.carryKernel_mem_of_slope_tuples hq ha P.ε_pos P.geometry
      (mainChoiceComparisonGroup (fun ch => tsAction F Ff σp hq P.b state D (ν ch)))
      (slopePadding hq P.R (c * v)) state.1 ?_ low flat ?_ ?_ hg
    · convert hmem using 1
      funext J
      by_cases hJ : J = Finset.univ <;> simp [hJ]
    · -- the edge tuples
      intro edge j g' p hap hpn T _
      obtain ⟨-, hell, hlowlt, himg, hflat⟩ := tsImageFamily_spec F hq hc hcq hgap P.ε_le
        P.geometry edge j g' p hpn T (P.ellI g') P.b P.R (P.ellI_total g') (P.robust g' edge)
        (hk (Sum.inl ⟨edge, j, g', ⟨p, Nat.lt_succ_of_le hpn⟩, T⟩)) (fun I => (state.2.2.1 I).val)
        hrc (P.fam hc (Sum.inl ⟨edge, j, g', ⟨p, Nat.lt_succ_of_le hpn⟩, T⟩)
          (k (Sum.inl ⟨edge, j, g', ⟨p, Nat.lt_succ_of_le hpn⟩, T⟩))) rfl
      exact ts_image_tuple_mem F hq _ (hbasic _) state.1 (fun I => (state.2.2.1 I).val) j
        (P.geometry.loop g') (P.geometry.loop_returns g') g' (P.geometry.loop_transition g') _
        (fun _ => F.isIdentityLoop_residueWord hq c _) (fun _ => rfl) p T (P.geometry.imageAt edge)
        (fun f I => by rw [hell]; exact hlowlt f I) (by rw [hell]; exact himg)
        (by rw [hell]; exact hflat)
        (fun ch => tsAction F Ff σp hq P.b state D (ν ch))
        (fun f s' => (Sum.inl ⟨edge, j, g', ⟨p, Nat.lt_succ_of_le hpn⟩, T⟩, f, s'))
        (fun f s' => hma _ f s') (hforeign _)
    · -- the empty vertex
      intro j _ hjq g'
      simp only [low, flat, hjq, ↓reduceDIte, tsEmpty_ne_univ ha, ↓reduceIte, Nat.sub_zero]
      unfold SlopeFamily.low
      simp
    · -- the carry tuples
      intro j hj1 hjq g'
      obtain ⟨-, -, -, -, hfull, hother⟩ := tsCarryFamily_spec F hq ha hc hcq hgap P.geometry j g'
        (P.ellC g') P.b P.R (P.ellC_total g') (P.carry_room g') (hk (Sum.inr (⟨j, hjq⟩, g')))
        (fun I => (state.2.2.1 I).val) hrc
        (P.fam hc (Sum.inr (⟨j, hjq⟩, g')) (k (Sum.inr (⟨j, hjq⟩, g')))) rfl
      have hell : (P.fam hc (Sum.inr (⟨j, hjq⟩, g')) (k (Sum.inr (⟨j, hjq⟩, g')))).ell =
          P.ellC g' := rfl
      simp only [low, flat, hjq, ↓reduceDIte]
      exact ts_carry_tuple_mem F hq _ (hbasic _) state.1 (fun I => (state.2.2.1 I).val) j
        (by omega) (P.geometry.loop g') (P.geometry.loop_returns g') _
        (fun _ => F.isIdentityLoop_residueWord hq c _) (fun _ => rfl)
        (by rw [hell]; exact hfull) (fun f I hfI => by rw [hell]; exact hother f I hfI)
        (fun ch => tsAction F Ff σp hq P.b state D (ν ch))
        (fun f s' => (Sum.inr (⟨j, hjq⟩, g'), f, s')) (fun f s' => hma _ f s') (hforeign _)

end GelfondSarnak.ArithmeticTools
