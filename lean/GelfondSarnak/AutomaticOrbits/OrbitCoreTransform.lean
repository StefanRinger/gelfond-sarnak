import GelfondSarnak.AutomaticOrbits.OrbitCylinder

/-!
# The transformation automaton and the point-indicator expansion

Paper, proof of Theorem `thm:automatic-orbit` / Corollary `cor:automatic-rate`
(`integer-automata.tex`, §`b:orbit-points`): "For each good tuple `r_a mod q_a^{l_a}` in
Lemma `b:z1-cylinder`, the cylinder is a bounded function of the tuple of `A^♯_a(P(n)+b_a)`.
Expand this function into point indicators on the product of their fixed finite output sets,
with coefficients bounded by one."

* `OrbitCoreT.transAut M`: the transformation automaton on `S → S` (initial state `id`, a digit
  acts by composition), whose state after reading `[y]` is `δ_{[y]}`.
* `OrbitCoreT.sharp M hq o y = A^♯(y) = (o(δ_{[y]}(s)))_s` and its finite value set
  `OrbitCoreT.sharpVals o`.
* `OrbitCoreT.indRow o v`: the output row `φ ↦ 1[o ∘ φ = v]` of the transformation automaton
  (modulus at most one, invariant under high zero padding when `o` is), whose LSD output is the
  point indicator `1[A^♯(y) = v]`.
* `OrbitCoreT.expand_point_indicators`: `Φ((A^♯_c(y_c))_c) = ∑_v Φ(v) ∏_c 1[A^♯_c(y_c) = v_c]`.
* `OrbitCoreT.cylinder_vector`: Lemma `b:z1-cylinder` for vector outputs (coordinatewise).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.AutomaticOrbits

open Classical
open GelfondSarnak.Automata

namespace OrbitCoreT

variable {q : ℕ} {S : Type}

/-- The transformation automaton: states are maps `S → S`, the initial state is `id`, and a
digit acts by post-composition with its transition. -/
def transAut (M : Automaton q S) : Automaton q (S → S) where
  initial := id
  step d φ := fun s => M.step d (φ s)

theorem transAut_run (M : Automaton q S) (w : List (Fin q)) (φ : S → S) :
    (transAut M).run w φ = fun s => M.run w (φ s) := by
  induction w generalizing φ with
  | nil => rfl
  | cons d w ih =>
      rw [Automaton.run_cons, ih]
      rfl

/-- `A^♯(y) = (o(δ_{[y]}(s)))_{s ∈ S}`. -/
def sharp (M : Automaton q S) (hq : 2 ≤ q) {A : Type} (o : S → A) (y : ℕ) : S → A :=
  fun s => o (M.run (lsdDigits hq y) s)

/-- The finite set of values of `A^♯`. -/
def sharpVals [Fintype S] [DecidableEq S] {A : Type} (o : S → A) : Finset (S → A) :=
  Finset.univ.image fun φ : S → S => fun s => o (φ s)

theorem sharp_mem [Fintype S] [DecidableEq S] (M : Automaton q S) (hq : 2 ≤ q) {A : Type} (o : S → A) (y : ℕ) :
    sharp M hq o y ∈ sharpVals o :=
  Finset.mem_image.2 ⟨M.run (lsdDigits hq y), Finset.mem_univ _, rfl⟩

/-- The point-indicator output row `φ ↦ 1[o ∘ φ = v]`. -/
def indRow {A : Type} (o : S → A) (v : S → A) (φ : S → S) : ℂ :=
  if (fun s => o (φ s)) = v then 1 else 0

theorem norm_indRow_le {A : Type} (o : S → A) (v : S → A) (φ : S → S) :
    ‖indRow o v φ‖ ≤ 1 := by
  unfold indRow
  split_ifs <;> simp

theorem indRow_zero (M : Automaton q S) (hq : 2 ≤ q) {A : Type} (o : S → A)
    (hzero : ∀ s, o (M.step ⟨0, by omega⟩ s) = o s) (v : S → A) (φ : S → S) :
    indRow o v ((transAut M).step ⟨0, by omega⟩ φ) = indRow o v φ := by
  unfold indRow transAut
  simp only [hzero]

theorem lsdOutput_indRow (M : Automaton q S) (hq : 2 ≤ q) {A : Type} (o : S → A)
    (v : S → A) (y : ℕ) :
    (transAut M).lsdOutput hq (indRow o v) y = if sharp M hq o y = v then 1 else 0 := by
  unfold Automaton.lsdOutput indRow sharp
  rw [transAut_run]
  rfl

/-- Paper: proof of `thm:automatic-orbit`, "Expand this function into point indicators on the
product of their fixed finite output sets". -/
theorem expand_point_indicators {t' : ℕ} {Q : Fin t' → ℕ} (hQ : ∀ c, 2 ≤ Q c)
    {S : Fin t' → Type} [∀ c, Fintype (S c)] [∀ c, DecidableEq (S c)]
    (M : ∀ c, Automaton (Q c) (S c)) {A : Type} (o : ∀ c, S c → A)
    (Φ : (∀ c, S c → A) → ℂ) (y : Fin t' → ℕ) :
    Φ (fun c => sharp (M c) (hQ c) (o c) (y c)) =
      ∑ v ∈ Fintype.piFinset (fun c => sharpVals (o c)),
        Φ v * ∏ c, (transAut (M c)).lsdOutput (hQ c) (indRow (o c) (v c)) (y c) := by
  rw [Finset.sum_eq_single (fun c => sharp (M c) (hQ c) (o c) (y c))]
  · simp only [lsdOutput_indRow, ite_true, Finset.prod_const_one, mul_one]
  · intro v _ hv
    have hex : ∃ c, sharp (M c) (hQ c) (o c) (y c) ≠ v c := by
      by_contra hcon
      push Not at hcon
      exact hv (funext fun c => (hcon c).symm)
    obtain ⟨c, hc⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ c) (by rw [lsdOutput_indRow]; exact if_neg hc),
      mul_zero]
  · intro hnot
    exact absurd (Fintype.mem_piFinset.2 fun c => sharp_mem (M c) (hQ c) (o c) (y c)) hnot

/-- A positive lower bound for finitely many positive reals. -/
theorem exists_pos_le {t : ℕ} (f : Fin t → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i, ε ≤ f i := by
  refine ⟨(1 + ∑ i, (f i)⁻¹)⁻¹, ?_, ?_, ?_⟩
  · have : 0 ≤ ∑ i, (f i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hf i)).le
    positivity
  · have : 0 ≤ ∑ i, (f i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hf i)).le
    rw [inv_le_one₀ (by positivity)]
    linarith
  · intro i
    have h1 : (f i)⁻¹ ≤ ∑ j, (f j)⁻¹ :=
      Finset.single_le_sum (f := fun j => (f j)⁻¹) (fun j _ => (inv_pos.2 (hf j)).le)
        (Finset.mem_univ i)
    have h2 : (f i)⁻¹ ≤ 1 + ∑ j, (f j)⁻¹ := by linarith
    have := hf i
    calc (1 + ∑ j, (f j)⁻¹)⁻¹ ≤ ((f i)⁻¹)⁻¹ :=
          inv_anti₀ (inv_pos.2 this) h2
      _ = f i := inv_inv _

/-- Paper: Lemma `b:z1-cylinder` ("One transformation for a long cylinder") for an output with
values in `Fin t → ℂ`, coordinatewise: for all but `O(q^{(1−ε)l})` residues `r mod q^l` the block
`(a(y), …, a(y+H−1))` for `y ≡ r` is a function of `A^♯(y)`, depending on `r, l, H`. -/
theorem cylinder_vector [Fintype S] [DecidableEq S] (hq : 2 ≤ q) (M : Automaton q S) {t : ℕ} (o : S → Fin t → ℂ)
    (hzero : ∀ s, o (M.step ⟨0, by omega⟩ s) = o s) :
    ∃ ε K : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ K ∧ ∀ l H : ℕ, 1 ≤ H → H ^ 4 ≤ q ^ l →
      ∃ bad : Finset ℕ, bad ⊆ Finset.range (q ^ l) ∧
        (bad.card : ℝ) ≤ K * (q : ℝ) ^ ((1 - ε) * (l : ℝ)) ∧
        ∃ WF : ℕ → (S → Fin t → ℂ) → (Fin H → Fin t → ℂ), ∀ y : ℕ, y % q ^ l ∉ bad →
          (fun j : Fin H => M.lsdOutput hq o (y + j)) = WF (y % q ^ l) (sharp M hq o y) := by
  have hcyl : ∀ i : Fin t, ∃ ε K : ℝ, 0 < ε ∧ ∀ l H : ℕ, 1 ≤ H → H ^ 4 ≤ q ^ l →
      ∃ bad : Finset ℕ, bad ⊆ Finset.range (q ^ l) ∧
        (bad.card : ℝ) ≤ K * (q : ℝ) ^ ((1 - ε) * (l : ℝ)) ∧
        ∀ r : ℕ, r < q ^ l → r ∉ bad → ∃ Ψ : (S → ℂ) → (Fin H → ℂ),
          ∀ y : ℕ, y % q ^ l = r →
            (fun j : Fin H => M.lsdOutput hq (fun s => o s i) (y + j)) =
              Ψ (fun s : S => o (M.run (lsdDigits hq y) s) i) := fun i =>
    zOneCylinder_holds q hq S M (fun s => o s i) (fun s => by rw [hzero s])
  choose εi Ki hεi hbad using hcyl
  obtain ⟨ε, hε, hε1, hεle⟩ := exists_pos_le εi hεi
  refine ⟨ε, ∑ i, max (Ki i) 0, hε, hε1, Finset.sum_nonneg fun i _ => le_max_right _ _, ?_⟩
  intro l H hH hHl
  have hb := fun i => hbad i l H hH hHl
  choose bad hbadsub hbadcard Ψ hΨ using hb
  refine ⟨Finset.univ.biUnion bad, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hr
    exact hbadsub i hi
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    calc ((Finset.univ.biUnion bad).card : ℝ) ≤ ∑ i, ((bad i).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ i, max (Ki i) 0 * (q : ℝ) ^ ((1 - ε) * (l : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => (hbadcard i).trans ?_
          have hpow : (q : ℝ) ^ ((1 - εi i) * (l : ℝ)) ≤ (q : ℝ) ^ ((1 - ε) * (l : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le hq1
            have := hεle i
            have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
            nlinarith
          exact mul_le_mul (le_max_left _ _) hpow (by positivity) (le_max_right _ _)
      _ = (∑ i, max (Ki i) 0) * (q : ℝ) ^ ((1 - ε) * (l : ℝ)) := by rw [Finset.sum_mul]
  · refine ⟨fun r v => fun j i => if h : r < q ^ l ∧ r ∉ bad i then
        Ψ i r h.1 h.2 (fun s => v s i) j else 0, ?_⟩
    intro y hy
    funext j i
    have hlt : y % q ^ l < q ^ l := Nat.mod_lt _ (pow_pos (by omega) l)
    have hni : y % q ^ l ∉ bad i := fun h => hy (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)
    dsimp only
    rw [dif_pos (And.intro hlt hni)]
    have := congrFun (hΨ i (y % q ^ l) hlt hni y rfl) j
    exact this

end OrbitCoreT

end GelfondSarnak.AutomaticOrbits
