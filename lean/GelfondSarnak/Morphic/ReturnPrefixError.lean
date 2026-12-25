import GelfondSarnak.Morphic.NeutralLower

/-!
# (d:prefix-error) from Lemma d:return-space

Paper, subsection d:returns: "By Lemma d:return-space, for every active-prefix difference `V`,
(d:prefix-error) `|V(Mg(S^{-1}z) − ρg(z))| ≤ C₀`, and the difference of this quantity at `z, z'`
is at most `C₀‖z − z'‖_∞`. These are finite-class bounds, not an eigenvector identity on the
whole alphabet."

* `prefixDefect_returnSpace`: the defect vanishes on the return space (by
  (d:return-eigen));
* `exists_segment`, `prefix_sub_mem`: the difference of two prefix rows of `σ^k(a)` before
  active occurrences of `b, b'` agrees modulo `𝓡` with a fixed representative of `(b, b')`
  (Lemma d:return-space, second assertion);
* `prefixError_of_eigen`: (d:prefix-error) with its Lipschitz version;
* `ReturnAsymptoticsCore` (proved from `ReturnJordan` in `ReturnJordanReduction.lean`): the return
  asymptotics without (d:prefix-error);
* `returnAsymptotics_of`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- (d:return-eigen) on the return space `𝓡`, general `ρ`. -/
theorem eigen_returnSpace_rho {a₀ : D.Letter} {n : ℕ} {ρ : ℝ} {ζ : Fin n → ℂ}
    {v : Fin n → D.Letter → ℂ}
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c = ρ * ζ i * ∑ c, (V c : ℂ) * v i c)
    {U : D.Letter → ℚ} (hU : U ∈ D.returnSpace a₀) (i : Fin n) :
    ∑ c, (∑ b, (U b : ℂ) * (D.incidence b c : ℂ)) * v i c =
      ρ * ζ i * ∑ c, (U c : ℂ) * v i c := by
  induction hU using Submodule.span_induction with
  | mem V hV => exact heig V hV i
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    linear_combination hx + hy
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
    have h1 : ∀ c, (∑ b, (a : ℂ) * (x b : ℂ) * (D.incidence b c : ℂ)) =
        (a : ℂ) * ∑ b, (x b : ℂ) * (D.incidence b c : ℂ) := fun c => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [h1]
    have h2 : ∑ c, (a : ℂ) * (∑ b, (x b : ℂ) * (D.incidence b c : ℂ)) * v i c =
        (a : ℂ) * ∑ c, (∑ b, (x b : ℂ) * (D.incidence b c : ℂ)) * v i c := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    have h3 : ∑ c, (a : ℂ) * (x c : ℂ) * v i c = (a : ℂ) * ∑ c, (x c : ℂ) * v i c := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [h2, h3, hx]
    ring

/-- The defect of a rational row. -/
def defQ {n : ℕ} (ρ : ℝ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (U : D.Letter → ℚ)
    (z : Fin n → ℂ) : ℝ :=
  D.prefixDefect ρ ζ v (fun c => (U c : ℝ)) z

/-- The defect vanishes on the return space. -/
theorem defQ_returnSpace {a₀ : D.Letter} {n : ℕ} {ρ : ℝ} {ζ : Fin n → ℂ}
    {v : Fin n → D.Letter → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1)
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c = ρ * ζ i * ∑ c, (V c : ℂ) * v i c)
    {U : D.Letter → ℚ} (hU : U ∈ D.returnSpace a₀) (z : Fin n → ℂ) :
    D.defQ ρ ζ v U z = 0 := by
  unfold defQ prefixDefect
  beta_reduce
  have h1 : ∀ i, (∑ c, ((∑ b, (U b : ℝ) * (D.incidence b c : ℝ) : ℝ) : ℂ) * v i c) =
      ρ * ζ i * ∑ c, ((U c : ℝ) : ℂ) * v i c := by
    intro i
    have := D.eigen_returnSpace_rho heig hU i
    push_cast
    exact this
  have h2 : ∀ i, rotZ ζ (-1) z i * (ρ * ζ i * ∑ c, ((U c : ℝ) : ℂ) * v i c) =
      (ρ : ℂ) * (z i * ∑ c, ((U c : ℝ) : ℂ) * v i c) := by
    intro i
    have hne : ζ i ≠ 0 := ne_zero_of_norm_one (hζ i)
    simp only [rotZ, zpow_neg, zpow_one]
    field_simp
  have hA : ∑ c, (∑ b, (U b : ℝ) * (D.incidence b c : ℝ)) * gCol v (rotZ ζ (-1) z) c =
      ρ * ∑ c, (U c : ℝ) * gCol v z c := by
    rw [sum_mul_gCol, sum_mul_gCol]
    simp only [h1, h2]
    rw [← Finset.mul_sum, Complex.re_ofReal_mul]
  linarith

theorem defQ_sub {n : ℕ} (ρ : ℝ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ)
    (U U' : D.Letter → ℚ) (z : Fin n → ℂ) :
    D.defQ ρ ζ v (U - U') z = D.defQ ρ ζ v U z - D.defQ ρ ζ v U' z := by
  unfold defQ prefixDefect
  simp only [Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem defQ_neg {n : ℕ} (ρ : ℝ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ)
    (U : D.Letter → ℚ) (z : Fin n → ℂ) : D.defQ ρ ζ v (-U) z = -D.defQ ρ ζ v U z := by
  unfold defQ prefixDefect
  simp only [Pi.neg_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-- The defect is linear in the point. -/
theorem defQ_sub_point {n : ℕ} (ρ : ℝ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ)
    (U : D.Letter → ℚ) (z z' : Fin n → ℂ) :
    D.defQ ρ ζ v U z - D.defQ ρ ζ v U z' = D.defQ ρ ζ v U (z - z') := by
  unfold defQ prefixDefect
  rw [← rotZ_sub]
  simp only [← gCol_sub, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The bound `B(U) = (Σ_c |(UM)_c| + |ρ| Σ_c |U_c|) G` of the defect. -/
def defBound {n : ℕ} (ρ : ℝ) (v : Fin n → D.Letter → ℂ) (U : D.Letter → ℚ) : ℝ :=
  (∑ c, |∑ b, (U b : ℝ) * (D.incidence b c : ℝ)| + |ρ| * ∑ c, |(U c : ℝ)|) *
    ∑ c, ∑ i, ‖v i c‖

theorem defBound_nonneg {n : ℕ} (ρ : ℝ) (v : Fin n → D.Letter → ℂ) (U : D.Letter → ℚ) :
    0 ≤ D.defBound ρ v U := by
  unfold defBound
  refine mul_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem abs_defQ_le {n : ℕ} {ζ : Fin n → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1) (ρ : ℝ)
    (v : Fin n → D.Letter → ℂ) (U : D.Letter → ℚ) (y : Fin n → ℂ) :
    |D.defQ ρ ζ v U y| ≤ D.defBound ρ v U * ‖y‖ := by
  unfold defQ prefixDefect defBound
  set G := ∑ c, ∑ i, ‖v i c‖ with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : |∑ c, (∑ b, (U b : ℝ) * (D.incidence b c : ℝ)) * gCol v (rotZ ζ (-1) y) c| ≤
      (∑ c, |∑ b, (U b : ℝ) * (D.incidence b c : ℝ)|) * (‖y‖ * G) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := D.abs_gCol_le_sum v (z := rotZ ζ (-1) y) c
    rwa [norm_rotZ hζ] at this
  have h2 : |∑ c, (U c : ℝ) * gCol v y c| ≤ (∑ c, |(U c : ℝ)|) * (‖y‖ * G) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (D.abs_gCol_le_sum v c) (abs_nonneg _)
  have h3 : |ρ * ∑ c, (U c : ℝ) * gCol v y c| ≤ |ρ| * ((∑ c, |(U c : ℝ)|) * (‖y‖ * G)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  calc _ ≤ |∑ c, (∑ b, (U b : ℝ) * (D.incidence b c : ℝ)) * gCol v (rotZ ζ (-1) y) c| +
        |ρ * ∑ c, (U c : ℝ) * gCol v y c| := abs_sub _ _
    _ ≤ _ := by
      have := add_le_add h1 h3
      calc _ ≤ _ := this
        _ = _ := by ring

/-- The segment between two positions of a word. -/
theorem exists_segment {α : Type*} {L : List α} {i i' : ℕ} {b b' : α} (hii : i < i')
    (hi : L[i]? = some b) (hi' : L[i']? = some b') :
    ∃ s : List α, (b :: s ++ [b']) <:+: L ∧
      ∀ c [BEq α] [LawfulBEq α], (L.take i').count c = (L.take i).count c + (b :: s).count c := by
  have hlt' : i' < L.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hi'
    cases hi'
  set X := (L.take i').drop i with hX
  have hsplit1 : L.take i' = L.take i ++ X := by
    rw [hX]
    conv_lhs => rw [← List.take_append_drop i (L.take i')]
    rw [List.take_take, Nat.min_eq_left hii.le]
  have hX0 : X[0]? = some b := by
    rw [hX, List.getElem?_drop, Nat.add_zero, List.getElem?_take_of_lt hii, hi]
  obtain ⟨s, hs⟩ : ∃ s, X = b :: s := by
    cases hXc : X with
    | nil => rw [hXc] at hX0; cases hX0
    | cons x s =>
      rw [hXc] at hX0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hX0
      exact ⟨s, by rw [hX0]⟩
  have hdrop : L.drop i' = b' :: L.drop (i' + 1) := by
    rw [List.drop_eq_getElem_cons hlt']
    congr 1
    rw [List.getElem?_eq_getElem hlt'] at hi'
    exact Option.some.inj hi'
  refine ⟨s, ⟨L.take i, L.drop (i' + 1), ?_⟩, fun c _ _ => ?_⟩
  · conv_rhs => rw [← List.take_append_drop i' L, hsplit1, hdrop, hs]
    simp
  · rw [hsplit1, hs, List.count_append]

/-- A fixed representative of the legal segments from `b` to `b'`. -/
def segRep (a₀ b b' : D.Letter) : D.Letter → ℚ :=
  open Classical in
  if h : ∃ s, D.Legal a₀ (b :: s ++ [b']) then D.wordRow (b :: h.choose) else 0

/-- Paper, Lemma d:return-space, last assertion: "differences of prefixes ending at active
occurrences lie in finitely many classes modulo `𝓡`." -/
theorem prefix_sub_mem (hD : D.Decorated) {a₀ a b b' : D.Letter} (ha : D.Active a₀ a)
    (hb : D.Active a₀ b) (hb' : D.Active a₀ b') {k i i' : ℕ} (hii : i < i')
    (hi : (D.letterIter k a)[i]? = some b) (hi' : (D.letterIter k a)[i']? = some b') :
    (fun c => (D.prefixRow k a i' c : ℚ) - D.prefixRow k a i c) - D.segRep a₀ b b' ∈
      D.returnSpace a₀ := by
  obtain ⟨s, hinf, hcount⟩ := exists_segment hii hi hi'
  have hleg : D.Legal a₀ (b :: s ++ [b']) := ⟨k, a, ha, hinf⟩
  have hex : ∃ s, D.Legal a₀ (b :: s ++ [b']) := ⟨s, hleg⟩
  have hrep : D.segRep a₀ b b' = D.wordRow (b :: hex.choose) := by
    unfold segRep
    exact dite_eq_left_of_eq_true (eq_true hex)
  have hrow : (fun c => (D.prefixRow k a i' c : ℚ) - D.prefixRow k a i c) = D.wordRow (b :: s) := by
    funext c
    simp only [prefixRow, wordRow]
    rw [hcount c]
    push_cast
    ring
  rw [hrow, hrep]
  exact D.wordRow_sub_mem_returnSpace hD.2.1 hb hb' hleg hex.choose_spec

/-- Paper, subsection d:returns, (d:prefix-error) with its Lipschitz version, from
(d:return-eigen) on the return rows and Lemma d:return-space. -/
theorem prefixError_of_eigen (hD : D.Decorated) {a₀ : D.Letter} {n : ℕ} {ρ : ℝ}
    {ζ : Fin n → ℂ} {v : Fin n → D.Letter → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1)
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c = ρ * ζ i * ∑ c, (V c : ℂ) * v i c) :
    ∃ C₀ : ℝ, ∀ (k : ℕ) (a : D.Letter) (i i' : ℕ) (b b' : D.Letter),
      D.Active a₀ a → D.Active a₀ b → D.Active a₀ b' →
      (D.letterIter k a)[i]? = some b → (D.letterIter k a)[i']? = some b' →
      ∀ z ∈ orbitZ ζ, ∀ z' ∈ orbitZ ζ,
        |D.prefixDefect ρ ζ v (fun c => (D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) z| ≤
          C₀ ∧
        |D.prefixDefect ρ ζ v (fun c => (D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) z -
          D.prefixDefect ρ ζ v (fun c => (D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) z'| ≤
          C₀ * ‖z - z'‖ := by
  obtain ⟨B, hB⟩ : ∃ B : D.Letter → D.Letter → ℝ,
      B = fun b b' => D.defBound ρ v (D.segRep a₀ b b') := ⟨_, rfl⟩
  have hBdef : ∀ b b', B b b' = D.defBound ρ v (D.segRep a₀ b b') := fun b b' => by rw [hB]
  have hB0 : ∀ b b', 0 ≤ B b b' := fun b b' => by rw [hBdef]; exact D.defBound_nonneg ρ v _
  refine ⟨∑ b, ∑ b', B b b', ?_⟩
  set C₀ := ∑ b, ∑ b', B b b' with hC₀
  have hBle : ∀ b b', D.defBound ρ v (D.segRep a₀ b b') ≤ C₀ := fun b b' => by
    rw [← hBdef]
    exact (Finset.single_le_sum (f := fun b' => B b b') (fun x _ => hB0 b x)
      (Finset.mem_univ b')).trans (Finset.single_le_sum (f := fun b => ∑ b', B b b')
        (fun x _ => Finset.sum_nonneg fun y _ => hB0 x y) (Finset.mem_univ b))
  have hC0 : 0 ≤ C₀ := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hB0 x y
  -- the defect of `±Q` for a representative `Q`
  have hkey : ∀ (U Q : D.Letter → ℚ), U - Q ∈ D.returnSpace a₀ →
      (∀ y, |D.defQ ρ ζ v Q y| ≤ C₀ * ‖y‖) →
      ∀ z ∈ orbitZ ζ, ∀ z' ∈ orbitZ ζ,
        |D.defQ ρ ζ v U z| ≤ C₀ ∧ |D.defQ ρ ζ v U z - D.defQ ρ ζ v U z'| ≤ C₀ * ‖z - z'‖ := by
    intro U Q hUQ hQ z hz z' hz'
    have hU : ∀ y, D.defQ ρ ζ v U y = D.defQ ρ ζ v Q y := by
      intro y
      have h0 := D.defQ_returnSpace hζ heig hUQ y
      rw [D.defQ_sub] at h0
      linarith
    have hz1 := norm_le_one_of_mem_orbitZ hζ hz
    refine ⟨?_, ?_⟩
    · rw [hU]
      calc _ ≤ C₀ * ‖z‖ := hQ z
        _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hz1 hC0
        _ = C₀ := mul_one _
    · rw [hU, hU, D.defQ_sub_point]
      exact hQ _
  intro k a i i' b b' ha hb hb' hi hi' z hz z' hz'
  set Uq : D.Letter → ℚ := fun c => (D.prefixRow k a i c : ℚ) - D.prefixRow k a i' c with hUq
  have hcast : (fun c => (D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) =
      fun c => ((Uq c : ℚ) : ℝ) := by
    funext c
    simp [hUq]
  have hdef : ∀ y, D.prefixDefect ρ ζ v (fun c => (D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) y =
      D.defQ ρ ζ v Uq y := fun y => by rw [hcast]; rfl
  simp only [hdef]
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · -- `U = −(P_{i'} − P_i)`, representative `−segRep b b'`
    have hmem := D.prefix_sub_mem hD ha hb hb' hlt hi hi'
    refine hkey Uq (-D.segRep a₀ b b') ?_ ?_ z hz z' hz'
    · have : Uq - -D.segRep a₀ b b' =
          -((fun c => (D.prefixRow k a i' c : ℚ) - D.prefixRow k a i c) - D.segRep a₀ b b') := by
        funext c
        simp [hUq]
        ring
      rw [this]
      exact neg_mem hmem
    · intro y
      rw [D.defQ_neg, abs_neg]
      exact (D.abs_defQ_le hζ ρ v _ y).trans
        (mul_le_mul_of_nonneg_right (hBle b b') (norm_nonneg _))
  · subst heq
    have h0 : Uq = 0 := by
      funext c
      simp [hUq]
    refine hkey Uq 0 (by rw [h0, sub_zero]; exact Submodule.zero_mem _) ?_ z hz z' hz'
    intro y
    have : D.defQ ρ ζ v 0 y = 0 := by simp [defQ, prefixDefect]
    rw [this, abs_zero]
    exact mul_nonneg hC0 (norm_nonneg _)
  · have hmem := D.prefix_sub_mem hD ha hb' hb hgt hi' hi
    refine hkey Uq (D.segRep a₀ b' b) hmem ?_ z hz z' hz'
    intro y
    exact (D.abs_defQ_le hζ ρ v _ y).trans
      (mul_le_mul_of_nonneg_right (hBle b' b) (norm_nonneg _))

end MorphicPresentation

open MorphicPresentation

/-- Statement, proved (`returnAsymptoticsCore_of` in `ReturnJordanReduction.lean`, from
`ReturnJordan`). Paper, subsection d:returns, the paragraph "On `𝓡*` consider `U` …" without
the last sentence ((d:prefix-error), proved from Lemma d:return-space, `prefixError_of_eigen`):
in the setting of `TranslationConfigurations` there are `ρ, h` and retained roots `ρζ_i` with
columns `v_i` such that `1 ≤ ρ < Λ`, `|ζ_i| = 1`, the `ζ_i` distinct, (d:return-eigen) on the
return rows, `g(z)|_𝓡 ≠ 0` on `Z`, and (d:return-asymptotic) for the return rows
`V = P_k(i) − P_k(i')`. -/
def ReturnAsymptoticsCore : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν], Ergodic D.orbitShift ν →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ → (∃ z ∈ D.returnRoots a₀, z ≠ (Λ : ℂ) ∧ 1 ≤ ‖z‖) →
    ∀ r : D.Letter → ℝ, (∀ c, ¬ D.Active a₀ c → r c = 0) →
      (∀ a, D.Active a₀ a →
        Tendsto (fun m => ((D.tile m a).length : ℝ) / Λ ^ m) atTop (𝓝 (r a))) →
    ∃ (ρ : ℝ) (h n : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ),
      1 ≤ ρ ∧ ρ < Λ ∧ (∀ i, ‖ζ i‖ = 1) ∧ Function.Injective ζ ∧
      (∀ V ∈ D.returnRows a₀, ∀ i,
        ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c =
          ρ * ζ i * ∑ c, (V c : ℂ) * v i c) ∧
      (∀ z ∈ orbitZ ζ, ∃ V ∈ D.returnRows a₀, ∑ c, (V c : ℝ) * gCol v z c ≠ 0) ∧
      ∀ (k : ℕ) (a : D.Letter) (i i' : ℕ) (β : D.Letter), D.Active a₀ a → D.Active a₀ β →
        (D.letterIter k a)[i]? = some β → (D.letterIter k a)[i']? = some β →
        Tendsto (fun m : ℕ =>
          (∑ c, ((D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) * ((D.tile m c).length : ℝ) -
            Λ ^ m * ∑ c, ((D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) * r c) /
            ((m : ℝ) ^ h * ρ ^ m) -
          ∑ c, ((D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) *
            gCol v (fun j => ζ j ^ m) c) atTop (𝓝 0)

/-- `ReturnAsymptotics` from its core: (d:prefix-error) by Lemma d:return-space. -/
theorem returnAsymptotics_of (h : ReturnAsymptoticsCore) : ReturnAsymptotics := by
  intro D hD ν _ hν a₀ hgr hmass hpred Λ hΛ hroot r hr0 hr
  obtain ⟨ρ, hh, n, ζ, v, hρ1, hρΛ, hζ, hinj, heig, hnv, hasym⟩ :=
    h D hD ν hν a₀ hgr hmass hpred Λ hΛ hroot r hr0 hr
  exact ⟨ρ, hh, n, ζ, v, ⟨hρ1, hρΛ, hζ, hinj, heig, D.prefixError_of_eigen hD hζ heig, hnv⟩,
    hasym⟩

end

end GelfondSarnak.Morphic
