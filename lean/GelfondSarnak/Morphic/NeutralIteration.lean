import GelfondSarnak.Morphic.NeutralMultidepthProof

/-!
# Lemma d:neutral-diameters: the upper, Lipschitz and level bounds

Paper, subsection d:returns, proof of Lemma d:neutral-diameters: "A depth-`k` prefix
difference is `VM + Q − Q'` with `V` a depth-`(k−1)` difference and `Q, Q'` from a fixed finite
set. Equation (d:prefix-error), including its Lipschitz version, proves the upper, Lipschitz, and
level bounds by iteration."

* `exists_block_of_getElem?`, `active_parent`: the parent of an active position is an active
  position one level up;
* `prefVal`: `(P_k(a, j) − P_k(a, j'))g(S^{-k}z)`;
* `prefVal_step`: one step of the iteration, error at most `C'` and Lipschitz `C'`;
* `prefVal_ancestor`: `L` steps;
* `NeutralDiameterLower` (proved in `NeutralLower.lean`): the lower half of (d:neutral-size);
* `neutralDiameters_of`: Lemma d:neutral-diameters from its lower half.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

/-- A position of a `flatMap` lies in the block of one entry. -/
theorem exists_block_of_getElem? {α β : Type*} (f : α → List β) :
    ∀ (l : List α) (j : ℕ) (x : β), (l.flatMap f)[j]? = some x →
      ∃ π b j₁, l[π]? = some b ∧ j₁ < (f b).length ∧
        j = ((l.take π).flatMap f).length + j₁ ∧ (f b)[j₁]? = some x
  | [], j, x, h => by simp at h
  | b :: t, j, x, h => by
    rw [List.flatMap_cons] at h
    by_cases hj : j < (f b).length
    · refine ⟨0, b, j, by simp, hj, by simp, ?_⟩
      rwa [List.getElem?_append_left hj] at h
    · rw [List.getElem?_append_right (by omega)] at h
      obtain ⟨π, b', j₁, h1, h2, h3, h4⟩ := exists_block_of_getElem? f t _ x h
      refine ⟨π + 1, b', j₁, by simpa using h1, h2, ?_, h4⟩
      rw [List.take_succ_cons, List.flatMap_cons, List.length_append]
      omega

theorem gCol_sub {ι α : Type*} [Fintype ι] (v : ι → α → ℂ) (z w : ι → ℂ) (c : α) :
    gCol v z c - gCol v w c = gCol v (z - w) c := by
  simp only [gCol, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Complex.sub_re]

theorem abs_gCol_le {n : ℕ} {α : Type*} (v : Fin n → α → ℂ) (z : Fin n → ℂ) (c : α) :
    |gCol v z c| ≤ ‖z‖ * ∑ i, ‖v i c‖ := by
  unfold gCol
  calc |(∑ i, z i * v i c).re| ≤ ‖∑ i, z i * v i c‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ‖z i * v i c‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖z‖ * ‖v i c‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (norm_nonneg _)
    _ = ‖z‖ * ∑ i, ‖v i c‖ := by rw [Finset.mul_sum]

theorem abs_sum_mul_le {α : Type*} [Fintype α] (u w : α → ℝ) {U W : ℝ} (hu : ∀ c, |u c| ≤ U)
    (hw : ∀ c, |w c| ≤ W) : |∑ c, u c * w c| ≤ Fintype.card α * (U * W) := by
  calc |∑ c, u c * w c| ≤ ∑ c, |u c * w c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : α, U * W := Finset.sum_le_sum fun c _ => by
        rw [abs_mul]
        exact mul_le_mul (hu c) (hw c) (abs_nonneg _) ((abs_nonneg _).trans (hu c))
    _ = Fintype.card α * (U * W) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- The parent of an active position of `σ^{k+1}(a)` is an active position of `σ^k(a)`. -/
theorem active_parent {a₀ a β : D.Letter} (ha : D.Active a₀ a) {k j : ℕ}
    (hj : (D.letterIter (k + 1) a)[j]? = some β) (hβ : D.Active a₀ β) :
    ∃ π b j₁, (D.letterIter k a)[π]? = some b ∧ D.Active a₀ b ∧
      j₁ < (D.letterIter 1 b).length ∧ j = D.blockStart 1 k a π + j₁ := by
  rw [Nat.add_comm, D.letterIter_add 1 k a] at hj
  obtain ⟨π, b, j₁, hπ, hj₁, hjeq, hβb⟩ := exists_block_of_getElem? _ _ j β hj
  refine ⟨π, b, j₁, hπ, ?_, hj₁, hjeq⟩
  have hmem : b ∈ D.letterIter k a := List.mem_of_getElem? hπ
  have hreach : D.Reaches b a₀ := by
    refine D.reaches_trans ⟨1, le_rfl, List.mem_of_getElem? hβb⟩ hβ.2
  rcases D.closed₀_of_mem_letterIter (Or.inl ha) k b hmem with h | h
  · exact h
  · exact (h hreach).elim

/-- The letter counts of `σ` over a list: `count_c(σ(l)) = Σ_b count_b(l) M_{bc}`. -/
theorem count_flatMap_letterIter_one (l : List D.Letter) (c : D.Letter) :
    ((l.flatMap (D.letterIter 1)).count c : ℝ) = ∑ b, (l.count b : ℝ) * (D.incidence b c : ℝ) := by
  rw [List.count_flatMap, Nat.cast_list_sum, List.map_map, D.sum_map_eq_sum_count_real]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [incidence, letterIter_one]

/-- `f_k(a, j, j'; z) = (P_k(a, j) − P_k(a, j'))g(S^{-k}z)`. -/
def prefVal {n : ℕ} (k : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (a : D.Letter)
    (j j' : ℕ) (z : Fin n → ℂ) : ℝ :=
  ∑ c, ((D.prefixRow k a j c : ℝ) - D.prefixRow k a j' c) * gCol v (rotZ ζ (-(k : ℤ)) z) c

theorem prefDiff_eq {n : ℕ} (k : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (w : Fin n → ℂ)
    (x : Σ _ : D.Letter, ℕ × ℕ) : D.prefDiff k ζ v w x = |D.prefVal k ζ v x.1 x.2.1 x.2.2 w| :=
  rfl

theorem prefVal_self {n : ℕ} (k : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) (a : D.Letter)
    (j : ℕ) (z : Fin n → ℂ) : D.prefVal k ζ v a j j z = 0 := by
  simp [prefVal]

/-- At depth `0` there is only one position. -/
theorem prefVal_zero {n : ℕ} (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ) {a b b' : D.Letter}
    {π π' : ℕ} (hπ : (D.letterIter 0 a)[π]? = some b) (hπ' : (D.letterIter 0 a)[π']? = some b')
    (z : Fin n → ℂ) : D.prefVal 0 ζ v a π π' z = 0 := by
  have h0 : D.letterIter 0 a = [a] := rfl
  rw [h0] at hπ hπ'
  have h1 : π = 0 := by
    by_contra hne
    rw [List.getElem?_eq_none (by simp; omega)] at hπ
    cases hπ
  have h2 : π' = 0 := by
    by_contra hne
    rw [List.getElem?_eq_none (by simp; omega)] at hπ'
    cases hπ'
  rw [h1, h2, prefVal_self]

/-- The constant of the iteration: `|C₀| + #letters · S · G`, with `S = Σ_b |σ(b)|` and
`G = Σ_c Σ_i ‖v_i(c)‖`. -/
def iterConst {n : ℕ} (C₀ : ℝ) (v : Fin n → D.Letter → ℂ) : ℝ :=
  |C₀| + Fintype.card D.Letter *
    ((∑ b, ((D.letterIter 1 b).length : ℝ)) * ∑ c, ∑ i, ‖v i c‖)

theorem iterConst_nonneg {n : ℕ} (C₀ : ℝ) (v : Fin n → D.Letter → ℂ) : 0 ≤ D.iterConst C₀ v := by
  unfold iterConst
  have h1 : 0 ≤ ∑ b, ((D.letterIter 1 b).length : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ c, ∑ i, ‖v i c‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have := mul_nonneg (Nat.cast_nonneg (Fintype.card D.Letter)) (mul_nonneg h1 h2)
  linarith [abs_nonneg C₀]

/-- The rows `Q = P_1(b, j)` are bounded by `S = Σ_b |σ(b)|`. -/
theorem abs_prefixRow_one_sub_le {b b' : D.Letter} {j j' : ℕ} (c : D.Letter) :
    |(D.prefixRow 1 b j c : ℝ) - D.prefixRow 1 b' j' c| ≤
      ∑ b, ((D.letterIter 1 b).length : ℝ) := by
  have hle : ∀ (e : D.Letter) (i : ℕ),
      (D.prefixRow 1 e i c : ℝ) ≤ ∑ b, ((D.letterIter 1 b).length : ℝ) := by
    intro e i
    have h1 : D.prefixRow 1 e i c ≤ (D.letterIter 1 e).length :=
      (List.count_le_length).trans (List.length_take_le' _ _)
    have h2 : ((D.letterIter 1 e).length : ℝ) ≤ ∑ b, ((D.letterIter 1 b).length : ℝ) :=
      Finset.single_le_sum (f := fun b => ((D.letterIter 1 b).length : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ e)
    exact (Nat.cast_le.mpr h1).trans h2
  rw [abs_sub_le_iff]
  constructor
  · linarith [hle b j, (Nat.cast_nonneg (D.prefixRow 1 b' j' c) : (0 : ℝ) ≤ _)]
  · linarith [hle b' j', (Nat.cast_nonneg (D.prefixRow 1 b j c) : (0 : ℝ) ≤ _)]

theorem abs_gCol_le_sum {n : ℕ} (v : Fin n → D.Letter → ℂ) {z : Fin n → ℂ} (c : D.Letter) :
    |gCol v z c| ≤ ‖z‖ * ∑ c, ∑ i, ‖v i c‖ := by
  refine (abs_gCol_le v z c).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := fun c => ∑ i, ‖v i c‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ c)

/-- Paper, proof of Lemma d:neutral-diameters: one step of the iteration. The depth-`(m+1)`
difference at two active positions is `VM + Q − Q'` with `V` the depth-`m` difference at their
(active) parents, so (d:prefix-error) with `ρ = 1` gives
`|f_{m+1}(z) − f_m(z)| ≤ C'` and the Lipschitz version. -/
theorem prefVal_step {a₀ : D.Letter} {n : ℕ} {ζ : Fin n → ℂ} {v : Fin n → D.Letter → ℂ}
    (hζ : ∀ i, ‖ζ i‖ = 1) {C₀ : ℝ}
    (hC₀ : ∀ (k : ℕ) (a : D.Letter) (i i' : ℕ) (b b' : D.Letter),
      D.Active a₀ a → D.Active a₀ b → D.Active a₀ b' →
      (D.letterIter k a)[i]? = some b → (D.letterIter k a)[i']? = some b' →
      ∀ z ∈ orbitZ ζ, ∀ z' ∈ orbitZ ζ,
        |D.prefixDefect 1 ζ v (fun c => (D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) z| ≤
          C₀ ∧
        |D.prefixDefect 1 ζ v (fun c => (D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) z -
          D.prefixDefect 1 ζ v (fun c => (D.prefixRow k a i c : ℝ) - D.prefixRow k a i' c) z'| ≤
          C₀ * ‖z - z'‖)
    {a β β' : D.Letter} (ha : D.Active a₀ a) {m j j' : ℕ}
    (hj : (D.letterIter (m + 1) a)[j]? = some β) (hβ : D.Active a₀ β)
    (hj' : (D.letterIter (m + 1) a)[j']? = some β') (hβ' : D.Active a₀ β') :
    ∃ π π' b b', (D.letterIter m a)[π]? = some b ∧ D.Active a₀ b ∧
      (D.letterIter m a)[π']? = some b' ∧ D.Active a₀ b' ∧
      ∀ z ∈ orbitZ ζ, ∀ z' ∈ orbitZ ζ,
        |D.prefVal (m + 1) ζ v a j j' z - D.prefVal m ζ v a π π' z| ≤ D.iterConst C₀ v ∧
        |(D.prefVal (m + 1) ζ v a j j' z - D.prefVal m ζ v a π π' z) -
          (D.prefVal (m + 1) ζ v a j j' z' - D.prefVal m ζ v a π π' z')| ≤
          D.iterConst C₀ v * ‖z - z'‖ := by
  obtain ⟨π, b, j₁, hπ, hb, hj₁, rfl⟩ := D.active_parent ha hj hβ
  obtain ⟨π', b', j₁', hπ', hb', hj₁', rfl⟩ := D.active_parent ha hj' hβ'
  refine ⟨π, π', b, b', hπ, hb, hπ', hb', ?_⟩
  set V : D.Letter → ℝ := fun c => (D.prefixRow m a π c : ℝ) - D.prefixRow m a π' c with hVdef
  set Q : D.Letter → ℝ := fun c => (D.prefixRow 1 b j₁ c : ℝ) - D.prefixRow 1 b' j₁' c with hQdef
  -- the row identity `V_{m+1} = VM + Q − Q'`
  have hrow : ∀ c, (D.prefixRow (m + 1) a (D.blockStart 1 m a π + j₁) c : ℝ) -
      D.prefixRow (m + 1) a (D.blockStart 1 m a π' + j₁') c =
      (∑ b'', V b'' * (D.incidence b'' c : ℝ)) + Q c := by
    intro c
    have e1 : D.prefixRow (m + 1) a (D.blockStart 1 m a π + j₁) c =
        D.prefixRow (1 + m) a (D.blockStart 1 m a π + j₁) c := by rw [Nat.add_comm]
    have e2 : D.prefixRow (m + 1) a (D.blockStart 1 m a π' + j₁') c =
        D.prefixRow (1 + m) a (D.blockStart 1 m a π' + j₁') c := by rw [Nat.add_comm]
    rw [e1, e2, D.block_prefixRow hπ hj₁.le, D.block_prefixRow hπ' hj₁'.le]
    push_cast
    rw [D.count_flatMap_letterIter_one, D.count_flatMap_letterIter_one]
    simp only [hVdef, hQdef, sub_mul, Finset.sum_sub_distrib]
    unfold prefixRow
    ring
  set E : (Fin n → ℂ) → ℝ := fun z => ∑ c, Q c * gCol v (rotZ ζ (-((m + 1 : ℕ) : ℤ)) z) c
    with hEdef
  have hsplit : ∀ z, D.prefVal (m + 1) ζ v a (D.blockStart 1 m a π + j₁)
      (D.blockStart 1 m a π' + j₁') z - D.prefVal m ζ v a π π' z =
      D.prefixDefect 1 ζ v V (rotZ ζ (-(m : ℤ)) z) + E z := by
    intro z
    have hrot : rotZ ζ (-1) (rotZ ζ (-(m : ℤ)) z) = rotZ ζ (-((m + 1 : ℕ) : ℤ)) z := by
      rw [rotZ_rotZ hζ]
      congr 1
      push_cast
      ring
    have h1 : D.prefVal (m + 1) ζ v a (D.blockStart 1 m a π + j₁)
        (D.blockStart 1 m a π' + j₁') z =
        ∑ c, (∑ b'', V b'' * (D.incidence b'' c : ℝ)) *
          gCol v (rotZ ζ (-((m + 1 : ℕ) : ℤ)) z) c + E z := by
      unfold prefVal
      rw [hEdef, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hrow c]
      ring
    have h2 : D.prefVal m ζ v a π π' z = ∑ c, V c * gCol v (rotZ ζ (-(m : ℤ)) z) c := rfl
    rw [h1, h2]
    unfold prefixDefect
    rw [hrot]
    ring
  -- the bound on `E`
  set S : ℝ := ∑ b, ((D.letterIter 1 b).length : ℝ) with hSdef
  set G : ℝ := ∑ c, ∑ i, ‖v i c‖ with hGdef
  have hQb : ∀ c, |Q c| ≤ S := fun c => D.abs_prefixRow_one_sub_le c
  have hE : ∀ z ∈ orbitZ ζ, |E z| ≤ Fintype.card D.Letter * (S * G) := by
    intro z hz
    refine abs_sum_mul_le _ _ hQb fun c => ?_
    refine (D.abs_gCol_le_sum v c).trans ?_
    rw [norm_rotZ hζ]
    have hz1 := norm_le_one_of_mem_orbitZ hζ hz
    have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith
  have hElip : ∀ z z', |E z - E z'| ≤ Fintype.card D.Letter * (S * G) * ‖z - z'‖ := by
    intro z z'
    have heq : E z - E z' =
        ∑ c, Q c * gCol v (rotZ ζ (-((m + 1 : ℕ) : ℤ)) (z - z')) c := by
      rw [hEdef]
      simp only
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_sub, gCol_sub, rotZ_sub]
    rw [heq]
    have := abs_sum_mul_le Q (fun c => gCol v (rotZ ζ (-((m + 1 : ℕ) : ℤ)) (z - z')) c) hQb
      (W := ‖z - z'‖ * G) fun c => by
        refine (D.abs_gCol_le_sum v c).trans ?_
        rw [norm_rotZ hζ]
    calc _ ≤ Fintype.card D.Letter * (S * (‖z - z'‖ * G)) := this
      _ = Fintype.card D.Letter * (S * G) * ‖z - z'‖ := by ring
  intro z hz z' hz'
  have hw := rotZ_mem_orbitZ hζ (-(m : ℤ)) hz
  have hw' := rotZ_mem_orbitZ hζ (-(m : ℤ)) hz'
  obtain ⟨hd1, hd2⟩ := hC₀ m a π π' b b' ha hb hb' hπ hπ' _ hw _ hw'
  have hnorm : ‖rotZ ζ (-(m : ℤ)) z - rotZ ζ (-(m : ℤ)) z'‖ = ‖z - z'‖ := by
    rw [rotZ_sub, norm_rotZ hζ]
  rw [hnorm] at hd2
  have hC : C₀ ≤ |C₀| := le_abs_self C₀
  have hzz : 0 ≤ ‖z - z'‖ := norm_nonneg _
  have hC' : C₀ * ‖z - z'‖ ≤ |C₀| * ‖z - z'‖ := mul_le_mul_of_nonneg_right hC hzz
  have hk : D.iterConst C₀ v = |C₀| + Fintype.card D.Letter * (S * G) := rfl
  constructor
  · rw [hsplit z, hk]
    calc _ ≤ |D.prefixDefect 1 ζ v V (rotZ ζ (-(m : ℤ)) z)| + |E z| := abs_add_le _ _
      _ ≤ _ := add_le_add (hd1.trans hC) (hE z hz)
  · rw [hsplit z, hsplit z', hk]
    have hre : D.prefixDefect 1 ζ v V (rotZ ζ (-(m : ℤ)) z) + E z -
        (D.prefixDefect 1 ζ v V (rotZ ζ (-(m : ℤ)) z') + E z') =
        (D.prefixDefect 1 ζ v V (rotZ ζ (-(m : ℤ)) z) -
          D.prefixDefect 1 ζ v V (rotZ ζ (-(m : ℤ)) z')) + (E z - E z') := by ring
    rw [hre]
    calc _ ≤ |D.prefixDefect 1 ζ v V (rotZ ζ (-(m : ℤ)) z) -
          D.prefixDefect 1 ζ v V (rotZ ζ (-(m : ℤ)) z')| + |E z - E z'| := abs_add_le _ _
      _ ≤ |C₀| * ‖z - z'‖ + Fintype.card D.Letter * (S * G) * ‖z - z'‖ :=
          add_le_add (hd2.trans hC') (hElip z z')
      _ = _ := by ring

/-- Paper, proof of Lemma d:neutral-diameters: `L` steps of the iteration, from active positions
of `σ^{k+L}(a)` to their active ancestors in `σ^k(a)`. -/
theorem prefVal_ancestor {a₀ : D.Letter} {Λ : ℝ} {n : ℕ} {ζ : Fin n → ℂ}
    {v : Fin n → D.Letter → ℂ} (hspec : D.ReturnSpectralData a₀ Λ 1 ζ v) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (L k : ℕ) (a β β' : D.Letter) (j j' : ℕ), D.Active a₀ a →
      (D.letterIter (k + L) a)[j]? = some β → D.Active a₀ β →
      (D.letterIter (k + L) a)[j']? = some β' → D.Active a₀ β' →
      ∃ π π' b b', (D.letterIter k a)[π]? = some b ∧ D.Active a₀ b ∧
        (D.letterIter k a)[π']? = some b' ∧ D.Active a₀ b' ∧
        ∀ z ∈ orbitZ ζ, ∀ z' ∈ orbitZ ζ,
          |D.prefVal (k + L) ζ v a j j' z - D.prefVal k ζ v a π π' z| ≤ C' * L ∧
          |(D.prefVal (k + L) ζ v a j j' z - D.prefVal k ζ v a π π' z) -
            (D.prefVal (k + L) ζ v a j j' z' - D.prefVal k ζ v a π π' z')| ≤
            C' * L * ‖z - z'‖ := by
  obtain ⟨_, _, hζ, _, _, ⟨C₀, hC₀⟩, _⟩ := hspec
  refine ⟨D.iterConst C₀ v, D.iterConst_nonneg C₀ v, ?_⟩
  intro L
  induction L with
  | zero =>
    intro k a β β' j j' ha hj hβ hj' hβ'
    refine ⟨j, j', β, β', hj, hβ, hj', hβ', fun z _ z' _ => ?_⟩
    simp
  | succ L ih =>
    intro k a β β' j j' ha hj hβ hj' hβ'
    rw [← Nat.add_assoc] at hj hj'
    obtain ⟨π₁, π₁', b₁, b₁', hπ₁, hb₁, hπ₁', hb₁', hstep⟩ :=
      D.prefVal_step hζ hC₀ ha hj hβ hj' hβ'
    obtain ⟨π, π', b, b', hπ, hb, hπ', hb', hrest⟩ := ih k a b₁ b₁' π₁ π₁' ha hπ₁ hb₁ hπ₁' hb₁'
    refine ⟨π, π', b, b', hπ, hb, hπ', hb', fun z hz z' hz' => ?_⟩
    obtain ⟨h1, h2⟩ := hstep z hz z' hz'
    obtain ⟨h3, h4⟩ := hrest z hz z' hz'
    rw [← Nat.add_assoc]
    push_cast
    constructor
    · calc _ ≤ |D.prefVal (k + L + 1) ζ v a j j' z - D.prefVal (k + L) ζ v a π₁ π₁' z| +
            |D.prefVal (k + L) ζ v a π₁ π₁' z - D.prefVal k ζ v a π π' z| := abs_sub_le _ _ _
        _ ≤ _ := by linarith
    · have e : (D.prefVal (k + L + 1) ζ v a j j' z - D.prefVal k ζ v a π π' z) -
          (D.prefVal (k + L + 1) ζ v a j j' z' - D.prefVal k ζ v a π π' z') =
          ((D.prefVal (k + L + 1) ζ v a j j' z - D.prefVal (k + L) ζ v a π₁ π₁' z) -
            (D.prefVal (k + L + 1) ζ v a j j' z' - D.prefVal (k + L) ζ v a π₁ π₁' z')) +
          ((D.prefVal (k + L) ζ v a π₁ π₁' z - D.prefVal k ζ v a π π' z) -
            (D.prefVal (k + L) ζ v a π₁ π₁' z' - D.prefVal k ζ v a π π' z')) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      linarith

theorem of_mem_diamTriples {a₀ : D.Letter} {k : ℕ} {x : Σ _ : D.Letter, ℕ × ℕ}
    (hx : x ∈ D.diamTriples a₀ k) :
    D.Active a₀ x.1 ∧ D.ActPos a₀ k x.1 x.2.1 ∧ D.ActPos a₀ k x.1 x.2.2 := by
  classical
  simp only [diamTriples, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact ⟨hx.1, hx.2.2.1, hx.2.2.2⟩

theorem neutralDiam_nonneg {a₀ : D.Letter} {n : ℕ} {k : ℕ} {ζ : Fin n → ℂ}
    {v : Fin n → D.Letter → ℂ} {w : Fin n → ℂ} : 0 ≤ D.neutralDiam a₀ k ζ v w := by
  unfold neutralDiam
  split_ifs with h
  · obtain ⟨x, hx⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (D.prefDiff k ζ v w) hx)
  · exact le_rfl

theorem neutralDiam_of_empty {a₀ : D.Letter} {n : ℕ} {k : ℕ} {ζ : Fin n → ℂ}
    {v : Fin n → D.Letter → ℂ} {w : Fin n → ℂ} (hne : ¬ (D.diamTriples a₀ k).Nonempty) :
    D.neutralDiam a₀ k ζ v w = 0 := by
  simp [neutralDiam, hne]

/-- The iteration in terms of the triples of `D_k`: every triple at depth `k` has an ancestor
triple at depth `k − L`. -/
theorem diamTriples_ancestor {a₀ : D.Letter} {Λ : ℝ} {n : ℕ} {ζ : Fin n → ℂ}
    {v : Fin n → D.Letter → ℂ} (hspec : D.ReturnSpectralData a₀ Λ 1 ζ v) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (k L : ℕ), L ≤ k → ∀ x ∈ D.diamTriples a₀ k,
      ∃ y ∈ D.diamTriples a₀ (k - L), ∀ z ∈ orbitZ ζ, ∀ z' ∈ orbitZ ζ,
        |D.prefVal k ζ v x.1 x.2.1 x.2.2 z - D.prefVal (k - L) ζ v y.1 y.2.1 y.2.2 z| ≤ C' * L ∧
        |(D.prefVal k ζ v x.1 x.2.1 x.2.2 z - D.prefVal (k - L) ζ v y.1 y.2.1 y.2.2 z) -
          (D.prefVal k ζ v x.1 x.2.1 x.2.2 z' - D.prefVal (k - L) ζ v y.1 y.2.1 y.2.2 z')| ≤
          C' * L * ‖z - z'‖ := by
  obtain ⟨C', hC'0, hanc⟩ := D.prefVal_ancestor hspec
  refine ⟨C', hC'0, fun k L hL x hx => ?_⟩
  obtain ⟨ha, ⟨β, hj, hβ⟩, ⟨β', hj', hβ'⟩⟩ := D.of_mem_diamTriples hx
  have hk : k - L + L = k := Nat.sub_add_cancel hL
  rw [← hk] at hj hj'
  obtain ⟨π, π', b, b', hπ, hb, hπ', hb', hrest⟩ :=
    hanc L (k - L) x.1 β β' x.2.1 x.2.2 ha hj hβ hj' hβ'
  refine ⟨⟨x.1, (π, π')⟩, D.mem_diamTriples ha hπ hb hπ' hb', ?_⟩
  rw [hk] at hrest
  exact hrest

end MorphicPresentation

open MorphicPresentation

/-- Statement, proved (`neutralDiameterLower_holds` in `NeutralLower.lean`). Paper,
subsection d:returns, Lemma d:neutral-diameters, the lower half of
(d:neutral-size): "Choose a return row `V` on which a retained functional is nonzero. Its pair of
occurrences of an active `a` can be placed in `σ^s(a)` for fixed `s`. Descending through
`⌊k/s⌋` groups, choose either occurrence independently, then a fixed terminal path. The range of
the resulting real values is `Σ_{t≤k/s}|Vg(S^{-ts}z)|`. Distinct `ζ_i^{-s}` have bounded mixed
geometric sums, so `Σ_{t=1}^J|Vg(S^{-ts}z)|² = JΣ_i|Vv_i|² + O(1)` uniformly in `z`. Its
coefficient is positive; divide by the fixed bound `Σ_i|Vv_i|` to get the required linear lower
bound": `ck ≤ D_k(z)` for `k` beyond a threshold, uniformly on `Z`. -/
def NeutralDiameterLower : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated →
    ∀ (ν : Measure D.OrbitClosure) [IsProbabilityMeasure ν], Ergodic D.orbitShift ν →
    ∀ a₀ : D.Letter, D.Growing a₀ → 0 < D.letterMass ν a₀ →
    (∀ c, D.StrictPred c a₀ → D.letterMass ν c = 0) →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ →
    ∀ (n : ℕ) (ζ : Fin n → ℂ) (v : Fin n → D.Letter → ℂ), D.ReturnSpectralData a₀ Λ 1 ζ v →
    ∃ (c : ℝ) (k₁ : ℕ), 0 < c ∧ ∀ k : ℕ, k₁ ≤ k → ∀ z ∈ orbitZ ζ,
      c * k ≤ D.neutralDiam a₀ k ζ v z

/-- Paper, subsection d:returns, Lemma d:neutral-diameters (label `d:neutral-diameters`), from
its lower half: the upper bound of (d:neutral-size), (d:neutral-lip) and (d:neutral-level) by
iterating (d:prefix-error) with its Lipschitz version. -/
theorem neutralDiameters_of (h : NeutralDiameterLower) : NeutralDiameters := by
  intro D hD ν _ hν a₀ hgr hmass hpred Λ hΛ n ζ v hspec
  obtain ⟨c, k₁, hc, hlow⟩ := h D hD ν hν a₀ hgr hmass hpred Λ hΛ n ζ v hspec
  obtain ⟨C', hC'0, hanc⟩ := D.diamTriples_ancestor hspec
  have hzero : ∀ y ∈ D.diamTriples a₀ 0, ∀ z, D.prefVal 0 ζ v y.1 y.2.1 y.2.2 z = 0 := by
    intro y hy z
    obtain ⟨_, ⟨β, hj, _⟩, ⟨β', hj', _⟩⟩ := D.of_mem_diamTriples hy
    exact D.prefVal_zero ζ v hj hj' z
  have hval : ∀ k, ∀ x ∈ D.diamTriples a₀ k, ∀ z ∈ orbitZ ζ, ∀ z' ∈ orbitZ ζ,
      |D.prefVal k ζ v x.1 x.2.1 x.2.2 z| ≤ C' * k ∧
      |D.prefVal k ζ v x.1 x.2.1 x.2.2 z - D.prefVal k ζ v x.1 x.2.1 x.2.2 z'| ≤
        C' * k * ‖z - z'‖ := by
    intro k x hx z hz z' hz'
    obtain ⟨y, hy, hb⟩ := hanc k k le_rfl x hx
    rw [Nat.sub_self] at hy hb
    obtain ⟨h1, h2⟩ := hb z hz z' hz'
    rw [hzero y hy z] at h1 h2
    rw [hzero y hy z'] at h2
    simp only [sub_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hkC : ∀ k : ℕ, 0 ≤ C' * k := fun k => mul_nonneg hC'0 (Nat.cast_nonneg k)
  have hup : ∀ k, ∀ w ∈ orbitZ ζ, D.neutralDiam a₀ k ζ v w ≤ C' * k := by
    intro k w hw
    by_cases hne : (D.diamTriples a₀ k).Nonempty
    · obtain ⟨x, hx, hxeq⟩ := D.exists_eq_neutralDiam (ζ := ζ) (v := v) (w := w) hne
      rw [← hxeq, prefDiff_eq]
      exact (hval k x hx w hw w hw).1
    · rw [D.neutralDiam_of_empty hne]
      exact hkC k
  have hlip1 : ∀ k, ∀ z ∈ orbitZ ζ, ∀ z' ∈ orbitZ ζ,
      D.neutralDiam a₀ k ζ v z ≤ D.neutralDiam a₀ k ζ v z' + C' * k * ‖z - z'‖ := by
    intro k z hz z' hz'
    have hm : 0 ≤ C' * k * ‖z - z'‖ := mul_nonneg (hkC k) (norm_nonneg _)
    by_cases hne : (D.diamTriples a₀ k).Nonempty
    · obtain ⟨x, hx, hxeq⟩ := D.exists_eq_neutralDiam (ζ := ζ) (v := v) (w := z) hne
      rw [← hxeq, prefDiff_eq]
      have h1 := (hval k x hx z hz z' hz').2
      have h2 : D.prefDiff k ζ v z' x ≤ D.neutralDiam a₀ k ζ v z' := D.le_neutralDiam hx
      rw [prefDiff_eq] at h2
      have h3 := abs_sub_abs_le_abs_sub (D.prefVal k ζ v x.1 x.2.1 x.2.2 z)
        (D.prefVal k ζ v x.1 x.2.1 x.2.2 z')
      linarith
    · rw [D.neutralDiam_of_empty hne, D.neutralDiam_of_empty hne]
      linarith
  have hlev : ∀ k L, L ≤ k → ∀ z ∈ orbitZ ζ,
      D.neutralDiam a₀ k ζ v z ≤ D.neutralDiam a₀ (k - L) ζ v z + C' * L := by
    intro k L hL z hz
    by_cases hne : (D.diamTriples a₀ k).Nonempty
    · obtain ⟨x, hx, hxeq⟩ := D.exists_eq_neutralDiam (ζ := ζ) (v := v) (w := z) hne
      rw [← hxeq, prefDiff_eq]
      obtain ⟨y, hy, hb⟩ := hanc k L hL x hx
      have h1 := (hb z hz z hz).1
      have h2 : D.prefDiff (k - L) ζ v z y ≤ D.neutralDiam a₀ (k - L) ζ v z := D.le_neutralDiam hy
      rw [prefDiff_eq] at h2
      have h3 := abs_sub_abs_le_abs_sub (D.prefVal k ζ v x.1 x.2.1 x.2.2 z)
        (D.prefVal (k - L) ζ v y.1 y.2.1 y.2.2 z)
      linarith
    · rw [D.neutralDiam_of_empty hne]
      have := D.neutralDiam_nonneg (a₀ := a₀) (k := k - L) (ζ := ζ) (v := v) (w := z)
      linarith [hkC L]
  refine ⟨c, C', k₁, hc, fun k hk z hz z' hz' => ⟨hlow k hk z hz, hup k z hz, ?_,
    fun L _ hL => hlev k L hL z hz⟩⟩
  have e1 := hlip1 k z hz z' hz'
  have e2 := hlip1 k z' hz' z hz
  rw [norm_sub_rev] at e2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end

end GelfondSarnak.Morphic
