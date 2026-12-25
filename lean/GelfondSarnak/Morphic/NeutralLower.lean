import GelfondSarnak.Morphic.NeutralIteration

/-!
# Lemma d:neutral-diameters: the lower bound

Paper, subsection d:returns, proof of Lemma d:neutral-diameters: "Choose a return row `V` on
which a retained functional is nonzero. Its pair of occurrences of an active `a` can be placed in
`σ^s(a)` for fixed `s`. Descending through `⌊k/s⌋` groups, choose either occurrence
independently, then a fixed terminal path. The range of the resulting real values is
`Σ_{t≤k/s}|Vg(S^{-ts}z)|`. […] divide by the fixed bound `Σ_i|Vv_i|` to get the required linear
lower bound."

The descent is formalized as in the paper. For the uniform lower bound of the group gains the
paper uses mixed geometric sums of the distinct `ζ_i^{-s}` for one return row; here the
non-vanishing of `g(z)|_𝓡` on the compact group `Z` (part of the spectral data) gives finitely
many return rows of which at every point of `Z` one has `|Vg| ≥ ε`, and every group chooses the
row that is large at its own point. This avoids the preliminary powering (`ζ_i/ζ_j` never a root
of unity) and the conjugate-pair structure of the real part.

* `valQ`: `Ug(w)` for a rational row `U`;
* `eigen_returnSpace`, `valQ_vecMul`, `valQ_iter`: (d:return-eigen) on the return space
  `𝓡` (`𝓡M ⊆ 𝓡`, Lemma d:return-space), `(UM^m)g(w) = Ug(S^m w)`;
* `pair_of_returnRow`: a return row `V` gives two occurrences of `c` in `σ^{1+s}(c)`
  whose prefix rows differ by `VM`;
* `exists_returnRow_family`: compactness of `Z`;
* `descent`: positions in `σ^{TG}(c)` with value at least `Tε`;
* `neutralDiameterLower_holds`: the lower half of (d:neutral-size).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace GelfondSarnak.Morphic

noncomputable section

/-- `Σ_c r_c g(w)_c = Re Σ_i w_i Σ_c r_c v_i(c)`. -/
theorem sum_mul_gCol {n : ℕ} {α : Type*} [Fintype α] (v : Fin n → α → ℂ) (r : α → ℝ)
    (w : Fin n → ℂ) : ∑ c, r c * gCol v w c = (∑ i, w i * ∑ c, (r c : ℂ) * v i c).re := by
  simp only [gCol, ← Complex.re_ofReal_mul, ← Complex.re_sum, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring

theorem isCompact_orbitZ {n : ℕ} {ζ : Fin n → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1) :
    IsCompact (orbitZ ζ) := by
  refine (isCompact_closedBall (0 : Fin n → ℂ) 1).of_isClosed_subset isClosed_closure ?_
  intro z hz
  rw [mem_closedBall_zero_iff]
  exact norm_le_one_of_mem_orbitZ hζ hz

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-- `Ug(w)` for a rational row `U`. -/
def valQ {n : ℕ} (v : Fin n → D.Letter → ℂ) (U : D.Letter → ℚ) (w : Fin n → ℂ) : ℝ :=
  ∑ c, (U c : ℝ) * gCol v w c

theorem valQ_eq {n : ℕ} (v : Fin n → D.Letter → ℂ) (U : D.Letter → ℚ) (w : Fin n → ℂ) :
    D.valQ v U w = (∑ i, w i * ∑ c, (U c : ℂ) * v i c).re := by
  unfold valQ
  rw [sum_mul_gCol]
  push_cast
  rfl

theorem valQ_neg {n : ℕ} (v : Fin n → D.Letter → ℂ) (U : D.Letter → ℚ) (w : Fin n → ℂ) :
    D.valQ v (-U) w = -D.valQ v U w := by
  simp [valQ, Finset.sum_neg_distrib]

theorem continuous_valQ {n : ℕ} (v : Fin n → D.Letter → ℂ) (U : D.Letter → ℚ) :
    Continuous fun w => D.valQ v U w := by
  unfold valQ gCol
  fun_prop

/-- Paper, Lemma d:return-space with (d:return-eigen): the eigen relation `(UM)v_i = ζ_i Uv_i`
(`ρ = 1`) extends from the return rows to their span `𝓡`. -/
theorem eigen_returnSpace {a₀ : D.Letter} {n : ℕ} {ζ : Fin n → ℂ} {v : Fin n → D.Letter → ℂ}
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c =
        (1 : ℝ) * ζ i * ∑ c, (V c : ℂ) * v i c)
    {U : D.Letter → ℚ} (hU : U ∈ D.returnSpace a₀) (i : Fin n) :
    ∑ c, (∑ b, (U b : ℂ) * (D.incidence b c : ℂ)) * v i c = ζ i * ∑ c, (U c : ℂ) * v i c := by
  induction hU using Submodule.span_induction with
  | mem V hV => simpa using heig V hV i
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

theorem cast_vecMul_incidenceQ (U : D.Letter → ℚ) (c : D.Letter) :
    ((Matrix.vecMul U D.incidenceQ c : ℚ) : ℂ) = ∑ b, (U b : ℂ) * (D.incidence b c : ℂ) := by
  simp [Matrix.vecMul, dotProduct, incidenceQ]

theorem cast_vecMul_incidenceQ_real (U : D.Letter → ℚ) (c : D.Letter) :
    ((Matrix.vecMul U D.incidenceQ c : ℚ) : ℝ) = ∑ b, (U b : ℝ) * (D.incidence b c : ℝ) := by
  simp [Matrix.vecMul, dotProduct, incidenceQ]

/-- `(UM)g(w) = Ug(Sw)` on the return space. -/
theorem valQ_vecMul {a₀ : D.Letter} {n : ℕ} {ζ : Fin n → ℂ} {v : Fin n → D.Letter → ℂ}
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c =
        (1 : ℝ) * ζ i * ∑ c, (V c : ℂ) * v i c)
    {U : D.Letter → ℚ} (hU : U ∈ D.returnSpace a₀) (w : Fin n → ℂ) :
    D.valQ v (Matrix.vecMul U D.incidenceQ) w = D.valQ v U (rotZ ζ 1 w) := by
  rw [valQ_eq, valQ_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cast_vecMul_incidenceQ]
  rw [D.eigen_returnSpace heig hU i]
  simp only [rotZ, zpow_one]
  ring

/-- `(UM^m)g(w) = Ug(S^m w)` on the return space, with `M^m` as letter counts of `σ^m`. -/
theorem valQ_iter {a₀ : D.Letter} {n : ℕ} {ζ : Fin n → ℂ} {v : Fin n → D.Letter → ℂ}
    (hζ : ∀ i, ‖ζ i‖ = 1)
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c =
        (1 : ℝ) * ζ i * ∑ c, (V c : ℂ) * v i c) :
    ∀ (m : ℕ) (U : D.Letter → ℚ), U ∈ D.returnSpace a₀ → ∀ w : Fin n → ℂ,
      ∑ e, (∑ b, (U b : ℝ) * ((D.letterIter m b).count e : ℝ)) * gCol v w e =
        D.valQ v U (rotZ ζ (m : ℤ) w) := by
  intro m
  induction m with
  | zero =>
    intro U _ w
    have h0 : ∀ b, D.letterIter 0 b = [b] := fun b => rfl
    have hr : rotZ ζ ((0 : ℕ) : ℤ) w = w := by
      funext i
      simp [rotZ]
    rw [hr]
    unfold valQ
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    simp only [h0, List.count_singleton, beq_iff_eq]
    push_cast
    simp
  | succ m ih =>
    intro U hU w
    have hK : ∀ b e, ((D.letterIter (m + 1) b).count e : ℝ) =
        ∑ d, (D.incidence b d : ℝ) * ((D.letterIter m d).count e : ℝ) := by
      intro b e
      rw [D.letterIter_add m 1 b, List.count_flatMap, Nat.cast_list_sum, List.map_map,
        D.sum_map_eq_sum_count_real, D.letterIter_one]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [incidence]
    have hin : ∀ e, ∑ b, (U b : ℝ) * ((D.letterIter (m + 1) b).count e : ℝ) =
        ∑ d, ((Matrix.vecMul U D.incidenceQ d : ℚ) : ℝ) * ((D.letterIter m d).count e : ℝ) := by
      intro e
      simp only [hK, cast_vecMul_incidenceQ_real, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [hin]
    rw [ih _ (D.vecMul_mem_returnSpace hU) w, D.valQ_vecMul heig hU, rotZ_rotZ hζ]
    congr 2
    push_cast
    ring

/-- Paper, proof of Lemma d:neutral-diameters: "Its pair of occurrences […] can be placed in
`σ^s(a)` for fixed `s`." A return row `V` of the component gives, for all large `s`, two
occurrences of the active letter `c` in `σ^{1+s}(c)` whose prefix rows differ by `VM`. -/
theorem pair_of_returnRow (hD : D.Decorated) {a₀ c : D.Letter} (hc : D.Active a₀ c)
    {V : D.Letter → ℚ} (hV : V ∈ D.returnRows a₀) :
    ∃ N : ℕ, ∀ s, N < s → ∃ j j', (D.letterIter (1 + s) c)[j]? = some c ∧
      (D.letterIter (1 + s) c)[j']? = some c ∧
      (fun e => (D.prefixRow (1 + s) c j' e : ℚ) - D.prefixRow (1 + s) c j e) =
        Matrix.vecMul V D.incidenceQ := by
  obtain ⟨e, u, he, hleg, rfl⟩ := hV
  obtain ⟨N, hN⟩ := D.legal_infix_letterIter hD.2.1 hleg
  refine ⟨N, fun s hs => ?_⟩
  obtain ⟨pre, post, hsplit⟩ := hN s hs c hc
  have hce : c ∈ D.letterIter 1 e := D.active_mem_letterIter hD he hc le_rfl
  obtain ⟨π, hπ⟩ := List.mem_iff_getElem?.mp hce
  have hπlt : π < (D.letterIter 1 e).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hπ
    cases hπ
  set L := D.letterIter s c with hL
  have hLeq : L = pre ++ (e :: u) ++ e :: post := by
    rw [← hsplit]
    simp
  have hi : L[pre.length]? = some e := by
    rw [hLeq]
    simp
  have hi' : L[pre.length + (u.length + 1)]? = some e := by
    rw [hLeq, List.append_assoc, List.getElem?_append_right (by omega)]
    rw [show pre.length + (u.length + 1) - pre.length = (e :: u).length by simp]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  refine ⟨D.blockStart 1 s c pre.length + π, D.blockStart 1 s c (pre.length + (u.length + 1)) + π,
    ?_, ?_, ?_⟩
  · rw [D.block_letter hi hπlt, hπ]
  · rw [D.block_letter hi' hπlt, hπ]
  · funext x
    rw [D.block_prefixRow hi hπlt.le, D.block_prefixRow hi' hπlt.le]
    have ht' : L.take (pre.length + (u.length + 1)) = pre ++ e :: u := by
      rw [hLeq]
      exact List.take_left' (by simp)
    have ht : L.take pre.length = pre := by
      rw [hLeq, List.append_assoc]
      exact List.take_left' rfl
    have hσ : D.letterIter 1 = D.subst := funext D.letterIter_one
    rw [ht', ht, hσ, ← D.wordRow_flatMap]
    simp only [wordRow, List.flatMap_append, List.count_append]
    push_cast
    ring

theorem lt_length_of_getElem?_some {α : Type*} {l : List α} {i : ℕ} {x : α}
    (h : l[i]? = some x) : i < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

/-- Compactness of `Z` with the non-vanishing of `g(z)|_𝓡`: finitely many return rows of which
one is `ε`-large at every point of `Z`. -/
theorem exists_returnRow_family {a₀ : D.Letter} {n : ℕ} {ζ : Fin n → ℂ}
    {v : Fin n → D.Letter → ℂ} (hζ : ∀ i, ‖ζ i‖ = 1)
    (hnv : ∀ z ∈ orbitZ ζ, ∃ V ∈ D.returnRows a₀, ∑ c, (V c : ℝ) * gCol v z c ≠ 0) :
    ∃ (F : Finset (D.Letter → ℚ)) (ε : ℝ), 0 < ε ∧ (∀ V ∈ F, V ∈ D.returnRows a₀) ∧
      ∀ u ∈ orbitZ ζ, ∃ V ∈ F, ε ≤ |D.valQ v V u| := by
  classical
  choose! Vf hVf hVnz using hnv
  set Uo : orbitZ ζ → Set (Fin n → ℂ) := fun u =>
    {x | |D.valQ v (Vf u) u| / 2 < |D.valQ v (Vf u) x|} with hUo
  have hopen : ∀ u, IsOpen (Uo u) := fun u =>
    isOpen_lt continuous_const (D.continuous_valQ v (Vf u)).abs
  have hcover : orbitZ ζ ⊆ ⋃ u, Uo u := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have hpos : 0 < |D.valQ v (Vf x) x| := abs_pos.mpr (hVnz x hx)
    show |D.valQ v (Vf x) x| / 2 < |D.valQ v (Vf x) x|
    linarith
  obtain ⟨t, ht⟩ := (isCompact_orbitZ hζ).elim_finite_subcover Uo hopen hcover
  by_cases hne : t.Nonempty
  · refine ⟨t.image (fun u : orbitZ ζ => Vf u),
      t.inf' hne (fun u : orbitZ ζ => |D.valQ v (Vf u) u| / 2), ?_, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro u _
      have : 0 < |D.valQ v (Vf u) u| := abs_pos.mpr (hVnz u u.2)
      linarith
    · intro V hV
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hV
      exact hVf u u.2
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp (ht hx)
      refine ⟨Vf u, Finset.mem_image_of_mem _ hu, ?_⟩
      have hxu' : |D.valQ v (Vf u) u| / 2 < |D.valQ v (Vf u) x| := hxu
      exact (Finset.inf'_le _ hu).trans hxu'.le
  · refine ⟨∅, 1, one_pos, fun V hV => by simp at hV, fun x hx => ?_⟩
    obtain ⟨u, hu, _⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact absurd ⟨u, hu⟩ hne

theorem count_flatMap_letterIter (m : ℕ) (l : List D.Letter) (e : D.Letter) :
    ((l.flatMap (D.letterIter m)).count e : ℝ) =
      ∑ b, (l.count b : ℝ) * ((D.letterIter m b).count e : ℝ) := by
  rw [List.count_flatMap, Nat.cast_list_sum, List.map_map, D.sum_map_eq_sum_count_real]
  rfl

/-- Paper, proof of Lemma d:neutral-diameters: "Descending through `⌊k/s⌋` groups, choose
either occurrence independently." If every point `u ∈ Z` has two occurrences of `c` in `σ^G(c)`
whose row difference `U ∈ 𝓡` has `Ug(u) ≥ ε`, then every `w ∈ Z` has two occurrences of `c` in
`σ^{TG}(c)` with `(P − P')g(S^{-TG}w) ≥ Tε` (the new group on top, the old descent inside both
of its blocks, `(UM^{TG})g(S^{-(T+1)G}w) = Ug(S^{-G}w)`). -/
theorem descent {a₀ c : D.Letter} {n : ℕ} {ζ : Fin n → ℂ} {v : Fin n → D.Letter → ℂ}
    (hζ : ∀ i, ‖ζ i‖ = 1)
    (heig : ∀ V ∈ D.returnRows a₀, ∀ i,
      ∑ c, (∑ b, (V b : ℂ) * (D.incidence b c : ℂ)) * v i c =
        (1 : ℝ) * ζ i * ∑ c, (V c : ℂ) * v i c)
    {G : ℕ} {ε : ℝ}
    (hfam : ∀ u ∈ orbitZ ζ, ∃ j j', (D.letterIter G c)[j]? = some c ∧
      (D.letterIter G c)[j']? = some c ∧
      (fun e => (D.prefixRow G c j e : ℚ) - D.prefixRow G c j' e) ∈ D.returnSpace a₀ ∧
      ε ≤ D.valQ v (fun e => (D.prefixRow G c j e : ℚ) - D.prefixRow G c j' e) u) :
    ∀ T : ℕ, ∀ w ∈ orbitZ ζ, ∃ p p', (D.letterIter (T * G) c)[p]? = some c ∧
      (D.letterIter (T * G) c)[p']? = some c ∧ (T : ℝ) * ε ≤ D.prefVal (T * G) ζ v c p p' w := by
  intro T
  induction T with
  | zero =>
    intro w _
    refine ⟨0, 0, by simp [letterIter], by simp [letterIter], ?_⟩
    simp [prefVal_self]
  | succ T ih =>
    intro w hw
    have hTG : (T + 1) * G = T * G + G := Nat.succ_mul T G
    rw [hTG]
    have hu : rotZ ζ (-(G : ℤ)) w ∈ orbitZ ζ := rotZ_mem_orbitZ hζ _ hw
    obtain ⟨j, j', hj, hj', hUmem, hUε⟩ := hfam _ hu
    obtain ⟨p, p', hp, hp', hval⟩ := ih _ hu
    set U : D.Letter → ℚ := fun e => (D.prefixRow G c j e : ℚ) - D.prefixRow G c j' e with hU
    have hplt := lt_length_of_getElem?_some hp
    have hp'lt := lt_length_of_getElem?_some hp'
    refine ⟨D.blockStart (T * G) G c j + p, D.blockStart (T * G) G c j' + p', ?_, ?_, ?_⟩
    · rw [D.block_letter hj hplt, hp]
    · rw [D.block_letter hj' hp'lt, hp']
    · have hrow : ∀ e, ((D.prefixRow (T * G + G) c (D.blockStart (T * G) G c j + p) e : ℕ) : ℝ) -
          D.prefixRow (T * G + G) c (D.blockStart (T * G) G c j' + p') e =
          (∑ b, (U b : ℝ) * ((D.letterIter (T * G) b).count e : ℝ)) +
            ((D.prefixRow (T * G) c p e : ℝ) - D.prefixRow (T * G) c p' e) := by
        intro e
        rw [D.block_prefixRow hj hplt.le, D.block_prefixRow hj' hp'lt.le]
        push_cast
        rw [D.count_flatMap_letterIter, D.count_flatMap_letterIter]
        simp only [hU, prefixRow]
        push_cast
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring
      have hX : rotZ ζ (-((T * G + G : ℕ) : ℤ)) w =
          rotZ ζ (-((T * G : ℕ) : ℤ)) (rotZ ζ (-(G : ℤ)) w) := by
        rw [rotZ_rotZ hζ]
        congr 1
        push_cast
        ring
      have hY : rotZ ζ ((T * G : ℕ) : ℤ) (rotZ ζ (-((T * G + G : ℕ) : ℤ)) w) =
          rotZ ζ (-(G : ℤ)) w := by
        rw [rotZ_rotZ hζ]
        congr 1
        push_cast
        ring
      have hsplit : D.prefVal (T * G + G) ζ v c (D.blockStart (T * G) G c j + p)
          (D.blockStart (T * G) G c j' + p') w =
          D.valQ v U (rotZ ζ (-(G : ℤ)) w) +
            D.prefVal (T * G) ζ v c p p' (rotZ ζ (-(G : ℤ)) w) := by
        have h1 : D.prefVal (T * G + G) ζ v c (D.blockStart (T * G) G c j + p)
            (D.blockStart (T * G) G c j' + p') w =
            ∑ e, (∑ b, (U b : ℝ) * ((D.letterIter (T * G) b).count e : ℝ)) *
              gCol v (rotZ ζ (-((T * G + G : ℕ) : ℤ)) w) e +
            ∑ e, ((D.prefixRow (T * G) c p e : ℝ) - D.prefixRow (T * G) c p' e) *
              gCol v (rotZ ζ (-((T * G + G : ℕ) : ℤ)) w) e := by
          unfold prefVal
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hrow e]
          ring
        rw [h1, D.valQ_iter hζ heig (T * G) U hUmem, hY, hX]
        rfl
      rw [hsplit]
      push_cast
      linarith

end MorphicPresentation

open MorphicPresentation

/-- Paper, subsection d:returns, Lemma d:neutral-diameters, the lower half of
(d:neutral-size): `ck ≤ D_k(z)` for `k` beyond a threshold, uniformly on `Z`. -/
theorem neutralDiameterLower_holds : NeutralDiameterLower := by
  intro D hD ν _ hν a₀ hgr hmass hpred Λ hΛ n ζ v hspec
  obtain ⟨_, _, hζ, _, heig, _, hnv⟩ := hspec
  have hT := hν.toMeasurePreserving
  have hc : D.Active a₀ a₀ :=
    D.active_self_of_mass hD ν hT (D.ae_noPred ν hT a₀ hpred) hmass
  obtain ⟨F, ε, hε, hF, hFε⟩ := D.exists_returnRow_family hζ hnv
  have hpair : ∀ V, V ∈ D.returnRows a₀ → ∃ N : ℕ, ∀ s, N < s → ∃ j j',
      (D.letterIter (1 + s) a₀)[j]? = some a₀ ∧ (D.letterIter (1 + s) a₀)[j']? = some a₀ ∧
      (fun e => (D.prefixRow (1 + s) a₀ j' e : ℚ) - D.prefixRow (1 + s) a₀ j e) =
        Matrix.vecMul V D.incidenceQ := fun V hV => D.pair_of_returnRow hD hc hV
  choose! Nf hNf using hpair
  obtain ⟨s, hs⟩ : ∃ s, s = F.sup Nf + 1 := ⟨_, rfl⟩
  have hfam : ∀ u ∈ orbitZ ζ, ∃ j j', (D.letterIter (1 + s) a₀)[j]? = some a₀ ∧
      (D.letterIter (1 + s) a₀)[j']? = some a₀ ∧
      (fun e => (D.prefixRow (1 + s) a₀ j e : ℚ) - D.prefixRow (1 + s) a₀ j' e) ∈
        D.returnSpace a₀ ∧
      ε ≤ D.valQ v (fun e => (D.prefixRow (1 + s) a₀ j e : ℚ) - D.prefixRow (1 + s) a₀ j' e) u := by
    intro u hu
    obtain ⟨V, hVF, hVε⟩ := hFε _ (rotZ_mem_orbitZ hζ 1 hu)
    have hVR := hF V hVF
    have hlt : Nf V < s := by
      rw [hs]
      exact Nat.lt_succ_of_le (Finset.le_sup hVF)
    obtain ⟨j, j', hj, hj', hrow⟩ := hNf V hVR s hlt
    have hmemV : Matrix.vecMul V D.incidenceQ ∈ D.returnSpace a₀ :=
      D.vecMul_mem_returnSpace (Submodule.subset_span hVR)
    have hval : D.valQ v (Matrix.vecMul V D.incidenceQ) u = D.valQ v V (rotZ ζ 1 u) :=
      D.valQ_vecMul heig (Submodule.subset_span hVR) u
    rcases le_abs'.mp hVε with h | h
    · have hneg : (fun e => (D.prefixRow (1 + s) a₀ j e : ℚ) - D.prefixRow (1 + s) a₀ j' e) =
          -Matrix.vecMul V D.incidenceQ := by
        rw [← hrow]
        funext e
        simp
      refine ⟨j, j', hj, hj', ?_, ?_⟩
      · rw [hneg]
        exact neg_mem hmemV
      · rw [hneg, D.valQ_neg, hval]
        linarith
    · refine ⟨j', j, hj', hj, ?_, ?_⟩
      · rw [hrow]
        exact hmemV
      · rw [hrow, hval]
        exact h
  have hdesc := D.descent hζ heig hfam
  have hA : (0 : ℝ) < ((1 + s : ℕ) : ℝ) := by positivity
  refine ⟨ε / (2 * ((1 + s : ℕ) : ℝ)), 1 + s, div_pos hε (by positivity), fun k hk z hz => ?_⟩
  obtain ⟨T, hTdef⟩ : ∃ T, T = k / (1 + s) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = k % (1 + s) := ⟨_, rfl⟩
  have hkTr : T * (1 + s) + r = k := by
    rw [hTdef, hrdef, Nat.mul_comm]
    exact Nat.div_add_mod k (1 + s)
  have hr : r < 1 + s := by
    rw [hrdef]
    exact Nat.mod_lt _ (by omega)
  have hT1 : 1 ≤ T := by
    rw [hTdef]
    exact Nat.div_pos hk (by omega)
  have hw : rotZ ζ (-(r : ℤ)) z ∈ orbitZ ζ := rotZ_mem_orbitZ hζ _ hz
  obtain ⟨p, p', hp, hp', hval⟩ := hdesc T _ hw
  have hcr : a₀ ∈ D.letterIter r a₀ := by
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · rw [h0]
      simp [letterIter]
    · exact D.active_mem_letterIter hD hc hc hpos
  obtain ⟨π, hπ⟩ := List.mem_iff_getElem?.mp hcr
  have hplt := lt_length_of_getElem?_some hp
  have hp'lt := lt_length_of_getElem?_some hp'
  have hmem : (⟨a₀, (D.blockStart (T * (1 + s)) r a₀ π + p,
      D.blockStart (T * (1 + s)) r a₀ π + p')⟩ : Σ _ : D.Letter, ℕ × ℕ) ∈
      D.diamTriples a₀ (T * (1 + s) + r) :=
    D.mem_diamTriples hc (by rw [D.block_letter hπ hplt, hp]) hc
      (by rw [D.block_letter hπ hp'lt, hp']) hc
  have hle := D.le_neutralDiam (ζ := ζ) (v := v) (w := z) hmem
  rw [prefDiff_eq] at hle
  have hpv : D.prefVal (T * (1 + s) + r) ζ v a₀ (D.blockStart (T * (1 + s)) r a₀ π + p)
      (D.blockStart (T * (1 + s)) r a₀ π + p') z =
      D.prefVal (T * (1 + s)) ζ v a₀ p p' (rotZ ζ (-(r : ℤ)) z) := by
    unfold prefVal
    rw [rotZ_rotZ hζ]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [D.block_prefixRow_sub hπ hplt.le hp'lt.le e]
    congr 3
    push_cast
    ring
  simp only at hle
  rw [hpv] at hle
  rw [← hkTr]
  have hkR : ((T * (1 + s) + r : ℕ) : ℝ) ≤ ((T : ℝ) + 1) * ((1 + s : ℕ) : ℝ) := by
    have : ((r : ℕ) : ℝ) < ((1 + s : ℕ) : ℝ) := by exact_mod_cast hr
    push_cast at this ⊢
    nlinarith
  have hT1R : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have h1 : ε / (2 * ((1 + s : ℕ) : ℝ)) * ((T * (1 + s) + r : ℕ) : ℝ) ≤
      ε / (2 * ((1 + s : ℕ) : ℝ)) * (((T : ℝ) + 1) * ((1 + s : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hkR (div_pos hε (by positivity)).le
  have h2 : ε / (2 * ((1 + s : ℕ) : ℝ)) * (((T : ℝ) + 1) * ((1 + s : ℕ) : ℝ)) =
      ε * ((T : ℝ) + 1) / 2 := by
    field_simp
  have h3 : ε * 1 ≤ ε * T := mul_le_mul_of_nonneg_left hT1R hε.le
  have h4 := le_abs_self (D.prefVal (T * (1 + s)) ζ v a₀ p p' (rotZ ζ (-(r : ℤ)) z))
  rw [h2] at h1
  linarith


end

end GelfondSarnak.Morphic
