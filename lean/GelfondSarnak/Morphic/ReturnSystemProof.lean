import GelfondSarnak.Morphic.ReturnSystem
import Mathlib.Data.Set.Finite.List

/-!
# The return-word presentation and `ReturnWordSystemFixed`

Paper, proof of d:return-recoding, Steps 1–3: the return names form a finite alphabet, `τ₀`
is a substitution on it with a prolongable name, primitive ("every return name `b'` occurs in
`τ₀^m(b)` for large `m`"), with lengths `|ι(τ₀^m(b))|_π = V_b M^m u`, the Perron vector
`r'_b = V_b r` for the value `Λ`, and the trace relation of `𝓡` transported to the new lengths.

* `returnWordSystemFixed_holds : ReturnWordSystemFixed`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

open Filter Topology Polynomial
open scoped Matrix

noncomputable section

/-! ### Generic lemmas -/

theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (f : α → List β)
    (g : β → M) : ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem iterate_substWord_infix {A : Type*} (σ : A → List A) (n : ℕ) {l₁ l₂ : List A}
    (h : l₁ <:+: l₂) : (substWord σ)^[n] l₁ <:+: (substWord σ)^[n] l₂ := by
  obtain ⟨s, t, rfl⟩ := h
  rw [iterate_substWord_append, iterate_substWord_append]
  exact ⟨_, _, rfl⟩

theorem mem_of_infix_flatMap_cons {α : Type*} [DecidableEq α] (a : α) {ls : List (List α)}
    (hx : ∀ l ∈ ls, a ∉ l) {u : List α} (hu : a ∉ u)
    (h : a :: u ++ [a] <:+: ls.flatMap (a :: ·)) : u ∈ ls := by
  have hls : ls ≠ [] := by
    rintro rfl
    simp at h
  have e := flatMap_cons_eq_intercalate a ls hls
  rw [e] at h
  have h2 := splitOn_of_flatMap a hx hls e
  rw [← h2]
  exact mem_splitOn_of_infix a hu h

namespace MorphicPresentation

/-- Length relations from coefficient sums of tile lengths. -/
theorem lengthRelation_of_coeff (P : MorphicPresentation) (f : ℤ[X]) (i0 : ℕ)
    (h : ∀ b, ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * P.tileLen (i0 + k) b = 0) :
    P.LengthRelation f i0 := by
  unfold LengthRelation
  rw [aeval_eq_sum_range, Finset.mul_sum, Matrix.sum_mulVec]
  funext b
  rw [Finset.sum_apply]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (h b)
  rw [mul_smul_comm, ← pow_add, Matrix.smul_mulVec, ← tileLen_eq_pow_mulVec]
  rfl

variable (D : MorphicPresentation)

theorem dotProduct_aeval_lenColQ (V : D.Letter → ℚ) (p : ℚ[X]) (j : ℕ) :
    V ⬝ᵥ ((D.incidenceQ ^ j * aeval D.incidenceQ p) *ᵥ D.lenColQ) =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * ∑ c, V c * (D.tileLen (j + k) c : ℚ) := by
  rw [aeval_eq_sum_range, Finset.mul_sum, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, ← pow_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, D.pow_mulVec_lenColQ]

theorem letterIter_eq_iterate (n : ℕ) (a : D.Letter) :
    D.letterIter n a = (substWord D.subst)^[n] [a] := rfl

theorem length_iterate_flatMap_out (n : ℕ) (l : List D.Letter) :
    (((substWord D.subst)^[n] l).map fun x => (D.out x).length).sum =
      (l.map fun y => (D.tile n y).length).sum := by
  rw [iterate_substWord_eq_flatMap, sum_map_flatMap]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  rw [tile, List.length_flatMap]
  rfl

/-! ### The presentation -/

variable {D}
variable {a₀ : D.Letter} {Q rest : List D.Letter} (hσ : D.subst a₀ = Q ++ a₀ :: rest)

/-- The output of a return name: `π(ι(v))`, recoded letterwise by `φ`. -/
def retOut (φ : ℂ → ℂ) (v : D.retWords a₀) : List ℂ := ((a₀ :: v.1).flatMap D.out).map φ

theorem flatMap_retOut (φ : ℂ → ℂ) (l : List (D.retWords a₀)) :
    l.flatMap (retOut φ) = ((D.retEmb a₀ l).flatMap D.out).map φ := by
  rw [List.map_flatMap, retEmb, List.flatMap_assoc]
  refine List.flatMap_congr fun x _ => ?_
  rw [retOut, List.map_flatMap]

theorem length_retOut_iter (φ : ℂ → ℂ) (n : ℕ) (u : D.retWords a₀) :
    (((substWord (retSubst hσ))^[n] [u]).flatMap (retOut φ)).length =
      ((a₀ :: u.1).map fun y => (D.tile n y).length).sum := by
  rw [flatMap_retOut, List.length_map, List.length_flatMap, sum_retEmb_iter hσ,
    D.length_iterate_flatMap_out]
  simp [retEmb]

variable (D) in
/-- The return-word presentation (alphabet of return names, substitution `τ₀`, prolongable name
`v₀`). -/
def retPres (hfin : (D.retWords a₀).Finite) (φ : ℂ → ℂ) (v₀ : D.retWords a₀)
    (hv₀ : ∃ z, rest ++ v₀.1.flatMap D.subst ++ Q = v₀.1 ++ a₀ :: z)
    (hunb : Tendsto (fun k : ℕ =>
      (((substWord (retSubst hσ))^[k] [v₀]).flatMap (retOut φ)).length) atTop atTop) :
    MorphicPresentation where
  Letter := D.retWords a₀
  instFintype := hfin.fintype
  instDecEq := inferInstance
  subst := retSubst hσ
  out := retOut φ
  start := v₀
  tail := (retSubst hσ v₀).tail
  subst_start := by
    obtain ⟨z, hz⟩ := hv₀
    have h := map_val_retSubst hσ v₀
    rw [retPieces, hz, List.splitOn_append_cons_self_of_not_mem v₀.2.1] at h
    cases hl : retSubst hσ v₀ with
    | nil => rw [hl] at h; simp at h
    | cons x t =>
      rw [hl] at h
      simp only [List.map_cons, List.cons.injEq] at h
      have : x = v₀ := Subtype.ext h.1
      simp [this]
  unbounded := hunb

end MorphicPresentation

/-! ### Properties of the presentation -/

namespace MorphicPresentation

section Props

variable {D : MorphicPresentation} {a₀ : D.Letter} {Q rest : List D.Letter}
  (hσ : D.subst a₀ = Q ++ a₀ :: rest)

theorem iterate_rest_infix_retR (j : ℕ) :
    (substWord D.subst)^[j] rest <:+: retR (D := D) rest (j + 1) := by
  induction j with
  | zero => simp [retR]
  | succ j ih =>
    rw [Function.iterate_succ_apply', retR]
    exact (infix_flatMap_infix ih D.subst).trans (List.suffix_append _ _).isInfix

theorem letterIter_infix_iterate {l : List D.Letter} {c : D.Letter} (hc : c ∈ l) (j : ℕ) :
    D.letterIter j c <:+: (substWord D.subst)^[j] l := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hc
  rw [letterIter_eq_iterate, iterate_substWord_append, show c :: t = [c] ++ t from rfl,
    iterate_substWord_append]
  exact ⟨_, _, (List.append_assoc _ _ _)⟩

theorem letterIter_infix_retEmb {c : D.Letter} (hc : c ∈ rest) (j : ℕ) (u : D.retWords a₀) :
    D.letterIter j c <:+: D.retEmb a₀ ((substWord (retSubst hσ))^[j + 1] [u]) := by
  rw [retEmb_iter hσ]
  refine (letterIter_infix_iterate hc j).trans ((iterate_rest_infix_retR j).trans ?_)
  exact ⟨[a₀], (substWord D.subst)^[j + 1] u.1 ++ retQ (D := D) Q (j + 1), by simp⟩

include hσ in
/-- The Perron value `Λ > 1` forces an active letter after the split occurrence of `a₀`. -/
theorem exists_active_mem_rest (ha₀ : D.Active a₀ a₀) (hQ : ∀ x ∈ Q, ¬ D.Active a₀ x)
    {Λ : ℝ} (hCP : D.ComponentPerron a₀ Λ) : ∃ c ∈ rest, D.Active a₀ c := by
  obtain ⟨hΛ1, r, hrpos, hr0, heig⟩ := hCP
  by_contra h
  push Not at h
  have he := heig a₀ ha₀
  have h1 : ∑ c, (D.incidence a₀ c : ℝ) * r c = ((D.subst a₀).map r).sum := by
    rw [D.sum_map_eq_sum_count_real]
    simp [incidence]
  have hQ0 : (Q.map r).sum = 0 := List.sum_eq_zero (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hr0 y (hQ y hy))
  have hR0 : (rest.map r).sum = 0 := List.sum_eq_zero (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hr0 y (h y hy))
  rw [h1, hσ] at he
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hQ0, hR0,
    zero_add, add_zero] at he
  have hpos := hrpos a₀ ha₀
  have : (Λ - 1) * r a₀ = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · linarith

include hσ in
/-- A prolongable return name: the first piece of `a₀ rest σ(rest)`. -/
theorem exists_start (ha₀ : D.Active a₀ a₀) {c : D.Letter} (hc : c ∈ rest)
    (ha₀c : a₀ ∈ D.subst c) :
    ∃ v₀ ∈ D.retWords a₀, ∃ z, rest ++ v₀.flatMap D.subst ++ Q = v₀ ++ a₀ :: z := by
  have hmem : a₀ ∈ rest ++ rest.flatMap D.subst :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, ha₀c⟩)
  obtain ⟨v, z₀, hvz, hv⟩ := exists_first_mem hmem
  have hleg2 : D.Legal a₀ (a₀ :: (rest ++ rest.flatMap D.subst)) := by
    have h0 : D.Legal a₀ [a₀] := ⟨0, a₀, ha₀, by simp [letterIter]⟩
    have h2 := D.legal_flatMap_subst (D.legal_flatMap_subst h0)
    refine D.legal_of_infix h2 ⟨Q.flatMap D.subst ++ Q, [], ?_⟩
    simp [hσ, List.flatMap_append]
  refine ⟨v, ⟨hv, D.legal_of_infix hleg2 ⟨[], z₀, ?_⟩⟩, ?_⟩
  · rw [hvz]
    simp
  · rcases List.append_eq_append_iff.mp hvz with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · refine ⟨z₀ ++ a'.flatMap D.subst ++ Q, ?_⟩
      rw [h1, List.flatMap_append, h2]
      simp
    · rcases c' with _ | ⟨x, c''⟩
      · rw [List.append_nil] at h1
        subst h1
        refine ⟨z₀ ++ Q, ?_⟩
        rw [List.nil_append] at h2
        rw [← h2]
        simp
      · simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, _⟩ := h2
        refine ⟨c'' ++ v.flatMap D.subst ++ Q, ?_⟩
        rw [h1]
        simp

theorem retPres_tileLen (hfin : (D.retWords a₀).Finite) (φ : ℂ → ℂ) (v₀ : D.retWords a₀)
    (hv₀ : ∃ z, rest ++ v₀.1.flatMap D.subst ++ Q = v₀.1 ++ a₀ :: z)
    (hunb : Tendsto (fun k : ℕ =>
      (((substWord (retSubst hσ))^[k] [v₀]).flatMap (retOut φ)).length) atTop atTop)
    (n : ℕ) (u : D.retWords a₀) :
    (D.retPres hσ hfin φ v₀ hv₀ hunb).tileLen n u = ((a₀ :: u.1).map (D.tileLen n)).sum := by
  have h := length_retOut_iter hσ φ n u
  show (((((substWord (retSubst hσ))^[n] [u]).flatMap (retOut φ)).length : ℕ) : ℤ) = _
  rw [h]
  simp [tileLen, Nat.cast_list_sum, List.map_map, Function.comp_def]
  rfl

end Props

end MorphicPresentation

open MorphicPresentation in
/-- Proof of `ReturnWordSystemFixed`. Paper, proof of d:return-recoding, Steps 1–3
(with `σ(a₀) = Q a₀ rest`, `Q` passive): the return names form a finite alphabet (length bound
from d:active-gaps), `τ₀` is nonerasing and primitive with a prolongable name, its tiles and
those of `a₀` contain each other (d:return-conjugacy), the Perron vector is `r'_b = V_b r` for
the value `Λ`, and the trace relation of `𝓡` gives the length relation of `τ₀`. -/
theorem returnWordSystemFixed_holds : ReturnWordSystemFixed := by
  intro D hD φ a₀ ha₀ hgr hQr Λ hCP _hP i0 hann K hK
  obtain ⟨Q, rest, hσ, hQ⟩ := hQr
  have hocc := hD.2.1
  obtain ⟨N, hN⟩ := D.exists_returnWord_length_le hocc ha₀ K hK
  have hfin : (D.retWords a₀).Finite :=
    (List.finite_length_le D.Letter N).subset fun v hv => hN v hv.1 hv.2
  obtain ⟨c, hc, hcact⟩ := exists_active_mem_rest hσ ha₀ hQ hCP
  have ha₀c : a₀ ∈ D.subst c := D.active_mem_subst hocc ha₀ hcact
  obtain ⟨v₀, hv₀mem, hv₀⟩ := exists_start hσ ha₀ hc ha₀c
  set v₀' : D.retWords a₀ := ⟨v₀, hv₀mem⟩ with hv₀'
  have hmono : Monotone fun m => (D.tile m a₀).length := monotone_nat_of_le_succ fun m =>
    (D.tile_infix_tile_succ (D.active_mem_subst hocc ha₀ ha₀) m).length_le
  have htile : Tendsto (fun m => (D.tile m a₀).length) atTop atTop :=
    tendsto_atTop_atTop_of_monotone' hmono hgr
  have hunb : Tendsto (fun k : ℕ =>
      (((substWord (retSubst hσ))^[k] [v₀']).flatMap (retOut φ)).length) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) htile
    rw [length_retOut_iter hσ φ k v₀']
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_add_right _ _
  refine ⟨D.retPres hσ hfin φ v₀' hv₀ hunb, ⟨fun u => ?_, fun u => ?_⟩, ?_, ?_, ?_, 1, le_rfl,
    ?_, i0, ?_⟩
  · -- nonerasing substitution
    show retSubst hσ u ≠ []
    intro h
    have := map_val_retSubst hσ u
    rw [h] at this
    exact List.splitOn_ne_nil _ _ this.symm
  · -- nonerasing output
    show retOut φ u ≠ []
    simp [retOut, hD.1.2 a₀]
  · -- primitivity
    classical
    have hdep : ∀ u' : D.retWords a₀, ∃ n, ∀ M, n < M → ∀ b, D.Active a₀ b →
        a₀ :: u'.1 ++ [a₀] <:+: D.letterIter M b := fun u' => D.legal_infix_letterIter hocc u'.2.2
    choose n hn using hdep
    let _ : Fintype (D.retWords a₀) := hfin.fintype
    refine ⟨Finset.univ.sup n + 1 + 1, by omega, fun u u' => ?_⟩
    show u' ∈ (substWord (retSubst hσ))^[Finset.univ.sup n + 1 + 1] [u]
    have h1 := hn u' (Finset.univ.sup n + 1)
      (Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ u'))) c hcact
    have h3 := h1.trans (letterIter_infix_retEmb hσ hc (Finset.univ.sup n + 1) u)
    rw [retEmb_eq_map] at h3
    have h4 := mem_of_infix_flatMap_cons a₀ (fun l hl => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
      exact x.2.1) u'.2.1 h3
    obtain ⟨x, hx, hxu⟩ := List.mem_map.mp h4
    have : x = u' := Subtype.ext hxu
    rwa [this] at hx
  · -- the tiles of `a₀` occur in the new output words
    intro m
    refine ⟨m + 1 + 1, ?_⟩
    have h1 : D.letterIter m a₀ <:+: D.letterIter (m + 1) c := by
      rw [D.letterIter_add m 1, letterIter_one]
      exact infix_flatMap_of_mem ha₀c
    have h2 := h1.trans (letterIter_infix_retEmb hσ hc (m + 1) v₀')
    show (D.tile m a₀).map φ <:+:
      ((substWord (retSubst hσ))^[m + 1 + 1] [v₀']).flatMap (retOut φ)
    rw [flatMap_retOut]
    exact (infix_flatMap_infix h2 D.out).map φ
  · -- the new output words occur in tiles of `a₀`
    intro n
    obtain ⟨n₁, hn₁⟩ := D.legal_infix_letterIter hocc hv₀mem.2
    have h1 := hn₁ (n₁ + 1) (Nat.lt_succ_self _) a₀ ha₀
    have h2 := iterate_substWord_infix D.subst n h1
    rw [letterIter_eq_iterate, ← Function.iterate_add_apply] at h2
    have h3 : D.retEmb a₀ ((substWord (retSubst hσ))^[n] [v₀']) <:+:
        (substWord D.subst)^[n] (a₀ :: v₀ ++ [a₀]) := by
      rw [retEmb_iter hσ, show a₀ :: v₀ ++ [a₀] = [a₀] ++ v₀ ++ [a₀] from rfl,
        iterate_substWord_append, iterate_substWord_append, iter_a₀ hσ]
      refine ⟨retQ (D := D) Q n, a₀ :: retR (D := D) rest n, ?_⟩
      simp [hv₀']
    refine ⟨n + (n₁ + 1), ?_⟩
    show ((substWord (retSubst hσ))^[n] [v₀']).flatMap (retOut φ) <:+: _
    rw [flatMap_retOut]
    exact (infix_flatMap_infix (h3.trans h2) D.out).map φ
  · -- Perron root
    obtain ⟨hΛ1, r, hrpos, hr0, heig⟩ := hCP
    have hrnn : ∀ x, 0 ≤ r x := fun x => by
      by_cases hx : D.Active a₀ x
      · exact (hrpos x hx).le
      · exact (hr0 x hx).ge
    have hsub : ∀ y, D.Reaches a₀ y → ((D.subst y).map r).sum = Λ * r y := by
      intro y hy
      by_cases hya : D.Active a₀ y
      · rw [D.sum_map_eq_sum_count_real, ← heig y hya]
        simp [incidence]
      · rw [hr0 y hya, mul_zero]
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        apply hr0
        intro hza
        exact hya ⟨hy, D.reaches_trans (D.reaches_of_mem_subst hz) hza.2⟩
    refine ⟨fun u => ((a₀ :: u.1).map r).sum, ?_, ?_⟩
    · show ∀ u : D.retWords a₀, 0 < ((a₀ :: u.1).map r).sum
      intro u
      simp only [List.map_cons, List.sum_cons]
      have : 0 ≤ (u.1.map r).sum := List.sum_nonneg (fun x hx => by
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
        exact hrnn z)
      linarith [hrpos a₀ ha₀]
    · have key : ∀ u : D.retWords a₀,
          ((retSubst hσ u).map fun u' => ((a₀ :: u'.1).map r).sum).sum =
          Λ * ((a₀ :: u.1).map r).sum := by
        intro u
        have e1 : ((retSubst hσ u).map fun u' => ((a₀ :: u'.1).map r).sum).sum =
            ((D.retEmb a₀ ((substWord (retSubst hσ))^[1] [u])).map r).sum := by
          simp only [Function.iterate_one, substWord, List.flatMap_singleton, retEmb,
            sum_map_flatMap]
        rw [e1, sum_retEmb_iter hσ r 1 [u]]
        simp only [Function.iterate_one, substWord, retEmb, List.flatMap_singleton]
        rw [sum_map_flatMap, List.map_congr_left (fun y hy => hsub y
          (D.reaches_of_mem_legal u.2.2 (by simp only [List.mem_cons, List.mem_append] at hy ⊢; tauto))),
          List.sum_map_mul_left]
      funext u
      rw [pow_one, Pi.smul_apply, smul_eq_mul, ← key u]
      show ∑ u', (((D.retPres hσ hfin φ v₀' hv₀ hunb).incidence u u' : ℤ) : ℝ) *
        ((a₀ :: (u' : D.retWords a₀).1).map r).sum = _
      have hcount : ∀ u', (((D.retPres hσ hfin φ v₀' hv₀ hunb).incidence u u' : ℤ) : ℝ) =
          (((D.retPres hσ hfin φ v₀' hv₀ hunb).subst u).count u' : ℝ) := fun u' => by
        simp [incidence]
      rw [Finset.sum_congr rfl (fun u' _ => by rw [hcount u']),
        ← (D.retPres hσ hfin φ v₀' hv₀ hunb).sum_map_eq_sum_count_real]
      rfl
  · -- length relation
    rw [pow_one]
    apply lengthRelation_of_coeff
    show ∀ u : D.retWords a₀, ∑ k ∈ Finset.range ((minpoly ℤ Λ).natDegree + 1),
      (minpoly ℤ Λ).coeff k * (D.retPres hσ hfin φ v₀' hv₀ hunb).tileLen (i0 + k) u = 0
    intro u
    have hV : D.wordRow (a₀ :: u.1) ∈ D.returnSpace a₀ :=
      Submodule.subset_span ⟨a₀, u.1, ha₀, u.2.2, rfl⟩
    have h0 := hann _ hV 0
    rw [pow_zero, one_mul, map_mul, map_pow, aeval_X, D.dotProduct_aeval_lenColQ,
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at h0
    have hin : ∀ m, ∑ x, D.wordRow (a₀ :: u.1) x * (D.tileLen m x : ℚ) =
        (((D.retPres hσ hfin φ v₀' hv₀ hunb).tileLen m u : ℤ) : ℚ) := by
      intro m
      rw [retPres_tileLen, D.sum_map_eq_sum_count]
      push_cast
      rfl
    simp only [hin, coeff_map, algebraMap_int_eq, eq_intCast] at h0
    exact_mod_cast h0

end

end GelfondSarnak.Morphic
