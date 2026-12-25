import GelfondSarnak.Morphic.RecodingMeasure
import GelfondSarnak.Morphic.PrimitiveUnique

/-!
# Passing to a power before the recoding

Paper, proof of d:return-recoding: "Choose active `a` with `χ(a) = a`, possible by
idempotence", and at the end of subsection d:returns: "A power to obtain a prolongable letter
preserves (d:recoded-length)". Here `χ(c)` is the first active letter of `σ(c)`.

* The first active letter of `σ^j(c)` is `χ^j(c)`, preceded only by passive letters
  (`letterIter_eq_chi`); iterating `χ` from `a₀` is eventually periodic, so some active `a` and
  some `p ≥ 1` have `σ^p(a) = Q a v` with `Q` passive (`exists_return_letter`).
* A power `σ^p` of a decorated presentation is decorated, with the same reachability, the same
  active components, legal words among the old ones and tiles `U_m^{(p)} = U_{pm}`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open MeasureTheory Filter Topology Polynomial

namespace MorphicPresentation

variable (D : MorphicPresentation)

/-! ### The map `χ` -/

open Classical in
/-- `χ(c)`: the first active letter of `σ(c)` (or `c` if there is none). -/
def chi (a₀ c : D.Letter) : D.Letter :=
  ((D.subst c).find? fun x => decide (D.Active a₀ x)).getD c

theorem subst_eq_chi {a₀ c : D.Letter} (hc : D.Active a₀ c) :
    D.Active a₀ (D.chi a₀ c) ∧ ∃ Q rest : List D.Letter,
      D.subst c = Q ++ D.chi a₀ c :: rest ∧ ∀ x ∈ Q, ¬ D.Active a₀ x := by
  classical
  obtain ⟨c₁, hc₁, hact⟩ := D.exists_active_child hc
  have hsome : ((D.subst c).find? fun x => decide (D.Active a₀ x)).isSome := by
    rw [List.find?_isSome]
    exact ⟨c₁, hc₁, by simpa using hact⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  have hchi : D.chi a₀ c = y := by
    unfold chi
    convert congrArg (fun o => Option.getD o c) hy
    rfl
  rw [hchi]
  obtain ⟨hpy, Q, rest, heq, hQ⟩ := List.find?_eq_some_iff_append.mp hy
  refine ⟨by simpa using hpy, Q, rest, heq, fun x hx => ?_⟩
  have := hQ x hx
  simpa using this

/-- The first active letter of `σ^j(c)` is `χ^j(c)`, preceded only by passive letters. -/
theorem letterIter_eq_chi {a₀ c : D.Letter} (hc : D.Active a₀ c) (j : ℕ) :
    D.Active a₀ ((D.chi a₀)^[j] c) ∧ ∃ Q rest : List D.Letter,
      D.letterIter j c = Q ++ (D.chi a₀)^[j] c :: rest ∧ ∀ x ∈ Q, ¬ D.Active a₀ x := by
  induction j with
  | zero => exact ⟨hc, [], [], by simp [letterIter], by simp⟩
  | succ j ih =>
    obtain ⟨hx, Q, rest, heq, hQ⟩ := ih
    obtain ⟨hy, Q', rest', heq', hQ'⟩ := D.subst_eq_chi hx
    refine ⟨?_, Q.flatMap D.subst ++ Q', rest' ++ rest.flatMap D.subst, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact hy
    · rw [letterIter_succ', heq, Function.iterate_succ_apply', List.flatMap_append,
        List.flatMap_cons, heq']
      simp
    · intro x hx'
      rcases List.mem_append.mp hx' with h | h
      · obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp h
        intro hxact
        have hqmem : q ∈ D.letterIter j c := by
          rw [heq]
          exact List.mem_append_left _ hq
        apply hQ q hq
        refine ⟨?_, D.reaches_trans (D.reaches_of_mem_subst hxq) hxact.2⟩
        rcases D.eq_or_reaches_of_mem_letterIter hqmem with rfl | hr
        · exact hc.1
        · exact D.reaches_trans hc.1 hr
      · exact hQ' x h

/-- "Choose active `a` with `χ(a) = a`, possible by idempotence": some active `a` and some
`p ≥ 1` have `σ^p(a) = Q a v` with only passive letters in `Q`. -/
theorem exists_return_letter {a₀ : D.Letter} (ha₀ : D.Active a₀ a₀) :
    ∃ p : ℕ, 1 ≤ p ∧ ∃ a : D.Letter, D.Active a₀ a ∧ ∃ Q rest : List D.Letter,
      D.letterIter p a = Q ++ a :: rest ∧ ∀ x ∈ Q, ¬ D.Active a₀ x := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => (D.chi a₀)^[n] a₀
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  refine ⟨j - i, by omega, (D.chi a₀)^[i] a₀, (D.letterIter_eq_chi ha₀ i).1, ?_⟩
  obtain ⟨_, Q, rest, hQr, hQ⟩ := D.letterIter_eq_chi (D.letterIter_eq_chi ha₀ i).1 (j - i)
  refine ⟨Q, rest, ?_, hQ⟩
  rw [hQr, ← Function.iterate_add_apply, show j - i + i = j by omega]
  rw [← heq]

/-! ### Powers of a decorated presentation -/

variable {p : ℕ} (hp : 1 ≤ p)

theorem pow_reaches_iff (hocc : D.OccurrenceClosed) {a b : D.Letter} :
    (D.pow p hp).Reaches a b ↔ D.Reaches a b := by
  constructor
  · rintro ⟨m, hm, hmem⟩
    rw [pow_letterIter] at hmem
    exact ⟨p * m, Nat.mul_pos hp hm, hmem⟩
  · intro h
    have h1 : b ∈ D.subst a := (D.reaches_iff_mem_subst hocc).mp h
    refine ⟨1, le_rfl, ?_⟩
    rw [pow_letterIter, mul_one]
    have h2 : b ∈ D.occurrences p a := by
      rw [hocc p a hp, ← mem_subst_iff_occurrences]
      exact h1
    have h3 : b ∈ D.letterIter p a := by simpa [occurrences] using h2
    exact h3

theorem pow_active_iff (hocc : D.OccurrenceClosed) {a b : D.Letter} :
    (D.pow p hp).Active a b ↔ D.Active a b := by
  unfold Active
  rw [D.pow_reaches_iff hp hocc, D.pow_reaches_iff hp hocc]

theorem pow_decorated (hD : D.Decorated) : (D.pow p hp).Decorated := by
  refine ⟨D.pow_nonerasing hD.1 p hp, ?_, hD.2.2⟩
  intro m a hm
  rw [show (D.pow p hp).occurrences m a = D.occurrences (p * m) a from
      D.pow_occurrences_aux p hp m a,
    show (D.pow p hp).occurrences 1 a = D.occurrences (p * 1) a from
      D.pow_occurrences_aux p hp 1 a,
    hD.2.1 _ a (Nat.mul_pos hp hm), mul_one, hD.2.1 p a hp]

theorem legal_of_pow_legal (hocc : D.OccurrenceClosed) {a₀ : D.Letter} {w : List D.Letter}
    (hw : (D.pow p hp).Legal a₀ w) : D.Legal a₀ w := by
  obtain ⟨n, c, hc, hinf⟩ := hw
  have h2 : w <:+: D.letterIter (p * n) c := by
    have := D.pow_letterIter p hp n c
    rw [← this]
    exact hinf
  exact ⟨p * n, c, (D.pow_active_iff hp hocc).mp hc, h2⟩

/-! ### The component of an active letter -/

theorem active_iff_of_active {a₀ a : D.Letter} (ha : D.Active a₀ a) {x : D.Letter} :
    D.Active a x ↔ D.Active a₀ x := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨D.reaches_trans ha.1 h1, D.reaches_trans h2 ha.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨D.reaches_trans ha.2 h1, D.reaches_trans h2 ha.1⟩

theorem legal_iff_of_active {a₀ a : D.Letter} (ha : D.Active a₀ a) {w : List D.Letter} :
    D.Legal a w ↔ D.Legal a₀ w := by
  unfold Legal
  simp only [D.active_iff_of_active ha]

theorem returnSpace_eq_of_active {a₀ a : D.Letter} (ha : D.Active a₀ a) :
    D.returnSpace a = D.returnSpace a₀ := by
  unfold returnSpace returnRows
  simp only [D.active_iff_of_active ha, D.legal_iff_of_active ha]

/-! ### Incidence, lengths and return space of a power -/

theorem count_letterIter (j : ℕ) (b c : D.Letter) :
    ((D.letterIter j b).count c : ℤ) = (D.incidence ^ j) b c := by
  induction j generalizing c with
  | zero =>
    simp only [letterIter, Function.iterate_zero, id_eq, pow_zero, Matrix.one_apply]
    by_cases h : b = c
    · subst h; simp
    · simp [h]
  | succ j ih =>
    rw [letterIter_succ', List.count_flatMap, pow_succ, Matrix.mul_apply, Nat.cast_list_sum,
      List.map_map, D.sum_map_eq_sum_count]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih x]
    rfl

theorem pow_incidenceQ : (D.pow p hp).incidenceQ = D.incidenceQ ^ p := by
  have hm : D.incidenceQ ^ p = (D.incidence ^ p).map (Int.castRingHom ℚ) := by
    rw [Matrix.map_pow]
    rfl
  rw [hm]
  ext (b : D.Letter) (c : D.Letter)
  exact congrArg (Int.cast : ℤ → ℚ) (D.count_letterIter p b c)

theorem pow_lenColQ : (D.pow p hp).lenColQ = D.lenColQ := by
  funext (b : D.Letter)
  have h : (D.pow p hp).tile 0 b = D.tile 0 b := (D.pow_tile p hp 0 b).trans (by rw [mul_zero])
  exact congrArg (fun l : List ℂ => ((l.length : ℤ) : ℚ)) h

theorem pow_returnSpace_le (hocc : D.OccurrenceClosed) (a : D.Letter) :
    (D.pow p hp).returnSpace a ≤ D.returnSpace a := by
  apply Submodule.span_mono
  rintro V ⟨c, v, hc, hleg, rfl⟩
  exact ⟨c, v, (D.pow_active_iff hp hocc).mp hc, D.legal_of_pow_legal hp hocc hleg, rfl⟩

/-! ### Tiles inside tiles -/

theorem self_mem_letterIter {a₀ a : D.Letter} (hocc : D.OccurrenceClosed) (ha : D.Active a₀ a)
    (i : ℕ) : a ∈ D.letterIter i a := by
  have hself : a ∈ D.subst a := (D.reaches_iff_mem_subst hocc).mp (D.reaches_trans ha.2 ha.1)
  induction i with
  | zero => simp [letterIter]
  | succ i ih =>
    rw [letterIter_succ']
    exact List.mem_flatMap.mpr ⟨a, ih, hself⟩

theorem tile_infix_tile_add {a₀ a : D.Letter} (hocc : D.OccurrenceClosed) (ha : D.Active a₀ a)
    (j i : ℕ) : D.tile j a <:+: D.tile (j + i) a := by
  rw [tile_add]
  exact infix_flatMap_of_mem (D.self_mem_letterIter hocc ha i)

theorem tile_infix_tile_succ {b c : D.Letter} (h : c ∈ D.subst b) (m : ℕ) :
    D.tile m c <:+: D.tile (m + 1) b := by
  rw [tile_succ]
  exact infix_flatMap_of_mem h

/-- The trace relation passes to the power `σ^p` with `f_{Λ^p}`: `f_Λ(X) ∣ f_{Λ^p}(X^p)`. -/
theorem pow_returnAnnihilates (hocc : D.OccurrenceClosed) {a₀ : D.Letter} {Λ : ℝ}
    (hint : IsIntegral ℤ Λ) {i0 : ℕ}
    (hann : D.ReturnAnnihilates a₀ (X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ))) :
    (D.pow p hp).ReturnAnnihilates a₀ (X ^ i0 * (minpoly ℤ (Λ ^ p)).map (algebraMap ℤ ℚ)) := by
  set Fp := (minpoly ℤ (Λ ^ p)).map (algebraMap ℤ ℚ) with hFp
  have hQ : minpoly ℚ Λ = (minpoly ℤ Λ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hdvd : minpoly ℚ Λ ∣ Fp.comp (X ^ p) := by
    apply minpoly.dvd
    rw [aeval_comp, map_pow, aeval_X, hFp, aeval_map_algebraMap, minpoly.aeval]
  obtain ⟨h, hh⟩ := hdvd
  have hG : (X ^ i0 * Fp).comp (X ^ p) ∈ D.returnIdeal a₀ := by
    have hmem : X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ) ∈ D.returnIdeal a₀ := hann
    have hpi : (X : ℚ[X]) ^ (p * i0) = X ^ (p * i0 - i0) * X ^ i0 := by
      rw [← pow_add]
      congr 1
      have := Nat.le_mul_of_pos_left i0 hp
      omega
    have : (X ^ i0 * Fp).comp (X ^ p) =
        (X ^ (p * i0 - i0) * h) * (X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ)) := by
      rw [mul_comp, X_pow_comp, hh, ← hQ, ← pow_mul, hpi]
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ hmem
  intro V hV j
  have hV' : V ∈ D.returnSpace a₀ := D.pow_returnSpace_le hp hocc a₀ hV
  have hcomp : (D.incidenceQ ^ p) ^ j * aeval (D.incidenceQ ^ p) (X ^ i0 * Fp) =
      D.incidenceQ ^ (p * j) * aeval D.incidenceQ ((X ^ i0 * Fp).comp (X ^ p)) := by
    rw [aeval_comp, map_pow, aeval_X, ← pow_mul]
  have key := hG V hV' (p * j)
  rw [← hcomp] at key
  have e1 := D.pow_incidenceQ hp
  have e2 := D.pow_lenColQ hp
  rw [e1, e2]
  exact key

end MorphicPresentation

/-- Statement, proved by `returnWordSystemFixed_holds` (`ReturnSystemProof.lean`).
`ReturnWordSystem` for a letter `a₀` with `χ(a₀) = a₀`: the first active letter
of `σ(a₀)` is `a₀` itself (Paper, proof of d:return-recoding, "Choose active `a` with
`χ(a) = a`"). The power `σ^p` making this possible is supplied by `returnWordSystem_of`. -/
def ReturnWordSystemFixed : Prop :=
  ∀ (D : MorphicPresentation), D.Decorated → ∀ φ : ℂ → ℂ, ∀ a₀ : D.Letter, D.Active a₀ a₀ →
    D.Growing a₀ →
    (∃ Q rest : List D.Letter, D.subst a₀ = Q ++ a₀ :: rest ∧ ∀ x ∈ Q, ¬ D.Active a₀ x) →
    ∀ Λ : ℝ, D.ComponentPerron a₀ Λ → IsPisot Λ → ∀ i0 : ℕ,
    D.ReturnAnnihilates a₀ (X ^ i0 * (minpoly ℤ Λ).map (algebraMap ℤ ℚ)) →
    ∀ K : ℕ, (∀ (a b : D.Letter) (s : List D.Letter), D.Active a₀ a → D.Active a₀ b →
      (∀ x ∈ s, ¬ D.Active a₀ x) → D.Legal a₀ (a :: s ++ [b]) → s.length ≤ K) →
    ∃ P' : MorphicPresentation, P'.Nonerasing ∧ P'.Primitive ∧
      (∀ m, ∃ n, (D.tile m a₀).map φ <:+: P'.outWord n) ∧
      (∀ n, ∃ m, P'.outWord n <:+: (D.tile m a₀).map φ) ∧
      ∃ k : ℕ, 1 ≤ k ∧ P'.PerronRoot (Λ ^ k) ∧
        ∃ i0' : ℕ, P'.LengthRelation (minpoly ℤ (Λ ^ k)) i0'

open MorphicPresentation in
/-- `ReturnWordSystem`, proved from `ReturnWordSystemFixed` by passing to a power `σ^p`
and an active letter `a` with `χ^p(a) = a` ("possible by idempotence"): the power is decorated
with the same components, tiles `U_m^{(p)} = U_{pm}`, Perron value `Λ^p`, Pisot by `IsPisot.pow`,
trace relation with `f_{Λ^p}` (`pow_returnAnnihilates`), and the tiles of `a` and of `a₀` contain
each other. -/
theorem returnWordSystem_of (h : ReturnWordSystemFixed) : ReturnWordSystem := by
  intro D hD φ a₀ ha₀ hgr Λ hCP hP i0 hann K hK
  have hocc := hD.2.1
  obtain ⟨p, hp, a, ha, Q, rest, hQr, hQ⟩ := D.exists_return_letter ha₀
  have hD' := D.pow_decorated hp hD
  have hact : ∀ x, (D.pow p hp).Active a x ↔ D.Active a₀ x := fun x =>
    (D.pow_active_iff hp hocc).trans (D.active_iff_of_active ha)
  have ha' : (D.pow p hp).Active a a := (hact a).mpr ha
  have ha₀a : a₀ ∈ D.subst a := D.active_mem_subst hocc ha₀ ha
  have haa₀ : a ∈ D.subst a₀ := D.active_mem_subst hocc ha ha₀
  -- tiles of `a₀` inside tiles of the power at `a`, and back
  have hin1 : ∀ m, D.tile m a₀ <:+: (D.pow p hp).tile (m + 1) a := by
    intro m
    rw [pow_tile]
    refine (D.tile_infix_tile_succ ha₀a m).trans ?_
    have := D.tile_infix_tile_add hocc ha (m + 1) (p * (m + 1) - (m + 1))
    rwa [show m + 1 + (p * (m + 1) - (m + 1)) = p * (m + 1) by
      have := Nat.le_mul_of_pos_left (m + 1) hp
      omega] at this
  have hin2 : ∀ m, (D.pow p hp).tile m a <:+: D.tile (p * m + 1) a₀ := by
    intro m
    rw [pow_tile]
    exact D.tile_infix_tile_succ haa₀ (p * m)
  have hgr' : (D.pow p hp).Growing a := by
    intro hbdd
    apply hgr
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact le_trans (hin1 m).length_le (hB ⟨m + 1, rfl⟩)
  have hfix : ∃ Q rest : List D.Letter, (D.pow p hp).subst a = Q ++ a :: rest ∧
      ∀ x ∈ Q, ¬ (D.pow p hp).Active a x :=
    ⟨Q, rest, hQr, fun x hx hxa => hQ x hx ((hact x).mp hxa)⟩
  obtain ⟨hΛ1, r, hrpos, hr0, heig⟩ := hCP
  have hCP' : (D.pow p hp).ComponentPerron a (Λ ^ p) := by
    refine ⟨one_lt_pow₀ hΛ1 (by omega), r, fun c hc => hrpos c ((hact c).mp hc),
      fun c hc => hr0 c (fun h' => hc ((hact c).mpr h')), fun b hb => ?_⟩
    have hb' : D.Active a₀ b := (hact b).mp hb
    have h1 := D.iterWeight_active hr0 heig p b hb'
    unfold MorphicPresentation.iterWeight at h1
    rw [D.sum_map_eq_sum_count_real] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    show (((((D.letterIter p b).count c : ℕ) : ℤ)) : ℝ) * r c = _
    push_cast
    rfl
  have hann' : (D.pow p hp).ReturnAnnihilates a
      (X ^ i0 * (minpoly ℤ (Λ ^ p)).map (algebraMap ℤ ℚ)) := by
    have h1 := D.pow_returnAnnihilates hp hocc hP.1 hann
    intro V hV j
    refine h1 V ?_ j
    have hsp : (D.pow p hp).returnSpace a = (D.pow p hp).returnSpace a₀ :=
      (D.pow p hp).returnSpace_eq_of_active ((D.pow_active_iff hp hocc).mpr ha)
    rw [← hsp]
    exact hV
  have hK' : ∀ (b c : D.Letter) (s : List D.Letter), (D.pow p hp).Active a b →
      (D.pow p hp).Active a c → (∀ x ∈ s, ¬ (D.pow p hp).Active a x) →
      (D.pow p hp).Legal a (b :: s ++ [c]) → s.length ≤ K := by
    intro b c s hb hc hs hleg
    refine hK b c s ((hact b).mp hb) ((hact c).mp hc) (fun x hx h' => hs x hx ((hact x).mpr h'))
      ?_
    exact (D.legal_iff_of_active ha).mp (D.legal_of_pow_legal hp hocc hleg)
  obtain ⟨P', hne, hprim, hC1, hC2, k, hk, hPer, i0', hLen⟩ :=
    h (D.pow p hp) hD' φ a ha' hgr' hfix (Λ ^ p) hCP' (hP.pow hp) i0 hann' K hK'
  refine ⟨P', hne, hprim, fun m => ?_, fun n => ?_, p * k, Nat.mul_pos hp hk, ?_, i0', ?_⟩
  · obtain ⟨n, hn⟩ := hC1 (m + 1)
    exact ⟨n, ((hin1 m).map φ).trans hn⟩
  · obtain ⟨m, hm⟩ := hC2 n
    exact ⟨p * m + 1, hm.trans ((hin2 m).map φ)⟩
  · rw [pow_mul]
    exact hPer
  · rw [pow_mul]
    exact hLen

end

end GelfondSarnak.Morphic
