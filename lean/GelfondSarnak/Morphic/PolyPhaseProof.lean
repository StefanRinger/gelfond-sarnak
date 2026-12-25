import GelfondSarnak.Morphic.LogFactorsPath

/-!
# Proposition `d:polynomial-phase`, second clause, from Lemma `d:ordered-lists`

Paper, Appendix E, proof of Proposition `d:polynomial-phase`: "For a factor in a recurrent
letter there are at most two partial side lists and a bounded middle. Each partial list contains
consecutive full pieces and at most two cut pieces. The cut pieces are factors of lower-degree
words and are covered by induction. Pass to a limit of the total length of the full list divided
by `N`. At zero use the trivial bound; at a positive limit use the second clause of
Lemma d:ordered-lists, by induction. Transient letters and fixed words need only finitely many
such estimates."

* A recurrent polynomial letter occurs once in `σ(a) = v a w`, and no letter of `v` or `w`
  reaches `a` (otherwise the tile lengths double, `not_poly_of_double`); its tiles are
  `U_k(a) = U_{k-1}(v) ⋯ U_0(v) π(a) U_0(w) ⋯ U_{k-1}(w)` (d:polynomial-word-shape,
  `tile_add_eq_ordered`).
* The induction runs over the number of letters reachable from `a` (`MorphicPresentation.reach`),
  which drops from a letter to every child that does not reach it.
* Factors of an ordered list are a cut piece, full pieces and a cut piece
  (`factorBound_incList`, `factorBound_decList`).

Result: `polynomialFactorPhase_of : OrderedListPhase → PolynomialFactorPhase`.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology

/-! ### Bounds for all factors -/

/-- Every factor of `w` has phase sum at most `B` in every admissible placement. -/
def FactorBound (t δ N B : ℝ) (w : List ℂ) : Prop :=
  ∀ p h : ℕ, PhaseBound t δ N B ((w.drop p).take h)

section FactorBound

variable {t δ N : ℝ}

theorem FactorBound.mono {B B' : ℝ} {w : List ℂ} (h : FactorBound t δ N B w) (hB : B ≤ B') :
    FactorBound t δ N B' w := fun p q => (h p q).mono hB

theorem FactorBound.append {B B' : ℝ} {v w : List ℂ} (hv : FactorBound t δ N B v)
    (hw : FactorBound t δ N B' w) : FactorBound t δ N (B + B') (v ++ w) := by
  intro p h
  rw [List.drop_append, List.take_append]
  exact (hv p h).append (hw _ _)

theorem FactorBound.take {B : ℝ} {w : List ℂ} (hw : FactorBound t δ N B w) (h : ℕ) :
    PhaseBound t δ N B (w.take h) := by
  simpa using hw 0 h

theorem FactorBound.drop {B : ℝ} {w : List ℂ} (hw : FactorBound t δ N B w) (p : ℕ) :
    PhaseBound t δ N B (w.drop p) := by
  have := hw p (w.drop p).length
  rwa [List.take_of_length_le le_rfl] at this

theorem factorBound_of_length_le {B : ℝ} {w : List ℂ} (hw : ∀ z ∈ w, ‖z‖ ≤ 1)
    (hB : (w.length : ℝ) ≤ B) : FactorBound t δ N B w := by
  intro p h
  refine phaseBound_of_length_le (fun z hz => hw z (List.mem_of_mem_drop
    (List.mem_of_mem_take hz))) (le_trans ?_ hB)
  have : ((w.drop p).take h).length ≤ w.length := by
    rw [List.length_take, List.length_drop]; omega
  exact_mod_cast this

theorem factorBound_nil : FactorBound t δ N 0 [] := fun p h => by
  simpa using (phaseBound_nil : PhaseBound t δ N 0 [])

theorem FactorBound.flatten {B : ℝ} (ls : List (List ℂ)) (h : ∀ x ∈ ls, FactorBound t δ N B x) :
    FactorBound t δ N (ls.length * B) ls.flatten := by
  induction ls with
  | nil => simpa using (factorBound_nil : FactorBound t δ N 0 [])
  | cons x ls ih =>
    rw [List.flatten_cons]
    refine ((h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))).mono
      (le_of_eq ?_)
    simp only [List.length_cons]
    push_cast; ring

end FactorBound

namespace MorphicPresentation

variable {Q : MorphicPresentation}

/-! ### Prefixes of increasing lists, factors of ordered lists -/

theorem take_incList (v : List Q.Letter) (b n h : ℕ) : ∃ m ≤ n, ∃ X : List ℂ,
    (Q.incList v b n).take h = Q.incList v b m ++ X ∧
      (X = [] ∨ ∃ h', X = (Q.tileW (b + m) v).take h') := by
  induction n generalizing b h with
  | zero => exact ⟨0, le_rfl, [], by simp, Or.inl rfl⟩
  | succ n ih =>
    rw [incList_succ, List.take_append]
    by_cases hh : h ≤ (Q.tileW b v).length
    · refine ⟨0, by omega, (Q.tileW b v).take h, ?_, Or.inr ⟨h, by rw [Nat.add_zero]⟩⟩
      rw [Nat.sub_eq_zero_of_le hh, List.take_zero, List.append_nil, incList_zero,
        List.nil_append]
    · push Not at hh
      obtain ⟨m, hm, X, hX, hX'⟩ := ih (b + 1) (h - (Q.tileW b v).length)
      refine ⟨m + 1, by omega, X, ?_, ?_⟩
      · rw [List.take_of_length_le hh.le, hX, incList_succ, List.append_assoc]
      · rcases hX' with h0 | ⟨h', h1⟩
        · exact Or.inl h0
        · exact Or.inr ⟨h', by rw [h1, show b + 1 + m = b + (m + 1) by omega]⟩

theorem factorBound_incList {t δ N Bt Bo : ℝ} (hBt : 0 ≤ Bt) (hBo : 0 ≤ Bo) (v : List Q.Letter)
    (ht : ∀ i, FactorBound t δ N Bt (Q.tileW i v))
    (ho : ∀ b m, PhaseBound t δ N Bo (Q.incList v b m)) :
    ∀ n b, FactorBound t δ N (2 * Bt + Bo) (Q.incList v b n) := by
  intro n
  induction n with
  | zero =>
    intro b
    have h0 : (0 : ℝ) ≤ 2 * Bt + Bo := by positivity
    simpa using (factorBound_nil (t := t) (δ := δ) (N := N)).mono h0
  | succ n ih =>
    intro b p h
    rw [incList_succ, List.drop_append]
    by_cases hp : (Q.tileW b v).length ≤ p
    · rw [List.drop_eq_nil_of_le hp, List.nil_append]
      exact ih (b + 1) _ h
    · push Not at hp
      rw [Nat.sub_eq_zero_of_le hp.le, List.drop_zero, List.take_append]
      have hlen : ((Q.tileW b v).drop p).length = (Q.tileW b v).length - p := List.length_drop
      by_cases hh : h ≤ (Q.tileW b v).length - p
      · rw [hlen, Nat.sub_eq_zero_of_le hh, List.take_zero, List.append_nil]
        exact (ht b p h).mono (by linarith)
      · push Not at hh
        rw [List.take_of_length_le (by rw [hlen]; omega)]
        obtain ⟨m, -, X, hX, hX'⟩ := Q.take_incList v (b + 1) n
          (h - ((Q.tileW b v).drop p).length)
        rw [hX, ← List.append_assoc]
        have hX2 : PhaseBound t δ N Bt X := by
          rcases hX' with rfl | ⟨h', rfl⟩
          · exact (phaseBound_nil).mono hBt
          · exact (ht _).take h'
        exact ((((ht b).drop p).append (ho _ _)).append hX2).mono (by linarith)

theorem factorBound_decList {t δ N Bt Bo : ℝ} (hBt : 0 ≤ Bt) (hBo : 0 ≤ Bo) (v : List Q.Letter)
    (ht : ∀ i, FactorBound t δ N Bt (Q.tileW i v))
    (ho : ∀ b m, PhaseBound t δ N Bo (Q.decList v b m)) :
    ∀ n b, FactorBound t δ N (2 * Bt + Bo) (Q.decList v b n) := by
  intro n
  induction n with
  | zero =>
    intro b
    have h0 : (0 : ℝ) ≤ 2 * Bt + Bo := by positivity
    simpa using (factorBound_nil (t := t) (δ := δ) (N := N)).mono h0
  | succ n ih =>
    intro b p h
    rw [decList_succ, List.drop_append]
    by_cases hp : (Q.tileW (b + n) v).length ≤ p
    · rw [List.drop_eq_nil_of_le hp, List.nil_append]
      exact ih b _ h
    · push Not at hp
      rw [Nat.sub_eq_zero_of_le hp.le, List.drop_zero, List.take_append]
      have hlen : ((Q.tileW (b + n) v).drop p).length = (Q.tileW (b + n) v).length - p :=
        List.length_drop
      by_cases hh : h ≤ (Q.tileW (b + n) v).length - p
      · rw [hlen, Nat.sub_eq_zero_of_le hh, List.take_zero, List.append_nil]
        exact (ht _ p h).mono (by linarith)
      · push Not at hh
        rw [List.take_of_length_le (by rw [hlen]; omega)]
        obtain ⟨m, -, X, hX, hX'⟩ := Q.take_decList v b n
          (h - ((Q.tileW (b + n) v).drop p).length)
        rw [hX, ← List.append_assoc]
        have hX2 : PhaseBound t δ N Bt X := by
          rcases hX' with rfl | ⟨i, h', rfl⟩
          · exact (phaseBound_nil).mono hBt
          · exact (ht i).take h'
        exact ((((ht _).drop p).append (ho _ _)).append hX2).mono (by linarith)

/-! ### The shape of recurrent polynomial letters -/

theorem count_mul_le_sum (l : List Q.Letter) (a : Q.Letter) (f : Q.Letter → ℕ) :
    l.count a * f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.count_cons, List.map_cons, List.sum_cons]
    by_cases hx : x = a
    · subst hx; simp; nlinarith
    · simp [hx]; omega

theorem add_le_sum_of_ne {l : List Q.Letter} {x y : Q.Letter} (hxy : x ≠ y) (hx : x ∈ l)
    (hy : y ∈ l) (g : Q.Letter → ℕ) : g x + g y ≤ (l.map g).sum := by
  obtain ⟨s, u, rfl⟩ := List.append_of_mem hx
  rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  rcases List.mem_append.mp hy with hy | hy
  · have := List.le_sum_of_mem (List.mem_map.mpr ⟨y, hy, rfl⟩ : g y ∈ s.map g)
    omega
  · rcases List.mem_cons.mp hy with hy | hy
    · exact absurd hy.symm hxy
    · have := List.le_sum_of_mem (List.mem_map.mpr ⟨y, hy, rfl⟩ : g y ∈ u.map g)
      omega

/-- Doubling tile lengths are not polynomially bounded. -/
theorem not_poly_of_double (hne : Q.Nonerasing) {a : Q.Letter} {e : ℕ} (he : 1 ≤ e)
    (h : ∀ k, 2 * Q.tileLength k a ≤ Q.tileLength (k + e) a) : ¬ Q.IsPolyLetter a := by
  rintro ⟨C, d, hC⟩
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Q.tileLength (e * n) a := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, Nat.mul_zero]
      have := length_letterIter_le_tileLength hne 0 a
      have h1 : 0 < (Q.letterIter 0 a).length := by simp [letterIter]
      exact_mod_cast (show 1 ≤ Q.tileLength 0 a by omega)
    | succ n ih =>
      have := h (e * n)
      rw [show e * n + e = e * (n + 1) by ring] at this
      have : (2 : ℝ) * Q.tileLength (e * n) a ≤ Q.tileLength (e * (n + 1)) a := by
        exact_mod_cast this
      rw [pow_succ]; linarith
  have hC0 := IsPolyLetter.nonneg_const hC
  -- `(n+1)^d / 2^n → 0`
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)).comp
    (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => 2 * (((n + 1 : ℕ) : ℝ) ^ d / 2 ^ (n + 1))) atTop (𝓝 (2 * 0)) :=
    tendsto_const_nhds.mul h1
  rw [mul_zero] at h2
  set K : ℝ := C * ((e : ℝ) + 1) ^ d + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / K by positivity))).exists
  have e1 : 2 * (((n + 1 : ℕ) : ℝ) ^ d / 2 ^ (n + 1)) = ((n : ℝ) + 1) ^ d / 2 ^ n := by
    push_cast; rw [pow_succ]; field_simp
  rw [e1, div_lt_div_iff₀ (by positivity) hK0, one_mul] at hn
  have h3 := (hpow n).trans (hC (e * n))
  have h4 : ((e * n : ℕ) : ℝ) + 1 ≤ ((e : ℝ) + 1) * ((n : ℝ) + 1) := by
    push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  have h5 : C * (((e * n : ℕ) : ℝ) + 1) ^ d ≤ C * ((e : ℝ) + 1) ^ d * ((n : ℝ) + 1) ^ d := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 d) hC0
  have h6 : C * ((e : ℝ) + 1) ^ d * ((n : ℝ) + 1) ^ d ≤ K * ((n : ℝ) + 1) ^ d := by
    have : 0 ≤ ((n : ℝ) + 1) ^ d := by positivity
    nlinarith
  linarith

theorem letterIter_two (a : Q.Letter) : Q.letterIter 2 a = (Q.subst a).flatMap Q.subst := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, letterIter_succ', letterIter_one]

theorem tileLength_add_eq (k m : ℕ) (a : Q.Letter) :
    Q.tileLength (k + m) a = ((Q.letterIter m a).map (Q.tileLength k)).sum := by
  unfold tileLength
  rw [tile_add, List.length_flatMap]

/-- A polynomial letter occurs at most once in its own image. -/
theorem count_self_le_one (hne : Q.Nonerasing) {a : Q.Letter} (ha : Q.IsPolyLetter a) :
    (Q.subst a).count a ≤ 1 := by
  by_contra hc
  push Not at hc
  refine not_poly_of_double hne le_rfl (fun k => ?_) ha
  rw [tileLength_succ]
  exact (Nat.mul_le_mul_right _ hc).trans (count_mul_le_sum _ a _)

theorem mem_subst_of_mem_two (hcl : Q.OccurrenceClosed) {a x : Q.Letter}
    (h : x ∈ Q.letterIter 2 a) : x ∈ Q.subst a := by
  have e := hcl 2 a (by norm_num)
  unfold occurrences at e
  have : x ∈ (Q.letterIter 2 a).toFinset := List.mem_toFinset.mpr h
  rw [e, List.mem_toFinset, letterIter_one] at this
  exact this

/-- In a recurrent polynomial letter, no other child reaches the letter. -/
theorem not_mem_subst_child (hne : Q.Nonerasing) {a c : Q.Letter} (ha : Q.IsPolyLetter a)
    (haa : a ∈ Q.subst a) (hc : c ∈ Q.subst a) (hca : c ≠ a) : a ∉ Q.subst c := by
  intro hac
  refine not_poly_of_double hne (show 1 ≤ 2 by norm_num) (fun k => ?_) ha
  rw [tileLength_add_eq k 2, letterIter_two]
  refine le_trans ?_ (count_mul_le_sum _ a _)
  refine Nat.mul_le_mul_right _ ?_
  rw [List.count_flatMap]
  have := add_le_sum_of_ne hca.symm haa hc (fun y => (Q.subst y).count a)
  have h1 : 1 ≤ (Q.subst a).count a := List.count_pos_iff.mpr haa
  have h2 : 1 ≤ (Q.subst c).count a := List.count_pos_iff.mpr hac
  simp only [Function.comp_def] at this ⊢
  omega

/-- The letters reachable from `a` in zero or more steps (after a closing power). -/
def reach (Q : MorphicPresentation) (a : Q.Letter) : Finset Q.Letter :=
  insert a (Q.subst a).toFinset

theorem card_reach_lt (hcl : Q.OccurrenceClosed) {a c : Q.Letter} (hc : c ∈ Q.subst a)
    (hca : c ≠ a) (hac : a ∉ Q.subst c) : (Q.reach c).card < (Q.reach a).card := by
  classical
  have hsub : Q.reach c ⊆ (Q.subst a).toFinset.erase a := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_erase.mpr ⟨hca, List.mem_toFinset.mpr hc⟩
    · have hx' := List.mem_toFinset.mp hx
      refine Finset.mem_erase.mpr ⟨fun h => hac (h ▸ hx'), List.mem_toFinset.mpr ?_⟩
      refine mem_subst_of_mem_two hcl ?_
      rw [letterIter_two, List.mem_flatMap]
      exact ⟨c, hc, hx'⟩
  refine lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_lt_card ?_)
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨a, Finset.mem_insert_self _ _, by simp⟩
  exact (Finset.erase_subset _ _).trans (Finset.subset_insert _ _)

end MorphicPresentation

/-! ### The induction -/

open MorphicPresentation in
/-- Statement, proved. Paper, Appendix E, Proposition `d:polynomial-phase`, second clause,
from Lemma `d:ordered-lists` (`OrderedListPhase`), by induction over the reachable letters. -/
theorem polynomialFactorPhase_of (hO : OrderedListPhase) : PolynomialFactorPhase := by
  intro P hne hcl hob a0 ha0 δ hδ hδ1 N t hS
  have hNr : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hS.1
  have hmc0 : (0 : ℝ) ≤ P.maxCh := Nat.cast_nonneg _
  have hmo0 : (0 : ℝ) ≤ P.maxOut := Nat.cast_nonneg _
  -- the claim for every letter, by strong induction on `card (reach a)`
  have key : ∀ n, ∀ a : P.Letter, (P.reach a).card = n → P.IsPolyLetter a → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, ∀ k, FactorBound (t j) δ (N j) (ε * N j) (P.tile k a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a hn ha ε hε
    -- children that do not reach `a`
    have hch : ∀ c ∈ P.subst a, c ≠ a → a ∉ P.subst c → ∀ ε' : ℝ, 0 < ε' →
        ∀ᶠ j in atTop, ∀ k, FactorBound (t j) δ (N j) (ε' * N j) (P.tile k c) :=
      fun c hc hca hac ε' hε' =>
        ih _ (hn ▸ card_reach_lt hcl hc hca hac) c rfl (ha.of_mem hc) ε' hε'
    -- uniform over children
    have hall : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ j in atTop, ∀ c ∈ P.subst a, c ≠ a → a ∉ P.subst c →
        ∀ k, FactorBound (t j) δ (N j) (ε' * N j) (P.tile k c) := by
      intro ε' hε'
      have : ∀ c : P.Letter, ∀ᶠ j in atTop, c ∈ P.subst a → c ≠ a → a ∉ P.subst c →
          ∀ k, FactorBound (t j) δ (N j) (ε' * N j) (P.tile k c) := by
        intro c
        by_cases h : c ∈ P.subst a ∧ c ≠ a ∧ a ∉ P.subst c
        · exact (hch c h.1 h.2.1 h.2.2 ε' hε').mono fun j hj _ _ _ => hj
        · exact Eventually.of_forall fun j h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
      exact (eventually_all.mpr this).mono fun j hj c h1 h2 h3 => hj c h1 h2 h3
    by_cases haa : a ∈ P.subst a
    · -- recurrent: `σ(a) = v a w`
      obtain ⟨v, w, hs⟩ := List.append_of_mem haa
      have hcnt := count_self_le_one hne ha
      rw [hs, List.count_append, List.count_cons_self] at hcnt
      have hav : a ∉ v := fun h => by have := List.count_pos_iff.mpr h; omega
      have haw : a ∉ w := fun h => by have := List.count_pos_iff.mpr h; omega
      have hvw : ∀ c ∈ v ++ w, c ∈ P.subst a ∧ c ≠ a ∧ a ∉ P.subst c := by
        intro c hc
        have hc' : c ∈ P.subst a := by
          rw [hs]; rcases List.mem_append.mp hc with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
        have hca : c ≠ a := by
          rintro rfl; rcases List.mem_append.mp hc with h | h
          · exact hav h
          · exact haw h
        exact ⟨hc', hca, not_mem_subst_child hne ha haa hc' hca⟩
      have hvlen : (v.length : ℝ) ≤ P.maxCh ∧ (w.length : ℝ) ≤ P.maxCh := by
        have := length_split_le hs
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      have hvp : ∀ c ∈ v, P.IsPolyLetter c := fun c hc =>
        ha.of_mem (hvw c (List.mem_append_left _ hc)).1
      have hwp : ∀ c ∈ w, P.IsPolyLetter c := fun c hc =>
        ha.of_mem (hvw c (List.mem_append_right _ hc)).1
      set ε' : ℝ := ε / (8 * (P.maxCh + 1)) with hε'
      have hε'0 : 0 < ε' := by positivity
      filter_upwards [hall ε' hε'0,
        hO P hne hcl hob v hvp δ hδ hδ1 N t hS ε' ε' hε'0 hε'0,
        hO P hne hcl hob w hwp δ hδ hδ1 N t hS ε' ε' hε'0 hε'0,
        hNr.eventually_ge_atTop (2 * P.maxOut / ε + 1)] with j hj hOv hOw hNj
      intro k
      have hN0 : (0 : ℝ) ≤ N j := Nat.cast_nonneg _
      have hεN : 0 ≤ ε' * N j := by positivity
      have hεN1 : 0 ≤ ε' * (N j + 1) := by positivity
      -- complete words of the sides
      have htv : ∀ i, FactorBound (t j) δ (N j) (v.length * (ε' * N j)) (P.tileW i v) := by
        intro i
        unfold tileW
        rw [List.flatMap_def]
        have := FactorBound.flatten (t := t j) (δ := δ) (N := N j) (B := ε' * N j)
          (v.map (P.tile i)) (fun x hx => by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
            have h := hvw c (List.mem_append_left _ hc)
            exact hj c h.1 h.2.1 h.2.2 i)
        simpa using this
      have htw : ∀ i, FactorBound (t j) δ (N j) (w.length * (ε' * N j)) (P.tileW i w) := by
        intro i
        unfold tileW
        rw [List.flatMap_def]
        have := FactorBound.flatten (t := t j) (δ := δ) (N := N j) (B := ε' * N j)
          (w.map (P.tile i)) (fun x hx => by
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
            have h := hvw c (List.mem_append_right _ hc)
            exact hj c h.1 h.2.1 h.2.2 i)
        simpa using this
      have hov : ∀ b m, PhaseBound (t j) δ (N j) (ε' * N j + ε' * (N j + 1)) (P.decList v b m) :=
        fun b m => phaseBound_of_large (P.mem_decList_norm_le hob v b m) hδ.le hN0 hε'0.le
          hε'0.le (hOv b m).2
      have how : ∀ b m, PhaseBound (t j) δ (N j) (ε' * N j + ε' * (N j + 1)) (P.incList w b m) :=
        fun b m => phaseBound_of_large (P.mem_incList_norm_le hob w b m) hδ.le hN0 hε'0.le
          hε'0.le (hOw b m).1
      have hD := factorBound_decList (by positivity) (by positivity) v htv hov k 0
      have hW := factorBound_incList (by positivity) (by positivity) w htw how k 0
      have hT : FactorBound (t j) δ (N j) P.maxOut (P.tile 0 a) := by
        rw [tile_zero]
        exact factorBound_of_length_le (hob a) (by exact_mod_cast length_out_le_maxOut a)
      have htile : P.tile k a = P.decList v 0 k ++ P.tile 0 a ++ P.incList w 0 k := by
        have := tile_add_eq_ordered hs 0 k
        rwa [Nat.zero_add] at this
      rw [htile]
      refine ((hD.append hT).append hW).mono ?_
      -- arithmetic
      have h1 : (v.length : ℝ) * (ε' * N j) ≤ P.maxCh * (ε' * (N j + 1)) :=
        mul_le_mul hvlen.1 (by nlinarith) hεN hmc0
      have h2 : (w.length : ℝ) * (ε' * N j) ≤ P.maxCh * (ε' * (N j + 1)) :=
        mul_le_mul hvlen.2 (by nlinarith) hεN hmc0
      have h3 : ε' * N j ≤ ε' * (N j + 1) := by nlinarith
      have h4 : (8 * (P.maxCh + 1)) * (ε' * (N j + 1)) = ε * (N j + 1) := by
        rw [hε']; field_simp
      have h5 : P.maxOut ≤ ε / 2 * (N j - 1) := by
        have : 2 * P.maxOut / ε ≤ N j - 1 := by linarith
        rw [div_le_iff₀ hε] at this; linarith
      have h6 : 4 * (P.maxCh * (ε' * (N j + 1))) + 4 * (ε' * (N j + 1)) ≤ ε / 2 * (N j + 1) := by
        have : 4 * (P.maxCh * (ε' * (N j + 1))) + 4 * (ε' * (N j + 1)) =
            (8 * (P.maxCh + 1)) * (ε' * (N j + 1)) / 2 := by ring
        rw [this, h4]; linarith
      linarith
    · -- transient
      set ε' : ℝ := ε / (2 * (P.maxCh + 1)) with hε'
      have hε'0 : 0 < ε' := by positivity
      filter_upwards [hall ε' hε'0, hNr.eventually_ge_atTop (P.maxOut / ε)] with j hj hNj
      intro k
      have hN0 : (0 : ℝ) ≤ N j := Nat.cast_nonneg _
      rcases k with _ | k
      · rw [tile_zero]
        refine factorBound_of_length_le (hob a) ?_
        have : ((P.out a).length : ℝ) ≤ P.maxOut := by exact_mod_cast length_out_le_maxOut a
        rw [div_le_iff₀ hε] at hNj
        linarith
      · rw [tile_succ, List.flatMap_def]
        have hc : ∀ c ∈ P.subst a, c ≠ a ∧ a ∉ P.subst c := by
          intro c hc
          refine ⟨fun h => haa (h ▸ hc), fun hac => haa ?_⟩
          exact mem_subst_of_mem_two hcl (by rw [letterIter_two, List.mem_flatMap]; exact ⟨c, hc, hac⟩)
        have := FactorBound.flatten (t := t j) (δ := δ) (N := N j) (B := ε' * N j)
          ((P.subst a).map (P.tile k)) (fun x hx => by
            obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx
            exact hj c hc' (hc c hc').1 (hc c hc').2 k)
        refine this.mono ?_
        rw [List.length_map]
        have h1 : ((P.subst a).length : ℝ) ≤ P.maxCh := by
          exact_mod_cast length_subst_le_maxCh P a
        have hεN : 0 ≤ ε' * N j := by positivity
        have h2 : ((P.subst a).length : ℝ) * (ε' * N j) ≤ (P.maxCh + 1) * (ε' * N j) :=
          mul_le_mul_of_nonneg_right (by linarith) hεN
        have h3 : (P.maxCh + 1) * (ε' * N j) = ε / 2 * N j := by
          rw [hε']; field_simp
        have : 0 ≤ ε * N j := by positivity
        linarith
  exact fun ε hε => (key _ a0 rfl ha0 ε hε).mono fun j hj k p h => hj k p h

end

end GelfondSarnak.Morphic
