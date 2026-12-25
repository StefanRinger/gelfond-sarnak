import GelfondSarnak.Morphic.ProfileCore
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Profiles of exponential letters

Paper, Appendix E, subsection "Growth types and limiting profiles of complete words": "For an
exponential letter, decompose at depth `j−r` with fixed `r`. Every piece's relative length and
relative sum has a limit. Only pieces of the same growth type can have nonzero limiting
proportion, and their maximum is at most `C_a λ_a^{-r}` … Let `r → ∞` to obtain a Cauchy limit."

Here: the distribution functions `G_n(x)` of `U_n(b)` form a Cauchy sequence at every `x`
outside a countable set (at such `x` the complete pieces below `x` stabilize), hence everywhere
by the uniform Lipschitz bound.
-/

set_option autoImplicit false

namespace GelfondSarnak.Morphic

noncomputable section

open Filter Topology Finset

/-! ### Complete initial pieces of a concatenation -/

/-- The sum of the complete initial pieces of `vs` that end at or before `X`. -/
def prefixSum : List (List ℂ) → ℝ → ℂ
  | [], _ => 0
  | V :: vs, X => if (V.length : ℝ) ≤ X then V.sum + prefixSum vs (X - V.length) else 0

theorem sum_range_getD_eq_sum (V : List ℂ) : ∑ r ∈ range V.length, V.getD r 0 = V.sum := by
  induction V with
  | nil => simp
  | cons z V ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

theorem sum_range_getD_append (V W : List ℂ) (k : ℕ) :
    ∑ r ∈ range (V.length + k), (V ++ W).getD r 0 = V.sum + ∑ r ∈ range k, W.getD r 0 := by
  rw [Finset.sum_range_add, ← sum_range_getD_eq_sum V]
  congr 1
  · exact Finset.sum_congr rfl fun r hr =>
      List.getD_append _ _ _ _ (Finset.mem_range.mp hr)
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The partial sum below `X` differs from the complete initial pieces by at most the longest
piece. -/
theorem norm_sum_flatten_sub_prefixSum (vs : List (List ℂ)) (hvs : ∀ V ∈ vs, ∀ z ∈ V, ‖z‖ ≤ 1)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ V ∈ vs, (V.length : ℝ) ≤ M) (X : ℝ) :
    ‖∑ r ∈ range ⌊X⌋₊, vs.flatten.getD r 0 - prefixSum vs X‖ ≤ M := by
  induction vs generalizing X with
  | nil => simp [prefixSum, hM0]
  | cons V vs ih =>
    have hV := hM V List.mem_cons_self
    have hvV : ∀ z ∈ V, ‖z‖ ≤ 1 := hvs V List.mem_cons_self
    rw [List.flatten_cons, prefixSum]
    split_ifs with hX
    · have hX0 : (0 : ℝ) ≤ X := le_trans (Nat.cast_nonneg _) hX
      have hfl : ⌊X⌋₊ = V.length + ⌊X - V.length⌋₊ := by
        have h1 : (V.length : ℝ) ≤ X := hX
        have := Nat.floor_sub_natCast X V.length
        have h2 : V.length ≤ ⌊X⌋₊ := Nat.le_floor h1
        omega
      rw [hfl, sum_range_getD_append, add_sub_add_left_eq_sub]
      exact ih (fun W hW => hvs W (List.mem_cons_of_mem V hW))
        (fun W hW => hM W (List.mem_cons_of_mem V hW)) _
    · push Not at hX
      rw [sub_zero]
      have hlt : ⌊X⌋₊ ≤ V.length := by
        rcases le_or_gt X 0 with h | h
        · rw [Nat.floor_eq_zero.mpr (by linarith)]; exact Nat.zero_le _
        · exact_mod_cast (Nat.floor_le h.le).trans hX.le
      have hsum : ∑ r ∈ range ⌊X⌋₊, (V ++ vs.flatten).getD r 0 =
          ∑ r ∈ range ⌊X⌋₊, V.getD r 0 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have : r < V.length := lt_of_lt_of_le (Finset.mem_range.mp hr) hlt
        exact List.getD_append _ _ _ _ this
      rw [hsum]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun r _ => norm_getD_le hvV r).trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact le_trans (by exact_mod_cast hlt) hV

/-! ### Limits of the complete initial pieces -/

/-- Limit form of `prefixSum` for pieces of limiting relative lengths `θ` and sums `σ`. -/
def prefixLim : List (ℝ × ℂ) → ℝ → ℂ
  | [], _ => 0
  | p :: ps, x => if p.1 < x then p.2 + prefixLim ps (x - p.1) else 0

/-- The finitely many partial sums of the relative lengths. -/
def excSet : List (ℝ × ℂ) → Set ℝ
  | [] => ∅
  | p :: ps => {p.1} ∪ (fun z => p.1 + z) '' excSet ps

theorem excSet_finite (ps : List (ℝ × ℂ)) : (excSet ps).Finite := by
  induction ps with
  | nil => simp [excSet]
  | cons p ps ih => exact (Set.finite_singleton _).union (ih.image _)

/-- Away from the partial sums of the limiting relative lengths, the complete initial pieces
converge. -/
theorem tendsto_prefixSum {ι : Type} (cs : List ι) (word : ℕ → ι → List ℂ) (l : ℕ → ℝ)
    (hl : ∀ n, 0 < l n) (θ : ι → ℝ) (σ : ι → ℂ)
    (hθ : ∀ c ∈ cs, Tendsto (fun n => ((word n c).length : ℝ) / l n) atTop (𝓝 (θ c)))
    (hσ : ∀ c ∈ cs, Tendsto (fun n => (word n c).sum / l n) atTop (𝓝 (σ c)))
    (X : ℕ → ℝ) (x : ℝ) (hX : Tendsto (fun n => X n / l n) atTop (𝓝 x))
    (hx : x ∉ excSet (cs.map fun c => (θ c, σ c))) :
    Tendsto (fun n => prefixSum (cs.map (word n)) (X n) / l n) atTop
      (𝓝 (prefixLim (cs.map fun c => (θ c, σ c)) x)) := by
  induction cs generalizing X x with
  | nil => simp [prefixSum, prefixLim]
  | cons c cs ih =>
    simp only [List.map_cons, excSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_image,
      not_or] at hx
    obtain ⟨hxc, hxs⟩ := hx
    have hθc := hθ c List.mem_cons_self
    rcases lt_or_gt_of_ne (Ne.symm hxc) with hlt | hgt
    · -- the first piece fits eventually
      have hev : ∀ᶠ n in atTop, ((word n c).length : ℝ) ≤ X n := by
        have h := (hX.sub hθc).eventually (lt_mem_nhds (show (0 : ℝ) < x - θ c by linarith))
        filter_upwards [h] with n hn
        have := hl n
        rw [← sub_div, lt_div_iff₀ this, zero_mul] at hn
        linarith
      have hX' : Tendsto (fun n => (X n - (word n c).length) / l n) atTop (𝓝 (x - θ c)) := by
        refine (hX.sub hθc).congr fun n => ?_
        rw [sub_div]
      have hrest := ih (fun d hd => hθ d (List.mem_cons_of_mem c hd))
        (fun d hd => hσ d (List.mem_cons_of_mem c hd)) _ _ hX'
        (fun h => hxs ⟨x - θ c, h, by ring⟩)
      have hsum := (hσ c List.mem_cons_self).add hrest
      simp only [List.map_cons, prefixLim, hlt, ↓reduceIte]
      refine hsum.congr' ?_
      filter_upwards [hev] with n hn
      simp only [prefixSum, hn, ↓reduceIte]
      rw [add_div]
    · -- the first piece does not fit eventually
      have hev : ∀ᶠ n in atTop, X n < ((word n c).length : ℝ) := by
        have h := (hθc.sub hX).eventually (lt_mem_nhds (show (0 : ℝ) < θ c - x by linarith))
        filter_upwards [h] with n hn
        have := hl n
        rw [← sub_div, lt_div_iff₀ this, zero_mul] at hn
        linarith
      simp only [List.map_cons, prefixLim, not_lt.mpr hgt.le, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      simp only [prefixSum, not_le.mpr hn, ↓reduceIte, zero_div]

/-! ### Growth facts along descendants -/

theorem GrowthLim.shift_n {f : ℕ → ℝ} {d : ℕ} {lam c : ℝ} (hf : GrowthLim f d lam c)
    (hlam : 0 < lam) (r : ℕ) : GrowthLim (fun j => f (j + r)) d lam (c * lam ^ r) := by
  induction r with
  | zero => simpa using hf
  | succ r ih =>
    have h := GrowthLim.shift (f := fun j => f (j + r)) ih hlam
    rw [mul_assoc, ← pow_succ] at h
    exact h.congr fun j => by rw [show j + 1 + r = j + (r + 1) by ring]

/-- A sequence with a growth limit at `λ`, `d` and a positive limit tends to infinity when
`λ > 1`. -/
theorem GrowthLim.tendsto_atTop {f : ℕ → ℝ} {d : ℕ} {lam c : ℝ} (hf : GrowthLim f d lam c)
    (hlam : 1 < lam) (hc : 0 < c) : Tendsto f atTop atTop := by
  have hden : Tendsto (fun j : ℕ => (j : ℝ) ^ d * lam ^ j) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt hlam)
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have := one_le_pow₀ (n := d) hj'
    have : (0 : ℝ) ≤ lam ^ j := by positivity
    nlinarith
  have h := Tendsto.pos_mul_atTop hc hf hden
  refine h.congr' ?_
  filter_upwards [hden.eventually_gt_atTop 0] with j hj
  exact div_mul_cancel₀ _ hj.ne'

namespace MorphicPresentation

variable {Q : MorphicPresentation}

theorem tileLength_le_of_mem_letterIter {r n : ℕ} {b c : Q.Letter} (hc : c ∈ Q.letterIter r b) :
    Q.tileLength n c ≤ Q.tileLength (n + r) b := by
  rw [tileLength, tileLength, tile_add, List.length_flatMap]
  exact List.le_sum_of_mem (M := ℕ) (List.mem_map.mpr ⟨c, hc, rfl⟩)

theorem isPolyLetter_of_growthLim_one {b : Q.Letter} {d : ℕ} {κ : ℝ}
    (h : GrowthLim (fun j => (Q.tileLength j b : ℝ)) d 1 κ) : Q.IsPolyLetter b := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((h.eventually (gt_mem_nhds (lt_add_one κ))).and
    (eventually_ge_atTop 1))
  set M : ℝ := ∑ i ∈ range J, (Q.tileLength i b : ℝ) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨|κ| + 1 + M, d, fun k => ?_⟩
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  rcases lt_or_ge k J with hk | hk
  · have : (Q.tileLength k b : ℝ) ≤ M :=
      Finset.single_le_sum (f := fun i => (Q.tileLength i b : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.mpr hk)
    have : M ≤ M * ((k : ℝ) + 1) ^ d := le_mul_of_one_le_right hM0 hk1
    have : 0 ≤ (|κ| + 1) * ((k : ℝ) + 1) ^ d := by positivity
    nlinarith
  · obtain ⟨h1, h2⟩ := hJ k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast h2
    have hpos : (0 : ℝ) < (k : ℝ) ^ d * 1 ^ k := by positivity
    rw [div_lt_iff₀ hpos, one_pow, mul_one] at h1
    have h3 : (k : ℝ) ^ d ≤ ((k : ℝ) + 1) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
    have h4 : κ + 1 ≤ |κ| + 1 := by linarith [le_abs_self κ]
    have h5 : (0 : ℝ) ≤ (k : ℝ) ^ d := by positivity
    have : (κ + 1) * (k : ℝ) ^ d ≤ (|κ| + 1) * ((k : ℝ) + 1) ^ d := by
      have : (κ + 1) * (k : ℝ) ^ d ≤ (|κ| + 1) * (k : ℝ) ^ d := mul_le_mul_of_nonneg_right h4 h5
      have : (|κ| + 1) * (k : ℝ) ^ d ≤ (|κ| + 1) * ((k : ℝ) + 1) ^ d :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    have : 0 ≤ M * ((k : ℝ) + 1) ^ d := by positivity
    nlinarith

/-- A descendant at depth `r` has a growth limit, possibly zero, at the type of its ancestor. -/
theorem exists_descendant_const (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) {b : Q.Letter} {lam κ : ℝ} {d : ℕ} (hlam : 0 < lam)
    (hgb : GrowthLim (fun j => (Q.tileLength j b : ℝ)) d lam κ) {c : Q.Letter} {r : ℕ}
    (hc : c ∈ Q.letterIter r b) :
    ∃ κ' : ℝ, 0 ≤ κ' ∧ GrowthLim (fun j => (Q.tileLength j c : ℝ)) d lam κ' := by
  obtain ⟨lc, hlc, dc, κc, hκc, hgc⟩ := exists_growthLim hPF hne hcl c
  have hbr := hgb.shift_n hlam r
  have hle : ∀ j, (Q.tileLength j c : ℝ) ≤ Q.tileLength (j + r) b := fun j => by
    exact_mod_cast tileLength_le_of_mem_letterIter hc
  have hlow : (lc < lam ∨ (lc = lam ∧ dc < d)) ∨ (lc = lam ∧ dc = d) ∨
      (lam < lc ∨ (lam = lc ∧ d < dc)) := by
    rcases lt_trichotomy lc lam with h | rfl | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy dc d with h' | rfl | h'
      · exact Or.inl (Or.inr ⟨rfl, h'⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h'⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  rcases hlow with h | ⟨rfl, rfl⟩ | h
  · exact ⟨0, le_rfl, hgc.lower hlc h⟩
  · exact ⟨κc, hκc.le, hgc⟩
  · exfalso
    have h0 := hbr.lower (d' := dc) hlam h
    have : κc ≤ 0 := le_of_tendsto_of_tendsto' hgc h0 fun j =>
      div_le_div_of_nonneg_right (hle j) (by positivity)
    linarith

/-- Paper, Appendix E, profiles of exponential letters: the distribution functions of the
complete words `U_n(b)` of an exponential letter converge pointwise. -/
theorem exists_expProfile (hPF : MorphicInputs.PerronPositive) (hne : Q.Nonerasing)
    (hcl : Q.OccurrenceClosed) (hob : Q.OneBounded) (b : Q.Letter) (hb : ¬ Q.IsPolyLetter b) :
    ∃ G : ℝ → ℂ, ∀ x, Tendsto (fun n => partialMean (Q.tile n b) x) atTop (𝓝 (G x)) := by
  classical
  obtain ⟨lam, hlam, d, κ, hκ, hgb⟩ := exists_growthLim hPF hne hcl b
  have hlam1 : 1 < lam := by
    have h1 : 1 ≤ lam := hgb.one_le_lam hlam fun j => by
      exact_mod_cast one_le_tileLength hne j b
    rcases h1.lt_or_eq with h | h
    · exact h
    · subst h
      exact absurd (isPolyLetter_of_growthLim_one hgb) hb
  have hLpos : ∀ n c, (0 : ℝ) < Q.tileLength n c := fun n c => by
    have := one_le_tileLength hne n c
    exact_mod_cast (show 0 < Q.tileLength n c by omega)
  -- descendant constants
  have hdesc : ∀ c : Q.Letter, ∃ κ' : ℝ, 0 ≤ κ' ∧
      ((∃ r, c ∈ Q.letterIter r b) → GrowthLim (fun j => (Q.tileLength j c : ℝ)) d lam κ') := by
    intro c
    by_cases h : ∃ r, c ∈ Q.letterIter r b
    · obtain ⟨r, hr⟩ := h
      obtain ⟨κ', h0, hg⟩ := exists_descendant_const hPF hne hcl hlam hgb hr
      exact ⟨κ', h0, fun _ => hg⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose κ' hκ'0 hκ' using hdesc
  obtain ⟨mn, hmn⟩ : ∃ mn : Q.Letter → ℂ, ∀ c, Tendsto (fun j => Q.tileTotal j c /
      (Q.tileLength j c : ℂ)) atTop (𝓝 (mn c)) := by
    choose mn hmn using fun c => exists_mean hPF hne hcl hob c
    exact ⟨mn, hmn⟩
  set K' : ℝ := ∑ c, κ' c with hK'
  have hK'le : ∀ c, κ' c ≤ K' := fun c =>
    Finset.single_le_sum (f := κ') (fun c _ => hκ'0 c) (Finset.mem_univ c)
  set θ : ℕ → Q.Letter → ℝ := fun r c => κ' c / (κ * lam ^ r) with hθdef
  set σ : ℕ → Q.Letter → ℂ := fun r c => mn c * θ r c with hσdef
  -- the ratio limits at depth `r`
  have hratio : ∀ r c, c ∈ Q.letterIter r b → Tendsto (fun m => (Q.tileLength m c : ℝ) /
      Q.tileLength (m + r) b) atTop (𝓝 (θ r c)) := by
    intro r c hc
    have h1 := hκ' c ⟨r, hc⟩
    have h2 := hgb.shift_n hlam r
    have h := Filter.Tendsto.div h1 h2 (by positivity)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have := hLpos (m + r) b
    have := hLpos m c
    simp only [Pi.div_apply]
    field_simp
  have hsumlim : ∀ r c, c ∈ Q.letterIter r b → Tendsto (fun m => (Q.tile m c).sum /
      ((Q.tileLength (m + r) b : ℝ) : ℂ)) atTop (𝓝 (σ r c)) := by
    intro r c hc
    have h1 := (hmn c).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hratio r c hc))
    refine h1.congr fun m => ?_
    have h3 : ((Q.tileLength m c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hLpos m c).ne'
    have h4 : ((Q.tileLength (m + r) b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hLpos (m + r) b).ne'
    simp only [Function.comp_apply, tileTotal]
    push_cast at h3 h4 ⊢
    field_simp
  -- the exceptional set
  set E : Set ℝ := ⋃ r, excSet ((Q.letterIter r b).map fun c => (θ r c, σ r c)) with hE
  have hEc : E.Countable := Set.countable_iUnion fun r => (excSet_finite _).countable
  have hwords : ∀ n, ∀ z ∈ Q.tile n b, ‖z‖ ≤ 1 := fun n => mem_tile_norm_le Q hob n b
  have hne' : ∀ n, Q.tile n b ≠ [] := fun n => by
    intro h
    have := hLpos n b
    simp [tileLength, h] at this
  have hlen : Tendsto (fun n => ((Q.tile n b).length : ℝ)) atTop atTop :=
    hgb.tendsto_atTop hlam1 hκ
  -- Cauchy outside the exceptional set
  have hcauchy : ∀ x ∉ E, CauchySeq (fun n => partialMean (Q.tile n b) x) := by
    intro x hx
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨r, hr⟩ : ∃ r : ℕ, K' / (κ * lam ^ r) < ε / 8 := by
      have h : Tendsto (fun r : ℕ => K' / κ * (lam ^ r)⁻¹) atTop (𝓝 (K' / κ * 0)) :=
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hlam1)).const_mul _
      rw [mul_zero] at h
      obtain ⟨r, hr⟩ := (h.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))).exists
      refine ⟨r, ?_⟩
      have hl0 : (0 : ℝ) < lam ^ r := by positivity
      rw [show K' / (κ * lam ^ r) = K' / κ * (lam ^ r)⁻¹ by field_simp]
      exact hr
    have hxr : x ∉ excSet ((Q.letterIter r b).map fun c => (θ r c, σ r c)) := fun h =>
      hx (Set.mem_iUnion.mpr ⟨r, h⟩)
    have hpre := tendsto_prefixSum (Q.letterIter r b) (fun m c => Q.tile m c)
      (fun m => (Q.tileLength (m + r) b : ℝ)) (fun m => hLpos _ _) (θ r) (σ r)
      (fun c hc => hratio r c hc) (fun c hc => hsumlim r c hc)
      (fun m => x * Q.tileLength (m + r) b) x
      (tendsto_const_nhds.congr fun m => by have := hLpos (m + r) b; field_simp) hxr
    set T := prefixLim ((Q.letterIter r b).map fun c => (θ r c, σ r c)) x
    -- the pieces are short
    have hshort : ∀ᶠ m in atTop, ∀ c ∈ (Q.letterIter r b).toFinset,
        (Q.tileLength m c : ℝ) / Q.tileLength (m + r) b < ε / 4 := by
      rw [Filter.eventually_all_finset]
      intro c hc
      have hc' := List.mem_toFinset.mp hc
      have hθc : θ r c < ε / 4 := by
        have : θ r c ≤ K' / (κ * lam ^ r) :=
          div_le_div_of_nonneg_right (hK'le c) (by positivity)
        linarith
      exact (hratio r c hc').eventually (gt_mem_nhds hθc)
    have happrox : ∀ᶠ m in atTop, ‖partialMean (Q.tile (m + r) b) x - T‖ < ε / 2 := by
      filter_upwards [hshort, hpre.eventually (Metric.ball_mem_nhds T
        (show (0 : ℝ) < ε / 4 by positivity))] with m hm1 hm2
      rw [dist_eq_norm] at hm2
      set l : ℝ := (Q.tileLength (m + r) b : ℝ) with hl
      have hl0 : 0 < l := hLpos _ _
      have hW : Q.tile (m + r) b = ((Q.letterIter r b).map fun c => Q.tile m c).flatten := by
        rw [tile_add, List.flatMap_def]
      have hlen' : ((Q.tile (m + r) b).length : ℝ) = l := rfl
      have hbound := norm_sum_flatten_sub_prefixSum ((Q.letterIter r b).map fun c => Q.tile m c)
        (fun V hV z hz => by
          obtain ⟨c, -, rfl⟩ := List.mem_map.mp hV
          exact mem_tile_norm_le Q hob m c z hz)
        (show (0 : ℝ) ≤ ε / 4 * l by positivity)
        (fun V hV => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hV
          have := hm1 c (List.mem_toFinset.mpr hc)
          rw [div_lt_iff₀ hl0] at this
          exact this.le)
        (x * l)
      have e1 : partialMean (Q.tile (m + r) b) x =
          (∑ i ∈ range ⌊x * l⌋₊, ((Q.letterIter r b).map fun c => Q.tile m c).flatten.getD i 0) /
            (l : ℂ) := by
        unfold partialMean
        rw [← hW, ← hlen', Complex.ofReal_natCast]
      rw [e1]
      calc ‖(∑ i ∈ range ⌊x * l⌋₊, ((Q.letterIter r b).map fun c => Q.tile m c).flatten.getD i 0) /
            (l : ℂ) - T‖
          ≤ ‖(∑ i ∈ range ⌊x * l⌋₊, ((Q.letterIter r b).map fun c => Q.tile m c).flatten.getD i 0) /
              (l : ℂ) - prefixSum ((Q.letterIter r b).map fun c => Q.tile m c) (x * l) / (l : ℂ)‖ +
            ‖prefixSum ((Q.letterIter r b).map fun c => Q.tile m c) (x * l) / (l : ℂ) - T‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 4 + ε / 4 := by
            refine add_lt_add_of_le_of_lt ?_ hm2
            rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0,
              div_le_iff₀ hl0]
            exact hbound
        _ = ε / 2 := by ring
    obtain ⟨M, hM⟩ := eventually_atTop.mp happrox
    refine ⟨M + r, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + r := ⟨n - r, by omega⟩
    have h1 := hM m (by omega)
    have h2 := hM M le_rfl
    rw [dist_eq_norm]
    calc ‖partialMean (Q.tile (m + r) b) x - partialMean (Q.tile (M + r) b) x‖
        ≤ ‖partialMean (Q.tile (m + r) b) x - T‖ + ‖partialMean (Q.tile (M + r) b) x - T‖ := by
          rw [← norm_neg (partialMean (Q.tile (M + r) b) x - T)]
          refine (norm_sub_le_norm_sub_add_norm_sub _ T _).trans (le_of_eq ?_)
          rw [neg_sub]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := by ring
  -- everywhere, by density
  have hdense : Dense Eᶜ := Set.Countable.dense_compl ℝ hEc
  have hinv : Tendsto (fun n => 1 / ((Q.tile n b).length : ℝ)) atTop (𝓝 0) :=
    (hlen.inv_tendsto_atTop).congr fun n => (one_div _).symm
  have hcauchy' : ∀ x, CauchySeq (fun n => partialMean (Q.tile n b) x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨x', hx'⟩ := Metric.dense_iff.mp hdense x (ε / 8) (by positivity)
    obtain ⟨hxx', hx'E⟩ := hx'
    rw [Metric.mem_ball, Real.dist_eq] at hxx'
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp (hcauchy x' hx'E) (ε / 4) (by positivity)
    obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hinv.eventually (gt_mem_nhds
      (show (0 : ℝ) < ε / 8 by positivity)))
    refine ⟨max N1 N2, fun m hm n hn => ?_⟩
    have a1 := norm_partialMean_sub_le (hwords m) (hne' m) x x'
    have a2 := norm_partialMean_sub_le (hwords n) (hne' n) x x'
    have a3 := hN1 m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have b1 := hN2 m (le_of_max_le_right hm)
    have b2 := hN2 n (le_of_max_le_right hn)
    rw [dist_eq_norm] at a3 ⊢
    rw [abs_sub_comm] at hxx'
    have : ‖partialMean (Q.tile m b) x - partialMean (Q.tile n b) x‖ ≤
        ‖partialMean (Q.tile m b) x - partialMean (Q.tile m b) x'‖ +
        ‖partialMean (Q.tile m b) x' - partialMean (Q.tile n b) x'‖ +
        ‖partialMean (Q.tile n b) x - partialMean (Q.tile n b) x'‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (partialMean (Q.tile m b) x)
        (partialMean (Q.tile m b) x') (partialMean (Q.tile n b) x)
      have h' := norm_sub_le_norm_sub_add_norm_sub (partialMean (Q.tile m b) x')
        (partialMean (Q.tile n b) x') (partialMean (Q.tile n b) x)
      rw [norm_sub_rev (partialMean (Q.tile n b) x')] at h'
      linarith
    linarith
  choose G hG using fun x => cauchySeq_tendsto_of_complete (hcauchy' x)
  exact ⟨G, hG⟩

end MorphicPresentation

end

end GelfondSarnak.Morphic
