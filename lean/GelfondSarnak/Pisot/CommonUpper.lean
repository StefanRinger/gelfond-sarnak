import GelfondSarnak.Pisot.DigitTableHeads

/-!
# The common-upper-word event (Appendix E, before `d:low-boundary`)

Paper, Appendix E, paragraph "We also use the common-upper-word event": at the cut
`L = A₃w + ⌊w/3⌋` all fixed increments `u + I_j` of the base input `u = an + b` have the same
greedy digits as `u` at every place `≥ L`, except on a proportion `O(β^{−L}) + o(1)` of `n`,
uniformly in the shift `b`.

The proof here is direct (it gives the bound `O(β^{−L})` for every cut, without the
marker Lemma `c:marker-failure`):

* greedy digit prefixes are monotone in the input, and strictly so when a digit differs
  (`pre_mono`, the lexicographic order of greedy expansions);
* two distinct values of digit strings with digits `≤ ⌊β⌋` differ by at least a constant
  `δ > 0` (`exists_spacing`: their difference is an algebraic integer of `ℚ(β)` with bounded
  conjugates, and there are finitely many with real value in `[−1, 1]`);
* if the digits of `u + I_j` above `L` differ from those of `u`, the upper value of the inputs
  jumps between `u` and `u + max I`; jumps are `δ β^L`-separated, so on `[b, b + aN]` there are
  at most `aN/(δβ^L) + O(1)` of them, each met by at most `max I + 1` values of `n`
  (`commonUpperWord_holds`).
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open GelfondSarnak.Automata Filter

noncomputable section

variable {β : ℝ}

/-! ### Greedy digit prefixes -/

/-- The `j`-th greedy digit `⌊β T^j t⌋` of `t ∈ [0, 1)`. -/
def dg (β t : ℝ) (j : ℕ) : ℕ := ⌊β * (betaMap β)^[j] t⌋₊

/-- The value of the first `m` greedy digits of `t`, read high first. -/
def pre (β : ℝ) (m : ℕ) (t : ℝ) : ℝ := hornerR β ((List.range m).map (dg β t))

theorem hornerR_cons (β : ℝ) (d : ℕ) (l : List ℕ) :
    hornerR β (d :: l) = d * β ^ l.length + hornerR β l := by
  induction l using List.reverseRecOn with
  | nil => simp [hornerR]
  | append_singleton l e ih =>
    rw [← List.cons_append, hornerR_append, ih, hornerR_append, List.length_append,
      List.length_singleton, pow_succ]
    ring

theorem hornerR_nonneg (hβ : 0 ≤ β) (l : List ℕ) : 0 ≤ hornerR β l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l e ih =>
    rw [hornerR_append]
    positivity

theorem dg_succ (β t : ℝ) (j : ℕ) : dg β t (j + 1) = dg β (betaMap β t) j := by
  unfold dg
  rw [Function.iterate_succ_apply]

theorem pre_zero (β t : ℝ) : pre β 0 t = 0 := rfl

theorem pre_succ (β t : ℝ) (m : ℕ) :
    pre β (m + 1) t = dg β t 0 * β ^ m + pre β m (betaMap β t) := by
  unfold pre
  rw [List.range_succ_eq_map, List.map_cons, hornerR_cons, List.length_map, List.length_map,
    List.length_range, List.map_map]
  rfl

theorem pre_add_iterate (hβ : 0 ≤ β) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (m : ℕ) :
    pre β m t + (betaMap β)^[m] t = β ^ m * t :=
  (pow_mul_eq_horner_add hβ ht0 ht1 m).symm

theorem pre_le (hβ : 0 ≤ β) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (m : ℕ) :
    pre β m t ≤ β ^ m * t ∧ β ^ m * t - 1 < pre β m t := by
  have h := pre_add_iterate hβ ht0 ht1 m
  have hT := iterate_betaMap_mem (β := β) ht0 ht1 m
  constructor <;> linarith [hT.1, hT.2]

theorem dg_le (hβ : 0 ≤ β) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (j : ℕ) : dg β t j ≤ ⌊β⌋₊ := by
  have hT := iterate_betaMap_mem (β := β) ht0 ht1 j
  apply Nat.floor_le_floor
  nlinarith [hT.1, hT.2]

/-- Lexicographic order of greedy expansions: digit prefixes are monotone in the input, and
strictly so when a digit differs. -/
theorem pre_mono (hβ : 1 < β) : ∀ (m : ℕ) (t s : ℝ), 0 ≤ t → t ≤ s → s < 1 →
    pre β m t ≤ pre β m s ∧ ((∃ j < m, dg β t j ≠ dg β s j) → pre β m t < pre β m s) := by
  have hβ0 : 0 ≤ β := by linarith
  intro m
  induction m with
  | zero =>
    intro t s _ _ _
    exact ⟨le_rfl, fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)⟩
  | succ m ih =>
    intro t s ht hts hs1
    have hs0 : 0 ≤ s := le_trans ht hts
    have ht1 : t < 1 := lt_of_le_of_lt hts hs1
    have hD : dg β t 0 ≤ dg β s 0 := by
      unfold dg
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left hts hβ0)
    have hTt := mul_eq_floor_add_betaMap hβ0 ht
    have hTs := mul_eq_floor_add_betaMap hβ0 hs0
    have hdt : dg β t 0 = ⌊β * t⌋₊ := rfl
    have hds : dg β s 0 = ⌊β * s⌋₊ := rfl
    rw [pre_succ, pre_succ]
    rcases hD.lt_or_eq with hlt | heq
    · have hTt0 := betaMap_nonneg β t
      have hTt1 := betaMap_lt_one β t
      have h1 := (pre_le hβ0 hTt0 hTt1 m).1
      have h3 : 0 ≤ pre β m (betaMap β s) := hornerR_nonneg hβ0 _
      have h4 : (dg β t 0 : ℝ) + 1 ≤ dg β s 0 := by exact_mod_cast hlt
      have hpm : 0 < β ^ m := pow_pos (by linarith) m
      have h5 : β ^ m * betaMap β t < β ^ m := by
        have := mul_lt_mul_of_pos_left hTt1 hpm
        linarith
      have h6 : ((dg β t 0 : ℝ) + 1) * β ^ m ≤ dg β s 0 * β ^ m :=
        mul_le_mul_of_nonneg_right h4 hpm.le
      have key : (dg β t 0 : ℝ) * β ^ m + pre β m (betaMap β t) <
          dg β s 0 * β ^ m + pre β m (betaMap β s) := by
        linarith only [h1, h3, h5, h6]
      exact ⟨key.le, fun _ => key⟩
    · have hT : betaMap β t ≤ betaMap β s := by
        have hbb : β * t ≤ β * s := mul_le_mul_of_nonneg_left hts hβ0
        have hfl : (⌊β * t⌋₊ : ℝ) = ⌊β * s⌋₊ := by
          rw [← hdt, ← hds, heq]
        linarith
      obtain ⟨ih1, ih2⟩ := ih (betaMap β t) (betaMap β s) (betaMap_nonneg β t) hT
        (betaMap_lt_one β s)
      refine ⟨by rw [heq]; linarith, fun ⟨j, hj, hne⟩ => ?_⟩
      cases j with
      | zero => exact absurd heq hne
      | succ j =>
        rw [dg_succ, dg_succ] at hne
        have := ih2 ⟨j, by omega, hne⟩
        rw [heq]
        linarith

/-! ### Pisot spacing of digit values -/

theorem isIntegral_hornerK [Fact (IsIntegral ℤ β)] (l : List ℕ) :
    IsIntegral ℤ (hornerK β l) := by
  induction l using List.reverseRecOn with
  | nil => exact isIntegral_zero
  | append_singleton l d ih =>
    rw [hornerK_append]
    exact (isIntegral_gen.mul ih).add (isIntegral_natCast d)

theorem exists_pos_le (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) : ∃ δ > 0, ∀ x ∈ s, δ ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨δ, hδ, hle⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    refine ⟨min a δ, lt_min (hs a (Finset.mem_insert_self a s)) hδ, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle x hx)

/-- Two distinct values of digit strings with digits `≤ ⌊β⌋` differ by at least `δ > 0`. -/
theorem exists_spacing (hP : IsPisot β) : ∃ δ > 0, ∀ l l' : List ℕ,
    (∀ d ∈ l, d ≤ ⌊β⌋₊) → (∀ d ∈ l', d ≤ ⌊β⌋₊) → hornerR β l ≠ hornerR β l' →
      δ ≤ |hornerR β l - hornerR β l'| := by
  classical
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  set F : ℝ := (⌊β⌋₊ : ℝ)
  set R : ℝ := 1 + ∑ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β),
    2 * (F * (1 - ‖ψ (gen β)‖)⁻¹)
  have hnn : ∀ ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β),
      0 ≤ 2 * (F * (1 - ‖ψ (gen β)‖)⁻¹) := by
    intro ψ hψ
    have hγ := norm_emb_gen_lt_one hP ψ (Finset.ne_of_mem_erase hψ)
    have : 0 < 1 - ‖ψ (gen β)‖ := by linarith
    positivity
  have hR1 : 1 ≤ R := by linarith [Finset.sum_nonneg hnn]
  have hY := finite_integral_bounded (β := β) R
  set s : Finset ℝ := (hY.toFinset.image fun x : Fld β => |(x : ℝ)|).filter (0 < ·)
  obtain ⟨δ₀, hδ₀, hmin⟩ := exists_pos_le s fun x hx => (Finset.mem_filter.1 hx).2
  refine ⟨min 1 δ₀, lt_min one_pos hδ₀, fun l l' hl hl' hne => ?_⟩
  by_cases hbig : 1 ≤ |hornerR β l - hornerR β l'|
  · exact (min_le_left _ _).trans hbig
  push Not at hbig
  set x : Fld β := hornerK β l - hornerK β l'
  have hx : (x : ℝ) = hornerR β l - hornerR β l' := by
    simp only [x]
    push_cast
    rw [coe_hornerK, coe_hornerK]
  have hxY : x ∈ hY.toFinset := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨(isIntegral_hornerK l).sub (isIntegral_hornerK l'), fun ψ => ?_⟩
    by_cases hψ : ψ = realEmb β
    · subst hψ
      rw [realEmb_apply, Complex.norm_real, Real.norm_eq_abs, hx]
      linarith
    · have hγ := norm_emb_gen_lt_one hP ψ hψ
      have hmem : ψ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β) :=
        Finset.mem_erase.2 ⟨hψ, Finset.mem_univ _⟩
      have h1 := norm_foldl_le hγ l hl
      have h2 := norm_foldl_le hγ l' hl'
      have hsum := Finset.single_le_sum hnn hmem
      simp only [x, map_sub, emb_hornerK]
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ 2 * (F * (1 - ‖ψ (gen β)‖)⁻¹) := by linarith only [h1, h2]
        _ ≤ R := by linarith only [hsum]
  have hpos : 0 < |(x : ℝ)| := by rw [hx]; exact abs_pos.2 (sub_ne_zero.2 hne)
  have hs : |(x : ℝ)| ∈ s := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hxY, hpos⟩
  rw [← hx]
  exact (min_le_right _ _).trans (hmin _ hs)

/-! ### Counting -/

/-- A finite set of reals in `[lo, hi]` with pairwise distances `≥ δ` has at most
`(hi − lo)/δ + 1` elements. -/
theorem card_le_of_spaced (s : Finset ℝ) {lo hi δ : ℝ} (hδ : 0 < δ) (hlh : lo ≤ hi)
    (hs : ∀ x ∈ s, lo ≤ x ∧ x ≤ hi) (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |x - y|) :
    (s.card : ℝ) ≤ (hi - lo) / δ + 1 := by
  set f : ℝ → ℕ := fun x => ⌊(x - lo) / δ⌋₊
  have hmaps : ∀ x ∈ s, f x ∈ Finset.range (⌊(hi - lo) / δ⌋₊ + 1) := by
    intro x hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [(hs x hx).2]) hδ.le)
  have hinj : Set.InjOn f s := by
    intro x hx y hy hfxy
    by_contra hne
    have hd := hsep x hx y hy hne
    have ha0 : 0 ≤ (x - lo) / δ := div_nonneg (by linarith [(hs x hx).1]) hδ.le
    have hb0 : 0 ≤ (y - lo) / δ := div_nonneg (by linarith [(hs y hy).1]) hδ.le
    have h1 := Nat.floor_le ha0
    have h2 := Nat.lt_floor_add_one ((x - lo) / δ)
    have h3 := Nat.floor_le hb0
    have h4 := Nat.lt_floor_add_one ((y - lo) / δ)
    have hf : (f x : ℝ) = f y := by exact_mod_cast hfxy
    simp only [f] at hf
    have hlt : |(x - lo) / δ - (y - lo) / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have heq : (x - lo) / δ - (y - lo) / δ = (x - y) / δ := by ring
    rw [heq, abs_div, abs_of_pos hδ, div_lt_one hδ] at hlt
    linarith
  have hc := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_range] at hc
  have hc' : (s.card : ℝ) ≤ (⌊(hi - lo) / δ⌋₊ : ℝ) + 1 := by exact_mod_cast hc
  have := Nat.floor_le (div_nonneg (by linarith : (0 : ℝ) ≤ hi - lo) hδ.le)
  linarith

/-- A finite set of naturals any two of which differ by less than `r ≥ 1` has at most `r`
elements. -/
theorem card_le_of_close (F : Finset ℕ) {r : ℕ} (hr : 0 < r)
    (h : ∀ n ∈ F, ∀ n' ∈ F, n < n' → n' < n + r) : F.card ≤ r := by
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [hF]; exact Nat.zero_le r
  set n₀ := F.min' hF
  have hsub : F ⊆ Finset.Ico n₀ (n₀ + r) := by
    intro n hn
    rw [Finset.mem_Ico]
    refine ⟨F.min'_le n hn, ?_⟩
    rcases (F.min'_le n hn).lt_or_eq with hlt | heq
    · exact h n₀ (F.min'_mem hF) n hn hlt
    · rw [← heq]; omega
  have := Finset.card_le_card hsub
  rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at this

theorem topPlace_mono (hβ : 1 < β) {x y : ℝ} (hxy : x ≤ y) : topPlace β x ≤ topPlace β y :=
  Nat.sInf_le (show topPlace β y ∈ {K : ℕ | x < β ^ K} from
    lt_of_le_of_lt hxy (lt_pow_topPlace hβ y))

/-! ### Upper values -/

/-- The upper value at the cut `L`, read with the height `K`: the value of the digits of `x` at
the places `K, …, L`, divided by `β^L`. -/
def upVal (β : ℝ) (K L : ℕ) (x : ℝ) : ℝ := pre β (K + 1 - L) (x / β ^ (K + 1))

section Upper

variable {K L : ℕ}

theorem div_pow_mem (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) (hxK : x < β ^ (K + 1)) :
    0 ≤ x / β ^ (K + 1) ∧ x / β ^ (K + 1) < 1 :=
  ⟨div_nonneg hx (pow_pos (by linarith) _).le, (div_lt_one (pow_pos (by linarith) _)).2 hxK⟩

theorem upVal_mono (hβ : 1 < β) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < β ^ (K + 1)) :
    upVal β K L x ≤ upVal β K L y := by
  have ht := div_pow_mem hβ hx (lt_of_le_of_lt hxy hy)
  have hs := div_pow_mem hβ (le_trans hx hxy) hy
  exact (pre_mono hβ _ _ _ ht.1
    (div_le_div_of_nonneg_right hxy (pow_pos (by linarith) _).le) hs.2).1

theorem upVal_bounds (hβ : 1 < β) (hLK : L ≤ K) {x : ℝ} (hx : 0 ≤ x)
    (hxK : x < β ^ (K + 1)) : upVal β K L x ≤ x / β ^ L ∧ x / β ^ L - 1 < upVal β K L x := by
  have ht := div_pow_mem hβ hx hxK
  have h := pre_le (β := β) (by linarith) ht.1 ht.2 (K + 1 - L)
  have hpow : β ^ (K + 1) = β ^ (K + 1 - L) * β ^ L := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hL0 : 0 < β ^ L := pow_pos (by linarith) _
  have hm0 : 0 < β ^ (K + 1 - L) := pow_pos (by linarith) _
  have he : β ^ (K + 1 - L) * (x / β ^ (K + 1)) = x / β ^ L := by
    rw [hpow]; field_simp
  show pre β (K + 1 - L) (x / β ^ (K + 1)) ≤ x / β ^ L ∧
    x / β ^ L - 1 < pre β (K + 1 - L) (x / β ^ (K + 1))
  constructor <;> linarith [h.1, h.2, he]

theorem upVal_lt_of_digit_ne (hβ : 1 < β) (hLK : L ≤ K) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y < β ^ (K + 1)) {i : ℕ} (hLi : L ≤ i) (hne : digitAt β y i ≠ digitAt β x i) :
    upVal β K L x < upVal β K L y := by
  have hy0 : 0 ≤ y := le_trans hx hxy
  have hxK : x < β ^ (K + 1) := lt_of_le_of_lt hxy hy
  have hiK : i ≤ K := by
    by_contra hiK
    have hty : topPlace β y ≤ i := le_trans (Nat.sInf_le (show K + 1 ∈ {K : ℕ | y < β ^ K} from hy))
      (by omega)
    have htx : topPlace β x ≤ i := le_trans (Nat.sInf_le (show K + 1 ∈ {K : ℕ | x < β ^ K} from hxK))
      (by omega)
    exact hne (by rw [digitAt_eq_zero hβ hty, digitAt_eq_zero hβ htx])
  have hdx := digitAt_eq hβ hx hiK hxK
  have hdy := digitAt_eq hβ hy0 hiK hy
  have ht := div_pow_mem hβ hx hxK
  have hs := div_pow_mem hβ hy0 hy
  refine (pre_mono hβ _ _ _ ht.1
    (div_le_div_of_nonneg_right hxy (pow_pos (by linarith) _).le) hs.2).2 ⟨K - i, by omega, ?_⟩
  intro h
  apply hne
  rw [← hdx, ← hdy]
  exact h.symm

theorem upVal_spacing (hβ : 1 < β) {δ : ℝ} (hsp : ∀ l l' : List ℕ,
    (∀ d ∈ l, d ≤ ⌊β⌋₊) → (∀ d ∈ l', d ≤ ⌊β⌋₊) → hornerR β l ≠ hornerR β l' →
      δ ≤ |hornerR β l - hornerR β l'|) {x y : ℝ} (hx : 0 ≤ x) (hxK : x < β ^ (K + 1))
    (hy : 0 ≤ y) (hyK : y < β ^ (K + 1)) (hne : upVal β K L x ≠ upVal β K L y) :
    δ ≤ |upVal β K L x - upVal β K L y| := by
  have ht := div_pow_mem hβ hx hxK
  have hs := div_pow_mem hβ hy hyK
  have hdig : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ d ∈ (List.range (K + 1 - L)).map (dg β t), d ≤ ⌊β⌋₊ := by
    intro t h0 h1 d hd
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
    exact dg_le (by linarith) h0 h1 j
  exact hsp _ _ (hdig _ ht.1 ht.2) (hdig _ hs.1 hs.2) hne

end Upper

/-! ### The count -/

open Classical in
/-- The number of `n < N` for which some increment changes a digit of `an + b` at a place `≥ L`
is at most `(I + 1)(((aN + I)/β^L + 1)/δ + 1)` with `I = ∑ I_j`. -/
theorem card_disagree_le (hβ : 1 < β) {δ : ℝ} (hδ : 0 < δ) (hsp : ∀ l l' : List ℕ,
    (∀ d ∈ l, d ≤ ⌊β⌋₊) → (∀ d ∈ l', d ≤ ⌊β⌋₊) → hornerR β l ≠ hornerR β l' →
      δ ≤ |hornerR β l - hornerR β l'|) {a : ℕ} (ha : 1 ≤ a) {H : ℕ} (I : Fin H → ℕ)
    (L N b : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n < N ∧ ¬ UpperAgree β I L (a * n + b)) :
    (s.card : ℝ) ≤ ((∑ j, I j : ℕ) + 1) *
      ((((a : ℝ) * N + (∑ j, I j : ℕ)) / β ^ L + 1) / δ + 1) := by
  obtain ⟨Im, hIm⟩ : ∃ Im, Im = ∑ j, I j := ⟨_, rfl⟩
  rw [← hIm]
  have hIj : ∀ j, I j ≤ Im := fun j => hIm ▸
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, Z = a * N + b + Im := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = max L (topPlace β (Z : ℝ)) := ⟨_, rfl⟩
  have hLK : L ≤ K := hK ▸ le_max_left _ _
  have hZK : (Z : ℝ) < β ^ (K + 1) :=
    lt_of_lt_of_le (lt_pow_topPlace hβ _) (pow_le_pow_right₀ hβ.le (by omega))
  have hle : ∀ x : ℕ, x ≤ Z → (x : ℝ) < β ^ (K + 1) := fun x hx =>
    lt_of_le_of_lt (by exact_mod_cast hx) hZK
  set g : ℕ → ℝ := fun x => upVal β K L (x : ℝ) with hg
  have gmono : ∀ x y : ℕ, x ≤ y → y ≤ Z → g x ≤ g y := fun x y hxy hy =>
    upVal_mono hβ (Nat.cast_nonneg _) (by exact_mod_cast hxy) (hle y hy)
  have hnZ : ∀ n, n < N → a * n + b + Im ≤ Z := by
    intro n hn
    have : a * n ≤ a * N := Nat.mul_le_mul_left a hn.le
    omega
  have hbad : ∀ n ∈ s, g (a * n + b) < g (a * n + b + Im) := by
    intro n hn
    obtain ⟨hnN, hn⟩ := hs n hn
    simp only [UpperAgree] at hn
    push Not at hn
    obtain ⟨j, i, hLi, hne⟩ := hn
    have hZ2 := hnZ n hnN
    have hZ1 : a * n + b + I j ≤ Z := by have := hIj j; omega
    have h1 : g (a * n + b) < g (a * n + b + I j) :=
      upVal_lt_of_digit_ne hβ hLK (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_add_right _ _) (hle _ hZ1) hLi hne
    exact lt_of_lt_of_le h1 (gmono _ _ (by have := hIj j; omega) hZ2)
  set v : ℕ → ℝ := fun n => g (a * n + b + Im) with hv
  have hfib : ∀ n ∈ s, ∀ n' ∈ s, n < n' → v n = v n' → n' < n + (Im + 1) := by
    intro n hn n' hn' _ heq
    by_contra hge
    push Not at hge
    have hn'N := (hs n' hn').1
    have h0 : a * (n + (Im + 1)) ≤ a * n' := Nat.mul_le_mul_left a hge
    have h0' : Im + 1 ≤ a * (Im + 1) := Nat.le_mul_of_pos_left _ ha
    rw [Nat.mul_add] at h0
    have h1 : v n ≤ g (a * n' + b) := gmono _ _ (by omega) (by have := hnZ n' hn'N; omega)
    have h2 := hbad n' hn'
    rw [heq] at h1
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  have hcard1 : s.card ≤ (Im + 1) * (s.image v).card := by
    apply Finset.card_le_mul_card_image
    intro y _
    apply card_le_of_close _ (Nat.succ_pos _)
    intro n hn n' hn' hlt
    rw [Finset.mem_filter] at hn hn'
    exact hfib n hn.1 n' hn'.1 hlt (hn.2.trans hn'.2.symm)
  set X : ℝ := β ^ L with hX
  have hX0 : 0 < X := pow_pos (by linarith) _
  have hvb : ∀ n, n < N → v n ≤ ((a : ℝ) * N + b + Im) / X ∧ (b : ℝ) / X - 1 ≤ v n := by
    intro n hn
    have hZ2 := hnZ n hn
    have hb := upVal_bounds hβ hLK (Nat.cast_nonneg (a * n + b + Im)) (hle _ hZ2)
    have hnr : (n : ℝ) ≤ N := by exact_mod_cast hn.le
    have hx : ((a * n + b + Im : ℕ) : ℝ) = (a : ℝ) * n + b + Im := by push_cast; ring
    rw [hx, ← hX] at hb
    have hvn : v n = upVal β K L ((a : ℝ) * n + b + Im) := by
      simp only [hv, hg]; rw [hx]
    rw [hvn]
    have han : (a : ℝ) * n ≤ a * N := mul_le_mul_of_nonneg_left hnr (Nat.cast_nonneg _)
    have han0 : 0 ≤ (a : ℝ) * n := by positivity
    constructor
    · refine hb.1.trans (div_le_div_of_nonneg_right ?_ hX0.le)
      linarith
    · refine le_trans ?_ hb.2.le
      have : (b : ℝ) / X ≤ ((a : ℝ) * n + b + Im) / X :=
        div_le_div_of_nonneg_right (by have : (0 : ℝ) ≤ Im := Nat.cast_nonneg _; linarith) hX0.le
      linarith
  have hcard2 : ((s.image v).card : ℝ) ≤ (((a : ℝ) * N + Im) / X + 1) / δ + 1 := by
    have hlo : (b : ℝ) / X - 1 ≤ ((a : ℝ) * N + b + Im) / X := by
      have : (b : ℝ) / X ≤ ((a : ℝ) * N + b + Im) / X :=
        div_le_div_of_nonneg_right (by
          have : (0 : ℝ) ≤ a * N := by positivity
          have : (0 : ℝ) ≤ Im := Nat.cast_nonneg _
          linarith) hX0.le
      linarith
    have h := card_le_of_spaced (s.image v) hδ hlo ?_ ?_
    · have e : ((a : ℝ) * N + b + Im) / X - ((b : ℝ) / X - 1) = ((a : ℝ) * N + Im) / X + 1 := by
        field_simp; ring
      rwa [e] at h
    · intro y hy
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
      exact (hvb n (hs n hn).1).symm
    · intro y hy y' hy' hne
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨n', hn', rfl⟩ := Finset.mem_image.1 hy'
      exact upVal_spacing hβ hsp (Nat.cast_nonneg _) (hle _ (hnZ n (hs n hn).1))
        (Nat.cast_nonneg _) (hle _ (hnZ n' (hs n' hn').1)) hne
  have hc1 : (s.card : ℝ) ≤ ((Im : ℝ) + 1) * ((s.image v).card : ℝ) := by
    exact_mod_cast hcard1
  calc (s.card : ℝ) ≤ ((Im : ℝ) + 1) * ((s.image v).card : ℝ) := hc1
    _ ≤ ((Im : ℝ) + 1) * ((((a : ℝ) * N + Im) / X + 1) / δ + 1) :=
        mul_le_mul_of_nonneg_left hcard2 (by positivity)

open Classical in
/-- Paper, Appendix E, the common-upper-word event (with the bound `O(β^{−L})` in place of
Lemma `c:marker-failure`): `CommonUpperWord` holds. -/
theorem commonUpperWord_holds : CommonUpperWord := by
  intro β hP _ a ha H I ε hε
  have hβ : 1 < β := hP.2.1
  obtain ⟨δ, hδ, hsp⟩ := exists_spacing hP
  obtain ⟨Im, hIm⟩ : ∃ Im : ℕ, Im = ∑ j, I j := ⟨_, rfl⟩
  set r : ℝ := (Im : ℝ) + 1 with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨w₀, hw₀⟩ := pow_unbounded_of_one_lt (2 * r * a / (ε * δ)) hβ
  refine ⟨w₀, fun w hw => ?_⟩
  have hA : 1 ≤ A3 β := by unfold A3; omega
  have hwL : w ≤ lowCut β w := by
    have : w ≤ A3 β * w := Nat.le_mul_of_pos_left w hA
    unfold lowCut; omega
  set X : ℝ := β ^ lowCut β w with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hβ.le
  have hX0 : 0 < X := by linarith
  have hXa : 2 * r * a / (ε * δ) < X :=
    lt_of_lt_of_le hw₀ (pow_le_pow_right₀ hβ.le (hw.trans hwL))
  have hXa' : 2 * r * a < X * (ε * δ) := by rwa [div_lt_iff₀ (by positivity)] at hXa
  set C0 : ℝ := r * (((Im : ℝ) + 1) / δ + 1) with hC0
  filter_upwards [eventually_ge_atTop ⌈2 * C0 / ε⌉₊] with N hN b
  have key := card_disagree_le hβ hδ hsp ha I (lowCut β w) N b
    ((Finset.range N).filter fun n => ¬ UpperAgree β I (lowCut β w) (a * n + b))
    (fun n hn => by
      rw [Finset.mem_filter, Finset.mem_range] at hn
      exact hn)
  rw [← hIm] at key
  have hN' : 2 * C0 / ε ≤ N := (Nat.ceil_le).1 hN
  have hN'' : 2 * C0 ≤ ε * N := by
    have := (div_le_iff₀ hε).1 hN'
    linarith
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have e1 : r * ((((a : ℝ) * N + Im) / X + 1) / δ + 1) =
      (r * a / (X * δ)) * N + r * (((Im : ℝ) / X + 1) / δ + 1) := by
    field_simp; ring
  have b1 : r * a / (X * δ) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have b2 : (Im : ℝ) / X ≤ Im := div_le_self (Nat.cast_nonneg _) hX1
  have b3 : r * (((Im : ℝ) / X + 1) / δ + 1) ≤ C0 := by
    refine mul_le_mul_of_nonneg_left ?_ hr0.le
    gcongr
  have b5 : (r * a / (X * δ)) * N ≤ ε / 2 * N := mul_le_mul_of_nonneg_right b1 hNn
  have hkey : (((Finset.range N).filter fun n => ¬ UpperAgree β I (lowCut β w) (a * n + b)).card :
      ℝ) ≤ r * ((((a : ℝ) * N + Im) / X + 1) / δ + 1) := key
  linarith only [hkey, e1, b3, b5, hN'']

end

end GelfondSarnak.Pisot
