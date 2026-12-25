import GelfondSarnak.PisotNumeration.COstSDigits
import GelfondSarnak.PisotNumeration.COstCell

/-!
# Ostrowski sampling: the high word

Paper, proof of Proposition `c:ostrowski-sampling`: "A high word starting at `L=h_{J_0}`
occupies an interval of integers of length `q_L` or `q_{L−1}`, by lower completion. Its change
count over each `F_{ij}([Y/2,3Y])` is `O(1+X^s/q_L)=O(X^δQ)`, uniformly in the shift. Deleting
the `2Y^{3τ}`-neighbourhood of each change costs `O(X^δQY^{3τ−1})=O(N^{−2})`."

* `costs_top_same`: if `v ≤ v'` and the start `topVal(v')` of the class of `v'` is at most `v`,
  then `v` and `v'` have the same digits at all places `≥ L`;
* `costs_start_spacing`: distinct class starts differ by at least `q_{L−1}`;
* `costs_spaced_card`: a `g`-spaced finite set in an interval of length `D` has at most
  `D/g + 1` elements;
* `costs_high_count`: for a monotone `F`, at most `Z (⌊(F(L₀+Z) − F(0) + q_L)/q_{L−1}⌋ + 1)`
  of the `n < L₀` have a change of the high digits of `F` on `[n, n+Z]`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration.COst

open GelfondSarnak.PisotNumeration Finset

variable {a : ℕ → ℕ} {A : ℕ}

/-- The class of `v'` contains every `v ∈ [topVal(v'), v']`. -/
theorem costs_top_same (hb : Bounded a A) {L top : ℕ} (hL : 1 ≤ L) (hLt : L < top)
    {v v' : ℕ} (hv' : v' < q a top) (hle : v ≤ v') (hcs : topVal a L top v' ≤ v) :
    ∀ i, L ≤ i → digit a i v = digit a i v' := by
  obtain ⟨hdec, hlow⟩ := cost_decomp hb hL hLt hv'
  set M := topVal a L top v' with hM
  have hMw := cost_topWords_mem hb (lo := L) hv'
  have hw : v - M < lowerCount a L M := by omega
  have hw' : v' - M < lowerCount a L M := by omega
  have h1 := (cost_concat hb hL hLt hMw hw).2
  have h2 := (cost_concat hb hL hLt hMw hw').2
  intro i hi
  have h1i : digit a i (M + (v - M)) = digit a i M := by rw [h1 i, if_neg (by omega)]
  have h2i : digit a i (M + (v' - M)) = digit a i M := by rw [h2 i, if_neg (by omega)]
  have e1 : M + (v - M) = v := by omega
  have e2 : M + (v' - M) = v' := by omega
  rw [e1] at h1i
  rw [e2] at h2i
  rw [h1i, h2i]

/-- `lowerCount ≥ q_{L−1}`. -/
theorem costs_lowerCount_ge (hb : Bounded a A) {L : ℕ} (hL : 1 ≤ L) (M : ℕ) :
    q a (L - 1) ≤ lowerCount a L M := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  unfold lowerCount
  split_ifs
  · simp
  · simpa using cost_q_mono_succ hb L'

/-- Paper: c:ostrowski-sampling. Distinct class starts are `q_{L−1}`-spaced. -/
theorem costs_start_spacing (hb : Bounded a A) {L top : ℕ} (hL : 1 ≤ L) (hLt : L < top)
    {v v' : ℕ} (hv : v < q a top) (hv' : v' < q a top)
    (hlt : topVal a L top v < topVal a L top v') :
    topVal a L top v + q a (L - 1) ≤ topVal a L top v' := by
  by_contra hcon
  push Not at hcon
  set M := topVal a L top v with hM
  set M' := topVal a L top v' with hM'
  have hMw := cost_topWords_mem hb (lo := L) hv
  have hlc := costs_lowerCount_ge hb hL M
  have hw : M' - M < lowerCount a L M := by omega
  have hcat := (cost_concat hb hL hLt hMw hw)
  have e1 : M' = M + (M' - M) := by omega
  -- the digits of `M'` below `L` vanish
  have hd' := (cost_topVal_digits (lo := L) hb hv').2
  have hw0 : ∀ j, j < L → digit a j (M' - M) = 0 := by
    intro j hj
    have := hcat.2 j
    rw [if_pos hj, ← e1, hd' j, if_neg (by omega)] at this
    exact this.symm
  -- hence `M' - M = 0`
  have hwq : M' - M < q a L := by
    have : lowerCount a L M ≤ q a L := by
      unfold lowerCount
      split_ifs
      · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
        simpa using cost_q_mono_succ hb L'
      · exact le_rfl
    omega
  have hval := cost_value_digit hb hwq
  unfold value at hval
  rw [sum_eq_zero fun j hj => by simp only [hw0 j (mem_range.mp hj), zero_mul]] at hval
  omega

/-- A `g`-spaced finite set of naturals in `[u, u + D]` has at most `D/g + 1` elements. -/
theorem costs_spaced_card (S : Finset ℕ) {g u D : ℕ} (hg : 0 < g)
    (hsp : ∀ c ∈ S, ∀ c' ∈ S, c < c' → c + g ≤ c') (hin : ∀ c ∈ S, u ≤ c ∧ c ≤ u + D) :
    S.card ≤ D / g + 1 := by
  have hmaps : ∀ c ∈ S, (c - u) / g ∈ range (D / g + 1) := by
    intro c hc
    obtain ⟨h1, h2⟩ := hin c hc
    rw [mem_range]
    have : (c - u) / g ≤ D / g := Nat.div_le_div_right (by omega)
    omega
  have hinj : Set.InjOn (fun c => (c - u) / g) S := by
    intro c hc c' hc' heq
    simp only at heq
    obtain ⟨h1, -⟩ := hin c hc
    obtain ⟨h1', -⟩ := hin c' hc'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hsp c hc c' hc' hlt
      have e : (c - u) / g + 1 ≤ (c' - u) / g := by
        rw [← Nat.add_div_right _ hg]
        exact Nat.div_le_div_right (by omega)
      omega
    · have := hsp c' hc' c hc hlt
      have e : (c' - u) / g + 1 ≤ (c - u) / g := by
        rw [← Nat.add_div_right _ hg]
        exact Nat.div_le_div_right (by omega)
      omega
  have := card_le_card_of_injOn _ hmaps hinj
  simpa using this

open Classical in
/-- Paper: c:ostrowski-sampling. Changes of the high digits along a monotone sequence. -/
theorem costs_high_count (hb : Bounded a A) {L top : ℕ} (hL : 1 ≤ L) (hLt : L < top)
    (F : ℕ → ℕ) (hF : Monotone F) (L₀ Z : ℕ) (htop : F (L₀ + Z) < q a top) :
    (((range L₀).filter (fun n => ∃ z ≤ Z, ∃ i, L ≤ i ∧
        digit a i (F (n + z)) ≠ digit a i (F n))).card : ℝ) ≤
      Z * (((F (L₀ + Z) - F 0 + q a L) / q a (L - 1) : ℕ) + 1 : ℝ) := by
  classical
  set cs : ℕ → ℕ := fun v => topVal a L top v with hcs
  set S : Finset ℕ := (range (L₀ + Z + 1)).image (fun n => cs (F n)) with hS
  have hlt : ∀ n ≤ L₀ + Z, F n < q a top := fun n hn => lt_of_le_of_lt (hF hn) htop
  have hdec : ∀ n ≤ L₀ + Z, F n = cs (F n) + prefixVal a L (F n) := fun n hn =>
    (cost_decomp hb hL hLt (hlt n hn)).1
  have hpre : ∀ v, prefixVal a L v < q a L := fun v => cost_prefixVal_lt hb L v
  set T : ℕ → Finset ℕ := fun c => (range L₀).filter (fun n => F n < c ∧ c ≤ F (n + Z))
    with hT
  -- step 1: the bad `n` lie in the union of the `T c`
  have hsub : (range L₀).filter (fun n => ∃ z ≤ Z, ∃ i, L ≤ i ∧
      digit a i (F (n + z)) ≠ digit a i (F n)) ⊆ S.biUnion T := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨hnL, z, hz, i, hi, hne⟩ := hn
    have hnL' := mem_range.mp hnL
    rw [mem_biUnion]
    refine ⟨cs (F (n + z)), mem_image.mpr ⟨n + z, mem_range.mpr (by omega), rfl⟩, ?_⟩
    rw [hT, mem_filter]
    refine ⟨hnL, ?_, ?_⟩
    · by_contra hle
      push Not at hle
      exact hne (costs_top_same hb hL hLt (hlt (n + z) (by omega)) (hF (by omega)) hle i hi).symm
    · have := hdec (n + z) (by omega)
      have h2 := hF (show n + z ≤ n + Z by omega)
      omega
  -- step 2: each `T c` has at most `Z` elements
  have hTc : ∀ c, (T c).card ≤ Z := by
    intro c
    rcases (T c).eq_empty_or_nonempty with h0 | hne
    · rw [h0]; simp
    · set n₁ := (T c).min' hne
      have hn₁ : n₁ ∈ T c := (T c).min'_mem hne
      have hsubT : T c ⊆ Ico n₁ (n₁ + Z) := by
        intro n hn
        have hmin := (T c).min'_le n hn
        rw [mem_Ico]
        refine ⟨hmin, ?_⟩
        by_contra hge
        push Not at hge
        have hA := (Finset.mem_filter.mp hn).2
        have hB := (Finset.mem_filter.mp hn₁).2
        have := hF hge
        omega
      exact (card_le_card hsubT).trans (by simp)
  -- step 3: the number of class starts
  set u : ℕ := F 0 - q a L with hu
  have hSin : ∀ c ∈ S, u ≤ c ∧ c ≤ u + (F (L₀ + Z) - u) := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hc
    have hn' := mem_range.mp hn
    have h1 := hdec n (by omega)
    have h2 := hpre (F n)
    have h3 := hF (show 0 ≤ n by omega)
    have h4 := hF (show n ≤ L₀ + Z by omega)
    omega
  have hg : 0 < q a (L - 1) := cost_q_pos hb _
  have hSsp : ∀ c ∈ S, ∀ c' ∈ S, c < c' → c + q a (L - 1) ≤ c' := by
    intro c hc c' hc' hcc
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hc
    obtain ⟨n', hn', rfl⟩ := mem_image.mp hc'
    exact costs_start_spacing hb hL hLt (hlt n (by have := mem_range.mp hn; omega))
      (hlt n' (by have := mem_range.mp hn'; omega)) hcc
  have hScard := costs_spaced_card S hg hSsp hSin
  have hD : (F (L₀ + Z) - u) / q a (L - 1) ≤ (F (L₀ + Z) - F 0 + q a L) / q a (L - 1) :=
    Nat.div_le_div_right (by omega)
  -- conclusion
  have hcard : ((range L₀).filter (fun n => ∃ z ≤ Z, ∃ i, L ≤ i ∧
      digit a i (F (n + z)) ≠ digit a i (F n))).card ≤
      Z * ((F (L₀ + Z) - F 0 + q a L) / q a (L - 1) + 1) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ c ∈ S, (T c).card ≤ ∑ _c ∈ S, Z := sum_le_sum fun c _ => hTc c
      _ = S.card * Z := by rw [sum_const, smul_eq_mul]
      _ ≤ ((F (L₀ + Z) - F 0 + q a L) / q a (L - 1) + 1) * Z :=
          Nat.mul_le_mul_right _ (hScard.trans (by omega))
      _ = _ := by ring
  exact_mod_cast hcard

end GelfondSarnak.PisotNumeration.COst
