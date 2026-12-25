import GelfondSarnak.PisotNumeration.CTorCoding

/-!
# Legal words, cylinders and the boundary strips (input to `c:window-reading`)

For the window-reading lemma (Paper, Lemma `c:window-reading`) we need that the greedy word of
length `n` of the forced remainder is locally constant away from a set of small Lebesgue
measure.  The cylinders `[val(u)/β^n, (val(u)+cap(u))/β^n)` of the legal words `u` of length `n`
are disjoint subintervals of `[0,1)` of length `≥ c_min/β^n`, so there are at most `β^n/c_min`
legal words of length `n`; the `τ/β^n`-neighbourhoods of the cylinder endpoints therefore have
total measure `≤ 4τ/c_min`.

* `ctorTor_legal_card`: `#legal_n · c_min/β^n ≤ 1`;
* `ctorTor_badR_volume`: `λ(strips) ≤ 4τ/c_min`;
* `ctorTor_stable`: off the strips, every `r'` with `β^n|r'−r| ≤ τ` has the greedy word of `r`
  and no vanishing greedy remainder.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

/-- All words of length `n` over the digits `{0, …, D}`. -/
def ctorWords (D : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => ((Finset.range (D + 1)) ×ˢ ctorWords D n).image fun p => p.1 :: p.2

theorem ctorTor_mem_words (D : ℕ) : ∀ (n : ℕ) (u : List ℕ), u.length = n → (∀ d ∈ u, d ≤ D) →
    u ∈ ctorWords D n
  | 0, [], _, _ => by simp [ctorWords]
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, [], h, _ => by simp at h
  | n + 1, d :: u, h, hd => by
    simp only [ctorWords, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    exact ⟨d, u, ⟨Nat.lt_succ_of_le (hd d (by simp)),
      ctorTor_mem_words D n u (by simpa using h) (fun e he => hd e (by simp [he]))⟩, rfl⟩

theorem ctorTor_words_length (D : ℕ) : ∀ (n : ℕ), ∀ u ∈ ctorWords D n, u.length = n
  | 0, u, hu => by simp [ctorWords] at hu; simp [hu]
  | n + 1, u, hu => by
    simp only [ctorWords, Finset.mem_image, Finset.mem_product, Prod.exists] at hu
    obtain ⟨d, v, ⟨-, hv⟩, rfl⟩ := hu
    simp [ctorTor_words_length D n v hv]

variable {β : ℝ}

open Classical in
/-- The legal words of length `n`. -/
def ctorLegalSet (β : ℝ) (n : ℕ) : Finset (List ℕ) :=
  (ctorWords ⌊β⌋₊ n).filter fun u => Legal β u

theorem ctorTor_mem_legalSet (hβ : 0 < β) {n : ℕ} {u : List ℕ} :
    u ∈ ctorLegalSet β n ↔ u.length = n ∧ Legal β u := by
  classical
  unfold ctorLegalSet
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨ctorTor_words_length _ n u h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨ctorTor_mem_words _ n u h1 (ctorTor_legal_digit_le hβ h2), h2⟩

/-- The cylinder of a word: `[val(u)/β^n, (val(u)+cap(u))/β^n)`. -/
def ctorCyl (β : ℝ) (u : List ℕ) : Set ℝ :=
  Set.Ico (hornerR β u / β ^ u.length) ((hornerR β u + capAfter β 1 u) / β ^ u.length)

theorem ctorTor_mem_cyl (hβ : 0 < β) {u : List ℕ} {r : ℝ} :
    r ∈ ctorCyl β u ↔
      0 ≤ β ^ u.length * r - hornerR β u ∧ β ^ u.length * r - hornerR β u < capAfter β 1 u := by
  have hp : 0 < β ^ u.length := pow_pos hβ _
  unfold ctorCyl
  rw [Set.mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem ctorTor_cyl_eq (hβ : 1 < β) {u u' : List ℕ} (hu : Legal β u) (hu' : Legal β u')
    (hl : u.length = u'.length) {r : ℝ} (h : r ∈ ctorCyl β u) (h' : r ∈ ctorCyl β u') :
    u = u' := by
  have hβ0 : 0 < β := by linarith
  have hr0 : 0 ≤ r := by
    have := (ctorTor_mem_cyl hβ0).1 h
    have hh := hornerR_nonneg hβ0.le u
    have hp : 0 < β ^ u.length := pow_pos hβ0 _
    by_contra hneg
    push Not at hneg
    nlinarith [this.1]
  have g := greedy_of_legal hβ u 1 r hr0 le_rfl hu ((ctorTor_mem_cyl hβ0).1 h).1
    ((ctorTor_mem_cyl hβ0).1 h).2
  have g' := greedy_of_legal hβ u' 1 r hr0 le_rfl hu' ((ctorTor_mem_cyl hβ0).1 h').1
    ((ctorTor_mem_cyl hβ0).1 h').2
  refine List.ext_get hl fun k h1 h2 => ?_
  rw [← g.1 k h1, ← g'.1 k h2]

/-- Paper: c:window-reading (counting legal words): `#{legal words of length n} · c_min ≤ β^n`. -/
theorem ctorTor_legal_card (hβ : 1 < β) {cmin : ℝ}
    (hcmin : ∀ c ∈ caps β, cmin ≤ c) (n : ℕ) :
    ((ctorLegalSet β n).card : ℝ) * (cmin / β ^ n) ≤ 1 := by
  have hβ0 : 0 < β := by linarith
  have hp : 0 < β ^ n := pow_pos hβ0 _
  have hdisj : (↑(ctorLegalSet β n) : Set (List ℕ)).PairwiseDisjoint (ctorCyl β) := by
    intro u hu u' hu' hne
    rw [Finset.mem_coe, ctorTor_mem_legalSet hβ0] at hu hu'
    refine Set.disjoint_left.2 fun r h h' => hne ?_
    exact ctorTor_cyl_eq hβ hu.2 hu'.2 (by rw [hu.1, hu'.1]) h h'
  have hmeas := measure_biUnion_finset (μ := (volume : Measure ℝ)) hdisj
    (fun u _ => measurableSet_Ico)
  have hsub : (⋃ u ∈ ctorLegalSet β n, ctorCyl β u) ⊆ Set.Ico 0 1 := by
    intro r hr
    simp only [Set.mem_iUnion] at hr
    obtain ⟨u, hu, hr⟩ := hr
    rw [ctorTor_mem_legalSet hβ0] at hu
    have hc := (ctorTor_mem_cyl hβ0).1 hr
    rw [hu.1] at hc
    have hh := hornerR_nonneg hβ0.le u
    have hle := hornerR_add_capAfter_le hβ0.le u 1 hu.2
    rw [hu.1, mul_one] at hle
    constructor <;> nlinarith [hc.1, hc.2]
  have hvol := measure_mono (μ := (volume : Measure ℝ)) hsub
  rw [hmeas, Real.volume_Ico, sub_zero] at hvol
  have hterm : ∀ u ∈ ctorLegalSet β n, volume (ctorCyl β u) =
      ENNReal.ofReal (capAfter β 1 u / β ^ n) := by
    intro u hu
    rw [ctorTor_mem_legalSet hβ0] at hu
    unfold ctorCyl
    rw [Real.volume_Ico, hu.1]
    congr 1
    ring
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun u hu => by
    rw [ctorTor_mem_legalSet hβ0] at hu
    exact div_nonneg (capAfter_mem u 1 one_pos le_rfl hu.2).1.le hp.le)] at hvol
  have hsum := (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hvol
  calc ((ctorLegalSet β n).card : ℝ) * (cmin / β ^ n)
      = ∑ _u ∈ ctorLegalSet β n, cmin / β ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ ctorLegalSet β n, capAfter β 1 u / β ^ n := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [ctorTor_mem_legalSet hβ0] at hu
        gcongr
        exact hcmin _ (capAfter_mem_caps (one_mem_caps β) hu.2)
    _ ≤ 1 := hsum

/-- The boundary strips of depth `n` and width `τ`: the `τ/β^n`-neighbourhoods of the endpoints
of the cylinders of the legal words of length `n`. -/
def ctorBadR (β : ℝ) (n : ℕ) (τ : ℝ) : Set ℝ :=
  ⋃ u ∈ ctorLegalSet β n,
    (Set.Icc ((hornerR β u - τ) / β ^ n) ((hornerR β u + τ) / β ^ n) ∪
      Set.Icc ((hornerR β u + capAfter β 1 u - τ) / β ^ n)
        ((hornerR β u + capAfter β 1 u + τ) / β ^ n))

/-- Paper: c:window-reading (the strips are small): `λ(strips) ≤ 4τ/c_min`. -/
theorem ctorTor_badR_volume (hβ : 1 < β) {cmin : ℝ} (hcmin0 : 0 < cmin)
    (hcmin : ∀ c ∈ caps β, cmin ≤ c) (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    volume (ctorBadR β n τ) ≤ ENNReal.ofReal (4 * τ / cmin) := by
  have hβ0 : 0 < β := by linarith
  have hp : 0 < β ^ n := pow_pos hβ0 _
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ u ∈ ctorLegalSet β n,
      volume (Set.Icc ((hornerR β u - τ) / β ^ n) ((hornerR β u + τ) / β ^ n) ∪
        Set.Icc ((hornerR β u + capAfter β 1 u - τ) / β ^ n)
          ((hornerR β u + capAfter β 1 u + τ) / β ^ n)) ≤ ENNReal.ofReal (4 * τ / β ^ n) := by
    intro u _
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by
      rw [sub_nonneg]; gcongr; linarith) (by rw [sub_nonneg]; gcongr; linarith)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc := ctorTor_legal_card hβ hcmin n
  have : ((ctorLegalSet β n).card : ℝ) * (4 * τ / β ^ n) =
      (((ctorLegalSet β n).card : ℝ) * (cmin / β ^ n)) * (4 * τ / cmin) := by
    field_simp
  rw [this]
  calc (((ctorLegalSet β n).card : ℝ) * (cmin / β ^ n)) * (4 * τ / cmin)
      ≤ 1 * (4 * τ / cmin) := by gcongr
    _ = 4 * τ / cmin := one_mul _

/-- The greedy remainder lies below the cap of the greedy word. -/
theorem ctorTor_greedy_lt_cap (hβ : 1 < β) : ∀ (n : ℕ) (t c : ℝ), 0 ≤ t → t < c → c ≤ 1 →
    (betaMap β)^[n] t < capAfter β c ((List.range n).map fun j => ⌊β * (betaMap β)^[j] t⌋₊)
  | 0, _, _, _, htc, _ => by simpa [capAfter_nil] using htc
  | n + 1, t, c, ht0, htc, hc1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, capAfter_cons,
      Function.iterate_succ_apply]
    have hbt : 0 ≤ β * t := mul_nonneg (by linarith) ht0
    have hfl : ((⌊β * t⌋₊ : ℕ) : ℝ) = ((⌊β * t⌋ : ℤ) : ℝ) := by
      rw [← Int.natCast_floor_eq_floor hbt, Int.cast_natCast]
    have hbc : β * t < β * c := mul_lt_mul_of_pos_left htc (by linarith)
    have hT0 : 0 ≤ betaMap β t := by unfold betaMap; linarith [Int.floor_le (β * t)]
    have hT1 : betaMap β t < 1 := by unfold betaMap; linarith [Int.lt_floor_add_one (β * t)]
    have hTc : betaMap β t < capStep β c ⌊β * t⌋₊ := by
      unfold capStep
      refine lt_min hT1 ?_
      unfold betaMap
      rw [← hfl]
      linarith
    have h := ctorTor_greedy_lt_cap hβ n (betaMap β t) _ hT0 hTc (min_le_left _ _)
    convert h using 3
    · rfl
    · funext j
      simp only [Function.comp_apply, Function.iterate_succ_apply]

/-- Paper: c:window-reading (local constancy off the strips). If `r ∈ [0,1)` avoids the strips
of depth `n` and width `τ`, then every `r'` with `β^n |r' − r| ≤ τ` lies in `(0,1)`, has the same
first `n` greedy digits as `r`, and no greedy remainder `T^j r'` (`1 ≤ j ≤ n`) vanishes. -/
theorem ctorTor_stable (hβ : 1 < β) (n : ℕ) {τ : ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr : r ∉ ctorBadR β n τ) {r' : ℝ} (hr' : β ^ n * |r' - r| ≤ τ) :
    0 ≤ r' ∧ r' < 1 ∧ (List.range n).map (dg β r') = (List.range n).map (dg β r) ∧
      ∀ j, 1 ≤ j → j ≤ n → (betaMap β)^[j] r' ≠ 0 := by
  have hβ0 : 0 < β := by linarith
  have hp : 0 < β ^ n := pow_pos hβ0 _
  set u := (List.range n).map (dg β r) with hu
  have hul : u.length = n := by simp [hu]
  have hlegal : Legal β u := legalFrom_greedy hβ n r 1 hr0 hr1 le_rfl
  have humem : u ∈ ctorLegalSet β n := (ctorTor_mem_legalSet hβ0).2 ⟨hul, hlegal⟩
  have hρ : hornerR β u + (betaMap β)^[n] r = β ^ n * r := pre_add_iterate hβ0.le hr0 hr1 n
  have hρcap : (betaMap β)^[n] r < capAfter β 1 u := ctorTor_greedy_lt_cap hβ n r 1 hr0 hr1 le_rfl
  have hρ0 := (iterate_betaMap_mem (β := β) hr0 hr1 n).1
  set ρ := (betaMap β)^[n] r with hρdef
  set h := hornerR β u
  set cp := capAfter β 1 u
  have hnot : ¬ (h - τ ≤ β ^ n * r ∧ β ^ n * r ≤ h + τ) ∧
      ¬ (h + cp - τ ≤ β ^ n * r ∧ β ^ n * r ≤ h + cp + τ) := by
    refine ⟨fun hc => hr ?_, fun hc => hr ?_⟩ <;>
      refine Set.mem_biUnion humem ?_
    · left
      rw [Set.mem_Icc, div_le_iff₀ hp, le_div_iff₀ hp]
      constructor <;> linarith [hc.1, hc.2]
    · right
      rw [Set.mem_Icc, div_le_iff₀ hp, le_div_iff₀ hp]
      constructor <;> linarith [hc.1, hc.2]
  have hlow : τ < ρ := by
    by_contra hle
    push Not at hle
    exact hnot.1 ⟨by linarith, by linarith⟩
  have hhigh : ρ < cp - τ := by
    by_contra hle
    push Not at hle
    exact hnot.2 ⟨by linarith, by linarith⟩
  have hdiff := abs_le.1 (show |β ^ n * (r' - r)| ≤ τ by rwa [abs_mul, abs_of_pos hp])
  have hρ'0 : 0 < β ^ n * r' - h := by nlinarith [hdiff.1]
  have hρ'c : β ^ n * r' - h < cp := by nlinarith [hdiff.2]
  have hh0 : 0 ≤ h := hornerR_nonneg hβ0.le u
  have hr'0 : 0 ≤ r' := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hle := hornerR_add_capAfter_le hβ0.le u 1 hlegal
  rw [hul, mul_one] at hle
  have hr'1 : r' < 1 := by
    by_contra hge
    push Not at hge
    nlinarith
  rw [← hul] at hρ'0 hρ'c
  have g := greedy_of_legal hβ u 1 r' hr'0 le_rfl hlegal hρ'0.le hρ'c
  have g2 := g.2
  rw [hul] at g2 hρ'0
  refine ⟨hr'0, hr'1, ?_, ?_⟩
  · refine List.ext_get (by simp [hul]) fun k h1 h2 => ?_
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have := g.1 k (by rw [hul]; simpa using h1)
    rw [this]
    simp [hu]
  · intro j _ hj hT0
    have : (betaMap β)^[n] r' = 0 := by
      rw [show n = (n - j) + j by omega, Function.iterate_add_apply, hT0]
      have h0 : betaMap β 0 = 0 := by simp [betaMap]
      exact Function.iterate_fixed h0 _
    rw [g2] at this
    linarith

end GelfondSarnak.PisotNumeration
