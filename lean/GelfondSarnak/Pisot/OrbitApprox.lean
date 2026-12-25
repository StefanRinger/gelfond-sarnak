import GelfondSarnak.Pisot.Blocks

/-!
# The approximation `Z` of the orbit table (Appendix E, proof of `d:pisot-pair`)

`orbitTableApprox_of`: the statement `OrbitTableApprox` from `WeakFiniteness` (Barge; proved in
`Barge/Main.lean`), by

* the lower trials and the approximation of the table function (`lowerApprox`, Lemmas
  `c:ray-tori`, `d:low-boundary`),
* the upper reset: trials at the levels just below `log_β(c N)` ("At `k = ⌊log_β N⌋` require a
  terminal reset"), counted by `trials_count_le`; the first occurrence of `z` above the cut
  `Λ = Hm − W` fixes the upper data (`upData`),
* the representation `orbitTable_eq_tableFun` (Lemmas `c:quotient-lift`, `c:finite-tail`),
* the assembly on intervals (`blocks_assembly`) with the change points of the upper digits counted
  by `card_disagree_le` ("On each resulting interval…").
-/

set_option autoImplicit false

namespace GelfondSarnak.Pisot

open Finset GelfondSarnak.Automata Filter

noncomputable section

variable {β : ℝ} {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

/-- The reset place above `Λ`: the first occurrence of `z` at a place `≥ Λ`. -/
def resetAbove (Fr : PisotFrame (lowFirst M) β) (Λ u : ℕ) : ℕ :=
  Λ + sInf {d | zAt Fr u (Λ + d)}

/-- The upper data above `Λ`: the upper image after the first reset above `Λ` and the padded
terminal height. -/
def upData (Fr : PisotFrame (lowFirst M) β) (L Λ u : ℕ) : Finset (S → S) × ℕ :=
  (upImage Fr L u (resetAbove Fr Λ u), termHeight β S u L)

theorem resetAbove_spec (Fr : PisotFrame (lowFirst M) β) {Λ u d₀ : ℕ} (hd₀ : zAt Fr u (Λ + d₀)) :
    zAt Fr u (resetAbove Fr Λ u) ∧ Λ ≤ resetAbove Fr Λ u ∧ resetAbove Fr Λ u ≤ Λ + d₀ := by
  have hne : {d | zAt Fr u (Λ + d)}.Nonempty := ⟨d₀, hd₀⟩
  refine ⟨Nat.sInf_mem hne, Nat.le_add_right _ _, ?_⟩
  unfold resetAbove
  have := Nat.sInf_le (show d₀ ∈ {d | zAt Fr u (Λ + d)} from hd₀)
  omega

variable [Fact (IsIntegral ℤ β)] in
theorem upData_congr (hβ : 1 < β) (Fr : PisotFrame (lowFirst M) β) (L : ℕ) {Λ u u' : ℕ}
    (hΛ : Λ < topPlace β (u : ℝ))
    (hag : ∀ i, Λ ≤ i → digitAt β (u' : ℝ) i = digitAt β (u : ℝ) i) :
    upData Fr L Λ u' = upData Fr L Λ u := by
  have hR : resetAbove Fr Λ u' = resetAbove Fr Λ u := by
    unfold resetAbove
    congr 2
    ext d
    exact zAt_congr Fr (Nat.le_add_right _ _) hag
  have h := upImage_congr hβ Fr L (R := resetAbove Fr Λ u) hΛ (Nat.le_add_right _ _) hag
  unfold upData
  rw [hR, h.1, h.2]

theorem lt_topPlace_of_pow_le (hβ : 1 < β) {x : ℝ} {m : ℕ} (h : β ^ m ≤ x) :
    m < topPlace β x := by
  by_contra h'
  push Not at h'
  have := lt_of_lt_of_le (lt_pow_topPlace hβ x) (pow_le_pow_right₀ hβ.le h')
  linarith

set_option maxHeartbeats 4000000 in
open Classical in
/-- Paper, Appendix E, proof of Theorem `d:pisot-pair`: the approximation `Z` of the orbit
table (Lemmas `c:frame-quotient`, `c:marker-failure`, `c:quotient-lift`, `c:finite-tail`,
`c:ray-tori`, `d:low-boundary`), from the weak finiteness property of Barge. The error is `≤ ε`
at every cut, so `w₀ = 0`. -/
theorem orbitTableApprox_of (hW : WeakFiniteness) : OrbitTableApprox := by
  intro β hP hint S _ _ M Fr a ha H I tab B hB ε hε
  have : Fact (IsIntegral ℤ β) := ⟨hP.1⟩
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (fun _ => []) id)
  refine ⟨0, fun w _ => ?_⟩
  set L := lowCut β w with hL
  set zl := Fr.z.length with hzl
  obtain ⟨K, J₀, t, v, εb, hJ₀, hεb, hv, hvc, htZ, hrb⟩ := resetBox hW hP Fr.legal
  have hv1 : v < 1 / 2 := by have := hvc 1 (one_mem_caps β); linarith
  set P := physPoint β (-(t + v / β ^ J₀)) with hPdef
  set D := Fr.D0 (Nat.succ_pos ⌊β⌋₊) with hD
  -- the margin to the caps
  obtain ⟨Hc, hHc⟩ : ∃ Hc : ℕ, ∀ m : ℕ, Hc ≤ m → ∀ j, ∀ c ∈ caps β,
      2 * v + I j / β ^ m ≤ c := by
    have hfin := caps_finite hP
    obtain ⟨γ, hγ, hγle⟩ := exists_pos_le (hfin.toFinset.image fun c => c - 2 * v) (by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      have := hvc c (hfin.mem_toFinset.1 hc)
      linarith)
    obtain ⟨Hc, hHc⟩ := pow_unbounded_of_one_lt ((∑ j, (I j : ℝ)) / γ) hβ
    refine ⟨Hc, fun m hm j c hc => ?_⟩
    have h1 := hγle (c - 2 * v) (Finset.mem_image.2 ⟨c, hfin.mem_toFinset.2 hc, rfl⟩)
    have hIj : (I j : ℝ) ≤ ∑ j, (I j : ℝ) :=
      Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
    have hpm : β ^ Hc ≤ β ^ m := pow_le_pow_right₀ hβ.le hm
    have h2 : ∑ j, (I j : ℝ) < γ * β ^ Hc := by rwa [div_lt_iff₀ hγ, mul_comm] at hHc
    have h3 : (I j : ℝ) / β ^ m ≤ γ := by
      rw [div_le_iff₀ (pow_pos hβ0 _)]; nlinarith
    linarith
  -- the error budget
  set η : ℝ := ε / (3 * (1 + 8 * B)) with hηdef
  have hη : 0 < η := by positivity
  -- the lower trials
  set Hlow := J₀ + L + K + zl + Hc with hHlow
  obtain ⟨εl, T, lev, k, θ, hεl, hεlb, hlev, N0, hlow⟩ := lowerApprox hW hP hint Fr tab hB0 hB I L
    (a := a) (by omega) K J₀ hεb hv hv1 htZ hη Hlow
  set Lmax := ∑ i, lev i with hLmax
  have hlevle : ∀ i, lev i ≤ Lmax := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  -- the upper trials
  set εu := min εb (1 / 2) with hεu
  obtain ⟨T', g0', H0', C', hcount⟩ := trials_count_le hβ (a := (a : ℝ)) (by positivity) P
    (lt_min hεb (by norm_num)) (min_le_right _ _) hη
  obtain ⟨δ, hδ, hsp⟩ := exists_spacing hP
  set W := T' * g0' + J₀ + K + zl with hWdef
  set cs : ℝ := min η (η / (|C'| + 1)) with hcs
  have hcs0 : 0 < cs := lt_min hη (by positivity)
  set Cch : ℝ := ((a : ℝ) + 1) * ((2 * a * β ^ (W + 1) / cs + 1) / δ + 1) with hCch
  have hCch0 : 0 ≤ Cch := by positivity
  set J := ⌈3 * B * Cch / ε⌉₊ + 1 with hJdef
  have hJ : 0 < J := Nat.succ_pos _
  refine ⟨k, θ, B, J, ?_⟩
  set Hneed := W + Lmax + H0' with hHneed
  rw [Filter.eventually_atTop]
  refine ⟨max N0 (max (⌈β ^ (Hneed + 1) / cs⌉₊ + 1) (⌈3 * (2 * B + B * Cch) / ε⌉₊ + 1)),
    fun N hN b => ?_⟩
  have hN0 : N0 ≤ N := le_of_max_le_left hN
  have hN1 : ⌈β ^ (Hneed + 1) / cs⌉₊ + 1 ≤ N := le_trans (le_max_left _ _) (le_of_max_le_right hN)
  have hN2 : ⌈3 * (2 * B + B * Cch) / ε⌉₊ + 1 ≤ N :=
    le_trans (le_max_right _ _) (le_of_max_le_right hN)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hcsN : β ^ (Hneed + 1) ≤ cs * N := by
    have h1 := Nat.le_ceil (β ^ (Hneed + 1) / cs)
    have h2 : ((⌈β ^ (Hneed + 1) / cs⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast (show _ ≤ N by omega)
    rw [div_le_iff₀ hcs0] at h1
    nlinarith
  have hcsN1 : 1 ≤ cs * N := le_trans (one_le_pow₀ hβ.le) hcsN
  obtain ⟨Hm, hHm1, hHm2⟩ := exists_nat_pow_near hcsN1 hβ
  have hHm : Hneed ≤ Hm := by
    have h1 := lt_of_le_of_lt hcsN hHm2
    have h2 := (pow_lt_pow_iff_right₀ hβ).1 h1
    omega
  set Λ' := Hm - W with hΛ'
  set lev' : Fin T' → ℕ := fun i => Λ' + J₀ + K + zl + (i : ℕ) * g0' with hlev'
  have hgap' : ∀ i j : Fin T', i < j → lev' i + g0' ≤ lev' j := by
    intro i j hij
    simp only [hlev']
    have : (i : ℕ) + 1 ≤ j := hij
    nlinarith
  have hH0' : ∀ i, H0' ≤ lev' i := fun i => by simp only [hlev']; omega
  have hlevm : ∀ i, lev' i ≤ Hm := by
    intro i
    simp only [hlev']
    have : (i : ℕ) * g0' ≤ T' * g0' := Nat.mul_le_mul_right _ i.isLt.le
    omega
  have hup := hcount lev' hgap' hH0' Hm hlevm N (b : ℝ)
  set Eup := (range N).filter (fun n : ℕ =>
    ∀ i, ∃ j, εu ≤ dZ (-(((a : ℝ) * n + b) / β ^ lev' i) * eta β j - P j)) with hEup
  set Good : ℕ → Prop := fun n => β ^ Hm ≤ ((a * n + b : ℕ) : ℝ) with hGood
  set Ch := (range N).filter (fun n => ¬ UpperAgree β (fun _ : Fin 1 => a) Λ' (a * n + b))
    with hCh
  obtain ⟨Bad, hBadc, hpass, happrox⟩ := hlow N hN0 b
  choose Af hAfB hAfT hAfE using happrox
  -- the representation at good inputs
  have hrb' : ∀ x : ℝ, 0 ≤ x → ∀ h : ℕ, J₀ ≤ h → ∀ c : Fin (dimP β) → ℤ,
      (∀ k, |physPoint β (-(x / β ^ h)) k - P k - c k| < εl) →
      Yh β x (h - J₀) = β ^ J₀ * (t - ∑ k, (c k : ℝ) * β ^ (k : ℕ)) ∧
      v / 2 < rh β x (h - J₀) ∧ rh β x (h - J₀) < 2 * v ∧
      ∀ j (hj : j < (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).length),
        dg β (rh β x (h - J₀)) j = (List.replicate K 0 ++ (Fr.z.map Fin.val).reverse).get ⟨j, hj⟩ :=
    fun x hx h hJh c hc => hrb x hx h hJh c (fun k => (hc k).trans_le hεlb)
  have happ : ∀ n < N, n ∉ Bad ∪ Eup → Good n →
      ‖orbitTable Fr tab I L (a * n + b) -
        trigPoly (Af (upData Fr L Λ' (a * n + b)).1 (upData Fr L Λ' (a * n + b)).2) θ n‖ ≤ η := by
    intro n hn hnB hGn
    rw [Finset.mem_union, not_or] at hnB
    set u := a * n + b with hu
    have htop : Hm < topPlace β (u : ℝ) := lt_topPlace_of_pow_le hβ hGn
    -- the upper reset
    have hnE : ¬ ∀ i, ∃ j, εu ≤ dZ (-(((a : ℝ) * n + b) / β ^ lev' i) * eta β j - P j) :=
      fun h => hnB.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, h⟩)
    push Not at hnE
    obtain ⟨i', hi'⟩ := hnE
    have hzat := z_at_of_box hβ Fr hrb (u := u) (h := lev' i') (by simp only [hlev']; omega)
      (by simp only [hlev']; omega) (fun k => by
        have e : physPoint β (-((u : ℝ) / β ^ lev' i')) k =
            -(((a : ℝ) * n + b) / β ^ lev' i') * eta β k := by
          simp only [physPoint, hu]; push_cast; ring
        rw [e]
        exact (hi' k).trans_le (min_le_left _ _))
    have hR0 : lev' i' - J₀ - K - zl = Λ' + (i' : ℕ) * g0' := by simp only [hlev']; omega
    rw [hR0] at hzat
    obtain ⟨hzR, hΛR, hRle⟩ := resetAbove_spec Fr hzat
    have htrial : trialPt β D lev (a : ℝ) (b : ℝ) n =
        fun x => physPoint β (-((u : ℝ) / ((D : ℝ) * β ^ lev x.1))) x.2 := by
      funext x
      simp only [trialPt, hu]
      push_cast
      rfl
    obtain ⟨i0, hi0⟩ := hpass n hn hnB.1
    have hrep := orbitTable_eq_tableFun hW hP Fr tab I L htZ hrb' lev
      (fun i => by have := hlev i; omega) (fun i => by have := hlev i; omega)
      (fun i j c hc => hHc _ (by have := hlev i; omega) j c hc) (u := u)
      (R := resetAbove Fr Λ' u)
      (fun i => by have := hlevle i; omega)
      (by have := hlevm i'; have := le_max_right L (topPlace β (u : ℝ)); omega) hzR
      ⟨i0, by rw [htrial] at hi0; exact hi0⟩
    have hA := hAfE (upData Fr L Λ' u).1 (upData Fr L Λ' u).2 n hn hnB.1
    rw [htrial] at hA
    rw [hrep]
    exact hA
  -- the change points of the upper data
  have hstep : ∀ m < N, m ∉ Ch → Good m →
      upData Fr L Λ' (a * (m + 1) + b) = upData Fr L Λ' (a * m + b) := by
    intro m hm hmC hGm
    have hag : UpperAgree β (fun _ : Fin 1 => a) Λ' (a * m + b) := by
      by_contra h
      exact hmC (Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, h⟩)
    have htop : Hm < topPlace β ((a * m + b : ℕ) : ℝ) := lt_topPlace_of_pow_le hβ hGm
    refine upData_congr hβ Fr L (by omega) fun i hi => ?_
    have := hag 0 i hi
    rwa [show a * m + b + a = a * (m + 1) + b by ring] at this
  have hGmono : ∀ m m', m ≤ m' → Good m → Good m' := by
    intro m m' hmm' hGm
    refine le_trans hGm ?_
    exact_mod_cast (show a * m + b ≤ a * m' + b from Nat.add_le_add_right
      (Nat.mul_le_mul_left _ hmm') _)
  -- the exceptional inputs
  have hE0 : (((range N).filter fun n => ¬ Good n).card : ℝ) ≤ η * N + 1 := by
    have hsub : (range N).filter (fun n => ¬ Good n) ⊆ range (⌊η * N⌋₊ + 1) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_range, Nat.lt_succ_iff]
      refine Nat.le_floor ?_
      have h1 : ((a * n + b : ℕ) : ℝ) < β ^ Hm := lt_of_not_ge hn.2
      have h2 : (n : ℝ) ≤ ((a * n + b : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ a * n + b by nlinarith)
      have h3 : cs ≤ η := min_le_left _ _
      nlinarith
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    have h4 : ((⌊η * N⌋₊ : ℕ) : ℝ) ≤ η * N := Nat.floor_le (by positivity)
    have h5 : (((range N).filter fun n => ¬ Good n).card : ℝ) ≤ ((⌊η * N⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h5
    linarith
  have hEup : (Eup.card : ℝ) ≤ 2 * (η * N) := by
    have h1 : C' * β ^ Hm ≤ η * N := by
      have h2 : C' ≤ |C'| := le_abs_self _
      have h3 : cs ≤ η / (|C'| + 1) := min_le_right _ _
      have h4 : β ^ Hm ≤ η / (|C'| + 1) * N := le_trans hHm1 (by nlinarith)
      have h5 : |C'| * (η / (|C'| + 1)) ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg C']
      have h6 : 0 ≤ β ^ Hm := (pow_pos hβ0 _).le
      calc C' * β ^ Hm ≤ |C'| * β ^ Hm := mul_le_mul_of_nonneg_right h2 h6
        _ ≤ |C'| * (η / (|C'| + 1) * N) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = |C'| * (η / (|C'| + 1)) * N := by ring
        _ ≤ η * N := mul_le_mul_of_nonneg_right h5 (by positivity)
    have := hup
    simp only [hEup] at this ⊢
    linarith
  have hX : (((range N).filter fun n => n ∈ Bad ∪ Eup ∨ ¬ Good n).card : ℝ) ≤
      4 * (η * N) + 1 := by
    have hsub : (range N).filter (fun n => n ∈ Bad ∪ Eup ∨ ¬ Good n) ⊆
        (Bad ∪ Eup) ∪ (range N).filter (fun n => ¬ Good n) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rcases hn.2 with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hn.1, h⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Bad ∪ Eup) ((range N).filter fun n => ¬ Good n)
    have h3 := Finset.card_union_le Bad Eup
    have h4 : (((range N).filter fun n => n ∈ Bad ∪ Eup ∨ ¬ Good n).card : ℝ) ≤
        Bad.card + Eup.card + ((range N).filter fun n => ¬ Good n).card := by
      exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_right h3 _))
    linarith
  have hChc : (Ch.card : ℝ) ≤ Cch := by
    have h1 := card_disagree_le hβ hδ hsp ha (fun _ : Fin 1 => a) Λ' N b Ch (fun n hn => by
      rw [Finset.mem_filter] at hn
      exact ⟨Finset.mem_range.1 hn.1, hn.2⟩)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at h1
    refine h1.trans ?_
    have hΛW : Λ' + (W + 1) = Hm + 1 := by omega
    have hpos : 0 < β ^ Λ' := pow_pos hβ0 _
    have hkey : ((a : ℝ) * N + a) / β ^ Λ' ≤ 2 * a * β ^ (W + 1) / cs := by
      rw [div_le_div_iff₀ hpos hcs0]
      have h2 : β ^ (W + 1) * β ^ Λ' = β ^ (Hm + 1) := by rw [← pow_add]; congr 1; omega
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have h3a : (a : ℝ) * N + a ≤ 2 * a * N := by nlinarith
      have h3 : ((a : ℝ) * N + a) * cs ≤ 2 * a * (cs * N) := by
        calc ((a : ℝ) * N + a) * cs ≤ (2 * a * N) * cs := mul_le_mul_of_nonneg_right h3a hcs0.le
          _ = 2 * a * (cs * N) := by ring
      have h4 : 2 * a * (cs * N) ≤ 2 * a * β ^ (Hm + 1) :=
        mul_le_mul_of_nonneg_left hHm2.le (by positivity)
      calc ((a : ℝ) * N + a) * cs ≤ 2 * a * (cs * N) := h3
        _ ≤ 2 * a * β ^ (Hm + 1) := h4
        _ = 2 * a * β ^ (W + 1) * β ^ Λ' := by rw [← h2]; ring
    have h5 : ((((a : ℝ) * N + a) / β ^ Λ' + 1) / δ + 1) ≤
        ((2 * a * β ^ (W + 1) / cs + 1) / δ + 1) := by
      gcongr
    have h6 : (0 : ℝ) ≤ a + 1 := by positivity
    have := mul_le_mul_of_nonneg_left h5 h6
    simpa [hCch] using this
  obtain ⟨c, A, hc, hc0, hcJ, hAB, hAT, hsum⟩ := blocks_assembly θ hB0 hη.le N J hJ
    (fun n => orbitTable Fr tab I L (a * n + b)) (fun n => norm_orbitTable_le Fr tab hB I L _)
    (fun n => upData Fr L Λ' (a * n + b)) (fun x => Af x.1 x.2) (fun x j => hAfB x.1 x.2 j)
    (fun x n => hAfT x.1 x.2 n) (Bad ∪ Eup) Ch Good hGmono hstep happ hX
  refine ⟨c, A, hc, hc0, hcJ, hAB, hAT, hsum.trans ?_⟩
  -- the final arithmetic
  have hJr : 3 * B * Cch / ε < J := by
    have := Nat.le_ceil (3 * B * Cch / ε)
    simp only [hJdef]; push_cast; linarith
  have hBC : B * Cch ≤ ε * J / 3 := by
    rw [div_lt_iff₀ hε] at hJr; linarith
  have hNε : 3 * (2 * B + B * Cch) / ε < N := by
    have h1 := Nat.le_ceil (3 * (2 * B + B * Cch) / ε)
    have h2 : ((⌈3 * (2 * B + B * Cch) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN2
    push_cast at h2
    linarith
  rw [div_lt_iff₀ hε] at hNε
  have hJr' : (0 : ℝ) < J := by exact_mod_cast hJ
  have e1 : η * (1 + 8 * B) = ε / 3 := by rw [hηdef]; field_simp
  have hCh1 : B * Ch.card * (N / J + 1) ≤ B * Cch * (N / J + 1) := by
    have : (0 : ℝ) ≤ N / J + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hChc hB0
    nlinarith
  have hCh2 : B * Cch * (N / J) ≤ ε * N / 3 := by
    rw [mul_div_assoc', div_le_iff₀ hJr']
    nlinarith
  nlinarith

end

end GelfondSarnak.Pisot
