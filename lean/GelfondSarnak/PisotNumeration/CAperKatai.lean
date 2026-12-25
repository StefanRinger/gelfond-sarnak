import GelfondSarnak.Morphic.TransferAssembly

/-!
# The uniform finite-prime form of Kátai's argument (Paper, `a:katai`)

Paper, `a:katai` (appendices/tools.tex): if `|b_X(n)| ≤ 1` for `n ≤ X` (possibly with
additional parameters) and for distinct fixed primes `p, p'` above a fixed threshold
`∑_{m ≤ X/max(p,p')} b_X(pm) conj(b_X(p'm)) = o_{p,p'}(X)` uniformly in the parameters, then
`∑_{n ≤ X} u(n) b_X(n) = o(X)` uniformly in the parameters for every bounded multiplicative `u`.

The proof is the paper's: apply `Morphic.prime_transfer` (`a:prime-transfer`) to
`w = b_X 1_{[1,X]}` for a fixed finite set of allowed primes, bound `A_X ≤ 1`,
`R_X ≤ ∑ p⁻² ≤ 2`, `D_X ≤ V`, `E_X = o(1)`, and then enlarge the prime set using the
divergence of `∑ 1/p` (`Morphic.exists_primes_primeV_ge`).

The scale `X` is a natural number `N`; the parameters form an arbitrary type `ι`.
-/

set_option autoImplicit false

namespace GelfondSarnak.PisotNumeration

open Filter Topology Finset GelfondSarnak.Morphic
open scoped BigOperators ComplexConjugate

noncomputable section

/-- `A_N ≤ 1` for a one-bounded window. -/
theorem caperK_ptA_le {N : ℕ} {w : ℕ → ℂ} (hw : ∀ n ∈ Finset.Icc 1 N, ‖w n‖ ≤ 1) :
    ptA N w ≤ 1 := by
  unfold ptA
  rw [Real.sqrt_le_one]
  have h1 : ∑ n ∈ Finset.Icc 1 N, ‖w n‖ ^ 2 ≤ N := by
    calc ∑ n ∈ Finset.Icc 1 N, ‖w n‖ ^ 2 ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
          Finset.sum_le_sum fun n hn => by
            have := hw n hn
            have h0 := norm_nonneg (w n)
            nlinarith
      _ = N := by simp
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0; simp
  · have hN : (0 : ℝ) < N := by exact_mod_cast h0
    calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖w n‖ ^ 2 ≤ (N : ℝ)⁻¹ * N :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ hN.ne'

/-- `R_N ≤ ∑_{p ∈ 𝓟} p⁻²` for a one-bounded `w`. -/
theorem caperK_ptR_le (Ps : Finset ℕ) {N : ℕ} {w : ℕ → ℂ} (hw : ∀ n ∈ Finset.Icc 1 N, ‖w n‖ ≤ 1) :
    ptR Ps N w ≤ primeS2 Ps := by
  unfold ptR primeS2
  refine Finset.sum_le_sum fun p _ => ?_
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0; simp
  have hN : (0 : ℝ) < N := by exact_mod_cast h0
  have h1 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n), ‖w n‖ ≤
      (((Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n)).card : ℝ) := by
    calc _ ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n), (1 : ℝ) :=
          Finset.sum_le_sum fun n hn => hw n (Finset.mem_filter.mp hn).1
      _ = _ := by simp
  rw [card_filter_dvd_Icc] at h1
  have h2 := natDiv_le N (p ^ 2)
  calc (N : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ^ 2 ∣ n), ‖w n‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) / ((p ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = ((p ^ 2 : ℕ) : ℝ)⁻¹ := by field_simp

/-- `D_N ≤ V` for a one-bounded `w`. -/
theorem caperK_ptD_le (Ps : Finset ℕ) {N : ℕ} {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ ≤ 1) :
    ptD Ps N w ≤ primeV Ps := by
  unfold ptD primeV
  refine Finset.sum_le_sum fun p _ => ?_
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0; simp
  have hN : (0 : ℝ) < N := by exact_mod_cast h0
  have h1 : ∑ m ∈ Finset.Icc 1 (N / p), ‖w (p * m)‖ ^ 2 ≤ ((N / p : ℕ) : ℝ) := by
    calc _ ≤ ∑ _m ∈ Finset.Icc 1 (N / p), (1 : ℝ) :=
          Finset.sum_le_sum fun m _ => by
            have := hw (p * m)
            have h0 := norm_nonneg (w (p * m))
            nlinarith
      _ = _ := by simp
  have h2 := natDiv_le N p
  calc (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (N / p), ‖w (p * m)‖ ^ 2
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ ≤ (p : ℝ)⁻¹ := by
        rcases Nat.eq_zero_or_pos p with hp | hp
        · subst hp; simp
        · have : (0 : ℝ) < p := by exact_mod_cast hp
          rw [le_iff_eq_or_lt]; left; field_simp

/-- The final scalar inequality: `V x ≤ K √(V+1) + 2K + K √(V+2)` and `V ≥ (8K/ε)² + 1` give
`x ≤ ε`. -/
theorem caperK_scalar {x K V ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (hV : (8 * K / ε) ^ 2 + 1 ≤ V)
    (h : V * x ≤ K * Real.sqrt (V + 1) + 2 * K + K * Real.sqrt (V + 2)) : x ≤ ε := by
  have hV1 : 1 ≤ V := le_trans (by nlinarith [sq_nonneg (8 * K / ε)]) hV
  have hV0 : 0 < V := by linarith
  set s := Real.sqrt V with hs
  have hsV : s ^ 2 = V := Real.sq_sqrt hV0.le
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hV1
  have h2 : Real.sqrt (V + 2) ≤ 2 * s := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1 : Real.sqrt (V + 1) ≤ 2 * s := (Real.sqrt_le_sqrt (by linarith)).trans h2
  have hsK : 8 * K / ε ≤ s := by
    rw [hs]
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hb : V * x ≤ 6 * K * s := by
    have := mul_le_mul_of_nonneg_left h1 hK
    have := mul_le_mul_of_nonneg_left h2 hK
    nlinarith
  have hx : s * x ≤ 6 * K := by
    have e : s * (s * x) = V * x := by rw [← hsV]; ring
    have : s * (s * x) ≤ s * (6 * K) := by rw [e]; linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h8K : 8 * K ≤ s * ε := by
    have := (div_le_iff₀ hε).mp hsK
    linarith
  by_contra hcon
  replace hcon := not_le.mp hcon
  have : s * ε < s * x := mul_lt_mul_of_pos_left hcon (by linarith)
  nlinarith

/-- `E_N ≤ |𝓟|² δ` when every pair correlation is at most `δ N`. -/
theorem caperK_ptE_le (Ps : Finset ℕ) {N : ℕ} (hN : 0 < N) {w : ℕ → ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (h : ∀ p ∈ Ps, ∀ q ∈ Ps, p < q →
      ‖∑ m ∈ Finset.Icc 1 (N / max p q), w (p * m) * conj (w (q * m))‖ ≤ δ * N) :
    ptE Ps N w ≤ (Ps.card : ℝ) ^ 2 * δ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : ∀ p ∈ Ps, ∀ q ∈ Ps.filter (fun q => p < q),
      ‖(N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 (N / max p q), w (p * m) * conj (w (q * m))‖ ≤ δ := by
    intro p hp q hq
    obtain ⟨hq, hpq⟩ := Finset.mem_filter.mp hq
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hNr, mul_comm]
    exact h p hp q hq hpq
  unfold ptE
  calc _ ≤ ∑ p ∈ Ps, ∑ _q ∈ Ps.filter (fun q => p < q), δ :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hδ p hp q hq
    _ ≤ ∑ _p ∈ Ps, (Ps.card : ℝ) * δ := Finset.sum_le_sum fun p _ => by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hδ0
    _ = (Ps.card : ℝ) ^ 2 * δ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Paper: a:katai (uniform finite-prime form of Kátai's argument). Let `b_N(n)`, depending
on additional parameters `i : ι`, satisfy `|b_N(n)| ≤ 1` for `1 ≤ n ≤ N`, and suppose that for
distinct primes `p, p'` above a fixed threshold `p₀`
`∑_{m ≤ N/max(p,p')} b_N(pm) conj(b_N(p'm)) = o_{p,p'}(N)` uniformly in `i`. Then
`∑_{n ≤ N} u(n) b_N(n) = o(N)` uniformly in `i` for every bounded multiplicative `u`
(multiplicative on coprime arguments), with no aperiodicity requirement. -/
theorem caper_katai {ι : Type*} (b : ℕ → ι → ℕ → ℂ)
    (hb : ∀ N i n, n ∈ Finset.Icc 1 N → ‖b N i n‖ ≤ 1) (p₀ : ℕ)
    (hpair : ∀ p p' : ℕ, p.Prime → p'.Prime → p₀ < p → p₀ < p' → p ≠ p' →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ i : ι,
        ‖∑ m ∈ Finset.Icc 1 (N / max p p'), b N i (p * m) * conj (b N i (p' * m))‖ ≤ ε * N)
    {u : ℕ → ℂ} (hu : CoprimeMultiplicative u) (hub : BoundedSeq u) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ i : ι,
      ‖∑ n ∈ Finset.Icc 1 N, u n * b N i n‖ ≤ ε * N := by
  intro ε hε
  obtain ⟨C₀, hC₀⟩ := hub
  set C : ℝ := max 1 C₀ with hCdef
  have hC : 1 ≤ C := le_max_left _ _
  have huC : ∀ n, ‖u n‖ ≤ C := fun n => (hC₀ n).trans (le_max_right _ _)
  set K : ℝ := C + C ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨Ps, hPs, hMV⟩ := exists_primes_primeV_ge p₀ ((8 * K / ε) ^ 2 + 1)
  set V := primeV Ps with hV
  set J : ℝ := (Ps.card : ℝ) with hJ
  set δ : ℝ := 1 / (J ^ 2 + 1) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hJδ : J ^ 2 * δ ≤ 1 := by
    rw [hδ, mul_one_div, div_le_one (by positivity)]; linarith
  -- the finitely many pair estimates
  have hpairs : ∀ᶠ N : ℕ in atTop, ∀ p ∈ Ps, ∀ q ∈ Ps, p < q → ∀ i : ι,
      ‖∑ m ∈ Finset.Icc 1 (N / max p q), b N i (p * m) * conj (b N i (q * m))‖ ≤ δ * N := by
    rw [Filter.eventually_all_finset]
    intro p hp
    rw [Filter.eventually_all_finset]
    intro q hq
    by_cases hpq : p < q
    · have hδpos : 0 < δ := by positivity
      filter_upwards [hpair p q (hPs p hp).1 (hPs q hq).1 (hPs p hp).2 (hPs q hq).2 hpq.ne δ
        hδpos] with N hN _ i using hN i
    · exact Filter.Eventually.of_forall fun N h => absurd h hpq
  have hlarge : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ J ^ 2 + 2 * J * V ≤ N := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop ⌈J ^ 2 + 2 * J * V⌉₊] with N h1 h2
    exact ⟨h1, (Nat.ceil_le.mp h2)⟩
  filter_upwards [hpairs, hlarge] with N hNp ⟨hN1, hNJ⟩ i
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  set w : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 N then b N i n else 0 with hw
  have hw0 : ∀ n, n ∉ Finset.Icc 1 N → w n = 0 := fun n hn => by simp only [hw, hn, ↓reduceIte]
  have hw1 : ∀ n, ‖w n‖ ≤ 1 := fun n => by
    by_cases hn : n ∈ Finset.Icc 1 N
    · simp only [hw, hn, ↓reduceIte]; exact hb N i n hn
    · simp only [hw, hn, ↓reduceIte, norm_zero, zero_le_one]
  have hpt := prime_transfer Ps (fun p hp => (hPs p hp).1) hN1 hC hu huC hw0
  have hsum : ∑ n ∈ Finset.Icc 1 N, u n * w n = ∑ n ∈ Finset.Icc 1 N, u n * b N i n :=
    Finset.sum_congr rfl fun n hn => by simp only [hw, hn, ↓reduceIte]
  rw [hsum] at hpt
  -- the four parameters
  have hA := caperK_ptA_le (N := N) (w := w) fun n _ => hw1 n
  have hR := (caperK_ptR_le Ps (N := N) (w := w) fun n _ => hw1 n).trans
    (primeS2_le_two Ps fun p hp => (hPs p hp).1.pos)
  have hD := caperK_ptD_le Ps (N := N) hw1
  have hE : ptE Ps N w ≤ 1 := by
    refine (caperK_ptE_le Ps hN1 hδ0 fun p hp q hq hpq => ?_).trans hJδ
    have hmax : ∀ m ∈ Finset.Icc 1 (N / max p q), w (p * m) * conj (w (q * m)) =
        b N i (p * m) * conj (b N i (q * m)) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      have hp0 := (hPs p hp).1.pos
      have hq0 := (hPs q hq).1.pos
      have hle : ∀ r, 0 < r → r ≤ max p q → r * m ∈ Finset.Icc 1 N := by
        intro r hr hrm
        refine Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hr.ne' (by omega)), ?_⟩
        calc r * m ≤ max p q * (N / max p q) := Nat.mul_le_mul hrm hm2
          _ ≤ N := Nat.mul_div_le N _
      simp only [hw, hle p hp0 (le_max_left _ _), hle q hq0 (le_max_right _ _), ↓reduceIte]
    rw [Finset.sum_congr rfl hmax]
    exact hNp p hp q hq hpq i
  -- assemble
  have hsq : Real.sqrt (V + ((Ps.card : ℝ) ^ 2 + 2 * Ps.card * V) / N) ≤ Real.sqrt (V + 1) := by
    refine Real.sqrt_le_sqrt ?_
    have : ((Ps.card : ℝ) ^ 2 + 2 * Ps.card * V) / N ≤ 1 := by
      rw [div_le_one hNr]; exact hNJ
    linarith
  have hbound : V * ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, u n * b N i n‖ ≤
      K * Real.sqrt (V + 1) + 2 * K + K * Real.sqrt (V + 2) := by
    refine hpt.trans ?_
    have hC0 : 0 ≤ C := by linarith
    have hA0 : 0 ≤ ptA N w := Real.sqrt_nonneg _
    have t1 : C * ptA N w * Real.sqrt (V + ((Ps.card : ℝ) ^ 2 + 2 * Ps.card * V) / N) ≤
        K * Real.sqrt (V + 1) := by
      calc C * ptA N w * Real.sqrt (V + ((Ps.card : ℝ) ^ 2 + 2 * Ps.card * V) / N)
          ≤ C * 1 * Real.sqrt (V + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA hC0) hsq (Real.sqrt_nonneg _) (by linarith)
        _ ≤ K * Real.sqrt (V + 1) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
    have t2 : (C + C ^ 2) * ptR Ps N w ≤ 2 * K := by
      rw [← hK, mul_comm 2 K]; exact mul_le_mul_of_nonneg_left hR hK0
    have t3 : C ^ 2 * Real.sqrt (ptD Ps N w + 2 * ptE Ps N w) ≤ K * Real.sqrt (V + 2) := by
      refine mul_le_mul (by nlinarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) hK0
    linarith
  have hx := caperK_scalar hK0 hε hMV hbound
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hNr] at hx
  linarith

end

end GelfondSarnak.PisotNumeration
