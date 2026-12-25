import GelfondSarnak.PisotNumeration.CSampTransAux

/-!
# The weighted translation `c:weighted-translation`

Paper, proof of Proposition `c:arithmetic-sampling`, equation `c:weighted-translation`, in
the abstract form of Table `c:row-parameter-table`:
for any `|F| ≤ 1` and any interval `J = [A₀, A₀ + L)` of length `L ≤ Y`,
`(1/Y) ∑_{y∈J} F(y) = (1/Y) ∑*_{y∈J} 𝔼_{u∈[U]} 𝒲(y,u) 𝔼_{x∈[⌊N²⌋], t∈[T]} F(y + x + D u t)
  + O(N^{−2})`,
where the star omits the bad rows `y` (those failing `c:row-independence`, assumed to number
`O(Y N^{−10K})` in `J`), under the table bounds `D ≤ N²`, `T ≤ N`, `U ≥ N^{K^{11}}` and
`N^K(N² + DUT) ≤ C_t N^{−2} Y`. The resulting positive measure on `(y, u)` (mass
`𝒲(y,u)/(YU)`) has total mass at most two. (`[U] = {1, …, U}` does not contain `u = 0`.)

Proof: "first insert the mean weight by `c:reserved-row-law`; translate the entire weighted
product, not just `F`; pay endpoint cost `O(N^K Y^{3τ−1})`; and use the preceding difference
bound and the mean of `𝒲₂`". This is `Transfer.weighted_translation_with_exceptions` with
the reserved-row law `csamp_reserved_row_law` and the movement bound `csamp_rowWeight_move`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer GelfondSarnak.Parameters Filter

/-- The product of the three uniform laws, written as nested means. -/
theorem csamp_prod_complex_localMean (U N2 T D : ℕ) [Nonempty (Fin U)] [Nonempty (Fin N2)]
    [Nonempty (Fin T)] (Wt : ℤ → ℝ) (F : ℤ → ℂ) (y : ℤ) :
    ((FiniteLaw.uniform (Fin U)).prod ((FiniteLaw.uniform (Fin N2)).prod
        (FiniteLaw.uniform (Fin T)))).complex
      (fun i => (Wt ((i.1 : ℕ) + 1 : ℤ) : ℂ) *
        F (y + ((((i.2.1 : ℕ) + 1 : ℤ)) + (D : ℤ) * ((i.1 : ℕ) + 1 : ℤ) * ((i.2.2 : ℕ) + 1 : ℤ)))) =
      csampLocalMean U N2 T D Wt F y := by
  rw [FiniteLaw.prod_complex]
  unfold csampLocalMean
  rw [← csamp_uniform_complex_cupMean]
  congr 1
  funext u
  rw [FiniteLaw.prod_complex]
  dsimp only
  simp_rw [FiniteLaw.complex_const_mul]
  rw [← csamp_uniform_complex_cupMean]
  congr 2
  funext x
  rw [← csamp_uniform_complex_cupMean]
  congr 1
  funext t
  congr 1
  ring

/-- The `u`-marginal of the product law. -/
theorem csamp_prod_real_fst (U N2 T : ℕ) [Nonempty (Fin U)] [Nonempty (Fin N2)]
    [Nonempty (Fin T)] (f : ℤ → ℝ) :
    ((FiniteLaw.uniform (Fin U)).prod ((FiniteLaw.uniform (Fin N2)).prod
        (FiniteLaw.uniform (Fin T)))).real (fun i => f ((i.1 : ℕ) + 1 : ℤ)) = cupRealMean U f := by
  rw [FiniteLaw.prod_real]
  simp only [FiniteLaw.real_const]
  exact csamp_uniform_real_cupRealMean U f

/-- Paper: c:weighted-translation (with the positive measure of total mass at most two),
in the abstract form of Table c:row-parameter-table, for the monomial rows of `CSampRows`
with at most two groups. -/
theorem csamp_weighted_translation (r A B K s : ℕ) (hA : 20 ≤ A) (hs : 1 ≤ s)
    (hK : 10 ^ 6 * (r + 1) * (A + B + s + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) {Cb Ct : ℝ}
    (hCb : 0 ≤ Cb) (hCt : 0 ≤ Ct) :
    ∃ C N₀ : ℝ, 0 ≤ C ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (g : ℕ), g ≤ 2 → ∀ (lset : Finset ℕ) (α : Fin r → ℝ) (mm : Fin g → ℤ)
        (Y : ℝ) (A₀ : ℤ) (L : ℕ), (L : ℝ) ≤ Y →
      ∀ U T D : ℕ, N ^ ((K : ℝ) ^ 11) ≤ U → 1 ≤ T → 1 ≤ D → (D : ℝ) ≤ N ^ 2 → (T : ℝ) ≤ N →
        N ^ (K : ℝ) * (N ^ 2 + D * U * T) ≤ Ct * N ^ (-2 : ℝ) * Y →
      ∀ bad : Finset ℤ,
        (((Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad)).card : ℝ) ≤
          Cb * Y * N ^ (-(10 * (K : ℝ))) →
        (∀ n < L, A₀ + n ∉ bad → CSampRowIndep g r s lset α mm N K ((A₀ + n : ℤ) : ℝ)) →
      ∀ F : ℤ → ℂ, (∀ z, ‖F z‖ ≤ 1) →
        ‖(Y : ℂ)⁻¹ * intervalSum A₀ L F - (Y : ℂ)⁻¹ *
            ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
              csampLocalMean U ⌊N ^ 2⌋₊ T D
                (fun u => csampRowWeight g r s lset 1 N A α mm ((A₀ + n : ℤ) : ℝ) u) F
                (A₀ + n)‖ ≤ C * N ^ (-2 : ℝ) ∧
        Y⁻¹ * ∑ n ∈ (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad),
          cupRealMean U (fun u => csampRowWeight g r s lset 1 N A α mm ((A₀ + n : ℤ) : ℝ) u)
          ≤ 2 := by
  obtain ⟨N₁, hres⟩ := csamp_reserved_row_law r A B K s hA hs hK
  obtain ⟨hk1, -, -, -, hk5⟩ := csamp_res_K_facts hs hK
  set nT : ℕ := s * (2 * r * (s + 1) ^ 2) with hnT
  set cm : ℝ := (s * (s + 1) : ℝ) * 4 ^ s with hcm
  set cE : ℝ := (nT : ℝ) * 6 ^ nT * cm with hcE
  have hA' : (3 : ℝ) - A < 0 := by
    have : (20 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have hA'' : (3 : ℝ) - A < -2 := by
    have : (20 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have ev := (eventually_ge_atTop (4 : ℝ)).and <| (eventually_ge_atTop N₁).and <|
    (csamp_ev_mul_le (3 * cm) (p := 3 - (A : ℝ)) (q := 0) hA').and <|
    csamp_ev_mul_le cE hA''
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ev
  refine ⟨3 + 4 * Cb + 2 * Ct, N₀, by positivity, fun N hN g hg lset α mm Y A₀ L hLY U T D hU
    hT1 hD1 hDN hTN hbudget bad hbad hindep F hF => ?_⟩
  obtain ⟨hN4, hNN₁, hε3, hεE⟩ := hN₀ N hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  rw [Real.rpow_zero] at hε3
  have hεm : cm * N ^ (3 - (A : ℝ)) ≤ 1 / 3 := by linarith
  have hA3 : 3 ≤ A := by omega
  -- sizes
  set N2 : ℕ := ⌊N ^ 2⌋₊ with hN2
  have hN2le : (N2 : ℝ) ≤ N ^ 2 := Nat.floor_le (by positivity)
  have hN2pos : 1 ≤ N2 := by
    have : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN1
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have := Nat.floor_eq_zero.mp h0; linarith
  have hU1' : (1 : ℝ) ≤ U := (Real.one_le_rpow hN1 (by positivity)).trans hU
  have hU1 : 1 ≤ U := by exact_mod_cast hU1'
  haveI : Nonempty (Fin U) := ⟨⟨0, hU1⟩⟩
  haveI : Nonempty (Fin N2) := ⟨⟨0, hN2pos⟩⟩
  haveI : Nonempty (Fin T) := ⟨⟨0, hT1⟩⟩
  -- the weights
  set p := (FiniteLaw.uniform (Fin U)).prod ((FiniteLaw.uniform (Fin N2)).prod
    (FiniteLaw.uniform (Fin T))) with hp
  let W : ℤ → Fin U × Fin N2 × Fin T → ℝ := fun n i =>
    csampRowWeight g r s lset 1 N A α mm (n : ℝ) ((i.1 : ℕ) + 1 : ℤ)
  let W₂ : ℤ → Fin U × Fin N2 × Fin T → ℝ := fun n i =>
    csampRowWeight g r s lset 2 N A α mm (n : ℝ) ((i.1 : ℕ) + 1 : ℤ)
  let shift : Fin U × Fin N2 × Fin T → ℤ := fun i =>
    ((i.2.1 : ℕ) + 1 : ℤ) + (D : ℤ) * ((i.1 : ℕ) + 1 : ℤ) * ((i.2.2 : ℕ) + 1 : ℤ)
  set M : ℝ := N ^ (K : ℝ) with hM
  set ordC := csampConstrOrder (g := g) (r := r) (s := s) (lset := lset) with hordC
  have hord : ∀ R, ordC R ≤ s := fun R => csampRowOrder_le R.1
  have hcardT : Fintype.card (CSampTent ordC) ≤ nT :=
    (csamp_card_tent_le s ordC hord).trans (Nat.mul_le_mul_left s (csamp_card_constr_le hg))
  have hWle : ∀ cw : ℝ, 1 ≤ cw → ∀ y : ℝ, ∀ u : ℤ,
      csampRowWeight g r s lset cw N A α mm y u ≤ M := by
    intro cw hcw y u
    refine (csampWeight_le hcw hN1 A s ordC hord _ u).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    have : (A : ℝ) * s * (Fintype.card (CSampTent ordC) : ℝ) ≤ (A : ℝ) * s * nT :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcardT) (by positivity)
    exact this.trans (by exact_mod_cast hk1)
  have hW0 : ∀ cw : ℝ, 1 ≤ cw → ∀ y : ℝ, ∀ u : ℤ,
      0 ≤ csampRowWeight g r s lset cw N A α mm y u := fun cw hcw y u =>
    csampWeight_nonneg (by linarith) hN0 A ordC _ u
  -- the movement constant
  set ε : ℝ := (Fintype.card (CSampTent ordC) : ℝ) * 6 ^ Fintype.card (CSampTent ordC) *
    (cm * N ^ (3 - (A : ℝ))) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hεN : ε ≤ N ^ (-2 : ℝ) := by
    refine le_trans ?_ hεE
    rw [hεdef, hcE]
    have h6 : (6 : ℝ) ^ Fintype.card (CSampTent ordC) ≤ 6 ^ nT :=
      pow_le_pow_right₀ (by norm_num) hcardT
    have hc : (Fintype.card (CSampTent ordC) : ℝ) ≤ nT := by exact_mod_cast hcardT
    have hpos : 0 ≤ cm * N ^ (3 - (A : ℝ)) := by positivity
    calc (Fintype.card (CSampTent ordC) : ℝ) * 6 ^ Fintype.card (CSampTent ordC) *
          (cm * N ^ (3 - (A : ℝ)))
        ≤ (nT : ℝ) * 6 ^ nT * (cm * N ^ (3 - (A : ℝ))) := by gcongr
      _ = (nT : ℝ) * 6 ^ nT * cm * N ^ (3 - (A : ℝ)) := by ring
  -- the shift bound
  set Rs : ℝ := N ^ 2 + D * U * T with hRs
  have hshift : ∀ i, ((shift i).natAbs : ℝ) ≤ Rs := by
    intro i
    have hx : ((i.2.1 : ℕ) + 1 : ℝ) ≤ N ^ 2 := by
      have : (i.2.1 : ℕ) + 1 ≤ N2 := i.2.1.2
      exact (by exact_mod_cast this : ((i.2.1 : ℕ) + 1 : ℝ) ≤ N2).trans hN2le
    have hu : ((i.1 : ℕ) + 1 : ℝ) ≤ U := by exact_mod_cast i.1.2
    have ht : ((i.2.2 : ℕ) + 1 : ℝ) ≤ T := by exact_mod_cast i.2.2.2
    have hnn : 0 ≤ shift i := by positivity
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast hnn)]
    simp only [shift]
    push_cast
    have : (D : ℝ) * ((i.1 : ℕ) + 1) * ((i.2.2 : ℕ) + 1) ≤ D * U * T := by gcongr
    linarith
  -- the movement hypothesis
  have hmove : ∀ n i, |W (n + shift i) i - W n i| ≤ ε * W₂ n i := by
    intro n i
    have hx : |(((i.2.1 : ℕ) + 1 : ℤ) : ℝ)| ≤ N ^ 2 := by
      have : (i.2.1 : ℕ) + 1 ≤ N2 := i.2.1.2
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact (by exact_mod_cast this : ((i.2.1 : ℕ) + 1 : ℝ) ≤ N2).trans hN2le
    have hDt : |(((D : ℤ) * ((i.2.2 : ℕ) + 1 : ℤ) : ℤ) : ℝ)| ≤ N ^ 3 := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      have ht : ((i.2.2 : ℕ) + 1 : ℝ) ≤ N := (by exact_mod_cast i.2.2.2 : ((i.2.2 : ℕ) + 1 : ℝ) ≤ T).trans hTN
      calc (D : ℝ) * ((i.2.2 : ℕ) + 1) ≤ N ^ 2 * N := by gcongr
        _ = N ^ 3 := by ring
    have h := csamp_rowWeight_move (lset := lset) hN1 hA3 α mm (n : ℝ)
      ((i.2.1 : ℕ) + 1 : ℤ) D ((i.2.2 : ℕ) + 1 : ℤ) ((i.1 : ℕ) + 1 : ℤ) hx hDt hεm
    have hcast : ((n + shift i : ℤ) : ℝ) = (n : ℝ) + ((((i.2.1 : ℕ) + 1 : ℤ) + (D : ℤ) *
        ((i.1 : ℕ) + 1 : ℤ) * ((i.2.2 : ℕ) + 1 : ℤ) : ℤ) : ℝ) := by
      simp only [shift]; push_cast; ring
    simp only [W, W₂]
    rw [hcast]
    exact h
  -- the weight means at good points
  set η : ℝ := N ^ (-(20 * (K : ℝ))) with hη
  have hη0 : 0 ≤ η := by positivity
  have hmeanW : ∀ cw : ℝ, 1 ≤ cw → cw ≤ 2 → ∀ n < L, A₀ + n ∉ bad →
      |cupRealMean U (fun u => csampRowWeight g r s lset cw N A α mm ((A₀ + n : ℤ) : ℝ) u) - 1|
        ≤ η := by
    intro cw hcw1 hcw2 n hn hgood
    have hrow := csamp_rowIndep_sum _ (hindep n hn hgood)
    have h := hres N hNN₁ (CSampConstr g r s lset) (CSampResv g r s lset)
      (csamp_card_constr_le hg) ordC hord (csampConstrValue α mm ((A₀ + n : ℤ) : ℝ))
      (fun R => csampRowValue α mm R.1 ((A₀ + n : ℤ) : ℝ)) hrow U hU cw hcw1 hcw2 0
      (fun i => by simp only [Pi.zero_apply, Int.cast_zero, abs_zero]; positivity) 1
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, e_zero, mul_one,
      if_true] at h
    rw [csamp_intervalMean_one, csamp_cupMean_ofReal, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  set badN := (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∈ bad) with hbadN
  have hmean : ∀ n ∈ Finset.range L, n ∉ badN → |p.real (W (A₀ + n)) - 1| ≤ η := by
    intro n hn hnb
    have hgood : A₀ + n ∉ bad := fun h => hnb (Finset.mem_filter.mpr ⟨hn, h⟩)
    rw [csamp_prod_real_fst U N2 T (fun u => csampRowWeight g r s lset 1 N A α mm
      ((A₀ + n : ℤ) : ℝ) u)]
    exact hmeanW 1 le_rfl (by norm_num) n (Finset.mem_range.mp hn) hgood
  have hmean₂ : ∀ n ∈ Finset.range L, n ∉ badN → p.real (W₂ (A₀ + n)) ≤ 1 + η := by
    intro n hn hnb
    have hgood : A₀ + n ∉ bad := fun h => hnb (Finset.mem_filter.mpr ⟨hn, h⟩)
    rw [csamp_prod_real_fst U N2 T (fun u => csampRowWeight g r s lset 2 N A α mm
      ((A₀ + n : ℤ) : ℝ) u)]
    have := hmeanW 2 (by norm_num) le_rfl n (Finset.mem_range.mp hn) hgood
    linarith [le_abs_self (cupRealMean U (fun u => csampRowWeight g r s lset 2 N A α mm
      ((A₀ + n : ℤ) : ℝ) u) - 1)]
  have hMpos : 0 ≤ M := by positivity
  have hE := weighted_translation_with_exceptions p A₀ L W W₂ F shift badN hMpos hε0 hη0
    (fun n i => hW0 1 le_rfl _ _) (fun n i => hWle 1 le_rfl _ _)
    (fun n i => hWle 2 (by norm_num) _ _) hF hshift hmove hmean hmean₂
  rw [show Finset.range L ∩ badN = badN from Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    at hE
  -- the local means
  have hLM : ∀ m : ℕ, p.complex (fun i => (W (A₀ + m) i : ℂ) * F (A₀ + m + shift i)) =
      csampLocalMean U N2 T D
        (fun u => csampRowWeight g r s lset 1 N A α mm ((A₀ + m : ℤ) : ℝ) u) F (A₀ + m) :=
    fun m => csamp_prod_complex_localMean U N2 T D _ F (A₀ + m)
  have hLMb : ∀ m : ℕ, ‖csampLocalMean U N2 T D
      (fun u => csampRowWeight g r s lset 1 N A α mm ((A₀ + m : ℤ) : ℝ) u) F (A₀ + m)‖ ≤ M := by
    intro m
    rw [← hLM m]
    refine p.norm_complex_le_const _ M fun i => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 1 le_rfl _ _)]
    calc W (A₀ + m) i * ‖F (A₀ + m + shift i)‖ ≤ M * 1 :=
          mul_le_mul (hWle 1 le_rfl _ _) (hF _) (norm_nonneg _) hMpos
      _ = M := mul_one M
  set good := (Finset.range L).filter (fun n : ℕ => A₀ + (n : ℤ) ∉ bad) with hgood
  set LMf : ℕ → ℂ := fun m => csampLocalMean U N2 T D
    (fun u => csampRowWeight g r s lset 1 N A α mm ((A₀ + m : ℤ) : ℝ) u) F (A₀ + m) with hLMf
  have hSall : intervalSum A₀ L (fun n => p.complex (fun i => (W n i : ℂ) * F (n + shift i))) =
      ∑ m ∈ good, LMf m + ∑ m ∈ badN, LMf m := by
    unfold intervalSum
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
    exact Finset.sum_congr rfl fun m _ => hLM m
  have hSbad : ‖∑ m ∈ badN, LMf m‖ ≤ (badN.card : ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ badN, ‖LMf m‖ ≤ ∑ _m ∈ badN, M := Finset.sum_le_sum fun m _ => hLMb m
      _ = (badN.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the case of an empty interval
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · subst hL0
    refine ⟨?_, ?_⟩
    · simp only [intervalSum, Finset.range_zero, Finset.sum_empty, Finset.filter_empty, good,
        mul_zero, sub_zero, norm_zero]
      positivity
    · simp [good]
  have hYpos : 0 < Y := lt_of_lt_of_le (by exact_mod_cast hLpos) hLY
  set b : ℝ := (badN.card : ℝ) with hbdef
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  -- powers of `N`
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hk5
  have hq2 : N ^ (-(10 * (K : ℝ))) ≤ N ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hη2 : η ≤ N ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hqM : N ^ (-(10 * (K : ℝ))) * M ≤ N ^ (-2 : ℝ) := by
    rw [hM, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hN2' : N ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hη1 : η ≤ 1 := hη2.trans hN2'
  have hq0 : 0 ≤ N ^ (-(10 * (K : ℝ))) := by positivity
  have hN20 : 0 ≤ N ^ (-2 : ℝ) := by positivity
  -- the error terms
  have f1 : (L : ℝ) * η ≤ Y * N ^ (-2 : ℝ) := mul_le_mul hLY hη2 hη0 hYpos.le
  have f3 : b ≤ Cb * Y * N ^ (-2 : ℝ) := hbad.trans (mul_le_mul_of_nonneg_left hq2 (by positivity))
  have f2 : b * M ≤ Cb * Y * N ^ (-2 : ℝ) := by
    calc b * M ≤ Cb * Y * N ^ (-(10 * (K : ℝ))) * M := mul_le_mul_of_nonneg_right hbad hMpos
      _ = Cb * Y * (N ^ (-(10 * (K : ℝ))) * M) := by ring
      _ ≤ Cb * Y * N ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hqM (by positivity)
  have f4 : 2 * Rs * M ≤ 2 * (Ct * N ^ (-2 : ℝ) * Y) := by
    have : M * Rs ≤ Ct * N ^ (-2 : ℝ) * Y := by
      calc M * Rs = N ^ (K : ℝ) * (N ^ 2 + D * U * T) := by rw [hM, hRs]
        _ ≤ _ := hbudget
    calc 2 * Rs * M = 2 * (M * Rs) := by ring
      _ ≤ 2 * (Ct * N ^ (-2 : ℝ) * Y) := mul_le_mul_of_nonneg_left this (by norm_num)
  have f5 : ε * ((L : ℝ) * (1 + η)) ≤ N ^ (-2 : ℝ) * (Y * 2) :=
    mul_le_mul hεN (mul_le_mul hLY (by linarith) (by positivity) hYpos.le)
      (by positivity) hN20
  have f6 : ε * (b * M) ≤ Cb * Y * N ^ (-2 : ℝ) := by
    have hε1 : ε ≤ 1 := hεN.trans hN2'
    calc ε * (b * M) ≤ 1 * (b * M) := mul_le_mul_of_nonneg_right hε1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact f2
  refine ⟨?_, ?_⟩
  · -- the translation identity
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYpos]
    have hsplit : intervalSum A₀ L F - ∑ m ∈ good, LMf m =
        (intervalSum A₀ L F - intervalSum A₀ L
          (fun n => p.complex (fun i => (W n i : ℂ) * F (n + shift i)))) +
        ∑ m ∈ badN, LMf m := by
      rw [hSall]; ring
    rw [hsplit]
    rw [inv_mul_le_iff₀ hYpos]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add hE hSbad).trans ?_
    have hE' : (L : ℝ) * η + b * (M + 1) + 2 * Rs * M + ε * ((L : ℝ) * (1 + η) + b * M) + b * M ≤
        Y * ((3 + 4 * Cb + 2 * Ct) * N ^ (-2 : ℝ)) := by
      have e1 : (L : ℝ) * η + b * (M + 1) + 2 * Rs * M + ε * ((L : ℝ) * (1 + η) + b * M) + b * M =
          (L : ℝ) * η + b * M + b + 2 * Rs * M + ε * ((L : ℝ) * (1 + η)) + ε * (b * M) + b * M := by
        ring
      rw [e1]
      have h := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add f1 f2) f3) f4) f5) f6) f2
      refine h.trans (le_of_eq ?_)
      ring
    exact hE'
  · -- the total mass
    rw [inv_mul_le_iff₀ hYpos]
    calc ∑ n ∈ good, cupRealMean U
          (fun u => csampRowWeight g r s lset 1 N A α mm ((A₀ + n : ℤ) : ℝ) u)
        ≤ ∑ _n ∈ good, (1 + η) := Finset.sum_le_sum fun n hn => by
          have hn' := Finset.mem_filter.mp hn
          have := hmeanW 1 le_rfl (by norm_num) n (Finset.mem_range.mp hn'.1) hn'.2
          linarith [le_abs_self (cupRealMean U (fun u => csampRowWeight g r s lset 1 N A α mm
            ((A₀ + n : ℤ) : ℝ) u) - 1)]
      _ = (good.card : ℝ) * (1 + η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * 2 := by
          have hc : (good.card : ℝ) ≤ L := by
            have := Finset.card_filter_le (Finset.range L) (fun n : ℕ => A₀ + (n : ℤ) ∉ bad)
            rw [Finset.card_range] at this
            exact_mod_cast this
          exact mul_le_mul hc (by linarith) (by positivity) (Nat.cast_nonneg _)
      _ ≤ Y * 2 := by linarith

end GelfondSarnak.PisotNumeration
