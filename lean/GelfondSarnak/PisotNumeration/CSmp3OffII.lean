import GelfondSarnak.PisotNumeration.CSmp3OffI
import GelfondSarnak.PisotNumeration.CSmp3RootII

/-!
# Test 4 (original offsets) in Type II, the pair exclusion

Paper, proof of Proposition `c:arithmetic-sampling`, the original offsets: "In Type II vary
`m_g` as above, now at degree `s − 1`. Even with the extra `u`, the final leading coefficient
remains between `N^{−.24}` and `N^{−.15}`. The discrepancy and the union cost another
`O(N^{−5dυ})` of the pairs."

`csmp3_offSep_typeII`: for data `pp n` whose distinguished multiplier is `m_g = B_m + n`,
`n < M`, `M ≥ N²` (the other parameters fixed, distinct copies), all but `M N^{−κ_s/2}` of the
`n` satisfy the separation condition `csmp3OffSep` for every `j ≠ j_*`. Here the "extra `u`" is
the combined multiplier `q ≤ (s−1)! N^{b(s−2)}` of the Weyl differencing and the frequencies
are `0 < ‖k‖ ≤ Q^{η_*}`; each test is a monomial in `m_g` of degree `s − 1`
(`csmp3_monomial_count`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Filter GelfondSarnak.Parameters

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem csmp3Kappa_anti {s : ℕ} (hs : 2 ≤ s) : csmp3Kappa s ≤ csmp3Kappa (s - 1) := by
  unfold csmp3Kappa
  have h1 : (1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s - 1)
  have h2 : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
  have h3 : (2 : ℝ) ^ (s - 1) ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (Nat.sub_le s 1)
  apply one_div_le_one_div_of_le (by positivity)
  have : (0 : ℝ) < 2 ^ (s - 1) := by positivity
  have : (0 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by positivity
  nlinarith [mul_le_mul h2 h3 (by positivity) (by positivity)]

open Classical in
/-- Paper: c:arithmetic-sampling, test 4 in Type II: the pair exclusion. -/
theorem csmp3_offSep_typeII (hP : IsPisot β) (hd : 2 ≤ dimP β) {c : ℝ} (hc : c ≠ 0) {s : ℕ}
    (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) (hεs : ε ≤ csmp3EpsOff s) (Bp : ℕ) (hBp : 0 < Bp)
    (nS : ℕ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ (sh : CSampLocalShape β), sh.s = s → sh.nS = nS →
      ∀ (pp : ℕ → CSmp2Poly sh) (Bm : ℤ) (M : ℕ), N ^ (2 : ℝ) ≤ M →
        (∀ n, (pp n).Bp = Bp) → (∀ n, ((pp n).mm sh.g₀ : ℤ) = Bm + n) →
        (∀ n, (pp n).a sh.s = (pp 0).a sh.s) → (∀ n, (pp n).jj = (pp 0).jj) →
        |(((pp 0).a sh.s : ℤ) : ℝ)| ≤ Bp * N ^ (1 / 1000 : ℝ) →
        (∀ j, ((pp 0).jj j : ℝ) ≤ N ^ (1 / 1000 : ℝ)) → Function.Injective (pp 0).jj →
        (((Finset.range M).filter (fun n =>
          ¬ ∀ j, j ≠ sh.jstar → csmp3OffSep c ε N (pp n) j)).card : ℝ) ≤
          M * N ^ (-(csmp3Kappa s / 2)) := by
  have hs1 : 1 ≤ s - 1 := by omega
  have hB0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
  have hκ := csmp3Kappa_pos (s := s) (by omega)
  have hκ1 := csmp3Kappa_le (s := s) (by omega)
  have hκa := csmp3Kappa_anti hs
  set κ := csmp3Kappa s with hκdef
  have hη0 := csep_etaStar_pos hP hd
  have hdη := csep_d_etaStar_le hP hd
  have hb0 := csmp3BOff_pos (s := s) (by omega)
  have hε1 : ε ≤ κ / 40 := by
    unfold csmp3EpsOff at hεs
    refine hεs.trans (div_le_div_of_nonneg_left hκ.le (by norm_num) ?_)
    have : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    nlinarith
  have hε100 : ε ≤ 1 / 100 := by linarith
  have hbs : csmp3BOff s * ((s - 1 - 1 : ℕ) : ℝ) ≤ κ / 4 := by
    unfold csmp3BOff
    have : ((s - 1 - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast (by omega : s - 1 - 1 ≤ s)
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    rw [← hκdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨N₁, hN₁1, hΛ⟩ := csmp3_Lambda_bounds hP hc hε hε100
  obtain ⟨N₂, -, hpow⟩ := csmp3_pow_facts hP hε 0
  obtain ⟨N₃, -, hcnt⟩ := csmp3_monomial_count hs1
  set Cq : ℝ := ((s - 1).factorial : ℝ)
  have ev := (eventually_ge_atTop (max (max N₁ N₂) N₃)).and <|
    (csamp_ev_mul_le Bp (p := -(1 / 3 : ℝ)) (q := -(1 / 4)) (by norm_num)).and <|
    (csamp_ev_mul_le (Cq * s) (p := κ / 4 + 1 / 1000 + 1 / 1000 + -(1 / 6 : ℝ))
      (q := -(1 / 7)) (by linarith)).and
    (csamp_ev_mul_le (nS * 3 ^ dimP β * Cq * 10) (p := κ / 100 + κ / 4 + -κ)
      (q := -(κ / 2)) (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN sh hsh hnS pp Bm M hM hpB hmm ha0 hjj0 ha hjj hinj => ?_⟩
  obtain ⟨hNm, e1, e2, e3⟩ := hN₀ N hN
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNm
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNm
  have hNN₃ : N₃ ≤ N := le_trans (le_max_right _ _) hNm
  have hN1 : 1 ≤ N := le_trans hN₁1 hNN₁
  have hN0 : 0 < N := by linarith
  have hNa : ∀ x y : ℝ, N ^ x * N ^ y = N ^ (x + y) := fun x y => (Real.rpow_add hN0 x y).symm
  obtain ⟨-, -, hHW, -, -, hQ1, hQN, -⟩ := hpow N hNN₂
  set Qe : ℝ := csampQ β ε N ^ csampEtaStar β with hQe
  have hQe1 : 1 ≤ Qe := Real.one_le_rpow hQ1.le hη0.le
  have hQeN : Qe ≤ N ^ (ε * csampEtaStar β) := by
    rw [hQe, Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow (by linarith) hQN hη0.le
  set Xq : ℝ := Cq * N ^ (csmp3BOff s * ((s - 1 - 1 : ℕ) : ℝ)) with hXqdef
  have hXq : Xq ≤ Cq * N ^ (κ / 4) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hbs) (by positivity)
  set Bx := Fintype.piFinset (fun _ : Fin (dimP β) => Finset.Icc (-(⌊Qe⌋₊ : ℤ)) ⌊Qe⌋₊) with hBx
  set T := (Finset.univ : Finset (Fin sh.nS)) ×ˢ (Bx ×ˢ Finset.Icc 1 ⌊Xq⌋₊) with hT
  set Bad := fun τ : Fin sh.nS × (Fin (dimP β) → ℤ) × ℕ => (Finset.range M).filter (fun n =>
    τ.1 ≠ sh.jstar ∧ τ.2.1 ≠ 0 ∧
      circleNorm (τ.2.2 * csmp3OffCoef c ε N (pp n) τ.1 τ.2.1) < N ^ (-(1 / 2 : ℝ))) with hBad
  -- step 1
  have hsub : (Finset.range M).filter (fun n =>
      ¬ ∀ j, j ≠ sh.jstar → csmp3OffSep c ε N (pp n) j) ⊆ T.biUnion Bad := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnM, hn⟩ := hn
    unfold csmp3OffSep at hn
    push Not at hn
    obtain ⟨j, hj, k, hk, hkQ, q, hq1, hq, hlt⟩ := hn
    rw [Finset.mem_biUnion]
    refine ⟨(j, k, q), ?_, ?_⟩
    · rw [hT, Finset.mem_product, Finset.mem_product, Finset.mem_Icc]
      refine ⟨Finset.mem_univ _, csmp3_mem_box fun m => (calg_abs_le_norm k m).trans hkQ,
        hq1, Nat.le_floor ?_⟩
      show (q : ℝ) ≤ Xq
      rw [hsh] at hq
      exact hq
    · rw [hBad, Finset.mem_filter]
      exact ⟨hnM, hj, hk, hlt⟩
  -- step 2
  have hone : ∀ τ ∈ T, ((Bad τ).card : ℝ) ≤ 10 * M * N ^ (-κ) := by
    intro τ hτ
    obtain ⟨j, k, q⟩ := τ
    rw [hT, Finset.mem_product, Finset.mem_product, Finset.mem_Icc] at hτ
    obtain ⟨-, hk, hq1, hq⟩ := hτ
    by_cases hjk : j = sh.jstar ∨ k = 0
    · have : Bad (j, k, q) = ∅ := by
        rw [hBad, Finset.filter_eq_empty_iff]
        intro n _ h
        rcases hjk with h' | h'
        · exact h.1 h'
        · exact h.2.1 h'
      rw [this, Finset.card_empty, Nat.cast_zero]; positivity
    push Not at hjk
    obtain ⟨hj, hk0⟩ := hjk
    have hkb : ∀ m, |(k m : ℝ)| ≤ N ^ (ε * csampEtaStar β) := fun m =>
      (csmp3_box_coord (by linarith) hk m).trans hQeN
    have hdυ : (dimP β : ℝ) * (ε * csampEtaStar β) ≤ 1 / 100 := by
      have := mul_le_mul_of_nonneg_left hdη hε.le
      nlinarith
    obtain ⟨hlo, hup⟩ := hΛ N hNN₁ (ε * csampEtaStar β) (by positivity) hdυ _ hHW
      0 le_rfl zero_le_one k k hkb hk0 hkb
    simp only [zero_mul, add_zero] at hlo hup
    set θ := (-(1 / c) / β ^ csampRstar β ε N) * xiF β k with hθ
    set a := (q : ℝ) * (θ * (((pp 0).a sh.s : ℝ) / Bp * s *
      (((pp 0).jj j : ℝ) - (pp 0).jj sh.jstar))) with hadef
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqX : (q : ℝ) ≤ Xq := (Nat.cast_le.mpr hq).trans (Nat.floor_le (by positivity))
    have ha1 : (1 : ℝ) ≤ |((pp 0).a sh.s : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (pp 0).lead_ne
    have hj1 : (1 : ℝ) ≤ |((pp 0).jj j : ℝ) - (pp 0).jj sh.jstar| := by
      have hne : (pp 0).jj j ≠ (pp 0).jj sh.jstar := fun h => hj (hinj h)
      have : (((pp 0).jj j : ℤ) - (pp 0).jj sh.jstar) ≠ 0 := by omega
      have h2 := Int.one_le_abs this
      have : |(((pp 0).jj j : ℤ) - (pp 0).jj sh.jstar : ℤ)| =
          |(((pp 0).jj j : ℝ) - (pp 0).jj sh.jstar)| := by push_cast; rfl
      rw [← this]; exact_mod_cast h2
    have hjN : |((pp 0).jj j : ℝ) - (pp 0).jj sh.jstar| ≤ N ^ (1 / 1000 : ℝ) := by
      rw [abs_le]
      have h1 := hjj j; have h2 := hjj sh.jstar
      have h3 : (0 : ℝ) ≤ (pp 0).jj j := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ (pp 0).jj sh.jstar := Nat.cast_nonneg _
      constructor <;> linarith
    have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have haabs : |a| = q * (|θ| * (|((pp 0).a sh.s : ℝ)| / Bp * s *
        |((pp 0).jj j : ℝ) - (pp 0).jj sh.jstar|)) := by
      rw [hadef]
      simp only [abs_mul, abs_div, Nat.abs_cast]
    set X := |θ| * (|((pp 0).a sh.s : ℝ)| / Bp * s *
        |((pp 0).jj j : ℝ) - (pp 0).jj sh.jstar|) with hXdef
    have hX0 : 0 ≤ X := by positivity
    have halo : N ^ (-(1 / 3 : ℝ)) ≤ |a| := by
      rw [haabs]
      have h0 : 1 / (Bp : ℝ) ≤ |((pp 0).a sh.s : ℝ)| / Bp := by
        rw [div_le_div_iff_of_pos_right hB0]; exact ha1
      have h1 : 1 / (Bp : ℝ) ≤ |((pp 0).a sh.s : ℝ)| / Bp * s *
          |((pp 0).jj j : ℝ) - (pp 0).jj sh.jstar| := by
        have hA0 : 0 ≤ |((pp 0).a sh.s : ℝ)| / Bp := by positivity
        calc 1 / (Bp : ℝ) = 1 / Bp * 1 * 1 := by ring
          _ ≤ |((pp 0).a sh.s : ℝ)| / Bp * s * |((pp 0).jj j : ℝ) - (pp 0).jj sh.jstar| :=
            mul_le_mul (mul_le_mul h0 hs0 zero_le_one hA0) hj1 zero_le_one (by positivity)
      have h2 : N ^ (-(1 / 4 : ℝ)) * (1 / Bp) ≤ X :=
        mul_le_mul hlo h1 (by positivity) (abs_nonneg _)
      have h3 : N ^ (-(1 / 3 : ℝ)) ≤ N ^ (-(1 / 4 : ℝ)) * (1 / Bp) := by
        rw [mul_one_div, le_div_iff₀ hB0]; linarith
      exact h3.trans (h2.trans (le_mul_of_one_le_left hX0 hq1'))
    have haup : |a| ≤ N ^ (-(1 / 7 : ℝ)) := by
      rw [haabs]
      have h1 : |((pp 0).a sh.s : ℝ)| / Bp ≤ N ^ (1 / 1000 : ℝ) := by
        rw [div_le_iff₀ hB0]; linarith
      have h2 : |((pp 0).a sh.s : ℝ)| / Bp * s * |((pp 0).jj j : ℝ) - (pp 0).jj sh.jstar| ≤
          N ^ (1 / 1000 : ℝ) * s * N ^ (1 / 1000 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hjN (abs_nonneg _)
          (by positivity)
      have h3 : X ≤ N ^ (-(1 / 6 : ℝ)) * (N ^ (1 / 1000 : ℝ) * s * N ^ (1 / 1000 : ℝ)) :=
        mul_le_mul hup h2 (by positivity) (by positivity)
      have h4 : (q : ℝ) * X ≤ (Cq * N ^ (κ / 4)) *
          (N ^ (-(1 / 6 : ℝ)) * (N ^ (1 / 1000 : ℝ) * s * N ^ (1 / 1000 : ℝ))) :=
        mul_le_mul (hqX.trans hXq) h3 hX0 (by positivity)
      have h5 : (Cq * N ^ (κ / 4)) *
          (N ^ (-(1 / 6 : ℝ)) * (N ^ (1 / 1000 : ℝ) * s * N ^ (1 / 1000 : ℝ))) =
          Cq * s * N ^ (κ / 4 + 1 / 1000 + 1 / 1000 + -(1 / 6 : ℝ)) := by
        rw [← hNa, ← hNa, ← hNa]; ring
      rw [h5] at h4
      exact h4.trans e2
    have hfil : Bad (j, k, q) = (Finset.range M).filter (fun n : ℕ =>
        circleNorm (a * ((Bm + n : ℤ) : ℝ) ^ (s - 1) + 0) < N ^ (-(1 / 2 : ℝ))) := by
      rw [hBad]
      refine Finset.filter_congr fun n _ => ?_
      have hco : (q : ℝ) * csmp3OffCoef c ε N (pp n) j k =
          a * ((Bm + n : ℤ) : ℝ) ^ (s - 1) + 0 := by
        unfold csmp3OffCoef
        rw [hpB n, ha0 n, hjj0 n, hmm n, hadef, hθ, hsh]
        ring
      simp only at hco ⊢
      rw [hco]
      exact ⟨fun h => h.2.2, fun h => ⟨hj, hk0, h⟩⟩
    rw [hfil]
    refine (hcnt N hNN₃ a 0 halo haup M hM Bm).trans ?_
    have : N ^ (-csmp3Kappa (s - 1)) ≤ N ^ (-κ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  -- step 3
  have hTc : (T.card : ℝ) ≤ nS * (3 ^ dimP β * N ^ (κ / 100)) * (Cq * N ^ (κ / 4)) := by
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Nat.card_Icc, hnS, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_mul]
    have hb := csmp3_box_card (n := dimP β) hQe1
    have hεd : ε * ((dimP β : ℝ) * csampEtaStar β) ≤ κ / 100 := by
      have := mul_le_mul_of_nonneg_left hdη hε.le
      linarith
    have hb' : (3 * Qe) ^ dimP β ≤ 3 ^ dimP β * N ^ (κ / 100) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc Qe ^ dimP β ≤ (N ^ (ε * csampEtaStar β)) ^ dimP β :=
            pow_le_pow_left₀ (by linarith) hQeN _
        _ = N ^ (ε * ((dimP β : ℝ) * csampEtaStar β)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
        _ ≤ N ^ (κ / 100) := Real.rpow_le_rpow_of_exponent_le hN1 hεd
    have hIcc : (⌊Xq⌋₊ : ℝ) ≤ Cq * N ^ (κ / 4) := (Nat.floor_le (by positivity)).trans hXq
    have hn0 : (0 : ℝ) ≤ nS := Nat.cast_nonneg _
    calc (nS : ℝ) * ((Bx.card : ℝ) * (⌊Xq⌋₊ : ℝ))
        ≤ nS * ((3 ^ dimP β * N ^ (κ / 100)) * (Cq * N ^ (κ / 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hb.trans hb') hIcc (by positivity)
            (by positivity)) hn0
      _ = _ := by ring
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum hone) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  calc (T.card : ℝ) * (10 * M * N ^ (-κ))
      ≤ nS * (3 ^ dimP β * N ^ (κ / 100)) * (Cq * N ^ (κ / 4)) * (10 * M * N ^ (-κ)) :=
        mul_le_mul_of_nonneg_right hTc (by positivity)
    _ = M * ((nS * 3 ^ dimP β * Cq * 10) * N ^ (κ / 100 + κ / 4 + -κ)) := by
        rw [← hNa, ← hNa]; ring
    _ ≤ M * N ^ (-(κ / 2)) := mul_le_mul_of_nonneg_left e3 hM0

end GelfondSarnak.PisotNumeration
