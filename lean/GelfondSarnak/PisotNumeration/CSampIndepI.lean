import GelfondSarnak.PisotNumeration.CSampRowIndIMain
import GelfondSarnak.PisotNumeration.CAlgNorm

/-!
# `c:row-independence`, Type I (main statement)

Paper, proof of Proposition `c:arithmetic-sampling`, "Independence of the finite polynomial
rows": "In Type I the same bound follows directly from the norm. The interval length
`Y ≥ N^{K_0^{11}}` gives means `O(N^{−4K_0^3})` and discrepancy `O(N^{−K_0^3/2})`. A union over
`(3N^{K_0^2})^{2(d−1)(s+1)^2}` arrays proves `c:row-independence`."

The Type I rows are `CSampRowIdx 1 r s {s}` with `mm = 1`: the values `α_c y^ρ`, `ρ < s`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer GelfondSarnak.Parameters GelfondSarnak.Pisot Filter

open Classical in
/-- Paper: c:row-independence, Type I. Let `α ∈ ℝ^r` satisfy a Liouville bound
`c_L ≤ ‖k·α‖ ‖k‖^r` for nonzero `k ∈ ℤ^r` (for `α = (β, …, β^{d−1})` this is
`calg_liouville`) and `K ≥ 10^6 (r+1)(s+1)^3 4^s` (implied by the row-parameter table).
Then for `N ≥ N₀`, in every interval `[A₀, A₀ + L)` with `L ≥ N^{K^{11}}` all but
`L N^{−10K}` integers `y` satisfy `‖∑_R f_R α_{c(R)} y^{ρ(R)}‖ ≥ N^{−K⁴}` for all nonzero integral
arrays `f` with `max |f_R| ≤ N^{K²}`. -/
theorem csamp_row_independence_typeI (r s K : ℕ) (hs : 1 ≤ s)
    (hK : 10 ^ 6 * (r + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) (α : Fin r → ℝ) {cL : ℝ} (hcL : 0 < cL)
    (hLiou : ∀ k : Fin r → ℤ, k ≠ 0 → cL ≤ circleNorm (∑ c, (k c : ℝ) * α c) * ‖k‖ ^ r) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ L : ℕ, N ^ ((K : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
      (((Finset.range L).filter (fun n : ℕ =>
          ¬ CSampRowIndep 1 r s {s} α (fun _ => (1 : ℤ)) N K ((A₀ + n : ℤ) : ℝ))).card : ℝ) ≤
        L * N ^ (-(10 * (K : ℝ))) := by
  set Kr : ℝ := (K : ℝ) with hKr
  set E : ℝ := Kr ^ 4 * 2 ^ s + 1 with hE
  set X : ℝ := E * s + 2 * Kr ^ 4 + Kr ^ 2 + 1 with hX
  set nB : ℕ := r * (s + 1) ^ 2 with hnB
  obtain ⟨f1, f2, f3, f4, f5, hE0, hK0, hX0⟩ := csampTI_exp_facts hK Kr E X hKr hE hX
  rw [← hnB] at f5
  set a : ℝ := Kr ^ 4 * 2 ^ s with ha
  have hK4 : 0 < Kr ^ 4 := by positivity
  have ev := (eventually_ge_atTop (1 : ℝ)).and <|
    (csamp_ev_mul_le (6 * s) f1).and <|
    (csamp_ev_mul_le (18 * 2 ^ s) f2).and <|
    (csamp_ev_mul_le (3 / (2 * cL)) f3).and <|
    (csamp_ev_mul_le (s.factorial : ℝ) (p := E * s + 2 * Kr ^ 4 + Kr ^ 2) (q := X)
      (by linarith)).and <|
    (csamp_ev_mul_le (1 / cL) f4).and <|
    (csamp_ev_mul_le (10 * 3 ^ nB) f5).and <|
    (csamp_ev_mul_le 4 (p := -(Kr ^ 4)) (q := 0) (by linarith)).and <|
    (eventually_constant_le_rpow (by positivity : (0 : ℝ) < 2 * Kr ^ 4) 2).and <|
    (eventually_constant_le_rpow hE0 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN L hL A₀ => ?_⟩
  obtain ⟨hN1, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hN₀ N hN
  have hN0 : 0 < N := by linarith
  have hLpos' : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hLpos : 0 < L := by exact_mod_cast hLpos'
  set M : ℕ := ⌊N ^ (Kr ^ 2)⌋₊ with hM
  set Hn : ℕ := ⌊N ^ (2 * Kr ^ 4)⌋₊ with hHn
  set Bw : ℕ := ⌊N ^ E⌋₊ with hBw
  set F : ℝ := N ^ X with hF
  set gap : ℝ := cL / F ^ r with hgap
  set err : ℝ := N ^ (-(Kr ^ 4)) with herr
  set ρt : ℝ := 2 * err with hρt
  set Fb : ℝ := N ^ (Kr ^ 2) with hFb
  have hHlo : N ^ (2 * Kr ^ 4) / 2 ≤ (Hn : ℝ) := half_le_floor e8
  have hHhi : (Hn : ℝ) ≤ N ^ (2 * Kr ^ 4) := Nat.floor_le (by positivity)
  have hBlo : N ^ E / 2 ≤ (Bw : ℝ) := half_le_floor e9
  have hBhi : (Bw : ℝ) ≤ N ^ E := Nat.floor_le (by positivity)
  have hH1 : 1 ≤ Hn := by
    have : (1 : ℝ) ≤ Hn := by linarith
    exact_mod_cast this
  have hB1 : 1 ≤ Bw := by
    have : (1 : ℝ) ≤ Bw := by linarith
    exact_mod_cast this
  have hBpos : (0 : ℝ) < Bw := by exact_mod_cast hB1
  have hF1 : 1 ≤ F := Real.one_le_rpow hN1 hX0.le
  have hFb1 : 1 ≤ Fb := Real.one_le_rpow hN1 (by positivity)
  have hgap0 : 0 < gap := by positivity
  have herr0 : 0 < err := by positivity
  have herr1 : err ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have herrp : err ^ (2 ^ s) = N ^ (-a) := csamp_rpow_neg_pow hN0 (Kr ^ 4) s
  have tests : RowNonresonance α F gap := csamp_liouville_nonres α hLiou hF1
  have hFr : F ^ r = N ^ ((r : ℝ) * X) := by
    rw [hF, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, mul_comm]
  have hL' : N ^ (Kr ^ 11) ≤ (L : ℝ) := hL
  -- the linear error
  have hlin3 : 1 / (2 * (L : ℝ) * gap) ≤ err ^ (2 ^ s) / 3 := by
    rw [herrp]
    have hid : 1 / (2 * (L : ℝ) * gap) = N ^ ((r : ℝ) * X) / (2 * cL * L) := by
      rw [hgap, hFr]; field_simp
    have hNK : 0 < N ^ (Kr ^ 11) := by positivity
    calc 1 / (2 * (L : ℝ) * gap) = N ^ ((r : ℝ) * X) / (2 * cL * L) := hid
      _ ≤ N ^ ((r : ℝ) * X) / (2 * cL * N ^ (Kr ^ 11)) := by gcongr
      _ = 3 / (2 * cL) * N ^ ((r : ℝ) * X - Kr ^ 11) / 3 := by
          rw [Real.rpow_sub hN0]; field_simp
      _ ≤ N ^ (-a) / 3 := by linarith
  have hlin : 1 / (2 * (L : ℝ) * gap) ≤ err := by
    have : err ^ (2 ^ s) ≤ err ^ 1 :=
      pow_le_pow_of_le_one herr0.le herr1 (Nat.one_le_two_pow)
    rw [pow_one] at this
    have h0 : 0 ≤ err ^ (2 ^ s) := by positivity
    linarith
  -- the Fourier budget
  have budget : RowFourierBudget s Bw L (Hn * Fb) 1 F gap err := by
    refine rowFourierBudget_of_uniform hs hB1 (by positivity) zero_le_one herr0.le herr1
      ?_ ?_ ?_ hlin3
    · have hBs : (Bw : ℝ) ^ s ≤ N ^ (E * s) := by
        calc (Bw : ℝ) ^ s ≤ (N ^ E) ^ s := pow_le_pow_left₀ (by positivity) hBhi s
          _ = N ^ (E * s) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      calc (s.factorial : ℝ) * (Bw : ℝ) ^ s * ((Hn : ℝ) * Fb * 1)
          ≤ s.factorial * N ^ (E * s) * (N ^ (2 * Kr ^ 4) * N ^ (Kr ^ 2) * 1) := by gcongr
        _ = s.factorial * N ^ (E * s + 2 * Kr ^ 4 + Kr ^ 2) := by
            rw [Real.rpow_add hN0, Real.rpow_add hN0]; ring
        _ ≤ F := e4
    · rw [herrp, div_le_iff₀ hBpos]
      have hNE : 0 < N ^ E := by positivity
      have hinv : N ^ (-E) * N ^ E = 1 := by
        rw [← Real.rpow_add hN0]; simp
      calc (s : ℝ) = 6 * s * N ^ (-E) * N ^ E / 6 := by
            rw [mul_assoc (6 * (s : ℝ)), hinv]; ring
        _ ≤ N ^ (-a) * N ^ E / 6 := by gcongr
        _ = N ^ (-a) / 3 * (N ^ E / 2) := by ring
        _ ≤ N ^ (-a) / 3 * Bw := by gcongr
    · rw [herrp]
      have hNK : 0 < N ^ (Kr ^ 11) := by positivity
      calc 6 * (2 : ℝ) ^ s * Bw / L ≤ 6 * 2 ^ s * N ^ E / N ^ (Kr ^ 11) :=
            div_le_div₀ (by positivity) (by gcongr) hNK hL'
        _ = 18 * 2 ^ s * N ^ (E - Kr ^ 11) / 3 := by rw [Real.rpow_sub hN0]; ring
        _ ≤ N ^ (-a) / 3 := by linarith
  -- one array
  have hFbr : Fb ^ r = N ^ ((r : ℝ) * Kr ^ 2) := by
    rw [hFb, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, mul_comm]
  have hper : ∀ f : CSampTI r s → ℤ, f ≠ 0 → (∀ R, |(f R : ℝ)| ≤ Fb) →
      (((Finset.range L).filter (fun n : ℕ =>
        circleNorm (csampTI_poly α f ((A₀ + n : ℤ) : ℝ)) < err)).card : ℝ) ≤ 10 * L * err := by
    intro f hf hfb
    by_cases hz : (fun R : CSampTIn r s => f R.1) = 0
    · have hempty : (Finset.range L).filter (fun n : ℕ =>
          circleNorm (csampTI_poly α f ((A₀ + n : ℤ) : ℝ)) < err) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n _
        rw [not_lt, csampTI_poly_of_nonconst_zero α f hz, csampTI_const_eq hs]
        have hk := csampTI_const_ne_zero hs f hf hz
        have hkn : ‖fun c => f (csampTI_row0 hs c)‖ ≤ Fb :=
          (pi_norm_le_iff_of_nonneg (r := Fb) (le_trans zero_le_one hFb1)).mpr fun c => by
            rw [Int.norm_eq_abs]; exact_mod_cast hfb _
        have hpos := norm_pos_iff.mpr hk
        have h := hLiou _ hk
        have hkr : 0 < ‖fun c => f (csampTI_row0 hs c)‖ ^ r := pow_pos hpos r
        calc err ≤ cL * N ^ (-((r : ℝ) * Kr ^ 2)) := by
              have := mul_le_mul_of_nonneg_left e5 hcL.le
              rwa [← mul_assoc, mul_one_div_cancel hcL.ne', one_mul] at this
          _ = cL / Fb ^ r := by rw [Real.rpow_neg hN0.le, ← hFbr]; ring
          _ ≤ cL / ‖fun c => f (csampTI_row0 hs c)‖ ^ r :=
              div_le_div_of_nonneg_left hcL.le hkr (pow_le_pow_left₀ hpos.le hkn r)
          _ ≤ _ := by rw [div_le_iff₀ hkr]; exact h
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hρe : ρt / 2 = err := by rw [hρt]; ring
      have hρ : 0 < ρt := by positivity
      have hρ2 : ρt ≤ 1 / 2 := by
        have : 4 * err ≤ 1 := by have := e7; rwa [Real.rpow_zero] at this
        linarith only [this, hρt]
      have h := csampTI_count_one α f hz hLpos A₀ hρ hρ2 Hn hH1 (by positivity) hfb
        (by omega : 0 < Bw) hgap0 tests budget hlin
      rw [hρe] at h
      have hid : err * N ^ (2 * Kr ^ 4) = 1 / err := by
        rw [herr, ← Real.rpow_add hN0, one_div, ← Real.rpow_neg hN0.le]
        congr 1; ring
      have hρH : 1 / err ≤ ρt * Hn := by
        rw [← hid, hρt]
        calc err * N ^ (2 * Kr ^ 4) = 2 * err * (N ^ (2 * Kr ^ 4) / 2) := by ring
          _ ≤ 2 * err * Hn := by gcongr
      have h2 : 2 / (ρt * Hn) ≤ 2 * err := by
        calc 2 / (ρt * Hn) ≤ 2 / (1 / err) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hρH
          _ = 2 * err := by field_simp
      calc _ ≤ 2 * L * (ρt + err + 2 / (ρt * Hn)) := h
        _ ≤ 2 * L * (2 * err + err + 2 * err) := by
            rw [hρt]; gcongr
        _ = 10 * L * err := by ring
  -- the union over arrays
  set box : Finset (CSampTI r s → ℤ) :=
    Fintype.piFinset (fun _ : CSampTI r s => Finset.Icc (-(M : ℤ)) M) with hbox
  have hsub : (Finset.range L).filter (fun n : ℕ =>
      ¬ CSampRowIndep 1 r s {s} α (fun _ => (1 : ℤ)) N K ((A₀ + n : ℤ) : ℝ)) ⊆
      (box.filter (fun f => f ≠ 0)).biUnion (fun f => (Finset.range L).filter (fun n : ℕ =>
        circleNorm (csampTI_poly α f ((A₀ + n : ℤ) : ℝ)) < err)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnL, hbad⟩ := hn
    unfold CSampRowIndep RowNonresonance at hbad
    push_neg at hbad
    obtain ⟨f, hf0, hfb, hlt⟩ := hbad
    rw [Finset.mem_biUnion]
    exact ⟨f, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun R =>
      Finset.mem_Icc.mpr (abs_le.mp (csamp_abs_le_floor (hfb R))), hf0⟩,
      Finset.mem_filter.mpr ⟨hnL, hlt⟩⟩
  have hboxb : ∀ f ∈ box, ∀ R, |(f R : ℝ)| ≤ Fb := by
    intro f hf R
    have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf R)
    have h2 : |f R| ≤ (M : ℤ) := abs_le.mpr h1
    have h3 : ((|f R| : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2
    rw [Int.cast_abs] at h3
    exact h3.trans (Nat.floor_le (by positivity))
  have hcardbox : (box.card : ℝ) ≤ 3 ^ nB * N ^ (Kr ^ 2 * nB) := by
    have hc : box.card = (2 * M + 1) ^ Fintype.card (CSampTI r s) := by
      rw [hbox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
      congr 1
      have : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    have hnR : Fintype.card (CSampTI r s) ≤ nB := by
      have := csamp_card_rows_le (g := 1) (r := r) (s := s) (lset := {s})
      rw [one_mul] at this; exact this
    have hM : (2 * M + 1 : ℝ) ≤ 3 * Fb := by
      have : (M : ℝ) ≤ Fb := Nat.floor_le (by positivity)
      linarith
    have h3 : (1 : ℝ) ≤ 3 * Fb := by linarith only [hFb1]
    rw [hc]
    push_cast
    calc (2 * (M : ℝ) + 1) ^ Fintype.card (CSampTI r s) ≤ (3 * Fb) ^ Fintype.card (CSampTI r s) :=
          pow_le_pow_left₀ (by positivity) hM _
      _ ≤ (3 * Fb) ^ nB := pow_le_pow_right₀ h3 hnR
      _ = 3 ^ nB * N ^ (Kr ^ 2 * nB) := by
          rw [mul_pow, hFb, ← Real.rpow_natCast (N ^ (Kr ^ 2)), ← Real.rpow_mul hN0.le]
  have hcnt := Finset.card_le_card hsub
  have hcnt2 := hcnt.trans Finset.card_biUnion_le
  calc (((Finset.range L).filter (fun n : ℕ =>
          ¬ CSampRowIndep 1 r s {s} α (fun _ => (1 : ℤ)) N K ((A₀ + n : ℤ) : ℝ))).card : ℝ)
      ≤ ∑ f ∈ box.filter (fun f => f ≠ 0), (((Finset.range L).filter (fun n : ℕ =>
          circleNorm (csampTI_poly α f ((A₀ + n : ℤ) : ℝ)) < err)).card : ℝ) := by
        exact_mod_cast hcnt2
    _ ≤ ∑ _f ∈ box.filter (fun f => f ≠ 0), 10 * (L : ℝ) * err := by
        refine Finset.sum_le_sum fun f hf => ?_
        obtain ⟨hfb, hf0⟩ := Finset.mem_filter.mp hf
        exact hper f hf0 (hboxb f hfb)
    _ = ((box.filter (fun f => f ≠ 0)).card : ℝ) * (10 * L * err) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (box.card : ℝ) * (10 * L * err) := by
        gcongr
        exact Finset.filter_subset _ _
    _ ≤ 3 ^ nB * N ^ (Kr ^ 2 * nB) * (10 * L * err) := by gcongr
    _ = L * (10 * 3 ^ nB * N ^ (Kr ^ 2 * nB - Kr ^ 4)) := by
        rw [herr, Real.rpow_sub hN0, Real.rpow_neg hN0.le]; ring
    _ ≤ L * N ^ (-(10 * Kr)) := by gcongr

open Classical in
/-- Paper: c:row-independence, Type I, for the Pisot row `α = (β, …, β^{d−1})`
(`r = d − 1`; the Liouville input is `calg_liouville`). -/
theorem csamp_row_independence_typeI_pisot (β : ℝ) [Fact (IsIntegral ℤ β)] (s K : ℕ)
    (hs : 1 ≤ s) (hK : 10 ^ 6 * (dimP β - 1 + 1) * (s + 1) ^ 3 * 4 ^ s ≤ K) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ L : ℕ, N ^ ((K : ℝ) ^ 11) ≤ L → ∀ A₀ : ℤ,
      (((Finset.range L).filter (fun n : ℕ =>
          ¬ CSampRowIndep 1 (dimP β - 1) s {s} (fun c => β ^ ((c : ℕ) + 1)) (fun _ => (1 : ℤ))
            N K ((A₀ + n : ℤ) : ℝ))).card : ℝ) ≤ L * N ^ (-(10 * (K : ℝ))) := by
  obtain ⟨cL, hcL, hL⟩ := calg_liouville (β := β)
  refine csamp_row_independence_typeI (dimP β - 1) s K hs hK _ hcL fun k hk => ?_
  have h := hL k hk
  rw [circleNorm_eq_abs_sub_round]
  exact h

end GelfondSarnak.PisotNumeration
