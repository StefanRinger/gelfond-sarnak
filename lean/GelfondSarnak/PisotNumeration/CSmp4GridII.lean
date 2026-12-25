import GelfondSarnak.PisotNumeration.CSmp4RepII
import GelfondSarnak.PisotNumeration.CSampDivisor

/-!
# The Type II grid-bad points on average over pairs

Paper, Proposition `c:arithmetic-sampling`, Type II: the grid-bad points `y ∈ [Y, 2Y)` of a
pair `(m₁, m₂)` are points where some `R_j(m_i y)` has a used upper coordinate in a bad cell.
Summed over `m ∈ [M, 2M)`, these are counted through `w = m y ∈ [MY, 4MY)`: every `w` has at
most `d(w) ≪ X^ξ` representations (`csamp_typeII_pairs`), and the bad `w` are counted by the
cell count (`csmp4_cell_count`) for `R_j(w)` itself, whose top coefficient
`a_s/(B_p c β^B)` is in the Weyl range on the scale `Λ = MY` (`csmp4_weylII`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset MeasureTheory

/-- The coefficient conditions of the cell count on the scale `Λ = MY`. -/
theorem csmp4_weylII {Λ N Q R βB lc0 ε δ η : ℝ} {s d : ℕ} (hΛ : 1 ≤ Λ) (hN1 : 1 ≤ N)
    (hQ1 : 1 ≤ Q) (hQ : Q ≤ N ^ ε) (hε1 : ε ≤ 1 / 100) (hR0 : 0 ≤ R)
    (hR : R ≤ 2 * Q ^ 10) (hβB1 : N * Q ^ 2 ≤ βB) (hβB2 : βB ≤ Λ ^ ((s : ℝ) - δ))
    (hlc0 : 0 < lc0) (hNΛ : Λ ^ (2 * η) ≤ N ^ (1 / 2 : ℝ))
    (hlow : Λ ^ (2 * η) * N ^ (10 * ε * d) ≤ Λ ^ δ) :
    lc0 / βB * R ≤ 2 * lc0 * Λ ^ (-(2 * η)) ∧
      lc0 / 2 ^ d * Λ ^ (2 * η - s) * R ^ (d - 1) ≤ lc0 / βB := by
  have hΛ0 : 0 < Λ := by linarith
  have hN0 : 0 < N := by linarith
  have hQ0 : 0 < Q := by linarith
  have hβB0 : 0 < βB := lt_of_lt_of_le (by positivity) hβB1
  constructor
  · have hQ8 : Q ^ 8 ≤ N ^ (8 * ε) := by
      rw [show (8 : ℝ) * ε = ε * (8 : ℕ) by push_cast; ring, Real.rpow_mul_natCast hN0.le]
      exact pow_le_pow_left₀ hQ0.le hQ 8
    have h1 : lc0 / βB * R ≤ lc0 / (N * Q ^ 2) * (2 * Q ^ 10) :=
      mul_le_mul (div_le_div_of_nonneg_left hlc0.le (by positivity) hβB1) hR hR0
        (by positivity)
    have h2 : lc0 / (N * Q ^ 2) * (2 * Q ^ 10) = 2 * lc0 * (Q ^ 8 / N) := by
      field_simp
    have h3 : Q ^ 8 / N ≤ N ^ (-(1 / 2 : ℝ)) := by
      rw [div_le_iff₀ hN0]
      calc Q ^ 8 ≤ N ^ (8 * ε) := hQ8
        _ ≤ N ^ (-(1 / 2 : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N ^ (-(1 / 2 : ℝ)) * N := by rw [Real.rpow_add hN0, Real.rpow_one]
    have h4 : N ^ (-(1 / 2 : ℝ)) ≤ Λ ^ (-(2 * η)) := by
      rw [Real.rpow_neg hN0.le, Real.rpow_neg hΛ0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hΛ0 _) hNΛ
    calc lc0 / βB * R ≤ _ := h1
      _ = _ := h2
      _ ≤ 2 * lc0 * N ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  · have hRd : R ^ (d - 1) ≤ 2 ^ d * N ^ (10 * ε * d) := by
      have h1 : R ^ (d - 1) ≤ (2 * Q ^ 10) ^ (d - 1) := pow_le_pow_left₀ hR0 hR _
      have hq : 1 ≤ 2 * Q ^ 10 := by
        have := one_le_pow₀ (n := 10) hQ1
        linarith
      have h2 : (2 * Q ^ 10) ^ (d - 1) ≤ (2 * Q ^ 10) ^ d :=
        pow_le_pow_right₀ hq (Nat.sub_le d 1)
      have h3 : (2 * Q ^ 10) ^ d = 2 ^ d * (Q ^ (10 * d)) := by rw [mul_pow, ← pow_mul]
      have h4 : Q ^ (10 * d) ≤ N ^ (10 * ε * d) := by
        rw [show (10 : ℝ) * ε * d = ε * ((10 * d : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_mul_natCast hN0.le]
        exact pow_le_pow_left₀ hQ0.le hQ _
      calc R ^ (d - 1) ≤ (2 * Q ^ 10) ^ d := h1.trans h2
        _ = 2 ^ d * Q ^ (10 * d) := h3
        _ ≤ 2 ^ d * N ^ (10 * ε * d) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hA : lc0 * Λ ^ (δ - s) ≤ lc0 / βB := by
      rw [le_div_iff₀ hβB0]
      have hp : 0 < Λ ^ (δ - s) := Real.rpow_pos_of_pos hΛ0 _
      calc lc0 * Λ ^ (δ - s) * βB ≤ lc0 * Λ ^ (δ - s) * Λ ^ ((s : ℝ) - δ) :=
            mul_le_mul_of_nonneg_left hβB2 (by positivity)
        _ = lc0 := by
            rw [mul_assoc, ← Real.rpow_add hΛ0, show δ - (s : ℝ) + ((s : ℝ) - δ) = 0 by ring,
              Real.rpow_zero, mul_one]
    have e1 : Λ ^ (2 * η - s) = Λ ^ (2 * η) * Λ ^ (-(s : ℝ)) := by
      rw [← Real.rpow_add hΛ0]; ring_nf
    have e2 : Λ ^ (δ - s) = Λ ^ δ * Λ ^ (-(s : ℝ)) := by
      rw [← Real.rpow_add hΛ0]; ring_nf
    have hs0 : 0 < Λ ^ (-(s : ℝ)) := Real.rpow_pos_of_pos hΛ0 _
    calc lc0 / 2 ^ d * Λ ^ (2 * η - s) * R ^ (d - 1)
        ≤ lc0 / 2 ^ d * Λ ^ (2 * η - s) * (2 ^ d * N ^ (10 * ε * d)) :=
          mul_le_mul_of_nonneg_left hRd (by positivity)
      _ = lc0 * Λ ^ (-(s : ℝ)) * (Λ ^ (2 * η) * N ^ (10 * ε * d)) := by
          rw [e1]; field_simp
      _ ≤ lc0 * Λ ^ (-(s : ℝ)) * Λ ^ δ := mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = lc0 * Λ ^ (δ - s) := by rw [e2]; ring
      _ ≤ _ := hA

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

open Classical in
/-- Paper: c:arithmetic-sampling, Type II: the bad `w ∈ [MY, 4MY)` (some used upper
coordinate of some `R_j(w)` in a bad cell), by the cell count on each window. -/
theorem csmp4_E_count (sh : CSampLocalShape β) (a : ℕ → ℤ) (Bp : ℕ) (hBp : 0 < Bp)
    (has : 0 < a sh.s) (jj : Fin sh.nS → ℕ) (bsh : ℕ → ℕ) (c : ℝ) (hc : 0 < c) (ε N : ℝ)
    {R : ℕ} (hR0 : 0 < R) (hR16 : 16 ≤ R) (cellBad : Set (Fin (dimP β) → Fin R)) {Vb : ℝ}
    (hVb0 : 0 ≤ Vb) (hvol : volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb)
    {κ L₀ cξ Cξ η δ : ℝ}
    (hcell : ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : Polynomial ℝ), V.natDegree ≤ sh.s →
      ∀ (c : ℝ) (B : ℕ),
      |(1 / c) / β ^ B * V.coeff sh.s| * Cξ * R ≤ (L : ℝ) ^ (-η) →
      (L : ℝ) ^ (η - sh.s) * (R : ℝ) ^ (dimP β - 1) ≤
        |(1 / c) / β ^ B * V.coeff sh.s| * cξ →
      (((Finset.range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (physPoint β (-((V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B))) ∈ cellBad)).card
          : ℝ) ≤ 64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)))
    (hCξ : 0 < Cξ) (hcξ : 0 < cξ) (Jt M Y : ℕ)
    (hβB : ∀ k : Fin (clocUpperCount sh ε N), csampH β ε N + 1 + (k : ℕ) ≤ Jt →
      N * csampQ β ε N ^ 2 ≤ β ^ (clocUpperB (β := β) ε N k) ∧
        β ^ (clocUpperB (β := β) ε N k) ≤ ((M : ℝ) * Y) ^ ((sh.s : ℝ) - δ))
    (hΛ1 : 1 ≤ (M : ℝ) * Y) (hN1 : 1 ≤ N) (hQ1 : 1 ≤ csampQ β ε N)
    (hQ : csampQ β ε N ≤ N ^ ε) (hε1 : ε ≤ 1 / 100) (hR : (R : ℝ) ≤ 2 * csampQ β ε N ^ 10)
    (hNΛ : ((M : ℝ) * Y) ^ (2 * η) ≤ N ^ (1 / 2 : ℝ))
    (hlow : ((M : ℝ) * Y) ^ (2 * η) * N ^ (10 * ε * (dimP β : ℝ)) ≤ ((M : ℝ) * Y) ^ δ)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hηs : η ≤ sh.s)
    (hbig1 : 8 * (2 * ((a sh.s : ℝ) / (Bp * c))) * Cξ ≤ ((M : ℝ) * Y) ^ η)
    (hbig2 : 1 ≤ (a sh.s : ℝ) / (Bp * c) / 2 ^ dimP β * cξ * ((M : ℝ) * Y) ^ η)
    (hL₀ : L₀ ≤ ((3 * M * Y : ℕ) : ℝ)) :
    (((Finset.range (3 * M * Y)).filter (fun n : ℕ =>
        csmp4GB sh a Bp jj bsh c ε N hR0 cellBad Jt ((M * Y + n : ℕ) : ℝ))).card : ℝ) ≤
      sh.nS * clocUpperCount sh ε N * (64 ^ dimP β * Vb *
        (((3 * M * Y : ℕ) : ℝ) + (R : ℝ) ^ dimP β * ((3 * M * Y : ℕ) : ℝ) ^ (1 - κ))) := by
  set Λ : ℝ := (M : ℝ) * Y with hΛ
  set Lc : ℕ := 3 * M * Y with hLc
  set Bnd : ℝ := 64 ^ dimP β * Vb * ((Lc : ℝ) + (R : ℝ) ^ dimP β * (Lc : ℝ) ^ (1 - κ))
    with hBnd
  have hLcΛ : (Lc : ℝ) = 3 * Λ := by rw [hLc, hΛ]; push_cast; ring
  have hBnd0 : 0 ≤ Bnd := by
    have : 0 ≤ (Lc : ℝ) ^ (1 - κ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  have hBp0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
  have has' : (0 : ℝ) < a sh.s := by exact_mod_cast has
  set lc0 : ℝ := (a sh.s : ℝ) / (Bp * c) with hlc0
  have hlc0p : 0 < lc0 := div_pos has' (mul_pos hBp0 hc)
  have hQ0 : 0 < csampQ β ε N := by linarith
  -- one window of one copy
  have hone : ∀ (j : Fin sh.nS) (k : Fin (clocUpperCount sh ε N)),
      (((Finset.range Lc).filter (fun n : ℕ => csampH β ε N + 1 + (k : ℕ) ≤ Jt ∧
        csmp4GridIdx R hR0 (physPoint β (-(((csmp2PolyR sh.s a Bp
          (((M * Y + n : ℕ) : ℝ) + jj j) + bsh (jj j)) / c) /
            β ^ (clocUpperB (β := β) ε N k)))) ∈ cellBad)).card : ℝ) ≤ Bnd := by
    intro j k
    by_cases hk : csampH β ε N + 1 + (k : ℕ) ≤ Jt
    · obtain ⟨hd, hl⟩ := csmp2PolyX_natDegree sh.s_pos (Nat.pos_iff_ne_zero.mp hBp)
        has.ne' (one_ne_zero (α := ℤ)) (jj j) (bsh (jj j)) 0
      set V := csmp2PolyX sh.s a Bp 1 (jj j) (bsh (jj j)) 0 with hV
      have hVc : V.coeff sh.s = (a sh.s : ℝ) / Bp := by
        have h := hl
        unfold Polynomial.leadingCoeff at h
        rw [hd] at h
        rw [h]; simp
      set B := clocUpperB (β := β) ε N k with hB
      obtain ⟨hB1, hB2⟩ := hβB k hk
      have hβB0 : 0 < β ^ B :=
        lt_of_lt_of_le (mul_pos (by linarith) (pow_pos hQ0 2)) hB1
      have hA : |(1 / c) / β ^ B * V.coeff sh.s| = lc0 / β ^ B := by
        rw [hVc, abs_of_pos (mul_pos (div_pos (one_div_pos.mpr hc) hβB0)
          (div_pos has' hBp0)), hlc0]
        field_simp
      obtain ⟨hup, hlo⟩ := csmp4_weylII (s := sh.s) (d := dimP β) hΛ1 hN1 hQ1 hQ hε1
        (Nat.cast_nonneg R) hR hB1 hB2 hlc0p hNΛ hlow
      obtain ⟨hc1, hc2⟩ := csmp4_weyl_ok (d := dimP β) (Lc := (Lc : ℝ)) hΛ1
        (by rw [hLcΛ]; linarith)
        (by rw [hLcΛ]; linarith) hη0 hη1 hηs (Nat.cast_nonneg R)
        (div_nonneg hlc0p.le hβB0.le) hCξ hcξ hup hlo hbig1 hbig2
      have hcount := hcell R hR0 hR16 cellBad Vb hVb0 hvol Lc hL₀ ((M * Y : ℕ) : ℤ) V hd.le c B
        (by rw [hA]; exact hc1) (by rw [hA]; exact hc2)
      refine le_trans ?_ hcount
      have hsub : (Finset.range Lc).filter (fun n : ℕ => csampH β ε N + 1 + (k : ℕ) ≤ Jt ∧
          csmp4GridIdx R hR0 (physPoint β (-(((csmp2PolyR sh.s a Bp
            (((M * Y + n : ℕ) : ℝ) + jj j) + bsh (jj j)) / c) / β ^ B))) ∈ cellBad) ⊆
          (Finset.range Lc).filter (fun n : ℕ => csmp4GridIdx R hR0
            (physPoint β (-((V.eval ((((M * Y : ℕ) : ℤ) + (n : ℤ) : ℤ) : ℝ) / c) / β ^ B)))
              ∈ cellBad) := by
        intro n hn
        rw [Finset.mem_filter] at hn ⊢
        refine ⟨hn.1, ?_⟩
        have hz : ((1 : ℤ) : ℝ) * (((0 : ℤ) : ℝ) + ((((M * Y : ℕ) : ℤ) + (n : ℤ) : ℤ) : ℝ)) +
            (jj j : ℝ) = ((M * Y + n : ℕ) : ℝ) + jj j := by push_cast; ring
        rw [hV, csmp2PolyX_eval, hz]
        exact hn.2.2
      exact_mod_cast Finset.card_le_card hsub
    · have : (Finset.range Lc).filter (fun n : ℕ => csampH β ε N + 1 + (k : ℕ) ≤ Jt ∧
          csmp4GridIdx R hR0 (physPoint β (-(((csmp2PolyR sh.s a Bp
            (((M * Y + n : ℕ) : ℝ) + jj j) + bsh (jj j)) / c) /
              β ^ (clocUpperB (β := β) ε N k)))) ∈ cellBad) = ∅ :=
        Finset.filter_false_of_mem fun n _ h => hk h.1
      rw [this]; simpa using hBnd0
  -- the union bound
  have h1 := csmp4_card_filter_exists (Finset.range Lc) (fun (n : ℕ) (q : Fin sh.nS ×
      Fin (clocUpperCount sh ε N)) => csampH β ε N + 1 + (q.2 : ℕ) ≤ Jt ∧
      csmp4GridIdx R hR0 (physPoint β (-(((csmp2PolyR sh.s a Bp
        (((M * Y + n : ℕ) : ℝ) + jj q.1) + bsh (jj q.1)) / c) /
          β ^ (clocUpperB (β := β) ε N q.2)))) ∈ cellBad)
  have hfil : (Finset.range Lc).filter (fun n : ℕ =>
      csmp4GB sh a Bp jj bsh c ε N hR0 cellBad Jt ((M * Y + n : ℕ) : ℝ)) =
      (Finset.range Lc).filter (fun n : ℕ => ∃ q : Fin sh.nS × Fin (clocUpperCount sh ε N),
        csampH β ε N + 1 + (q.2 : ℕ) ≤ Jt ∧
        csmp4GridIdx R hR0 (physPoint β (-(((csmp2PolyR sh.s a Bp
          (((M * Y + n : ℕ) : ℝ) + jj q.1) + bsh (jj q.1)) / c) /
            β ^ (clocUpperB (β := β) ε N q.2)))) ∈ cellBad) := by
    refine Finset.filter_congr fun n _ => ?_
    unfold csmp4GB
    constructor
    · rintro ⟨j, k, hk, hin⟩; exact ⟨(j, k), hk, hin⟩
    · rintro ⟨⟨j, k⟩, hk, hin⟩; exact ⟨j, k, hk, hin⟩
  rw [hfil]
  refine (Nat.cast_le.mpr h1).trans ?_
  push_cast
  refine (Finset.sum_le_sum fun q _ => by convert hone q.1 q.2 using 8; push_cast; ring).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; exact le_rfl

open Classical in
/-- Paper: c:arithmetic-sampling, Type II: the products `m y` with `m ∈ [M, 2M)`,
`y ∈ [Y, 2Y)` hitting a set of `w` are counted with the divisor bound. -/
theorem csmp4_pairs_GB (GB : ℝ → Prop) (M Y : ℕ) (hM : 1 ≤ M) (hY : 1 ≤ Y) {ξ C : ℝ}
    (hξ : 0 < ξ) (hC : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ξ) :
    (∑ m ∈ Finset.Ico M (2 * M),
        (((Finset.Ico Y (2 * Y)).filter (fun y : ℕ => GB ((m : ℝ) * y))).card : ℝ)) ≤
      (((Finset.range (3 * M * Y)).filter (fun n : ℕ => GB ((M * Y + n : ℕ) : ℝ))).card : ℝ) *
        (C * ((4 * M * Y : ℕ) : ℝ) ^ ξ) := by
  set E := ((Finset.range (3 * M * Y)).filter (fun n : ℕ => GB ((M * Y + n : ℕ) : ℝ))).image
    (fun n => M * Y + n) with hE
  have hEc : E.card ≤ ((Finset.range (3 * M * Y)).filter
      (fun n : ℕ => GB ((M * Y + n : ℕ) : ℝ))).card := Finset.card_image_le
  have hEw : ∀ w ∈ E, 1 ≤ w ∧ (w : ℝ) ≤ ((4 * M * Y : ℕ) : ℝ) := by
    intro w hw
    rw [hE, Finset.mem_image] at hw
    obtain ⟨n, hn, rfl⟩ := hw
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have h1 : 1 ≤ M * Y := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    refine ⟨by omega, ?_⟩
    have : M * Y + n ≤ 4 * M * Y := by
      have : 3 * M * Y = 3 * (M * Y) := by ring
      have : 4 * M * Y = 4 * (M * Y) := by ring
      omega
    exact_mod_cast this
  have hpairs := csamp_typeII_pairs hξ hC (Finset.Ico M (2 * M)) (Finset.Ico Y (2 * Y)) E hEw
  have hsum : (∑ m ∈ Finset.Ico M (2 * M),
      ((Finset.Ico Y (2 * Y)).filter (fun y : ℕ => GB ((m : ℝ) * y))).card) =
      ((Finset.Ico M (2 * M) ×ˢ Finset.Ico Y (2 * Y)).filter
        (fun q : ℕ × ℕ => GB ((q.1 : ℝ) * q.2))).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun m _ => by rw [Finset.card_filter]
  have hsub : (Finset.Ico M (2 * M) ×ˢ Finset.Ico Y (2 * Y)).filter
      (fun q : ℕ × ℕ => GB ((q.1 : ℝ) * q.2)) ⊆
      (Finset.Ico M (2 * M) ×ˢ Finset.Ico Y (2 * Y)).filter (fun q => q.1 * q.2 ∈ E) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hg⟩ := hq
    refine ⟨⟨⟨h1, h2⟩, h3, h4⟩, ?_⟩
    have hlo : M * Y ≤ q.1 * q.2 := Nat.mul_le_mul h1 h3
    have hhi : q.1 * q.2 < 4 * M * Y := by
      have : q.1 * q.2 < (2 * M) * (2 * Y) := Nat.mul_lt_mul'' h2 h4
      have e : (2 * M) * (2 * Y) = 4 * M * Y := by ring
      omega
    rw [hE, Finset.mem_image]
    refine ⟨q.1 * q.2 - M * Y, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by
      have : 3 * M * Y = 4 * M * Y - M * Y := by
        have : 4 * M * Y = 3 * M * Y + M * Y := by ring
        omega
      omega, ?_⟩
    have : M * Y + (q.1 * q.2 - M * Y) = q.1 * q.2 := by omega
    rw [this]; push_cast; exact hg
  have hC0 : 0 ≤ C * ((4 * M * Y : ℕ) : ℝ) ^ ξ := by
    have h1 := hC 1 le_rfl
    simp at h1
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc (∑ m ∈ Finset.Ico M (2 * M),
        (((Finset.Ico Y (2 * Y)).filter (fun y : ℕ => GB ((m : ℝ) * y))).card : ℝ))
      = (((Finset.Ico M (2 * M) ×ˢ Finset.Ico Y (2 * Y)).filter
        (fun q : ℕ × ℕ => GB ((q.1 : ℝ) * q.2))).card : ℝ) := by exact_mod_cast hsum
    _ ≤ (((Finset.Ico M (2 * M) ×ˢ Finset.Ico Y (2 * Y)).filter
        (fun q => q.1 * q.2 ∈ E)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ E.card * (C * ((4 * M * Y : ℕ) : ℝ) ^ ξ) := hpairs
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hEc) hC0

open Classical in
/-- The pair count is at most the sum of the two single counts. -/
theorem csmp4_pair_sum (G : ℕ → ℕ → Prop) (I T : Finset ℕ) :
    (∑ m₁ ∈ I, ∑ m₂ ∈ I, ((T.filter (fun y => G m₁ y ∨ G m₂ y)).card : ℝ)) ≤
      2 * I.card * ∑ m ∈ I, ((T.filter (fun y => G m y)).card : ℝ) := by
  have h1 : ∀ m₁ m₂, ((T.filter (fun y => G m₁ y ∨ G m₂ y)).card : ℝ) ≤
      ((T.filter (fun y => G m₁ y)).card : ℝ) + ((T.filter (fun y => G m₂ y)).card : ℝ) := by
    intro m₁ m₂
    rw [Finset.filter_or]
    exact_mod_cast Finset.card_union_le _ _
  refine (Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => h1 m₁ m₂).trans ?_
  rw [Finset.sum_congr rfl fun m₁ _ => Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (f := fun m₁ m₂ => ((T.filter (fun y => G m₂ y)).card : ℝ))]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  exact le_of_eq (by ring)

/-- Paper: c:arithmetic-sampling, Type II: the averaged grid-bad error is power-small. -/
theorem csmp4_T2II {d : ℕ} {M Y Λ Q R G Ecnt cnt Ccnt Cw cw κ ε ζ nS bβ ξ Cdiv A : ℝ}
    (hY : 1 ≤ Y) (hM : 1 ≤ M) (hΛ : Λ = M * Y) (hQ1 : 1 ≤ Q) (hcw : 0 ≤ cw) (hbβ : 0 ≤ bβ)
    (hQc : Q ^ (-cw) ≤ bβ * Y ^ (-(ζ * ε * cw))) (hR0 : 0 ≤ R)
    (hRd : R ^ d ≤ 2 ^ d * Y ^ (10 * ε * d * ζ)) (hκ : 0 < κ)
    (hεκ : 10 * ε * d * ζ ≤ min κ 1 / 4) (hξ0 : 0 ≤ ξ) (hΛA : 4 * Λ ≤ Y ^ A)
    (hξ1 : A * ξ ≤ ζ * ε * cw / 2) (hξ2 : A * ξ ≤ min κ 1 / 4) (hcnt0 : 0 ≤ cnt)
    (hcnt : cnt ≤ Ccnt) (hnS : 0 ≤ nS) (hCw : 0 ≤ Cw) (hCdiv : 0 ≤ Cdiv)
    (hG : G ≤ Ecnt * (Cdiv * (4 * Λ) ^ ξ))
    (hE : Ecnt ≤ nS * cnt * (64 ^ d * (Cw * Q ^ (-cw)) *
      (3 * Λ + R ^ d * (3 * Λ) ^ (1 - κ)))) :
    2 * (2 * M * G) / Y ≤ 12 * M ^ 2 * nS * Ccnt * 64 ^ d * Cw * Cdiv * (bβ + 2 ^ d) *
      (Y ^ (-(ζ * ε * cw / 2)) + Y ^ (-(min κ 1 / 2))) := by
  set κ' := min κ 1 with hκ'
  have hY0 : 0 < Y := by linarith
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact one_le_mul_of_one_le_of_one_le hM hY
  have hΛ0 : 0 < Λ := by linarith
  have hYΛ : Y ≤ Λ := by rw [hΛ]; exact le_mul_of_one_le_left hY0.le hM
  have hκ'κ : κ' ≤ κ := min_le_left _ _
  have hκ'0 : 0 < κ' := lt_min hκ one_pos
  have hQ0 : 0 ≤ Q ^ (-cw) := Real.rpow_nonneg (by linarith) _
  have hK : 0 ≤ nS * cnt * 64 ^ d * Cw := by positivity
  have hξY : (4 * Λ) ^ ξ ≤ Y ^ (A * ξ) := by
    rw [Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow (by linarith) hΛA hξ0
  have hYAξ : 0 ≤ Y ^ (A * ξ) := Real.rpow_nonneg hY0.le _
  -- the factor `(3Λ)^{1-κ} ≤ 3 Λ Λ^{-κ}`
  have h3 : (3 * Λ) ^ (1 - κ) ≤ 3 * Λ * Λ ^ (-κ) := by
    rw [Real.mul_rpow (by norm_num) hΛ0.le]
    have e : Λ ^ (1 - κ) = Λ * Λ ^ (-κ) := by
      rw [show 1 - κ = 1 + -κ by ring, Real.rpow_add hΛ0, Real.rpow_one]
    rw [e]
    have h31 : (3 : ℝ) ^ (1 - κ) ≤ 3 := by
      calc (3 : ℝ) ^ (1 - κ) ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 3 := Real.rpow_one 3
    have : 0 ≤ Λ * Λ ^ (-κ) := by positivity
    nlinarith
  have hΛκ : Λ ^ (-κ) ≤ Y ^ (-κ') := by
    calc Λ ^ (-κ) ≤ Λ ^ (-κ') := Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith)
      _ ≤ Y ^ (-κ') := Real.rpow_le_rpow_of_nonpos hY0 hYΛ (by linarith)
  -- the two terms
  have hT1 : Q ^ (-cw) * Y ^ (A * ξ) ≤ bβ * Y ^ (-(ζ * ε * cw / 2)) := by
    calc Q ^ (-cw) * Y ^ (A * ξ) ≤ bβ * Y ^ (-(ζ * ε * cw)) * Y ^ (A * ξ) :=
          mul_le_mul_of_nonneg_right hQc hYAξ
      _ = bβ * Y ^ (-(ζ * ε * cw) + A * ξ) := by rw [Real.rpow_add hY0]; ring
      _ ≤ bβ * Y ^ (-(ζ * ε * cw / 2)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by linarith)) hbβ
  have hQle1 : Q ^ (-cw) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)
  have hYa : 0 ≤ Y ^ (-(ζ * ε * cw / 2)) := Real.rpow_nonneg hY0.le _
  have hYb : 0 ≤ Y ^ (-(κ' / 2)) := Real.rpow_nonneg hY0.le _
  have hRd0 : 0 ≤ R ^ d := pow_nonneg hR0 d
  have hΛκ0 : 0 ≤ Λ ^ (-κ) := Real.rpow_nonneg hΛ0.le _
  have hT2 : Q ^ (-cw) * (R ^ d * Λ ^ (-κ)) * Y ^ (A * ξ) ≤ 2 ^ d * Y ^ (-(κ' / 2)) := by
    calc Q ^ (-cw) * (R ^ d * Λ ^ (-κ)) * Y ^ (A * ξ)
        ≤ 1 * ((2 ^ d * Y ^ (10 * ε * d * ζ)) * Y ^ (-κ')) * Y ^ (A * ξ) := by
          apply mul_le_mul_of_nonneg_right _ hYAξ
          apply mul_le_mul hQle1 (mul_le_mul hRd hΛκ hΛκ0 (by positivity))
            (mul_nonneg hRd0 hΛκ0) zero_le_one
      _ = 2 ^ d * Y ^ (10 * ε * d * ζ + -κ' + A * ξ) := by
          rw [Real.rpow_add hY0, Real.rpow_add hY0]; ring
      _ ≤ 2 ^ d * Y ^ (-(κ' / 2)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
            (by positivity)
  have hcore : Q ^ (-cw) * Y ^ (A * ξ) * (1 + R ^ d * Λ ^ (-κ)) ≤
      bβ * Y ^ (-(ζ * ε * cw / 2)) + 2 ^ d * Y ^ (-(κ' / 2)) := by
    have e : Q ^ (-cw) * Y ^ (A * ξ) * (1 + R ^ d * Λ ^ (-κ)) =
        Q ^ (-cw) * Y ^ (A * ξ) + Q ^ (-cw) * (R ^ d * Λ ^ (-κ)) * Y ^ (A * ξ) := by ring
    rw [e]; exact add_le_add hT1 hT2
  have hEc0 : 0 ≤ Cdiv * (4 * Λ) ^ ξ := mul_nonneg hCdiv (Real.rpow_nonneg (by linarith) _)
  have hX0 : 0 ≤ nS * cnt * (64 ^ d * (Cw * Q ^ (-cw)) * (3 * Λ + R ^ d * (3 * Λ) ^ (1 - κ))) :=
    by have : 0 ≤ (3 * Λ) ^ (1 - κ) := Real.rpow_nonneg (by linarith) _
       positivity
  have step1 : G ≤ nS * cnt * (64 ^ d * (Cw * Q ^ (-cw)) *
      (3 * Λ * (1 + R ^ d * Λ ^ (-κ)))) * (Cdiv * Y ^ (A * ξ)) := by
    have h2 : 3 * Λ + R ^ d * (3 * Λ) ^ (1 - κ) ≤ 3 * Λ * (1 + R ^ d * Λ ^ (-κ)) := by
      have := mul_le_mul_of_nonneg_left h3 hRd0
      linarith
    calc G ≤ Ecnt * (Cdiv * (4 * Λ) ^ ξ) := hG
      _ ≤ (nS * cnt * (64 ^ d * (Cw * Q ^ (-cw)) * (3 * Λ + R ^ d * (3 * Λ) ^ (1 - κ)))) *
          (Cdiv * (4 * Λ) ^ ξ) := mul_le_mul_of_nonneg_right hE hEc0
      _ ≤ _ := by
          apply mul_le_mul _ (mul_le_mul_of_nonneg_left hξY hCdiv) hEc0 (by positivity)
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hnS hcnt0)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have e3 : 2 * (2 * M * (nS * cnt * (64 ^ d * (Cw * Q ^ (-cw)) *
      (3 * Λ * (1 + R ^ d * Λ ^ (-κ)))) * (Cdiv * Y ^ (A * ξ)))) / Y =
      12 * M ^ 2 * (nS * cnt * 64 ^ d * Cw) * Cdiv *
        (Q ^ (-cw) * Y ^ (A * ξ) * (1 + R ^ d * Λ ^ (-κ))) := by
    rw [hΛ]; field_simp; ring
  calc 2 * (2 * M * G) / Y ≤ 2 * (2 * M * (nS * cnt * (64 ^ d * (Cw * Q ^ (-cw)) *
        (3 * Λ * (1 + R ^ d * Λ ^ (-κ)))) * (Cdiv * Y ^ (A * ξ)))) / Y := by
        apply div_le_div_of_nonneg_right _ hY0.le
        have : 0 ≤ 2 * M := by linarith
        have h := mul_le_mul_of_nonneg_left step1 this
        linarith only [h]
    _ = _ := e3
    _ ≤ 12 * M ^ 2 * (nS * cnt * 64 ^ d * Cw) * Cdiv *
        (bβ * Y ^ (-(ζ * ε * cw / 2)) + 2 ^ d * Y ^ (-(κ' / 2))) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ ≤ 12 * M ^ 2 * (nS * Ccnt * 64 ^ d * Cw) * Cdiv * ((bβ + 2 ^ d) *
        (Y ^ (-(ζ * ε * cw / 2)) + Y ^ (-(κ' / 2)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by
            have : 0 ≤ nS * 64 ^ d * Cw := by positivity
            have h := mul_le_mul_of_nonneg_left hcnt this
            linarith) (by positivity)) hCdiv) _ (by positivity) (by
              have : 0 ≤ Ccnt := hcnt0.trans hcnt
              positivity)
        have : (0 : ℝ) ≤ 2 ^ d := by positivity
        rw [show (bβ + 2 ^ d) * (Y ^ (-(ζ * ε * cw / 2)) + Y ^ (-(κ' / 2))) =
          bβ * Y ^ (-(ζ * ε * cw / 2)) + 2 ^ d * Y ^ (-(κ' / 2)) +
            (bβ * Y ^ (-(κ' / 2)) + 2 ^ d * Y ^ (-(ζ * ε * cw / 2))) by ring]
        linarith only [mul_nonneg hbβ hYb, mul_nonneg this hYa]
    _ = _ := by ring

end GelfondSarnak.PisotNumeration
