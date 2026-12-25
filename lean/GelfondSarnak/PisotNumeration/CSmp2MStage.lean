import GelfondSarnak.PisotNumeration.CSmp2Count

/-!
# `c:row-independence`, Type II, the stage in the multipliers

Paper, proof of Proposition `c:arithmetic-sampling`, "Independence of the finite polynomial
rows": "For Type II first impose `‖∑_{i,l} a_{il}·α m_i^l‖ ≥ N^{−K_0^6}`
(`0 < max |a_{il}| ≤ N^{K_0^4}`), where the `a_{il}` are integral rows. Vary a multiplier with
a nonzero vector polynomial, keeping the other fixed. … The Weyl or geometric estimate on
length `M ≥ N^{K_0^{11}}` gives means … and arc discrepancy …. This absorbs the union over at
most `(3N^{K_0^4})^{2s(d−1)}` arrays. The same discrepancy also imposes the lower bound
`N^{−K_0^4}` for the smaller arrays through `N^{K_0^2}`."

Here the values are `α_c m_i^{j+1}` (`i ∈ Fin 2`, `c ∈ Fin r`, `j ∈ Fin s`, `csmp2Val`), and
the statement is for general exponents: coefficients through `N^b`, the threshold `N^{−a}`,
and multipliers `m_i = B_m + n_i`, `n_i < M`, with `M ≥ N^Λ`; at most
`(3N^b)^{2rs} · 10 M² N^{−a}` pairs fail. The Liouville bound for `α` gives the row tests of
the polynomial in one multiplier (`csamp_liouville_nonres`), and `csmp2_count_array` counts the
bad values of that multiplier for each fixed value of the other one.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Transfer GelfondSarnak.Parameters Filter

/-- The Type II values `α_c m_i^{j+1}` (`i ∈ Fin 2`, `c ∈ Fin r`, `j ∈ Fin s`). -/
def csmp2Val {r : ℕ} (s : ℕ) (α : Fin r → ℝ) (mm : Fin 2 → ℤ) (x : Fin 2 × Fin r × Fin s) : ℝ :=
  α x.2.1 * (mm x.1 : ℝ) ^ ((x.2.2 : ℕ) + 1)

/-- The rows of the polynomial in one multiplier: row `c`, order `j + 1`. -/
def csmp2MData (r s : ℕ) : RowCoordinates (Fin r × Fin s) (Fin r) where
  row := fun p => p.1
  order := fun p => (p.2 : ℕ) + 1
  order_pos := fun _ => by omega
  distinct := fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Fin.ext (by omega))
  multiplier := fun _ => 1
  multiplier_pos := fun _ => le_rfl

/-- The part of group `i` of an array: `T_i(m) = ∑_{c,j} f(i,c,j) α_c m^{j+1}`. -/
def csmp2GroupPart {r s : ℕ} (α : Fin r → ℝ) (f : Fin 2 × Fin r × Fin s → ℤ) (i : Fin 2)
    (m : ℝ) : ℝ :=
  ∑ p : Fin r × Fin s, (f (i, p) : ℝ) * α ((csmp2MData r s).row p) * m ^ (csmp2MData r s).order p

theorem csmp2_sum_split {r s : ℕ} (α : Fin r → ℝ) (f : Fin 2 × Fin r × Fin s → ℤ)
    (mm : Fin 2 → ℤ) :
    ∑ x, (f x : ℝ) * csmp2Val s α mm x =
      csmp2GroupPart α f 0 (mm 0) + csmp2GroupPart α f 1 (mm 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  unfold csmp2GroupPart csmp2Val csmp2MData
  simp only
  congr 1 <;> refine Finset.sum_congr rfl fun p _ => ?_ <;> ring

/-- Counting the pairs of a square by the fibres over the second coordinate. -/
theorem csmp2_card_square_right (A : Finset ℕ) (p : ℕ × ℕ → Prop) [DecidablePred p] :
    (((A ×ˢ A).filter p).card : ℝ) = ∑ n₂ ∈ A, ((A.filter fun n₁ => p (n₁, n₂)).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  rw [Finset.card_filter, Nat.cast_sum]

/-- Counting the pairs of a square by the fibres over the first coordinate. -/
theorem csmp2_card_square_left (A : Finset ℕ) (p : ℕ × ℕ → Prop) [DecidablePred p] :
    (((A ×ˢ A).filter p).card : ℝ) = ∑ n₁ ∈ A, ((A.filter fun n₂ => p (n₁, n₂)).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.card_filter, Nat.cast_sum]

/-- The multipliers `m_i = B_m + n_i`. -/
def csmp2Mult (Bm : ℤ) (n : ℕ × ℕ) : Fin 2 → ℤ := ![Bm + n.1, Bm + n.2]

open Classical in
/-- Paper: c:row-independence, Type II, the multiplier stage for one array: for a nonzero
array through `N^b` at most `10 M² N^{−a}` pairs `(n₁, n₂) ∈ [0, M)²` have
`‖∑ f(i,c,j) α_c m_i^{j+1}‖ < N^{−a}`. -/
theorem csmp2_mstage_one (r s : ℕ) (hs : 1 ≤ s) (α : Fin r → ℝ) {cL : ℝ} (hcL : 0 < cL)
    (hLiou : ∀ k : Fin r → ℤ, k ≠ 0 → cL ≤ circleNorm (∑ c, (k c : ℝ) * α c) * ‖k‖ ^ r)
    {a b Λ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hΛ1 : 2 * (a * 2 ^ s) + 2 ≤ Λ)
    (hΛ2 : (r : ℝ) * ((a * 2 ^ s + 1) * s + 2 * a + b + 1) + a * 2 ^ s < Λ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ M : ℕ, N ^ Λ ≤ M → ∀ Bm : ℤ,
      ∀ f : Fin 2 × Fin r × Fin s → ℤ, f ≠ 0 → (∀ x, |(f x : ℝ)| ≤ N ^ b) →
      ((((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
          circleNorm (∑ x, (f x : ℝ) * csmp2Val s α (csmp2Mult Bm n) x) < N ^ (-a))).card : ℝ) ≤
        10 * (M : ℝ) ^ 2 * N ^ (-a) := by
  set X : ℝ := (a * 2 ^ s + 1) * s + 2 * a + b + 1 with hX
  have hX0 : 0 < X := by positivity
  obtain ⟨N₁, hN₁⟩ := csmp2_count_array (csmp2MData r s) (fun _ => rfl) hs
    (fun p => by change (p.2 : ℕ) + 1 ≤ s; omega) ha
  have ev := (eventually_ge_atTop N₁).and <| (eventually_ge_atTop (1 : ℝ)).and <|
    (csamp_ev_mul_le (3 / (2 * cL)) (p := (r : ℝ) * X - Λ) (q := -(a * 2 ^ s)) (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ev
  refine ⟨N₀, fun N hN M hM Bm f hf hfb => ?_⟩
  obtain ⟨hNa, hN1, e1⟩ := hN₀ N hN
  have hN0 : 0 < N := by linarith
  have hF1 : 1 ≤ N ^ X := Real.one_le_rpow hN1 hX0.le
  have tests := csamp_liouville_nonres α hLiou hF1
  have hFr : (N ^ X) ^ r = N ^ ((r : ℝ) * X) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, mul_comm]
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hlin3 : 1 / (2 * (M : ℝ) * (cL / (N ^ X) ^ r)) ≤ N ^ (-(a * 2 ^ s)) / 3 := by
    rw [hFr]
    have hid : 1 / (2 * (M : ℝ) * (cL / N ^ ((r : ℝ) * X))) =
        N ^ ((r : ℝ) * X) / (2 * cL * M) := by field_simp
    calc 1 / (2 * (M : ℝ) * (cL / N ^ ((r : ℝ) * X))) = N ^ ((r : ℝ) * X) / (2 * cL * M) := hid
      _ ≤ N ^ ((r : ℝ) * X) / (2 * cL * N ^ Λ) := by gcongr
      _ = 3 / (2 * cL) * N ^ ((r : ℝ) * X - Λ) / 3 := by
          rw [Real.rpow_sub hN0]; field_simp
      _ ≤ N ^ (-(a * 2 ^ s)) / 3 := by linarith
  have hgap : 0 < cL / (N ^ X) ^ r := by positivity
  have hML : N ^ (2 * (a * 2 ^ s) + 2) ≤ (M : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hN1 hΛ1) hM
  have hcount := hN₁ N hNa b hb α _ hgap M hML hlin3 tests
  obtain ⟨x0, hx0⟩ : ∃ x, f x ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  set i0 := x0.1
  have hfi : (fun p => f (i0, p)) ≠ 0 := by
    intro h0
    exact hx0 (by simpa using congrFun h0 x0.2)
  have hfib : ∀ p, |((fun p => f (i0, p)) p : ℝ)| ≤ N ^ b := fun p => hfb _
  have hrow : ∀ (A₀ : ℤ) (θ₀ : ℝ), (((Finset.range M).filter (fun n : ℕ =>
      circleNorm (csmp2GroupPart α f i0 ((A₀ + n : ℤ) : ℝ) + θ₀) < N ^ (-a))).card : ℝ) ≤
        10 * M * N ^ (-a) := fun A₀ θ₀ => hcount _ hfi hfib A₀ θ₀
  have hsum : ∀ n : ℕ × ℕ, ∑ x, (f x : ℝ) * csmp2Val s α (csmp2Mult Bm n) x =
      csmp2GroupPart α f 0 ((Bm + n.1 : ℤ) : ℝ) + csmp2GroupPart α f 1 ((Bm + n.2 : ℤ) : ℝ) := by
    intro n
    rw [csmp2_sum_split]
    rfl
  simp_rw [hsum]
  have hM2 : (10 : ℝ) * (M : ℝ) ^ 2 * N ^ (-a) =
      ∑ _n ∈ Finset.range M, 10 * (M : ℝ) * N ^ (-a) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hM2]
  rcases Fin.exists_fin_two.mp ⟨i0, rfl⟩ with h0 | h1
  · rw [csmp2_card_square_right]
    refine Finset.sum_le_sum fun n₂ _ => ?_
    have := hrow Bm (csmp2GroupPart α f 1 ((Bm + n₂ : ℤ) : ℝ))
    rw [← h0]
    exact this
  · rw [csmp2_card_square_left]
    refine Finset.sum_le_sum fun n₁ _ => ?_
    have := hrow Bm (csmp2GroupPart α f 0 ((Bm + n₁ : ℤ) : ℝ))
    rw [← h1]
    simp_rw [add_comm (csmp2GroupPart α f 0 _)]
    exact this

open Classical in
/-- The integral box `[−⌊F⌋, ⌊F⌋]^κ` contains every array through `F` and has at most
`(3F)^{#κ}` elements (`F ≥ 1`). -/
theorem csmp2_box_facts (κ : Type) [Fintype κ] [DecidableEq κ] {F : ℝ} (hF : 1 ≤ F) :
    (∀ f : κ → ℤ, (∀ x, |(f x : ℝ)| ≤ F) →
      f ∈ Fintype.piFinset (fun _ : κ => Finset.Icc (-(⌊F⌋₊ : ℤ)) ⌊F⌋₊)) ∧
    (((Fintype.piFinset (fun _ : κ => Finset.Icc (-(⌊F⌋₊ : ℤ)) ⌊F⌋₊)).card : ℝ) ≤
      (3 * F) ^ Fintype.card κ) ∧
    (∀ f ∈ Fintype.piFinset (fun _ : κ => Finset.Icc (-(⌊F⌋₊ : ℤ)) ⌊F⌋₊), ∀ x,
      |(f x : ℝ)| ≤ F) := by
  refine ⟨fun f hf => Fintype.mem_piFinset.mpr fun x =>
    Finset.mem_Icc.mpr (abs_le.mp (csamp_abs_le_floor (hf x))), ?_, ?_⟩
  · have hc : (Fintype.piFinset (fun _ : κ => Finset.Icc (-(⌊F⌋₊ : ℤ)) ⌊F⌋₊)).card =
        (2 * ⌊F⌋₊ + 1) ^ Fintype.card κ := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
      congr 1
      have : (⌊F⌋₊ : ℤ) + 1 - -(⌊F⌋₊ : ℤ) = ((2 * ⌊F⌋₊ + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    have hM : (2 * (⌊F⌋₊ : ℝ) + 1 : ℝ) ≤ 3 * F := by
      have : (⌊F⌋₊ : ℝ) ≤ F := Nat.floor_le (by linarith)
      linarith
    rw [hc]
    push_cast
    exact pow_le_pow_left₀ (by positivity) hM _
  · intro f hf x
    have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf x)
    have h2 : |f x| ≤ (⌊F⌋₊ : ℤ) := abs_le.mpr h1
    have h3 : ((|f x| : ℤ) : ℝ) ≤ (⌊F⌋₊ : ℝ) := by exact_mod_cast h2
    rw [Int.cast_abs] at h3
    exact h3.trans (Nat.floor_le (by linarith))

open Classical in
/-- Paper: c:row-independence, Type II, the multiplier stage: at most
`(3N^b)^{2rs} · 10 M² N^{−a}` pairs `(n₁, n₂) ∈ [0, M)²` fail the row tests
`‖∑ f(i,c,j) α_c m_i^{j+1}‖ ≥ N^{−a}` for all nonzero arrays through `N^b`. -/
theorem csmp2_mstage (r s : ℕ) (hs : 1 ≤ s) (α : Fin r → ℝ) {cL : ℝ} (hcL : 0 < cL)
    (hLiou : ∀ k : Fin r → ℤ, k ≠ 0 → cL ≤ circleNorm (∑ c, (k c : ℝ) * α c) * ‖k‖ ^ r)
    {a b Λ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hΛ1 : 2 * (a * 2 ^ s) + 2 ≤ Λ)
    (hΛ2 : (r : ℝ) * ((a * 2 ^ s + 1) * s + 2 * a + b + 1) + a * 2 ^ s < Λ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ M : ℕ, N ^ Λ ≤ M → ∀ Bm : ℤ,
      ((((Finset.range M) ×ˢ (Finset.range M)).filter (fun n =>
          ¬ RowNonresonance (csmp2Val s α (csmp2Mult Bm n)) (N ^ b) (N ^ (-a)))).card : ℝ) ≤
        (3 * N ^ b) ^ (2 * r * s) * (10 * (M : ℝ) ^ 2 * N ^ (-a)) := by
  obtain ⟨N₁, hN₁⟩ := csmp2_mstage_one r s hs α hcL hLiou ha hb hΛ1 hΛ2
  refine ⟨max N₁ 1, fun N hN M hM Bm => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hFb : 1 ≤ N ^ b := Real.one_le_rpow hN1 hb
  obtain ⟨hin, hcard, hbd⟩ := csmp2_box_facts (Fin 2 × Fin r × Fin s) hFb
  set box := Fintype.piFinset (fun _ : Fin 2 × Fin r × Fin s =>
    Finset.Icc (-(⌊N ^ b⌋₊ : ℤ)) ⌊N ^ b⌋₊)
  set sq := (Finset.range M) ×ˢ (Finset.range M)
  have hsub : sq.filter (fun n =>
      ¬ RowNonresonance (csmp2Val s α (csmp2Mult Bm n)) (N ^ b) (N ^ (-a))) ⊆
      (box.filter (fun f => f ≠ 0)).biUnion (fun f => sq.filter (fun n =>
        circleNorm (∑ x, (f x : ℝ) * csmp2Val s α (csmp2Mult Bm n) x) < N ^ (-a))) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnL, hbad⟩ := hn
    unfold RowNonresonance at hbad
    push Not at hbad
    obtain ⟨f, hf0, hfb, hlt⟩ := hbad
    rw [Finset.mem_biUnion]
    exact ⟨f, Finset.mem_filter.mpr ⟨hin f hfb, hf0⟩, Finset.mem_filter.mpr ⟨hnL, hlt⟩⟩
  have hcnt := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hk : Fintype.card (Fin 2 × Fin r × Fin s) = 2 * r * s := by
    simp [Fintype.card_prod]; ring
  calc _ ≤ ∑ f ∈ box.filter (fun f => f ≠ 0), ((sq.filter (fun n =>
          circleNorm (∑ x, (f x : ℝ) * csmp2Val s α (csmp2Mult Bm n) x) < N ^ (-a))).card : ℝ) := by
        exact_mod_cast hcnt
    _ ≤ ∑ _f ∈ box.filter (fun f => f ≠ 0), 10 * (M : ℝ) ^ 2 * N ^ (-a) := by
        refine Finset.sum_le_sum fun f hf => ?_
        obtain ⟨hfb, hf0⟩ := Finset.mem_filter.mp hf
        exact hN₁ N (le_trans (le_max_left _ _) hN) M hM Bm f hf0 (hbd f hfb)
    _ = ((box.filter (fun f => f ≠ 0)).card : ℝ) * (10 * (M : ℝ) ^ 2 * N ^ (-a)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (box.card : ℝ) * (10 * (M : ℝ) ^ 2 * N ^ (-a)) := by
        gcongr
        exact Finset.filter_subset _ _
    _ ≤ (3 * N ^ b) ^ (2 * r * s) * (10 * (M : ℝ) ^ 2 * N ^ (-a)) := by
        rw [← hk]; gcongr

end GelfondSarnak.PisotNumeration
