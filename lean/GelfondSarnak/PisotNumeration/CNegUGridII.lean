import GelfondSarnak.PisotNumeration.CNegTCell
import GelfondSarnak.PisotNumeration.CSmp4GridII
import GelfondSarnak.PisotNumeration.CSmp4AsymII

/-!
# Case (B) sampling: the negative grid cells in Type II

Paper, proof of Proposition `c:arithmetic-sampling`, case (B), Type II: the grid-bad points at
the negative upper coordinates are counted on average over the multiplier pairs, as the
positive ones (`csmp4GB`, `csmp4_E_count`): a product `w = m y` is bad (`cnegU4GBN`) if some
used negative coordinate `p_{−j}(R_j(w))`, `j = (H_- + k − 1)W`, `H_- + k ≤ J_-`, of some copy
`R_j(w) = R(w + j) + b_j` lies in a bad cell. On the window `w ∈ [MY, 4MY)` the bad `w` are
counted by the negative cell count applied to the one-group datum with multiplier one
(`cnegU4_E_countN`, from `cnegT_grid_neg`).

Also: the logarithmic conditions for the deep label on the scale `Λ = MY`
(`cnegU4_Jm_logsII`) and the summation of the pair errors (`cnegU4_sum_e`, `cnegU4_esum_le`).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot Finset MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- Some used negative upper coordinate of some copy `R_j(w) = R(w + j) + b_j` lies in a bad
cell. -/
def cnegU4GBN (sh : CSampLocalShape β) (a : ℕ → ℤ) (Bp : ℕ) (jj : Fin sh.nS → ℕ)
    (bsh : ℕ → ℕ) (ε N : ℝ) {R : ℕ} (hR : 0 < R)
    (cellBad : Set (Fin (dimP β) → Fin R)) (Jm : ℕ) (w : ℝ) : Prop :=
  ∃ j, ∃ k : Fin (cnegUpperCount sh ε N), cnegHm β ε N + (k : ℕ) ≤ Jm ∧
    csmp4GridIdx R hR (cnegPt β ((cnegHm β ε N + k - 1) * csampW β ε N)
      (csmp2PolyR sh.s a Bp (w + jj j) + bsh (jj j))) ∈ cellBad

theorem cnegU4_negBad_GBN {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (ε N : ℝ)
    {R : ℕ} (hR : 0 < R) (cellBad : Set (Fin (dimP β) → Fin R)) (Jm : ℕ) (y : ℤ)
    (h : cnegTNegBad pp ε N hR cellBad Jm y) :
    ∃ i, cnegU4GBN sh pp.a pp.Bp pp.jj pp.bsh ε N hR cellBad Jm ((pp.mm i : ℝ) * y) := by
  obtain ⟨i, j, k, hk, hin⟩ := h
  exact ⟨i, j, k, And.intro hk hin⟩

open Classical in
/-- The negative grid-bad points of a box of a pair are among the `y ∈ [Y, 2Y)` with
`m₁ y` or `m₂ y` bad. -/
theorem cnegU4_negBad_count {sh : CSampLocalShape β} (pp : CSmp2Poly sh) (ε N : ℝ)
    {R : ℕ} (hR : 0 < R) (cellBad : Set (Fin (dimP β) → Fin R)) (Jm m₁ m₂ : ℕ)
    (hm : ∀ i, pp.mm i = (m₁ : ℤ) ∨ pp.mm i = (m₂ : ℤ)) (Anat L Yn : ℕ) (J : Finset ℕ)
    (hJY : ∀ y ∈ J, Yn ≤ y ∧ y < 2 * Yn)
    (hsub : (Finset.range L).image (fun n : ℕ => ((Anat : ℤ) + n).toNat) ⊆ J) :
    (((Finset.range L).filter
      (fun n : ℕ => cnegTNegBad pp ε N hR cellBad Jm ((Anat : ℤ) + n))).card : ℝ) ≤
      (((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          cnegU4GBN sh pp.a pp.Bp pp.jj pp.bsh ε N hR cellBad Jm ((m₁ : ℝ) * y) ∨
          cnegU4GBN sh pp.a pp.Bp pp.jj pp.bsh ε N hR cellBad Jm ((m₂ : ℝ) * y))).card : ℝ) := by
  have htoNat : ∀ n : ℕ, ((Anat : ℤ) + n).toNat = Anat + n := fun n => by
    rw [show ((Anat : ℤ) + n) = ((Anat + n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hinj : Set.InjOn (fun n : ℕ => Anat + n)
      ((Finset.range L).filter
        (fun n : ℕ => cnegTNegBad pp ε N hR cellBad Jm ((Anat : ℤ) + n)) : Set ℕ) :=
    fun x _ y _ hxy => by simpa using hxy
  have hle : ((Finset.range L).filter
      (fun n : ℕ => cnegTNegBad pp ε N hR cellBad Jm ((Anat : ℤ) + n))).card ≤
      ((Finset.Ico Yn (2 * Yn)).filter (fun y : ℕ =>
          cnegU4GBN sh pp.a pp.Bp pp.jj pp.bsh ε N hR cellBad Jm ((m₁ : ℝ) * y) ∨
          cnegU4GBN sh pp.a pp.Bp pp.jj pp.bsh ε N hR cellBad Jm ((m₂ : ℝ) * y))).card := by
    refine Finset.card_le_card_of_injOn (fun n : ℕ => Anat + n) (fun n hn => ?_) hinj
    rw [Finset.mem_coe, Finset.mem_filter] at hn
    rw [Finset.mem_coe, Finset.mem_filter]
    obtain ⟨hnL, hbadn⟩ := hn
    have hmem : Anat + n ∈ J := by
      have := hsub (Finset.mem_image_of_mem (fun n : ℕ => ((Anat : ℤ) + n).toNat) hnL)
      rwa [htoNat] at this
    obtain ⟨hy1, hy2⟩ := hJY _ hmem
    refine ⟨Finset.mem_Ico.mpr ⟨hy1, hy2⟩, ?_⟩
    obtain ⟨i, hi⟩ := cnegU4_negBad_GBN pp ε N hR cellBad Jm _ hbadn
    have hcast : (((Anat : ℤ) + n : ℤ) : ℝ) = ((Anat + n : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at hi
    rcases hm i with h | h
    · left; rw [h, Int.cast_natCast] at hi; exact hi
    · right; rw [h, Int.cast_natCast] at hi; exact hi
  exact_mod_cast hle

/-- The one-group shape with the data of `sh`. -/
def cnegU4Sh1 (sh : CSampLocalShape β) : CSampLocalShape β :=
  { sh with ng := 1, ng_mem := Or.inl rfl, g₀ := 0, g₀_last := rfl }

/-- The one-group datum with multiplier one. -/
def cnegU4PP1 (sh : CSampLocalShape β) (a : ℕ → ℤ) (Bp : ℕ) (hBp : Bp ≠ 0)
    (ha : a sh.s ≠ 0) (jj : Fin sh.nS → ℕ) (bsh : ℕ → ℕ) : CSmp2Poly (cnegU4Sh1 sh) where
  a := a
  Bp := Bp
  Bp_pos := hBp
  lead_ne := ha
  jj := jj
  bsh := bsh
  mm := fun _ => 1
  mm_ne := fun _ => one_ne_zero
  Dst := 1
  Dst_pos := le_rfl

open Classical in
/-- Paper: c:arithmetic-sampling, case (B), Type II: the bad `w ∈ [MY, 4MY)` at the negative
coordinates, by the negative cell count on the window. -/
theorem cnegU4_E_countN (hP : IsPisot β) (hd : 2 ≤ dimP β) (sh : CSampLocalShape β)
    (a : ℕ → ℤ) (Bp : ℕ) (hBp : 0 < Bp) (has : 0 < a sh.s) (jj : Fin sh.nS → ℕ)
    (bsh : ℕ → ℕ) (ε N : ℝ) {R : ℕ} (hR0 : 0 < R) (hR16 : 16 ≤ R)
    (cellBad : Set (Fin (dimP β) → Fin R)) {Cw' cw : ℝ} (hCw' : 0 ≤ Cw')
    (hvol : volume (⋃ g ∈ cellBad, ctorCell R g) ≤
      ENNReal.ofReal (Cw' * csampQ β ε N ^ (-cw)))
    {η κ L₀ : ℝ}
    (hcell : ∀ (R : ℕ) (hR0 : 0 < R), 16 ≤ R →
      ∀ (cellBad : Set (Fin (dimP β) → Fin R)) (Vb : ℝ), 0 ≤ Vb →
      volume (⋃ g ∈ cellBad, ctorCell R g) ≤ ENNReal.ofReal Vb →
      ∀ (L : ℕ), L₀ ≤ L → ∀ (A₀ : ℤ) (V : Polynomial ℝ), V.natDegree ≤ sh.s →
      (∀ n : ℕ, ∃ m : ℤ, V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ) = m) → ∀ j : ℕ,
      (∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ R →
        (L : ℝ) ^ (η - sh.s) ≤ ‖cnegFreq β k j‖ * |V.coeff sh.s| ∧
        ‖cnegFreq β k j‖ * |V.coeff sh.s| ≤ (L : ℝ) ^ (-η)) →
      (((Finset.range L).filter (fun n : ℕ => csmp4GridIdx R hR0
          (cnegPt β j (V.eval ((A₀ + (n : ℤ) : ℤ) : ℝ))) ∈ cellBad)).card : ℝ) ≤
        64 ^ dimP β * Vb * (L + (R : ℝ) ^ dimP β * (L : ℝ) ^ (1 - κ)))
    (hdiv : ∀ x : ℤ, (Bp : ℤ) ∣ ∑ l ∈ Finset.range (sh.s + 1), a l * x ^ l)
    (Jm M Y : ℕ) (hL₀ : L₀ ≤ ((3 * M * Y : ℕ) : ℝ)) {flo : ℝ}
    (hfreq : ∀ jj' : ℕ, (cnegHm β ε N - 1) * csampW β ε N ≤ jj' →
      jj' ≤ (Jm - 1) * csampW β ε N → ∀ k : Fin (dimP β) → ℤ, k ≠ 0 → (‖k‖ : ℝ) ≤ R →
        flo ≤ ‖cnegFreq β k jj'‖)
    (hup : (R : ℝ) * cnegSDualM β * csampRho β ^ ((cnegHm β ε N - 1) * csampW β ε N) *
      ((a sh.s : ℝ) / Bp) ≤ ((3 * M * Y : ℕ) : ℝ) ^ (-η))
    (hlow : ((3 * M * Y : ℕ) : ℝ) ^ (η - sh.s) ≤ flo * ((a sh.s : ℝ) / Bp)) :
    (((Finset.range (3 * M * Y)).filter (fun n : ℕ =>
        cnegU4GBN sh a Bp jj bsh ε N hR0 cellBad Jm ((M * Y + n : ℕ) : ℝ))).card : ℝ) ≤
      sh.nS * cnegUpperCount sh ε N * (64 ^ dimP β * (Cw' * csampQ β ε N ^ (-cw)) *
        (((3 * M * Y : ℕ) : ℝ) + (R : ℝ) ^ dimP β * ((3 * M * Y : ℕ) : ℝ) ^ (1 - κ))) := by
  have hBp0 : (0 : ℝ) < Bp := by exact_mod_cast hBp
  have has' : (0 : ℝ) < a sh.s := by exact_mod_cast has
  set pp1 := cnegU4PP1 sh a Bp hBp.ne' has.ne' jj bsh with hpp1
  have hlead : ∀ i, |(pp1.a (cnegU4Sh1 sh).s : ℝ) / pp1.Bp * (pp1.mm i : ℝ) ^ (cnegU4Sh1 sh).s|
      = (a sh.s : ℝ) / Bp := by
    intro i
    show |(a sh.s : ℝ) / Bp * (((1 : ℤ) : ℝ)) ^ sh.s| = _
    rw [Int.cast_one, one_pow, mul_one, abs_of_pos (div_pos has' hBp0)]
  have h := cnegT_grid_neg hP hd pp1 hR0 hR16 cellBad hCw' hvol hcell hdiv Jm
    ((M * Y : ℕ) : ℤ) (3 * M * Y) (3 * M * Y) le_rfl hL₀ hfreq
    (fun i => by rw [hlead i]; exact hup) (fun i => by rw [hlead i]; exact hlow)
  have hV : ∀ (i : Fin (cnegU4Sh1 sh).ng) (j : Fin (cnegU4Sh1 sh).nS) (n : ℕ),
      csmp4V pp1 i j ((((M * Y : ℕ) : ℤ) + (n : ℤ) : ℤ) : ℝ) =
        csmp2PolyR sh.s a Bp (((M * Y + n : ℕ) : ℝ) + jj j) + bsh (jj j) := by
    intro i j n
    show csmp2PolyR sh.s a Bp ((((1 : ℤ) : ℤ) : ℝ) * ((((M * Y : ℕ) : ℤ) + (n : ℤ) : ℤ) : ℝ) +
      jj j) + bsh (jj j) = _
    push_cast; ring_nf
  have hfil : (Finset.range (3 * M * Y)).filter (fun n : ℕ =>
      cnegU4GBN sh a Bp jj bsh ε N hR0 cellBad Jm ((M * Y + n : ℕ) : ℝ)) =
      (Finset.range (3 * M * Y)).filter (fun n : ℕ =>
        cnegTNegBad pp1 ε N hR0 cellBad Jm (((M * Y : ℕ) : ℤ) + n)) := by
    refine Finset.filter_congr fun n _ => ?_
    constructor
    · rintro ⟨j, k, hk, hin⟩
      refine ⟨⟨0, by simp [cnegU4Sh1]⟩, j, k, hk, ?_⟩
      erw [hV]; exact hin
    · rintro ⟨i, j, k, hk, hin⟩
      refine ⟨j, k, hk, ?_⟩
      erw [hV] at hin; exact hin
  rw [hfil]
  refine h.trans (le_of_eq ?_)
  show ((1 : ℕ) : ℝ) * (sh.nS : ℝ) * ((cnegUpperCount sh ε N : ℕ) : ℝ) * _ = _
  rw [Nat.cast_one, one_mul]

omit [Fact (IsIntegral ℤ β)] in
/-- The two logarithmic conditions of `cnegU4_Jm` for `Z = Λ^s`, `T = Y^{1/4}`, `N = Y^ζ`,
`Y ≤ Λ ≤ Y^A`. -/
theorem cnegU4_Jm_logsII {Λ Y ζ ε Lν A : ℝ} {s : ℕ} (hs : 1 ≤ s) (hY1 : 1 ≤ Y)
    (hYΛ : Y ≤ Λ) (hΛA : Λ ≤ Y ^ A) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1 / 100)
    (hε1 : ε ≤ 1 / 100) (hLs : (s : ℝ) * A ≤ Lν * ζ) :
    (1 + 4 * ε) * Real.log (Y ^ ζ) ≤ Real.log (Λ ^ s / Y ^ (1 / 4 : ℝ)) ∧
      Real.log (Λ ^ s / Y ^ (1 / 4 : ℝ)) ≤ Lν * Real.log (Y ^ ζ) := by
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hΛ0 : 0 < Λ := lt_of_lt_of_le hY0 hYΛ
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have e1 : Real.log (Λ ^ s / Y ^ (1 / 4 : ℝ)) = s * Real.log Λ - 1 / 4 * Real.log Y := by
    rw [Real.log_div (pow_pos hΛ0 _).ne' (Real.rpow_pos_of_pos hY0 _).ne', Real.log_pow,
      Real.log_rpow hY0]
  have e2 : Real.log (Y ^ ζ) = ζ * Real.log Y := Real.log_rpow hY0 _
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlYΛ : Real.log Y ≤ Real.log Λ := Real.log_le_log hY0 hYΛ
  have hlΛA : Real.log Λ ≤ A * Real.log Y := by
    have := Real.log_le_log hΛ0 hΛA
    rwa [Real.log_rpow hY0] at this
  rw [e1, e2]
  constructor
  · have h1 : (1 + 4 * ε) * ζ ≤ 3 / 4 := by
      have : (1 + 4 * ε) * ζ ≤ 2 * (1 / 100) :=
        mul_le_mul (by linarith) hζ1 hζ0.le (by norm_num)
      linarith
    have h2 : (1 + 4 * ε) * ζ * Real.log Y ≤ 3 / 4 * Real.log Y :=
      mul_le_mul_of_nonneg_right h1 hlY
    have h3 : Real.log Λ ≤ s * Real.log Λ := le_mul_of_one_le_left (hlY.trans hlYΛ) hs1
    nlinarith
  · have h1 : (s : ℝ) * Real.log Λ ≤ s * (A * Real.log Y) :=
      mul_le_mul_of_nonneg_left hlΛA (by linarith)
    have h2 : (s : ℝ) * A * Real.log Y ≤ Lν * ζ * Real.log Y := mul_le_mul_of_nonneg_right hLs hlY
    nlinarith

/-- Summation of the pair errors with two grid-bad counts. -/
theorem cnegU4_sum_e (I : Finset ℕ) (a Y : ℝ) (g g' : ℕ → ℕ → ℝ) :
    (∑ m₁ ∈ I, ∑ m₂ ∈ I, (a + 2 * g m₁ m₂ / Y + 2 * g' m₁ m₂ / Y)) =
      (I.card : ℝ) ^ 2 * a + 2 * (∑ m₁ ∈ I, ∑ m₂ ∈ I, g m₁ m₂) / Y +
        2 * (∑ m₁ ∈ I, ∑ m₂ ∈ I, g' m₁ m₂) / Y := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum,
    Finset.sum_div]
  ring

theorem cnegU4_esum_le {M Y a S2 S2' G G' K2 K2' cerr ea eb eb' : ℝ} (hY1 : 1 ≤ Y)
    (ha : 0 ≤ a) (hS2 : S2 ≤ 2 * M * G) (hS2' : S2' ≤ 2 * M * G')
    (hT : 2 * (2 * M * G) / Y ≤ 12 * M ^ 2 * K2 * (Y ^ (-ea) + Y ^ (-eb)))
    (hT' : 2 * (2 * M * G') / Y ≤ 12 * M ^ 2 * K2' * (Y ^ (-ea) + Y ^ (-eb')))
    (hK2 : 0 ≤ K2) (hK2' : 0 ≤ K2') (hea : cerr ≤ ea) (heb : cerr ≤ eb) (heb' : cerr ≤ eb') :
    M ^ 2 * (a * Y ^ (-cerr)) + 2 * S2 / Y + 2 * S2' / Y ≤
      (a + 24 * K2 + 24 * K2' + 6) * M ^ 2 * Y ^ (-cerr) := by
  have h1 := csmp4_esum_le hY1 ha hS2 hT hK2 hea heb
  have h2 := csmp4_esum_le (a := 0) hY1 le_rfl hS2' hT' hK2' hea heb'
  have hY0 : 0 < Y := by linarith
  have hYc : 0 ≤ Y ^ (-cerr) := Real.rpow_nonneg hY0.le _
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have h3 : 0 ≤ M ^ 2 * Y ^ (-cerr) := mul_nonneg hM2 hYc
  simp only [zero_mul, mul_zero, zero_add] at h2
  linarith

end GelfondSarnak.PisotNumeration
