import GelfondSarnak.PisotNumeration.CTorWindowAux
import GelfondSarnak.PisotNumeration.CTorMarker
import GelfondSarnak.PisotNumeration.CTorTrialsMain

/-!
# Window reading with exceptional set `O(Q^{−c})` (Paper, Lemma `c:window-reading`)

"Outside a set of Haar measure `O(Q^{−c})`, every coding of every point of a grid cell of side
`Q^{−10}` has the same window `W, …, 2W−1`."

Proof (the paper): `L ≍ W` marker trials at depths `m_j = jG' ≤ W/2` (separated by the gap of
`c:separated-trials`); outside mass `O(Q^{−c})` at least one trial hits the inner box
`π(box(a, ε/2))` (positive-proportion count of `c:separated-trials` for Haar measure). At a hit,
`c:marker` forces the lift and the remainder `r = −phys(A^{J₀} y + c₀)` for every coding of every
`Q^{−10}`-perturbation; this remainder moves by `≤ β^{J₀+m}·|phys Δ|`, so the next `2W − m − J₀`
greedy digits are fixed unless `r` lies in the boundary strips of width `τ = O(Q^{−8})`, a set of
measure `O(Q^{−8})` per trial (`CTorLegal.lean`, `CTorLift.lean`).

* `ctor_window_a`: the perturbation form;
* `ctor_window_b`: the grid form;
* `ctor_window_c`: the last digit (`u`-version);
* `ctor_window`: `CTorWindowStatement β`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem ctorTor_fourierSmall_volume (Q η : ℝ) (hQ : 0 ≤ Q) :
    CTorFourierSmall (volume : Measure (CTorV β)) Q η := fun k hk _ => by
  rw [ctorTor_integral_mFourier, if_neg hk, norm_zero]
  exact Real.rpow_nonneg hQ _

/-- Paper: c:window-reading, perturbation form: outside a set `E` of measure `O(Q^{−c})`,
`Q = β^W`, all codings of depth `2W` of all points `q'` within `C'·Q^{−10}` of `q` have the same
window `e_{W}, …, e_{2W−1}` (the word read after the first `W` digits). -/
theorem ctor_window_a (hW : WeakFiniteness) (hP : IsPisot β) :
    ∀ C' : ℝ, 0 ≤ C' → ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
      ∃ E : Set (CTorV β), volume E ≤ ENNReal.ofReal (C * ((β : ℝ) ^ W) ^ (-c)) ∧
        ∀ q ∉ E, ∃ w : List ℕ, ∀ q' : CTorV β,
          (∀ i, dist (q' i) (q i) ≤ C' * ((β : ℝ) ^ W) ^ (-10 : ℝ)) →
          ∀ κ : CTorCoding β q' (2 * W), κ.word.drop W = w := by
  classical
  intro C' hC'
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨J₀, a, ε, δ, c₀, -, hε0, hε14, hδ, hUo, -, -, hUpos, hmark⟩ := ctor_marker hW hP
  have hmark' : ∀ y ∈ ctorBox a ε,
      (0 < -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) ∧
        ∀ c ∈ caps β, 2 * -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) < c) ∧
      ∀ n : ℕ, J₀ ≤ n → ∀ κ : CTorCoding β (ctorProj y) n,
        κ.liftAt J₀ = Amul^[J₀] y + fun k => (c₀ k : ℝ) := fun y hy =>
    ⟨⟨hδ.trans (hmark y hy).1.1, (hmark y hy).1.2⟩, (hmark y hy).2⟩
  obtain ⟨cmin, hcmin0, hcmin⟩ := exists_cmin hP
  obtain ⟨CA, hCA, hCAb⟩ := ctorTor_Amul_iter_bound hP
  set U : Set (CTorV β) := ctorProj '' ctorBox a (ε / 2) with hU
  obtain ⟨δ₁, hδ₁, G, hG⟩ := ctorTor_trials_positive_gen hβ (calgA β) (ctorTor_domHyp_V hP)
    (ctorTor_growthHyp_V hP) U hUo hUpos (η := 1) (κ := 1 / 2) (by norm_num) (by norm_num)
  set G' := G + 1 with hG'
  have hG'0 : (0 : ℝ) < G' := by positivity
  obtain ⟨c₁, C₁, hc₁, W₁, hW₁⟩ := hG (1 / (4 * G')) (by positivity)
  set B : ℝ := ∑ k : Fin (dimP β), β ^ (k : ℕ) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => (pow_pos hβ0 _).le
  obtain ⟨W₂, hW₂⟩ := ctorTor_lin_le_exp (Real.log_pos hβ) 1 0
  obtain ⟨W₃, hW₃⟩ := pow_unbounded_of_one_lt (2 * (dimP β * CA * C') / ε) hβ
  refine ⟨min c₁ 7, C₁ + 4 * B * C' / cmin, lt_min hc₁ (by norm_num),
    max (max W₁ W₂) (max W₃ (2 * J₀ + 4 * G')), fun W hWW => ?_⟩
  have hWW₁ : W₁ ≤ W := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hWW)
  have hWW₂ : W₂ ≤ W := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hWW)
  have hWW₃ : W₃ ≤ W := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hWW)
  have hWW₄ : 2 * J₀ + 4 * G' ≤ W := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hWW)
  -- the scale
  set Q : ℝ := β ^ W with hQ
  have hQ0 : 0 < Q := pow_pos hβ0 _
  have hQ1 : 1 ≤ Q := one_le_pow₀ hβ.le
  have hWQ : (W : ℝ) ≤ Q := by
    have h := hW₂ W hWW₂
    rw [one_mul, add_zero, Real.exp_mul, Real.exp_log hβ0, Real.rpow_natCast] at h
    exact h
  have hQ3 : 2 * (dimP β * CA * C') / ε < Q :=
    lt_of_lt_of_le hW₃ (pow_le_pow_right₀ hβ.le hWW₃)
  -- the trials
  set L : ℕ := W / (2 * G') with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Nat.le_div_iff_mul_le (by omega)]; omega
  set e : Fin L → ℕ := fun j => (j : ℕ) * G' with he
  have hgap : ∀ i j : Fin L, i < j → e i + G ≤ e j := by
    intro i j hij
    have : (i : ℕ) + 1 ≤ j := hij
    have := Nat.mul_le_mul_right G' this
    simp only [he]
    rw [add_mul, one_mul] at this
    omega
  have he2 : ∀ j : Fin L, 2 * e j ≤ W := by
    intro j
    have h1 : (j : ℕ) < W / (2 * G') := j.2
    simp only [he]
    calc 2 * ((j : ℕ) * G') = (j : ℕ) * (2 * G') := by ring
      _ ≤ (W / (2 * G')) * (2 * G') := Nat.mul_le_mul_right _ h1.le
      _ ≤ W := Nat.div_mul_le_self _ _
  have heκ : ∀ j : Fin L, (e j : ℝ) ≤ 1 / 2 * W := by
    intro j
    have : ((2 * e j : ℕ) : ℝ) ≤ W := by exact_mod_cast he2 j
    push_cast at this
    linarith
  have hlam : 1 / (4 * (G' : ℝ)) * W ≤ L := by
    have hdm := Nat.div_add_mod W (2 * G')
    have hmod := Nat.mod_lt W (show 2 * G' > 0 by omega)
    have hGL := Nat.mul_le_mul_left G' hL1
    have h2 : W ≤ 4 * G' * L := by rw [hL]; nlinarith
    have h3 : (W : ℝ) ≤ 4 * G' * L := by exact_mod_cast h2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hNM := hW₁ W hWW₁ volume inferInstance (ctorTor_fourierSmall_volume _ _ hQ0.le) L e hgap
    heκ hlam (fun _ => 0)
  have hC₁ : 0 ≤ C₁ := by
    have h0 := (measureReal_nonneg (μ := (volume : Measure (CTorV β)))
      (s := {x | (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) U x : ℝ) < δ₁ * L})).trans hNM
    have hp : 0 < ((β : ℝ) ^ W) ^ (-c₁) := Real.rpow_pos_of_pos hQ0 _
    by_contra hneg
    push Not at hneg
    nlinarith
  -- the perturbation size and the strip width
  set s : ℝ := C' * Q ^ (-10 : ℝ) with hs
  have hs0 : 0 ≤ s := mul_nonneg hC' (Real.rpow_nonneg hQ0.le _)
  set τ : ℝ := β ^ (2 * W) * (s * B) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  set b : Fin (dimP β) → ℝ := fun i => a i - 1 / 2 with hb
  set S : Fin L → Set (Fin (dimP β) → ℝ) := fun j =>
    {y | (∀ i, |y i - a i| < ε / 2) ∧ phys β y ∈
      {t | -β ^ J₀ * t + -phys β (fun k => (c₀ k : ℝ)) ∈ ctorBadR β (2 * W - e j - J₀) τ}}
    with hS
  set Bad : Fin L → Set (CTorV β) := fun j => (ctorA β)^[e j] ⁻¹' (ctorLift b ⁻¹' S j) with hBad
  set NM : Set (CTorV β) :=
    {x | (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) U x : ℝ) < δ₁ * L} with hNMdef
  refine ⟨NM ∪ ⋃ j, Bad j, ?_, ?_⟩
  · -- the measure bound
    have hbadj : ∀ j, volume (Bad j) ≤ ENNReal.ofReal (4 * τ / cmin) := by
      intro j
      have hmp : MeasurePreserving ((ctorA β)^[e j]) volume volume := by
        unfold ctorA
        exact ctorTor_endo_iterate_measurePreserving _ (ctorTor_calgA_det_ne_zero hP) _
      calc volume (Bad j) ≤ volume (ctorLift b ⁻¹' S j) := ctorTor_mp_preimage_le hmp _
        _ ≤ volume (S j) := ctorTor_volume_lift_preimage b _
        _ ≤ volume {t : ℝ | -β ^ J₀ * t + -phys β (fun k => (c₀ k : ℝ)) ∈
              ctorBadR β (2 * W - e j - J₀) τ} := ctorTor_volume_phys_le a (by linarith) _
        _ ≤ volume (ctorBadR β (2 * W - e j - J₀) τ) := by
            refine ctorTor_volume_affine_le ?_ _ _
            rw [abs_neg, abs_of_pos (pow_pos hβ0 _)]
            exact one_le_pow₀ hβ.le
        _ ≤ ENNReal.ofReal (4 * τ / cmin) := ctorTor_badR_volume hβ hcmin0 hcmin _ hτ0
    have hNMv : volume NM ≤ ENNReal.ofReal (C₁ * Q ^ (-c₁)) := by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hNM
    have hsum : volume (⋃ j, Bad j) ≤ ENNReal.ofReal (L * (4 * τ / cmin)) := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hbadj j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hτQ : (L : ℝ) * (4 * τ / cmin) ≤ 4 * B * C' / cmin * Q ^ (-7 : ℝ) := by
      have hLQ : (L : ℝ) ≤ Q := by
        have : (L : ℝ) ≤ W := by exact_mod_cast Nat.div_le_self _ _
        linarith
      have hpow : Q * β ^ (2 * W) * Q ^ (-10 : ℝ) = Q ^ (-7 : ℝ) := by
        rw [pow_mul', ← hQ, ← pow_succ', ← Real.rpow_natCast, ← Real.rpow_add hQ0]
        norm_num
      calc (L : ℝ) * (4 * τ / cmin) ≤ Q * (4 * τ / cmin) := by gcongr
        _ = 4 * B * C' / cmin * (Q * β ^ (2 * W) * Q ^ (-10 : ℝ)) := by
            rw [hτ, hs]; field_simp
        _ = 4 * B * C' / cmin * Q ^ (-7 : ℝ) := by rw [hpow]
    have hc7 : Q ^ (-7 : ℝ) ≤ Q ^ (-min c₁ 7) := ctorTor_rpow_anti hβ W (min_le_right _ _)
    have hcc : Q ^ (-c₁) ≤ Q ^ (-min c₁ 7) := ctorTor_rpow_anti hβ W (min_le_left _ _)
    calc volume (NM ∪ ⋃ j, Bad j) ≤ volume NM + volume (⋃ j, Bad j) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (C₁ * Q ^ (-c₁)) + ENNReal.ofReal (L * (4 * τ / cmin)) :=
          add_le_add hNMv hsum
      _ = ENNReal.ofReal (C₁ * Q ^ (-c₁) + L * (4 * τ / cmin)) :=
          (ENNReal.ofReal_add (mul_nonneg hC₁ (Real.rpow_nonneg hQ0.le _)) (by positivity)).symm
      _ ≤ ENNReal.ofReal ((C₁ + 4 * B * C' / cmin) * Q ^ (-min c₁ 7)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : 0 ≤ 4 * B * C' / cmin := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hcc hC₁, mul_le_mul_of_nonneg_left hc7 h4]
  · -- reading the window
    intro q hq
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hq
    obtain ⟨hq1, hq2⟩ := hq
    have hhits : (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) U q) ≠ 0 := by
      intro h0
      apply hq1
      show (ctorHits (ctorEndo (calgA β)) e (fun _ => 0) U q : ℝ) < δ₁ * L
      rw [h0, Nat.cast_zero]
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      positivity
    unfold ctorHits at hhits
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hhits)
    rw [Finset.mem_filter, add_zero] at hj
    obtain ⟨y, hy, hyq⟩ := hj.2
    have hqy : (ctorA β)^[e j] q = ctorProj y := hyq.symm
    set n := 2 * W - e j - J₀ with hn
    refine ⟨((List.range n).map (dg β (-phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ))))).drop
      (W - e j - J₀), fun q' hq' κ => ?_⟩
    obtain ⟨Δ, hΔs, hq'Δ⟩ := ctorTor_exists_small_disp hq'
    have hejJ : e j + J₀ ≤ W := by have := he2 j; omega
    have hΔ : ∀ i, |(Amul^[e j] Δ) i| < ε / 2 := by
      intro i
      have h1 := hCAb (e j) Δ s hΔs i
      have hpe : β ^ (e j) ≤ Q := pow_le_pow_right₀ hβ.le (by omega)
      have h10 : Q ^ (-10 : ℝ) ≤ Q ^ (-2 : ℝ) := ctorTor_rpow_anti hβ W (by norm_num)
      have h2 : Q ^ (-2 : ℝ) = (Q ^ 2)⁻¹ := by
        rw [Real.rpow_neg hQ0.le]; norm_cast
      have hd : (0 : ℝ) ≤ dimP β * CA := by positivity
      have h3 : (dimP β : ℝ) * (CA * β ^ (e j)) * s ≤ dimP β * CA * C' / Q := by
        calc (dimP β : ℝ) * (CA * β ^ (e j)) * s = dimP β * CA * C' * (β ^ (e j) * Q ^ (-10 : ℝ)) := by
              rw [hs]; ring
          _ ≤ dimP β * CA * C' * (Q * (Q ^ 2)⁻¹) := by
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hd hC')
              exact mul_le_mul hpe (by rw [← h2]; exact h10) (Real.rpow_nonneg hQ0.le _) hQ0.le
          _ = dimP β * CA * C' / Q := by field_simp
      have h4 : dimP β * CA * C' / Q < ε / 2 := by
        rw [div_lt_iff₀ hQ0]
        rw [div_lt_iff₀ hε0] at hQ3
        linarith
      linarith
    have hτj : β ^ n * (β ^ (J₀ + e j) * |phys β Δ|) ≤ τ := by
      have hp := abs_phys_le hβ0 hΔs
      rw [← hB] at hp
      rw [← mul_assoc, ← pow_add, show n + (J₀ + e j) = 2 * W by omega, hτ]
      gcongr
    have hbad : -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) ∉ ctorBadR β n τ := by
      intro hmem
      apply hq2 j
      show ctorLift b ((ctorA β)^[e j] q) ∈ S j
      have hyI : ∀ i, y i ∈ Set.Ioc (b i) (b i + 1) := by
        intro i
        have := abs_lt.1 (hy i)
        simp only [hb, Set.mem_Ioc]
        constructor <;> linarith
      rw [hqy, ctorTor_lift_proj b hyI]
      refine ⟨hy, ?_⟩
      show -β ^ J₀ * phys β y + -phys β (fun k => (c₀ k : ℝ)) ∈ ctorBadR β n τ
      rwa [← ctorTor_forced_rem]
    exact ctorTor_trial_reads hP hmark' hejJ hy hqy hq'Δ hΔ hτj hbad κ

/-- Paper: c:window-reading, `u`-version: outside mass `O((β^u)^{−c})` all codings of depth
`2u` of all `C'·(β^u)^{−10}`-perturbations have the same last digit. -/
theorem ctor_window_c (hW : WeakFiniteness) (hP : IsPisot β) :
    ∀ C' : ℝ, 0 ≤ C' → ∃ c C : ℝ, 0 < c ∧ ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u →
      ∃ E : Set (CTorV β), volume E ≤ ENNReal.ofReal (C * ((β : ℝ) ^ u) ^ (-c)) ∧
        ∀ q ∉ E, ∀ q' : CTorV β,
          (∀ i, dist (q' i) (q i) ≤ C' * ((β : ℝ) ^ u) ^ (-10 : ℝ)) →
          ∀ (κ : CTorCoding β q (2 * u)) (κ' : CTorCoding β q' (2 * u)),
            κ.word.getLast? = κ'.word.getLast? := by
  intro C' hC'
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨c, C, hc, W₀, hW₀⟩ := ctor_window_a hW hP C' hC'
  refine ⟨c, C, hc, max W₀ 1, fun u hu => ?_⟩
  obtain ⟨E, hE, hread⟩ := hW₀ u (le_trans (le_max_left _ _) hu)
  refine ⟨E, hE, fun q hq q' hq' κ κ' => ?_⟩
  obtain ⟨w, hw⟩ := hread q hq
  have h1 := hw q (fun i => by
    rw [dist_self]
    exact mul_nonneg hC' (Real.rpow_nonneg (pow_pos hβ0 _).le _)) κ
  have h2 := hw q' hq' κ'
  have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hu
  have hl : ∀ l : List ℕ, l.length = 2 * u → l.getLast? = (l.drop u).getLast? := by
    intro l hl
    rw [List.getLast?_drop, if_neg (by omega)]
  rw [hl _ κ.length_word, hl _ κ'.length_word, h1, h2]

/-- Points of one grid cell are at circle distance `< 1/N` coordinatewise. -/
theorem ctorTor_cell_dist {ι : Type*} {N : ℕ} {g : ι → Fin N} {q q' : UnitAddTorus ι}
    (hq : q ∈ ctorCell N g) (hq' : q' ∈ ctorCell N g) (i : ι) : dist (q' i) (q i) ≤ 1 / N := by
  obtain ⟨y, hy, rfl⟩ := hq
  obtain ⟨y', hy', rfl⟩ := hq'
  simp only [ctorProj]
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  have h0 := round_le (y' i - y i) 0
  simp only [Int.cast_zero, sub_zero] at h0
  refine h0.trans ?_
  have h1 := hy i
  have h2 := hy' i
  rw [abs_le]
  have hN : ((g i : ℕ) + 1 : ℝ) / N - (g i : ℕ) / N = 1 / N := by ring
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Paper: c:window-reading, grid form: for the grid of side `1/N`, `N = ⌈Q^{10}⌉`, all codings
of depth `2W` of all points of a good cell have the same window; the bad cells have total measure
`O(Q^{−c})`. -/
theorem ctor_window_b (hW : WeakFiniteness) (hP : IsPisot β) :
    ∃ c C : ℝ, 0 < c ∧ ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W →
      ∃ (read : (Fin (dimP β) → Fin ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊) → List ℕ)
        (bad : Set (Fin (dimP β) → Fin ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊)),
        volume (⋃ g ∈ bad, ctorCell ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ g) ≤
            ENNReal.ofReal (C * ((β : ℝ) ^ W) ^ (-c)) ∧
          ∀ g ∉ bad, ∀ q ∈ ctorCell ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ g,
            ∀ κ : CTorCoding β q (2 * W), κ.word.drop W = read g := by
  classical
  have hβ0 : 0 < β := by linarith [hP.2.1]
  obtain ⟨c, C, hc, W₀, hW₀⟩ := ctor_window_a hW hP 1 zero_le_one
  refine ⟨c, C, hc, W₀, fun W hW => ?_⟩
  obtain ⟨E, hE, hread⟩ := hW₀ W hW
  choose! wf hwf using hread
  set N := ⌈((β : ℝ) ^ W) ^ (10 : ℝ)⌉₊ with hN
  set Q := (β : ℝ) ^ W with hQ
  have hQ0 : 0 < Q := pow_pos hβ0 _
  have hQ10 : 0 < Q ^ (10 : ℝ) := Real.rpow_pos_of_pos hQ0 _
  have hNQ : Q ^ (10 : ℝ) ≤ N := Nat.le_ceil _
  have hdist : (1 : ℝ) / N ≤ 1 * Q ^ (-10 : ℝ) := by
    rw [one_mul, Real.rpow_neg hQ0.le, one_div]
    exact inv_anti₀ hQ10 hNQ
  refine ⟨fun g => if h : ∃ q, q ∈ ctorCell N g ∧ q ∉ E then wf h.choose else [],
    {g | ctorCell N g ⊆ E}, ?_, ?_⟩
  · refine (measure_mono ?_).trans hE
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hx
    obtain ⟨g, hg, hx⟩ := hx
    exact hg hx
  · intro g hg q hq κ
    have h : ∃ q, q ∈ ctorCell N g ∧ q ∉ E := by
      simp only [Set.mem_setOf_eq, Set.not_subset] at hg
      exact hg
    simp only [dif_pos h]
    exact hwf _ h.choose_spec.2 q (fun i => (ctorTor_cell_dist h.choose_spec.1 hq i).trans hdist) κ

/-- Paper: c:window-reading, all three forms. -/
theorem ctor_window (hW : WeakFiniteness) (hP : IsPisot β) : CTorWindowStatement β :=
  ⟨ctor_window_a hW hP, ctor_window_b hW hP, ctor_window_c hW hP⟩

end GelfondSarnak.PisotNumeration
