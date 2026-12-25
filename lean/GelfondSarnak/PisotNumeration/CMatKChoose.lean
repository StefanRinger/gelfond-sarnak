import GelfondSarnak.PisotNumeration.CMatKMeas
import GelfondSarnak.PisotNumeration.CCubeLOff
import GelfondSarnak.PisotNumeration.CTorWindowAux

/-!
# Choice of the chart boxes and the good offsets (`c:matrix-cube`)

Paper, Appendix `pisot.tex`, proof of Theorem `c:matrix-cube`:

* `cmatK_locOK_len`: the band length may be enlarged (to separate the trials).
* `cmatK_haar_dir`: a direction `υ` with `ξ + nυ` (`1 ≤ n ≤ J`) in a set of large measure
  (multiplication by `n` preserves the Haar measure).
* `cmatK_margin`: the box radius `r₀` with the margin of all robust families.
* `cmatK_good_card`, `cmatK_bad_mass`: good offsets for all translates `ξ + nυ`, `n ≤ J`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {ne : ℕ}

omit [Fact (IsIntegral ℤ β)] in
/-- The band length may be enlarged. -/
theorem cmatK_locOK_len {L : CMatKLoc ne} (hL : CMatKLocOK β L) {len' : ℕ}
    (hlen : L.len ≤ len') : CMatKLocOK β { L with len := len' } := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hL
  refine ⟨⟨h1, h2, fun s => (h3 s).trans hlen, h4, h5⟩, h6, h7, h8, h9, h10, fun e => ?_, h12,
    h13.trans hlen, h14⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h11 e
  exact ⟨g1, g2, g3, g4, g5, g6, g7.trans hlen⟩

theorem cmatK_nsmul_mp {n : ℕ} (hn : n ≠ 0) (t : CTorV β) :
    MeasurePreserving (fun u : CTorV β => t + n • u) volume volume := by
  have h1 : MeasurePreserving (fun u : CTorV β => (n : ℤ) • u) volume volume :=
    Measure.measurePreserving_zsmul volume (by exact_mod_cast hn)
  have h2 := (measurePreserving_add_left (volume : Measure (CTorV β)) t).comp h1
  have e : ((fun x => t + x) ∘ fun u : CTorV β => (n : ℤ) • u) = fun u => t + n • u := by
    funext u; simp [natCast_zsmul]
  rwa [e] at h2

/-- Paper: c:matrix-cube (a direction with all translates in a set of large measure). -/
theorem cmatK_haar_dir {O : Set (CTorV β)} (hO : MeasurableSet O) {J : ℕ}
    (hJO : (J : ENNReal) * volume Oᶜ < 1) (ξ : Fin (dimP β) → ℝ) :
    ∃ υ : Fin (dimP β) → ℝ, ∀ n : ℕ, 1 ≤ n → n ≤ J → ctorProj (ξ + n • υ) ∈ O := by
  classical
  set S : Set (CTorV β) := ⋃ n ∈ Finset.Icc 1 J, (fun u => ctorProj ξ + n • u) ⁻¹' Oᶜ with hS
  have hvol : volume S < 1 := by
    refine (measure_biUnion_finset_le _ _).trans_lt ?_
    have : ∀ n ∈ Finset.Icc 1 J, volume ((fun u : CTorV β => ctorProj ξ + n • u) ⁻¹' Oᶜ) =
        volume Oᶜ := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
      exact (cmatK_nsmul_mp hn0 (ctorProj ξ)).measure_preimage hO.compl.nullMeasurableSet
    rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    exact hJO
  have hne : S ≠ Set.univ := by
    intro h
    rw [h, measure_univ] at hvol
    exact lt_irrefl _ hvol
  obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem S).1 hne
  obtain ⟨υ, rfl⟩ := ctorProj_surjective u
  refine ⟨υ, fun n hn1 hnJ => ?_⟩
  have hu' : ctorProj ξ + n • ctorProj υ ∉ Oᶜ := by
    intro h
    exact hu (Set.mem_biUnion (Finset.mem_Icc.2 ⟨hn1, hnJ⟩) h)
  have e : ctorProj (ξ + n • υ) = ctorProj ξ + n • ctorProj υ := by
    rw [ctorProj_add]
    congr 1
  rw [e]
  simpa using hu'

/-- Paper: c:matrix-cube (the box radius with the margins of the robust families). -/
theorem cmatK_margin (hP : IsPisot β) {κ : Type*} [Fintype κ] (hk : κ → ℕ) (σk : κ → ℝ)
    (hσ : ∀ k, 0 < σk k) (J : ℕ) {rr : ℝ} (hrr : 0 < rr) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ rr ∧ ∀ e : Fin (dimP β) → ℝ, (∀ i, |e i| < (J + 1) * r₀) →
      ∀ k i, |(Amul^[hk k] e) i| < σk k := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨CA, hCA, hCAb⟩ := ctorTor_Amul_iter_bound hP
  set D : κ → ℝ := fun k => dimP β * (CA * β ^ hk k) with hD
  have hD0 : ∀ k, 0 ≤ D k := fun k => by positivity
  obtain ⟨m, hm, hml⟩ := cmatK_fin_min Finset.univ
    (fun k => σk k / (2 * (J + 1) * (D k + 1)))
  have hml' : ∀ k, m ≤ σk k / (2 * (J + 1) * (D k + 1)) := fun k =>
    hml k (Finset.mem_univ k) (by have := hσ k; have := hD0 k; positivity)
  refine ⟨min rr m, lt_min hrr hm, min_le_left _ _, fun e he k i => ?_⟩
  have h1 : |(Amul^[hk k] e) i| ≤ D k * ((J + 1) * min rr m) := by
    simpa [hD, mul_assoc] using hCAb (hk k) e ((J + 1) * min rr m) (fun i => (he i).le) i
  have h2 : (J + 1 : ℝ) * min rr m ≤ (J + 1) * (σk k / (2 * (J + 1) * (D k + 1))) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hml' k)) (by positivity)
  have h3 : D k * ((J + 1) * (σk k / (2 * (J + 1) * (D k + 1)))) < σk k := by
    have hσk := hσ k
    have hDk := hD0 k
    rw [show D k * ((J + 1) * (σk k / (2 * (J + 1) * (D k + 1)))) =
      σk k * (D k / (2 * (D k + 1))) by field_simp]
    have : D k / (2 * (D k + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  calc |(Amul^[hk k] e) i| ≤ D k * ((J + 1) * min rr m) := h1
    _ ≤ D k * ((J + 1) * (σk k / (2 * (J + 1) * (D k + 1)))) :=
        mul_le_mul_of_nonneg_left h2 (hD0 k)
    _ < σk k := h3

open Classical in
/-- Paper: c:matrix-cube (good offsets for all translates: at least half of the centres). -/
theorem cmatK_good_card {r N J : ℕ} (hr : 1 ≤ r) (O : Set (CTorV β)) (τ : Fin (J + 1) → CTorV β)
    (sd : ℕ) (ed : Fin N → ℕ) (c : Fin r → CTorV β)
    (hgood : ∀ j : Fin r, j.val ≠ 0 → ∀ n,
      (ctorHits (ctorEndo (calgA β)) ed (fun _ => τ n) Oᶜ ((ctorA β)^[sd] (c j)) : ℝ) <
        1 / (2 * (r * (J + 1))) * N) :
    (N : ℝ) / 2 ≤ ((Finset.univ.filter fun v : Fin N =>
      ∀ j : Fin r, j.val ≠ 0 → ∀ n, (ctorA β)^[sd + ed v] (c j) + τ n ∈ O).card : ℝ) := by
  classical
  set P : Fin N → Prop := fun v =>
    ∀ j : Fin r, j.val ≠ 0 → ∀ n, (ctorA β)^[sd + ed v] (c j) + τ n ∈ O with hPd
  set R := (Finset.univ.filter fun j : Fin r => j.val ≠ 0) ×ˢ (Finset.univ : Finset (Fin (J + 1)))
    with hR
  set B : Fin r × Fin (J + 1) → Finset (Fin N) := fun p => Finset.univ.filter fun v =>
    (ctorEndo (calgA β))^[ed v] ((ctorA β)^[sd] (c p.1)) + τ p.2 ∈ Oᶜ with hB
  have hsub : (Finset.univ.filter fun v => ¬ P v) ⊆ R.biUnion B := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hPd] at hv
    push Not at hv
    obtain ⟨j, hj, n, hjn⟩ := hv
    simp only [Finset.mem_biUnion, hR, hB, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true]
    refine ⟨(j, n), hj, ?_⟩
    show (ctorEndo (calgA β))^[ed v] ((ctorA β)^[sd] (c j)) + τ n ∈ Oᶜ
    have : (ctorA β)^[sd + ed v] (c j) = (ctorEndo (calgA β))^[ed v] ((ctorA β)^[sd] (c j)) := by
      rw [Nat.add_comm, Function.iterate_add_apply]; rfl
    rw [← this]; exact hjn
  have hcardB : ∀ p ∈ R, ((B p).card : ℝ) < 1 / (2 * (r * (J + 1))) * N := by
    intro p hp
    have hp1 := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
    have := hgood p.1 hp1 p.2
    unfold ctorHits at this
    convert this using 3
    ext v
    simp [hB]
  have hRc : (R.card : ℝ) ≤ r * (J + 1) := by
    simp only [hR, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have : (Finset.univ.filter fun j : Fin r => j.val ≠ 0).card ≤ r :=
      (Finset.card_filter_le _ _).trans (by simp)
    push_cast
    gcongr
  have hbad : ((Finset.univ.filter fun v => ¬ P v).card : ℝ) ≤ N / 2 := by
    have h1 : ((Finset.univ.filter fun v => ¬ P v).card : ℝ) ≤ ∑ p ∈ R, ((B p).card : ℝ) := by
      have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast this
    have h2 : ∑ p ∈ R, ((B p).card : ℝ) ≤ R.card * (1 / (2 * (r * (J + 1))) * N) := by
      have := Finset.sum_le_sum fun p hp => (hcardB p hp).le
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have h3 : (R.card : ℝ) * (1 / (2 * (r * (J + 1))) * N) ≤ N / 2 := by
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      calc (R.card : ℝ) * (1 / (2 * (r * (J + 1))) * N) ≤
            (r * (J + 1)) * (1 / (2 * (r * (J + 1))) * N) :=
            mul_le_mul_of_nonneg_right hRc (by positivity)
        _ = N / 2 := by field_simp
    linarith
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ, Fintype.card_fin] at htot
  have htot' : ((Finset.univ.filter P).card : ℝ) + (Finset.univ.filter fun v => ¬ P v).card =
      N := by exact_mod_cast htot
  linarith

/-- Paper: c:matrix-cube (the mass of the bad offsets, for all translates). -/
theorem cmatK_bad_mass {r J : ℕ} (μ : Measure (Fin r → CTorV β)) (sd : ℕ)
    (S : Fin (J + 1) → Set (CTorV β)) (ν : Fin r → Measure (CTorV β)) {Cdom D Bν : ℝ}
    (hdom : ∀ j : Fin r, j.val ≠ 0 → ∀ n,
      μ {c | (ctorA β)^[sd] (c j) ∈ S n} ≤ ENNReal.ofReal Cdom * ν j (S n) + ENNReal.ofReal D)
    (hν : ∀ j : Fin r, j.val ≠ 0 → ∀ n, ν j (S n) ≤ ENNReal.ofReal Bν) :
    μ {c | ∃ j : Fin r, j.val ≠ 0 ∧ ∃ n, (ctorA β)^[sd] (c j) ∈ S n} ≤
      ENNReal.ofReal ((J + 1) * (r * (max Cdom 0 * max Bν 0 + max D 0))) := by
  classical
  have hsub : {c : Fin r → CTorV β | ∃ j : Fin r, j.val ≠ 0 ∧ ∃ n, (ctorA β)^[sd] (c j) ∈ S n} ⊆
      ⋃ n, {c | ∃ j : Fin r, j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ S n} := by
    rintro c ⟨j, hj, n, hn⟩
    exact Set.mem_iUnion.2 ⟨n, j, hj, hn⟩
  have h1 : ∀ n, μ {c | ∃ j : Fin r, j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ S n} ≤
      ENNReal.ofReal (r * (max Cdom 0 * max Bν 0 + max D 0)) := fun n =>
    ccubeL_bad_mass μ sd (S n) ν (fun j hj => hdom j hj n) (fun j hj => hν j hj n)
  calc _ ≤ μ (⋃ n, {c | ∃ j : Fin r, j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ S n}) := measure_mono hsub
    _ ≤ ∑ n, μ {c | ∃ j : Fin r, j.val ≠ 0 ∧ (ctorA β)^[sd] (c j) ∈ S n} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _n : Fin (J + 1), ENNReal.ofReal (r * (max Cdom 0 * max Bν 0 + max D 0)) :=
        Finset.sum_le_sum fun n _ => h1 n
    _ = ENNReal.ofReal ((J + 1) * (r * (max Cdom 0 * max Bν 0 + max D 0))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (J : ℝ) + 1)]
        congr 1
        rw [show ((J : ℝ) + 1) = ((J + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
end GelfondSarnak.PisotNumeration
