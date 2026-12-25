import GelfondSarnak.PisotResidues.ReadPiece
import GelfondSarnak.PisotResidues.ResGenPiece

/-!
# The greedy lower digits are constant off `H^C` hyperplanes

Paper, proof of Proposition `c:pisot-resonance`: "The lower digits are read by greedy
iteration of the affine remainder with the specified half-open convention." On a box cell the
remainder `r_l(θ)` is affine in `θ`; it is bounded by a constant of the marker box. The `k`-th
greedy digit `⌊βT^k r⌋` is `⌊β^{k+1}r − ∑_{i<k} d_iβ^{k−i}⌋`, so the first `L` digits are
determined by the signs of `β^{k+1}r − ∑_{i<k} q_iβ^{k−i} − m` for the finitely many prefixes
`q` and integers `m` of a window of fixed size. Their number is `O(L·N^{L+1})`, polynomial in
`H = β^w` for `L ≤ R + 1 = O(w)`.

* `rd_fl_eq`: the threshold lemma for the digits;
* `rd_signs`: on the arrangement `rpFam ∪ rdFam`, equal signs give equal markers, first marker,
  high lift and lower digits;
* `rd_piecewise`: the counting statement on the common torus, for every cover modulus `D₀`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset

section Digits

variable (β : ℝ)

/-- The integer floors `⌊βT^j t⌋` of the greedy iteration. -/
def rdFl (t : ℝ) (j : ℕ) : ℤ := ⌊β * (betaMap β)^[j] t⌋

theorem rd_dg (t : ℝ) (j : ℕ) : dg β t j = (rdFl β t j).toNat := (Int.floor_toNat _).symm

theorem rd_iter (t : ℝ) (j : ℕ) :
    β * (betaMap β)^[j] t =
      β ^ (j + 1) * t - ∑ i ∈ range j, (rdFl β t i : ℝ) * β ^ (j - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : β * ∑ i ∈ range j, (rdFl β t i : ℝ) * β ^ (j - i) =
        ∑ i ∈ range j, (rdFl β t i : ℝ) * β ^ (j + 1 - i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [show j + 1 - i = (j - i) + 1 by have := mem_range.1 hi; omega, pow_succ]
      ring
    rw [Function.iterate_succ_apply']
    show β * (β * (betaMap β)^[j] t - (rdFl β t j : ℝ)) = _
    rw [mul_sub, ih, sum_range_succ, ← hs, show j + 1 - j = 1 by omega, pow_one]
    ring

theorem rd_fl_succ_mem (hβ : 0 < β) (t : ℝ) (j : ℕ) :
    0 ≤ rdFl β t (j + 1) ∧ rdFl β t (j + 1) ≤ (⌈β⌉₊ : ℤ) := by
  have h1 : (betaMap β)^[j + 1] t = Int.fract (β * (betaMap β)^[j] t) := by
    rw [Function.iterate_succ_apply', betaMap, Int.self_sub_floor]
  have h0 := Int.fract_nonneg (β * (betaMap β)^[j] t)
  have h2 := Int.fract_lt_one (β * (betaMap β)^[j] t)
  unfold rdFl
  rw [h1]
  constructor
  · exact Int.floor_nonneg.2 (mul_nonneg hβ.le h0)
  · have h3 : β * Int.fract (β * (betaMap β)^[j] t) ≤ (⌈β⌉₊ : ℝ) := by
      have := Nat.le_ceil β
      nlinarith
    have := (Int.floor_le (β * Int.fract (β * (betaMap β)^[j] t))).trans h3
    exact_mod_cast this

/-- The digit window `N = ⌈βM⌉ + ⌈β⌉ + 1` for remainders `|t| ≤ M`. -/
def rdN (M : ℝ) : ℕ := ⌈β * M⌉₊ + ⌈β⌉₊ + 1

theorem rd_fl_mem (hβ : 0 < β) {M t : ℝ} (ht : |t| ≤ M) (j : ℕ) :
    rdFl β t j ∈ Icc (-(rdN β M : ℤ)) (rdN β M) := by
  rw [mem_Icc]
  unfold rdN
  cases j with
  | zero =>
    have ht' := abs_le.1 ht
    have h1 : -(β * M) ≤ β * t := by nlinarith
    have h2 : β * t ≤ β * M := by nlinarith
    have h3 := Nat.le_ceil (β * M)
    have h4 : (0 : ℝ) ≤ (⌈β⌉₊ : ℝ) := Nat.cast_nonneg _
    have hf1 := Int.floor_le (β * t)
    have hf2 := Int.lt_floor_add_one (β * t)
    show -(((⌈β * M⌉₊ + ⌈β⌉₊ + 1 : ℕ) : ℤ)) ≤ ⌊β * t⌋ ∧ ⌊β * t⌋ ≤ ((⌈β * M⌉₊ + ⌈β⌉₊ + 1 : ℕ) : ℤ)
    constructor
    · have : ((-(((⌈β * M⌉₊ + ⌈β⌉₊ + 1 : ℕ) : ℤ)) : ℤ) : ℝ) ≤ (⌊β * t⌋ : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    · have : (⌊β * t⌋ : ℝ) ≤ ((((⌈β * M⌉₊ + ⌈β⌉₊ + 1 : ℕ) : ℤ)) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
  | succ j =>
    have := rd_fl_succ_mem β hβ t j
    constructor <;> push_cast <;> omega

/-- The threshold lemma: equal sides of all thresholds `β^{k+1}t − ∑_{i<k} q_iβ^{k−i} − m`
(prefixes `q` and integers `m` in the window) give equal digits `⌊βT^k t⌋`, `k < L`. -/
theorem rd_fl_eq {t t' : ℝ} (N L : ℕ) (hw : ∀ j, rdFl β t j ∈ Icc (-(N : ℤ)) N)
    (hs : ∀ k < L, ∀ q : Fin k → ℤ, q ∈ Fintype.piFinset (fun _ => Icc (-(N : ℤ)) N) →
      ∀ m ∈ Icc (-(N : ℤ)) (N + 1),
        (0 ≤ β ^ (k + 1) * t - (∑ i : Fin k, (q i : ℝ) * β ^ (k - (i : ℕ)) + m) ↔
          0 ≤ β ^ (k + 1) * t' - (∑ i : Fin k, (q i : ℝ) * β ^ (k - (i : ℕ)) + m))) :
    ∀ k < L, rdFl β t k = rdFl β t' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hpre : ∀ i ∈ range k, rdFl β t' i = rdFl β t i := fun i hi =>
      (ih i (mem_range.1 hi) (by have := mem_range.1 hi; omega)).symm
    set q : Fin k → ℤ := fun i => rdFl β t i with hq
    have hS : ∑ i : Fin k, (q i : ℝ) * β ^ (k - (i : ℕ)) =
        ∑ i ∈ range k, (rdFl β t i : ℝ) * β ^ (k - i) :=
      (Finset.sum_range (fun i => (rdFl β t i : ℝ) * β ^ (k - i))).symm
    have hS' : ∑ i ∈ range k, (rdFl β t' i : ℝ) * β ^ (k - i) =
        ∑ i ∈ range k, (rdFl β t i : ℝ) * β ^ (k - i) :=
      sum_congr rfl fun i hi => by rw [hpre i hi]
    have hx : β * (betaMap β)^[k] t =
        β ^ (k + 1) * t - ∑ i : Fin k, (q i : ℝ) * β ^ (k - (i : ℕ)) := by
      rw [rd_iter, hS]
    have hx' : β * (betaMap β)^[k] t' =
        β ^ (k + 1) * t' - ∑ i : Fin k, (q i : ℝ) * β ^ (k - (i : ℕ)) := by
      rw [rd_iter, hS', hS]
    have hqm : q ∈ Fintype.piFinset (fun _ => Icc (-(N : ℤ)) N) :=
      Fintype.mem_piFinset.2 fun i => hw i
    have hmw := mem_Icc.1 (hw k)
    have h1 := hs k hk q hqm (rdFl β t k) (mem_Icc.2 ⟨hmw.1, by omega⟩)
    have h2 := hs k hk q hqm (rdFl β t k + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    have hf1 : ((rdFl β t k : ℤ) : ℝ) ≤ β * (betaMap β)^[k] t := Int.floor_le _
    have hf2 : β * (betaMap β)^[k] t < (rdFl β t k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [hx] at hf1 hf2
    have e1 : ((rdFl β t k : ℤ) : ℝ) ≤ β * (betaMap β)^[k] t' := by
      rw [hx']
      have := h1.1 (by linarith)
      linarith
    have e2 : β * (betaMap β)^[k] t' < (rdFl β t k : ℝ) + 1 := by
      rw [hx']
      by_contra hc
      push Not at hc
      have := h2.2 (by push_cast; linarith)
      push_cast at this
      linarith
    show rdFl β t k = ⌊β * (betaMap β)^[k] t'⌋
    exact (Int.floor_eq_iff.2 ⟨e1, e2⟩).symm

end Digits

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

/-- The a-priori bound of the chart remainder. -/
def rdM (B : CTermBox β) (t₀ : ℝ) : ℝ :=
  β ^ B.J₀ * (∑ k, (|B.P k| + 1 / 2) * β ^ (k : ℕ) + |t₀|)

theorem rd_chartRem_le (hβ : 0 ≤ β) (D₀ : ℕ) (B : CTermBox β) (t₀ : ℝ)
    (y : Fin (dimP β) → ℝ) : |chartRem β D₀ B.P B.J₀ t₀ y| ≤ rdM B t₀ := by
  unfold chartRem phys rdM
  rw [abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hβ _)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ _)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hβ _)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hβ _)
  unfold boxVec
  show |(D₀ : ℝ) * y k - (round ((D₀ : ℝ) * y k - B.P k) : ℝ)| ≤ _
  have h := abs_sub_round ((D₀ : ℝ) * y k - B.P k)
  have e : (D₀ : ℝ) * y k - (round ((D₀ : ℝ) * y k - B.P k) : ℝ) =
      ((D₀ : ℝ) * y k - B.P k - round ((D₀ : ℝ) * y k - B.P k)) + B.P k := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

variable {ι : Type} [Fintype ι]

/-- The prefixes and integers of the digit thresholds at the depth `k`. -/
def rdThr (N k : ℕ) : Finset ((Fin k → ℤ) × ℤ) :=
  Fintype.piFinset (fun _ : Fin k => Icc (-(N : ℤ)) N) ×ˢ Icc (-(N : ℤ)) (N + 1)

/-- The digit threshold `β^{k+1}r_{l,e}(θ) − ∑_{i<k} q_iβ^{k−i} − m` as an affine function. -/
def rdPlane (D₀ : ℕ) (B : CTermBox β) (t₀ : ℝ) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w l : ℕ) (e : Fin (dimP β) → ℤ) (k : ℕ)
    (qm : (Fin k → ℤ) × ℤ) : (ι → ℝ) × ℝ :=
  (fun i => β ^ (k + 1) * rpRw D₀ B V s w l i,
    β ^ (k + 1) * rpRc D₀ B t₀ x0 s w l e -
      (∑ i : Fin k, (qm.1 i : ℝ) * β ^ (k - (i : ℕ)) + qm.2))

/-- The digit thresholds at all levels `l < L_max`, cells `e` and depths `k < L_max`. -/
def rdFam (D₀ : ℕ) (B : CTermBox β) (t₀ : ℝ) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w Lmax N : ℕ) : Finset ((ι → ℝ) × ℝ) :=
  (range Lmax).biUnion fun l => (rpFamE D₀ B x0 V s w l).biUnion fun e =>
    (range Lmax).biUnion fun k => (rdThr N k).image (rdPlane D₀ B t₀ x0 V s w l e k)

theorem rd_plane_aff (D₀ : ℕ) (B : CTermBox β) (t₀ : ℝ) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w l : ℕ) (e : Fin (dimP β) → ℤ) (k : ℕ)
    (qm : (Fin k → ℤ) × ℤ) (θ : ι → ℝ) :
    cTermAff (rdPlane D₀ B t₀ x0 V s w l e k qm) θ =
      β ^ (k + 1) * cTermAff (rpRw D₀ B V s w l, rpRc D₀ B t₀ x0 s w l e) θ -
        (∑ i : Fin k, (qm.1 i : ℝ) * β ^ (k - (i : ℕ)) + qm.2) := by
  unfold cTermAff rdPlane
  dsimp only
  rw [mul_add, mul_sum]
  simp only [mul_assoc]
  ring

omit [Fact (IsIntegral ℤ β)] in
theorem rd_thr_card (N k : ℕ) : ((rdThr N k).card : ℝ) = (2 * (N : ℝ) + 1) ^ k * (2 * N + 2) := by
  unfold rdThr
  rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc,
    Int.card_Icc]
  have e1 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  have e2 : ((N : ℤ) + 1 + 1 - -(N : ℤ)).toNat = 2 * N + 2 := by omega
  rw [e1, e2]
  push_cast
  ring

theorem rd_fam_card (D₀ : ℕ) (B : CTermBox β) (t₀ : ℝ) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w Lmax N : ℕ) (W : ℝ)
    (hW : ∀ l < Lmax, ∀ k, ∑ i, |rpBw D₀ B V s w l k i| ≤ W) :
    ((rdFam D₀ B t₀ x0 V s w Lmax N).card : ℝ) ≤
      Lmax * ((2 * W + 7) ^ dimP β *
        (Lmax * ((2 * (N : ℝ) + 1) ^ Lmax * (2 * N + 2)))) := by
  have h1 : (rdFam D₀ B t₀ x0 V s w Lmax N).card ≤
      ∑ l ∈ range Lmax, ∑ e ∈ rpFamE D₀ B x0 V s w l, ∑ k ∈ range Lmax, (rdThr N k).card := by
    unfold rdFam
    exact card_biUnion_le.trans (sum_le_sum fun l _ => card_biUnion_le.trans
      (sum_le_sum fun e _ => card_biUnion_le.trans (sum_le_sum fun k _ => card_image_le)))
  have h2 : ((rdFam D₀ B t₀ x0 V s w Lmax N).card : ℝ) ≤
      ∑ l ∈ range Lmax, ∑ e ∈ rpFamE D₀ B x0 V s w l, ∑ k ∈ range Lmax,
        ((rdThr N k).card : ℝ) := by exact_mod_cast h1
  have hN1 : (1 : ℝ) ≤ 2 * (N : ℝ) + 1 := by
    have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith
  calc _ ≤ _ := h2
    _ ≤ ∑ l ∈ range Lmax, ∑ _e ∈ rpFamE D₀ B x0 V s w l,
          ((Lmax : ℝ) * ((2 * (N : ℝ) + 1) ^ Lmax * (2 * N + 2))) := by
        refine sum_le_sum fun l _ => sum_le_sum fun e _ => ?_
        calc ∑ k ∈ range Lmax, ((rdThr N k).card : ℝ) ≤
              ∑ _k ∈ range Lmax, ((2 * (N : ℝ) + 1) ^ Lmax * (2 * N + 2)) := by
              refine sum_le_sum fun k hk => ?_
              rw [rd_thr_card]
              have : (2 * (N : ℝ) + 1) ^ k ≤ (2 * N + 1) ^ Lmax :=
                pow_le_pow_right₀ hN1 (mem_range.1 hk).le
              exact mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ l ∈ range Lmax, ((2 * W + 7) ^ dimP β *
          ((Lmax : ℝ) * ((2 * (N : ℝ) + 1) ^ Lmax * (2 * N + 2)))) := by
        refine sum_le_sum fun l hl => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (rp_famE_card D₀ B x0 V s w l W (hW l (mem_range.1 hl))) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Points with the same sign pattern on `rpFam ∪ rdFam` have the same markers, the same first
marker, the same high lift and the same greedy lower digits. -/
theorem rd_signs (D₀ : ℕ) (B : CTermBox β) (t₀ : ℝ) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w : ℕ) (hβ : 1 < β) {θ θ' : ι → ℝ}
    (hθ : θ ∈ cTermCube ι) (hθ' : θ' ∈ cTermCube ι)
    (hs : ∀ p ∈ rpFam D₀ B t₀ 1 x0 V s w (cTermR β s w + 1) ∪
        rdFam D₀ B t₀ x0 V s w (cTermR β s w + 1) (rdN β (rdM B t₀)),
      SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ')) :
    resMarkers β B D₀ s w (ctermXa x0 V θ) = resMarkers β B D₀ s w (ctermXa x0 V θ') ∧
      ((resMarkers β B D₀ s w (ctermXa x0 V θ)).Nonempty →
        resFirst β B D₀ s w (ctermXa x0 V θ) = resFirst β B D₀ s w (ctermXa x0 V θ') ∧
        resHigh β B t₀ D₀ s w (ctermXa x0 V θ) = resHigh β B t₀ D₀ s w (ctermXa x0 V θ') ∧
        ∀ j ≤ resFirst β B D₀ s w (ctermXa x0 V θ),
          dg β (resRem β B t₀ D₀ s w (ctermXa x0 V θ)) j =
            dg β (resRem β B t₀ D₀ s w (ctermXa x0 V θ')) j) := by
  have hs1 : ∀ p ∈ rpFam D₀ B t₀ 1 x0 V s w (cTermR β s w + 1),
      SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ') :=
    fun p hp => hs p (mem_union_left _ hp)
  have hmk := rp_resMarkers_signs D₀ B t₀ 1 x0 V s w hθ hθ' hs1
  refine ⟨hmk, fun hne => ?_⟩
  have hfirst : resFirst β B D₀ s w (ctermXa x0 V θ) = resFirst β B D₀ s w (ctermXa x0 V θ') := by
    unfold resFirst; rw [hmk]
  set l := resFirst β B D₀ s w (ctermXa x0 V θ) with hl
  obtain ⟨-, hlJ, -⟩ := rk_first_mem B D₀ s w _ hne
  rw [← hl] at hlJ
  have hlR : l < cTermR β s w + 1 := by omega
  obtain ⟨-, hbv⟩ := rp_box_signs D₀ B t₀ 1 x0 V s w _ hθ hθ' hs1 l hlR
  have hcp : resChartPt β B D₀ s w (ctermXa x0 V θ) = Amul^[rpNl B s w l] (ctermXa x0 V θ) := rfl
  have hcp' : resChartPt β B D₀ s w (ctermXa x0 V θ') =
      Amul^[rpNl B s w l] (ctermXa x0 V θ') := by
    unfold resChartPt rpNl; rw [← hfirst]
  set e := boxVec D₀ B.P (Amul^[rpNl B s w l] (ctermXa x0 V θ)) with he
  have he' : boxVec D₀ B.P (Amul^[rpNl B s w l] (ctermXa x0 V θ')) = e := hbv.symm
  have hrem : resRem β B t₀ D₀ s w (ctermXa x0 V θ) =
      cTermAff (rpRw D₀ B V s w l, rpRc D₀ B t₀ x0 s w l e) θ := by
    unfold resRem; rw [hcp, rp_chartRem_aff]
  have hrem' : resRem β B t₀ D₀ s w (ctermXa x0 V θ') =
      cTermAff (rpRw D₀ B V s w l, rpRc D₀ B t₀ x0 s w l e) θ' := by
    unfold resRem; rw [hcp', rp_chartRem_aff, he']
  have heE : e ∈ rpFamE D₀ B x0 V s w l := by
    rw [rpFamE, Fintype.mem_piFinset]
    intro k
    rw [he]
    unfold boxVec
    rw [rp_box_coord]
    exact cterm_round_mem_window _ _ hθ
  have hhigh : resHigh β B t₀ D₀ s w (ctermXa x0 V θ) =
      resHigh β B t₀ D₀ s w (ctermXa x0 V θ') := by
    unfold resHigh
    rw [hcp, hcp', ← he, he']
  refine ⟨hfirst, hhigh, fun j hj => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hM : |resRem β B t₀ D₀ s w (ctermXa x0 V θ)| ≤ rdM B t₀ :=
    rd_chartRem_le hβ0.le D₀ B t₀ _
  have hfl := rd_fl_eq β (t' := resRem β B t₀ D₀ s w (ctermXa x0 V θ')) (rdN β (rdM B t₀))
    (cTermR β s w + 1)
    (fun j => rd_fl_mem β hβ0 hM j) ?_ j (by omega)
  · rw [rd_dg, rd_dg, hfl]
  intro k hk q hq m hm
  have hp : rdPlane D₀ B t₀ x0 V s w l e k (q, m) ∈
      rdFam D₀ B t₀ x0 V s w (cTermR β s w + 1) (rdN β (rdM B t₀)) :=
    mem_biUnion.2 ⟨l, mem_range.2 hlR, mem_biUnion.2 ⟨e, heE, mem_biUnion.2 ⟨k, mem_range.2 hk,
      mem_image.2 ⟨(q, m), mem_product.2 ⟨hq, hm⟩, rfl⟩⟩⟩⟩
  have := cterm_sign_eq_nonneg (hs _ (mem_union_right _ hp))
  rw [rd_plane_aff, rd_plane_aff, ← hrem, ← hrem'] at this
  exact this

omit [Fact (IsIntegral ℤ β)] in
/-- The numeric bound of the digit arrangement. -/
theorem rd_card_num (hβ : 1 < β) (d A3 N : ℕ) {Γ K0 : ℝ} (hΓ : 1 ≤ Γ) (hK0 : 0 ≤ K0) :
    ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w →
      ((A3 * w + w + 1 : ℕ) : ℝ) * ((2 * (K0 * Γ ^ w) + 7) ^ d *
        (((A3 * w + w + 1 : ℕ) : ℝ) * ((2 * (N : ℝ) + 1) ^ (A3 * w + w + 1) * (2 * N + 2)))) ≤
        (β ^ w) ^ C := by
  set Λ : ℝ := (2 ^ (A3 + 2)) ^ 2 * Γ ^ d * (2 * (N : ℝ) + 1) ^ (A3 + 1) with hΛ
  set K : ℝ := (2 * K0 + 7) ^ d * ((2 * (N : ℝ) + 1) * (2 * N + 2)) with hK
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (1 : ℝ) ≤ 2 * (N : ℝ) + 1 := by linarith
  have hK1 : 1 ≤ K := by
    have h1 : 1 ≤ (2 * K0 + 7) ^ d := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ (2 * (N : ℝ) + 1) * (2 * N + 2) := by nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hΛ1 : 1 ≤ Λ := by
    have a1 : (1 : ℝ) ≤ (2 ^ (A3 + 2)) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have a2 : 1 ≤ Γ ^ d := one_le_pow₀ hΓ
    have a3 : 1 ≤ (2 * (N : ℝ) + 1) ^ (A3 + 1) := one_le_pow₀ hN1
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul a1 a2 (by norm_num) (by positivity)) a3 (by norm_num)
          (by positivity)
  obtain ⟨C, hC⟩ := cterm_geo_bound hβ hK1 hΛ1
  refine ⟨C, fun w hw => le_trans ?_ (hC w hw)⟩
  have hL : ((A3 * w + w + 1 : ℕ) : ℝ) ≤ (2 ^ (A3 + 2)) ^ w := by
    refine (cterm_le_two_pow _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hΓw : 1 ≤ Γ ^ w := one_le_pow₀ hΓ
  have hW1 : 2 * (K0 * Γ ^ w) + 7 ≤ (2 * K0 + 7) * Γ ^ w := by nlinarith
  have hE : (2 * (N : ℝ) + 1) ^ (A3 * w + w + 1) =
      (2 * (N : ℝ) + 1) * ((2 * (N : ℝ) + 1) ^ (A3 + 1)) ^ w := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    ring
  have hΛw : Λ ^ w = ((2 ^ (A3 + 2)) ^ w) ^ 2 * (Γ ^ w) ^ d *
      ((2 * (N : ℝ) + 1) ^ (A3 + 1)) ^ w := by
    have a1 : (((2 : ℝ) ^ (A3 + 2)) ^ 2) ^ w = (((2 : ℝ) ^ (A3 + 2)) ^ w) ^ 2 := by
      rw [← pow_mul ((2 : ℝ) ^ (A3 + 2)) 2 w, ← pow_mul ((2 : ℝ) ^ (A3 + 2)) w 2, mul_comm 2 w]
    have a2 : (Γ ^ d) ^ w = (Γ ^ w) ^ d := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hΛ, mul_pow, mul_pow, a1, a2]
  calc _ ≤ (2 ^ (A3 + 2)) ^ w * (((2 * K0 + 7) * Γ ^ w) ^ d *
        ((2 ^ (A3 + 2)) ^ w * ((2 * (N : ℝ) + 1) ^ (A3 * w + w + 1) * (2 * N + 2)))) := by
        gcongr
    _ = K * Λ ^ w := by
        rw [hΛw, hE, hK, mul_pow]
        ring

omit [Fact (IsIntegral ℤ β)] in
theorem rd_rpow_add (hβ : 1 < β) {w : ℕ} (hw : 1 ≤ w) (C₁ C₂ : ℝ) :
    (β ^ w) ^ C₁ + (β ^ w) ^ C₂ ≤ (β ^ w) ^ (max C₁ C₂ + Real.logb β 2) := by
  have hx : 1 ≤ β ^ w := one_le_pow₀ hβ.le
  have hx0 : 0 < β ^ w := by positivity
  have h1 : (β ^ w) ^ C₁ ≤ (β ^ w) ^ (max C₁ C₂) :=
    Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
  have h2 : (β ^ w) ^ C₂ ≤ (β ^ w) ^ (max C₁ C₂) :=
    Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)
  have h3 : (2 : ℝ) ≤ (β ^ w) ^ Real.logb β 2 := by
    have hl : 0 ≤ Real.logb β 2 := Real.logb_nonneg hβ (by norm_num)
    have e : β ^ Real.logb β 2 = 2 := Real.rpow_logb (by linarith) hβ.ne' (by norm_num)
    have hβw : β ≤ β ^ w := le_self_pow₀ hβ.le (by omega)
    calc (2 : ℝ) = β ^ Real.logb β 2 := e.symm
      _ ≤ (β ^ w) ^ Real.logb β 2 := Real.rpow_le_rpow (by linarith) hβw hl
  rw [Real.rpow_add hx0]
  have h4 : 0 ≤ (β ^ w) ^ (max C₁ C₂) := Real.rpow_nonneg hx0.le _
  nlinarith

/-- Paper: c:pisot-resonance (proof) with c:ray-tori. On the common torus, every function of
the markers, the first marker, the high lift and the greedy lower digits is constant off at
most `H^C` affine hyperplanes, `H = β^w`, uniformly in the class, the shifts, the denominator
and the coefficient vectors with bounded entries. -/
theorem rd_piecewise (hP : IsPisot β) (D₀ : ℕ) (B : CTermBox β) (t₀ : ℝ) (s : ℕ)
    (Csize Amax : ℝ) (hAmax : 0 ≤ Amax) :
    ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (a : Fin (dimP β) → ℤ)
      (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
      (∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * cTermR β s w)) →
      ∀ (A : Fin s → ℤ), (∀ l, |(A l : ℝ)| ≤ Amax) →
      ∀ (M' : ℕ) (vu vj : ℤ) (F : (Fin (dimP β) → ℝ) → ℂ),
        (∀ x x', resMarkers β B D₀ s w x = resMarkers β B D₀ s w x' →
          ((resMarkers β B D₀ s w x).Nonempty →
            resFirst β B D₀ s w x = resFirst β B D₀ s w x' ∧
            resHigh β B t₀ D₀ s w x = resHigh β B t₀ D₀ s w x' ∧
            ∀ j ≤ resFirst β B D₀ s w x,
              dg β (resRem β B t₀ D₀ s w x) j = dg β (resRem β B t₀ D₀ s w x') j) →
          F x = F x') →
        CTermPiecewise (fun t => F (cTermTorusPt a U M' vu vj A t)) ((β ^ w) ^ C) := by
  have hβ : 1 < β := hP.2.1
  have hd : 1 ≤ dimP β := by
    rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  obtain ⟨A₀, hA₀1, hA₀⟩ := Amul_iterate_abs_le (β := β)
  set K0 : ℝ := ((s * (dimP β - 1) : ℕ) : ℝ) * (D₀ * (|Csize| * Amax)) with hK0
  set G : ℝ := A₀ * β ^ 2 with hG
  have hG1 : 1 ≤ G := by
    rw [hG]; have : 1 ≤ β ^ 2 := one_le_pow₀ hβ.le; nlinarith
  have hβG : β ≤ G := by
    rw [hG]
    have h1 : β ≤ β ^ 2 := by nlinarith
    nlinarith
  set Γ : ℝ := G ^ (cTermA3 β s + 1) with hΓ
  have hΓ1 : 1 ≤ Γ := one_le_pow₀ hG1
  set K3 : ℝ := 1 * β ^ (B.J₀ + dimP β) * dimP β with hK3
  have hK00 : 0 ≤ K0 := by positivity
  have hK30 : 0 ≤ K3 := by positivity
  obtain ⟨C₁, hC₁⟩ := rp_card_bound hβ (dimP β) (cTermA3 β s) hd hΓ1 hK00 hK30
  set N := rdN β (rdM B t₀) with hN
  obtain ⟨C₂, hC₂⟩ := rd_card_num hβ (dimP β) (cTermA3 β s) N hΓ1 hK00
  refine ⟨max C₁ C₂ + Real.logb β 2, fun w hw a U hUb A hAb M' vu vj F hF => ?_⟩
  set x0 : Fin (dimP β) → ℝ := fun k => (a k : ℝ) * (vu : ℝ) / M' +
    (∑ p, (U k p : ℝ) * β ^ ((p : ℕ) + 1)) * (vj : ℝ) / M' with hx0
  set Vv : Fin (dimP β) → (Fin s × Fin (dimP β - 1)) → ℝ :=
    fun k lp => (U k lp.2 : ℝ) * (A lp.1 : ℝ) with hVv
  have hx : ∀ θ, cTermTorusPt a U M' vu vj A θ = ctermXa x0 Vv θ := fun θ => rfl
  simp only [hx]
  set R := cTermR β s w with hR
  set Vmax : ℝ := |Csize| * β ^ (2 * R) * Amax with hVmax
  have hVm0 : 0 ≤ Vmax := by positivity
  have hVb : ∀ k i, |Vv k i| ≤ Vmax := by
    intro k i
    rw [hVv, hVmax]
    simp only
    rw [abs_mul]
    have h1 : |(U k i.2 : ℝ)| ≤ |Csize| * β ^ (2 * R) :=
      (hUb k i.2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    exact mul_le_mul h1 (hAb i.1) (abs_nonneg _) (by positivity)
  set W : ℝ := (Fintype.card (Fin s × Fin (dimP β - 1)) : ℝ) * (D₀ * (A₀ ^ R * Vmax)) with hW
  have hWb : ∀ l k, ∑ i, |rpBw D₀ B Vv s w l k i| ≤ W := fun l k =>
    rp_bw_le D₀ B hA₀1 hA₀ Vv Vmax hVm0 hVb s w l k
  have hRw : R = (cTermA3 β s + 1) * w := rfl
  have e1 : Γ ^ w = A₀ ^ R * β ^ (2 * R) := by
    rw [hRw, hΓ, ← pow_mul, hG, mul_pow, ← pow_mul]
  have hWeq : W = K0 * Γ ^ w := by
    rw [e1, hW, hK0, hVmax, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hβR : β ^ R ≤ Γ ^ w := by
    rw [hΓ, ← pow_mul, hRw]
    exact pow_le_pow_left₀ (by linarith) hβG _
  have hW0 : 0 ≤ W := by rw [hWeq]; exact mul_nonneg hK00 (pow_nonneg (by linarith) _)
  have hW'b : ∀ l < R + 1, ∑ i, |1 * β ^ l * rpRw D₀ B Vv s w l i| ≤ K3 * Γ ^ w * W := by
    intro l hl
    refine (rp_rw_le D₀ B hβ.le zero_le_one Vv s w l (by omega) W (hWb l)).trans ?_
    rw [← hK3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβR hK30) hW0
  refine cterm_piecewise_of_signs _ (rpFam D₀ B t₀ 1 x0 Vv s w (R + 1) ∪
    rdFam D₀ B t₀ x0 Vv s w (R + 1) N) _ ?_ fun θ hθ θ' hθ' hs => by
      obtain ⟨h1, h2⟩ := rd_signs D₀ B t₀ x0 Vv s w hβ hθ hθ' hs
      exact hF _ _ h1 h2
  have hcard : ((rpFam D₀ B t₀ 1 x0 Vv s w (R + 1) ∪ rdFam D₀ B t₀ x0 Vv s w (R + 1) N).card : ℝ) ≤
      ((rpFam1 D₀ B x0 Vv s w (R + 1)).card : ℝ) + (rpFam2 D₀ B t₀ 1 x0 Vv s w (R + 1)).card +
        (rdFam D₀ B t₀ x0 Vv s w (R + 1) N).card := by
    have h1 := Finset.card_union_le (rpFam D₀ B t₀ 1 x0 Vv s w (R + 1))
      (rdFam D₀ B t₀ x0 Vv s w (R + 1) N)
    have h2 : (rpFam D₀ B t₀ 1 x0 Vv s w (R + 1)).card ≤
        (rpFam1 D₀ B x0 Vv s w (R + 1)).card + (rpFam2 D₀ B t₀ 1 x0 Vv s w (R + 1)).card :=
      Finset.card_union_le _ _
    exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
  have h1 := rp_fam1_card D₀ B x0 Vv s w (R + 1) W fun l _ k => hWb l k
  have h2 := rp_fam2_card D₀ B t₀ 1 x0 Vv s w (R + 1) W (K3 * Γ ^ w * W) (fun l _ k => hWb l k)
    hW'b
  have h3 := rd_fam_card D₀ B t₀ x0 Vv s w (R + 1) N W fun l _ k => hWb l k
  have hR1 : ((R + 1 : ℕ) : ℝ) = ((cTermA3 β s * w + w + 1 : ℕ) : ℝ) := by
    rw [hRw]; push_cast; ring
  have hR1' : R + 1 = cTermA3 β s * w + w + 1 := by rw [hRw]; ring
  rw [hR1] at h1 h2
  have hb1 := hC₁ w hw
  have hb2 := hC₂ w hw
  rw [← hR1'] at hb2
  rw [hWeq] at h1 h2 h3
  have := rd_rpow_add hβ hw C₁ C₂
  linarith

end GelfondSarnak.PisotResidues
