import GelfondSarnak.PisotNumeration.CTorCoding

/-!
# The affine marker, Haar version for every coding (Paper, Lemma `c:marker`)

"There are a fixed `J₀ ≥ 1`, nonempty open boxes `\overline{U₀} ⊂ U₁ ⊂ V`, and an affine lift of
`A^{J₀}` on `U₁` such that `p_{l+J₀} ∈ U₁` forces the same lift `(−r_l, y_l)` for *every* coding
of the point. Moreover `δ < r_l < c_min/2` for a fixed `δ > 0`."

The proof follows `Pisot.marker'` (actual inputs) with an arbitrary coding in place of the
greedy expansion: the bounded lifts near `p(t')`, `t' = t + vβ^{−J₀}`, differ from it by integer
vectors `Z` of a fixed finite list; `t` is chosen by `c:simultaneous-finiteness` so that every
remaining `z + t < 1` is finite with a word of length `J₀`; the coding's first `J₀` digits are then
forced to be this word (`ctorTor_word_eq_dg`, since the remainder `v − β^{J₀}·(phys. error)` lies
strictly inside its cylinder), and the lift at the cut `J₀` below is `A^{J₀} y + c₀` with the
integer vector `c₀` of physical value `β^{J₀} t` ("lifts differ by lattice vectors with zero
physical coordinate and are therefore identical").

* `ctorTor_box_isOpen`, `ctorTor_box_closure`, `ctorTor_box_measure_pos`: the boxes;
* `ctor_marker`: `CTorMarkerStatement β` under `WeakFiniteness`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot MeasureTheory Matrix

/-! ### Boxes on the torus -/

section Boxes

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem ctorTor_proj_isOpenMap : IsOpenMap (ctorProj (ι := ι)) :=
  IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)

theorem ctorTor_box_isOpen' (a : ι → ℝ) (r : ℝ) : IsOpen (ctorBox a r) := by
  have : ctorBox a r = ⋂ i, {y : ι → ℝ | |y i - a i| < r} := by
    ext y; simp [ctorBox]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const

theorem ctorTor_box_isOpen (a : ι → ℝ) (r : ℝ) : IsOpen (ctorProj '' ctorBox a r) :=
  ctorTor_proj_isOpenMap _ (ctorTor_box_isOpen' a r)

omit [Fintype ι] in
theorem ctorTor_box_closure (a : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    closure (ctorProj '' ctorBox a (r / 2)) ⊆ ctorProj '' ctorBox a r := by
  set K : Set (ι → ℝ) := Set.univ.pi fun i => Set.Icc (a i - r / 2) (a i + r / 2)
  have hK : IsCompact K := isCompact_univ_pi fun i => isCompact_Icc
  have hKc : IsClosed (ctorProj '' K) := (hK.image ctorProj_continuous).isClosed
  have h1 : ctorProj '' ctorBox a (r / 2) ⊆ ctorProj '' K := by
    refine Set.image_mono fun y hy => ?_
    simp only [K, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro i
    have := abs_lt.1 (hy i)
    constructor <;> linarith
  refine (closure_minimal h1 hKc).trans (Set.image_mono fun y hy i => ?_)
  simp only [K, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies] at hy
  have := hy i
  rw [abs_lt]
  constructor <;> linarith

theorem ctorTor_box_measure_pos (a : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < volume (ctorProj '' ctorBox a r) :=
  (ctorTor_box_isOpen a r).measure_pos volume ⟨ctorProj a, a, fun i => by simpa using hr, rfl⟩

end Boxes

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

omit [Fact (IsIntegral ℤ β)] in
theorem ctorTor_betaMap_iterate_zero (j : ℕ) : (betaMap β)^[j] 0 = 0 := by
  have h0 : betaMap β 0 = 0 := by simp [betaMap]
  exact Function.iterate_fixed h0 j

set_option maxHeartbeats 2000000 in
/-- Paper: c:marker, Haar version: the marker forces the lift at the cut `J₀` below for every
coding. -/
theorem ctor_marker (hW : WeakFiniteness) (hP : IsPisot β) : CTorMarkerStatement β := by
  classical
  have hβ : 1 < β := hP.2.1
  have hβ0 : 0 < β := by linarith
  obtain ⟨cmin, hcmin0, hcmin⟩ := exists_cmin hP
  set v := cmin / 4 with hv
  have hv0 : 0 < v := by positivity
  have hvc : ∀ c ∈ caps β, 2 * v < c := fun c hc => by have := hcmin c hc; linarith
  set η' : ℝ := v / 2 with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'v : η' ≤ v / 2 := le_rfl
  -- constants
  set B : ℝ := ∑ k : Fin (dimP β), β ^ (k : ℕ) with hB
  have hdim : 0 < dimP β := by
    rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  have hB1 : 1 ≤ B := by
    have := Finset.single_le_sum (f := fun k : Fin (dimP β) => β ^ (k : ℕ))
      (fun k _ => (pow_pos hβ0 _).le) (Finset.mem_univ ⟨0, hdim⟩)
    simpa using this
  set Csum : ℝ := ∑ σ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β),
    (⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹ with hCsum
  have hCσ : ∀ σ : Emb β, σ ≠ realEmb β → (⌊β⌋₊ : ℝ) * (1 - ‖σ (gen β)‖)⁻¹ ≤ Csum := by
    intro σ hσ
    have hnn : ∀ τ ∈ (Finset.univ : Finset (Emb β)).erase (realEmb β),
        0 ≤ (⌊β⌋₊ : ℝ) * (1 - ‖τ (gen β)‖)⁻¹ := by
      intro τ hτ
      have := norm_emb_gen_lt_one hP τ (Finset.ne_of_mem_erase hτ)
      have : 0 < 1 - ‖τ (gen β)‖ := by linarith
      positivity
    exact Finset.single_le_sum (f := fun τ => (⌊β⌋₊ : ℝ) * (1 - ‖τ (gen β)‖)⁻¹) hnn
      (Finset.mem_erase.2 ⟨hσ, Finset.mem_univ _⟩)
  have hCsum0 : 0 ≤ Csum := by
    refine Finset.sum_nonneg fun τ hτ => ?_
    have := norm_emb_gen_lt_one hP τ (Finset.ne_of_mem_erase hτ)
    have : 0 < 1 - ‖τ (gen β)‖ := by linarith
    positivity
  set R : ℝ := 3 + Csum + 1 with hR
  -- the finite candidate list
  set F := {c : Fin (dimP β) → ℤ | |∑ k, (c k : ℝ) * β ^ (k : ℕ)| ≤ R ∧
      ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (ofCoords β c)‖ ≤ R} with hFdef
  have hF : F.Finite := finite_bounded_coords R
  set pv : (Fin (dimP β) → ℤ) → ℝ := fun c => ∑ k, (c k : ℝ) * β ^ (k : ℕ) with hpv
  obtain ⟨t₁, ht₁0, ht₁1, ht₁⟩ := exists_pos_le_of_finite (hF.image pv)
  set Fz : Set ℝ := {z | (∃ Z ∈ F, z = -pv Z) ∧ 0 ≤ z ∧ z < 1} with hFz
  have hFzfin : Fz.Finite := ((hF.image pv).image fun s => -s).subset (by
    rintro z ⟨⟨Z, hZ, rfl⟩, -, -⟩
    exact ⟨pv Z, ⟨Z, hZ, rfl⟩, rfl⟩)
  set zs := hFzfin.toFinset.toList
  have hzs : ∀ z ∈ zs, z ∈ ZInv β ∧ 0 ≤ z := by
    intro z hz
    have hz' : z ∈ Fz := by simpa [zs] using hz
    obtain ⟨⟨Z, -, rfl⟩, h0, -⟩ := hz'
    exact ⟨Subalgebra.neg_mem _ (intSum_mem_zinv hP Z), h0⟩
  obtain ⟨t, ht0, htlt, htF, hzfin⟩ :=
    simultaneousFiniteness_of hW hP zs hzs (t₁ / 2) (by positivity)
  set Fy : Set ℝ := {y | ∃ z ∈ Fz, y = z + t ∧ y < 1} with hFy
  have hFyfin : Fy.Finite := (hFzfin.image fun z => z + t).subset (by
    rintro y ⟨z, hz, rfl, -⟩
    exact ⟨z, hz, rfl⟩)
  obtain ⟨e, he⟩ := exists_common_len hβ hFyfin.toFinset.toList (by
    intro y hy
    have hy' : y ∈ Fy := by simpa using hy
    obtain ⟨z, hz, rfl, hy1⟩ := hy'
    exact ⟨hzfin z (by simpa [zs] using hz), hy1⟩)
  obtain ⟨J₁, hJ₁⟩ := pow_unbounded_of_one_lt (8 * v / t₁) hβ
  set J₀ := max e J₁ + 1 with hJ₀
  have hpJ : 0 < β ^ J₀ := pow_pos hβ0 _
  have hvJ : v / β ^ J₀ < t₁ / 8 := by
    have h1 : β ^ J₁ ≤ β ^ J₀ := pow_le_pow_right₀ hβ.le (by omega)
    rw [div_lt_iff₀ hpJ]
    have : 8 * v / t₁ < β ^ J₀ := lt_of_lt_of_le hJ₁ h1
    rw [div_lt_iff₀ ht₁0] at this
    linarith
  set ε₁ : ℝ := min (η' / (2 * B * β ^ J₀)) (min (t₁ / (8 * B)) (1 / (dimP β + 1))) with hε
  have hε0 : 0 < ε₁ := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεB : ε₁ * B * β ^ J₀ ≤ η' / 2 := by
    have := min_le_left (η' / (2 * B * β ^ J₀)) (min (t₁ / (8 * B)) (1 / (dimP β + 1)))
    rw [← hε] at this
    have hpos : 0 < 2 * B * β ^ J₀ := by positivity
    rw [le_div_iff₀ hpos] at this
    linarith
  have hεB' : ε₁ * B ≤ t₁ / 8 := by
    have := (min_le_right (η' / (2 * B * β ^ J₀)) _).trans
      (min_le_left (t₁ / (8 * B)) (1 / (dimP β + 1)))
    rw [← hε] at this
    have hpos : 0 < 8 * B := by positivity
    rw [le_div_iff₀ hpos] at this
    linarith
  have hεd : ε₁ * dimP β ≤ 1 := by
    have := (min_le_right (η' / (2 * B * β ^ J₀)) _).trans
      (min_le_right (t₁ / (8 * B)) (1 / (dimP β + 1)))
    rw [← hε] at this
    have hpos : (0 : ℝ) < dimP β + 1 := by positivity
    rw [le_div_iff₀ hpos] at this
    nlinarith
  set ε : ℝ := min ε₁ (1 / 4) with hεdef
  have hε0' : 0 < ε := lt_min hε0 (by norm_num)
  have hεε₁ : ε ≤ ε₁ := min_le_left _ _
  have hε14 : ε ≤ 1 / 4 := min_le_right _ _
  have hBpos : 0 < B := by linarith
  -- the reference point `t' = t + v β^{−J₀}` and the word of `t`
  set t' := t + v / β ^ J₀ with ht'
  set a : Fin (dimP β) → ℝ := physPoint β (-t') with ha
  have h0F : (0 : Fin (dimP β) → ℤ) ∈ F := by
    refine ⟨?_, fun σ _ => ?_⟩
    · simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, abs_zero]
      positivity
    · have : ofCoords β 0 = 0 := by simp [ofCoords]
      rw [this, map_zero, norm_zero]; positivity
  have h0Fz : (0 : ℝ) ∈ Fz := ⟨⟨0, h0F, by simp [pv]⟩, le_rfl, one_pos⟩
  have htFy : t ∈ Fy := ⟨0, h0Fz, by ring, by linarith⟩
  obtain ⟨w₀, -, -, hw₀val⟩ := he J₀ (by omega) t (by simpa using htFy)
  obtain ⟨c₀, hc₀⟩ := exists_int_coords (β := β) (hornerR_mem_adjoin β w₀)
  refine ⟨J₀, a, ε, v / 2, c₀, by omega, hε0', hε14, by positivity, ctorTor_box_isOpen _ _,
    ctorTor_box_isOpen _ _, ctorTor_box_closure _ hε0', ctorTor_box_measure_pos _ (by positivity),
    fun y hy => ?_⟩
  set δv : Fin (dimP β) → ℝ := y - a with hδv
  have hya : y = a + δv := by rw [hδv]; abel
  have hδle : ∀ k, |δv k| ≤ ε₁ := fun k => (hy k).le.trans hεε₁
  have hpδ := abs_phys_le hβ0 hδle
  rw [← hB] at hpδ
  have hpδJ : |β ^ J₀ * phys β δv| ≤ v / 4 := by
    rw [abs_mul, abs_of_pos hpJ]
    calc β ^ J₀ * |phys β δv| ≤ β ^ J₀ * (ε₁ * B) := by gcongr
      _ = ε₁ * B * β ^ J₀ := by ring
      _ ≤ η' / 2 := hεB
      _ ≤ v / 4 := by linarith
  have hpδv : |phys β δv| < v / β ^ J₀ := by
    rw [lt_div_iff₀ hpJ]
    rw [abs_mul, abs_of_pos hpJ] at hpδJ
    nlinarith
  have hpδ' : |phys β δv| ≤ t₁ / 8 := hpδ.trans hεB'
  have hphysy : phys β y = -t' + phys β δv := by rw [hya, phys_add, ha, phys_physPoint]
  -- the forced remainder
  have hρ : -phys β (Amul^[J₀] y + fun k => (c₀ k : ℝ)) = v - β ^ J₀ * phys β δv := by
    rw [phys_add, ctorTor_phys_Amul_iter, phys_intVec, ← hc₀, hw₀val, hphysy, ht']
    field_simp
    ring
  have hρb := abs_le.1 hpδJ
  refine ⟨⟨by rw [hρ]; linarith, fun c hc => by
    rw [hρ]; have := hcmin c hc; linarith⟩, fun n hn κ => ?_⟩
  -- an arbitrary coding
  obtain ⟨Z, hZ⟩ := ctorProj_eq_iff.1 κ.proj_lift
  obtain ⟨r, hr⟩ : ∃ r, r = -phys β κ.lift := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact neg_nonneg.2 κ.phys_nonpos
  have hr1 : r ≤ 1 := by rw [hr]; exact κ.neg_phys_le_one
  have hsplit : κ.lift = physPoint β (-t') + δv + fun k => (Z k : ℝ) := by
    rw [hZ, hya, ha]
  have hphysZ : -r = -t' + phys β δv + pv Z := by
    rw [hr, neg_neg, hsplit, phys_add, phys_add, phys_physPoint, phys_intVec]
  have hconjZ : ∀ σ : Emb β, σ ≠ realEmb β → ‖σ (ofCoords β Z)‖ ≤ R := by
    intro σ hσ
    have h1 := κ.conj_le σ hσ
    rw [hsplit, conjF_add, conjF_add, conjF_physPoint σ hσ, zero_add, conjF_intVec] at h1
    have h4 := norm_conjF_le hP hσ hδle
    have h2 : σ (ofCoords β Z) = (conjF β σ δv + σ (ofCoords β Z)) - conjF β σ δv := by ring
    rw [h2]
    calc ‖(conjF β σ δv + σ (ofCoords β Z)) - conjF β σ δv‖
        ≤ ‖conjF β σ δv + σ (ofCoords β Z)‖ + ‖conjF β σ δv‖ := norm_sub_le _ _
      _ ≤ Csum + 1 := by linarith [hCσ σ hσ]
      _ ≤ R := by rw [hR]; linarith
  have ht'small : t' < t₁ := by
    have : v / β ^ J₀ < t₁ / 8 := hvJ
    linarith
  have hZF : Z ∈ F := by
    refine ⟨?_, hconjZ⟩
    have : pv Z = -r + t' - phys β δv := by linarith
    show |pv Z| ≤ R
    rw [this, abs_le]
    have := abs_le.1 hpδ'
    have ht'0 : 0 < t' := by rw [ht']; positivity
    constructor <;> linarith
  have hpZ : pv Z ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := ht₁ (pv Z) ⟨Z, hZF, rfl⟩ hpos
    have := abs_le.1 hpδ'
    linarith
  set z := -pv Z with hz
  have hvJ0 : 0 < v / β ^ J₀ := div_pos hv0 hpJ
  have hrz : r = t' - phys β δv + z := by rw [hz]; linarith
  have hz0 : 0 ≤ z := by rw [hz]; linarith
  have hz1 : z < 1 := by
    have := abs_lt.1 hpδv
    linarith
  have hzFz : z ∈ Fz := ⟨⟨Z, hZF, rfl⟩, hz0, hz1⟩
  have htz : z + t < 1 := by
    have := abs_lt.1 hpδv
    linarith
  obtain ⟨w, hw, hwlen, hwval⟩ :=
    he J₀ (by omega) (z + t) (by simpa using (show z + t ∈ Fy from ⟨z, hzFz, rfl, htz⟩))
  -- the cylinder of `w`
  set ρ := β ^ J₀ * r - hornerR β w with hρdef
  have hρeq : ρ = v - β ^ J₀ * phys β δv := by
    rw [hρdef, hwval, hrz, ht']
    field_simp
    ring
  have hcapw := hvc _ (capAfter_mem_caps (one_mem_caps β) hw)
  have hρ0 : 0 < ρ := by rw [hρeq]; linarith
  have hρcap : ρ < capAfter β 1 w := by rw [hρeq]; linarith
  have hgreedy := greedy_of_legal hβ w 1 r hr0 le_rfl hw
    (by rw [hwlen]; exact hρ0.le) (by rw [hwlen]; exact hρcap)
  have hr1' : r < 1 := by
    have hle := hornerR_add_capAfter_le hβ0.le w 1 hw
    rw [hwlen, mul_one] at hle
    by_contra hge
    push Not at hge
    have : β ^ J₀ ≤ β ^ J₀ * r := le_mul_of_one_le_right hpJ.le hge
    linarith
  -- the coding's first `J₀` digits are `w`
  have hTne : ∀ j, 1 ≤ j → j ≤ J₀ → (betaMap β)^[j] r ≠ 0 := by
    intro j _ hj hT0
    have : (betaMap β)^[J₀] r = 0 := by
      rw [show J₀ = (J₀ - j) + j by omega, Function.iterate_add_apply, hT0,
        ctorTor_betaMap_iterate_zero]
    rw [← hwlen, hgreedy.2, hwlen] at this
    linarith
  have hwdg : w = (List.range J₀).map (dg β r) := by
    refine List.ext_get (by simp [hwlen]) fun k h1 h2 => ?_
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have := hgreedy.1 k h1
    rw [this]
    rfl
  have htake : κ.word.take J₀ = w := by
    have hlen : (κ.word.take J₀).length = J₀ := List.length_take_of_le (by rw [κ.length_word]; omega)
    have h := ctorTor_word_eq_dg hβ0 (κ.word.take J₀) r hr0 hr1'
      (fun j hj => by
        rw [hlen] at hj
        obtain ⟨hid, h0, hcap⟩ := κ.rem_at hβ0 (show j ≤ n by omega)
        have hlegal := κ.legal_word
        rw [← List.take_append_drop j κ.word, Legal, legalFrom_append] at hlegal
        have := ctorTor_capAfter_le_one hβ0.le hlegal.1
        rw [List.take_take, min_eq_left hj, hr, ← hid]
        exact ⟨h0, hcap.trans this⟩)
      (fun j h1 h2 => hTne j h1 (by rw [hlen] at h2; exact h2))
    rw [h, hlen, ← hwdg]
  -- the lift at the cut `J₀`
  obtain ⟨cZ, hcZ⟩ := ctorTor_Amul_iter_intVec (β := β) J₀ Z
  obtain ⟨cw, hcw⟩ := ctorTor_vec_hornerK (β := β) w
  have hlift : κ.liftAt J₀ = Amul^[J₀] y + fun k => ((cZ + cw) k : ℝ) := by
    rw [CTorCoding.liftAt, htake, hZ, ctorTor_Amul_iter_add, hcZ, hcw]
    funext k
    simp only [Pi.add_apply, Int.cast_add]
    ring
  have hc : cZ + cw = c₀ := by
    have hphys : ∑ k, (((cZ + cw) - c₀) k : ℝ) * β ^ (k : ℕ) = 0 := by
      have e1 : ∑ k, ((cZ + cw) k : ℝ) * β ^ (k : ℕ) = β ^ J₀ * pv Z + hornerR β w := by
        have h1 := congrArg (phys β) hcZ
        rw [ctorTor_phys_Amul_iter, phys_intVec, phys_intVec] at h1
        have h2 := congrArg (phys β) hcw
        rw [ctorTor_phys_vec_hornerK, phys_intVec] at h2
        simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
        rw [← h1, ← h2]
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [e1, ← hc₀, hw₀val, hwval]
      rw [hz] at htz ⊢
      ring
    exact sub_eq_zero.1 (int_coords_eq_zero _ hphys)
  rw [hlift, hc]

end GelfondSarnak.PisotNumeration
