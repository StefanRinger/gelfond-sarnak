import GelfondSarnak.PisotNumeration.CQLocDefs
import GelfondSarnak.PisotNumeration.CNegCharB
import GelfondSarnak.PisotNumeration.CQuadMain

/-!
# Paired quadratic words: Theorem `c:quadratic-character` from the paired local theorem and
the paired sampling

Paper, proof of Theorem `c:quadratic-character`, `F = S`, negative norm `σ = −1`: "the
proof of c:pisot-character applies with `Θ = ‖aθ_{j_*}‖²`": the transfer of
c:pisot-character (Type I and averaged Type II box bounds, `a:l2-bilinear`,
`a:weight-transfer`, progressions and dyadic intervals) for the score `S(v) = ∑_{i ∈ ℤ} e_i(v)`,
from the paired local theorem c:quadratic-local (`CQuadLocalStatement`) and the paired sampling
c:quadratic-sampling (`CQuadSamplingStatement`):

* `cqloc_box_of_local`: the local saving in one box;
* `cqloc_box_bounds`: the uniform Type I and averaged Type II box bounds (`CNegBoxBounds` for
  the score `cquadS`);
* `CQuadData.cqloc_charS_neg_of`: the character bound for `F = S`, `σ = −1`;
* `cqloc_character_of`: `CQuadCharacterStatement` from the case-(P) inputs and the two paired
  inputs `CQuadNegInputs`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Arithmetic GelfondSarnak.Transfer

open scoped ComplexConjugate

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cqloc_lower_bounded (ϑ : ℝ) : (cqlocLower ϑ).Bounded :=
  ⟨fun _ _ _ => (cchar_norm_eR _).le, fun _ => (cchar_norm_eR _).le⟩

/-- Paper: c:quadratic-character (proof), the local saving in one box. For a fixed shape and
twist degree, c:quadratic-local turns every paired local representation of
`Y^{-1} ∑_{y ∈ J} G(y)` into `|∑_{y ∈ J} G(y)| ≤ Y (C Q^{-c_4 ‖D θ_{j_*}‖²} + err)`. -/
theorem cqloc_box_of_local (hloc : CQuadLocalStatement β) (sh : CSampLocalShape β) (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C c₄ N₀ : ℝ, 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ (θ : ℕ → ℝ) (en : Fin sh.nS → ℕ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ),
          0 < Y → CQuadLocalRep sh ε N k θ en Y G J err →
          ‖∑ y ∈ J, G y‖ ≤ Y * (C * csampQ β ε N ^
            (-(c₄ * distZ ((resonanceD β : ℝ) * θ (en sh.jstar)) ^ 2)) + err) := by
  obtain ⟨ε₀, hε₀, hloc'⟩ := hloc sh k
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨C, c₄, N₀, hc₄, hb⟩ := hloc' ε hε hεε₀
  refine ⟨C, c₄, N₀, hc₄, fun N hN θ en Y G J err hY hrep => ?_⟩
  obtain ⟨data, hdata, tw, htw, f, hf, term, hterm, hclose⟩ := hrep
  have hmain : ∑ ι, data.mass ι * ‖cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N)
        (data.datum ι).step (tw ι) (data.datum ι).P Prod.fst (clocUpperV (1 : Fld β) ε N) (f ι)
        (fun i j => cqlocLowerValue β sh.g₀ ε N i (cqlocLower (ccharSign i * θ (en j))))‖ ≤
      C * csampQ β ε N ^ (-(c₄ * distZ ((resonanceD β : ℝ) *
        (ccharSign sh.g₀ * θ (en sh.jstar))) ^ 2)) :=
    hb N hN data hdata tw htw f hf
      (fun i j => cqlocLower (ccharSign i * θ (en j))) (fun i j => cqloc_lower_bounded _)
  rw [cchar_distZ_sign] at hmain
  set R := ∑ ι, (data.mass ι : ℂ) * term ι *
      cupOriginalMean ⌊N ^ 2⌋₊ (csampT β ε N) (data.datum ι).step (tw ι)
        (data.datum ι).P Prod.fst (clocUpperV (1 : Fld β) ε N) (f ι)
        (fun i j => cqlocLowerValue β sh.g₀ ε N i (cqlocLower (ccharSign i * θ (en j)))) with hR
  have hRle := (cchar_rep_sum_le data.mass data.mass_nonneg term _ hterm).trans hmain
  have hnorm : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y‖ ≤
      C * csampQ β ε N ^ (-(c₄ * distZ ((resonanceD β : ℝ) * θ (en sh.jstar)) ^ 2)) + err := by
    have := norm_add_le ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y - R) R
    rw [sub_add_cancel] at this
    linarith
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have heq : ∑ y ∈ J, G y = (Y : ℂ) * ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y) := by
    rw [← mul_assoc, mul_inv_cancel₀ hY', one_mul]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
  exact mul_le_mul_of_nonneg_left hnorm hY.le

set_option maxHeartbeats 1000000 in
/-- Paper: c:pisot-character (proof), the Type I and averaged Type II local savings, uniform
in the shifts, the frequencies, the twist and the distinguished copy. -/
theorem cqloc_box_bounds (hβ : 1 < β) (hloc : CQuadLocalStatement β)
    (hsamp : CQuadSamplingStatement β) (P : Polynomial ℚ)
    (hPint : IntegerValued P) (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (S : Finset ℕ) (hS : S.Nonempty) (hS1 : P.natDegree = 1 → S.card = 1) (k : ℕ) :
    ∃ bexp κ Cb Z₀ : ℝ, 0 < bexp ∧ bexp ≤ 1 / 4 ∧ 0 < κ ∧ κ ≤ 1 ∧ 1 ≤ Z₀ ∧
      CNegBoxBounds (cquadS β) (resonanceD β) P S k bexp κ Cb Z₀ := by
  obtain ⟨bexp, hb0, hb1, ζ₁, ζ₂, hζ₁, hζ₂, υ, Lstar, sB, Cd, C1, CF, hυ, hL, ε₁, hε₁, hs⟩ :=
    hsamp P hPint hP1 hlead S hS hS1 k
  -- the local theorem for every shape
  have hlI := fun j : Fin S.card => cqloc_box_of_local hloc
    (ccharShape β P.natDegree hP1 1 (Or.inl rfl) S.card j υ Lstar sB Cd C1 CF hυ hL) k
  have hlII := fun j : Fin S.card => cqloc_box_of_local hloc
    (ccharShape β P.natDegree hP1 2 (Or.inr rfl) S.card j υ Lstar sB Cd C1 CF hυ hL) k
  choose ε₀I hε₀I hlocI using hlI
  choose ε₀II hε₀II hlocII using hlII
  -- the fixed exponent ε
  set a : Fin S.card → ℝ := fun j => min (ε₀I j) (ε₀II j) with ha
  have ha0 : ∀ j, 0 < a j := fun j => lt_min (hε₀I j) (hε₀II j)
  set ε : ℝ := 1 / (1 / ε₁ + ∑ j, 1 / a j) / 2 with hεdef
  have hε1' : 0 < 1 / ε₁ := one_div_pos.mpr hε₁
  have hεpos : 0 < ε := by
    have := cchar_inv_sum_pos a ha0 hε1'; rw [hεdef]; positivity
  have hεa : ∀ j, ε < a j := fun j => by
    have := cchar_inv_sum_le a ha0 hε1' j; rw [hεdef]; linarith [ha0 j]
  have hεI : ∀ j, ε < ε₀I j := fun j => (hεa j).trans_le (min_le_left _ _)
  have hεII : ∀ j, ε < ε₀II j := fun j => (hεa j).trans_le (min_le_right _ _)
  have hεε₁ : ε < ε₁ := by
    have := cchar_inv_sum_le_inv a ha0 hε1'
    rw [one_div_one_div] at this; rw [hεdef]; linarith
  choose CI c₄I N₀I hc₄I hbI using fun j => hlocI j ε hεpos (hεI j)
  choose CII c₄II N₀II hc₄II hbII using fun j => hlocII j ε hεpos (hεII j)
  obtain ⟨Cerr, cerr, X₀, hcerr, hsX⟩ := hs ε hεpos hεε₁
  -- uniform local constants
  set Cl : ℝ := ∑ j, |CI j| + ∑ j, |CII j| with hCl
  set cm : Fin S.card → ℝ := fun j => min (c₄I j) (c₄II j) with hcm
  have hcm0 : ∀ j, 0 < cm j := fun j => lt_min (hc₄I j) (hc₄II j)
  set cl : ℝ := 1 / (1 + ∑ j, 1 / cm j) with hcldef
  have hcl0 : 0 < cl := cchar_inv_sum_pos cm hcm0 one_pos
  have hclI : ∀ j, cl ≤ c₄I j := fun j => (cchar_inv_sum_le cm hcm0 one_pos j).trans (min_le_left _ _)
  have hclII : ∀ j, cl ≤ c₄II j :=
    fun j => (cchar_inv_sum_le cm hcm0 one_pos j).trans (min_le_right _ _)
  set Nl : ℝ := ∑ j, |N₀I j| + ∑ j, |N₀II j| with hNl
  have hCl0 : 0 ≤ Cl := add_nonneg (cchar_abs_sum_nonneg _) (cchar_abs_sum_nonneg _)
  have hCIl : ∀ j, CI j ≤ Cl := fun j => (cchar_le_abs_sum CI j).trans
    (le_add_of_nonneg_right (cchar_abs_sum_nonneg _))
  have hCIIl : ∀ j, CII j ≤ Cl := fun j => (cchar_le_abs_sum CII j).trans
    (le_add_of_nonneg_left (cchar_abs_sum_nonneg _))
  have hNIl : ∀ j, N₀I j ≤ Nl := fun j => (cchar_le_abs_sum N₀I j).trans
    (le_add_of_nonneg_right (cchar_abs_sum_nonneg _))
  have hNIIl : ∀ j, N₀II j ≤ Nl := fun j => (cchar_le_abs_sum N₀II j).trans
    (le_add_of_nonneg_left (cchar_abs_sum_nonneg _))
  -- exponents and constants
  set s : ℝ := min (ζ₁ * ε * cl) (min (ζ₂ * ε * cl) (4 * cerr)) with hsdef
  have hs0 : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hs1 : s ≤ ζ₁ * ε * cl := min_le_left _ _
  have hs2 : s ≤ ζ₂ * ε * cl := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ 4 * cerr := (min_le_right _ _).trans (min_le_right _ _)
  set κ : ℝ := min 1 (bexp / 2 * s) with hκdef
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκs : κ ≤ bexp / 2 * s := min_le_right _ _
  set Cb : ℝ := Cl * β ^ cl + 2 * |Cerr| with hCbdef
  set t : ℝ := min ζ₁ ζ₂ * (bexp / 2) with htdef
  have ht0 : 0 < t := by positivity
  set Z₀ : ℝ := max (max 1 X₀) (max ((2 : ℝ) ^ (2 / bexp)) (max 1 Nl ^ (1 / t))) with hZ₀def
  refine ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ0, hκ1, le_max_of_le_left (le_max_left _ _), ?_⟩
  intro Z hZ b θ Q₀ hQ₀ jstar
  have hZ1 : 1 ≤ Z := (le_max_left _ _).trans ((le_max_left _ _).trans hZ)
  have hZX : X₀ ≤ Z := (le_max_right _ _).trans ((le_max_left _ _).trans hZ)
  have hZ2 : (2 : ℝ) ^ (2 / bexp) ≤ Z := (le_max_left _ _).trans ((le_max_right _ _).trans hZ)
  have hZN : max 1 Nl ^ (1 / t) ≤ Z := (le_max_right _ _).trans ((le_max_right _ _).trans hZ)
  have hZ0 : 0 < Z := by linarith
  have hZb2 : (2 : ℝ) ≤ Z ^ (bexp / 2) := by
    have h := Real.rpow_le_rpow (by positivity) hZ2 (by positivity : (0 : ℝ) ≤ bexp / 2)
    rwa [← Real.rpow_mul (by norm_num), show 2 / bexp * (bexp / 2) = 1 by field_simp,
      Real.rpow_one] at h
  set Θ : ℝ := distZ ((resonanceD β : ℝ) * θ (ccharEnum S jstar)) ^ 2 with hΘdef
  have hΘ0 : 0 ≤ Θ := cchar_distZ_sq_nonneg _
  have hΘ1 : Θ ≤ 1 / 4 := cchar_distZ_sq_le _
  obtain ⟨hsI, hsII⟩ := hsX Z hZX b θ Q₀ hQ₀ jstar
  -- from `Y ≥ Z^{b/2}` to the saving at scale `Z`
  have hscale : ∀ Y : ℝ, Z ^ (bexp / 2) ≤ Y → Y ^ (-(s * Θ)) ≤ Z ^ (-(κ * Θ)) := by
    intro Y hY
    refine (cchar_rpow_scale hZ0 hY (by positivity)).trans ?_
    exact cchar_rpow_neg_mono hZ1 (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκs hΘ0)
  have hZbge1 : 1 ≤ Z ^ (bexp / 2) := by linarith
  refine ⟨?_, ?_⟩
  · -- Type I
    intro m hm1 hm J
    have hY := cchar_typeI_length hZ1 hb0 hb1 hm1 hm
    have hY1 : 1 ≤ Z / m := hZbge1.trans hY
    have hN := cchar_N_large hZ1 hb0 hζ₁ ht0 (show t ≤ bexp / 2 * ζ₁ by
        rw [htdef, mul_comm (bexp / 2)]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hY hZN
    have hrep := hsI m hm1 hm J
    have hbox : ‖∑ y ∈ J.indices, cnegF (cquadS β) P S b θ Q₀ (m * y)‖ ≤
        Z / m * (CI jstar * csampQ β ε ((Z / m) ^ ζ₁) ^ (-(c₄I jstar * Θ)) +
          Cerr * (Z / m) ^ (-cerr)) :=
      hbI jstar ((Z / m) ^ ζ₁) ((hNIl jstar).trans ((le_max_right _ _).trans hN)) θ
        (ccharEnum S) (Z / m) _ J.indices _ (by linarith) hrep
    have hconv := cchar_box_convert hβ (ε := ε) hY1 ((le_max_left _ _).trans hN) hcl0
      (hclI jstar) (hCIl jstar) hCl0 hΘ0 hΘ1 hs0.le hs1
    have herr := cchar_err_convert hY1 hΘ0 hΘ1 hs0.le hs3
    have hsc := hscale _ hY
    have hcerr' : Cerr * (Z / m) ^ (-cerr) ≤ |Cerr| * (Z / m) ^ (-(s * Θ)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_left herr (abs_nonneg _))
    refine hbox.trans ?_
    have hCb0 : 0 ≤ Cl * β ^ cl + |Cerr| := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ β) cl; positivity
    have hzm : 0 ≤ Z / m := by linarith
    have hz : 0 ≤ Z ^ (-(κ * Θ)) := Real.rpow_nonneg hZ0.le _
    have hCbge : Cl * β ^ cl + |Cerr| ≤ Cb := by rw [hCbdef]; linarith [abs_nonneg Cerr]
    calc Z / m * (CI jstar * csampQ β ε ((Z / m) ^ ζ₁) ^ (-(c₄I jstar * Θ)) +
            Cerr * (Z / m) ^ (-cerr))
        ≤ Z / m * (Cl * β ^ cl * (Z / m) ^ (-(s * Θ)) + |Cerr| * (Z / m) ^ (-(s * Θ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hconv hcerr') hzm
      _ = Z / m * ((Cl * β ^ cl + |Cerr|) * (Z / m) ^ (-(s * Θ))) := by ring
      _ ≤ Z / m * ((Cl * β ^ cl + |Cerr|) * Z ^ (-(κ * Θ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc hCb0) hzm
      _ = (Cl * β ^ cl + |Cerr|) * (Z / m * Z ^ (-(κ * Θ))) := by ring
      _ ≤ Cb * (Z / m * Z ^ (-(κ * Θ))) := mul_le_mul_of_nonneg_right hCbge (mul_nonneg hzm hz)
      _ = Cb * (Z / m) * Z ^ (-(κ * Θ)) := by ring
  · -- Type II
    intro interval M Y hM1 hY1 hMb hYb hMY1 hMY2
    obtain ⟨bad, hbad, e, he0, hesum, hgood⟩ := hsII M Y hM1 hY1 hMb hYb hMY1 hMY2
    have hYr := cchar_typeII_length hZ1 hb0 hZb2 hYb
    have hYr1 : (1 : ℝ) ≤ Y := hZbge1.trans hYr
    have hN := cchar_N_large hZ1 hb0 hζ₂ ht0 (show t ≤ bexp / 2 * ζ₂ by
        rw [htdef, mul_comm (bexp / 2)]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hYr hZN
    have hconv := cchar_box_convert hβ (ε := ε) hYr1 ((le_max_left _ _).trans hN) hcl0
      (hclII jstar) (hCIIl jstar) hCl0 hΘ0 hΘ1 hs0.le hs2
    set Lb : ℝ := Cl * β ^ cl * (Y : ℝ) ^ (-(s * Θ)) with hLb
    have hLb0 : 0 ≤ Lb := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ β) cl
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) (-(s * Θ)); positivity
    have hY0 : (0 : ℝ) ≤ Y := by linarith
    have hpt : ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M),
        ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
          cnegF (cquadS β) P S b θ Q₀ (m₁ * n) * conj (cnegF (cquadS β) P S b θ Q₀ (m₂ * n))‖ ≤
        Y * Lb + Y * e m₁ m₂ + (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) := by
      intro m₁ hm₁ m₂ hm₂
      by_cases hb : (m₁, m₂) ∈ bad
      · rw [if_pos hb]
        have htriv := cchar_pair_trivial (fun n => cnegF (cquadS β) P S b θ Q₀ (m₁ * n) *
            conj (cnegF (cquadS β) P S b θ Q₀ (m₂ * n)))
          (fun n => by rw [norm_mul, Complex.norm_conj, cneg_norm_cnegF, cneg_norm_cnegF,
            one_mul])
          (pairCutoffInterval interval Y m₁ m₂).indices (Finset.filter_subset _ _)
        have h1 := mul_nonneg hY0 hLb0
        have h2 := mul_nonneg hY0 (he0 m₁ m₂)
        linarith
      · rw [if_neg hb, add_zero]
        have hrep := hgood m₁ hm₁ m₂ hm₂ hb (pairCutoffInterval interval Y m₁ m₂)
        have hbox : ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
            cnegF (cquadS β) P S b θ Q₀ (m₁ * n) * conj (cnegF (cquadS β) P S b θ Q₀ (m₂ * n))‖ ≤
            (Y : ℝ) * (CII jstar * csampQ β ε ((Y : ℝ) ^ ζ₂) ^ (-(c₄II jstar * Θ)) + e m₁ m₂) :=
          hbII jstar ((Y : ℝ) ^ ζ₂) ((hNIIl jstar).trans ((le_max_right _ _).trans hN))
            θ (ccharEnum S) (Y : ℝ) _ _ _ (by linarith) hrep
        refine hbox.trans ?_
        rw [mul_add]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hconv hY0) _
    have hsum := Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ => hpt m₁ hm₁ m₂ hm₂
    refine hsum.trans ?_
    simp only [Finset.sum_add_distrib] at *
    have hbadsum := cchar_bad_sum (Finset.Ico M (2 * M)) bad (Y : ℝ) (by linarith)
    have hcard : ((Finset.Ico M (2 * M)).card : ℝ) = M := by simp; omega
    have hconst : ∑ _m₁ ∈ Finset.Ico M (2 * M), ∑ _m₂ ∈ Finset.Ico M (2 * M), (Y : ℝ) * Lb =
        (M : ℝ) ^ 2 * Y * Lb := by
      simp only [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    have hesum' : ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), (Y : ℝ) * e m₁ m₂ =
        Y * ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
    rw [hconst, hesum']
    have herr := cchar_err_convert hYr1 hΘ0 hΘ1 hs0.le hs3
    have hsc := hscale _ hYr
    have hYc : Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ≤
        |Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ)) := by
      have h1 : Cerr * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) ≤
          |Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-cerr) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          (Real.rpow_nonneg (by linarith) _)
      exact h1.trans (mul_le_mul_of_nonneg_left herr (by positivity))
    have hYsΘ : 0 ≤ (Y : ℝ) ^ (-(s * Θ)) := Real.rpow_nonneg hY0 _
    have htot : (M : ℝ) ^ 2 * Y * Lb +
        Y * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) +
        ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
          (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) ≤
        (M : ℝ) ^ 2 * Y * (Cb * (Y : ℝ) ^ (-(s * Θ))) := by
      have h1 : Y * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) ≤
          Y * (|Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ))) :=
        mul_le_mul_of_nonneg_left (hesum.trans hYc) hY0
      have h2 : (Y : ℝ) * bad.card ≤ Y * (|Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ))) :=
        mul_le_mul_of_nonneg_left (hbad.trans hYc) hY0
      calc (M : ℝ) ^ 2 * Y * Lb +
            Y * (∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M), e m₁ m₂) +
            ∑ m₁ ∈ Finset.Ico M (2 * M), ∑ m₂ ∈ Finset.Ico M (2 * M),
              (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0)
          ≤ (M : ℝ) ^ 2 * Y * Lb + Y * (|Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ))) +
              Y * (|Cerr| * (M : ℝ) ^ 2 * (Y : ℝ) ^ (-(s * Θ))) := by linarith
        _ = (M : ℝ) ^ 2 * Y * (Cb * (Y : ℝ) ^ (-(s * Θ))) := by rw [hCbdef, hLb]; ring
    refine htot.trans ?_
    have hCb0 : 0 ≤ Cb := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ β) cl; rw [hCbdef]; positivity
    have : (M : ℝ) ^ 2 * Y * (Cb * (Y : ℝ) ^ (-(s * Θ))) ≤
        (M : ℝ) ^ 2 * Y * (Cb * Z ^ (-(κ * Θ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc hCb0) (by positivity)
    linarith

namespace CQuadData

variable (q : CQuadData)

/-- For negative norm `D_S = D`. -/
theorem cqloc_DF_neg (h : q.σ = -1) : cquadDF q .S = resonanceD q.β := by
  rw [q.resonanceD_eq]
  unfold cquadDF
  simp [h]

/-- Paper: c:quadratic-character, `F = S`, negative norm `σ = −1`: from the paired local
theorem c:quadratic-local and the paired sampling c:quadratic-sampling, via the transfer of
c:pisot-character with `Θ = ‖aθ_{j_*}‖²` (`cqloc_box_bounds`, `cneg_bound_of_box`). -/
theorem cqloc_charS_neg_of (h : q.σ = -1) (hloc : CQuadLocalStatement q.β)
    (hsamp : CQuadSamplingStatement q.β) (P : Polynomial ℚ) (hPint : IntegerValued P)
    (hP1 : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (J : Finset ℕ) (hJ : J.Nonempty)
    (hJ1 : P.natDegree = 1 → J.card = 1) (k : ℕ) :
    CCharScoreBound (cquadScore q.β .S) (cquadDF q .S) P J k := by
  obtain ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ0, hκ1, -, hbb⟩ :=
    cqloc_box_bounds q.one_lt hloc hsamp P hPint hP1 hlead J hJ hJ1 (max k 1)
  rw [q.cqloc_DF_neg h]
  exact cneg_bound_of_box hb0 hb1 hκ0 hκ1 hbb

end CQuadData

/-- Paper: c:quadratic-character (Theorem "Full scalar sums in quadratic units"), from the
inputs of case (P) (for `F = Z` and for positive-norm `S`, as in `cquad_character_of`) and the
paired inputs c:quadratic-local and c:quadratic-sampling for the negative-norm units
(`CQuadNegInputs`). -/
theorem cqloc_character_of
    (hLoc : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
      (∀ n : ℤ, (n : ℝ) ≠ β) → CLocLocalStatement β)
    (hSamp : WeakFiniteness → ∀ (β : ℝ) [Fact (IsIntegral ℤ β)], IsPisot β →
      (∀ n : ℤ, (n : ℝ) ≠ β) → CArithSamplingStatement β)
    (hNeg : CQuadNegInputs) :
    CQuadCharacterStatement := by
  intro hW q F P hPint hP1 hlead J hJ hJ1 k
  by_cases hF : F = .Z ∨ q.σ = 1
  · exact cquad_character_of hLoc hSamp hW q F hF P hPint hP1 hlead J hJ hJ1 k
  · push Not at hF
    obtain ⟨hFZ, hσ⟩ := hF
    have hS : F = .S := by cases F <;> simp_all
    have hσ' : q.σ = -1 := q.hσ.resolve_left hσ
    subst hS
    obtain ⟨hl, hs⟩ := hNeg hW q hσ'
    exact q.cqloc_charS_neg_of hσ' hl hs P hPint hP1 hlead J hJ hJ1 k

end GelfondSarnak.PisotNumeration
