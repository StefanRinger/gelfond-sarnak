import GelfondSarnak.LocalLaws.BlockBoxCube
import GelfondSarnak.PisotNumeration.COstXMain

/-!
# Transfer with the actual end of the word: the box bounds

Paper, Appendix `pisot-laws.tex`, Section `cllt:block-transfer`, last paragraph: "Take
`ρ = min(1, 7υ, εκ‖θ‖², ε)` with the smaller `κ` for the two group counts. For
`f_*(n) = e(θ f(P(n)))` the Type I interval sum is `O(Y N^{-ρ})`; the sum over Type II pairs of
the maximum interval correlation modulus is `O(M² Y N^{-ρ})`. The boundary and translation errors
are absorbed since `ρ ≤ ε`, and the pair exclusions since `ρ ≤ 7υ`. Both implied constants are
independent of `θ`; `Q ≥ N^ε/φ` costs a bounded factor."

* `blk_box_of_local`: one box, from the local theorem with a retained first-window function
  (`COstRetLocalStatement`), the cube bridge `blk_cube_bridge` (Lemma
  `cllt:blockcube`) and a block local representation with at most `K` prescriptions (adapted
  from `PisotNumeration.COst.costx_box_of_local`);
* **`blockBox_of : COstRetLocalStatement → BlockSamplingStatement → BlockBoxStatement`** (the
  cube enters through `blockCube_holds`, proved), adapted from
  `PisotNumeration.COst.costx_box_bounds` for the single position `S = {0}`.

## Deviation from the paper

As in `PisotNumeration.COst.costx_box_bounds`: the local saving `Q^{-c Θ}` and the sampling error
`C Y^{-c_err}` are converted into `Y^{-sΘ}`, `s = min(ζ_1 ε c, ζ_2 ε c, 4 c_err)`, then into
`Z^{-κΘ}`, `κ = min(1, b s/2)`, instead of the paper's explicit `ρ`.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.LocalLaws

open Finset MeasureTheory GelfondSarnak.PisotNumeration GelfondSarnak.PisotNumeration.COst GelfondSarnak.Arithmetic
  GelfondSarnak.Transfer

open scoped ComplexConjugate

/-- The retained functions of a block local representation are bounded. -/
lemma blk_ret_bounded (m : ℕ) (F : (Fin m → ℕ) → ℤ) (h : ℕ) (θ : ℝ)
    (b : (Fin m → ℕ) → (Fin m → ℕ) → ℂ) (hb : ∀ u u', ‖b u u'‖ ≤ 1) (w : List ℕ) :
    ‖blockRet m F h θ b w‖ ≤ 1 := by
  unfold blockRet
  rw [norm_mul, cchar_norm_eR, one_mul]
  exact hb _ _

lemma blk_distZ_sign {ng : ℕ} (i : Fin ng) (x : ℝ) : distZ (ccharSign i * x) = distZ x := by
  have := cchar_distZ_sign i 1 x
  simpa using this

/-- Paper: Section `cllt:block-transfer`, the local saving in one box: the local theorem with
the retained function `blockRet` and Lemma `cllt:blockcube` at the final cube turn every block
local representation of `Y^{-1} ∑_{y ∈ J} G(y)` with at most `K` prescriptions into
`|∑_{y ∈ J} G(y)| ≤ Y (K C Q^{-c_4 ‖θ‖²} + err)`, `Q = N^ε` (adapted from
`PisotNumeration.COst.costx_box_of_local`). -/
theorem blk_box_of_local (hloc : COstRetLocalStatement) (m : ℕ) (hm : 1 ≤ m)
    (F : (Fin m → ℕ) → ℤ) (hspan : BlockSpan m F) (sh : COstLShape) (hnS : sh.nS = 1)
    (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C c₄ N₀ : ℝ, 0 < c₄ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ (θ : ℝ) (K : ℕ) (Y : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) (err : ℝ),
          0 < Y → BlockLocalRep sh ε N k m F θ K Y G J err →
          ‖∑ y ∈ J, G y‖ ≤ Y * ((K : ℝ) * C * costlQ ε N ^ (-(c₄ * distZ θ ^ 2)) + err) := by
  obtain ⟨κ, Ccube, hκ, hbr⟩ := blk_cube_bridge m hm F hspan
  obtain ⟨ε₀, hε₀, hl⟩ := hloc fibOneA 1 fibOneA_bounded sh hnS k
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨C, c₄, N₀, hc₄, hbd⟩ := hl ε hε hεε₀ κ Ccube hκ
  set B : ℝ := (Nat.fib (m + 1) : ℝ) + 2 with hB
  have hB1 : 1 < B := by
    have : (0 : ℝ) ≤ Nat.fib (m + 1) := Nat.cast_nonneg _
    rw [hB]; linarith
  refine ⟨|C|, c₄, max N₀ (max 1 (B ^ (1 / ε))), hc₄, fun N hN θ K Y G J err hY hrep => ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNB : B ^ (1 / ε) ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  -- the scale `Q = N^ε` is large
  have hQB : B ≤ costlQ ε N := by
    unfold costlQ
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hNB hε.le
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
  have hQ1 : 1 < costlQ ε N := lt_of_lt_of_le hB1 hQB
  have hQm : (Nat.fib (m + 1) : ℝ) < costlQ ε N := by
    have : (Nat.fib (m + 1) : ℝ) < B := by rw [hB]; linarith
    linarith
  have hh : costlh fibOneA ε N 1 = costcFirst fibOneA (costlQ ε N) := by
    simp [costlh]
  obtain ⟨np, hnp, data, hdata, tw, htw, f, hf, term, hterm, disc, hdisc, bend, hbend, hclose⟩ :=
    hrep
  set Θ := distZ θ ^ 2 with hΘ
  -- the local theorem for every prescription
  have hp : ∀ p : Fin np, ∑ ι, (data p).mass ι *
      ‖cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) ((data p).datum ι).step (tw p ι)
        ((data p).datum ι).P Prod.fst (costlUpperV fibOneA sh ε N) (f p ι)
        (fun i _ => costrLowerValue fibOneA sh.g₀ ε N i
          ⟨disc p i, blockRet m F (costlh fibOneA ε N 1) (ccharSign i * θ) (bend p i)⟩)‖ ≤
      C * costlQ ε N ^ (-(c₄ * Θ)) := by
    intro p
    refine hbd N hN₀ (data p) (hdata p) (tw p) (htw p) (f p) (hf p)
      (fun i _ => ⟨disc p i, blockRet m F (costlh fibOneA ε N 1) (ccharSign i * θ) (bend p i)⟩)
      (fun i _ => ⟨hdisc p i, blk_ret_bounded m F _ _ _ (hbend p i)⟩) Θ (sq_nonneg _) ?_
    intro r J' hr hJ' _ M C₁ sgn hsgn μ hμ
    have h := hbr (costlQ ε N) hQ1 hQm (ccharSign sh.g₀ * θ) (bend p sh.g₀) (hbend p sh.g₀)
      r J' hr hJ' M C₁ sgn hsgn μ hμ
    rw [blk_distZ_sign] at h
    simp only
    rw [hh]
    exact h
  -- the sum over the prescriptions
  set R : ℂ := ∑ p, ∑ ι, ((data p).mass ι : ℂ) * term p ι *
      cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) ((data p).datum ι).step (tw p ι)
        ((data p).datum ι).P Prod.fst (costlUpperV fibOneA sh ε N) (f p ι)
        (fun i _ => costrLowerValue fibOneA sh.g₀ ε N i
          ⟨disc p i, blockRet m F (costlh fibOneA ε N 1) (ccharSign i * θ) (bend p i)⟩) with hR
  have hRle : ‖R‖ ≤
      (K : ℝ) * |C| * costlQ ε N ^ (-(c₄ * Θ)) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ p ∈ (univ : Finset (Fin np)), ‖∑ ι, ((data p).mass ι : ℂ) * term p ι *
        cupOriginalMean ⌊N ^ 2⌋₊ (costlT ε N) ((data p).datum ι).step (tw p ι)
          ((data p).datum ι).P Prod.fst (costlUpperV fibOneA sh ε N) (f p ι)
          (fun i _ => costrLowerValue fibOneA sh.g₀ ε N i
            ⟨disc p i, blockRet m F (costlh fibOneA ε N 1) (ccharSign i * θ) (bend p i)⟩)‖ ≤
        C * costlQ ε N ^ (-(c₄ * Θ)) := fun p _ =>
      (cchar_rep_sum_le (data p).mass (data p).mass_nonneg (term p) _ (hterm p)).trans (hp p)
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hQ0 : 0 ≤ costlQ ε N ^ (-(c₄ * Θ)) := Real.rpow_nonneg (by linarith) _
    have hC : C * costlQ ε N ^ (-(c₄ * Θ)) ≤ |C| * costlQ ε N ^ (-(c₄ * Θ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hQ0
    have hK : (np : ℝ) ≤ K := by exact_mod_cast hnp
    have hA : 0 ≤ |C| * costlQ ε N ^ (-(c₄ * Θ)) := mul_nonneg (abs_nonneg _) hQ0
    calc (np : ℝ) * (C * costlQ ε N ^ (-(c₄ * Θ)))
        ≤ (np : ℝ) * (|C| * costlQ ε N ^ (-(c₄ * Θ))) :=
          mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
      _ ≤ (K : ℝ) * (|C| * costlQ ε N ^ (-(c₄ * Θ))) := mul_le_mul_of_nonneg_right hK hA
      _ = (K : ℝ) * |C| * costlQ ε N ^ (-(c₄ * Θ)) := by ring
  have hnorm : ‖(Y : ℂ)⁻¹ * ∑ y ∈ J, G y‖ ≤
      (K : ℝ) * |C| * costlQ ε N ^ (-(c₄ * Θ)) + err := by
    have h3 := norm_le_norm_add_norm_sub' ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y) R
    linarith
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have heq : ∑ y ∈ J, G y = (Y : ℂ) * ((Y : ℂ)⁻¹ * ∑ y ∈ J, G y) := by
    rw [← mul_assoc, mul_inv_cancel₀ hY', one_mul]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
  exact mul_le_mul_of_nonneg_left hnorm hY.le

lemma blk_ccharEnum_zero (j : Fin ({0} : Finset ℕ).card) : ccharEnum {0} j = 0 := by
  have h : ccharEnum {0} j ∈ ({0} : Finset ℕ) := by
    unfold ccharEnum; exact (Finset.equivFin {0} |>.symm j).2
  simpa using h

set_option maxHeartbeats 1000000 in
/-- Paper: Section `cllt:block-transfer`, last paragraph: the uniform Type I and averaged
Type II box bounds for `f_*(n) = e(Q_0(n) + θ f(P(n) + b))`, from the local theorem with a
retained first-window function (`COstRetLocalStatement`), the sampling of the block score
(`BlockSamplingStatement`) and Lemma `cllt:blockcube` (`blockCube_holds`, through
`blk_cube_bridge`). Adapted from `PisotNumeration.COst.costx_box_bounds` (single position `S = {0}`). -/
theorem blockBox_of (hloc : COstRetLocalStatement) (hsamp : BlockSamplingStatement) :
    BlockBoxStatement := by
  intro D hspan
  obtain ⟨bexp, hb0, hb1, ζ₁, ζ₂, hζ₁, hζ₂, υ, Lstar, sB, C1, hυ, hL, ε₁, hε₁, hs⟩ :=
    hsamp D.m D.F D.m_pos D.P D.P_int D.P_deg D.P_lead
  obtain ⟨ε₀I, hε₀I, hlocI⟩ := blk_box_of_local hloc D.m D.m_pos D.F hspan
    (costsShape D.P.natDegree D.P_deg 1 (Or.inl rfl) 1 0 υ Lstar sB C1 hυ hL) rfl 1
  obtain ⟨ε₀II, hε₀II, hlocII⟩ := blk_box_of_local hloc D.m D.m_pos D.F hspan
    (costsShape D.P.natDegree D.P_deg 2 (Or.inr rfl) 1 0 υ Lstar sB C1 hυ hL) rfl 1
  -- the fixed exponent `ε`
  set ε : ℝ := min (min ε₀I ε₀II) ε₁ / 2 with hεdef
  have hmin0 : 0 < min (min ε₀I ε₀II) ε₁ := lt_min (lt_min hε₀I hε₀II) hε₁
  have hεpos : 0 < ε := by rw [hεdef]; positivity
  have hεlt : ε < min (min ε₀I ε₀II) ε₁ := by rw [hεdef]; linarith
  have hεI : ε < ε₀I := hεlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεII : ε < ε₀II := hεlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεε₁ : ε < ε₁ := hεlt.trans_le (min_le_right _ _)
  obtain ⟨CI, c₄I, N₀I, hc₄I, hbI⟩ := hlocI ε hεpos hεI
  obtain ⟨CII, c₄II, N₀II, hc₄II, hbII⟩ := hlocII ε hεpos hεII
  obtain ⟨K, Cerr, cerr, X₀, hcerr, hsX⟩ := hs ε hεpos hεε₁
  -- uniform local constants
  set Cl : ℝ := (K : ℝ) * (|CI| + |CII|) with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  have hCIl : (K : ℝ) * CI ≤ Cl :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (Nat.cast_nonneg _)
  have hCIIl : (K : ℝ) * CII ≤ Cl :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (Nat.cast_nonneg _)
  set cl : ℝ := min c₄I c₄II with hcldef
  have hcl0 : 0 < cl := lt_min hc₄I hc₄II
  have hclI : cl ≤ c₄I := min_le_left _ _
  have hclII : cl ≤ c₄II := min_le_right _ _
  set Nl : ℝ := |N₀I| + |N₀II| with hNl
  have hNIl : N₀I ≤ Nl := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hNIIl : N₀II ≤ Nl := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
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
  set Cb : ℝ := Cl + 2 * |Cerr| with hCbdef
  set t : ℝ := min ζ₁ ζ₂ * (bexp / 2) with htdef
  have ht0 : 0 < t := by positivity
  set Z₀ : ℝ := max (max 1 X₀) (max ((2 : ℝ) ^ (2 / bexp)) (max 1 Nl ^ (1 / t))) with hZ₀def
  refine ⟨bexp, κ, Cb, Z₀, hb0, hb1, hκ0, hκ1, ?_⟩
  intro Z hZ b θ Q₀ hQ₀ jstar
  rw [blk_ccharEnum_zero jstar, Nat.cast_one, one_mul]
  have hZ1 : 1 ≤ Z := (le_max_left _ _).trans ((le_max_left _ _).trans hZ)
  have hZX : X₀ ≤ Z := (le_max_right _ _).trans ((le_max_left _ _).trans hZ)
  have hZ2 : (2 : ℝ) ^ (2 / bexp) ≤ Z := (le_max_left _ _).trans ((le_max_right _ _).trans hZ)
  have hZN : max 1 Nl ^ (1 / t) ≤ Z := (le_max_right _ _).trans ((le_max_right _ _).trans hZ)
  have hZ0 : 0 < Z := by linarith
  have hZb2 : (2 : ℝ) ≤ Z ^ (bexp / 2) := by
    have h := Real.rpow_le_rpow (by positivity) hZ2 (by positivity : (0 : ℝ) ≤ bexp / 2)
    rwa [← Real.rpow_mul (by norm_num), show 2 / bexp * (bexp / 2) = 1 by field_simp,
      Real.rpow_one] at h
  set Θ : ℝ := distZ (θ 0) ^ 2 with hΘdef
  have hΘ0 : 0 ≤ Θ := cchar_distZ_sq_nonneg _
  have hΘ1 : Θ ≤ 1 / 4 := cchar_distZ_sq_le _
  obtain ⟨hsI, hsII⟩ := hsX Z hZX b θ Q₀ hQ₀
  have hscale : ∀ Y : ℝ, Z ^ (bexp / 2) ≤ Y → Y ^ (-(s * Θ)) ≤ Z ^ (-(κ * Θ)) := by
    intro Y hY
    refine (cchar_rpow_scale hZ0 hY (by positivity)).trans ?_
    exact cchar_rpow_neg_mono hZ1
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hκs hΘ0)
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
    have hbox := hbI ((Z / m) ^ ζ₁) (hNIl.trans ((le_max_right _ _).trans hN)) (θ 0) K (Z / m)
      _ J.indices _ (by linarith) hrep
    have hconv := costx_box_convert (ε := ε) hY1 hζ₁.le hεpos.le hclI hCIl hCl0 hΘ0 hs1
    have herr := cchar_err_convert hY1 hΘ0 hΘ1 hs0.le hs3
    have hsc := hscale _ hY
    have hcerr' : Cerr * (Z / m) ^ (-cerr) ≤ |Cerr| * (Z / m) ^ (-(s * Θ)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_left herr (abs_nonneg _))
    refine hbox.trans ?_
    have hCb0 : 0 ≤ Cl + |Cerr| := by positivity
    have hzm : 0 ≤ Z / m := by linarith
    have hz : 0 ≤ Z ^ (-(κ * Θ)) := Real.rpow_nonneg hZ0.le _
    have hCbge : Cl + |Cerr| ≤ Cb := by rw [hCbdef]; linarith [abs_nonneg Cerr]
    calc Z / m * ((K : ℝ) * CI * costlQ ε ((Z / m) ^ ζ₁) ^ (-(c₄I * Θ)) +
            Cerr * (Z / m) ^ (-cerr))
        ≤ Z / m * (Cl * (Z / m) ^ (-(s * Θ)) + |Cerr| * (Z / m) ^ (-(s * Θ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hconv hcerr') hzm
      _ = Z / m * ((Cl + |Cerr|) * (Z / m) ^ (-(s * Θ))) := by ring
      _ ≤ Z / m * ((Cl + |Cerr|) * Z ^ (-(κ * Θ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc hCb0) hzm
      _ = (Cl + |Cerr|) * (Z / m * Z ^ (-(κ * Θ))) := by ring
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
    have hconv := costx_box_convert (ε := ε) hYr1 hζ₂.le hεpos.le hclII hCIIl hCl0 hΘ0 hs2
    set Lb : ℝ := Cl * (Y : ℝ) ^ (-(s * Θ)) with hLb
    have hLb0 : 0 ≤ Lb := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) (-(s * Θ)); positivity
    have hY0 : (0 : ℝ) ≤ Y := by linarith
    have hpt : ∀ m₁ ∈ Finset.Ico M (2 * M), ∀ m₂ ∈ Finset.Ico M (2 * M),
        ‖∑ n ∈ (pairCutoffInterval interval Y m₁ m₂).indices,
          cnegF (blockScore D.m D.F) D.P {0} b θ Q₀ (m₁ * n) *
            conj (cnegF (blockScore D.m D.F) D.P {0} b θ Q₀ (m₂ * n))‖ ≤
        Y * Lb + Y * e m₁ m₂ + (if (m₁, m₂) ∈ bad then (Y : ℝ) else 0) := by
      intro m₁ hm₁ m₂ hm₂
      by_cases hbm : (m₁, m₂) ∈ bad
      · simp only [hbm, ↓reduceIte]
        have htriv := cchar_pair_trivial (fun n =>
            cnegF (blockScore D.m D.F) D.P {0} b θ Q₀ (m₁ * n) *
              conj (cnegF (blockScore D.m D.F) D.P {0} b θ Q₀ (m₂ * n)))
          (fun n => by
            rw [norm_mul, Complex.norm_conj, cneg_norm_cnegF, cneg_norm_cnegF, one_mul])
          (pairCutoffInterval interval Y m₁ m₂).indices (Finset.filter_subset _ _)
        have h1 := mul_nonneg hY0 hLb0
        have h2 := mul_nonneg hY0 (he0 m₁ m₂)
        linarith
      · simp only [hbm, ↓reduceIte, add_zero]
        have hrep := hgood m₁ hm₁ m₂ hm₂ hbm (pairCutoffInterval interval Y m₁ m₂)
        have hbox := hbII ((Y : ℝ) ^ ζ₂) (hNIIl.trans ((le_max_right _ _).trans hN)) (θ 0) K
          (Y : ℝ) _ _ _ (by linarith) hrep
        refine hbox.trans ?_
        rw [mul_add]
        have h3 := mul_le_mul_of_nonneg_left hconv hY0
        linarith
    have hsum := Finset.sum_le_sum fun m₁ hm₁ =>
      Finset.sum_le_sum fun m₂ hm₂ => hpt m₁ hm₁ m₂ hm₂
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
    have hCb0 : 0 ≤ Cb := by rw [hCbdef]; positivity
    have : (M : ℝ) ^ 2 * Y * (Cb * (Y : ℝ) ^ (-(s * Θ))) ≤
        (M : ℝ) ^ 2 * Y * (Cb * Z ^ (-(κ * Θ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc hCb0) (by positivity)
    linarith

end GelfondSarnak.LocalLaws
