import GelfondSarnak.PisotResidues.TorusShift
import GelfondSarnak.PisotNumeration.CRankHyper

/-!
# The rank reading is constant off `H^C` hyperplanes of the common torus

Paper, proof of Proposition `c:rank-resonance` ("Thus `Z^G_w` is a finite reading of `x`")
with Lemma `c:ray-tori` (hyperplane statement). Along an affine family
`x(θ) = x₀ + ∑_ι θ_ιV_ι` the markers of the band and the rank reading `Z^G_w(x(θ))` are
determined by the signs of the affine functions

* `y_{l,k}(θ) − m ∓ 1/2`, `y_{l,k}(θ) − m ∓ ε` (box tests and lattice vectors at the levels
  `l ≤ R`, `y_{l,k} = D₀(A^{R−l−J₀}x(θ))_k − P_k`, `m` in the integer window of `y_{l,k}`),
* `cβ^l r_{l,e}(θ) − m ∓ 1/2` (the nearest integer to `cβ^l r_l` on the box cell `e`).

The construction follows `CTermHyperTable.lean` and `CRankHyper.lean`, with the cover
modulus `D₀` as a parameter instead of the frame modulus.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotResidues

open GelfondSarnak.Pisot GelfondSarnak.PisotNumeration Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

variable {ι : Type} [Fintype ι]

/-- The exponent `n_l = R − l − J₀` of the chart at the level `l`. -/
def rpNl (B : CTermBox β) (s w l : ℕ) : ℕ := cTermR β s w - l - B.J₀

/-- The slopes of the box coordinate `y_{l,k}` (cover modulus `D₀`; after `CTermSetup.bw`). -/
def rpBw (D₀ : ℕ) (B : CTermBox β) (V : Fin (dimP β) → ι → ℝ) (s w l : ℕ) (k : Fin (dimP β)) :
    ι → ℝ :=
  fun i => (D₀ : ℝ) * (Amul^[rpNl B s w l] (fun k' => V k' i)) k

/-- The constant of the box coordinate `y_{l,k}` (after `CTermSetup.bc`). -/
def rpBc (D₀ : ℕ) (B : CTermBox β) (x0 : Fin (dimP β) → ℝ) (s w l : ℕ) (k : Fin (dimP β)) : ℝ :=
  (D₀ : ℝ) * (Amul^[rpNl B s w l] x0) k - B.P k

theorem rp_box_coord (D₀ : ℕ) (B : CTermBox β) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w l : ℕ) (θ : ι → ℝ) (k : Fin (dimP β)) :
    (D₀ : ℝ) * (Amul^[rpNl B s w l] (ctermXa x0 V θ)) k - B.P k =
      ∑ i, rpBw D₀ B V s w l k i * θ i + rpBc D₀ B x0 s w l k := by
  unfold rpBw rpBc
  rw [cterm_Amul_aff, mul_add, Finset.mul_sum]
  simp only [mul_assoc]
  ring

/-- The slopes of the chart remainder at the level `l` (after `CTermSetup.rw'`). -/
def rpRw (D₀ : ℕ) (B : CTermBox β) (V : Fin (dimP β) → ι → ℝ) (s w l : ℕ) : ι → ℝ :=
  fun i => -(β ^ B.J₀ * ∑ k, rpBw D₀ B V s w l k i * β ^ (k : ℕ))

/-- The constant of the chart remainder at the level `l` on the box cell `e`. -/
def rpRc (D₀ : ℕ) (B : CTermBox β) (t₀ : ℝ) (x0 : Fin (dimP β) → ℝ) (s w l : ℕ)
    (e : Fin (dimP β) → ℤ) : ℝ :=
  -(β ^ B.J₀ * (∑ k, (rpBc D₀ B x0 s w l k + B.P k - e k) * β ^ (k : ℕ) + t₀))

theorem rp_chartRem_aff (D₀ : ℕ) (B : CTermBox β) (t₀ : ℝ) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w l : ℕ) (θ : ι → ℝ) :
    chartRem β D₀ B.P B.J₀ t₀ (Amul^[rpNl B s w l] (ctermXa x0 V θ)) =
      cTermAff (rpRw D₀ B V s w l, rpRc D₀ B t₀ x0 s w l
        (boxVec D₀ B.P (Amul^[rpNl B s w l] (ctermXa x0 V θ)))) θ := by
  set e := boxVec D₀ B.P (Amul^[rpNl B s w l] (ctermXa x0 V θ))
  unfold chartRem cTermAff rpRw rpRc phys
  have hb : ∀ k, (D₀ : ℝ) * (Amul^[rpNl B s w l] (ctermXa x0 V θ)) k - (e k : ℝ) =
      ∑ i, rpBw D₀ B V s w l k i * θ i + rpBc D₀ B x0 s w l k + B.P k - e k := by
    intro k; rw [← rp_box_coord]; ring
  change -(β ^ B.J₀ * (∑ k, ((D₀ : ℝ) * (Amul^[rpNl B s w l] (ctermXa x0 V θ)) k -
      (e k : ℝ)) * β ^ (k : ℕ) + t₀)) = _
  simp only [hb]
  have e1 : ∀ k, (∑ i, rpBw D₀ B V s w l k i * θ i + rpBc D₀ B x0 s w l k + B.P k - (e k : ℝ)) *
      β ^ (k : ℕ) = ∑ i, rpBw D₀ B V s w l k i * θ i * β ^ (k : ℕ) +
        (rpBc D₀ B x0 s w l k + B.P k - e k) * β ^ (k : ℕ) := by
    intro k
    rw [show ∑ i, rpBw D₀ B V s w l k i * θ i * β ^ (k : ℕ) =
      (∑ i, rpBw D₀ B V s w l k i * θ i) * β ^ (k : ℕ) from (Finset.sum_mul _ _ _).symm]
    ring
  rw [Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_add_distrib, Finset.sum_comm]
  have e2 : ∑ i, ∑ k, rpBw D₀ B V s w l k i * θ i * β ^ (k : ℕ) =
      -(∑ i, -(∑ k, rpBw D₀ B V s w l k i * β ^ (k : ℕ)) * θ i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_mul, neg_neg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e2]
  have e3 : ∑ i, -(β ^ B.J₀ * ∑ k, rpBw D₀ B V s w l k i * β ^ (k : ℕ)) * θ i =
      β ^ B.J₀ * ∑ i, -(∑ k, rpBw D₀ B V s w l k i * β ^ (k : ℕ)) * θ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e3]
  ring

/-- The box hyperplanes at the levels `l < L_max`. -/
def rpFam1 (D₀ : ℕ) (B : CTermBox β) (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ)
    (s w Lmax : ℕ) : Finset ((ι → ℝ) × ℝ) :=
  (range Lmax).biUnion fun l => univ.biUnion fun k =>
    cTermBoxPlanes (rpBw D₀ B V s w l k) (rpBc D₀ B x0 s w l k) B.ε

/-- The possible box cells at the level `l`. -/
def rpFamE (D₀ : ℕ) (B : CTermBox β) (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ)
    (s w l : ℕ) : Finset (Fin (dimP β) → ℤ) :=
  Fintype.piFinset fun k => cTermWindow (rpBw D₀ B V s w l k) (rpBc D₀ B x0 s w l k)

/-- The rounding hyperplanes of `cβ^l r_{l,e}` at the levels `l < L_max`. -/
def rpFam2 (D₀ : ℕ) (B : CTermBox β) (t₀ c : ℝ) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w Lmax : ℕ) : Finset ((ι → ℝ) × ℝ) :=
  (range Lmax).biUnion fun l => (rpFamE D₀ B x0 V s w l).biUnion fun e =>
    cTermBoxPlanes (fun i => c * β ^ l * rpRw D₀ B V s w l i)
      (c * β ^ l * rpRc D₀ B t₀ x0 s w l e) 1

/-- The whole arrangement. -/
def rpFam (D₀ : ℕ) (B : CTermBox β) (t₀ c : ℝ) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w Lmax : ℕ) : Finset ((ι → ℝ) × ℝ) :=
  rpFam1 D₀ B x0 V s w Lmax ∪ rpFam2 D₀ B t₀ c x0 V s w Lmax

theorem rp_marker_iff (D₀ : ℕ) (B : CTermBox β) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w l : ℕ) (θ : ι → ℝ) :
    cTermMarkerTest B D₀ (cTermR β s w) l (ctermXa x0 V θ) ↔
      ∀ k, dZ (∑ i, rpBw D₀ B V s w l k i * θ i + rpBc D₀ B x0 s w l k) < B.ε := by
  unfold cTermMarkerTest boxTest
  simp only [← rp_box_coord]
  rfl

/-- Points with the same sign pattern on the box hyperplanes have the same markers and the same
lattice vectors at all levels `l < L_max`. -/
theorem rp_box_signs (D₀ : ℕ) (B : CTermBox β) (t₀ c : ℝ) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w Lmax : ℕ) {θ θ' : ι → ℝ} (hθ : θ ∈ cTermCube ι)
    (hθ' : θ' ∈ cTermCube ι)
    (hs : ∀ p ∈ rpFam D₀ B t₀ c x0 V s w Lmax,
      SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ')) (l : ℕ) (hl : l < Lmax) :
    (cTermMarkerTest B D₀ (cTermR β s w) l (ctermXa x0 V θ) ↔
      cTermMarkerTest B D₀ (cTermR β s w) l (ctermXa x0 V θ')) ∧
    boxVec D₀ B.P (Amul^[rpNl B s w l] (ctermXa x0 V θ)) =
      boxVec D₀ B.P (Amul^[rpNl B s w l] (ctermXa x0 V θ')) := by
  have hs1 : ∀ k, ∀ p ∈ cTermBoxPlanes (rpBw D₀ B V s w l k) (rpBc D₀ B x0 s w l k) B.ε,
      SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ') := by
    intro k p hp
    refine hs p (Finset.mem_union_left _ ?_)
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hl,
      Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hp⟩⟩
  have hbox := fun k => cterm_box_signs (rpBw D₀ B V s w l k) (rpBc D₀ B x0 s w l k)
    B.ε hθ hθ' (hs1 k)
  refine ⟨?_, ?_⟩
  · rw [rp_marker_iff, rp_marker_iff]
    exact forall_congr' fun k => (hbox k).2
  · funext k
    unfold boxVec
    rw [rp_box_coord, rp_box_coord]
    exact (hbox k).1

theorem rp_resMarkers_signs (D₀ : ℕ) (B : CTermBox β) (t₀ c : ℝ) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w : ℕ) {θ θ' : ι → ℝ} (hθ : θ ∈ cTermCube ι)
    (hθ' : θ' ∈ cTermCube ι)
    (hs : ∀ p ∈ rpFam D₀ B t₀ c x0 V s w (cTermR β s w + 1),
      SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ')) :
    resMarkers β B D₀ s w (ctermXa x0 V θ) = resMarkers β B D₀ s w (ctermXa x0 V θ') := by
  classical
  unfold resMarkers
  refine Finset.filter_congr fun l hl => ?_
  have hlR : l < cTermR β s w + 1 := by
    unfold resBand at hl
    rw [mem_filter, mem_Icc] at hl
    omega
  exact (rp_box_signs D₀ B t₀ c x0 V s w _ hθ hθ' hs l hlR).1

/-- Paper: c:rank-resonance (proof). Points with the same sign pattern on the arrangement have
the same markers and the same rank reading. -/
theorem rp_rank_signs (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) (c : ℝ) (B : CTermBox β) (t₀ : ℝ)
    (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (s w : ℕ) {θ θ' : ι → ℝ}
    (hθ : θ ∈ cTermCube ι) (hθ' : θ' ∈ cTermCube ι)
    (hs : ∀ p ∈ rpFam (resonanceD β) B t₀ c x0 V s w (cTermR β s w + 1),
      SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ')) :
    resMarkers β B (resonanceD β) s w (ctermXa x0 V θ) =
        resMarkers β B (resonanceD β) s w (ctermXa x0 V θ') ∧
      rankReadZ β mu bstar c B t₀ s w (ctermXa x0 V θ) =
        rankReadZ β mu bstar c B t₀ s w (ctermXa x0 V θ') := by
  set D := resonanceD β
  have hmk := rp_resMarkers_signs D B t₀ c x0 V s w hθ hθ' hs
  refine ⟨hmk, ?_⟩
  unfold rankReadZ
  rw [← hmk]
  by_cases hne : (resMarkers β B D s w (ctermXa x0 V θ)).Nonempty
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false hne)]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hne), ite_eq_left_of_eq_true _ _ (eq_true hne)]
  have hfirst : resFirst β B D s w (ctermXa x0 V θ) = resFirst β B D s w (ctermXa x0 V θ') := by
    unfold resFirst; rw [hmk]
  set l := resFirst β B D s w (ctermXa x0 V θ) with hl
  obtain ⟨-, hlJ, -⟩ := rk_first_mem B D s w _ hne
  rw [← hl] at hlJ
  have hlR : l < cTermR β s w + 1 := by omega
  obtain ⟨-, hbv⟩ := rp_box_signs D B t₀ c x0 V s w _ hθ hθ' hs l hlR
  have hcp : resChartPt β B D s w (ctermXa x0 V θ) = Amul^[rpNl B s w l] (ctermXa x0 V θ) := rfl
  have hcp' : resChartPt β B D s w (ctermXa x0 V θ') =
      Amul^[rpNl B s w l] (ctermXa x0 V θ') := by
    unfold resChartPt rpNl; rw [← hfirst]
  set e := boxVec D B.P (Amul^[rpNl B s w l] (ctermXa x0 V θ)) with he
  have he' : boxVec D B.P (Amul^[rpNl B s w l] (ctermXa x0 V θ')) = e := hbv.symm
  -- the remainder and its nearest-integer reading
  have hrem : resRem β B t₀ D s w (ctermXa x0 V θ) =
      cTermAff (rpRw D B V s w l, rpRc D B t₀ x0 s w l e) θ := by
    unfold resRem; rw [hcp, rp_chartRem_aff]
  have hrem' : resRem β B t₀ D s w (ctermXa x0 V θ') =
      cTermAff (rpRw D B V s w l, rpRc D B t₀ x0 s w l e) θ' := by
    unfold resRem; rw [hcp', rp_chartRem_aff, he']
  have heE : e ∈ rpFamE D B x0 V s w l := by
    rw [rpFamE, Fintype.mem_piFinset]
    intro k
    rw [he]
    unfold boxVec
    rw [rp_box_coord]
    exact cterm_round_mem_window _ _ hθ
  have hs2 : ∀ p ∈ cTermBoxPlanes (fun i => c * β ^ l * rpRw D B V s w l i)
      (c * β ^ l * rpRc D B t₀ x0 s w l e) 1,
      SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ') := by
    intro p hp
    refine hs p (Finset.mem_union_right _ ?_)
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hlR,
      Finset.mem_biUnion.2 ⟨e, heE, hp⟩⟩
  have hround := (cterm_box_signs (fun i => c * β ^ l * rpRw D B V s w l i)
    (c * β ^ l * rpRc D B t₀ x0 s w l e) 1 hθ hθ' hs2).1
  have hlin : ∀ t : ι → ℝ, c * β ^ l * cTermAff (rpRw D B V s w l, rpRc D B t₀ x0 s w l e) t =
      ∑ i, (fun i => c * β ^ l * rpRw D B V s w l i) i * t i +
        c * β ^ l * rpRc D B t₀ x0 s w l e := by
    intro t
    unfold cTermAff
    rw [mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  have hR : round (c * β ^ l * resRem β B t₀ D s w (ctermXa x0 V θ)) =
      round (c * β ^ l * resRem β B t₀ D s w (ctermXa x0 V θ')) := by
    rw [hrem, hrem', hlin, hlin]
    exact hround
  have hlow : rankResLow β mu bstar c l (resRem β B t₀ D s w (ctermXa x0 V θ)) =
      rankResLow β mu bstar c l (resRem β B t₀ D s w (ctermXa x0 V θ')) := by
    unfold rankResLow
    rw [hR]
  have hhigh : resHigh β B t₀ D s w (ctermXa x0 V θ) = resHigh β B t₀ D s w (ctermXa x0 V θ') := by
    unfold resHigh
    rw [hcp, hcp', ← he, he']
  rw [← hfirst, hlow, hhigh]

/-! ### Counting the hyperplanes -/

theorem rp_fam1_card (D₀ : ℕ) (B : CTermBox β) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w Lmax : ℕ) (W : ℝ)
    (hW : ∀ l < Lmax, ∀ k, ∑ i, |rpBw D₀ B V s w l k i| ≤ W) :
    ((rpFam1 D₀ B x0 V s w Lmax).card : ℝ) ≤ Lmax * (dimP β * (4 * (2 * W + 7))) := by
  unfold rpFam1
  have h1 : ((((range Lmax).biUnion fun l => univ.biUnion fun k =>
      cTermBoxPlanes (rpBw D₀ B V s w l k) (rpBc D₀ B x0 s w l k) B.ε).card : ℕ) : ℝ) ≤
      ∑ l ∈ range Lmax, ∑ k : Fin (dimP β),
        ((cTermBoxPlanes (rpBw D₀ B V s w l k) (rpBc D₀ B x0 s w l k) B.ε).card : ℝ) := by
    exact_mod_cast card_biUnion_le.trans (Finset.sum_le_sum fun l _ => card_biUnion_le)
  refine h1.trans ?_
  calc _ ≤ ∑ _l ∈ range Lmax, ∑ _k : Fin (dimP β), (4 * (2 * W + 7)) := by
        refine Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun k _ => ?_
        refine (cterm_boxPlanes_card _ _ _).trans ?_
        have := hW l (Finset.mem_range.1 hl) k
        linarith
    _ = _ := by simp [Finset.sum_const, card_range]

theorem rp_famE_card (D₀ : ℕ) (B : CTermBox β) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w l : ℕ) (W : ℝ)
    (hW : ∀ k, ∑ i, |rpBw D₀ B V s w l k i| ≤ W) :
    ((rpFamE D₀ B x0 V s w l).card : ℝ) ≤ (2 * W + 7) ^ dimP β := by
  unfold rpFamE
  rw [Fintype.card_piFinset]
  push_cast
  calc _ ≤ ∏ _k : Fin (dimP β), (2 * W + 7) :=
        Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ =>
          (cterm_window_card _ _).trans (by linarith [hW k])
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem rp_fam2_card (D₀ : ℕ) (B : CTermBox β) (t₀ c : ℝ) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) (s w Lmax : ℕ) (W W' : ℝ)
    (hW : ∀ l < Lmax, ∀ k, ∑ i, |rpBw D₀ B V s w l k i| ≤ W)
    (hW' : ∀ l < Lmax, ∑ i, |c * β ^ l * rpRw D₀ B V s w l i| ≤ W') :
    ((rpFam2 D₀ B t₀ c x0 V s w Lmax).card : ℝ) ≤
      Lmax * ((2 * W + 7) ^ dimP β * (4 * (2 * W' + 7))) := by
  unfold rpFam2
  have h1 : ((((range Lmax).biUnion fun l => (rpFamE D₀ B x0 V s w l).biUnion fun e =>
      cTermBoxPlanes (fun i => c * β ^ l * rpRw D₀ B V s w l i)
        (c * β ^ l * rpRc D₀ B t₀ x0 s w l e) 1).card : ℕ) : ℝ) ≤
      ∑ l ∈ range Lmax, ∑ e ∈ rpFamE D₀ B x0 V s w l,
        ((cTermBoxPlanes (fun i => c * β ^ l * rpRw D₀ B V s w l i)
          (c * β ^ l * rpRc D₀ B t₀ x0 s w l e) 1).card : ℝ) := by
    exact_mod_cast card_biUnion_le.trans (Finset.sum_le_sum fun l _ => card_biUnion_le)
  refine h1.trans ?_
  calc _ ≤ ∑ _l ∈ range Lmax, (2 * W + 7) ^ dimP β * (4 * (2 * W' + 7)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' := Finset.mem_range.1 hl
        calc _ ≤ ∑ _e ∈ rpFamE D₀ B x0 V s w l, (4 * (2 * W' + 7)) :=
              Finset.sum_le_sum fun e _ => (cterm_boxPlanes_card _ _ _).trans
                (by linarith [hW' l hl'])
          _ = ((rpFamE D₀ B x0 V s w l).card : ℝ) * (4 * (2 * W' + 7)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := by
              have h0 : 0 ≤ 4 * (2 * W' + 7) := by
                have : 0 ≤ ∑ i, |c * β ^ l * rpRw D₀ B V s w l i| := by positivity
                linarith [hW' l hl']
              exact mul_le_mul_of_nonneg_right (rp_famE_card D₀ B x0 V s w l W (hW l hl')) h0
    _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]

/-- The slope bound `∑_i |bw_{l,k,i}| ≤ |ι| D₀ A₀^R V_max` (after `CTermSetup.bw_le`). -/
theorem rp_bw_le (D₀ : ℕ) (B : CTermBox β) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hA : ∀ (n : ℕ) (l : Fin (dimP β) → ℝ) (r : ℝ),
      (∀ k, |l k| ≤ r) → ∀ j, |(Amul^[n] l) j| ≤ A₀ ^ n * r)
    (V : Fin (dimP β) → ι → ℝ) (Vmax : ℝ) (hVm : 0 ≤ Vmax) (hV : ∀ k i, |V k i| ≤ Vmax)
    (s w l : ℕ) (k : Fin (dimP β)) :
    ∑ i, |rpBw D₀ B V s w l k i| ≤ Fintype.card ι * (D₀ * (A₀ ^ cTermR β s w * Vmax)) := by
  calc _ ≤ ∑ _i : ι, ((D₀ : ℝ) * (A₀ ^ cTermR β s w * Vmax)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold rpBw
        rw [abs_mul, Nat.abs_cast]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (hA _ _ Vmax (fun k' => hV k' i) k).trans ?_
        refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA₀ ?_) hVm
        unfold rpNl; omega
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The slope bound of the rounding hyperplanes. -/
theorem rp_rw_le (D₀ : ℕ) (B : CTermBox β) (hβ : 1 ≤ β) {c : ℝ} (hc : 0 ≤ c)
    (V : Fin (dimP β) → ι → ℝ) (s w l : ℕ) (hl : l ≤ cTermR β s w) (W : ℝ)
    (hW : ∀ k, ∑ i, |rpBw D₀ B V s w l k i| ≤ W) :
    ∑ i, |c * β ^ l * rpRw D₀ B V s w l i| ≤
      (c * β ^ (B.J₀ + dimP β) * dimP β) * β ^ cTermR β s w * W := by
  have hβ0 : 0 ≤ β := by linarith
  have hk : ∀ k : Fin (dimP β), β ^ (k : ℕ) ≤ β ^ dimP β :=
    fun k => pow_le_pow_right₀ hβ k.2.le
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans
    (hW ⟨0, by rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)⟩)
  have h1 : ∀ i, |rpRw D₀ B V s w l i| ≤
      β ^ B.J₀ * (β ^ dimP β * ∑ k, |rpBw D₀ B V s w l k i|) := by
    intro i
    unfold rpRw
    rw [abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hβ0 _)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0 _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0 _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hk k) (abs_nonneg _)
  have hcl : 0 ≤ c * β ^ l := by positivity
  calc ∑ i, |c * β ^ l * rpRw D₀ B V s w l i|
      = c * β ^ l * ∑ i, |rpRw D₀ B V s w l i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg hcl]
    _ ≤ c * β ^ l * ∑ i, β ^ B.J₀ * (β ^ dimP β * ∑ k, |rpBw D₀ B V s w l k i|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h1 i) hcl
    _ = c * β ^ l * (β ^ B.J₀ * (β ^ dimP β * ∑ k, ∑ i, |rpBw D₀ B V s w l k i|)) := by
        rw [Finset.sum_comm, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ c * β ^ l * (β ^ B.J₀ * (β ^ dimP β * ∑ _k : Fin (dimP β), W)) := by
        gcongr with k
        exact hW k
    _ = c * β ^ l * (β ^ B.J₀ * (β ^ dimP β * (dimP β * W))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ c * β ^ cTermR β s w * (β ^ B.J₀ * (β ^ dimP β * (dimP β * W))) := by
        gcongr
    _ = _ := by rw [pow_add]; ring

omit [Fact (IsIntegral ℤ β)] in
/-- The numeric bound of the arrangement size. -/
theorem rp_card_bound (hβ : 1 < β) (d A3 : ℕ) (hd : 1 ≤ d) {Γ K0 K3 : ℝ} (hΓ : 1 ≤ Γ)
    (hK0 : 0 ≤ K0) (hK3 : 0 ≤ K3) :
    ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w →
      ((A3 * w + w + 1 : ℕ) : ℝ) * (d * (4 * (2 * (K0 * Γ ^ w) + 7))) +
        ((A3 * w + w + 1 : ℕ) : ℝ) * ((2 * (K0 * Γ ^ w) + 7) ^ d *
          (4 * (2 * (K3 * Γ ^ w * (K0 * Γ ^ w)) + 7))) ≤ (β ^ w) ^ C := by
  set Λ : ℝ := 2 ^ (A3 + 2) * Γ ^ (d + 2) with hΛ
  set K : ℝ := d * (4 * (2 * K0 + 7)) + (2 * K0 + 7) ^ d * (4 * (2 * (K3 * K0) + 7)) with hK
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ d * (4 * (2 * K0 + 7)) := by nlinarith
    have h2 : 0 ≤ (2 * K0 + 7) ^ d * (4 * (2 * (K3 * K0) + 7)) := by positivity
    linarith
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hΓ)
  obtain ⟨C, hC⟩ := cterm_geo_bound hβ hK1 hΛ1
  refine ⟨C, fun w hw => le_trans ?_ (hC w hw)⟩
  have hL : ((A3 * w + w + 1 : ℕ) : ℝ) ≤ (2 ^ (A3 + 2)) ^ w := by
    refine (cterm_le_two_pow _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hΓw : 1 ≤ Γ ^ w := one_le_pow₀ hΓ
  have hW1 : 2 * (K0 * Γ ^ w) + 7 ≤ (2 * K0 + 7) * Γ ^ w := by nlinarith
  have hW2 : 2 * (K3 * Γ ^ w * (K0 * Γ ^ w)) + 7 ≤ (2 * (K3 * K0) + 7) * (Γ ^ w) ^ 2 := by
    have : 1 ≤ (Γ ^ w) ^ 2 := one_le_pow₀ hΓw
    have e : K3 * Γ ^ w * (K0 * Γ ^ w) = K3 * K0 * (Γ ^ w) ^ 2 := by ring
    rw [e]
    nlinarith [mul_nonneg hK3 hK0]
  have hLnn : (0 : ℝ) ≤ ((A3 * w + w + 1 : ℕ) : ℝ) := by positivity
  have hΛw : Λ ^ w = (2 ^ (A3 + 2)) ^ w * (Γ ^ w) ^ (d + 2) := by
    rw [hΛ, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (d + 2) w]
  have hΓd : Γ ^ w ≤ (Γ ^ w) ^ (d + 2) := le_self_pow₀ hΓw (by omega)
  have t1 : ((A3 * w + w + 1 : ℕ) : ℝ) * (d * (4 * (2 * (K0 * Γ ^ w) + 7))) ≤
      d * (4 * (2 * K0 + 7)) * Λ ^ w := by
    calc _ ≤ (2 ^ (A3 + 2)) ^ w * (d * (4 * ((2 * K0 + 7) * Γ ^ w))) := by gcongr
      _ = d * (4 * (2 * K0 + 7)) * ((2 ^ (A3 + 2)) ^ w * Γ ^ w) := by ring
      _ ≤ d * (4 * (2 * K0 + 7)) * Λ ^ w := by
          rw [hΛw]
          gcongr
  have t2 : ((A3 * w + w + 1 : ℕ) : ℝ) * ((2 * (K0 * Γ ^ w) + 7) ^ d *
        (4 * (2 * (K3 * Γ ^ w * (K0 * Γ ^ w)) + 7))) ≤
      (2 * K0 + 7) ^ d * (4 * (2 * (K3 * K0) + 7)) * Λ ^ w := by
    have h0 : 0 ≤ 2 * (K0 * Γ ^ w) + 7 := by positivity
    calc _ ≤ (2 ^ (A3 + 2)) ^ w * (((2 * K0 + 7) * Γ ^ w) ^ d *
          (4 * ((2 * (K3 * K0) + 7) * (Γ ^ w) ^ 2))) := by gcongr
      _ = (2 * K0 + 7) ^ d * (4 * (2 * (K3 * K0) + 7)) *
          ((2 ^ (A3 + 2)) ^ w * (Γ ^ w) ^ (d + 2)) := by rw [mul_pow]; ring
      _ = _ := by rw [hΛw]
  calc _ ≤ d * (4 * (2 * K0 + 7)) * Λ ^ w +
        (2 * K0 + 7) ^ d * (4 * (2 * (K3 * K0) + 7)) * Λ ^ w := add_le_add t1 t2
    _ = K * Λ ^ w := by rw [hK]; ring

/-- Paper: c:rank-resonance (proof) with c:ray-tori. On the common torus, every function of the
markers and the rank reading is constant off at most `H^C` affine hyperplanes, `H = β^w`,
uniformly in the class, the shifts, the denominator `M` and the coefficient vectors with
bounded entries. -/
theorem rp_rank_piecewise (hP : IsPisot β) (mu : ℝ → ℕ) (bstar : ℝ → ℕ → ℤ) {c : ℝ}
    (hc : 0 ≤ c) (B : CTermBox β) (t₀ : ℝ) (s : ℕ) (Csize Amax : ℝ) (hAmax : 0 ≤ Amax) :
    ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (a : Fin (dimP β) → ℤ)
      (U : Fin (dimP β) → Fin (dimP β - 1) → ℤ),
      (∀ k p, |(U k p : ℝ)| ≤ Csize * β ^ (2 * cTermR β s w)) →
      ∀ (A : Fin s → ℤ), (∀ l, |(A l : ℝ)| ≤ Amax) →
      ∀ (M' : ℕ) (vu vj : ℤ) (F : Finset ℕ → ZMod (resonanceD β) → ℂ),
        CTermPiecewise (fun t => F
          (resMarkers β B (resonanceD β) s w (cTermTorusPt a U M' vu vj A t))
          (rankReadZ β mu bstar c B t₀ s w (cTermTorusPt a U M' vu vj A t))) ((β ^ w) ^ C) := by
  have hβ : 1 < β := hP.2.1
  have hd : 1 ≤ dimP β := by
    rw [dimP_eq]; exact minpoly.natDegree_pos (Fact.out : IsIntegral ℤ β)
  obtain ⟨A₀, hA₀1, hA₀⟩ := Amul_iterate_abs_le (β := β)
  set D := resonanceD β
  set K0 : ℝ := ((s * (dimP β - 1) : ℕ) : ℝ) * (D * (|Csize| * Amax)) with hK0
  set G : ℝ := A₀ * β ^ 2 with hG
  have hG1 : 1 ≤ G := by
    rw [hG]; have : 1 ≤ β ^ 2 := one_le_pow₀ hβ.le; nlinarith
  have hβG : β ≤ G := by
    rw [hG]
    have h1 : β ≤ β ^ 2 := by nlinarith
    nlinarith
  set Γ : ℝ := G ^ (cTermA3 β s + 1) with hΓ
  have hΓ1 : 1 ≤ Γ := one_le_pow₀ hG1
  set K3 : ℝ := c * β ^ (B.J₀ + dimP β) * dimP β with hK3
  have hK00 : 0 ≤ K0 := by positivity
  have hK30 : 0 ≤ K3 := by positivity
  obtain ⟨C, hC⟩ := rp_card_bound hβ (dimP β) (cTermA3 β s) hd hΓ1 hK00 hK30
  refine ⟨C, fun w hw a U hUb A hAb M' vu vj F => ?_⟩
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
  set W : ℝ := (Fintype.card (Fin s × Fin (dimP β - 1)) : ℝ) * (D * (A₀ ^ R * Vmax)) with hW
  have hWb : ∀ l k, ∑ i, |rpBw D B Vv s w l k i| ≤ W := fun l k =>
    rp_bw_le D B hA₀1 hA₀ Vv Vmax hVm0 hVb s w l k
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
  have hW'b : ∀ l < R + 1, ∑ i, |c * β ^ l * rpRw D B Vv s w l i| ≤ K3 * Γ ^ w * W := by
    intro l hl
    refine (rp_rw_le D B hβ.le hc Vv s w l (by omega) W (hWb l)).trans ?_
    rw [← hK3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβR hK30) hW0
  refine cterm_piecewise_of_signs _ (rpFam D B t₀ c x0 Vv s w (R + 1)) _ ?_
    fun θ hθ θ' hθ' hs => by
      obtain ⟨h1, h2⟩ := rp_rank_signs mu bstar c B t₀ x0 Vv s w hθ hθ' hs
      rw [h1, h2]
  have hcard : ((rpFam D B t₀ c x0 Vv s w (R + 1)).card : ℝ) ≤
      ((rpFam1 D B x0 Vv s w (R + 1)).card : ℝ) + (rpFam2 D B t₀ c x0 Vv s w (R + 1)).card := by
    exact_mod_cast Finset.card_union_le _ _
  have h1 := rp_fam1_card D B x0 Vv s w (R + 1) W fun l _ k => hWb l k
  have h2 := rp_fam2_card D B t₀ c x0 Vv s w (R + 1) W (K3 * Γ ^ w * W) (fun l _ k => hWb l k)
    hW'b
  have hR1 : ((R + 1 : ℕ) : ℝ) = ((cTermA3 β s * w + w + 1 : ℕ) : ℝ) := by
    rw [hRw]; push_cast; ring
  rw [hR1] at h1 h2
  have := hC w hw
  rw [hWeq] at h1 h2
  linarith

end GelfondSarnak.PisotResidues
