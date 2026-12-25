import GelfondSarnak.PisotNumeration.CTermHyper
import GelfondSarnak.PisotNumeration.CTermTableCongr
import GelfondSarnak.Pisot.QuotientLift

/-!
# The terminal tables are constant off a hyperplane arrangement

Paper, Lemma `c:ray-tori` (hyperplane statement): along an affine family
`x(θ) = x₀ + ∑_ι θ_ι V_ι` the terminal table `𝒯_{U,t,w}(x(θ))` is determined by the signs of
the affine functions

* `y_{l,k}(θ) − m ∓ 1/2`, `y_{l,k}(θ) − m ∓ ε` (box tests and lattice vectors of the boxes at the
  levels `l < L_max`, `y_{l,k} = D₀(A^{R−l−J₀}x(θ))_k − P_k`, `m` in the integer window of
  `y_{l,k}` on the cube),
* `r_{l,e}(θ) + j/(cβ^l) − q` (the chart remainder at `l` on the box cell `e`, `j ≤ h₀`, `q` a
  digit cut of depth `l`, or `q ∈ {0, 1}`),

and their number is at most
`L_max·d·4(2W + 7) + L_max(2W + 7)^d(h₀ + 1)((⌊β⌋₊ + 3)^{L_max} + 2)`, `W` a bound for the slopes.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata Finset

variable {β : ℝ} [Fact (IsIntegral ℤ β)] {S : Type} [Fintype S] [DecidableEq S]

variable {ι : Type} [Fintype ι]

/-- The affine family `x(θ) = x₀ + ∑_ι θ_ι V_ι`. -/
def ctermXa (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (θ : ι → ℝ) :
    Fin (dimP β) → ℝ :=
  fun k => x0 k + ∑ i, V k i * θ i

/-- `A^n` as a linear map. -/
def ctermAL (n : ℕ) : (Fin (dimP β) → ℝ) →ₗ[ℝ] (Fin (dimP β) → ℝ) where
  toFun := Amul^[n]
  map_add' x y := Amul_iterate_add x y n
  map_smul' a x := Amul_iterate_smul a x n

theorem cterm_Amul_aff (n : ℕ) (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (θ : ι → ℝ)
    (k : Fin (dimP β)) :
    (Amul^[n] (ctermXa x0 V θ)) k =
      (Amul^[n] x0) k + ∑ i, (Amul^[n] (fun k' => V k' i)) k * θ i := by
  have e : ctermXa x0 V θ = x0 + ∑ i, θ i • (fun k' => V k' i) := by
    funext k'
    simp only [ctermXa, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have h := congrFun (congrArg (ctermAL (β := β) n) e) k
  change (Amul^[n] (ctermXa x0 V θ)) k = _ at h
  rw [h, map_add, map_sum]
  simp only [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => mul_comm _ _)

namespace CTermSetup

variable {M : Automaton (⌊β⌋₊ + 1) S} (St : CTermSetup β M)

/-- The exponent `n_l = R − l − J₀` of the chart at the level `l`. -/
def nl (w l : ℕ) : ℕ := St.R w - l - St.B.J₀

/-- The slopes of the box coordinate `y_{l,k}`. -/
def bw (V : Fin (dimP β) → ι → ℝ) (w l : ℕ) (k : Fin (dimP β)) : ι → ℝ :=
  fun i => (St.D0 : ℝ) * (Amul^[St.nl w l] (fun k' => V k' i)) k

/-- The constant of the box coordinate `y_{l,k}`. -/
def bc (x0 : Fin (dimP β) → ℝ) (w l : ℕ) (k : Fin (dimP β)) : ℝ :=
  (St.D0 : ℝ) * (Amul^[St.nl w l] x0) k - St.B.P k

theorem box_coord (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w l : ℕ) (θ : ι → ℝ)
    (k : Fin (dimP β)) :
    (St.D0 : ℝ) * (St.chartPt w l (ctermXa x0 V θ)) k - St.B.P k =
      ∑ i, St.bw V w l k i * θ i + St.bc x0 w l k := by
  unfold chartPt bw bc
  rw [show St.R w - l - St.B.J₀ = St.nl w l from rfl, cterm_Amul_aff, mul_add, Finset.mul_sum]
  simp only [mul_assoc]
  ring

/-- The slopes of the chart remainder at the level `l`. -/
def rw' (V : Fin (dimP β) → ι → ℝ) (w l : ℕ) : ι → ℝ :=
  fun i => -(β ^ St.B.J₀ * ∑ k, St.bw V w l k i * β ^ (k : ℕ))

/-- The constant of the chart remainder at the level `l` on the box cell `e`. -/
def rc (x0 : Fin (dimP β) → ℝ) (w l : ℕ) (e : Fin (dimP β) → ℤ) : ℝ :=
  -(β ^ St.B.J₀ * (∑ k, (St.bc x0 w l k + St.B.P k - e k) * β ^ (k : ℕ) + St.t₀))

theorem chartR_aff (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w l : ℕ) (θ : ι → ℝ) :
    St.chartR w l (ctermXa x0 V θ) =
      cTermAff (St.rw' V w l, St.rc x0 w l (boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ))))
        θ := by
  unfold chartR chartRem cTermAff rw' rc phys
  simp only
  have hb : ∀ k, (St.D0 : ℝ) * (St.chartPt w l (ctermXa x0 V θ)) k -
      (boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ)) k : ℝ) =
      ∑ i, St.bw V w l k i * θ i + St.bc x0 w l k + St.B.P k -
        boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ)) k := by
    intro k; rw [← box_coord]; ring
  set e := boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ))
  change -(β ^ St.B.J₀ * (∑ k, ((St.D0 : ℝ) * (St.chartPt w l (ctermXa x0 V θ)) k -
      (e k : ℝ)) * β ^ (k : ℕ) + St.t₀)) = _
  simp only [hb]
  have e1 : ∀ k, (∑ i, St.bw V w l k i * θ i + St.bc x0 w l k + St.B.P k - (e k : ℝ)) *
      β ^ (k : ℕ) = ∑ i, St.bw V w l k i * θ i * β ^ (k : ℕ) +
        (St.bc x0 w l k + St.B.P k - e k) * β ^ (k : ℕ) := by
    intro k
    rw [show ∑ i, St.bw V w l k i * θ i * β ^ (k : ℕ) = (∑ i, St.bw V w l k i * θ i) * β ^ (k : ℕ)
      from (Finset.sum_mul _ _ _).symm]
    ring
  rw [Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_add_distrib, Finset.sum_comm]
  have e2 : ∑ i, ∑ k, St.bw V w l k i * θ i * β ^ (k : ℕ) =
      -(∑ i, -(∑ k, St.bw V w l k i * β ^ (k : ℕ)) * θ i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_mul, neg_neg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e2]
  have e3 : ∑ i, -(β ^ St.B.J₀ * ∑ k, St.bw V w l k i * β ^ (k : ℕ)) * θ i =
      β ^ St.B.J₀ * ∑ i, -(∑ k, St.bw V w l k i * β ^ (k : ℕ)) * θ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e3]
  ring

/-- The box hyperplanes at all levels `l < L_max`. -/
def fam1 (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w Lmax : ℕ) :
    Finset ((ι → ℝ) × ℝ) :=
  (range Lmax).biUnion fun l => univ.biUnion fun k =>
    cTermBoxPlanes (St.bw V w l k) (St.bc x0 w l k) St.B.ε

/-- The possible box cells at the level `l`. -/
def famE (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w l : ℕ) :
    Finset (Fin (dimP β) → ℤ) :=
  Fintype.piFinset fun k => cTermWindow (St.bw V w l k) (St.bc x0 w l k)

/-- The remainder hyperplanes at all levels `l < L_max`. -/
def fam2 (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w Lmax : ℕ) :
    Finset ((ι → ℝ) × ℝ) :=
  (range Lmax).biUnion fun l => (St.famE x0 V w l).biUnion fun e =>
    (range (St.h₀ + 1) ×ˢ (cTermCuts β l ∪ {0, 1})).image fun jq =>
      (St.rw' V w l, St.rc x0 w l e + (jq.1 : ℝ) / (St.c * β ^ l) - jq.2)

/-- The whole arrangement. -/
def fam (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w Lmax : ℕ) :
    Finset ((ι → ℝ) × ℝ) :=
  St.fam1 x0 V w Lmax ∪ St.fam2 x0 V w Lmax

theorem marker_iff (x0 : Fin (dimP β) → ℝ) (V : Fin (dimP β) → ι → ℝ) (w l : ℕ)
    (θ : ι → ℝ) :
    cTermMarkerTest St.B St.D0 (St.R w) l (ctermXa x0 V θ) ↔
      ∀ k, dZ (∑ i, St.bw V w l k i * θ i + St.bc x0 w l k) < St.B.ε := by
  unfold cTermMarkerTest boxTest
  simp only [← box_coord]
  rfl

open Classical in
/-- Paper: c:ray-tori (proof). Points with the same sign pattern on the arrangement have the
same table value. -/
theorem table_signs (hβ : 1 < β) (hc : 0 < St.c) (tab : TermTable β S St.h₀)
    (U : Finset (S → S)) (t w : ℕ) (hw : 1 ≤ w) (x0 : Fin (dimP β) → ℝ)
    (V : Fin (dimP β) → ι → ℝ) {θ θ' : ι → ℝ} (hθ : θ ∈ cTermCube ι) (hθ' : θ' ∈ cTermCube ι)
    (hs : ∀ p ∈ St.fam x0 V w (cTermA3 β St.s * w + w + 1),
      SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ')) :
    St.table tab U t w (ctermXa x0 V θ) = St.table tab U t w (ctermXa x0 V θ') := by
  set Lmax := cTermA3 β St.s * w + w + 1 with hLmax
  have hs1 : ∀ l < Lmax, ∀ k, ∀ p ∈ cTermBoxPlanes (St.bw V w l k) (St.bc x0 w l k) St.B.ε,
      SignType.sign (cTermAff p θ) = SignType.sign (cTermAff p θ') := by
    intro l hl k p hp
    refine hs p (Finset.mem_union_left _ ?_)
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hl,
      Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hp⟩⟩
  have hbox := fun l (hl : l < Lmax) k => cterm_box_signs (St.bw V w l k) (St.bc x0 w l k)
    St.B.ε hθ hθ' (hs1 l hl k)
  have hmk : ∀ l < Lmax, (cTermMarkerTest St.B St.D0 (St.R w) l (ctermXa x0 V θ) ↔
      cTermMarkerTest St.B St.D0 (St.R w) l (ctermXa x0 V θ')) := by
    intro l hl
    rw [marker_iff, marker_iff]
    exact forall_congr' fun k => (hbox l hl k).2
  have hbv : ∀ l < Lmax, boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ)) =
      boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ')) := by
    intro l hl
    funext k
    unfold boxVec
    rw [box_coord, box_coord]
    exact (hbox l hl k).1
  have hA3 : 1 ≤ cTermA3 β St.s := Nat.one_le_iff_ne_zero.mpr (by unfold cTermA3; positivity)
  have hlow : ∀ l ∈ cTermLowerBand β St.s w, l < Lmax := by
    intro l hl
    unfold cTermLowerBand at hl
    rw [Finset.mem_Icc] at hl
    have : w / 5 ≤ w := Nat.div_le_self _ _
    omega
  have hupb : ∀ l ∈ cTermUpperBand β St.B.J₀ St.s w, l < Lmax ∧ 1 ≤ l := by
    intro l hl
    unfold cTermUpperBand at hl
    rw [Finset.mem_filter, Finset.mem_Icc] at hl
    have : cTermA3 β St.s ≤ cTermA3 β St.s * w := Nat.le_mul_of_pos_right _ hw
    omega
  have hL : St.lowerSet w (ctermXa x0 V θ) = St.lowerSet w (ctermXa x0 V θ') := by
    unfold lowerSet
    exact Finset.filter_congr fun l hl => hmk l (hlow l hl)
  have hU : St.upperSet w (ctermXa x0 V θ) = St.upperSet w (ctermXa x0 V θ') := by
    unfold upperSet
    exact Finset.filter_congr fun l hl => hmk l (hupb l hl).1
  -- the remainder hyperplanes at an upper marker
  have hrem : ∀ l ∈ St.upperSet w (ctermXa x0 V θ), ∀ j ≤ St.h₀,
      ∀ q ∈ cTermCuts β l ∪ {0, 1},
      SignType.sign (St.chartR w l (ctermXa x0 V θ) + (j : ℝ) / (St.c * β ^ l) - q) =
        SignType.sign (St.chartR w l (ctermXa x0 V θ') + (j : ℝ) / (St.c * β ^ l) - q) := by
    intro l hl j hj q hq
    have hlu : l ∈ cTermUpperBand β St.B.J₀ St.s w := (Finset.mem_filter.1 hl).1
    have hlL := (hupb l hlu).1
    set e := boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ)) with he
    have he' : boxVec St.D0 St.B.P (St.chartPt w l (ctermXa x0 V θ')) = e := (hbv l hlL).symm
    have heE : e ∈ St.famE x0 V w l := by
      rw [famE, Fintype.mem_piFinset]
      intro k
      rw [he]
      unfold boxVec
      rw [box_coord]
      exact cterm_round_mem_window _ _ hθ
    have hp := hs (St.rw' V w l, St.rc x0 w l e + (j : ℝ) / (St.c * β ^ l) - q)
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hlL,
        Finset.mem_biUnion.2 ⟨e, heE, Finset.mem_image.2 ⟨(j, q),
          Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), hq⟩, rfl⟩⟩⟩))
    rw [chartR_aff, chartR_aff, ← he, he']
    convert hp using 2 <;> simp only [cTermAff] <;> ring
  refine St.table_congr tab U t w _ _ hL hU ?_ ?_ ?_
  · intro l hl
    unfold consAt
    have h0 := cterm_sign_eq_nonneg (hrem l hl 0 (Nat.zero_le _) 0 (by simp))
    simp only [Nat.cast_zero, zero_div, add_zero, sub_zero] at h0
    rw [h0]
    refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
    have h1 := cterm_sign_eq_neg (hrem l hl j hj 1 (by simp))
    constructor
    · intro h; linarith [h1.1 (by linarith)]
    · intro h; linarith [h1.2 (by linarith)]
  · intro l hl hcons j hj i
    have hlu : l ∈ cTermUpperBand β St.B.J₀ St.s w := (Finset.mem_filter.1 hl).1
    have hl1 := (hupb l hlu).2
    have hcons' : St.consAt w l (ctermXa x0 V θ') := by
      have h0 := cterm_sign_eq_nonneg (hrem l hl 0 (Nat.zero_le _) 0 (by simp))
      simp only [Nat.cast_zero, zero_div, add_zero, sub_zero] at h0
      refine ⟨h0.1 hcons.1, fun j hj => ?_⟩
      have h1 := cterm_sign_eq_neg (hrem l hl j hj 1 (by simp))
      linarith [h1.1 (by linarith [hcons.2 j hj])]
    have hjc : 0 ≤ (j : ℝ) / (St.c * β ^ l) := by
      have : 0 < β := by linarith
      positivity
    unfold chartDigit
    refine cterm_digit_cuts hβ l _ _ (by linarith [hcons.1]) (hcons.2 j hj)
      (by linarith [hcons'.1]) (hcons'.2 j hj) (fun q hq => ?_) _ (by omega)
    have := cterm_sign_eq_nonneg (hrem l hl j hj q (Finset.mem_union_left _ hq))
    constructor
    · intro h; linarith [this.1 (by linarith)]
    · intro h; linarith [this.2 (by linarith)]
  · intro l hl
    exact hbv l (hupb l (Finset.mem_filter.1 hl).1).1

end CTermSetup

end GelfondSarnak.PisotNumeration
