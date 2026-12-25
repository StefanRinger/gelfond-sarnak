import GelfondSarnak.PisotNumeration.CUpTCube
import GelfondSarnak.PisotNumeration.CUpTSeq
import GelfondSarnak.Probability.DependentIndependent
import GelfondSarnak.Probability.Pushforward

/-!
# The leaf system and the adaptive history

Paper: c:upper-tree, "Leaf laws and stability" and "Cancellation and marginal laws".

A *leaf system* consists of `K ≥ 1` leaves with independent uniform values
`y_e ∈ [1, Y_e]`, a finite space of internal variables with its law, an inserted point
`X' = X_int + ∑_e S_e y_e`, multipliers `r_e` of the draws (`r_e = 1` for `s ≥ 2`, `r_1 = R₀`
in degree one), an assignment of every label to a leaf, and the draw laws `lawOf` of the
directions assigned to a copy (a label, a copy index and a vertex of the earlier cube) and
`tlaw` of the extra directions (which remove the twist at the first leaf).

At leaf `e` there are `a_e = |ι| |S| 2^{o_e} + d₀ + 1` directions, `o_e = ∑_{e' < e} a_{e'}`.
The history draws them in this order; the law of a direction depends on the internal
variables, the earlier leaf values and the pairs of earlier leaves only.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open scoped BigOperators ComplexConjugate
open Classical

/-- The number of directions at a leaf whose earlier cube has dimension `o`. -/
def cupTA (c d₀ o : ℕ) : ℕ := c * 2 ^ o + d₀ + 1

/-- The number of directions before leaf `e`. -/
def cupTOff (c d₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => cupTOff c d₀ e + cupTA c d₀ (cupTOff c d₀ e)

theorem cupTOff_succ (c d₀ e : ℕ) :
    cupTOff c d₀ (e + 1) = cupTOff c d₀ e + cupTA c d₀ (cupTOff c d₀ e) := rfl

theorem cupTA_pos (c d₀ o : ℕ) : 0 < cupTA c d₀ o := by unfold cupTA; omega

theorem cupTOff_mono (c d₀ : ℕ) {e e' : ℕ} (h : e ≤ e') : cupTOff c d₀ e ≤ cupTOff c d₀ e' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [cupTOff_succ]; omega)

theorem cupTOff_strict (c d₀ : ℕ) {e e' : ℕ} (h : e < e') :
    cupTOff c d₀ e + cupTA c d₀ (cupTOff c d₀ e) ≤ cupTOff c d₀ e' := by
  rw [← cupTOff_succ]; exact cupTOff_mono c d₀ h

/-- The type of the directions of a leaf. -/
abbrev CUpTDir (ι : Type) (nS o d₀ : ℕ) := (ι × Fin nS × (Fin o → Bool)) ⊕ Fin (d₀ + 1)

theorem cupTDir_card (ι : Type) [Fintype ι] (nS o d₀ : ℕ) :
    Fintype.card (CUpTDir ι nS o d₀) = cupTA (Fintype.card ι * nS) d₀ o := by
  simp [CUpTDir, cupTA, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, mul_assoc]
  ring

/-- The directions of a leaf, numbered. -/
def cupTDirEquiv (ι : Type) [Fintype ι] (nS o d₀ : ℕ) :
    CUpTDir ι nS o d₀ ≃ Fin (cupTA (Fintype.card ι * nS) d₀ o) :=
  Fintype.equivFinOfCardEq (cupTDir_card ι nS o d₀)

/-- The value `p_k - p'_k` of the `k`-th pair (zero if absent), for a natural index. -/
def cupTPd {B : ℕ} (pairs : List (Fin B × Fin B)) (k : ℕ) : ℤ :=
  ((pairs[k]?).map (fun pq => (pq.1.val : ℤ) - pq.2.val)).getD 0

theorem cupTPd_append_left {B : ℕ} (pre l : List (Fin B × Fin B)) {k : ℕ}
    (hk : k < pre.length) : cupTPd (pre ++ l) k = cupTPd pre k := by
  unfold cupTPd; rw [List.getElem?_append_left hk]

theorem cupTPd_append_right {B : ℕ} (pre l : List (Fin B × Fin B)) (j : ℕ) :
    cupTPd (pre ++ l) (pre.length + j) = cupTPd l j := by
  unfold cupTPd; rw [List.getElem?_append_right (by omega)]; simp

theorem cupTPd_ofFn {B a : ℕ} (v : Fin a → Fin B × Fin B) (j : Fin a) :
    cupTPd (List.ofFn v) j.val = ((v j).1.val : ℤ) - (v j).2.val := by
  unfold cupTPd; simp

theorem CUpHistory.pairDiff_eq_cupTPd {A B : ℕ} (pairs : List (Fin B × Fin B)) (k : Fin A) :
    CUpHistory.pairDiff (A := A) pairs k = cupTPd pairs k.val := rfl

/-- A leaf system (data only). -/
structure CUpTLeaf (ι : Type) (nS : ℕ) where
  K : ℕ
  hK : 1 ≤ K
  Int : Type
  [intFin : Fintype Int]
  intLaw : FiniteLaw Int
  Y : Fin K → ℕ
  hY : ∀ e, 0 < Y e
  Bl : Fin K → ℕ
  B : ℕ
  hBl : ∀ e, Bl e ≤ B
  hB : 0 < B
  Xint : Int → ℤ
  S : Int → Fin K → ℤ
  r : Fin K → ℕ
  leafOf : ι → Fin K
  lawOf : (e : Fin K) → ι → Fin nS → Int → ℤ → FiniteLaw (Fin (Bl e))
  tlaw : (e : Fin K) → Int → FiniteLaw (Fin (Bl e))

attribute [instance] CUpTLeaf.intFin

namespace CUpTLeaf

variable {ι : Type} [Fintype ι] {nS : ℕ} (L : CUpTLeaf ι nS) (d₀ : ℕ)

/-- Leaf values. -/
abbrev LeafV := (e : Fin L.K) → Fin (L.Y e)

instance (e : Fin L.K) : Nonempty (Fin (L.Y e)) := ⟨⟨0, L.hY e⟩⟩

/-- The independent uniform law of the leaf values. -/
def leafLaw : FiniteLaw L.LeafV := FiniteLaw.independentPi (fun e => FiniteLaw.uniform (Fin (L.Y e)))

/-- The integer leaf values `y_e = ω_e + 1 ∈ [1, Y_e]`. -/
def yvals (ω : L.LeafV) : Fin L.K → ℤ := fun e => (ω e).val + 1

/-- Keep the leaf values before `e` from `ω` and take the rest from `ω'`. -/
def mergeL (e : ℕ) (ω ω' : L.LeafV) : L.LeafV := fun e' => if e'.val < e then ω e' else ω' e'

/-- The number of labels times copies. -/
abbrev cc (_L : CUpTLeaf ι nS) : ℕ := Fintype.card ι * nS

/-- Offsets. -/
abbrev off (e : ℕ) : ℕ := cupTOff (L.cc) d₀ e

/-- Directions at leaf `e`. -/
abbrev na (e : ℕ) : ℕ := cupTA (L.cc) d₀ (L.off d₀ e)

/-- The total number of directions. -/
abbrev AT : ℕ := L.off d₀ L.K

theorem off_block {e' e : ℕ} (h : e' < e) (j : ℕ) (hj : j < L.na d₀ e') :
    L.off d₀ e' + j < L.off d₀ e := by
  have := cupTOff_strict (L.cc) d₀ h; simp only [na, off] at hj ⊢; omega

/-- The leaf of a direction (for a natural index). -/
def leafIdx (k : ℕ) : ℕ := Nat.findGreatest (fun e => L.off d₀ e ≤ k) (L.K - 1)

theorem leafIdx_lt (k : ℕ) : L.leafIdx d₀ k < L.K := by
  have := Nat.findGreatest_le (P := fun e => L.off d₀ e ≤ k) (L.K - 1)
  have := L.hK
  unfold leafIdx; omega

/-- The leaf of a direction. -/
def leafFin (k : ℕ) : Fin L.K := ⟨L.leafIdx d₀ k, L.leafIdx_lt d₀ k⟩

theorem leafIdx_block (e : Fin L.K) (j : ℕ) (hj : j < L.na d₀ e) :
    L.leafIdx d₀ (L.off d₀ e + j) = e.val := by
  unfold leafIdx
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by have := e.isLt; omega, fun _ => by omega, fun n hn hnK => ?_⟩
  have := cupTOff_strict (L.cc) d₀ hn
  simp only [na, off] at hj ⊢
  simp only [not_le]; omega

theorem leafFin_block (e : Fin L.K) (j : ℕ) (hj : j < L.na d₀ e) :
    L.leafFin d₀ (L.off d₀ e + j) = e := Fin.ext (L.leafIdx_block d₀ e j hj)

/-- The shift of leaf `e'` at a vertex of the cube of the first `e` leaves. -/
def ptShift (e : ℕ) (pre : List (Fin L.B × Fin L.B)) (σ : Fin (L.off d₀ e) → Bool)
    (e' : Fin L.K) : ℤ :=
  if h : e'.val < e then (L.r e' : ℤ) * ∑ j : Fin (L.na d₀ e'),
      (if σ ⟨L.off d₀ e' + j, L.off_block d₀ h j j.isLt⟩ = true then
        cupTPd pre (L.off d₀ e' + j) else 0)
  else 0

/-- The cube vertex at stage `e`. -/
def pt (e : ℕ) (ι0 : L.Int) (yv : Fin L.K → ℤ) (pre : List (Fin L.B × Fin L.B))
    (σ : Fin (L.off d₀ e) → Bool) : ℤ :=
  L.Xint ι0 + ∑ e', L.S ι0 e' * (yv e' + L.ptShift d₀ e pre σ e')

/-- The copy point of leaf `e`: the vertex with the leaves from `e` on omitted. -/
def zc (e : Fin L.K) (ι0 : L.Int) (yv : Fin L.K → ℤ) (pre : List (Fin L.B × Fin L.B))
    (σ : Fin (L.off d₀ e) → Bool) : ℤ :=
  L.Xint ι0 + ∑ e' ∈ Finset.univ.filter (fun e' : Fin L.K => e'.val < e.val),
    L.S ι0 e' * (yv e' + L.ptShift d₀ e pre σ e')

/-- The laws of the directions of leaf `e` given the history before it. -/
def lawAt (e : Fin L.K) (ι0 : L.Int) (yv : Fin L.K → ℤ) (pre : List (Fin L.B × Fin L.B))
    (j : Fin (L.na d₀ e)) : FiniteLaw (Fin (L.Bl e)) :=
  match (cupTDirEquiv ι nS (L.off d₀ e) d₀).symm j with
  | Sum.inl (b, i, σ) => L.lawOf e b i ι0 (L.zc d₀ e ι0 yv pre σ)
  | Sum.inr _ => L.tlaw e ι0

/-- The history base. -/
abbrev Base := L.Int × L.LeafV

/-- The inserted point `X'`. -/
def Xp (b : L.Base) : ℤ := L.Xint b.1 + ∑ e, L.S b.1 e * L.yvals b.2 e

/-- The law of the direction following a prefix. -/
def histLaw (b : L.Base) (pre : List (Fin L.B × Fin L.B)) : FiniteLaw (Fin L.B) :=
  let k := pre.length
  let e := L.leafFin d₀ k
  if h : L.off d₀ e ≤ k ∧ k - L.off d₀ e < L.na d₀ e then
    (L.lawAt d₀ e b.1 (L.yvals b.2) pre ⟨k - L.off d₀ e, h.2⟩).map (Fin.castLE (L.hBl e))
  else FiniteLaw.dirac ⟨0, L.hB⟩

/-- The actual displacement steps. -/
def histD (b : L.Base) (k : Fin (L.AT d₀)) : ℤ :=
  L.S b.1 (L.leafFin d₀ k) * L.r (L.leafFin d₀ k)

/-- Paper: c:upper-tree, the history of a leaf system, with original variable `xOf`. -/
def hist (xOf : L.Base → ℤ) : CUpHistory (L.AT d₀) L.B where
  Base := L.Base
  base := L.intLaw.prod L.leafLaw
  x := xOf
  X := L.Xp
  D := L.histD d₀
  law := L.histLaw d₀

end CUpTLeaf

end GelfondSarnak.PisotNumeration
