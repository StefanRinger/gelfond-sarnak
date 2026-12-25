import GelfondSarnak.PisotNumeration.CTermStatement

/-!
# The terminal tables are periodic modulo `ℤ^d`

Paper, Lemma `c:ray-tori` and Section `c:terminal`: the tables `𝒯_{U,t,w}` are functions on the
torus `V/𝓛` ("mod `𝓛`" is "mod `ℤ^d`" in the coordinates). The marker test is a box
test modulo one, the chart remainder only sees `D₀y − round(D₀y − P)`, and the class
`Ξ(β^{J₀}(t₀ − ∑ c_kβ^k))` of the lattice vector `c` does not see shifts of `c` by `D₀ℤ^d`
(`Pisot.chartXi_shift`, from `WeakFiniteness`).

* `cfOrb_table_add_int`: `𝒯_{U,t,w}(x + z) = 𝒯_{U,t,w}(x)` for `z ∈ ℤ^d`.

This connects the representation of `x_v` on the common torus modulo `ℤ^d`
(`CTermRayTori`, part 2) with the hyperplane count for the pulled-back tables (part 4).
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Pisot GelfondSarnak.Automata

variable {β : ℝ} [Fact (IsIntegral ℤ β)]

theorem cfOrb_boxTest_add (D : ℕ) (P : Fin (dimP β) → ℝ) (ε : ℝ) (y : Fin (dimP β) → ℝ)
    (e : Fin (dimP β) → ℤ) :
    boxTest D P ε (y + fun k => (e k : ℝ)) ↔ boxTest D P ε y := by
  unfold boxTest
  refine forall_congr' fun k => ?_
  have : (D : ℝ) * (y + fun k => (e k : ℝ)) k - P k = (D : ℝ) * y k - P k + ((D * e k : ℤ) : ℝ) := by
    simp only [Pi.add_apply]; push_cast; ring
  rw [this, dZ_add_int]

theorem cfOrb_boxVec_add (D : ℕ) (P : Fin (dimP β) → ℝ) (y : Fin (dimP β) → ℝ)
    (e : Fin (dimP β) → ℤ) :
    boxVec D P (y + fun k => (e k : ℝ)) = fun k => boxVec D P y k + (D : ℤ) * e k := by
  funext k
  unfold boxVec
  have : (D : ℝ) * (y + fun k => (e k : ℝ)) k - P k = (D : ℝ) * y k - P k + ((D * e k : ℤ) : ℝ) := by
    simp only [Pi.add_apply]; push_cast; ring
  rw [this, round_add_intCast]

theorem cfOrb_chartRem_add (D : ℕ) (P : Fin (dimP β) → ℝ) (J₀ : ℕ) (t : ℝ)
    (y : Fin (dimP β) → ℝ) (e : Fin (dimP β) → ℤ) :
    chartRem β D P J₀ t (y + fun k => (e k : ℝ)) = chartRem β D P J₀ t y := by
  unfold chartRem
  rw [cfOrb_boxVec_add]
  congr 4
  funext k
  simp only [Pi.add_apply]
  push_cast
  ring

variable {S : Type} [Fintype S] [DecidableEq S] {M : Automaton (⌊β⌋₊ + 1) S}

namespace CTermSetup

variable (St : CTermSetup β M)

theorem cfOrb_chartPt_add (w l : ℕ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    St.chartPt w l (x + fun k => (z k : ℝ)) =
      St.chartPt w l x + fun k => ((AmulZ^[St.R w - l - St.B.J₀] z) k : ℝ) := by
  unfold chartPt
  rw [Amul_iterate_add, Amul_iterate_intCast]

theorem cfOrb_lowerSet_add (w : ℕ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    St.lowerSet w (x + fun k => (z k : ℝ)) = St.lowerSet w x := by
  classical
  unfold lowerSet
  refine Finset.filter_congr fun l _ => ?_
  unfold cTermMarkerTest
  rw [Amul_iterate_add, Amul_iterate_intCast, cfOrb_boxTest_add]

theorem cfOrb_upperSet_add (w : ℕ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    St.upperSet w (x + fun k => (z k : ℝ)) = St.upperSet w x := by
  classical
  unfold upperSet
  refine Finset.filter_congr fun l _ => ?_
  unfold cTermMarkerTest
  rw [Amul_iterate_add, Amul_iterate_intCast, cfOrb_boxTest_add]

theorem cfOrb_chartR_add (w l : ℕ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    St.chartR w l (x + fun k => (z k : ℝ)) = St.chartR w l x := by
  unfold chartR
  rw [cfOrb_chartPt_add, cfOrb_chartRem_add]

theorem cfOrb_chartDigit_add (w l : ℕ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    St.chartDigit w l (x + fun k => (z k : ℝ)) = St.chartDigit w l x := by
  funext j i
  unfold chartDigit
  rw [cfOrb_chartR_add]

theorem cfOrb_chartWordLF_add (w l : ℕ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    St.chartWordLF w l (x + fun k => (z k : ℝ)) = St.chartWordLF w l x := by
  funext m n
  unfold chartWordLF
  rw [cfOrb_chartDigit_add]

theorem cfOrb_resetSet_add (w l : ℕ) (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) :
    St.resetSet w l (x + fun k => (z k : ℝ)) = St.resetSet w l x := by
  unfold resetSet
  rw [cfOrb_chartWordLF_add]

theorem cfOrb_tableAt_add (hW : WeakFiniteness) (hP : IsPisot β) (ht : St.t₀ ∈ ZInv β)
    {h₀ : ℕ} (tab : TermTable β S h₀) (U : Finset (S → S)) (t w l j₀ : ℕ)
    (x : Fin (dimP β) → ℝ) (z : Fin (dimP β) → ℤ) (y : St.Fr.V0) :
    St.tableAt tab U t w l j₀ (x + fun k => (z k : ℝ)) y = St.tableAt tab U t w l j₀ x y := by
  unfold tableAt
  rw [cfOrb_chartDigit_add, cfOrb_chartPt_add, cfOrb_boxVec_add]
  rw [show (St.D0 : ℤ) = ((St.Fr.D0 (Nat.succ_pos _) : ℕ) : ℤ) from rfl,
    chartXi_shift hW hP St.Fr St.B.J₀ ht]

/-- Paper: c:ray-tori, Section `c:terminal`. The terminal tables are functions on the torus:
`𝒯_{U,t,w}(x + z) = 𝒯_{U,t,w}(x)` for every integer vector `z`. -/
theorem cfOrb_table_add_int (hW : WeakFiniteness) (hP : IsPisot β) (ht : St.t₀ ∈ ZInv β)
    (tab : TermTable β S St.h₀) (U : Finset (S → S)) (t w : ℕ) (x : Fin (dimP β) → ℝ)
    (z : Fin (dimP β) → ℤ) :
    St.table tab U t w (x + fun k => (z k : ℝ)) = St.table tab U t w x := by
  unfold table
  rw [cfOrb_lowerSet_add, cfOrb_upperSet_add]
  simp only [cfOrb_chartR_add, cfOrb_resetSet_add, cfOrb_chartWordLF_add,
    cfOrb_tableAt_add St hW hP ht]

end CTermSetup

end GelfondSarnak.PisotNumeration
