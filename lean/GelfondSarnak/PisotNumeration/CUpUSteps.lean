import GelfondSarnak.PisotNumeration.CUpUTree
import GelfondSarnak.PisotNumeration.CUpReturn
import GelfondSarnak.PisotNumeration.CUpStatement
import GelfondSarnak.Parameters.FormalCoefficients

/-!
# The adaptive steps of c:upper-tree

Paper: c:upper-tree, "The tree", c:inherited-leading and c:adaptive-return. For one datum
the steps `D_v = A_u l_v` are chosen in creation order: at a root child `l_v` is the return of
`R₀^s C_i` at the band representative `b(v)` (`cup_root_return`); at a child of a processed
node `u` of order `k` it returns the padded list of all coefficients in `t', X_w` of
`A_u^k Φ_{ι,k}(∑_{z ∈ B_u} D_z x_z + d_st t' + ∑_{w ∈ W_u} D_w X_w)` (`cup_nonroot_step`).
The choice reads only the data and the earlier internal variables.
-/

set_option autoImplicit false

noncomputable section

namespace GelfondSarnak.PisotNumeration

open GelfondSarnak.Parameters GelfondSarnak.Targets
open scoped BigOperators
open Classical

/-- One datum of c:upper-tree (the part read by the tree), with its scales `N`, `Q`. -/
structure CUpUDat (p : CUpUPar) (dstar : ℕ) where
  N : ℝ
  Q : ℝ
  C₀ : ℝ
  CA : ℝ
  ι : Type
  [fin : Fintype ι]
  [ne : Nonempty ι]
  grp : ι → Fin p.ng
  fam : ι → Fin p.nfam
  ht : ι → ℝ
  v : ι → Fin p.d → ℝ
  P : Fin p.ng → Fin p.nS → Polynomial ℝ
  Cl : Fin p.ng → ℝ
  dst : ℕ
  R₀ : ℕ
  αC : Fin dstar → ℝ

attribute [instance] CUpUDat.fin CUpUDat.ne

namespace CUpUDat

variable {p : CUpUPar} {dstar : ℕ} (D : CUpUDat p dstar)

/-- The base encoding a group and a family. -/
def code (g : Fin p.ng) (φ : Fin p.nfam) : Fin p.shape.baseCount :=
  Fin.castSucc (finProdFinEquiv (g, φ))

theorem code_inj {g g' : Fin p.ng} {φ φ' : Fin p.nfam} (h : code g φ = code g' φ') :
    g = g' ∧ φ = φ' := by
  unfold code at h
  have := finProdFinEquiv.injective (Fin.castSucc_injective _ h)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- A label lies in the band of a node (heights shifted by one). -/
def inBand (b : D.ι) (i : Fin p.n) : Prop :=
  (p.nd i).base = code (D.grp b) (D.fam b) ∧
    (p.nd i).band.lower < D.ht b + 1 ∧ D.ht b + 1 ≤ (p.nd i).band.upper

/-- The closed band of the band hypothesis containing the band of a node. -/
def hypBand (i : Fin p.n) (b : D.ι) : Prop :=
  (p.nd i).base = code (D.grp b) (D.fam b) ∧ (p.nd i).band.lower - 1 ≤ D.ht b ∧
    D.ht b ≤ (p.nd i).band.lower - 1 + (p.nd i).parentGamma / 20

theorem inBand_hyp {b : D.ι} {i : Fin p.n} (h : D.inBand b i) : D.hypBand i b := by
  refine ⟨h.1, by linarith [h.2.1], ?_⟩
  have := (p.nd i).width_upper
  unfold HeightBand.width at this
  linarith [h.2.2]

/-- A coordinate representing a band: integral matrices to every member. -/
def RepOK (i : Fin p.n) (b₀ : D.ι) : Prop :=
  ∀ b, D.hypBand i b → D.grp b = D.grp b₀ ∧ ∃ M : Matrix (Fin p.d) (Fin p.d) ℤ,
    (∀ m m', |(M m m' : ℝ)| ≤ D.CA * D.Q ^ D.C₀ * D.N ^ ((p.nd i).parentGamma / 20)) ∧
    D.v b = (M.map (fun z : ℤ => (z : ℝ))).mulVec (D.v b₀)

/-- The representative coordinate `b(v)` of the band of a node. -/
def rep (i : Fin p.n) : D.ι :=
  if h : ∃ b₀, D.RepOK i b₀ then Classical.choose h else Classical.arbitrary D.ι

/-- Paper: c:upper-tree, band hypothesis. Under the band hypothesis the chosen
representative is valid. -/
theorem rep_ok (hband : CUpBandHypothesis D.grp D.fam D.ht D.v D.N D.Q D.C₀ D.CA p.Lstar)
    (i : Fin p.n) : D.RepOK i (D.rep i) := by
  have hex : ∃ b₀, D.RepOK i b₀ := by
    by_cases hne : ∃ b, D.hypBand i b
    · obtain ⟨b1, hb1⟩ := hne
      have hγ : 0 < (p.nd i).parentGamma := (p.nd i).parentGamma_pos
      obtain ⟨b₀, hb₀b, hb₀⟩ := hband.2 (p.nd i).parentGamma hγ (D.grp b1) (D.fam b1)
        ((p.nd i).band.lower - 1) ⟨b1, rfl, rfl, hb1.2.1, hb1.2.2⟩
      refine ⟨b₀, fun b hb => ?_⟩
      have hc := code_inj (hb1.1.symm.trans hb.1)
      exact ⟨hc.1.symm.trans hb₀b.1.symm, hb₀ b ⟨hc.1.symm, hc.2.symm, hb.2.1, hb.2.2⟩⟩
    · push Not at hne
      exact ⟨Classical.arbitrary D.ι, fun b hb => (hne b hb).elim⟩
  unfold rep
  rw [dif_pos hex]
  exact Classical.choose_spec hex

end CUpUDat

end GelfondSarnak.PisotNumeration
