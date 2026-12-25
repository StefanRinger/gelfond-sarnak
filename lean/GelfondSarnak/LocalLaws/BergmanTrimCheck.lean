import GelfondSarnak.LocalLaws.BergmanCertR

/-!
# Kernel checks of the trimming certificates (Section `cllt:bgtrans`)

Paper, `pisot-laws.tex`, Section `cllt:bgtrans`. The checkers on the generated certificates of
`BergmanCertR.lean` and their evaluation by the kernel (`decide +kernel`; no compiled evaluation).
The soundness arguments are in `BergmanTrim.lean`.
-/

set_option autoImplicit false

namespace GelfondSarnak.LocalLaws

/-! ## The checkers for `D` -/

/-- `D` is found in both trees, and the tree of `D` contains only states of `D`. -/
def bgCheckDTree : Bool :=
  bgDList.all (fun s => (bgDTree.find (bgCode s)).isSome && (bgRTree.find (bgCode s)).isSome &&
      decide (bgDecode (bgCode s) = s)) &&
    bgDTree.toList.all fun y => decide (bgDecode y.1 ∈ bgDList)

/-- The dead set `R ∖ D`: no terminal state, and all successors outside `D`. -/
def bgCheckDead : Bool :=
  bgRTree.toList.all fun x =>
    (bgDTree.find x.1).isSome ||
      (!bgTerminal (bgDecode x.1) false && !bgTerminal (bgDecode x.1) true &&
        bgAllTriples.all fun tr => match bgStep (bgDecode x.1) tr.1 tr.2.1 tr.2.2 with
          | none => true
          | some s' => (bgDTree.find (bgCode s')).isNone)

/-- Every state of `D` has a path to a terminal state. -/
def bgCheckWitness : Bool :=
  decide (bgDWitness.length = bgDList.length) &&
    (List.zip bgDList bgDWitness).all fun sw =>
      match bgRun sw.1 sw.2.1 with
      | some s' => bgTerminal s' sw.2.2
      | none => false

/-! ## Kernel checks -/

set_option maxRecDepth 100000 in
theorem bgCheckClosed_R : bgCheckClosed bgRTree = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bgCheckParents_R : bgCheckParents bgRTree = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bgCheckCodes_R : bgCheckCodes bgRTree = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bgZero_in_R : (bgRTree.find (bgCode bgZero)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bgR_length : bgRTree.toList.length = 4053 := by decide +kernel

set_option maxRecDepth 100000 in
theorem bgCheckDTree_eq : bgCheckDTree = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bgCheckDead_eq : bgCheckDead = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bgCheckWitness_eq : bgCheckWitness = true := by decide +kernel

theorem bgDList_nodup : bgDList.Nodup := by decide +kernel

theorem bgDList_length : bgDList.length = 46 := by decide +kernel

theorem bgDEdges_length : bgDEdges.length = 69 := by decide +kernel

end GelfondSarnak.LocalLaws
