module

public import Mathlib.Tactic.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Shared proof tactics

This import bundle contains the Mathlib tactic families used throughout this library. It replaces
the full `Mathlib.Tactic` import without changing any mathematical declaration. Core tactics,
including `omega` and the `norm_cast` family, are already supplied by Lean. The `filter_upwards`
syntax is supplied by the mathematical filter imports at its use sites.
-/

set_option autoImplicit false
