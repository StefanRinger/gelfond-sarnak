module

public import GelfondSarnak.Vendor.OAI.NumberTheory.Transcendence.Arith.CFT.Spec
import GelfondSarnak.Vendor.OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import GelfondSarnak.Vendor.OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity
import GelfondSarnak.Vendor.OAI.NumberTheory.Transcendence.Arith.CFT.Existence
import GelfondSarnak.Vendor.OAI.NumberTheory.Transcendence.Arith.CFT.Lower
import GelfondSarnak.Vendor.OAI.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary
import GelfondSarnak.Vendor.OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev

/-!
# Class field theory input

We use the Hecke/Galois character correspondence for subfields of
ℂ, including compatibility at finite primes. We combine the existence
and reciprocity theorems with the bounds on norm indices.
-/

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT

/-- Reciprocity and existence for Hecke and Galois characters. -/
public theorem OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory : CFT.Full := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have := CycloAux.assemblyStep
  have := Descent.Counts.assemblyStep NormBound.assemblyStep UpperNorm.assemblyStep
  have := Reciprocity.assemblyStep
  have := Existence.assemblyStep WeakExistence.assemblyStep
  exact CFT.Full.assemblyStep
