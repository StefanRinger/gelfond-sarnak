import GelfondSarnak.AutomaticOrbits.CompareModels

/-!
# Operations on local models

Weakening the scale bound and the error of a `CmpModel`, replacing its inputs, phase and source
by pointwise equal ones, and the truncation predicate of the label inputs on a summation interval
(Paper, §`b:comparison-reduction`: "Every window product is extended periodically modulo its full
range `Q_a^{m_a'}`, which contains all original nonnegative inputs").
-/

set_option autoImplicit false

noncomputable section
open Classical
open scoped BigOperators

namespace GelfondSarnak.AutomaticOrbits
open Automata Targets Local Parameters

/-- A configuration at scale `scale ≥ X^scalePower` is also one for any weaker scale bound. -/
def CmpConfiguration.relax {template : CmpTemplate} {Y zeta : ℝ}
    (configuration : CmpConfiguration template Y zeta) {X scalePower : ℝ}
    (hscale : X ^ scalePower ≤ configuration.scale) :
    CmpConfiguration template X scalePower where
  scale := configuration.scale
  scale_ge_two := configuration.scale_ge_two
  scale_lower := hscale
  grid := configuration.grid
  count := configuration.count
  data := configuration.data
  tests := configuration.tests

/-- A model is also one for a weaker scale bound and a larger error. -/
def CmpModel.relax {template : CmpTemplate} {Y zeta : ℝ}
    {input : LocalLabel template.shape → ℤ → ℝ} {phase : ℤ → ℝ} {source : (ℤ → ℂ) → ℂ}
    {error : ℝ} (model : CmpModel template Y zeta input phase source error)
    {X scalePower error' : ℝ} (hscale : X ^ scalePower ≤ model.configuration.scale)
    (herror : error ≤ error') :
    CmpModel template X scalePower input phase source error' where
  configuration := model.configuration.relax hscale
  point := model.point
  model_eq := model.model_eq
  twist_eq := model.twist_eq
  translation G hG := (model.translation G hG).trans herror

@[simp] theorem CmpModel.relax_scale {template : CmpTemplate} {Y zeta : ℝ}
    {input : LocalLabel template.shape → ℤ → ℝ} {phase : ℤ → ℝ} {source : (ℤ → ℂ) → ℂ}
    {error : ℝ} (model : CmpModel template Y zeta input phase source error)
    {X scalePower error' : ℝ} (hscale : X ^ scalePower ≤ model.configuration.scale)
    (herror : error ≤ error') :
    (model.relax hscale herror).configuration.scale = model.configuration.scale := rfl

/-- A model for pointwise equal inputs, phases and source functionals. -/
def CmpModel.congr {template : CmpTemplate} {X scalePower : ℝ}
    {input input' : LocalLabel template.shape → ℤ → ℝ} {phase phase' : ℤ → ℝ}
    {source source' : (ℤ → ℂ) → ℂ} {error : ℝ}
    (model : CmpModel template X scalePower input phase source error)
    (hinput : ∀ label n, input label n = input' label n) (hphase : ∀ n, phase n = phase' n)
    (hsource : ∀ G, source G = source' G) :
    CmpModel template X scalePower input' phase' source' error where
  configuration := model.configuration
  point := model.point
  model_eq index x t label := (model.model_eq index x t label).trans (hinput _ _)
  twist_eq index x t := (model.twist_eq index x t).trans (hphase _)
  translation G hG := by
    rw [← hsource G]
    exact model.translation G hG

@[simp] theorem CmpModel.congr_scale {template : CmpTemplate} {X scalePower : ℝ}
    {input input' : LocalLabel template.shape → ℤ → ℝ} {phase phase' : ℤ → ℝ}
    {source source' : (ℤ → ℂ) → ℂ} {error : ℝ}
    (model : CmpModel template X scalePower input phase source error)
    (hinput : ∀ label n, input label n = input' label n) (hphase : ∀ n, phase n = phase' n)
    (hsource : ∀ G, source G = source' G) :
    (model.congr hinput hphase hsource).configuration.scale = model.configuration.scale := rfl

/-- The upper truncation of the label inputs on the summation interval `[A, A + L)`: every
floor lies below the full window range at scale `N`. On the nonnegative part the periodic
reduction is then the identity. -/
def CmpTruncated {shape : LocalShape} (fixed : LocalFixed shape) (N : ℝ)
    (input : LocalLabel shape → ℤ → ℝ) (A : ℤ) (L : ℕ) : Prop :=
  ∀ n ∈ Finset.range L, ∀ label : LocalLabel shape,
    Int.floor (input label (A + (n : ℤ))) <
      (localBaseRadix fixed (localEpsilon fixed) N label.2.1 : ℤ) ^
        localUpperHeight fixed (localEpsilon fixed) N label.2.1

end GelfondSarnak.AutomaticOrbits
